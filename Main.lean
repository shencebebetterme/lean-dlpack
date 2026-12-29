import Lean.Data.Json
import DLPack

/-!
JSON translation and CLI diagnostics. Only normalized metadata is read,
never a native pointer or a memory dump.
-/
open Lean DLPack

namespace Driver

abbrev Fields := List (String × Json)

structure Verdict where
  valid : Bool
  fields : Fields

def accept (fields : Fields) : Verdict := ⟨true, fields⟩

def reject (code : String) (fields : Fields := []) : Verdict :=
  ⟨false, ("error", toJson code) :: fields⟩

def Verdict.json (v : Verdict) := Json.mkObj (("valid", toJson v.valid) :: v.fields)

def keys (x : Json) (expected : List String) : Except String Unit := do
  let obj ← x.getObj?
  for (field, _) in obj.toList do
    unless expected.contains field do throw s!"unknown field '{field}'"

def field {α : Type} [FromJson α] (x : Json) (name : String) : Except String α :=
  (x.getObjValAs? α name).mapError (fun msg => s!"{name} ({msg})")

def optional {α : Type} [FromJson α] (x : Json) (name : String)
    (defaultValue : α) : Except String α := do
  if (← x.getObj?).contains name then field x name else pure defaultValue

def parseDType (x : Json) : Except String DType := do
  keys x ["code", "bits", "lanes"]
  return ⟨← field x "code", ← field x "bits", ← field x "lanes"⟩

def parseTensor (x : Json) : Except String Tensor := do
  keys x ["shape", "strides", "dtype", "data_offset", "byte_offset"]
  let shape : List Nat ← field x "shape"
  if shape.length > 256 then throw "rank exceeds the CLI limit of 256"
  let strides : List Int ← if shape.isEmpty && x.getObjValD "strides" == Json.null
    then pure [] else field x "strides"
  if shape.length != strides.length then throw "shape and strides must have the same length"
  return ⟨← parseDType (← x.getObjVal? "dtype"), List.zipWith Axis.mk shape strides,
    ← optional x "data_offset" 0, ← optional x "byte_offset" 0⟩

def readTensor (x : Json) (name : String) : Except String Tensor := do
  let v ← x.getObjVal? name
  (parseTensor v).mapError (fun msg => s!"{name}.{msg}")

def parseSlice (x : Json) : Except String Slice := do
  keys x ["first", "count", "step"]
  return ⟨← field x "first", ← field x "count", ← field x "step"⟩

def layout (v : View) : Fields :=
  [("shape", toJson (shape v.axes)), ("byte_strides", toJson (v.axes.map Axis.stride)),
   ("element_bytes", toJson v.width),
   ("span", if occupied v.axes then toJson [v.first, v.limit] else Json.null)]

def tensorFault (name : String) (t : Tensor) (capacity : Nat) (e : Fault) : Verdict :=
  let target := [("tensor", toJson name)]
  match e with
  | .dtype => reject "unsupported_dtype" target
  | .shape => reject "extent_not_int64" target
  | .stride => reject "stride_not_int64" target
  | .extent => reject "allocation_not_uint64" target
  | .data => reject "data_past_allocation" target
  | .offset => reject "offset_not_uint64" target
  | .access ix =>
    let start := t.view.address ix
    let code := if start < 0 then "before_allocation" else "past_allocation"
    reject code (target ++ layout t.view ++ [("index", toJson ix),
      ("bytes", toJson [start, start + t.view.width]), ("allocation_bytes", toJson capacity)])

inductive Request
  | inspect (t : Tensor) (capacity : Nat) (indices : List Coord)
  | compare (x : Exchange)
  | handoff (h : Handoff)
  | trace (cb allow : Bool) (events : List Capsule.Event)

def readInspection (x : Json) : Except String Request := do
  keys x ["mode", "allocation_bytes", "tensor", "indices"]
  let capacity : Nat ← field x "allocation_bytes"
  let t ← readTensor x "tensor"
  let indices : List Coord ← optional x "indices" []
  return .inspect t capacity indices

def inspectTensor (t : Tensor) (capacity : Nat) (indices : List Coord) : Verdict := Id.run do
  if let some e := t.check capacity then return tensorFault "tensor" t capacity e
  let mut addresses := #[]
  for ix in indices do
    unless fits t.view.axes ix do
      return reject "bad_index" [("index", toJson ix), ("shape", toJson (shape t.view.axes))]
    addresses := addresses.push (t.view.address ix)
  return accept (layout t.view ++ [("addresses", toJson addresses)])

def readExchange (x : Json) (target : String) : Except String Exchange := do
  let capacity : Nat ← field x "allocation_bytes"
  let s ← readTensor x "source"
  let t ← readTensor x target
  let order : List Nat ← optional x "order" (List.range s.dimensions.length)
  let slices ← if (← x.getObj?).contains "slices" then do
      let raw : List Json ← field x "slices"
      raw.mapM parseSlice
    else pure (s.dimensions.map (fun a => Slice.mk 0 a.extent 1))
  return ⟨s, t, capacity, slices, order⟩

def readComparison (x : Json) : Except String Request := do
  keys x ["mode", "allocation_bytes", "source", "candidate", "slices", "order"]
  return .compare (← readExchange x "candidate")

def readName : String → Except String CapsuleName
  | "dltensor_versioned" => pure .fresh
  | "used_dltensor_versioned" => pure .used
  | _ => throw "expected a versioned capsule name"

def readHandoff (x : Json) : Except String Request := do
  keys x ["mode", "allocation_bytes", "source", "exported", "candidate", "slices", "order", "header"]
  let hdr ← x.getObjVal? "header"
  keys hdr ["before", "after", "version", "device", "flags"]
  let version : List Nat ← field hdr "version"
  let device : List Nat ← field hdr "device"
  if version.length ≠ 2 || device.length ≠ 2 then throw "version and device must be pairs"
  let header : Header := ⟨← readName (← field hdr "before"), ← readName (← field hdr "after"),
    version, device, ← field hdr "flags"⟩
  return .handoff ⟨header, ← readExchange x "exported", ← readTensor x "candidate"⟩

def compareTensor (x : Exchange) (srcName := "source") (dstName := "candidate") : Verdict :=
  let fields := [("expected", Json.mkObj (layout x.expected)),
    ("candidate", Json.mkObj (layout x.candidate.view))]
  match x.check with
  | none => accept fields
  | some (.source err) => tensorFault srcName x.source x.capacity err
  | some (.candidate err) => tensorFault dstName x.candidate x.capacity err
  | some .dtype => reject "dtype_mismatch"
  | some .invalidSlice => reject "invalid_slice"
  | some .permutation => reject "invalid_permutation"
  | some .shapeMismatch => reject "shape_mismatch" fields
  | some (.address ix) =>
    reject "address_mismatch" (fields ++
      [("index", toJson ix), ("expected_address", toJson (x.expected.address ix)),
       ("candidate_address", toJson (x.candidate.view.address ix))])

def Verdict.atStage (v : Verdict) (stage : String) : Verdict :=
  {v with fields := ("stage", toJson stage) :: v.fields}

def checkHandoff (h : Handoff) : Verdict :=
  let layouts := [("expected", Json.mkObj (layout h.plan.expected)),
    ("exported", Json.mkObj (layout h.plan.candidate.view)),
    ("candidate", Json.mkObj (layout h.received.view))]
  match h.check with
  | none => accept layouts
  | some .header => (reject "unsupported_header").atStage "header"
  | some (.delivery _) => (compareTensor h.delivery "exported" "candidate").atStage "delivery"
  | some (.plan (.address ix)) =>
    (reject "address_mismatch" (layouts ++
      [("index", toJson ix), ("expected_address", toJson (h.plan.expected.address ix)),
       ("exported_address", toJson (h.plan.candidate.address ix)),
       ("candidate_address", toJson (h.received.address ix))])).atStage "plan"
  | some (.plan _) => (compareTensor h.plan "source" "exported").atStage "plan"

open Capsule

def parseEvent (name : String) : Except String Event :=
  match name with
  | "consume" => pure .consume
  | "drop_capsule" => pure .dropCapsule
  | "drop_owner" => pure .dropOwner
  | "read" => pure .read
  | "deleter" => pure .deleter
  | _ => throw s!"unknown event '{name}'"

def phaseName : Phase → String
  | .fresh => "fresh"
  | .adopted => "adopted"
  | .detached => "detached"
  | .due => "due"
  | .dueWithShell => "due_with_shell"
  | .shell => "shell"
  | .closed => "closed"

def readHistory (x : Json) : Except String Request := do
  keys x ["mode", "has_deleter", "events", "allow_prefix"]
  let cb : Bool ← field x "has_deleter"
  let allow : Bool ← optional x "allow_prefix" false
  let names : List String ← field x "events"
  if names.length > 4096 then throw "trace exceeds the CLI limit of 4096 events"
  let events ← names.mapM parseEvent
  return .trace cb allow events

def eventName : Event → String
  | .consume => "consume"
  | .read => "read"
  | .dropCapsule => "drop_capsule"
  | .dropOwner => "drop_owner"
  | .deleter => "deleter"

def traceCapsule (cb allow : Bool) (events : List Event) : Verdict := Id.run do
  match run cb .fresh events with
  | .failed k before =>
    return reject "invalid_transition" [("event_index", toJson k), ("event", toJson (events[k]?.map eventName)),
      ("phase", toJson (phaseName before))]
  | .ok finish =>
    let final := finish == .closed
    let fields := [("phase", toJson (phaseName finish)), ("complete", toJson final),
      ("consumes", toJson (events.count .consume)), ("releases", toJson (events.count .dropOwner)),
      ("deleter_calls", toJson (events.count .deleter))]
    if !(Result.ok finish).accepted allow then return reject "unfinished" fields
    return accept fields

def parse (str : String) : Except String Request := do
  let x ← Json.parse str
  let mode : String ← field x "mode"
  match mode with
  | "inspect" => readInspection x
  | "compare" => readComparison x
  | "handoff" => readHandoff x
  | "capsule" => readHistory x
  | _ => throw "mode must be inspect, compare, handoff or capsule"

def write (str : String) : IO UInt32 := do
  match parse str with
  | .ok request =>
    let v := match request with
      | .inspect t cap indices => inspectTensor t cap indices
      | .compare x => compareTensor x
      | .handoff h => checkHandoff h
      | .trace cb allow events => traceCapsule cb allow events
    IO.println v.json.compress
    return if v.valid then 0 else 1
  | .error msg =>
    IO.println (reject "input" [("message", toJson msg)]).json.compress
    return 2

def emit (str : String) : IO UInt32 := do
  match parse str with
  | .ok request =>
    let src := match request with
      | .inspect t cap indices => Export.inspection t cap indices
      | .compare x => Export.comparison x
      | .handoff h => Export.handoff h
      | .trace cb allow events => Export.history cb events allow
    IO.print src
    return 0
  | .error msg =>
    IO.eprintln msg
    return 2

def usage : String :=
  "Usage: dlpack-check [FILE] | dlpack-check --emit-lean FILE\nRead one JSON object from FILE or JSON lines from stdin.\n" ++
  "Modes: inspect, compare, handoff, capsule. See examples/ for inputs.\n" ++
  "Exit 0 on success, 1 for a rejected request, 2 for invalid input."

end Driver

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    let stdin ← IO.getStdin
    let mut status := 0
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      if line.trimAscii.isEmpty then continue
      let result ← Driver.write line
      status := max result status
    return status
  | ["--help"] | ["-h"] => IO.println Driver.usage; return 0
  | ["--emit-lean", path] =>
    try Driver.emit (← IO.FS.readFile path)
    catch e => IO.eprintln e; return 2
  | [path] =>
    try Driver.write (← IO.FS.readFile path)
    catch e => IO.eprintln e; return 2
  | _ => IO.eprintln Driver.usage; return 2
