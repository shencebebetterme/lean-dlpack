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

def inspectTensor (x : Json) : Except String Verdict := do
  keys x ["mode", "allocation_bytes", "tensor", "indices"]
  let capacity : Nat ← field x "allocation_bytes"
  let t ← readTensor x "tensor"
  let indices : List Coord ← optional x "indices" []
  if let some e := t.check capacity then return tensorFault "tensor" t capacity e
  let mut addresses := #[]
  for ix in indices do
    unless fits t.view.axes ix do
      return reject "bad_index" [("index", toJson ix), ("shape", toJson (shape t.view.axes))]
    addresses := addresses.push (t.view.address ix)
  return accept (layout t.view ++ [("addresses", toJson addresses)])

def compareTensor (x : Json) : Except String Verdict := do
  keys x ["mode", "allocation_bytes", "source", "candidate", "slices", "order"]
  let capacity : Nat ← field x "allocation_bytes"
  let s ← readTensor x "source"
  let t ← readTensor x "candidate"
  let order : List Nat ← optional x "order" (List.range s.dimensions.length)
  let slices ← if (← x.getObj?).contains "slices" then do
      let raw : List Json ← field x "slices"
      raw.mapM parseSlice
    else pure (s.dimensions.map (fun a => Slice.mk 0 a.extent 1))
  if let some e := s.check capacity then return tensorFault "source" s capacity e
  if let some e := t.check capacity then return tensorFault "candidate" t capacity e
  if s.dtype != t.dtype then return reject "dtype_mismatch"
  unless Slice.valid s.view.axes slices do return reject "invalid_slice"
  let sliced := s.view.crop slices
  unless validOrder order sliced.axes.length do return reject "invalid_permutation"
  let expected := sliced.transpose order
  let fields := [("expected", Json.mkObj (layout expected)),
    ("candidate", Json.mkObj (layout t.view))]
  if expected.same t.view then return accept fields
  if shape expected.axes != shape t.view.axes then return reject "shape_mismatch" fields
  if let some ix := expected.difference? t.view then
    return reject "address_mismatch" (fields ++
      [("index", toJson ix), ("expected_address", toJson (expected.address ix)),
       ("candidate_address", toJson (t.view.address ix))])
  throw "inconsistent comparison status"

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

def traceCapsule (x : Json) : Except String Verdict := do
  keys x ["mode", "has_deleter", "events", "allow_prefix"]
  let cb : Bool ← field x "has_deleter"
  let allow : Bool ← optional x "allow_prefix" false
  let names : List String ← field x "events"
  if names.length > 4096 then throw "trace exceeds the CLI limit of 4096 events"
  let events ← names.mapM parseEvent
  match run cb .fresh events with
  | .failed k before =>
    return reject "invalid_transition" [("event_index", toJson k), ("event", toJson names[k]?),
      ("phase", toJson (phaseName before))]
  | .ok finish =>
    let final := finish == .closed
    let fields := [("phase", toJson (phaseName finish)), ("complete", toJson final),
      ("consumes", toJson (events.count .consume)), ("releases", toJson (events.count .dropOwner)),
      ("deleter_calls", toJson (events.count .deleter))]
    if !final && !allow then return reject "unfinished" fields
    return accept fields

def process (str : String) : Except String Verdict := do
  let x ← Json.parse str
  let mode : String ← field x "mode"
  match mode with
  | "inspect" => inspectTensor x
  | "compare" => compareTensor x
  | "capsule" => traceCapsule x
  | _ => throw "mode must be inspect, compare or capsule"

def write (str : String) : IO UInt32 := do
  match process str with
  | .ok v =>
    IO.println v.json.compress
    return if v.valid then 0 else 1
  | .error msg =>
    IO.println (reject "input" [("message", toJson msg)]).json.compress
    return 2

def usage : String :=
  "Usage: dlpack-check [FILE]\nRead one JSON object from FILE or JSON lines from stdin.\n" ++
  "Modes: inspect, compare, capsule. See examples/ for inputs.\n" ++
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
  | [path] =>
    try Driver.write (← IO.FS.readFile path)
    catch e => IO.eprintln e; return 2
  | _ => IO.eprintln Driver.usage; return 2
