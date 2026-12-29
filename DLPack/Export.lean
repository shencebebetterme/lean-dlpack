import DLPack.Exchange
import DLPack.Capsule

/-!
Standalone, editable Lean certificates. Export only typed values. Neither
JSON strings nor file paths are spliced into the generated Lean code.
-/
namespace DLPack.Export

private def header := "import DLPack\nopen DLPack\nnamespace Evidence\n" ++
  "set_option maxRecDepth 20000\nset_option maxHeartbeats 5000000\n\n"
private def check := " := by decide +kernel\n"
private def footer := "\n#print axioms decision\nend Evidence\n"

private def items (xs : List α) (render : α → String) : String :=
  "[" ++ String.intercalate ", " (xs.map render) ++ "]"

private def tupleOf (xs : List String) : String :=
  "⟨" ++ String.intercalate ", " xs ++ "⟩"

private def tensor (t : Tensor) : String :=
  tupleOf [tupleOf [toString t.dtype.code, toString t.dtype.bits, toString t.dtype.lanes],
    items t.dimensions (fun a => tupleOf [toString a.extent, toString a.stride]),
    toString t.dataOffset, toString t.byteOffset]

private def fault : Fault → String
  | .dtype => ".dtype"
  | .shape => ".shape"
  | .stride => ".stride"
  | .extent => ".extent"
  | .data => ".data"
  | .offset => ".offset"
  | .access ix => "(.access " ++ toString ix ++ ")"

def inspection (t : Tensor) (n : Nat) (idx : List Coord) : String := Id.run do
  let mut out := header ++ s!"def inputTensor : Tensor := {tensor t}\ndef capacity : Nat := {n}\n"
  out := out ++ "theorem decision : inputTensor.check capacity = "
  match t.check n with
  | none =>
    out := out ++ "none" ++ check ++
      "theorem safe : ∀ i, fits inputTensor.dimensions i →\n" ++
      "    0 ≤ inputTensor.address i ∧ inputTensor.address i + inputTensor.dtype.width ≤ capacity :=\n" ++
      "  ((Tensor.check_iff _ _).mp decision).2\n"
    if let some bad := idx.find? (fun i => !fits t.view.axes i) then
      out := out ++ s!"theorem badIndex : fits inputTensor.dimensions {bad} = false" ++ check
    else if !idx.isEmpty then
      let addresses := idx.map t.view.address
      out := out ++ s!"def indices : List Coord := {idx}\n" ++
        "theorem requested : indices.all (fits inputTensor.dimensions) = true ∧\n" ++
        s!"    indices.map inputTensor.address = {addresses}" ++ check ++
        "#print axioms requested\n"
  | some err =>
    out := out ++ s!"some {fault err}" ++ check
    if let .access ix := err then
      out := out ++ s!"def bad : Coord := {ix}\n" ++
        "theorem witness : fits inputTensor.dimensions bad ∧\n" ++
        "    (inputTensor.address bad < 0 ∨ (capacity : Int) < inputTensor.address bad + inputTensor.dtype.width) :=\n" ++
        "  Tensor.access_witness decision\n#print axioms witness\n"
  return out ++ footer

private def failure : Exchange.Error → String
  | .source e => "(.source " ++ fault e ++ ")"
  | .candidate e => "(.candidate " ++ fault e ++ ")"
  | .dtype => ".dtype"
  | .invalidSlice => ".invalidSlice"
  | .permutation => ".permutation"
  | .shapeMismatch => ".shapeMismatch"
  | .address ix => "(.address " ++ toString ix ++ ")"

def comparison (x : Exchange) : String := Id.run do
  let slices := items x.slices (fun s => tupleOf [toString s.first, toString s.count, toString s.step])
  let input := tupleOf [tensor x.source, tensor x.candidate, toString x.capacity, slices,
    toString x.order]
  let mut out := header ++ s!"def transfer : Exchange :=\n  {input}\n" ++
    "theorem decision : transfer.check = "
  match x.check with
  | none =>
    out := out ++ "none" ++ check ++
      "theorem allReads (i : Coord) (h : fits transfer.sliced.axes i) :\n" ++
      "    fits transfer.source.view.axes (Slice.source transfer.slices i) ∧\n" ++
      "    fits transfer.candidate.view.axes (gather transfer.order i) ∧\n" ++
      "    transfer.candidate.view.address (gather transfer.order i) =\n" ++
      "      transfer.source.view.address (Slice.source transfer.slices i) :=\n" ++
      "  Exchange.every_read decision h\n#print axioms allReads\n"
  | some err =>
    out := out ++ s!"some {failure err}" ++ check
    if let .address i := err then
      out := out ++ s!"def atIndex : Coord := {i}\n" ++
        "theorem witness : fits transfer.expected.axes atIndex ∧\n" ++
        "    fits transfer.candidate.view.axes atIndex ∧\n" ++
        "    transfer.expected.address atIndex ≠ transfer.candidate.view.address atIndex :=\n" ++
        "  Exchange.witness decision\n" ++
        s!"theorem offsets : transfer.expected.address atIndex = {x.expected.address i} ∧\n" ++
        s!"    transfer.candidate.view.address atIndex = {x.candidate.view.address i}" ++ check ++
        "#print axioms witness\n#print axioms offsets\n"
  return out ++ footer

open Capsule

private def event : Event → String
  | .consume => ".consume"
  | .dropCapsule => ".dropCapsule"
  | .read => ".read"
  | .dropOwner => ".dropOwner"
  | .deleter => ".deleter"

private def phase : Phase → String
  | .fresh => ".fresh"
  | .adopted => ".adopted"
  | .detached => ".detached"
  | .due => ".due"
  | .dueWithShell => ".dueWithShell"
  | .shell => ".shell"
  | .closed => ".closed"

def history (cb : Bool) (es : List Event) : String := Id.run do
  let mut out := header ++ "open DLPack.Capsule\n" ++
    s!"def callback : Bool := {cb}\ndef events : List Event := {items es event}\n" ++
    "theorem decision : run callback .fresh events = "
  match run cb .fresh es with
  | .ok s =>
    out := out ++ s!".ok {phase s}" ++ check ++
      "theorem unique : events.count .consume ≤ 1 ∧ events.count .dropOwner ≤ 1 ∧\n" ++
      "    events.count .deleter ≤ 1 := at_most_once decision\n"
    if s == .closed then
      out := out ++ "theorem complete : events.count .dropCapsule = 1 ∧\n" ++
        "    events.count .consume = events.count .dropOwner ∧\n" ++
        "    events.count .deleter = if callback then 1 else 0 :=\n" ++
        "  (closed_iff_counts decision).mp rfl\n#print axioms complete\n"
  | .failed k s =>
    out := out ++ s!".failed {k} {phase s}" ++ check ++
      s!"theorem firstFault : run callback .fresh (events.take {k}) = .ok {phase s} ∧\n" ++
      s!"    ∃ e, events[{k}]? = some e ∧ step callback {phase s} e = none :=\n" ++
      "  failure_at decision\n#print axioms firstFault\n"
  return out ++ footer

end DLPack.Export
