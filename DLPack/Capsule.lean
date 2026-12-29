import Std

/-!
A trace concerns ONE Python DLPack capsule. It begins just after export.
Consume and rename are one atomic event. Destructors are atomic except for
a separately observable callback immediately after a releasing destructor.
We model the obligation to call a non-null managed-tensor deleter, independent
of ownership and lifetime of the producer's original allocation.
-/

namespace DLPack.Capsule

inductive Event
  | consume | dropCapsule | read | dropOwner | deleter
  deriving Repr, DecidableEq, Inhabited

inductive Phase
  | fresh
  | adopted       -- renamed capsule and consumer owner are both alive
  | detached      -- only the consumer owner remains
  | dueWithShell  -- consumer dropped, callback expected, renamed capsule alive
  | due           -- last object dropped, callback expected
  | shell         -- renamed capsule remains, callback obligation discharged
  | closed
  deriving Repr, DecidableEq

def step (callback : Bool) : Phase → Event → Option Phase
  | .fresh, .consume => some .adopted
  | .fresh, .dropCapsule => some (if callback then .due else .closed)
  | .adopted, .dropCapsule => some .detached
  | .adopted, .read => some .adopted
  | .adopted, .dropOwner => some (if callback then .dueWithShell else .shell)
  | .detached, .read => some .detached
  | .detached, .dropOwner => some (if callback then .due else .closed)
  | .dueWithShell, .deleter => if callback then some .shell else none
  | .due, .deleter => if callback then some .closed else none
  | .shell, .dropCapsule => some .closed
  | _, _ => none

inductive Result
  | ok (finish : Phase)
  | failed (atIndex : Nat) (before : Phase)
  deriving Repr, DecidableEq

/-- The caller may explicitly permit a valid but unfinished prefix. -/
def Result.accepted (r : Result) (allowPrefix : Bool) : Bool :=
  match r with
  | .failed .. => false
  | .ok finish => finish == .closed || allowPrefix

def run (cb : Bool) (s : Phase) : List Event → Result
  | [] => .ok s
  | e :: es =>
    match step cb s e with
    | none => .failed 0 s
    | some t =>
      match run cb t es with
      | .failed k u => .failed (k+1) u
      | .ok u => .ok u

theorem run_ok {cb : Bool} {s u : Phase} {e : Event} {es : List Event} :
    run cb s (e :: es) = .ok u ↔
      ∃ t, step cb s e = some t ∧ run cb t es = .ok u := by
  cases h : step cb s e with
  | none => simp [run, h]
  | some t => cases hh : run cb t es <;> simp [run, h, hh]

theorem failure_at {cb : Bool} {s u : Phase} {es : List Event} {k : Nat}
    (h : run cb s es = .failed k u) :
    run cb s (es.take k) = .ok u ∧ ∃ e, es[k]? = some e ∧ step cb u e = none := by
  induction es generalizing s k with
  | nil => contradiction
  | cons e es ih =>
    cases hstep : step cb s e with
    | none =>
      simp [run, hstep] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, e, rfl, hstep⟩
    | some t =>
      cases hrun : run cb t es with
      | ok _ => simp [run, hstep, hrun] at h
      | failed i before =>
        simp [run, hstep, hrun] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ht, e', hi, hs⟩ := ih hrun
        exact ⟨run_ok.mpr ⟨t, hstep, ht⟩, e', hi, hs⟩

def live : Phase → Nat
  | .adopted | .detached => 1
  | _ => 0

def spent : Phase → Nat
  | .fresh => 0
  | _ => 1

def dropped : Phase → Nat
  | .detached | .due | .closed => 1
  | _ => 0

def called (cb : Bool) : Phase → Nat
  | .shell | .closed => if cb then 1 else 0
  | _ => 0

theorem read_live {cb : Bool} {s t : Phase} (h : step cb s .read = some t) :
    live s = 1 ∧ s = t := by
  cases s <;> simp_all [step, live]

/-- Track the observed events, rather than trusting a final state's label. -/
structure Counted (cb : Bool) (s t : Phase) (es : List Event) : Prop where
  adoption : spent s + es.count .consume ≤ spent t
  owner : live s + es.count .consume = live t + es.count .dropOwner
  capsule : dropped s + es.count .dropCapsule = dropped t
  callback : called cb s + es.count .deleter = called cb t

theorem step_counted {cb : Bool} {s t : Phase} {e : Event} (h : step cb s e = some t) :
    Counted cb s t [e] := by
  cases s <;> cases e <;> cases cb <;> simp [step] at h <;> subst t <;>
    constructor <;> decide

theorem counted {cb : Bool} {s t : Phase} {es : List Event} (h : run cb s es = .ok t) :
    Counted cb s t es := by
  induction es generalizing s with
  | nil =>
    cases h
    constructor <;> simp
  | cons e es ih =>
    obtain ⟨u, hu, ht⟩ := run_ok.mp h
    obtain ⟨a, b, c, d⟩ := step_counted hu
    obtain ⟨w, x, y, z⟩ := ih ht
    constructor <;> simp only [List.count_cons, List.count_nil] at * <;> omega

theorem at_most_once {cb : Bool} {t : Phase} {es : List Event}
    (h : run cb .fresh es = .ok t) :
    es.count .consume ≤ 1 ∧ es.count .dropOwner ≤ 1 ∧ es.count .deleter ≤ 1 := by
  obtain ⟨a,b,_,d⟩ := counted h
  have use : spent t ≤ 1 := by cases t <;> decide
  have once : called cb t ≤ 1 := by cases t <;> cases cb <;> decide
  change 0 + es.count .consume ≤ spent t at a
  change 0 + es.count .consume = live t + es.count .dropOwner at b
  change 0 + es.count .deleter = called cb t at d
  omega

theorem due_only_if_callback {cb : Bool} {t : Phase} {es : List Event}
    (h : run cb .fresh es = .ok t) (hd : t = .due) : cb = true := by
  subst t
  suffices ∀ (s : Phase) (xs : List Event), run false s xs = .ok .due → s = .due by
    cases cb with
    | true => rfl
    | false => cases this .fresh es h
  intro s xs h'
  induction xs generalizing s with
  | nil => cases h'; rfl
  | cons e es ih =>
    obtain ⟨u, hu, ht⟩ := run_ok.mp h'
    have he := ih _ ht
    subst u
    cases s <;> cases e <;> contradiction

theorem closed_iff_counts {cb : Bool} {t : Phase} {es : List Event}
    (h : run cb .fresh es = .ok t) :
    t = .closed ↔ es.count .dropCapsule = 1 ∧ es.count .consume = es.count .dropOwner ∧
      es.count .deleter = if cb then 1 else 0 := by
  obtain ⟨_,b,c,d⟩ := counted h
  have due := due_only_if_callback h
  cases t <;> cases cb <;> simp_all [live, called, dropped] <;> omega

end DLPack.Capsule
