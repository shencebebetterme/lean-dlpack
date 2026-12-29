import Std

/-!
A complete, serial observation of one exported CPU DLManagedTensorVersioned
with a non-null deleter. Handle 0 is the consumer's original borrowed array.
Each later handle has a fresh ID. An allocation is labelled by the ID of
its creator, so allocation 0 denotes the borrowed DLPack storage even after
the original array has been dropped. Only whole-array operations are modelled.
-/

namespace DLPack.Lifetime

structure Handle where
  id : Nat
  storage : Nat
  deriving Repr, DecidableEq

inductive Scalar
  | uint16 | bfloat16
  deriving Repr, DecidableEq

inductive Event
  /-- A successful rename. Did the returned array use the original pointer? -/
  | adopt (sameData : Bool)
  /-- A failed import left the unconsumed capsule fresh. -/
  | refused
  /-- Requested operation and observed identities of the source and result. -/
  | alias (src dst : Handle)
  | copy (src dst : Handle)
  | read (h : Handle) (words : List Nat)
  | drop (h : Handle)
  /-- Name seen by the producer's capsule destructor. -/
  | destroy (used : Bool)
  /-- A call to the managed-tensor deleter. -/
  | release
  deriving Repr, DecidableEq

structure Trace where
  dtype : Scalar
  words : List Nat
  events : List Event
  deriving Repr, DecidableEq

def Event.grant : Event → Option Handle
  | .adopt _ => some ⟨0, 0⟩
  | .alias _ h | .copy _ h => some h
  | _ => none

def Event.access : Event → Option Handle
  | .alias h _ | .copy h _ | .read h _ => some h
  | _ => none

def grants (xs : List Event) := xs.filterMap Event.grant

def ids (xs : List Event) := (grants xs).map Handle.id

abbrev Live (p : List Event) (h : Handle) : Prop :=
  h ∈ grants p ∧ Event.drop h ∉ p

abbrev ShellGone (p : List Event) : Prop :=
  Event.destroy false ∈ p ∨ Event.destroy true ∈ p

abbrev Offered (p : List Event) : Prop :=
  Event.adopt true ∈ p ∨ Event.refused ∈ p

abbrev Retired (p : List Event) : Prop :=
  ∀ h ∈ grants p, h.storage = 0 → Event.drop h ∈ p

/-- Under the synchronous callback policy the very next event must be
release once either the fresh shell or the last borrowed reference is gone. -/
abbrev Due (p : List Event) : Prop :=
  Event.release ∉ p ∧ (Event.destroy false ∈ p ∨ Event.adopt true ∈ p) ∧ Retired p

inductive Fault
  | duplicate_import | import_after_destroy | unexpected_copy | unsupported_adoption
  | duplicate_destroy | capsule_name | duplicate_release | early_release | missing_release
  | dead_parent | reused_id | alias_detached | copy_aliases_parent | copy_storage
  | dead_read | changed_words | dead_drop | missing_destroy | live_handle
  deriving Repr, DecidableEq

structure Issue where
  session : Nat
  index : Nat
  fault : Fault
  deriving Repr, DecidableEq

def localCheck (t : Trace) (p : List Event) : Event → Option Fault
  | .adopt same =>
    if Offered p then some .duplicate_import
    else if ShellGone p then some .import_after_destroy
    else if same = false then some .unexpected_copy
    else if t.dtype ≠ .uint16 then some .unsupported_adoption
    else none
  | .refused =>
    if Offered p then some .duplicate_import
    else if ShellGone p then some .import_after_destroy
    else none
  | .destroy used =>
    if ShellGone p then some .duplicate_destroy
    else if used = decide (Event.adopt true ∈ p) then none else some .capsule_name
  | .release =>
    if Event.release ∈ p then some .duplicate_release
    else if Due p then none else some .early_release
  | .alias src dst =>
    if ¬ Live p src then some .dead_parent
    else if dst.id ∈ ids p then some .reused_id
    else if dst.storage ≠ src.storage then some .alias_detached
    else none
  | .copy src dst =>
    if ¬ Live p src then some .dead_parent
    else if dst.id ∈ ids p then some .reused_id
    else if dst.storage = dst.id then none
    else if dst.storage = src.storage then some .copy_aliases_parent
    else some .copy_storage
  | .read h words =>
    if ¬ Live p h then some .dead_read
    else if words ≠ t.words then some .changed_words
    else none
  | .drop h =>
    if Live p h then none else some .dead_drop

def step (t : Trace) (p : List Event) (e : Event) : Option Fault :=
  if e ≠ .release ∧ Due p then some .missing_release else localCheck t p e

def finish (p : List Event) : Option Fault :=
  if Due p then some .missing_release
  else if ¬ ShellGone p then some .missing_destroy
  else if ∃ h ∈ grants p, Event.drop h ∉ p then some .live_handle
  else none

/-- Record the first failure, counting both sessions and events from zero.
A terminal issue is reported just beyond the last event. -/
def scan (i : Nat) (t : Trace) (p : List Event) : List Event → Option Issue
  | [] => (finish p).map (Issue.mk i p.length)
  | e :: es =>
    match step t p e with
    | some err => some ⟨i, p.length, err⟩
    | none => scan i t (p ++ [e]) es

def checkFrom (i : Nat) : List Trace → Option Issue
  | [] => none
  | t :: ts =>
    match scan i t [] t.events with
    | none => checkFrom (i + 1) ts
    | some err => some err

def check (ts : List Trace) := checkFrom 0 ts

/-- The source of a read, alias or copy exists at precisely this access.
A managed read must precede the callback. Independent reads need only a
live local handle and may follow the callback. -/
structure Interval (p q : List Event) (h : Handle) : Prop where
  adoption : Event.adopt true ∈ p
  created : (grants p).count h = 1
  stillLive : Event.drop h ∉ p
  disposed : q.count (.drop h) = 1
  borrowed : h.storage = 0 → Event.release ∉ p ∧ Event.release ∈ q

/-- Properties of the observed history, independent of the scanner's outcome. -/
structure Safe (t : Trace) : Prop where
  once : t.events.count .release = 1
  single : t.events.count (.adopt true) + t.events.count .refused ≤ 1 ∧
    Event.adopt false ∉ t.events
  scalar : Event.adopt true ∈ t.events → t.dtype = .uint16
  beforeDestroy : ∀ p e q, t.events = p ++ e :: q →
    e = .adopt true ∨ e = .refused → ¬ShellGone p
  shell : t.events.count (.destroy true) + t.events.count (.destroy false) = 1
  transfer : Event.destroy true ∈ t.events ↔ Event.adopt true ∈ t.events
  rename : ∀ p used q, t.events = p ++ .destroy used :: q →
    (used = true ↔ Event.adopt true ∈ p)
  failure : Event.refused ∈ t.events →
    Event.adopt true ∉ t.events ∧ Event.destroy false ∈ t.events
  unique : (ids t.events).Nodup
  balanced : ∀ h ∈ grants t.events, t.events.count (.drop h) = 1
  disposal : ∀ p h q, t.events = p ++ .drop h :: q → Interval p (.drop h :: q) h
  noEarly : ∀ p q, t.events = p ++ .release :: q →
    ∀ h ∈ grants t.events, h.storage = 0 → Event.drop h ∈ p
  cause : ∀ p q, t.events = p ++ .release :: q → Due p
  prompt : ∀ p q, t.events = p ++ q → Due p → ∃ rest, q = .release :: rest
  access : ∀ p e q h, t.events = p ++ e :: q → e.access = some h → Interval p q h
  values : ∀ h ws, Event.read h ws ∈ t.events → ws = t.words
  shared : ∀ a b, Event.alias a b ∈ t.events → b.storage = a.storage
  copyLabel : ∀ a b, Event.copy a b ∈ t.events → b.storage = b.id
  fresh : ∀ p a b q, t.events = p ++ .copy a b :: q →
    b.storage ≠ 0 ∧ ∀ h ∈ grants p, b.storage ≠ h.storage
  separate : ∀ a b, Event.copy a b ∈ t.events → b.storage ≠ a.storage

def SafeBatch (ts : List Trace) : Prop := ∀ t ∈ ts, Safe t

section Proofs

variable {t : Trace} {p q : List Event} {e : Event} {a b : Handle} {i : Nat}

private theorem adopt_ok {same : Bool} (h : localCheck t p (.adopt same) = none) :
    ¬Offered p ∧ ¬ShellGone p ∧ same = true ∧ t.dtype = .uint16 := by
  grind only [localCheck]

private theorem refuse_ok (h : localCheck t p .refused = none) :
    ¬Offered p ∧ ¬ShellGone p := by
  grind only [localCheck]

private theorem destroy_ok {used : Bool} (h : localCheck t p (.destroy used) = none) :
    ¬ShellGone p ∧ (used = true ↔ Event.adopt true ∈ p) := by
  grind only [localCheck]

private theorem release_ok (h : localCheck t p .release = none) : Due p := by
  grind only [localCheck]

private theorem alias_ok (h : localCheck t p (.alias a b) = none) :
    Live p a ∧ b.id ∉ ids p ∧ b.storage = a.storage := by
  grind only [localCheck]

private theorem copy_ok (h : localCheck t p (.copy a b) = none) :
    Live p a ∧ b.id ∉ ids p ∧ b.storage = b.id := by
  grind only [localCheck]

private theorem read_ok {ws : List Nat} (h : localCheck t p (.read a ws) = none) :
    Live p a ∧ ws = t.words := by
  grind only [localCheck]

private theorem drop_ok (h : localCheck t p (.drop a) = none) : Live p a := by
  grind only [localCheck]

private theorem finish_ok (h : finish p = none) :
    ¬Due p ∧ ShellGone p ∧ ∀ a ∈ grants p, Event.drop a ∈ p := by
  unfold finish at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact ⟨by assumption, Decidable.of_not_not (by assumption), by simp_all⟩

/-- A storage label is always one of the issued IDs, even if its original
creator has gone away. Release is irreversible for the borrowed family. -/
private structure Prefix (p : List Event) : Prop where
  unique : (ids p).Nodup
  ancestry : ∀ h ∈ grants p, Event.adopt true ∈ p ∧ h.storage ∈ ids p
  cause : Event.release ∈ p → Event.destroy false ∈ p ∨ Event.adopt true ∈ p
  retired : Event.release ∈ p → Retired p

private theorem empty_prefix : Prefix [] := by
  constructor <;> simp [ids, grants]

private theorem root_id (ha : Event.adopt true ∈ p) : 0 ∈ ids p :=
  List.mem_map.mpr ⟨⟨0, 0⟩, List.mem_filterMap.mpr ⟨_, ha, rfl⟩, rfl⟩

private theorem copy_fresh (inv : Prefix p) (ok : localCheck t p (.copy a b) = none) :
    b.storage ≠ 0 ∧ ∀ h ∈ grants p, b.storage ≠ h.storage := by
  obtain ⟨src, fresh, tag⟩ := copy_ok ok
  rw [tag]
  constructor
  · intro eq
    exact fresh (eq.symm ▸ root_id (inv.ancestry _ src.1).1)
  · intro h member eq
    exact fresh (eq.symm ▸ (inv.ancestry h member).2)

private theorem grant_facts (inv : Prefix p) (ok : localCheck t p e = none)
    (birth : e.grant = some b) :
    b.id ∉ ids p ∧ Event.adopt true ∈ p ++ [e] ∧
    (b.storage ∈ ids p ∨ b.storage = b.id) ∧
    (Event.release ∈ p ++ [e] → b.storage ≠ 0) := by
  cases e <;> simp only [Event.grant, Option.some.injEq, reduceCtorEq] at birth
  case adopt same =>
    subst b
    obtain ⟨unoffered, shell, rfl, _⟩ := adopt_ok ok
    refine ⟨?_, by simp, Or.inr rfl, ?_⟩
    · intro issued
      obtain ⟨h, mem, _⟩ := List.mem_map.mp issued
      exact unoffered (.inl (inv.ancestry h mem).1)
    · intro released
      simp at released
      rcases inv.cause released with gone | adopted
      · exact absurd (.inl gone) shell
      · exact absurd (.inl adopted) unoffered
  case alias src dst =>
    subst b
    obtain ⟨live, fresh, shared⟩ := alias_ok ok
    obtain ⟨adopted, old⟩ := inv.ancestry src live.1
    refine ⟨fresh, List.mem_append_left _ adopted, .inl (shared.symm ▸ old), ?_⟩
    intro released zero
    simp at released
    exact live.2 (inv.retired released src live.1 (shared.symm.trans zero))
  case copy src dst =>
    subst b
    obtain ⟨live, fresh, tag⟩ := copy_ok ok
    exact ⟨fresh, List.mem_append_left _ (inv.ancestry src live.1).1,
      .inr tag, fun _ => (copy_fresh inv ok).1⟩

private theorem grant_cases (mem : a ∈ grants (p ++ [e])) :
    a ∈ grants p ∨ e.grant = some a := by
  simpa [grants, List.filterMap_append, List.mem_filterMap] using mem

private theorem extend (inv : Prefix p) (ok : localCheck t p e = none) :
    Prefix (p ++ [e]) := by
  have retained : ∀ n ∈ ids p, n ∈ ids (p ++ [e]) := by
    intro n mem
    simp only [ids, grants, List.filterMap_append, List.map_append]
    exact List.mem_append_left _ mem
  have released (hr : Event.release ∈ p ++ [e]) :
      (Event.destroy false ∈ p ∨ Event.adopt true ∈ p) ∧ Retired p := by
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with earlier | rfl
    · exact ⟨inv.cause earlier, inv.retired earlier⟩
    · exact (release_ok ok).2
  constructor
  · cases birth : e.grant with
    | none => simpa [ids, grants, birth] using inv.unique
    | some a =>
      have fresh := (grant_facts inv ok birth).1
      simp only [ids, grants, List.filterMap_append, List.filterMap_cons, birth,
        List.filterMap_nil, List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨inv.unique, by simp, ?_⟩
      intro x hx y hy
      obtain rfl := List.mem_singleton.mp hy
      exact fun eq => fresh (eq ▸ hx)
  · intro h mem
    rcases grant_cases mem with old | birth
    · obtain ⟨adopted, valid⟩ := inv.ancestry h old
      exact ⟨List.mem_append_left _ adopted, retained _ valid⟩
    · obtain ⟨_, adopted, tag, _⟩ := grant_facts inv ok birth
      refine ⟨adopted, ?_⟩
      rcases tag with old | new
      · exact retained _ old
      · rw [new]
        exact List.mem_map_of_mem mem
  · intro hr
    rcases (released hr).1 with shell | adopted
    · exact .inl (List.mem_append_left _ shell)
    · exact .inr (List.mem_append_left _ adopted)
  · intro hr h mem zero
    rcases grant_cases mem with old | birth
    · exact List.mem_append_left _ ((released hr).2 h old zero)
    · exact absurd zero ((grant_facts inv ok birth).2.2.2 hr)

private theorem advance (ok : scan i t p (e :: q) = none) :
    localCheck t p e = none ∧ (Due p → e = .release) ∧
    scan i t (p ++ [e]) q = none := by
  simp only [scan] at ok
  cases h : step t p e with
  | some err => simp [h] at ok
  | none =>
    simp only [h] at ok
    unfold step at h
    split at h
    · contradiction
    · rename_i timely
      exact ⟨h, fun due => Decidable.byContradiction (fun ne => timely ⟨ne, due⟩), ok⟩

private theorem cut {xs : List Event} (inv : Prefix p)
    (ok : scan i t p (xs ++ q) = none) :
    Prefix (p ++ xs) ∧ scan i t (p ++ xs) q = none := by
  induction xs generalizing p with
  | nil => simpa using And.intro inv ok
  | cons e xs ih =>
    obtain ⟨allowed, _, more⟩ := advance (e := e) (q := xs ++ q) ok
    simpa using ih (extend inv allowed) more

private theorem split_at (ok : scan i t [] t.events = none) (eq : t.events = p ++ q) :
    Prefix p ∧ scan i t p q = none := by
  rw [eq] at ok
  simpa using cut (xs := p) empty_prefix ok

private theorem local_at (ok : scan i t [] t.events = none) (eq : t.events = p ++ e :: q) :
    localCheck t p e = none :=
  (advance (split_at ok eq).2).1

private theorem closed (ok : scan i t [] t.events = none) :
    Prefix t.events ∧ finish t.events = none := by
  obtain ⟨inv, done⟩ := split_at ok (List.append_nil t.events).symm
  exact ⟨inv, by simpa [scan] using done⟩

private theorem at_most_one {xs : List Event}
    (unique : ∀ p q, xs = p ++ e :: q → e ∉ p) : xs.count e ≤ 1 := by
  by_cases mem : e ∈ xs
  · obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp mem
    have left := unique p q rfl
    have right : e ∉ q := by
      intro duplicate
      obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp duplicate
      exact unique (p ++ e :: u) v (by simp) (by simp)
    simp [List.count_append, List.count_eq_zero.mpr left, List.count_eq_zero.mpr right]
  · simp [List.count_eq_zero.mpr mem]

private theorem exclusive {xs : List Event} {x y : Event}
    (diff : x ≠ y)
    (left : ∀ p q, xs = p ++ x :: q → y ∉ p)
    (right : ∀ p q, xs = p ++ y :: q → x ∉ p)
    (mem : x ∈ xs) : y ∉ xs := by
  obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp mem
  intro other
  rcases List.mem_append.mp other with earlier | later
  · exact left p q rfl earlier
  rcases List.mem_cons.mp later with same | after
  · exact diff same.symm
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp after
  exact right (p ++ x :: u) v (by simp) (by simp)

private theorem shell_count (ok : scan i t [] t.events = none) :
    t.events.count (.destroy true) + t.events.count (.destroy false) = 1 := by
  have used := at_most_one (xs := t.events) (e := .destroy true)
    (fun _ _ eq prior => (destroy_ok (local_at ok eq)).1 (.inr prior))
  have fresh := at_most_one (xs := t.events) (e := .destroy false)
    (fun _ _ eq prior => (destroy_ok (local_at ok eq)).1 (.inl prior))
  have both := exclusive (xs := t.events) (x := .destroy true) (y := .destroy false)
    (by decide)
    (fun _ _ eq prior => (destroy_ok (local_at ok eq)).1 (.inl prior))
    (fun _ _ eq prior => (destroy_ok (local_at ok eq)).1 (.inr prior))
  rcases (finish_ok (closed ok).2).2.1 with h | h
  · have pos := List.count_pos_iff.mpr h
    have zero := List.count_eq_zero.mpr (fun yes => both yes h)
    omega
  · have pos := List.count_pos_iff.mpr h
    have zero := List.count_eq_zero.mpr (both h)
    omega

private theorem transfer (ok : scan i t [] t.events = none) :
    Event.destroy true ∈ t.events ↔ Event.adopt true ∈ t.events := by
  constructor
  · intro used
    obtain ⟨p, q, eq⟩ := List.mem_iff_append.mp used
    have adopted := (destroy_ok (local_at ok eq)).2.mp rfl
    exact eq ▸ List.mem_append_left _ adopted
  · intro adopted
    rcases (finish_ok (closed ok).2).2.1 with fresh | used
    · exact absurd fresh (exclusive (x := .adopt true) (y := .destroy false)
        (by decide)
        (fun _ _ eq prior => (adopt_ok (local_at ok eq)).2.1 (.inl prior))
        (fun _ _ eq prior => Bool.false_ne_true ((destroy_ok (local_at ok eq)).2.mpr prior))
        adopted)
    · exact used

private theorem once (ok : scan i t [] t.events = none) :
    t.events.count .release = 1 := by
  have le := at_most_one (xs := t.events) (e := .release)
    (fun _ _ eq => (release_ok (local_at ok eq)).1)
  have called : Event.release ∈ t.events := by
    obtain ⟨done, gone, dropped⟩ := finish_ok (closed ok).2
    apply Decidable.byContradiction
    intro missing
    apply done
    refine ⟨missing, ?_, fun h mem _ => dropped h mem⟩
    exact gone.imp_right (transfer ok).mp
  have pos := List.count_pos_iff.mpr called
  omega

private theorem balanced (ok : scan i t [] t.events = none) (h : Handle)
    (mem : h ∈ grants t.events) : t.events.count (.drop h) = 1 := by
  have le := at_most_one (xs := t.events) (e := .drop h)
    (fun _ _ eq => (drop_ok (local_at ok eq)).2)
  have pos := List.count_pos_iff.mpr ((finish_ok (closed ok).2).2.2 h mem)
  omega

/-- Quantifies over the entire trace, including any handle created after
the release. Such a handle necessarily belongs to independent storage. -/
private theorem no_early (ok : scan i t [] t.events = none)
    (eq : t.events = p ++ .release :: q)
    (h : Handle) (mem : h ∈ grants t.events) (zero : h.storage = 0) :
    Event.drop h ∈ p := by
  have dropped := (finish_ok (closed ok).2).2.2 h mem
  rw [eq] at dropped
  rcases List.mem_append.mp dropped with earlier | later
  · exact earlier
  obtain ⟨u, v, split⟩ := List.mem_iff_append.mp
    (show Event.drop h ∈ q by simpa using later)
  have atDrop : t.events = (p ++ .release :: u) ++ .drop h :: v := by simp [eq, split]
  have live := drop_ok (local_at ok atDrop)
  have retired := (split_at ok atDrop).1.retired (by simp)
  exact False.elim (live.2 (retired h live.1 zero))

private theorem from_live (ok : scan i t [] t.events = none) (eq : t.events = p ++ q)
    (live : Live p a) : Interval p q a := by
  have inv := (split_at ok eq).1
  have nodup : (grants p).Nodup :=
    (List.pairwise_map.mp inv.unique).imp fun ne same => ne (congrArg Handle.id same)
  have ever : a ∈ grants t.events := by
    rw [eq, grants, List.filterMap_append]
    exact List.mem_append_left _ live.1
  refine ⟨(inv.ancestry a live.1).1, by simp [nodup.count, live.1], live.2, ?_, ?_⟩
  · simpa [eq, List.count_append, List.count_eq_zero.mpr live.2] using balanced ok a ever
  · intro zero
    have notYet : Event.release ∉ p := fun hr => live.2 (inv.retired hr a live.1 zero)
    have called := List.count_pos_iff.mp (show 0 < t.events.count .release by rw [once ok]; decide)
    exact ⟨notYet, by simpa [eq, notYet] using called⟩

private theorem interval (ok : scan i t [] t.events = none) (eq : t.events = p ++ e :: q)
    (reads : e.access = some a) : Interval p q a := by
  have allowed := local_at ok eq
  have live : Live p a := by
    cases e <;> simp only [Event.access, Option.some.injEq, reduceCtorEq] at reads
    · subst a; exact (alias_ok allowed).1
    · subst a; exact (copy_ok allowed).1
    · subst a; exact (read_ok allowed).1
  obtain ⟨adoption, created, stillLive, disposed, borrowed⟩ := from_live ok eq live
  have keep : e ≠ .drop a := by intro he; subst e; contradiction
  have borrow : Event.release ≠ e := by intro he; subst e; contradiction
  exact ⟨adoption, created, stillLive, List.count_cons_of_ne keep ▸ disposed,
    fun zero => by simpa [borrow] using borrowed zero⟩

private theorem refused_not_adopted (ok : scan i t [] t.events = none) :
    Event.refused ∈ t.events → Event.adopt true ∉ t.events :=
  exclusive (x := .refused) (y := .adopt true) (by decide)
    (fun _ _ eq prior => (refuse_ok (local_at ok eq)).1 (.inl prior))
    (fun _ _ eq prior => (adopt_ok (local_at ok eq)).1 (.inr prior))

private theorem safe_trace (ok : scan i t [] t.events = none) : Safe t where
  once := once ok
  single := by
    constructor
    · by_cases refused : Event.refused ∈ t.events
      · rw [List.count_eq_zero.mpr (refused_not_adopted ok refused), Nat.zero_add]
        exact at_most_one (fun _ _ eq prior => (refuse_ok (local_at ok eq)).1 (.inr prior))
      · rw [List.count_eq_zero.mpr refused, Nat.add_zero]
        exact at_most_one (fun _ _ eq prior => (adopt_ok (local_at ok eq)).1 (.inl prior))
    · intro copied
      obtain ⟨_, _, eq⟩ := List.mem_iff_append.mp copied
      exact Bool.false_ne_true (adopt_ok (local_at ok eq)).2.2.1
  scalar := by
    intro consumed
    obtain ⟨_, _, eq⟩ := List.mem_iff_append.mp consumed
    exact (adopt_ok (local_at ok eq)).2.2.2
  beforeDestroy _ _ _ eq attempt := by
    rcases attempt with rfl | rfl
    · exact (adopt_ok (local_at ok eq)).2.1
    · exact (refuse_ok (local_at ok eq)).2
  shell := shell_count ok
  transfer := transfer ok
  rename _ _ _ eq := (destroy_ok (local_at ok eq)).2
  failure := by
    intro failed
    have noAdopt := refused_not_adopted ok failed
    exact ⟨noAdopt, ((finish_ok (closed ok).2).2.1).resolve_right (mt (transfer ok).mp noAdopt)⟩
  unique := (closed ok).1.unique
  balanced := balanced ok
  disposal _ _ _ eq := from_live ok eq (drop_ok (local_at ok eq))
  noEarly _ _ := no_early ok
  cause _ _ eq := release_ok (local_at ok eq)
  prompt pre post eq due := by
    cases post with
    | nil =>
      simp only [List.append_nil] at eq
      exact absurd (eq.symm ▸ due) (finish_ok (closed ok).2).1
    | cons next rest =>
      have mustRelease := (advance (split_at ok eq).2).2.1 due
      exact ⟨rest, by rw [mustRelease]⟩
  access _ _ _ _ := interval ok
  values _ _ read := by
    obtain ⟨_, _, eq⟩ := List.mem_iff_append.mp read
    exact (read_ok (local_at ok eq)).2
  shared _ _ alias := by
    obtain ⟨_, _, eq⟩ := List.mem_iff_append.mp alias
    exact (alias_ok (local_at ok eq)).2.2
  copyLabel _ _ copy := by
    obtain ⟨_, _, eq⟩ := List.mem_iff_append.mp copy
    exact (copy_ok (local_at ok eq)).2.2
  fresh _ _ _ _ eq := copy_fresh (split_at ok eq).1 (local_at ok eq)
  separate a _ made := by
    obtain ⟨_, _, eq⟩ := List.mem_iff_append.mp made
    have copied := local_at ok eq
    exact (copy_fresh (split_at ok eq).1 copied).2 a (copy_ok copied).1.1

private theorem all_safe {xs : List Trace} (ok : checkFrom i xs = none) :
    SafeBatch xs := by
  induction xs generalizing i with
  | nil => simp [SafeBatch]
  | cons t ts ih =>
    cases h : scan i t [] t.events with
    | some err => simp [checkFrom, h] at ok
    | none =>
      have tail : checkFrom (i + 1) ts = none := by simpa [checkFrom, h] using ok
      intro x mem
      rcases List.mem_cons.mp mem with rfl | other
      · exact safe_trace h
      · exact ih tail x other

/-- From the closed scanner verdict, derive access intervals, unique grants,
fresh storage for copies and an exactly-once callback after all borrows. -/
theorem sound {ts : List Trace} (ok : check ts = none) : SafeBatch ts :=
  all_safe ok

/-! ### Converse

Use only the public properties of the whole history to justify the next
event at an arbitrary cut. This also lets a diagnostic refute safety. -/

private theorem first_of_pair {x y : Event}
    (total : t.events.count x + t.events.count y ≤ 1)
    (eq : t.events = p ++ e :: q) (here : e = x ∨ e = y) :
    ¬ (x ∈ p ∨ y ∈ p) := by
  have positive (xs : List Event) (h : x ∈ xs ∨ y ∈ xs) :
      0 < xs.count x + xs.count y := by
    rcases h with h | h <;> have := List.count_pos_iff.mpr h <;> omega
  intro earlier
  have := positive p earlier
  have later := positive (e :: q) (by rcases here with rfl | rfl <;> simp)
  rw [eq, List.count_append, List.count_append] at total
  omega

private theorem Safe.new_id (safe : Safe t) (eq : t.events = p ++ e :: q)
    (birth : e.grant = some b) : b.id ∉ ids p := by
  have unique := safe.unique
  rw [eq, ids, grants, List.filterMap_append, List.filterMap_cons, birth,
    List.map_append, List.map_cons] at unique
  exact fun prior => (List.nodup_append.mp unique).2.2 _ prior _ List.mem_cons_self rfl

private theorem Interval.live (h : Interval p q a) : Live p a :=
  ⟨List.count_pos_iff.mp (by rw [h.created]; decide), h.stillLive⟩

private theorem Safe.permitted (safe : Safe t) (eq : t.events = p ++ e :: q) :
    localCheck t p e = none := by
  have present : e ∈ t.events := by rw [eq]; simp
  cases e with
  | adopt same =>
    cases same with
    | false => exact absurd present safe.single.2
    | true =>
      have first : ¬Offered p := first_of_pair safe.single.1 eq (.inl rfl)
      rw [localCheck, ite_eq_right first, ite_eq_right (safe.beforeDestroy _ _ _ eq (.inl rfl)),
        ite_eq_right (by decide), ite_eq_right (not_not_intro (safe.scalar present))]
  | refused =>
    have first : ¬Offered p := first_of_pair safe.single.1 eq (.inr rfl)
    rw [localCheck, ite_eq_right first, ite_eq_right (safe.beforeDestroy _ _ _ eq (.inr rfl))]
  | destroy used =>
    have first : ¬ShellGone p := by
      rw [ShellGone, or_comm]
      exact first_of_pair (Nat.le_of_eq safe.shell) eq (by cases used <;> simp)
    have name : used = decide (Event.adopt true ∈ p) :=
      Bool.eq_iff_iff.mpr (by simpa using safe.rename _ _ _ eq)
    rw [localCheck, ite_eq_right first, ite_eq_left name]
  | release =>
    have due := safe.cause _ _ eq
    rw [localCheck, ite_eq_right due.1, ite_eq_left due]
  | alias src dst =>
    have live : Live p src := (safe.access _ _ _ _ eq rfl).live
    have fresh : dst.id ∉ ids p := safe.new_id eq rfl
    rw [localCheck, ite_eq_right (not_not_intro live), ite_eq_right fresh,
      ite_eq_right (not_not_intro (safe.shared _ _ present))]
  | copy src dst =>
    have live : Live p src := (safe.access _ _ _ _ eq rfl).live
    have fresh : dst.id ∉ ids p := safe.new_id eq rfl
    rw [localCheck, ite_eq_right (not_not_intro live), ite_eq_right fresh, ite_eq_left (safe.copyLabel _ _ present)]
  | read h ws =>
    have live : Live p h := (safe.access _ _ _ _ eq rfl).live
    rw [localCheck, ite_eq_right (not_not_intro live), ite_eq_right (not_not_intro (safe.values _ _ present))]
  | drop h => rw [localCheck, ite_eq_left (safe.disposal _ _ _ eq).live]

private theorem Safe.closed (safe : Safe t) : finish t.events = none := by
  have called : Event.release ∈ t.events := List.count_pos_iff.mp (by rw [safe.once]; decide)
  have gone : ShellGone t.events := by
    apply Decidable.byContradiction
    intro absent
    have noShell := safe.shell
    rw [List.count_eq_zero.mpr (fun mem => absent (.inr mem)),
      List.count_eq_zero.mpr (fun mem => absent (.inl mem))] at noShell
    omega
  have dropped : ¬∃ h ∈ grants t.events, Event.drop h ∉ t.events := by
    rintro ⟨h, granted, missing⟩
    exact missing (List.count_pos_iff.mp (by rw [safe.balanced h granted]; decide))
  rw [finish, ite_eq_right (fun due => due.1 called), ite_eq_right (not_not_intro gone), ite_eq_right dropped]

private theorem Safe.scan_none (safe : Safe t) (eq : t.events = p ++ q) :
    scan i t p q = none := by
  induction q generalizing p with
  | nil =>
    rw [List.append_nil] at eq
    rw [scan, ← eq, safe.closed]
    rfl
  | cons e q ih =>
    have prompt : ¬ (e ≠ .release ∧ Due p) := by
      rintro ⟨ne, due⟩
      obtain ⟨_, next⟩ := safe.prompt _ _ eq due
      exact ne (List.cons.inj next).1
    rw [scan, step, ite_eq_right prompt, safe.permitted eq]
    exact ih (p := p ++ [e]) (by simp [eq])

private theorem SafeBatch.complete {ts : List Trace} (safe : SafeBatch ts) :
    checkFrom i ts = none := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    have scan_ok : scan i t [] t.events = none :=
      (safe t List.mem_cons_self).scan_none rfl
    rw [checkFrom, scan_ok]
    exact ih (fun x hx => safe x (List.mem_cons_of_mem _ hx))

/-- The public history properties characterize the complete typed profile.
In particular a failure of any of the scanner's checks contradicts safety. -/
theorem check_iff (ts : List Trace) : check ts = none ↔ SafeBatch ts :=
  ⟨sound, fun safe => safe.complete⟩

end Proofs
end DLPack.Lifetime
