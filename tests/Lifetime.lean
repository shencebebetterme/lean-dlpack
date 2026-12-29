import DLPack.Lifetime

/-!
Counts alone cannot distinguish these histories. Refute each one from a
public property, independently of the diagnostic and the converse theorem.
-/

open DLPack.Lifetime

private def discarded : Trace := ⟨.uint16, [1], [.destroy false, .release]⟩
private def premature : Trace := ⟨.uint16, [1], [.release, .destroy false]⟩

example : SafeBatch [discarded] := sound (by decide +kernel)

example : check [premature] = some ⟨0, 0, .early_release⟩ := by decide +kernel

example : ¬ SafeBatch [premature] := by
  intro safe
  have due := (safe premature List.mem_cons_self).cause [] [.destroy false] rfl
  exact absurd due (by decide +kernel)

private def late : Trace := ⟨.bfloat16, [1], [.destroy false, .release, .refused]⟩

example : check [late] = some ⟨0, 2, .import_after_destroy⟩ := by decide +kernel

example : ¬ Safe late := by
  intro safe
  exact safe.beforeDestroy [.destroy false, .release] .refused [] rfl (.inr rfl) (.inl (by simp))

private def renamed : Trace :=
  ⟨.uint16, [1], [.destroy true, .adopt true, .drop ⟨0, 0⟩, .release]⟩

example : check [renamed] = some ⟨0, 0, .capsule_name⟩ := by decide +kernel

example : ¬ Safe renamed := by
  intro safe
  have prior := (safe.rename [] true [.adopt true, .drop ⟨0, 0⟩, .release] rfl).mp rfl
  exact absurd prior (by decide +kernel)

-- Storage 7 differs from all prior allocations but its creator has ID 1.
private def mislabeled : Trace :=
  ⟨.uint16, [1], [.adopt true, .copy ⟨0, 0⟩ ⟨1, 7⟩, .drop ⟨0, 0⟩, .release,
    .drop ⟨1, 7⟩, .destroy true]⟩

example : check [mislabeled] = some ⟨0, 1, .copy_storage⟩ := by decide +kernel

example : ¬ Safe mislabeled := by
  intro safe
  have label := safe.copyLabel ⟨0, 0⟩ ⟨1, 7⟩ (by decide +kernel)
  exact absurd label (by decide +kernel)

-- The converse also handles a fault at a later session's terminal cut.
private def pending : Trace := ⟨.uint16, [1], [.refused, .destroy false]⟩

example : ¬ SafeBatch [discarded, pending] := by
  rw [← check_iff]
  decide +kernel
