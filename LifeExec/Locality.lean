import LifeExec.Basic

/-!
# Locality lemmas (L1–L3)
-/

namespace Life

theorem mem_offsets_near {d : Cell} (h : d ∈ offsets) : Near 1 (shift c d) c := by
  simp [offsets] at h
  rcases h with h | h | h | h | h | h | h | h <;> subst h <;> simp [Near, shift] <;> omega

theorem neighbors_pos {A : Board} {c : Cell} (h : 0 < neighbors A c) :
    ∃ d ∈ offsets, A (shift c d) = true := by
  simpa [neighbors, List.countP_pos_iff] using h

/-- The empty board stays empty. -/
theorem step_isEmpty {A : Board} (h : IsEmpty A) : IsEmpty (step A) := by
  intro c
  have hn : neighbors A c = 0 := by
    simp only [neighbors, List.countP_eq_zero]
    intro d _; simp [h (shift c d)]
  simp [step, hn, h c]

theorem gen_isEmpty {A : Board} (h : IsEmpty A) : ∀ n, IsEmpty (gen n A)
  | 0 => h
  | n + 1 => gen_isEmpty (step_isEmpty h) n

theorem gen_succ' (n : Nat) (A : Board) : gen (n + 1) A = step (gen n A) := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => exact ih (step A)

/-- Once empty, always empty: dying by generation `n ≤ m` means empty at `m`. -/
theorem isEmpty_mono {A : Board} {n m : Nat} (hnm : n ≤ m) (h : IsEmpty (gen n A)) :
    IsEmpty (gen m A) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k with
  | zero => simpa using h
  | succ k ih => rw [← Nat.add_assoc, gen_succ']; exact step_isEmpty (ih (by omega))

/-- **L1** (births are local): a live cell after one step is within distance 1 of a
live cell before it. -/
theorem step_local {A : Board} {c : Cell} (h : step A c = true) :
    ∃ a, A a = true ∧ Near 1 a c := by
  by_cases hc : A c = true
  · exact ⟨c, hc, by simp [Near]⟩
  · have : 0 < neighbors A c := by
      simp only [step, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
      omega
    obtain ⟨d, hd, hA⟩ := neighbors_pos this
    exact ⟨_, hA, mem_offsets_near hd⟩

/-- If `B` is dead on the whole 3×3 block around `c`, then `B` does not affect `c`. -/
theorem step_union_of_dead {A B : Board} {c : Cell}
    (hB : ∀ a, Near 1 a c → B a = false) :
    step (union A B) c = step A c ∧ step B c = false := by
  constructor
  · have hn : neighbors (union A B) c = neighbors A c := by
      apply List.countP_congr
      intro d hd
      simp [union, hB _ (mem_offsets_near hd)]
    have hc : union A B c = A c := by simp [union, hB c (by simp [Near])]
    simp [step, hn, hc]
  · cases h : step B c
    · rfl
    · obtain ⟨a, ha, hn⟩ := step_local h
      simp [hB a hn] at ha

/-- **L2** (separated parts evolve independently). -/
theorem step_union {A B : Board} (h : Separated A B) :
    step (union A B) = union (step A) (step B) := by
  funext c
  by_cases hB : ∀ a, Near 1 a c → B a = false
  · obtain ⟨h1, h2⟩ := step_union_of_dead (A := A) hB
    simp [union, h1, h2]
  · -- some cell of `B` is within 1 of `c`, so `A` is dead around `c`
    have hA : ∀ a, Near 1 a c → A a = false := by
      intro a ha
      apply Bool.eq_false_iff.mpr
      intro hAa
      apply hB
      intro b hb
      apply Bool.eq_false_iff.mpr
      intro hBb
      exact h a b hAa hBb (by simp only [Near] at *; omega)
    have hU : union A B = union B A := by funext x; simp [union, Bool.or_comm]
    obtain ⟨h1, h2⟩ := step_union_of_dead (A := B) hA
    simp [union, hU ▸ h1, h2]

end Life
