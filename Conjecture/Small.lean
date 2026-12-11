import LifeExec.Locality

/-!
# L3: clusters of at most two cells vanish

A cell has at most `|S|` live neighbours in `ofList S`, and at most `|S| - 1` if it is
itself alive. Hence a pattern of ≤ 2 cells has no births and no survivors.
-/

namespace Life

/-- Counting through an injective map: at most `|S|` elements of a duplicate-free list
land in `S`. -/
theorem countP_contains_le {f : Cell → Cell} (hf : ∀ x y, f x = f y → x = y) :
    ∀ (l S : List Cell), l.Nodup → l.countP (fun d => S.contains (f d)) ≤ S.length
  | [], _, _ => by simp
  | d :: l, S, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hdl, hnd⟩ := hnd
    rw [List.countP_cons]
    by_cases h : f d ∈ S
    · have hcongr : l.countP (fun x => S.contains (f x)) =
          l.countP (fun x => (S.erase (f d)).contains (f x)) := by
        apply List.countP_congr
        intro x hx
        have hne : f x ≠ f d := fun he => hdl (hf _ _ he ▸ hx)
        simp [List.mem_erase_of_ne hne]
      have ih := countP_contains_le hf l (S.erase (f d)) hnd
      have hlen := List.length_erase_of_mem h
      have hpos : 0 < S.length := List.length_pos_of_mem h
      simp only [List.contains_iff_mem, h, ite_true]
      omega
    · have ih := countP_contains_le hf l S hnd
      simp only [List.contains_iff_mem, h, ite_false]
      omega

theorem offsets_nodup : offsets.Nodup := by decide

theorem shift_inj (c : Cell) : ∀ x y, shift c x = shift c y → x = y := by
  intro ⟨x1, x2⟩ ⟨y1, y2⟩ h
  simp only [shift, Prod.mk.injEq] at h
  simp only [Prod.mk.injEq]; omega

theorem shift_ne_self {c d : Cell} (hd : d ∈ offsets) : shift c d ≠ c := by
  simp [offsets] at hd
  obtain ⟨c1, c2⟩ := c
  rcases hd with h | h | h | h | h | h | h | h <;> subst h <;> simp [shift] <;> omega

theorem neighbors_ofList_le (S : List Cell) (c : Cell) :
    neighbors (ofList S) c ≤ S.length :=
  countP_contains_le (shift_inj c) offsets S offsets_nodup

theorem neighbors_ofList_lt_of_mem {S : List Cell} {c : Cell} (hc : c ∈ S) :
    neighbors (ofList S) c + 1 ≤ S.length := by
  have hcongr : neighbors (ofList S) c =
      offsets.countP (fun d => (S.erase c).contains (shift c d)) := by
    apply List.countP_congr
    intro d hd
    simp [ofList, List.mem_erase_of_ne (shift_ne_self hd)]
  have := countP_contains_le (shift_inj c) offsets (S.erase c) offsets_nodup
  have hlen := List.length_erase_of_mem hc
  have hpos : 0 < S.length := List.length_pos_of_mem hc
  omega

/-- **L3** a pattern of at most two cells is empty after one step. -/
theorem step_small {S : List Cell} (hS : S.length ≤ 2) : IsEmpty (step (ofList S)) := by
  intro c
  by_cases hc : c ∈ S
  · have := neighbors_ofList_lt_of_mem hc
    simp only [step, Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff]
    omega
  · have := neighbors_ofList_le S c
    have hc' : ofList S c = false := by simp [ofList, hc]
    simp only [step, hc', Bool.and_false, Bool.or_false, beq_eq_false_iff_ne]
    omega

/-- **L3 with context**: a separated cluster of ≤ 2 cells has no effect after one step. -/
theorem step_union_small {S : List Cell} {B : Board} (hS : S.length ≤ 2)
    (h : Separated (ofList S) B) : step (union (ofList S) B) = step B := by
  rw [step_union h]
  funext c
  simp [union, step_small hS c]

end Life
