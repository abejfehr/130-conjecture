import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Conjecture.Small

/-!
# L4: reduction to clusters

The *clusters* of a finite pattern `S` are the connected components of the graph joining
distinct live cells at Chebyshev distance `≤ 2`. Distinct clusters are `≥ 3` apart.

Main results:
* `step_eq_step_big`: one step of `S` equals one step of `big S`, the union of the
  clusters with `≥ 3` cells (small clusters vanish, L3).
* `big_cases`: if `|S| ≤ 7`, then `big S` is empty, a single cluster of `3..7` cells,
  or two separated clusters of sizes `3 + 3` or `3 + 4`.
-/

namespace Life

open Finset

/-- The board whose live cells are exactly `S`. -/
def ofFinset (S : Finset Cell) : Board := fun c => decide (c ∈ S)

@[simp] theorem ofFinset_apply (S : Finset Cell) (c : Cell) : ofFinset S c = decide (c ∈ S) :=
  rfl

theorem ofFinset_eq_ofList (S : Finset Cell) : ofFinset S = ofList S.toList := by
  funext c; simp [ofFinset, ofList]

theorem ofList_eq_ofFinset (S : List Cell) : ofList S = ofFinset S.toFinset := by
  funext c; simp [ofFinset, ofList]

theorem Near.symm {r : Int} {a b : Cell} (h : Near r a b) : Near r b a := by
  simp only [Near] at *; omega

theorem near_two_of_near_one {a b c : Cell} (ha : Near 1 a c) (hb : Near 1 b c) :
    Near 2 a b := by
  simp only [Near] at *; omega

/-- **Locality**: `step` at `c` depends only on the 3×3 block around `c`. -/
theorem step_congr {A B : Board} {c : Cell} (h : ∀ x, Near 1 x c → A x = B x) :
    step A c = step B c := by
  have hn : neighbors A c = neighbors B c := by
    apply List.countP_congr
    intro d hd
    rw [h _ (mem_offsets_near hd)]
  have hc : A c = B c := h c (by simp [Near])
  simp [step, hn, hc]

/-- A board that is dead on the 3×3 block around `c` stays dead at `c`. -/
theorem step_eq_false_of_dead {A : Board} {c : Cell} (h : ∀ x, Near 1 x c → A x = false) :
    step A c = false := by
  cases hs : step A c
  · rfl
  · obtain ⟨a, ha, hn⟩ := step_local hs
    simp [h a hn] at ha

/-- L3 for finsets. -/
theorem step_small_finset {C : Finset Cell} (hC : C.card ≤ 2) : IsEmpty (step (ofFinset C)) := by
  rw [ofFinset_eq_ofList]
  exact step_small (by simpa using hC)

/-! ### The cluster graph -/

/-- Distinct live cells at Chebyshev distance `≤ 2` are adjacent. -/
def nearGraph (S : Finset Cell) : SimpleGraph Cell where
  Adj a b := a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ Near 2 a b
  symm := ⟨fun _ _ ⟨ha, hb, hne, hn⟩ => ⟨hb, ha, hne.symm, hn.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne, _⟩ => hne rfl⟩

open Classical in
/-- The cluster of `a` in `S`: all cells of `S` reachable from `a`. -/
noncomputable def cluster (S : Finset Cell) (a : Cell) : Finset Cell :=
  S.filter fun b => (nearGraph S).Reachable a b

theorem mem_cluster {S : Finset Cell} {a b : Cell} :
    b ∈ cluster S a ↔ b ∈ S ∧ (nearGraph S).Reachable a b := by
  classical
  simp [cluster]

theorem self_mem_cluster {S : Finset Cell} {a : Cell} (ha : a ∈ S) : a ∈ cluster S a :=
  mem_cluster.2 ⟨ha, SimpleGraph.Reachable.refl a⟩

theorem cluster_subset (S : Finset Cell) (a : Cell) : cluster S a ⊆ S :=
  fun _ h => (mem_cluster.1 h).1

theorem cluster_eq_of_mem {S : Finset Cell} {a b : Cell} (hb : b ∈ cluster S a) :
    cluster S b = cluster S a := by
  have hab := (mem_cluster.1 hb).2
  ext x
  simp only [mem_cluster]
  exact ⟨fun ⟨hx, h⟩ => ⟨hx, hab.trans h⟩, fun ⟨hx, h⟩ => ⟨hx, hab.symm.trans h⟩⟩

/-- A live cell within distance 2 of a cluster belongs to it. -/
theorem mem_cluster_of_near {S : Finset Cell} {a x y : Cell} (hx : x ∈ cluster S a)
    (hy : y ∈ S) (hn : Near 2 x y) : y ∈ cluster S a := by
  obtain ⟨hxS, hax⟩ := mem_cluster.1 hx
  refine mem_cluster.2 ⟨hy, ?_⟩
  by_cases hxy : x = y
  · exact hxy ▸ hax
  · exact hax.trans (SimpleGraph.Adj.reachable ⟨hxS, hy, hxy, hn⟩)

theorem cluster_eq_or_disjoint (S : Finset Cell) (a b : Cell) :
    cluster S a = cluster S b ∨ Disjoint (cluster S a) (cluster S b) := by
  by_cases h : Disjoint (cluster S a) (cluster S b)
  · exact Or.inr h
  · left
    obtain ⟨x, hxa, hxb⟩ := Finset.not_disjoint_iff.1 h
    rw [← cluster_eq_of_mem hxa, cluster_eq_of_mem hxb]

/-- Disjoint clusters are at distance `≥ 3`. -/
theorem separated_of_disjoint {S : Finset Cell} {a b : Cell}
    (h : Disjoint (cluster S a) (cluster S b)) :
    Separated (ofFinset (cluster S a)) (ofFinset (cluster S b)) := by
  intro x y hx hy hn
  simp only [ofFinset_apply, decide_eq_true_eq] at hx hy
  have : y ∈ cluster S a := mem_cluster_of_near hx (cluster_subset S b hy) hn
  exact Finset.disjoint_left.1 h this hy

/-! ### Big clusters -/

open Classical in
/-- The union of all clusters with at least 3 cells. -/
noncomputable def big (S : Finset Cell) : Finset Cell :=
  S.filter fun a => 3 ≤ (cluster S a).card

theorem mem_big {S : Finset Cell} {a : Cell} : a ∈ big S ↔ a ∈ S ∧ 3 ≤ (cluster S a).card := by
  classical
  simp [big]

theorem cluster_subset_big {S : Finset Cell} {a : Cell} (ha : a ∈ big S) :
    cluster S a ⊆ big S := by
  intro x hx
  rw [mem_big, cluster_eq_of_mem hx]
  exact ⟨cluster_subset S a hx, (mem_big.1 ha).2⟩

/-- **L4 (step)**: only clusters of `≥ 3` cells matter after one step. -/
theorem step_eq_step_big (S : Finset Cell) : step (ofFinset S) = step (ofFinset (big S)) := by
  funext c
  by_cases h : ∃ a ∈ S, Near 1 a c
  · obtain ⟨a, haS, hac⟩ := h
    have ha : a ∈ cluster S a := self_mem_cluster haS
    -- every live cell in the block around `c` lies in `cluster S a`
    have hblock : ∀ x ∈ S, Near 1 x c → x ∈ cluster S a :=
      fun x hx hxc => mem_cluster_of_near ha hx (near_two_of_near_one hac hxc)
    by_cases hbig : 3 ≤ (cluster S a).card
    · apply step_congr
      intro x hxc
      simp only [ofFinset_apply, mem_big, decide_eq_decide]
      constructor
      · intro hx; exact ⟨hx, cluster_eq_of_mem (hblock x hx hxc) ▸ hbig⟩
      · exact fun h => h.1
    · have h1 : step (ofFinset S) c = step (ofFinset (cluster S a)) c := by
        apply step_congr
        intro x hxc
        simp only [ofFinset_apply, decide_eq_decide]
        exact ⟨fun hx => hblock x hx hxc, fun hx => cluster_subset S a hx⟩
      have h2 : step (ofFinset (big S)) c = false := by
        apply step_eq_false_of_dead
        intro x hxc
        simp only [ofFinset_apply, decide_eq_false_iff_not, mem_big, not_and, not_le]
        intro hx
        rw [cluster_eq_of_mem (hblock x hx hxc)]
        omega
      rw [h1, h2, step_small_finset (by omega)]
  · push Not at h
    have hS : ∀ x, Near 1 x c → ofFinset S x = false := by
      intro x hxc; simpa using fun hx => h x hx hxc
    rw [step_eq_false_of_dead hS, step_eq_false_of_dead]
    intro x hxc
    simpa [mem_big] using fun hx => (h x hx hxc).elim

/-- **L4 (cases)**: with at most 7 cells, the big part is empty, one cluster of 3–7 cells,
or two separated clusters of sizes 3+3 or 3+4. -/
theorem big_cases {S : Finset Cell} (hS : S.card ≤ 7) :
    big S = ∅ ∨
    (∃ a ∈ S, big S = cluster S a ∧ 3 ≤ (cluster S a).card) ∨
    (∃ a ∈ S, ∃ b ∈ S, big S = cluster S a ∪ cluster S b ∧
      Disjoint (cluster S a) (cluster S b) ∧
      (cluster S a).card = 3 ∧ ((cluster S b).card = 3 ∨ (cluster S b).card = 4)) := by
  rcases (big S).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact Or.inl h
  right
  have haS := (mem_big.1 ha).1
  have hca := (mem_big.1 ha).2
  by_cases hrest : big S ⊆ cluster S a
  · exact Or.inl ⟨a, haS, Finset.Subset.antisymm hrest (cluster_subset_big ha), hca⟩
  right
  obtain ⟨b, hb, hba⟩ := Finset.not_subset.1 hrest
  have hbS := (mem_big.1 hb).1
  have hcb := (mem_big.1 hb).2
  have hdisj : Disjoint (cluster S a) (cluster S b) := by
    rcases cluster_eq_or_disjoint S a b with he | hd
    · exact absurd (he ▸ self_mem_cluster hbS) hba
    · exact hd
  have hsub : cluster S a ∪ cluster S b ⊆ S :=
    Finset.union_subset (cluster_subset S a) (cluster_subset S b)
  have hcard : (cluster S a).card + (cluster S b).card ≤ 7 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at this
    omega
  -- no third big cluster: it would need 3 more cells
  have hall : big S = cluster S a ∪ cluster S b := by
    apply Finset.Subset.antisymm _
      (Finset.union_subset (cluster_subset_big ha) (cluster_subset_big hb))
    intro x hx
    by_contra hxab
    rw [Finset.mem_union, not_or] at hxab
    have hxS := (mem_big.1 hx).1
    have hcx := (mem_big.1 hx).2
    have hdx : ∀ y, x ∉ cluster S y → Disjoint (cluster S y) (cluster S x) := by
      intro y hy
      rcases cluster_eq_or_disjoint S y x with he | hd
      · exact absurd (he ▸ self_mem_cluster hxS) hy
      · exact hd
    have hd3 : Disjoint (cluster S a ∪ cluster S b) (cluster S x) :=
      Finset.disjoint_union_left.2 ⟨hdx a hxab.1, hdx b hxab.2⟩
    have := Finset.card_le_card
      (Finset.union_subset hsub (cluster_subset S x))
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hdisj] at this
    omega
  -- order the two clusters so the first has 3 cells
  by_cases h3 : (cluster S a).card = 3
  · exact ⟨a, haS, b, hbS, hall, hdisj, h3, by omega⟩
  · exact ⟨b, hbS, a, haS, by rw [hall, Finset.union_comm], hdisj.symm, by omega, by omega⟩

/-! ### Clusters are connected through their own cells -/

theorem reachable_in_cluster {S : Finset Cell} {a : Cell} :
    ∀ {u v : Cell} (_w : (nearGraph S).Walk u v), u ∈ cluster S a →
      (nearGraph (cluster S a)).Reachable u v
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | _, _, .cons h w, hu => by
    obtain ⟨_, hv, hne, hn⟩ := h
    have hv' := mem_cluster_of_near hu hv hn
    have hadj : (nearGraph (cluster S a)).Adj _ _ := ⟨hu, hv', hne, hn⟩
    exact hadj.reachable.trans (reachable_in_cluster w hv')

/-- Any two cells of a cluster are joined by a chain of steps of length `≤ 2` that stays
inside the cluster. (Needed to show the finite enumeration of clusters is complete.) -/
theorem cluster_connected {S : Finset Cell} {a x y : Cell}
    (hx : x ∈ cluster S a) (hy : y ∈ cluster S a) :
    (nearGraph (cluster S a)).Reachable x y := by
  obtain ⟨w⟩ := ((mem_cluster.1 hx).2.symm.trans (mem_cluster.1 hy).2)
  exact reachable_in_cluster w hx

/-! ### Packaged reduction -/

/-- **L4**: after one step, a pattern of at most 7 cells is either empty, the step of a
single cluster of 3–7 cells, or the step of two separated clusters of sizes 3+3 or 3+4. -/
theorem reduction {S : Finset Cell} (hS : S.card ≤ 7) :
    IsEmpty (step (ofFinset S)) ∨
    (∃ a ∈ S, 3 ≤ (cluster S a).card ∧ (cluster S a).card ≤ 7 ∧
      step (ofFinset S) = step (ofFinset (cluster S a))) ∨
    (∃ a ∈ S, ∃ b ∈ S, (cluster S a).card = 3 ∧
      ((cluster S b).card = 3 ∨ (cluster S b).card = 4) ∧
      Separated (ofFinset (cluster S a)) (ofFinset (cluster S b)) ∧
      step (ofFinset S) =
        step (union (ofFinset (cluster S a)) (ofFinset (cluster S b)))) := by
  rw [step_eq_step_big]
  rcases big_cases hS with h | ⟨a, ha, h, h3⟩ | ⟨a, ha, b, hb, h, hd, h3, h4⟩
  · left; rw [h]; exact step_isEmpty (fun c => by simp)
  · right; left
    exact ⟨a, ha, h3, (Finset.card_le_card (cluster_subset S a)).trans hS, by rw [h]⟩
  · right; right
    refine ⟨a, ha, b, hb, h3, h4, separated_of_disjoint hd, ?_⟩
    rw [h]; congr 1; funext c; simp [union]

end Life
