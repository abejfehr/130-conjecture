import Conjecture.Evolution

/-!
# Connected clusters are grown one cell at a time

`Grown C` says `C` can be built from a single cell by repeatedly adding a new cell within
Chebyshev distance 2 of one already present. Every connected cluster is grown
(`grown_of_connected`), which is what makes a growth-based enumeration complete.
-/

namespace Life

inductive Grown : Finset Cell → Prop
  | single (a : Cell) : Grown {a}
  | grow {Q : Finset Cell} {x q : Cell} :
      Grown Q → q ∈ Q → Near 2 x q → x ∉ Q → Grown (insert x Q)

theorem Grown.card_pos {Q : Finset Cell} (h : Grown Q) : 0 < Q.card := by
  cases h with
  | single => simp
  | grow _ _ _ _ => exact Finset.card_pos.2 ⟨_, Finset.mem_insert_self _ _⟩

/-- A connected set: any two cells are joined inside it by hops of length `≤ 2`. -/
def Connected2 (C : Finset Cell) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, (nearGraph C).Reachable x y

theorem connected2_cluster (S : Finset Cell) (a : Cell) : Connected2 (cluster S a) :=
  fun _ hx _ hy => cluster_connected hx hy

/-- A walk from inside `Q` to outside `Q` crosses the boundary. -/
theorem exists_boundary_of_walk {C Q : Finset Cell} :
    ∀ {u v : Cell} (_w : (nearGraph C).Walk u v), u ∈ Q → v ∉ Q →
      ∃ x ∈ C, x ∉ Q ∧ ∃ q ∈ Q, Near 2 x q
  | _, _, .nil, hu, hv => absurd hu hv
  | _, _, .cons (v := m) h w, hu, hv => by
    obtain ⟨_, hu'C, _, hn⟩ := h
    by_cases hu' : m ∈ Q
    · exact exists_boundary_of_walk w hu' hv
    · exact ⟨_, hu'C, hu', _, hu, hn.symm⟩

theorem exists_grown_of_card {C : Finset Cell} (hC : Connected2 C) (hne : C.Nonempty) :
    ∀ k, 1 ≤ k → k ≤ C.card → ∃ Q ⊆ C, Grown Q ∧ Q.card = k := by
  intro k hk1 hkC
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨a, ha⟩ := hne
      exact ⟨{a}, by simpa using ha, Grown.single a, by simp⟩
    obtain ⟨Q, hQC, hQ, hQk⟩ := ih hk (by omega)
    -- some cell of `C` lies outside `Q`
    obtain ⟨z, hzC, hzQ⟩ : ∃ z ∈ C, z ∉ Q := by
      by_contra hall
      push Not at hall
      have := Finset.card_le_card (show C ⊆ Q from hall)
      omega
    obtain ⟨q0, hq0⟩ := Finset.card_pos.1 hQ.card_pos
    obtain ⟨w⟩ := hC q0 (hQC hq0) z hzC
    obtain ⟨x, hxC, hxQ, q, hq, hn⟩ := exists_boundary_of_walk w hq0 hzQ
    refine ⟨insert x Q, Finset.insert_subset hxC hQC, Grown.grow hQ hq hn hxQ, ?_⟩
    rw [Finset.card_insert_of_notMem hxQ, hQk]

/-- **Every connected set is grown.** -/
theorem grown_of_connected {C : Finset Cell} (hC : Connected2 C) (hne : C.Nonempty) :
    Grown C := by
  obtain ⟨Q, hQC, hQ, hcard⟩ :=
    exists_grown_of_card hC hne C.card (Finset.card_pos.2 hne) le_rfl
  rwa [Finset.eq_of_subset_of_card_le hQC hcard.ge] at hQ

end Life
