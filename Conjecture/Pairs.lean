import Conjecture.Escape
import Conjecture.Compute
import LifeExec.Final

/-!
# L5–L7: envelopes, far/close pairs, and the final assembly

* `envelope_of_envOK`: a checked small cluster never leaves distance 4 of its initial cells.
* `far_separated`: two clusters more than 10 apart never interact.
* `close_offset`: a close placement of two clusters inside `[0,6]²` boxes has its relative
  translation inside `[-16,22]²`, so `pairOK` covers it.
* `diehard_of_checks`: the conjecture, assuming the computational checks pass.
-/

namespace Life

/-! ### Reading the checkers -/

theorem okFate_sound {esc : Pat → Bool} (hesc : EscSound esc) {T : Table}
    (hT : tableOK esc T = true) {P : Pat} {b : Nat} (h : okFate T P b = true) :
    IsEmpty (gen b (ofList P)) ∨ ∀ n, ¬ IsEmpty (gen n (ofList P)) := by
  unfold okFate at h
  cases hf : T[canon P]? with
  | none => simp [hf] at h
  | some f =>
    rw [hf] at h
    cases f with
    | die t =>
      left
      have ht : t ≤ b := by simpa using h
      have e : b = (b - t) + t := by omega
      rw [e, gen_add]
      exact gen_isEmpty ((fate_sound hesc hT hf).1 t rfl) _
    | imm => exact Or.inr ((fate_sound hesc hT hf).2 rfl)

theorem mem_nearSome {r : Int} {K : Pat} {x : Cell} :
    nearSome r K x = true ↔ ∃ c ∈ K, Near r x c := by
  simp [nearSome]

theorem envelope_of_envOK {K : Pat} (h : envOK K = true) :
    ∀ n x, gen n (ofList K) x = true → ∃ c ∈ K, Near 4 x c := by
  unfold envOK at h
  generalize (findTP K).1 = t at h
  generalize (findTP K).2 = p at h
  simp only [envOKWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hp, hs⟩, hall⟩ := h
  have hper : gen p (gen t (ofList K)) = gen t (ofList K) := by
    have := ofList_eq_of_sameSet hs
    rwa [ofList_iterH, ofList_iterH] at this
  intro n x hx
  have := gen_envelope_of_periodic (E := nearSome 4 K) hp hper ?_ n x hx
  · exact mem_nearSome.1 this
  · intro k hk y hy
    rw [← ofList_iterH, mem_ofList_iff] at hy
    exact hall k hk y hy

theorem mem_box {K : Pat} (h : inBox6 K = true) {c : Cell} (hc : c ∈ K) :
    0 ≤ c.1 ∧ c.1 ≤ 6 ∧ 0 ≤ c.2 ∧ c.2 ≤ 6 := by
  simp only [inBox6, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have := h c hc
  omega

theorem mem_offsets39 {v : Cell} (h1 : -16 ≤ v.1) (h2 : v.1 ≤ 22) (h3 : -16 ≤ v.2)
    (h4 : v.2 ≤ 22) : v ∈ offsets39 () := by
  simp only [offsets39, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨(v.1 + 16).toNat, by omega, (v.2 + 16).toNat, by omega, ?_⟩
  obtain ⟨a, b⟩ := v
  simp only at h1 h2 h3 h4
  ext <;> simp <;> omega

/-! ### Transport through isometries -/

theorem ofFinset_isom_iff {A : Finset Cell} {K : Pat} {s : Fin 8} {v : Cell}
    (h : ofFinset A = ofList K ∘ isom s v) (x : Cell) : x ∈ A ↔ isom s v x ∈ K := by
  have := congrFun h x
  simp only [ofFinset_apply, Function.comp, ofList] at this
  rw [← decide_eq_true_iff (p := x ∈ A), this, List.contains_iff_mem]

/-- Envelope of a board congruent to a checked cluster. -/
theorem envelope_congr {A : Finset Cell} {K : Pat} {s : Fin 8} {v : Cell}
    (h : ofFinset A = ofList K ∘ isom s v)
    (hK : ∀ n x, gen n (ofList K) x = true → ∃ c ∈ K, Near 4 x c) :
    ∀ n x, gen n (ofFinset A) x = true → ∃ a ∈ A, Near 4 x a := by
  intro n x hx
  rw [h, gen_comp (isSym_isom s v)] at hx
  obtain ⟨c, hc, hn⟩ := hK n _ hx
  obtain ⟨a, rfl⟩ := isom_surjective s v c
  exact ⟨a, (ofFinset_isom_iff h a).2 hc, (near_isom s v x a).1 hn⟩

/-- Two parts whose envelopes are more than 10 apart never come within distance 2. -/
theorem far_separated {A B : Finset Cell}
    (hA : ∀ n x, gen n (ofFinset A) x = true → ∃ a ∈ A, Near 4 x a)
    (hB : ∀ n x, gen n (ofFinset B) x = true → ∃ b ∈ B, Near 4 x b)
    (hfar : ∀ a ∈ A, ∀ b ∈ B, ¬ Near 10 a b) :
    ∀ n, Separated (gen n (ofFinset A)) (gen n (ofFinset B)) := by
  intro n x y hx hy hn
  obtain ⟨a, ha, hxa⟩ := hA n x hx
  obtain ⟨b, hb, hyb⟩ := hB n y hy
  apply hfar a ha b hb
  simp only [Near] at *
  omega

/-- The second cluster, seen in the first cluster's frame, is an isometric image of its own
canonical pattern. -/
theorem relative_isom (K : Pat) (s1 s2 : Fin 8) (v1 v2 : Cell) :
    ∃ s v, ofList K ∘ isom s2 v2 = ofList (K.map (isom s v)) ∘ isom s1 v1 := by
  refine ⟨omul s1 (oinv s2), shift (orient s1 (isomInvV s2 v2)) v1, ?_⟩
  funext x
  simp only [Function.comp, ofList]
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  rw [← isom_comp]
  constructor
  · intro hx
    exact ⟨_, hx, by simp only [Function.comp, isom_inv]⟩
  · rintro ⟨k, hk, he⟩
    simp only [Function.comp] at he
    have := isom_injective s1 v1 he
    rw [← this, isom_inv']
    exact hk

theorem orient_bound (s : Fin 8) {p : Cell} (h : 0 ≤ p.1 ∧ p.1 ≤ 6 ∧ 0 ≤ p.2 ∧ p.2 ≤ 6) :
    -6 ≤ (orient s p).1 ∧ (orient s p).1 ≤ 6 ∧ -6 ≤ (orient s p).2 ∧ (orient s p).2 ≤ 6 := by
  obtain ⟨a, b⟩ := p
  simp only at h
  fin_cases s <;> simp [orient] <;> omega

/-- A close placement has its translation in the searched range. -/
theorem close_offset {K1 K2 : Pat} (h1 : inBox6 K1 = true) (h2 : inBox6 K2 = true)
    (s : Fin 8) (v : Cell) (hc : closeB K1 (K2.map (isom s v)) = true) :
    v ∈ offsets39 () := by
  simp only [closeB, List.any_eq_true, decide_eq_true_eq, List.mem_map] at hc
  obtain ⟨x, hx, _, ⟨k, hk, rfl⟩, hn⟩ := hc
  have bx := mem_box h1 hx
  have bk := orient_bound s (mem_box h2 hk)
  obtain ⟨v1, v2⟩ := v
  simp only [isom, shift, Near] at hn bx bk ⊢
  apply mem_offsets39 <;> simp only <;> omega

/-! ### Assembly -/

theorem gen_eq_of_step_eq {A B : Board} (h : step A = step B) (n : Nat) :
    gen (n + 1) A = gen (n + 1) B := by
  show gen n (step A) = gen n (step B)
  rw [h]

theorem not_diesOut_of_step_eq {A B : Board} (h : step A = step B)
    (hB : ∀ n, ¬ IsEmpty (gen n B)) : ¬ DiesOut A := by
  rintro ⟨m, hm⟩
  have : IsEmpty (gen (m + 1) A) := by rw [gen_succ']; exact step_isEmpty hm
  rw [gen_eq_of_step_eq h] at this
  exact hB _ this

theorem Congr.never {A B : Board} (h : Congr A B) (hB : ∀ n, ¬ IsEmpty (Life.gen n B)) :
    ∀ n, ¬ IsEmpty (Life.gen n A) :=
  fun n hA => hB n ((h.gen n).isEmpty_iff.1 hA)

/-- The canonical pattern of a cluster of size `3..7`. -/
theorem cluster_pattern (S : Finset Cell) {a : Cell} (ha : a ∈ S) :
    ∃ K ∈ level (cluster S a).card, ∃ s v, ofFinset (cluster S a) = ofList K ∘ isom s v :=
  grown_mem_level (grown_of_connected (connected2_cluster S a) ⟨a, self_mem_cluster ha⟩)

section
variable {T : Table} (hT : tableOK esc T = true) (hs : singleOK T = true)
  (hp : pairOK T = true) (hbox : boxOK () = true) (hsm : smallOK () = true)
include hT hs

/-- A single cluster of 3..7 cells dies by 130 or never. -/
theorem single_fate (S : Finset Cell) {a : Cell} (ha : a ∈ S) (h3 : 3 ≤ (cluster S a).card)
    (h7 : (cluster S a).card ≤ 7) :
    IsEmpty (gen 130 (ofFinset (cluster S a))) ∨
      ∀ n, ¬ IsEmpty (gen n (ofFinset (cluster S a))) := by
  obtain ⟨K, hK, s, v, he⟩ := cluster_pattern S ha
  have hc : Congr (ofFinset (cluster S a)) (ofList K) := ⟨s, v, he⟩
  have hKs : K ∈ singles () := by
    simp only [singles, List.mem_append]
    obtain h | h | h | h | h : (cluster S a).card = 3 ∨ (cluster S a).card = 4 ∨
        (cluster S a).card = 5 ∨ (cluster S a).card = 6 ∨ (cluster S a).card = 7 := by omega
    all_goals rw [h] at hK; simp [hK]
  have := List.all_eq_true.1 hs K hKs
  rcases okFate_sound esc_sound hT this with h | h
  · exact Or.inl ((hc.gen 130).isEmpty_iff.2 h)
  · exact Or.inr (Congr.never hc h)

include hp hbox hsm

theorem diehard_of_checks (S : List Cell) (hS : S.length ≤ 7) (h : DiesOut (ofList S)) :
    IsEmpty (gen 130 (ofList S)) := by
  rw [ofList_eq_ofFinset] at h ⊢
  have hcard : S.toFinset.card ≤ 7 := (List.toFinset_card_le S).trans hS
  generalize S.toFinset = F at h hcard
  rcases reduction hcard with h0 | ⟨a, ha, h3, h7, hst⟩ | ⟨a, ha, b, hb, hA3, hB34, hsep, hst⟩
  · -- everything vanishes in one step
    show IsEmpty (gen 129 (step (ofFinset F)))
    exact gen_isEmpty h0 _
  · -- one cluster
    rw [show (130 : Nat) = 129 + 1 from rfl, gen_eq_of_step_eq hst]
    rcases single_fate hT hs F ha h3 h7 with h' | h'
    · exact h'
    · exact absurd h (not_diesOut_of_step_eq hst h')
  · -- two clusters
    set A := cluster F a
    set B := cluster F b
    rw [show (130 : Nat) = 129 + 1 from rfl, gen_eq_of_step_eq hst]
    obtain ⟨K1, hK1, s1, v1, e1⟩ := cluster_pattern F ha
    obtain ⟨K2, hK2, s2, v2, e2⟩ := cluster_pattern F hb
    rw [hA3] at hK1
    have hK1s : K1 ∈ smalls () := by simp [smalls, hK1]
    have hK2s : K2 ∈ smalls () := by
      rcases hB34 with h' | h' <;> rw [h'] at hK2 <;> simp [smalls, hK2]
    by_cases hclose : ∃ x ∈ A, ∃ y ∈ B, Near 10 x y
    · -- close: covered by `pairOK`
      obtain ⟨s, v, e2'⟩ := relative_isom K2 s1 s2 v1 v2
      rw [e2'] at e2
      set K2' := K2.map (isom s v)
      have memA := ofFinset_isom_iff e1
      have memB := ofFinset_isom_iff e2
      have hU : Congr (union (ofFinset A) (ofFinset B)) (ofList (K1 ++ K2')) := by
        refine ⟨s1, v1, ?_⟩
        rw [ofList_append, e1, e2]; rfl
      have hsepB : sepB K1 K2' = true := by
        simp only [sepB, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        intro x hx y hy hn
        obtain ⟨x', rfl⟩ := isom_surjective s1 v1 x
        obtain ⟨y', rfl⟩ := isom_surjective s1 v1 y
        refine hsep x' y' ?_ ?_ ((near_isom s1 v1 x' y').1 hn)
        · simpa using (memA x').2 hx
        · simpa using (memB y').2 hy
      have hcloseB : closeB K1 K2' = true := by
        simp only [closeB, List.any_eq_true, decide_eq_true_eq]
        obtain ⟨x, hx, y, hy, hn⟩ := hclose
        exact ⟨_, (memA x).1 hx, _, (memB y).1 hy, (near_isom s1 v1 x y).2 hn⟩
      have hv : v ∈ offsets39 () :=
        close_offset (List.all_eq_true.1 hbox K1 hK1s) (List.all_eq_true.1 hbox K2 hK2s)
          s v hcloseB
      have hcase := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1
        (List.all_eq_true.1 hp K1 hK1) K2 hK2s) s (List.mem_finRange s)) v hv
      simp only [pairCaseOK] at hcase
      rw [hsepB, hcloseB] at hcase
      simp only [Bool.and_self, Bool.not_true, Bool.false_or] at hcase
      have hN : Congr (step (union (ofFinset A) (ofFinset B))) (ofList (next (K1 ++ K2'))) :=
        hU.step.trans (congr_next _)
      rcases okFate_sound esc_sound hT hcase with h' | h'
      · exact (hN.gen 129).isEmpty_iff.2 h'
      · exfalso
        apply not_diesOut_of_step_eq hst _ h
        intro n hn
        cases n with
        | zero =>
          obtain ⟨c, hc⟩ := (⟨a, self_mem_cluster ha⟩ : A.Nonempty)
          have := hn c
          simp [gen, union, hc] at this
        | succ n => exact Congr.never hN h' n hn
    · -- far: the clusters never interact
      push Not at hclose
      have hsep' := far_separated
        (envelope_congr e1 (envelope_of_envOK (List.all_eq_true.1 hsm K1 hK1s)))
        (envelope_congr e2 (envelope_of_envOK (List.all_eq_true.1 hsm K2 hK2s))) hclose
      have hB3 : 3 ≤ B.card := by omega
      have hB7 : B.card ≤ 7 := by omega
      rw [isEmpty_gen_union hsep']
      rcases single_fate hT hs F ha (le_of_eq hA3.symm) (hA3.le.trans (by norm_num)) with hA' | hA'
      · rcases single_fate hT hs F hb hB3 hB7 with hB' | hB'
        · exact ⟨hA', hB'⟩
        · exfalso
          refine not_diesOut_of_step_eq hst (fun n hn => hB' n ?_) h
          exact ((isEmpty_gen_union hsep' n).1 hn).2
      · exfalso
        refine not_diesOut_of_step_eq hst (fun n hn => hA' n ?_) h
        exact ((isEmpty_gen_union hsep' n).1 hn).1

end

/-- The conjecture, given that the full computational check passes. -/
theorem diehard_of_allOK (hok : allOK () = true) (S : List Cell) (hS : S.length ≤ 7)
    (h : DiesOut (ofList S)) : IsEmpty (gen 130 (ofList S)) := by
  simp only [allOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hbox, hsm⟩, hT⟩, hs⟩, hp⟩ := hok
  exact diehard_of_checks hT hs hp hbox hsm S hS h

end Life
