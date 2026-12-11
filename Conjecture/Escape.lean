import Mathlib.Tactic.Ring
import LifeExec.Escape
import Conjecture.Table

/-!
# Soundness of escape certificates

`esc_sound : EscSound esc`: a state passing `escCheck` never dies. The parts (periodic
debris and gliders) stay pairwise separated forever, so by L2 the state evolves as the
union of its parts, and every glider is nonempty at every generation.
-/

namespace Life

theorem ofList_iterH (n : Nat) (P : Pat) : ofList (iterH n P) = gen n (ofList P) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih => simp only [iterH, gen, ih, ofList_stepH]

theorem ofList_eq_of_sameSet {A B : Pat} (h : sameSet A B = true) : ofList A = ofList B := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList] at h
  funext x
  rw [Bool.eq_iff_iff]
  simp only [ofList]
  exact ⟨fun hx => h.1 x (List.contains_iff_mem.1 hx), fun hx => h.2 x (List.contains_iff_mem.1 hx)⟩

theorem mem_ofList_iff {P : Pat} {x : Cell} : ofList P x = true ↔ x ∈ P := by
  simp [ofList]

theorem Separated.symm {A B : Board} (h : Separated A B) : Separated B A :=
  fun a b ha hb hn => h b a hb ha hn.symm

/-! ### Unions of many parts -/

def bigUnion : List Board → Board
  | [] => fun _ => false
  | A :: As => union A (bigUnion As)

theorem gen_empty (n : Nat) : gen n (fun _ => false) = fun _ => false :=
  funext fun c => gen_isEmpty (A := fun _ => false) (fun _ => rfl) n c

theorem separated_bigUnion {A : Board} :
    ∀ {Bs : List Board}, (∀ B ∈ Bs, Separated A B) → Separated A (bigUnion Bs)
  | [], _ => fun _ _ _ hb => by simp [bigUnion] at hb
  | B :: Bs, h => by
    intro a b ha hb
    simp only [bigUnion, union, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact h B (List.mem_cons_self) a b ha hb
    · exact separated_bigUnion (fun C hC => h C (List.mem_cons_of_mem _ hC)) a b ha hb

theorem gen_bigUnion :
    ∀ (parts : List Board), (∀ n, parts.Pairwise fun A B => Separated (gen n A) (gen n B)) →
      ∀ n, gen n (bigUnion parts) = bigUnion (parts.map (gen n))
  | [], _, n => by simp [bigUnion, gen_empty]
  | A :: rest, h, n => by
    have ih := gen_bigUnion rest (fun m => (h m).of_cons)
    have hsep : ∀ m, Separated (gen m A) (gen m (bigUnion rest)) := by
      intro m
      rw [ih m]
      apply separated_bigUnion
      intro B hB
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hB
      exact (List.pairwise_cons.1 (h m)).1 b hb
    simp only [bigUnion, List.map_cons]
    rw [gen_union_forever hsep n, ih n]

theorem ofList_append (A B : Pat) : ofList (A ++ B) = union (ofList A) (ofList B) := by
  funext x; simp [ofList, union]

theorem ofList_flatten : ∀ (Ls : List Pat), ofList Ls.flatten = bigUnion (Ls.map ofList)
  | [] => by funext x; simp [ofList, bigUnion]
  | L :: Ls => by simp only [List.flatten_cons, ofList_append, ofList_flatten Ls, List.map_cons, bigUnion]

/-! ### Translations -/

/-- `A` moved by `u`. -/
def tr (u : Cell) (A : Board) : Board := A ∘ isom 0 (-u.1, -u.2)

theorem tr_apply (u : Cell) (A : Board) (x : Cell) : tr u A x = A (x.1 - u.1, x.2 - u.2) := by
  simp [tr, isom, orient, shift]; rfl

theorem gen_tr (n : Nat) (u : Cell) (A : Board) : gen n (tr u A) = tr u (gen n A) :=
  gen_comp (isSym_isom 0 _) n A

theorem tr_tr (u v : Cell) (A : Board) : tr u (tr v A) = tr (u.1 + v.1, u.2 + v.2) A := by
  funext x; simp only [tr_apply]; congr 1; simp only [Prod.mk.injEq]; omega

theorem ofList_map_shift (G : Pat) (u : Cell) :
    ofList (G.map fun x => shift x u) = tr u (ofList G) := by
  funext x
  rw [tr_apply, Bool.eq_iff_iff, mem_ofList_iff, mem_ofList_iff, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa [shift] using hy
  · intro h; exact ⟨_, h, by simp [shift]⟩

/-! ### Gliders -/

theorem mem_envelope {n j : Nat} {P : Pat} {x : Cell} (hj : j < n) (hx : x ∈ iterH j P) :
    x ∈ envelope n P := by
  simp only [envelope, List.mem_flatMap, List.mem_range]
  exact ⟨j, hj, hx⟩

theorem glider_gen4k {G : Pat} {d : Fin 4} (hG : gliderOK G d = true) :
    ∀ k, gen (4 * k) (ofList G) = tr ((k : Int) * (dir d).1, (k : Int) * (dir d).2) (ofList G) := by
  have h4 : gen 4 (ofList G) = tr (dir d) (ofList G) := by
    simp only [gliderOK, Bool.and_eq_true] at hG
    rw [← ofList_iterH, ofList_eq_of_sameSet hG.1, ofList_map_shift]
  intro k
  induction k with
  | zero => funext x; simp [tr_apply, gen]
  | succ k ih =>
    have e1 : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [e1, gen_add, h4, gen_tr, ih, tr_tr]
    have hu : ((dir d).1 + (k : Int) * (dir d).1, (dir d).2 + (k : Int) * (dir d).2) =
        (((k + 1 : Nat) : Int) * (dir d).1, ((k + 1 : Nat) : Int) * (dir d).2) := by
      push_cast; simp only [Prod.mk.injEq]; constructor <;> ring
    rw [hu]

theorem glider_gen {G : Pat} {d : Fin 4} (hG : gliderOK G d = true) (n : Nat) :
    gen n (ofList G) = tr (((n / 4 : Nat) : Int) * (dir d).1, ((n / 4 : Nat) : Int) * (dir d).2)
      (ofList (iterH (n % 4) G)) := by
  conv_lhs => rw [← Nat.mod_add_div n 4, gen_add, glider_gen4k hG, gen_tr]
  rw [ofList_iterH]

/-- Where a glider can be at generation `n`. -/
theorem glider_pos {G : Pat} {d : Fin 4} (hG : gliderOK G d = true) {n : Nat} {x : Cell}
    (hx : gen n (ofList G) x = true) :
    (x.1 - ((n / 4 : Nat) : Int) * (dir d).1, x.2 - ((n / 4 : Nat) : Int) * (dir d).2) ∈
      envelope 4 G := by
  rw [glider_gen hG, tr_apply, mem_ofList_iff] at hx
  exact mem_envelope (Nat.mod_lt n (by omega)) hx

theorem glider_alive {G : Pat} {d : Fin 4} (hG : gliderOK G d = true) (n : Nat) :
    ¬ IsEmpty (gen n (ofList G)) := by
  have hG' := hG
  simp only [gliderOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at hG'
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hG'.2 (n % 4) (Nat.mod_lt n (by omega)))
  intro hE
  have := hE (y.1 + ((n / 4 : Nat) : Int) * (dir d).1, y.2 + ((n / 4 : Nat) : Int) * (dir d).2)
  rw [glider_gen hG, tr_apply] at this
  simp only [add_sub_cancel_right] at this
  rw [show ((y.1, y.2) : Cell) = y from rfl, mem_ofList_iff.2 hy] at this
  exact Bool.noConfusion this

/-! ### Separation -/

theorem debris_pos {D : Pat} {p : Nat} (hp : 0 < p) (hD : sameSet (iterH p D) D = true)
    {n : Nat} {x : Cell} (hx : gen n (ofList D) x = true) : x ∈ envelope p D := by
  have hper : gen p (gen 0 (ofList D)) = gen 0 (ofList D) := by
    simp only [gen]; rw [← ofList_iterH, ofList_eq_of_sameSet hD]
  have := gen_envelope_of_periodic (E := ofList (envelope p D)) hp hper
    (fun k hk x hx => by
      rw [← ofList_iterH, mem_ofList_iff] at hx
      exact mem_ofList_iff.2 (mem_envelope (by omega) hx)) n x hx
  exact mem_ofList_iff.1 this

theorem glider_debris_sep {G D : Pat} {d : Fin 4} {p : Nat} (hG : gliderOK G d = true)
    (hp : 0 < p) (hD : sameSet (iterH p D) D = true) (hA : aheadOf G d (envelope p D) = true) :
    ∀ n, Separated (gen n (ofList G)) (gen n (ofList D)) := by
  intro n x y hx hy hn
  have hx' := glider_pos hG hx
  have hy' := debris_pos hp hD hy
  simp only [aheadOf, List.all_eq_true, decide_eq_true_eq] at hA
  have := hA _ hx' y hy'
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
  simp only [Near] at hn
  have hk : (0 : Int) ≤ ((n / 4 : Nat) : Int) := Int.natCast_nonneg _
  generalize ((n / 4 : Nat) : Int) = k at this hk
  revert this
  fin_cases d <;> simp [dir, dot] <;> omega

theorem glider_pair_sep {G H : Pat} {d e : Fin 4} (hG : gliderOK G d = true)
    (hH : gliderOK H e = true) (h : gliderPairOK G d H e = true) :
    ∀ n, Separated (gen n (ofList G)) (gen n (ofList H)) := by
  intro n x y hx hy hn
  have hx' := glider_pos hG hx
  have hy' := glider_pos hH hy
  have hk : (0 : Int) ≤ ((n / 4 : Nat) : Int) := Int.natCast_nonneg _
  generalize ((n / 4 : Nat) : Int) = k at hx' hy' hk
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
  simp only [Near] at hn
  unfold gliderPairOK at h
  split_ifs at h with hde
  · subst hde
    simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    have := h _ hx' _ hy'
    apply this
    simp only [Near] at hn ⊢
    omega
  · simp only [List.all_eq_true, decide_eq_true_eq] at h
    have := h _ hx' _ hy'
    revert this hde
    fin_cases d <;> fin_cases e <;> simp [dir, dot] <;> omega

theorem pairwise_of_pairwiseOK :
    ∀ (gs : List (Pat × Fin 4)), (∀ g ∈ gs, gliderOK g.1 g.2 = true) → pairwiseOK gs = true →
      gs.Pairwise fun a b => ∀ n, Separated (gen n (ofList a.1)) (gen n (ofList b.1))
  | [], _, _ => List.Pairwise.nil
  | (G, d) :: rest, hall, h => by
    simp only [pairwiseOK, Bool.and_eq_true, List.all_eq_true] at h
    refine List.Pairwise.cons ?_ (pairwise_of_pairwiseOK rest
      (fun g hg => hall g (List.mem_cons_of_mem _ hg)) h.2)
    intro b hb
    exact glider_pair_sep (hall _ List.mem_cons_self) (hall b (List.mem_cons_of_mem _ hb))
      (h.1 b hb)

/-! ### Main soundness theorem -/

theorem escCheck_sound {K : Pat} {e : EscData} (h : escCheck K e = true) :
    ∀ n, ¬ IsEmpty (gen n (ofList K)) := by
  simp only [escCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hK, hp⟩, hD⟩, hne⟩, hgl⟩, hahead⟩, hpair⟩ := h
  -- the parts
  let parts : List Board := ofList e.debris :: e.gliders.map fun g => ofList g.1
  have hKparts : ofList K = bigUnion parts := by
    rw [ofList_eq_of_sameSet hK, ofList_append, ofList_flatten, List.map_map]
    rfl
  have hpw : ∀ n, parts.Pairwise fun A B => Separated (gen n A) (gen n B) := by
    intro n
    refine List.Pairwise.cons ?_ ?_
    · intro B hB
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hB
      exact (glider_debris_sep (hgl g hg) hp hD (hahead g hg) n).symm
    · rw [List.pairwise_map]
      exact (pairwise_of_pairwiseOK _ hgl hpair).imp fun h => h n
  intro n hE
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hne
  apply glider_alive (hgl g hg) n
  intro c
  have := hE c
  rw [hKparts, gen_bigUnion parts hpw n] at this
  simp only [parts, List.map_cons, bigUnion, union, Bool.or_eq_false_iff] at this
  -- `c` is dead in the union of all glider states, hence in `g`'s
  have hrest := this.2
  clear this
  revert hrest
  generalize e.gliders = gs at hg
  induction gs with
  | nil => simp at hg
  | cons g' gs ih =>
    simp only [List.map_cons, bigUnion, union, Bool.or_eq_false_iff]
    intro ⟨h1, h2⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h1
    · exact ih hg h2

theorem esc_sound : EscSound esc := fun K h => escCheck_sound h

end Life
