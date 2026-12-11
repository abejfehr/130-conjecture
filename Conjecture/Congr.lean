import Conjecture.Growth

/-!
# The symmetry group, concretely

`isom s v p = orient s p + v` ranges over all 8 · ℤ² grid isometries. They compose
(`isom_comp`) and invert (`isom_inv`) within the family, and preserve `Near`.
`Congr A B` says `A` is `B` seen through such an isometry.
-/

namespace Life

/-- `orient (omul s t) = orient s ∘ orient t` (table generated and checked below). -/
def omul : Fin 8 → Fin 8 → Fin 8
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 0, 3 => 3
  | 0, 4 => 4
  | 0, 5 => 5
  | 0, 6 => 6
  | 0, 7 => 7
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 1, 4 => 5
  | 1, 5 => 4
  | 1, 6 => 7
  | 1, 7 => 6
  | 2, 0 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 2, 4 => 6
  | 2, 5 => 7
  | 2, 6 => 4
  | 2, 7 => 5
  | 3, 0 => 3
  | 3, 1 => 2
  | 3, 2 => 1
  | 3, 3 => 0
  | 3, 4 => 7
  | 3, 5 => 6
  | 3, 6 => 5
  | 3, 7 => 4
  | 4, 0 => 4
  | 4, 1 => 6
  | 4, 2 => 5
  | 4, 3 => 7
  | 4, 4 => 0
  | 4, 5 => 2
  | 4, 6 => 1
  | 4, 7 => 3
  | 5, 0 => 5
  | 5, 1 => 7
  | 5, 2 => 4
  | 5, 3 => 6
  | 5, 4 => 1
  | 5, 5 => 3
  | 5, 6 => 0
  | 5, 7 => 2
  | 6, 0 => 6
  | 6, 1 => 4
  | 6, 2 => 7
  | 6, 3 => 5
  | 6, 4 => 2
  | 6, 5 => 0
  | 6, 6 => 3
  | 6, 7 => 1
  | 7, 0 => 7
  | 7, 1 => 5
  | 7, 2 => 6
  | 7, 3 => 4
  | 7, 4 => 3
  | 7, 5 => 1
  | 7, 6 => 2
  | 7, 7 => 0

/-- `orient (oinv s)` inverts `orient s`. -/
def oinv : Fin 8 → Fin 8
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 5
  | 7 => 7

theorem orient_omul (s t : Fin 8) (p : Cell) : orient (omul s t) p = orient s (orient t p) := by
  obtain ⟨p1, p2⟩ := p
  fin_cases s <;> fin_cases t <;> simp [omul, orient]

theorem orient_oinv (s : Fin 8) (p : Cell) : orient (oinv s) (orient s p) = p := by
  obtain ⟨p1, p2⟩ := p
  fin_cases s <;> simp [oinv, orient]

theorem isom_comp (s t : Fin 8) (v w : Cell) :
    isom s v ∘ isom t w = isom (omul s t) (shift (orient s w) v) := by
  funext p
  simp only [Function.comp, isom, orient_shift, orient_omul]
  obtain ⟨a, b⟩ := orient s (orient t p); obtain ⟨c, d⟩ := orient s w; obtain ⟨e, f⟩ := v
  simp [shift]; constructor <;> omega

/-- Translation part of the inverse of `isom s v`. -/
def isomInvV (s : Fin 8) (v : Cell) : Cell :=
  let w := orient (oinv s) v
  (-w.1, -w.2)

theorem isom_inv (s : Fin 8) (v : Cell) (p : Cell) :
    isom (oinv s) (isomInvV s v) (isom s v p) = p := by
  simp only [isom, isomInvV, orient_shift, orient_oinv]
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := orient (oinv s) v
  simp [shift]

theorem isom_inv' (s : Fin 8) (v : Cell) (p : Cell) :
    isom s v (isom (oinv s) (isomInvV s v) p) = p := by
  obtain ⟨q, rfl⟩ := isom_surjective s v p
  rw [isom_inv]

theorem near_isom {r : Int} (s : Fin 8) (v : Cell) (x y : Cell) :
    Near r (isom s v x) (isom s v y) ↔ Near r x y := by
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y; obtain ⟨v1, v2⟩ := v
  fin_cases s <;> simp [Near, isom, orient, shift] <;> omega

/-! ### Congruence of boards -/

/-- `A` is `B` seen through a grid isometry. -/
def Congr (A B : Board) : Prop := ∃ s v, A = B ∘ isom s v

theorem Congr.refl (A : Board) : Congr A A :=
  ⟨0, (0, 0), by funext p; simp [isom, orient, shift]⟩

theorem Congr.trans {A B C : Board} (h1 : Congr A B) (h2 : Congr B C) : Congr A C := by
  obtain ⟨s, v, rfl⟩ := h1; obtain ⟨t, w, rfl⟩ := h2
  exact ⟨_, _, by rw [Function.comp_assoc, isom_comp]⟩

theorem Congr.symm {A B : Board} (h : Congr A B) : Congr B A := by
  obtain ⟨s, v, rfl⟩ := h
  refine ⟨oinv s, isomInvV s v, ?_⟩
  funext p; simp [isom_inv']

theorem Congr.gen {A B : Board} (h : Congr A B) (n : Nat) : Congr (gen n A) (gen n B) := by
  obtain ⟨s, v, rfl⟩ := h
  exact ⟨s, v, gen_comp (isSym_isom s v) n B⟩

theorem Congr.step {A B : Board} (h : Congr A B) : Congr (step A) (step B) := by
  obtain ⟨s, v, rfl⟩ := h
  exact ⟨s, v, step_comp (isSym_isom s v) B⟩

theorem Congr.isEmpty_iff {A B : Board} (h : Congr A B) : IsEmpty A ↔ IsEmpty B := by
  obtain ⟨s, v, rfl⟩ := h
  exact isEmpty_comp (isom_surjective s v) B

end Life
