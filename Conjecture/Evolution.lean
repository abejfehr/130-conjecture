import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Conjecture.Clusters
import LifeExec.Exec

/-!
# Long-run evolution tools

* `gen_add`, `gen_union_forever`: separated-at-all-times parts evolve independently forever.
* `gen_eventually_periodic`: an eventually periodic board only visits finitely many states.
* `step_comp`, `gen_comp`: Life commutes with translations, rotations and reflections.
-/

namespace Life

theorem gen_add (m n : Nat) (A : Board) : gen (m + n) A = gen m (gen n A) := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => exact ih (step A)

theorem isEmpty_union {A B : Board} : IsEmpty (union A B) ↔ IsEmpty A ∧ IsEmpty B := by
  constructor
  · intro h; exact ⟨fun c => by have := h c; simp_all [union],
      fun c => by have := h c; simp_all [union]⟩
  · rintro ⟨hA, hB⟩ c; simp [union, hA c, hB c]

/-! ### Independence forever -/

/-- If two parts are separated at every generation, the union evolves as the union. -/
theorem gen_union_forever {A B : Board} (h : ∀ n, Separated (gen n A) (gen n B)) :
    ∀ n, gen n (union A B) = union (gen n A) (gen n B) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [gen_succ', gen_succ', gen_succ', ih, step_union (h n)]

/-- Separation of all future states follows from separated envelopes. -/
theorem separated_of_envelopes {A B EA EB : Board}
    (hA : ∀ n x, gen n A x = true → EA x = true) (hB : ∀ n x, gen n B x = true → EB x = true)
    (hE : Separated EA EB) : ∀ n, Separated (gen n A) (gen n B) :=
  fun n a b ha hb => hE a b (hA n a ha) (hB n b hb)

/-- A union of parts that never interact dies iff both parts die, at the later time. -/
theorem isEmpty_gen_union {A B : Board} (h : ∀ n, Separated (gen n A) (gen n B)) (n : Nat) :
    IsEmpty (gen n (union A B)) ↔ IsEmpty (gen n A) ∧ IsEmpty (gen n B) := by
  rw [gen_union_forever h, isEmpty_union]

/-! ### Eventually periodic boards -/

/-- If `gen t A` returns after `p > 0` steps, every state is one of the first `t + p`. -/
theorem gen_eventually_periodic {A : Board} {t p : Nat} (hp : 0 < p)
    (h : gen p (gen t A) = gen t A) : ∀ n, ∃ k < t + p, gen n A = gen k A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < t + p
    · exact ⟨n, hn, rfl⟩
    · obtain ⟨k, hk, hk'⟩ := ih (n - p) (by omega)
      refine ⟨k, hk, ?_⟩
      rw [← hk']
      have h1 : n = (n - p - t) + p + t := by omega
      have h2 : n - p = (n - p - t) + t := by omega
      conv_lhs => rw [h1, gen_add, gen_add, h, ← gen_add]
      conv_rhs => rw [h2]

/-- Envelope from periodicity: if every early state lies in `E`, all states do. -/
theorem gen_envelope_of_periodic {A E : Board} {t p : Nat} (hp : 0 < p)
    (h : gen p (gen t A) = gen t A) (hE : ∀ k < t + p, ∀ x, gen k A x = true → E x = true) :
    ∀ n x, gen n A x = true → E x = true := by
  intro n x hx
  obtain ⟨k, hk, hk'⟩ := gen_eventually_periodic hp h n
  exact hE k hk x (hk' ▸ hx)

/-! ### Symmetry -/

/-- `φ` is a Life symmetry with linear part `L` if it maps `c + d` to `φ c + L d` and `L`
permutes the neighbour offsets. Covers translations, rotations and reflections. -/
structure IsSym (φ L : Cell → Cell) : Prop where
  shift_eq : ∀ c d, φ (shift c d) = shift (φ c) (L d)
  perm : (offsets.map L).Perm offsets

theorem neighbors_comp {φ L : Cell → Cell} (hφ : IsSym φ L) (A : Board) (c : Cell) :
    neighbors (A ∘ φ) c = neighbors A (φ c) := by
  unfold neighbors
  have : offsets.countP (fun d => (A ∘ φ) (shift c d)) =
      (offsets.map L).countP (fun e => A (shift (φ c) e)) := by
    rw [List.countP_map]
    apply List.countP_congr
    intro d _
    simp [hφ.shift_eq]
  rw [this, hφ.perm.countP_eq]

theorem step_comp {φ L : Cell → Cell} (hφ : IsSym φ L) (A : Board) :
    step (A ∘ φ) = step A ∘ φ := by
  funext c
  simp only [step, Function.comp, neighbors_comp hφ]

theorem gen_comp {φ L : Cell → Cell} (hφ : IsSym φ L) (n : Nat) (A : Board) :
    gen n (A ∘ φ) = gen n A ∘ φ := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => simp only [gen, step_comp hφ, ih]

theorem isEmpty_comp {φ : Cell → Cell} (hφ : Function.Surjective φ) (A : Board) :
    IsEmpty (A ∘ φ) ↔ IsEmpty A := by
  constructor
  · intro h c; obtain ⟨c', rfl⟩ := hφ c; exact h c'
  · intro h c; exact h (φ c)

/-! #### The eight orientations plus a translation -/

theorem orient_shift (s : Fin 8) (c d : Cell) :
    orient s (shift c d) = shift (orient s c) (orient s d) := by
  obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d
  fin_cases s <;> simp [orient, shift] <;> omega

theorem orient_perm (s : Fin 8) : (offsets.map (orient s)).Perm offsets := by
  fin_cases s <;> decide

theorem isSym_isom (s : Fin 8) (v : Cell) : IsSym (isom s v) (orient s) where
  shift_eq c d := by
    obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d; obtain ⟨v1, v2⟩ := v
    fin_cases s <;> simp [isom, orient, shift] <;> omega
  perm := orient_perm s

theorem isom_surjective (s : Fin 8) (v : Cell) : Function.Surjective (isom s v) := by
  intro q
  obtain ⟨q1, q2⟩ := q; obtain ⟨v1, v2⟩ := v
  fin_cases s
  · exact ⟨(q1 - v1, q2 - v2), by simp [isom, orient, shift]⟩
  · exact ⟨(v1 - q1, q2 - v2), by simp [isom, orient, shift]⟩
  · exact ⟨(q1 - v1, v2 - q2), by simp [isom, orient, shift]⟩
  · exact ⟨(v1 - q1, v2 - q2), by simp [isom, orient, shift]⟩
  · exact ⟨(q2 - v2, q1 - v1), by simp [isom, orient, shift]⟩
  · exact ⟨(q2 - v2, v1 - q1), by simp [isom, orient, shift]⟩
  · exact ⟨(v2 - q2, q1 - v1), by simp [isom, orient, shift]⟩
  · exact ⟨(v2 - q2, v1 - q1), by simp [isom, orient, shift]⟩

theorem isom_injective (s : Fin 8) (v : Cell) : Function.Injective (isom s v) := by
  intro p q h
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
  fin_cases s <;> simp [isom, orient, shift] at h <;> simp only [Prod.mk.injEq] <;> omega

/-- Lifetimes are invariant under symmetries: `gen n (A ∘ isom s v)` is empty iff
`gen n A` is. -/
theorem isEmpty_gen_isom (s : Fin 8) (v : Cell) (n : Nat) (A : Board) :
    IsEmpty (gen n (A ∘ isom s v)) ↔ IsEmpty (gen n A) := by
  rw [gen_comp (isSym_isom s v), isEmpty_comp (isom_surjective s v)]

end Life
