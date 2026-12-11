import Std.Data.HashMap
import Conjecture.Compute

/-!
# Fate tables

A table maps canonical patterns to a fate: `die t` (empty after exactly `t` steps) or
`imm` (never empty). `tableOK` checks every entry locally against the entry of its
successor; `die_sound` / `imm_sound` turn a passing check into theorems. How the table was
produced (`build`) is irrelevant to soundness.

`imm` entries may also be justified directly by an *escape certificate* `esc`, a Boolean
test assumed sound (`EscSound`), discharged in `Conjecture/Escape.lean`.
-/

namespace Life

def EscSound (esc : Pat → Bool) : Prop :=
  ∀ K, esc K = true → ∀ n, ¬ IsEmpty (gen n (ofList K))

theorem congr_next (K : Pat) : Congr (step (ofList K)) (ofList (next K)) := by
  rw [← ofList_stepH]; exact congr_canon _

theorem valid_of_tableOK {esc : Pat → Bool} {T : Table} (hT : tableOK esc T = true)
    {K : Pat} {f : Fate} (h : T[K]? = some f) : validEntry esc T K f = true := by
  have hmem : (K, f) ∈ T.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.2 h
  exact List.all_eq_true.1 hT _ hmem

theorem die_sound {esc : Pat → Bool} {T : Table} (hT : tableOK esc T = true) :
    ∀ t K, T[K]? = some (.die t) → IsEmpty (gen t (ofList K)) := by
  intro t
  induction t with
  | zero =>
    intro K hK
    have := valid_of_tableOK hT hK
    simp only [validEntry, List.isEmpty_iff] at this
    subst this; intro c; rfl
  | succ t ih =>
    intro K hK
    have := valid_of_tableOK hT hK
    simp only [validEntry, decide_eq_true_eq] at this
    have h' := ih _ this
    rw [gen]
    exact ((congr_next K).gen t).isEmpty_iff.2 h'

theorem imm_sound {esc : Pat → Bool} (hesc : EscSound esc) {T : Table}
    (hT : tableOK esc T = true) : ∀ n K, T[K]? = some .imm → ¬ IsEmpty (gen n (ofList K)) := by
  intro n
  induction n with
  | zero =>
    intro K hK hE
    have := valid_of_tableOK hT hK
    simp only [validEntry, Bool.and_eq_true, Bool.not_eq_true'] at this
    cases K with
    | nil => simp at this
    | cons a K => have := hE a; simp [gen, ofList] at this
  | succ n ih =>
    intro K hK
    have := valid_of_tableOK hT hK
    simp only [validEntry, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this.2 with h | h
    · rw [gen]
      intro hE
      exact ih _ h (((congr_next K).gen n).isEmpty_iff.1 hE)
    · exact hesc K h (n + 1)

/-- The fate of a pattern (looked up via its canonical form) bounds its lifetime. -/
theorem fate_sound {esc : Pat → Bool} (hesc : EscSound esc) {T : Table}
    (hT : tableOK esc T = true) {P : Pat} {f : Fate} (hP : T[canon P]? = some f) :
    (∀ t, f = .die t → IsEmpty (gen t (ofList P))) ∧
    (f = .imm → ∀ n, ¬ IsEmpty (gen n (ofList P))) := by
  have hc := congr_canon P
  constructor
  · rintro t rfl
    exact (hc.gen t).isEmpty_iff.2 (die_sound hT t _ hP)
  · rintro rfl n hE
    exact imm_sound hesc hT n _ hP ((hc.gen n).isEmpty_iff.1 hE)

/-! ### Building a table (untrusted) -/

end Life
