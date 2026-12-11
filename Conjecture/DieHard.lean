import LifeExec.Finite

/-!
# Die Hard dies at exactly generation 130

```
......O.
OO......
.O...OOO
```
-/

namespace Life

def dieHard : List Cell := [(6, 0), (0, 1), (1, 1), (1, 2), (5, 2), (6, 2), (7, 2)]

theorem dieHard_gen130 : IsEmpty (gen 130 (ofList dieHard)) := by
  rw [gen_ofList, isEmpty_ofList_iff]
  native_decide

theorem dieHard_gen129 : ¬ IsEmpty (gen 129 (ofList dieHard)) := by
  rw [gen_ofList, isEmpty_ofList_iff]
  native_decide

/-- Die Hard dies out, and its lifetime is exactly 130 generations. -/
theorem dieHard_lifetime :
    IsEmpty (gen 130 (ofList dieHard)) ∧ ∀ n < 130, ¬ IsEmpty (gen n (ofList dieHard)) :=
  ⟨dieHard_gen130, fun _ hn he => dieHard_gen129 (isEmpty_mono (by omega) he)⟩

end Life
