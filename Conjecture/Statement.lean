import Conjecture.DieHard
import Conjecture.Pairs
import Conjecture.Certificate

/-!
# The 7-cell diehard conjecture

Any pattern of at most 7 live cells that eventually dies out is empty by generation 130.
Together with `dieHard_lifetime`, this says 130 is the longest lifespan of a dying
pattern with at most 7 cells.

Proof plan (see README.md):
* L1 `step_local`, L2 `step_union` (`LifeExec/Locality.lean`).
* L3 a cluster of ≤ 2 cells, separated from the rest, is gone after one step.
* L4 split the cells into clusters (components under Chebyshev distance ≤ 2); after one
  step only clusters of ≥ 3 cells remain, so either one cluster of 3..7 cells or two
  clusters of sizes 3+3 / 3+4.
* L5/L6 3- and 4-cell clusters settle into bounded envelopes; far-apart pairs never interact.
* L7 checked certificates for every remaining case (dies by 130, periodic, or escaping glider).
-/

namespace Life

theorem diehard_conjecture (S : List Cell) (hS : S.length ≤ 7) (h : DiesOut (ofList S)) :
    IsEmpty (gen 130 (ofList S)) :=
  diehard_of_allOK allOK_true S hS h

/-- The full result: 130 is attained (Die Hard) and never exceeded. -/
theorem max_lifetime_seven :
    (∃ S : List Cell, S.length = 7 ∧ IsEmpty (gen 130 (ofList S)) ∧
        ∀ n < 130, ¬ IsEmpty (gen n (ofList S))) ∧
    (∀ S : List Cell, S.length ≤ 7 → DiesOut (ofList S) → IsEmpty (gen 130 (ofList S))) :=
  ⟨⟨dieHard, rfl, dieHard_lifetime⟩, diehard_conjecture⟩

end Life
