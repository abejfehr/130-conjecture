import LifeExec.Locality

/-!
# A finite simulator, proved equal to the pointwise rule

`stepL` computes one generation on a list of live cells. `gen_ofList` shows that
iterating it agrees with the specification `gen`, so facts about finite patterns
can be settled by evaluation.
-/

namespace Life

/-- The 3×3 block of offsets around a cell (itself plus its eight neighbours). -/
def block : List Cell := (0, 0) :: offsets

/-- Every cell that could be alive in the next generation. -/
def candidates (S : List Cell) : List Cell :=
  (S.flatMap fun a => block.map (shift a)).eraseDups

def stepL (S : List Cell) : List Cell :=
  (candidates S).filter fun c => step (ofList S) c

def genL : Nat → List Cell → List Cell
  | 0, S => S
  | n + 1, S => genL n (stepL S)

theorem near_one_mem_block {a c : Cell} (h : Near 1 a c) :
    ∃ d ∈ block, c = shift a d := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨c1, c2⟩ := c
  simp only [Near] at h
  refine ⟨(c1 - a1, c2 - a2), ?_, by simp [shift]; omega⟩
  have hx : c1 - a1 = -1 ∨ c1 - a1 = 0 ∨ c1 - a1 = 1 := by omega
  have hy : c2 - a2 = -1 ∨ c2 - a2 = 0 ∨ c2 - a2 = 1 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    simp [hx, hy, block, offsets]

theorem mem_candidates {S : List Cell} {c : Cell} (h : step (ofList S) c = true) :
    c ∈ candidates S := by
  obtain ⟨a, ha, hn⟩ := step_local h
  obtain ⟨d, hd, rfl⟩ := near_one_mem_block hn
  simp only [ofList, List.contains_iff_mem] at ha
  simp only [candidates, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
  exact ⟨a, ha, d, hd, rfl⟩

theorem ofList_stepL (S : List Cell) : ofList (stepL S) = step (ofList S) := by
  funext c
  cases h : step (ofList S) c
  · simp [ofList, stepL, h]
  · simp [ofList, stepL, h, mem_candidates h]

theorem gen_ofList (n : Nat) (S : List Cell) : gen n (ofList S) = ofList (genL n S) := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih => simp only [gen, genL, ← ofList_stepL, ih]

theorem isEmpty_ofList_iff {S : List Cell} : IsEmpty (ofList S) ↔ S = [] := by
  constructor
  · intro h
    cases S with
    | nil => rfl
    | cons a S => have := h a; simp [ofList] at this
  · rintro rfl c; rfl

end Life
