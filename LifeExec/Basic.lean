/-!
# Conway's Game of Life on ℤ²

A board is an arbitrary (possibly infinite) set of live cells, given as `Cell → Bool`.
`step` is the standard B3/S23 rule, defined pointwise, so the specification does not
depend on any finite representation.
-/

namespace Life

abbrev Cell := Int × Int
abbrev Board := Cell → Bool

/-- The eight neighbour offsets. -/
def offsets : List Cell :=
  [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]

def shift (c d : Cell) : Cell := (c.1 + d.1, c.2 + d.2)

/-- Number of live neighbours of `c`. -/
def neighbors (A : Board) (c : Cell) : Nat :=
  offsets.countP fun d => A (shift c d)

/-- One generation (B3/S23). -/
def step (A : Board) : Board := fun c =>
  neighbors A c == 3 || (neighbors A c == 2 && A c)

/-- `gen n A` is the board after `n` generations. -/
def gen : Nat → Board → Board
  | 0, A => A
  | n + 1, A => gen n (step A)

def IsEmpty (A : Board) : Prop := ∀ c, A c = false

def ofList (S : List Cell) : Board := fun c => S.contains c

def union (A B : Board) : Board := fun c => A c || B c

/-- Chebyshev distance `≤ r`, stated with linear inequalities so `omega` can use it. -/
def Near (r : Int) (a b : Cell) : Prop :=
  a.1 - b.1 ≤ r ∧ b.1 - a.1 ≤ r ∧ a.2 - b.2 ≤ r ∧ b.2 - a.2 ≤ r

instance (r : Int) (a b : Cell) : Decidable (Near r a b) := by unfold Near; infer_instance

/-- Every live cell of `A` is at Chebyshev distance `≥ 3` from every live cell of `B`. -/
def Separated (A B : Board) : Prop :=
  ∀ a b, A a = true → B b = true → ¬ Near 2 a b

/-- A board dies out if it is eventually empty. -/
def DiesOut (A : Board) : Prop := ∃ n, IsEmpty (gen n A)

end Life
