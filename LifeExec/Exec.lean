import Std.Data.HashSet
import Std.Data.HashMap
import LifeExec.Finite

/-!
# Executable definitions (Mathlib-free, compiled to native code)

Everything `native_decide` runs lives here, so that it can be precompiled without
compiling Mathlib. Correctness proofs are in `Evolution.lean`, `Congr.lean`,
`Compute.lean` and `Table.lean`.
-/

set_option compiler.extract_closed false

namespace Life

/-! ### Grid isometries -/

/-- The eight linear isometries of `ℤ²` preserving the grid, indexed by `Fin 8`. -/
def orient : Fin 8 → Cell → Cell
  | 0 => fun p => (p.1, p.2)
  | 1 => fun p => (-p.1, p.2)
  | 2 => fun p => (p.1, -p.2)
  | 3 => fun p => (-p.1, -p.2)
  | 4 => fun p => (p.2, p.1)
  | 5 => fun p => (-p.2, p.1)
  | 6 => fun p => (p.2, -p.1)
  | 7 => fun p => (-p.2, -p.1)

/-- Orientation `s` followed by translation by `v`. -/
def isom (s : Fin 8) (v : Cell) (p : Cell) : Cell := shift (orient s p) v

abbrev Pat := List Cell

/-! ### Fast step -/

def stepH (S : Pat) : Pat :=
  let H : Std.HashSet Cell := Std.HashSet.ofList S
  let C : Std.HashSet Cell := Std.HashSet.ofList (S.flatMap fun a => block.map (shift a))
  C.toList.filter fun c => step (fun x => H.contains x) c

/-! ### Canonical forms -/

def cellLE (a b : Cell) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- The image of `S` under `isom s v`, sorted. -/
def mapIsom (S : Pat) (s : Fin 8) (v : Cell) : Pat := (S.map (isom s v)).mergeSort cellLE

def patLT : Pat → Pat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then patLT as bs else cellLE a b

def minFst (S : Pat) : Int := S.foldl (fun m c => min m c.1) (S.headD (0, 0)).1

def minSnd (S : Pat) : Int := S.foldl (fun m c => min m c.2) (S.headD (0, 0)).2

/-- Orientation `s` and the translation that moves the image to the origin. -/
def normAt (S : Pat) (s : Fin 8) : Cell :=
  let T := S.map (orient s)
  (-minFst T, -minSnd T)

/-- The chosen isometry (unverified heuristic: lexicographically least image). -/
def canonIsom (S : Pat) : Fin 8 × Cell :=
  (List.finRange 8).foldl (fun best s =>
    let v := normAt S s
    if patLT (mapIsom S s v) (mapIsom S best.1 best.2) then (s, v) else best)
    (0, normAt S 0)

def canon (S : Pat) : Pat := mapIsom S (canonIsom S).1 (canonIsom S).2

/-! ### Enumeration by growth -/

/-- Offsets at Chebyshev distance 1 or 2. -/
def nb24 : List Cell :=
  [(-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2),
   (0, -2), (0, -1), (0, 1), (0, 2), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2),
   (2, -2), (2, -1), (2, 0), (2, 1), (2, 2)]

/-- All one-cell extensions of `P` by a new cell within distance 2. -/
def ext (P : Pat) : List Pat :=
  P.flatMap fun p => nb24.filterMap fun d =>
    let y := shift p d
    if P.contains y then none else some (y :: P)

def nextLevel (L : List Pat) : List Pat :=
  (Std.HashSet.ofList (L.flatMap fun P => (ext P).map canon)).toList

def level : Nat → List Pat
  | 0 => []
  | 1 => [[(0, 0)]]
  | n + 2 => nextLevel (level (n + 1))

/-! ### Fate tables -/

inductive Fate
  | die (t : Nat)
  | imm
  deriving DecidableEq, Repr, Inhabited, Hashable

abbrev Table := Std.HashMap Pat Fate

def next (K : Pat) : Pat := canon (stepH K)

def validEntry (esc : Pat → Bool) (T : Table) (K : Pat) : Fate → Bool
  | .die 0 => K.isEmpty
  | .die (t + 1) => decide (T[next K]? = some (.die t))
  | .imm => !K.isEmpty && (decide (T[next K]? = some .imm) || esc K)

def tableOK (esc : Pat → Bool) (T : Table) : Bool :=
  T.toList.all fun (K, f) => validEntry esc T K f

/-- Follow `P` until a known state, a cycle, an escape certificate, or `tmax` steps;
record the fates of all states visited. (Untrusted: results are re-checked by `tableOK`.) -/
partial def explore (esc : Pat → Bool) (tmax : Nat) (T : Table) (P : Pat) : Table := Id.run do
  let mut traj : Array Pat := #[]
  let mut seen : Std.HashSet Pat := {}
  let mut s := canon P
  let mut res : Option Fate := none
  let mut T := T
  while res.isNone do
    if let some f := T[s]? then
      res := some f
    else if s.isEmpty then
      T := T.insert s (.die 0); res := some (.die 0)
    else if seen.contains s then
      res := some .imm
    else if traj.size ≥ tmax then
      break
    else if traj.size ≥ 200 && traj.size % 50 == 0 && esc s then
      T := T.insert s .imm; res := some .imm
    else
      traj := traj.push s
      seen := seen.insert s
      s := next s
  match res with
  | none => return T
  | some r =>
    let mut r := r
    for i in [0:traj.size] do
      let K := traj[traj.size - 1 - i]!
      r := match r with
        | .die t => .die (t + 1)
        | .imm => .imm
      T := T.insert K r
    return T

def build (esc : Pat → Bool) (tmax : Nat) (starts : List Pat) : Table :=
  starts.foldl (explore esc tmax) {}

end Life
