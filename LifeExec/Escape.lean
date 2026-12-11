import LifeExec.Exec

/-!
# Escape certificates (executable part)

A state `K` *escapes* if it splits as `debris ∪ G₁ ∪ … ∪ Gₖ` (k ≥ 1) where
* `debris` is periodic: `stepᵖ debris = debris`;
* each `Gᵢ` is a glider: `step⁴ Gᵢ = Gᵢ + dir dᵢ`, all four phases nonempty;
* every glider is separated from the debris and from every other glider by a linear
  functional whose gap can only grow (see `Conjecture/Escape.lean`).

`decompose` (untrusted) proposes the split; `escCheck` verifies it.
-/

set_option compiler.extract_closed false

namespace Life

def iterH : Nat → Pat → Pat
  | 0, P => P
  | n + 1, P => iterH n (stepH P)

/-- Set equality of two patterns. -/
def sameSet (A B : Pat) : Bool :=
  let HA : Std.HashSet Cell := Std.HashSet.ofList A
  let HB : Std.HashSet Cell := Std.HashSet.ofList B
  A.all (fun x => HB.contains x) && B.all (fun x => HA.contains x)

/-- The four diagonal glider directions (displacement per 4 generations). -/
def dir : Fin 4 → Cell
  | 0 => (1, 1)
  | 1 => (1, -1)
  | 2 => (-1, 1)
  | 3 => (-1, -1)

/-- `x · u` for the linear functional in direction `u`. -/
def dot (u x : Cell) : Int := u.1 * x.1 + u.2 * x.2

structure EscData where
  debris : Pat
  period : Nat
  gliders : List (Pat × Fin 4)
  deriving Inhabited

/-- Union of the states of `P` over `n` consecutive generations. -/
def envelope (n : Nat) (P : Pat) : Pat := (List.range n).flatMap fun j => iterH j P

def gliderOK (G : Pat) (d : Fin 4) : Bool :=
  sameSet (iterH 4 G) (G.map fun x => shift x (dir d)) &&
  (List.range 4).all fun j => !(iterH j G).isEmpty

/-- Glider `(G, d)` runs ahead of the static envelope `E` in its own direction. -/
def aheadOf (G : Pat) (d : Fin 4) (E : Pat) : Bool :=
  (envelope 4 G).all fun x => E.all fun y => dot (dir d) x - dot (dir d) y ≥ 6

/-- Two gliders never meet. -/
def gliderPairOK (G : Pat) (d : Fin 4) (H : Pat) (e : Fin 4) : Bool :=
  let EG := envelope 4 G
  let EH := envelope 4 H
  if d = e then
    EG.all fun x => EH.all fun y => !(decide (Near 2 x y))
  else
    let w : Cell := ((dir d).1 - (dir e).1, (dir d).2 - (dir e).2)
    let n1 := w.1.natAbs + w.2.natAbs
    EG.all fun x => EH.all fun y => dot w x - dot w y ≥ 3 * (n1 : Int)

def pairwiseOK : List (Pat × Fin 4) → Bool
  | [] => true
  | (G, d) :: rest => rest.all (fun (H, e) => gliderPairOK G d H e) && pairwiseOK rest

def escCheck (K : Pat) (e : EscData) : Bool :=
  let parts := e.debris ++ (e.gliders.map Prod.fst).flatten
  sameSet K parts &&
  decide (0 < e.period) && sameSet (iterH e.period e.debris) e.debris &&
  !e.gliders.isEmpty &&
  e.gliders.all (fun (G, d) => gliderOK G d) &&
  (let ED := envelope e.period e.debris
   e.gliders.all fun (G, d) => aheadOf G d ED) &&
  pairwiseOK e.gliders

/-! ### Proposing a decomposition (untrusted) -/

/-- Connected components under Chebyshev distance ≤ 2. -/
partial def components (K : Pat) : List Pat := Id.run do
  let mut left : Std.HashSet Cell := Std.HashSet.ofList K
  let mut comps : List Pat := []
  for c in K do
    if left.contains c then
      left := left.erase c
      let mut stack := [c]
      let mut comp : Pat := []
      while !stack.isEmpty do
        let x := stack.head!
        stack := stack.tail
        comp := x :: comp
        for d in nb24 do
          let y := shift x d
          if left.contains y then
            left := left.erase y
            stack := y :: stack
      comps := comp :: comps
  return comps

def findPeriod (D : Pat) (pmax : Nat) : Nat :=
  ((List.range pmax).map (· + 1)).find? (fun p => sameSet (iterH p D) D) |>.getD 0

def decompose (K : Pat) : EscData := Id.run do
  let mut debris : Pat := []
  let mut gliders : List (Pat × Fin 4) := []
  for C in components K do
    match (if C.length == 5 then (List.finRange 4).find? (gliderOK C) else none) with
    | some d => gliders := (C, d) :: gliders
    | none => debris := C ++ debris
  return { debris, period := findPeriod debris 60, gliders }

def esc (K : Pat) : Bool := escCheck K (decompose K)

end Life
