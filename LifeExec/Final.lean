import LifeExec.Escape

/-!
# The final computational checks (executable part)

* `singleOK T`: every canonical cluster of 3–7 cells dies by generation 130 or is `imm`.
* `envOK K`: a 3/4-cell cluster becomes exactly periodic, and all its states stay within
  distance 4 of its initial cells.
* `pairOK T`: every *close* placement of a 3-cell cluster and a 3/4-cell cluster
  (separated, some cells within distance 10) dies by generation 130 or is `imm`.
* `(allOK ())`: builds the table (untrusted) and runs every check.
-/

set_option compiler.extract_closed false

namespace Life

def okFate (T : Table) (P : Pat) (bound : Nat) : Bool :=
  match T[canon P]? with
  | some (.die t) => decide (t ≤ bound)
  | some .imm => true
  | none => false

def singles (_ : Unit) : List Pat := level 3 ++ level 4 ++ level 5 ++ level 6 ++ level 7

def singleOK (T : Table) : Bool := (singles ()).all fun K => okFate T K 130

/-! ### Envelopes of small clusters -/

def nearSome (r : Int) (K : Pat) (x : Cell) : Bool := K.any fun c => decide (Near r x c)

/-- Every state before `t + p` lies within distance 4 of `K`, and state `t` recurs at `t + p`. -/
def envOKWith (K : Pat) (t p : Nat) : Bool :=
  decide (0 < p) && sameSet (iterH p (iterH t K)) (iterH t K) &&
  (List.range (t + p)).all fun j => (iterH j K).all (nearSome 4 K)

/-- Untrusted search for `(t, p)`. -/
def findTP (K : Pat) : Nat × Nat := Id.run do
  for t in List.range 20 do
    for p in (List.range 12).map (· + 1) do
      if sameSet (iterH p (iterH t K)) (iterH t K) then return (t, p)
  return (0, 0)

def envOK (K : Pat) : Bool := envOKWith K (findTP K).1 (findTP K).2

def smalls (_ : Unit) : List Pat := level 3 ++ level 4

def smallOK (_ : Unit) : Bool := (smalls ()).all envOK

/-! ### Close pairs -/

def inBox6 (K : Pat) : Bool := K.all fun c => 0 ≤ c.1 && c.1 ≤ 6 && 0 ≤ c.2 && c.2 ≤ 6

def boxOK (_ : Unit) : Bool := (smalls ()).all inBox6

/-- Translations to try: `[-16, 22]²` covers every close placement (see `Pairs.lean`). -/
def offsets39 (_ : Unit) : List Cell :=
  (List.range 39).flatMap fun i => (List.range 39).map fun j => (Int.ofNat i - 16, Int.ofNat j - 16)

def sepB (A B : Pat) : Bool := A.all fun x => B.all fun y => !(decide (Near 2 x y))
def closeB (A B : Pat) : Bool := A.any fun x => B.any fun y => decide (Near 10 x y)

/-- Is this placement close and separated, and if so does it die by 130 or never? -/
def pairCaseOK (T : Table) (K1 K2 : Pat) (s : Fin 8) (v : Cell) : Bool :=
  let K2' := K2.map (isom s v)
  !(sepB K1 K2' && closeB K1 K2') || okFate T (next (K1 ++ K2')) 129

def pairOK (T : Table) : Bool :=
  (level 3).all fun K1 => (smalls ()).all fun K2 => (List.finRange 8).all fun s =>
    (offsets39 ()).all fun v => pairCaseOK T K1 K2 s v

/-- Generation-1 states of close placements, deduplicated (untrusted; only seeds `build`). -/
def pairNexts (_ : Unit) : List Pat := Id.run do
  let mut acc : Std.HashSet Pat := {}
  for K1 in level 3 do
    for K2 in (smalls ()) do
      for s in List.finRange 8 do
        for v in (offsets39 ()) do
          let K2' := K2.map (isom s v)
          if sepB K1 K2' && closeB K1 K2' then
            acc := acc.insert (next (K1 ++ K2'))
  return acc.toList

/-! ### Everything -/

def bigTable (_ : Unit) : Table := build esc 30000 ((singles ()) ++ (pairNexts ()))

def allOK (_ : Unit) : Bool :=
  let T := bigTable ()
  boxOK () && smallOK () && tableOK esc T && singleOK T && pairOK T

end Life
