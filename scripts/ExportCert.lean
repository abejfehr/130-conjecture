import LifeExec.Final

/-!
# Export the fate table as a text certificate

`lake exe export-cert > certificate.tsv` writes the exact table that `allOK` builds and
checks, one entry per line (format: `docs/certificate-format.md`). Sort the lines
(`LC_ALL=C sort`) for a byte-reproducible file.
-/

open Life

def cellsStr (P : Pat) : String :=
  if P.isEmpty then "-" else ";".intercalate (P.map fun c => s!"{c.1},{c.2}")

def fateStr (T : Table) (K : Pat) : Fate → String
  | .die t => s!"d\t{t}"
  | .imm =>
    if decide (T[next K]? = some .imm) then "i"
    else
      let e := decompose K
      let gs := e.gliders.map fun (G, d) => s!"{(dir d).1},{(dir d).2}:{cellsStr G}"
      "e\t" ++ toString e.period ++ "\t" ++ cellsStr e.debris ++ "\t" ++ "\t".intercalate gs

def main : IO Unit := do
  let T := bigTable ()
  let out ← IO.getStdout
  for (K, f) in T do
    out.putStrLn (cellsStr K ++ "\t" ++ fateStr T K f)
