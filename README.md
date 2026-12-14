# The 7-cell diehard conjecture in Lean 4

**Claim.** In Conway's Game of Life, every pattern of at most 7 live cells that eventually
dies out is empty by generation 130, and Die Hard attains 130.

```lean
theorem Life.max_lifetime_seven :
    (∃ S : List Cell, S.length = 7 ∧ IsEmpty (gen 130 (ofList S)) ∧
        ∀ n < 130, ¬ IsEmpty (gen n (ofList S))) ∧
    (∀ S : List Cell, S.length ≤ 7 → DiesOut (ofList S) → IsEmpty (gen 130 (ofList S)))
```

The proof contains no `sorry`. The only trusted computation is `native_decide`; see
[Trust](#trust).

## Scope: this is about patterns that die

The theorem covers only patterns that **eventually become empty**. It does *not* say that
every 7-cell pattern settles within 130 generations, and that statement is false:

- **Acorn** is a 7-cell pattern. It runs for 5,206 generations before it stabilizes, at 633
  cells, and gliders that never stop escape from it. It never dies.
- About a fifth of all 7-cell clusters never die (see the table below). Some settle into
  still lifes or oscillators. Others, like Acorn, throw off gliders forever.

So the precise claim is: among patterns of at most 7 cells *that die out*, none lasts past
generation 130, and Die Hard lasts exactly 130. The hypothesis `DiesOut (ofList S)` in
`diehard_conjecture` is essential.

Patterns that never die still have to be handled. If one were misclassified, it could hide
a longer-lived dying pattern. The proof shows each one never becomes empty, either by
reaching a repeated state or by an [escape certificate](docs/escape-certificates.md).

## Build

```
lake exe cache get && lake build
lake env lean scripts/Axioms.lean   # prints the axioms of the main theorem
```

The toolchain is pinned in `lean-toolchain`; install it with elan. The project depends on
Mathlib `v4.36.0`, whose prebuilt cache `cache get` downloads. `Conjecture/Certificate.lean`
takes about two hours and a few GB of memory, because it builds and checks the full fate
table natively.

## The certificate: check it without Lean

The finite computation at the heart of the proof is published as a standalone file: the
[`certificate-v1` release](https://github.com/abejfehr/130-conjecture/releases/tag/certificate-v1),
asset `certificate.tsv.gz`. It is 39 MB compressed and 203 MB as text.

- It has **2,439,347** entries:
  - 1,881,102 states that die, each with its exact lifetime;
  - 558,136 states that are immortal because they reach a repeated state or an immortal
    state;
  - **109** states that are immortal by
    [escape certificate](docs/escape-certificates.md).
- `sha256(certificate.tsv) = a95c1223961933e91eed0b98dafcef39d366d1326d7e3314b13b717c0ef8e4c8`
- `sha256(certificate.tsv.gz) = 457327930b8d1e3c600ef08059614c0084decf799e38b0c2cb207cab3df287e7`
- The format, and exactly what must be checked, are in
  [docs/certificate-format.md](docs/certificate-format.md).
- [`verify/verify_certificate.py`](verify/verify_certificate.py) is an independent checker.
  It is about 360 lines of standard-library Python and shares no code with the Lean
  development. It re-checks every entry and every escape certificate. It also re-enumerates
  every cluster and close pair the proof needs, and confirms that each one is covered:

  ```
  python3 verify/verify_certificate.py certificate.tsv.gz   # ~10 minutes, prints CERTIFICATE OK
  ```

- To regenerate the file byte for byte from the Lean sources:
  `lake exe export-cert | LC_ALL=C sort > certificate.tsv`

**How escape certificates work.** The novel ingredient is the escape certificate. It is a
finite, checkable proof that debris plus gliders never dies, using linear functionals whose
gaps can only grow. [docs/escape-certificates.md](docs/escape-certificates.md) explains it,
with diagrams drawn from a real certificate.

## Layout

Two libraries:

- `LifeExec`: Mathlib-free, precompiled to native code. It holds the definitions and
  everything that runs.
- `Conjecture`: uses Mathlib. It holds the proofs.

| File | Contents |
|---|---|
| `LifeExec/Basic.lean` | `Board := Int × Int → Bool`, pointwise B3/S23 `step`, `gen`, `Near`, `Separated`, `DiesOut` |
| `LifeExec/Locality.lean` | L1 `step_local` (births are local), L2 `step_union` (separated parts evolve independently) |
| `LifeExec/Finite.lean` | list simulator, proved equal to `gen` |
| `LifeExec/Exec.lean` | hash-set step, canonical forms, cluster enumeration `level n`, fate table + checker `tableOK`, untrusted table builder |
| `LifeExec/Escape.lean` | escape-certificate checker (periodic debris + gliders separated by linear functionals) |
| `LifeExec/Final.lean` | the final checks `singleOK`, `smallOK`, `boxOK`, `pairOK`, bundled as `allOK` |
| `Conjecture/Small.lean` | L3: clusters of ≤ 2 cells vanish |
| `Conjecture/Clusters.lean` | L4: cluster graph (Mathlib `SimpleGraph`), `reduction` to one cluster or a 3+3 / 3+4 pair |
| `Conjecture/Evolution.lean` | independence forever, periodic envelopes, Life commutes with the 8 orientations and translations |
| `Conjecture/Growth.lean` | every connected cluster is grown cell by cell |
| `Conjecture/Congr.lean` | the isometry group; congruence of boards |
| `Conjecture/Compute.lean` | the fast step is correct; canonical forms are congruent to the input; the enumeration is complete |
| `Conjecture/Table.lean` | soundness of the fate table (`fate_sound`) |
| `Conjecture/Escape.lean` | soundness of escape certificates (`esc_sound`) |
| `Conjecture/Pairs.lean` | L5–L7: envelopes, far pairs never interact, close pairs are in the checked range, final assembly `diehard_of_allOK` |
| `Conjecture/Certificate.lean` | `allOK_true : allOK () = true := by native_decide` |
| `Conjecture/DieHard.lean` | Die Hard is empty at gen 130 and nonempty before (`native_decide`) |
| `Conjecture/Statement.lean` | `diehard_conjecture`, `max_lifetime_seven` |
| `scripts/ExportCert.lean` | `lake exe export-cert`: writes the fate table as the published certificate |
| `scripts/Axioms.lean` | prints the axioms of the main theorem |
| `verify/verify_certificate.py` | independent Python checker for the certificate |
| `docs/` | escape-certificate write-up, certificate format, figures (`docs/figures/make_figures.py`) |
| `search/search.py` | exploratory Python search that guided the lemma plan |

## Proof outline

Clusters are the connected components of live cells under Chebyshev distance ≤ 2, so
distinct clusters are ≥ 3 apart.

1. **L1** a cell alive after one step is within distance 1 of a live cell.
2. **L2** if `A` and `B` are ≥ 3 apart, `step (A ∪ B) = step A ∪ step B`.
3. **L3** a cluster of ≤ 2 cells vanishes in one step.
4. **L4** after one step only clusters of ≥ 3 cells matter. What remains is either one
   cluster of 3–7 cells, or two clusters of sizes 3+3 or 3+4.
5. **Single cluster.**
   - It is grown cell by cell, so it is congruent to an entry of `level n`.
   - The checked fate table says that entry dies by generation 130 or never dies.
   - "Never dies" has one of two checked justifications:
     - a coinductive chain of table entries;
     - an escape certificate: periodic debris plus gliders whose separation only grows.
6. **Pair, far apart (> 10).**
   - Every 3- or 4-cell cluster becomes periodic and never leaves distance 4 of its
     starting cells (checked by `smallOK`).
   - So the two clusters never interact, and each one's fate gives the pair's fate.
7. **Pair, close (≤ 10).**
   - Move to the frame of the first cluster.
   - The checked patterns lie in `[0,6]²`, so the relative translation lies in `[-16,22]²`.
   - `pairOK` checks every placement in that range: generation 1 dies by generation 129 more,
     or never dies.

## Trust

- `native_decide` trusts the Lean compiler and runtime in addition to the kernel. It is used
  twice: for the Die Hard trajectory, and for `allOK_true`.
- The table builder, `canon`, and the decomposition into debris and gliders are untrusted.
  Their outputs are checked by verified Boolean checkers. The only proved fact about `canon`
  is that its output is congruent to its input.
- A kernel-only proof would need a different representation. Plain `decide +kernel` on the
  list simulator did not finish within 10 minutes for Die Hard alone.

## Search results (`search/results7.txt`, ~40 min in CPython)

| Case | Count | Dies | Periodic | Glider escape | Max lifetime (dying) |
|---|---|---|---|---|---|
| single cluster, 3–6 cells | 125,252 | 105,898 | 18,924 | 430 | 46 |
| single cluster, 7 cells | 2,171,957 | 1,763,000 | 395,674 | 13,283 | 86 |
| pair 3+3 (distinct gen-1 states) | 1,587 | 513 | 1,074 | 0 | < 129 |
| pair 3+4 (distinct gen-1 states) | 23,263 | 5,837 | 17,273 | 153 | **130** |

- **Die Hard is not the only 7-cell pattern that lasts exactly 130 generations.** The
  verifier finds 16, up to rotation and reflection, and all 16 are variants of Die Hard:
  - its 3-cell L can face any of 4 ways, all of which become the same 2×2 block in one step;
  - that block can sit in any of 4 positions relative to the 4-cell piece;
  - from generation 6 on, all 16 are the same state up to symmetry.

  So 130 is the maximum, and every pattern attaining it is Die Hard, or Die Hard after a few
  generations.
- Six patterns, Acorn and its relatives, were not resolved within 3,000 generations. All
  six reach debris plus escaping gliders within 20,000 generations.
- The Lean run reproduced this. It built 2,297,209 single clusters plus 33,339 distinct
  close-pair successors into a 2,439,347-entry table, with no unresolved cases.
