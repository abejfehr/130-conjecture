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

## Build

```
lake exe cache get && lake build
lake env lean scripts/Axioms.lean   # prints the axioms of the main theorem
```

The toolchain is pinned in `lean-toolchain`; install it with elan. The project depends on
Mathlib `v4.36.0`, whose prebuilt cache `cache get` downloads. `Conjecture/Certificate.lean`
takes about two hours and a few GB of memory, because it builds and checks the full fate
table natively.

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

- Every pattern that reaches 130 is Die Hard, in some orientation or placement.
- Six patterns, Acorn and its relatives, were not resolved within 3,000 generations. All
  six reach debris plus escaping gliders within 20,000 generations.
- The Lean run reproduced this. It built 2,297,209 single clusters plus 33,339 distinct
  close-pair successors into a 2,439,347-entry table, with no unresolved cases.
