# Escape certificates: proving a Life pattern never dies

To bound the lifetime of every *dying* 7-cell pattern, the proof also has to show that each
pattern which never dies really never dies. Otherwise a misclassified pattern could hide a
longer-lived dying one.

There are two ways to show this:

- **Repetition.** If the same state, up to translation and symmetry, occurs twice and is not
  empty, the pattern cycles forever. The fate table records this as a chain of `imm` entries.
  Each nonempty entry's successor is also `imm`, so by induction no generation is empty.
- **Escape.** Patterns like Acorn or the R-pentomino send gliders off to infinity. Their
  states never repeat, so repetition can't settle them. Simulating "forever" isn't an option
  either. An *escape certificate* is a finite, checkable witness that the pattern splits into
  pieces that will never meet again, at least one of which never dies.

This note explains the certificate and why checking it is enough. The checker is `escCheck`
in [`LifeExec/Escape.lean`](../LifeExec/Escape.lean). The soundness proof is `esc_sound` in
[`Conjecture/Escape.lean`](../Conjecture/Escape.lean). The independent Python re-implementation
is `check_escape` in
[`verify/verify_certificate.py`](../verify/verify_certificate.py).

## Notation

- Cells are integer points `x = (x₁, x₂)`.
- Two cells are *near* if their Chebyshev distance `max(|x₁ − y₁|, |x₂ − y₂|)` is at most 2.
- Two sets are *separated* if no cell of one is near a cell of the other, i.e. every pair
  is at distance ≥ 3.

**Locality (L2, `step_union`).** If `A` and `B` are separated, then
`step(A ∪ B) = step A ∪ step B`. A cell's next state depends only on its 3×3 neighbourhood,
and at distance ≥ 3 no 3×3 neighbourhood sees both sets.

So parts that stay separated at *every* generation evolve independently forever
(`gen_union_forever`). The certificate is a way of proving that kind of permanent separation
by checking finitely many cells.

## The certificate

A certificate for a state `K` has three parts:

| part | meaning | checked |
|---|---|---|
| debris `D`, period `p` | the stationary leftovers | `stepᵖ D = D` (exactly, not up to translation) |
| gliders `G₁ … G_k`, `k ≥ 1` | each with a diagonal direction `dᵢ ∈ {(±1, ±1)}` | `step⁴ Gᵢ = Gᵢ + dᵢ`, and each of the 4 phases is nonempty |
| the split | `K = D ∪ G₁ ∪ … ∪ G_k` | set equality |

In the proof, a separate untrusted function `decompose` proposes the split, and `escCheck`
verifies it.

![A real escape certificate](figures/escape-overview.svg)

*A real certificate (data in `figures/example.json`). It comes from the 6-cell cluster
`(0,0) (0,1) (2,1) (2,3) (3,2) (4,2)`. By generation 130 that cluster has become still-life
debris (grey: two blocks and a ship, so `p = 1`) and two gliders flying off in perpendicular
directions. The light cells are each glider's **envelope**: all cells it covers over its four
phases.*

### Envelopes

Let `E_D = D ∪ step D ∪ … ∪ stepᵖ⁻¹ D` be the debris envelope. Let
`E_G = G ∪ step G ∪ … ∪ step³ G` be a glider's envelope. While the pieces evolve on their
own:

- every future state of the debris lies in `E_D`;
- after `n = 4m + j` generations (`0 ≤ j < 4`), glider `G` lies in `E_G + m·d`.

So the motion of each piece is described by finitely many cells plus a known translation.
The certificate then has to show that these moving envelopes stay separated forever.

## Linear functionals that only grow

Separation forever is shown with **linear functionals** `f_u(x) = u·x = u₁x₁ + u₂x₂`. For each
pair of pieces, we choose `u` so that the gap in `f_u` between the two pieces can only grow
over time. Then we check that the gap starts large enough to imply separation.

### The gap lemma

For any `u` and any `z`, `|u·z| ≤ |u|₁ · max(|z₁|, |z₂|)`, where `|u|₁ = |u₁| + |u₂|`. So:

> if `u·x − u·y ≥ 3·|u|₁`, then `x` and `y` are at Chebyshev distance ≥ 3.

![The gap lemma](figures/gap-lemma.svg)

All three checks below have this form. In the Lean proof this is the `omega` step in
`glider_debris_sep` / `glider_pair_sep`.

### 1. Glider vs. debris: `u = d`

The glider moves along `d`. The debris stays in `E_D`. The certificate requires

    min { d·x : x ∈ E_G }  −  max { d·y : y ∈ E_D }  ≥  6 = 3·|d|₁.

After `4m + j` generations, every glider cell is some `x + m·d` with `x ∈ E_G`, so its
`f_d`-value has grown by `m·(d·d) = 2m`. The debris has not moved. The gap is therefore at
least `6 + 2m`, and by the gap lemma the two are separated.

![Glider vs debris](figures/glider-debris.svg)

### 2. Two gliders in different directions: `u = d − e`

Glider `G` moves along `d` and glider `H` along `e ≠ d`. Take `w = d − e`. The certificate
requires

    min { w·x : x ∈ E_G }  −  max { w·y : y ∈ E_H }  ≥  3·|w|₁.

After `m` periods the gap has changed by `m·(w·d − w·e) = m·|w|² > 0`. In the real-number
picture, the two gliders move apart along `w`.

The constant depends on the pair of directions:

- **perpendicular directions**, e.g. `(1,1)` and `(1,−1)`: `w = (0, ±2)`, so the required
  gap is `3·2 = 6`;
- **opposite directions**: `w = (±2, ±2)`, so the required gap is `3·4 = 12`.

![Two gliders](figures/glider-glider.svg)

*The two gliders from the example above: `d = (−1, 1)` and `e = (−1, −1)`, so
`w = (0, 2)` and the level lines of `w·x` are horizontal. The gap is 114, far more than the
required 6. Certificates are only attempted once a trajectory is long, so in practice the
gaps are generous.*

The check is directional: `G` must be *ahead* of `H` along `w`. Swapping the two gives
`w ↦ −w` and the same inequality, so the order in which the gliders are listed doesn't
matter.

### 3. Two gliders in the same direction

Both envelopes shift by the same `m·d`, so their relative position never changes. The check
is just that `E_G` and `E_H` are separated.

## Why this proves the pattern never dies

`esc_sound` proves the following by induction on the generation `n`:

1. Suppose that up to generation `n` each piece has evolved on its own. Then the debris is
   in `E_D` and each glider is in its shifted envelope.
2. By checks 1–3 and the gap lemma, all pieces are pairwise separated at generation `n`.
3. By locality (L2), one more step of the whole is the union of one step of each piece. So
   the pieces keep evolving on their own at generation `n + 1`.

So the state at every generation is `stepⁿ D ∪ stepⁿ G₁ ∪ … ∪ stepⁿ G_k`. A glider is never
empty: one of its four phases, shifted, is always present. So **the state is never empty**,
and the table entry `imm` is justified.

In Lean, the many-piece union is `bigUnion`, and separation is checked pairwise
(`pairwiseOK`). The induction is `gen_bigUnion`.

## What is trusted, and what is checked

- **Untrusted:** `decompose`, which splits a state into debris and gliders. It finds
  connected components, tests every 5-cell component for being a glider, and finds the
  debris period. If it guesses wrong, the check fails. It can never produce a false `imm`.
- **Checked:** every inequality above, over the actual envelopes (all cells of all phases).
  `escCheck` is a plain Boolean function. Its soundness theorem, `esc_sound`, is proved in
  Lean without computation.
- **When escape is used:** the table builder tries an escape certificate only on trajectories
  that are long (at least 200 generations) and haven't repeated. Different starting patterns
  usually run into the same glider-emitting states. So the final table of 2,439,347 entries
  needs only **109** escape certificates. Every other glider-producing pattern, Acorn
  included, reaches one of those 109 states through a chain of `imm` entries.

Each escape certificate in the [published certificate](certificate-format.md) is a line
tagged `e`, carrying `D`, `p`, and the list of `(dᵢ, Gᵢ)`. The Python verifier re-checks
each one with its own implementation of Life.
