# The computational certificate

The Lean proof reduces the conjecture to finitely many facts about specific patterns, then
checks those facts by computation (`allOK_true` in
[`Conjecture/Certificate.lean`](../Conjecture/Certificate.lean)). That computation builds a
**fate table** in memory and verifies it. This document describes the published copy of
that table, which you can inspect or check yourself without Lean.

## Download

The certificate is attached to the GitHub release as `certificate.tsv.gz` (see the README
for the release link and SHA-256).

To regenerate it from source, byte for byte:

```
lake exe export-cert | LC_ALL=C sort > certificate.tsv
gzip -9n certificate.tsv
```

This takes about an hour. It writes exactly the table that `allOK` builds and checks.

## Format

The file is plain text with one table entry per line and tab-separated fields. Lines are
sorted bytewise.

```
<state> <TAB> d <TAB> <t>
<state> <TAB> i
<state> <TAB> e <TAB> <period> <TAB> <debris> <TAB> <dx,dy:glider> [<TAB> <dx,dy:glider> ...]
```

- **`<state>`** is a set of live cells written as `x,y;x,y;…`, or `-` for the empty set. It
  is always in **canonical form**: of the 8 rotations and reflections, each translated so that
  its minimum x and minimum y are 0 and its cells sorted lexicographically, it is the
  lexicographically least. Two states have the same canonical form exactly when they are
  congruent.
- **`d t`** means the state *dies in exactly `t` generations*. For `t = 0` the state must be
  `-`. For `t > 0`, the canonical form of its successor must have entry `d (t−1)`.
- **`i`** means the state is *immortal by succession*. The state is nonempty, and the
  canonical form of its successor has an immortal entry (`i` or `e`). Cycles of `i` entries
  are allowed: every state on such a cycle is nonempty, so by induction none of its
  generations is empty.
- **`e`** means the state is *immortal by escape certificate*. Its fields are the debris
  period `p`, the debris cells, and one field per glider: the direction it moves every
  4 generations (`1,1`, `1,-1`, `-1,1` or `-1,-1`) followed by its 5 cells. These cells use
  the same coordinates as the state. See [escape-certificates.md](escape-certificates.md)
  for what is checked and why it suffices.

Directions and coordinates follow the usual mathematical convention: `x` increases to the
right, `y` increases upward. Life is symmetric, so the convention doesn't affect any check.

## What a verifier must check

[`verify/verify_certificate.py`](../verify/verify_certificate.py) is an independent
standard-library Python implementation. It shares no code with Lean and checks four facts:

| | fact | why the proof needs it |
|---|---|---|
| F1 | every entry is valid as defined above (successor lookups, every escape certificate) | the fates are true |
| F2 | every cluster of 3–7 cells (connected at Chebyshev distance ≤ 2) has an entry `d t` with `t ≤ 130`, or an immortal entry | a single surviving cluster dies by 130 or never |
| F3 | every 3- and 4-cell cluster becomes periodic without leaving distance 4 of its starting cells | clusters more than 10 apart never interact |
| F4 | for every placement of a 3-cell cluster and a 3- or 4-cell cluster with all cells ≥ 3 apart and some pair ≤ 10 apart, the generation-1 state has `d t` with `t ≤ 129`, or an immortal entry | close pairs die by 130 or never |

Run it with:

```
python3 verify/verify_certificate.py certificate.tsv.gz
```

It takes about 10 minutes and a few GB of memory. If everything checks it prints
`CERTIFICATE OK` and summary statistics, including the longest lifetime found and every
pattern that attains it. That is 130, attained by 16 patterns up to symmetry. All 16 are
Die Hard variants and coincide from generation 6 on. Otherwise it prints `CERTIFICATE INVALID` and the first
failing line.

The mathematics that turns F1–F4 into the theorem is proved in Lean and is not re-checked
by the script:

- small clusters vanish;
- the case split into one cluster or a pair;
- the enumeration of clusters by growth is complete;
- the envelope and separation arguments;
- soundness of the escape certificates.
