#!/usr/bin/env python3
"""Independent checker for the 7-cell diehard certificate.

This program shares no code with the Lean development. Using only the Python standard
library, it re-checks every computational fact the Lean proof relies on:

  F1  The fate table is internally valid. Every entry
        "d t"  (dies in exactly t generations), "i" (immortal: successor is immortal), or
        "e"    (immortal: escape certificate)
      is checked against an independent implementation of B3/S23. Every escape
      certificate is checked in full.
  F2  Every cluster of 3..7 cells (connected under Chebyshev distance <= 2) is in the table,
      with fate "dies within 130" or "immortal".
  F3  Every 3- or 4-cell cluster becomes periodic and never leaves distance 4 of its
      starting cells.
  F4  Every *close* placement of a 3-cell cluster and a 3- or 4-cell cluster (all cells at
      distance >= 3, some pair at distance <= 10) has a generation-1 state that is in the
      table with fate "dies within 129" or "immortal".

It also reports the longest lifetimes it sees and which starting patterns attain them.

The mathematical reduction from "any pattern of <= 7 cells" to F1-F4 is proved in Lean
(see README.md); this script checks only the data.

Usage:  python3 verify_certificate.py certificate.tsv[.gz]
Runtime: about 10 minutes in CPython; peak memory a few GB.
"""
import gzip
import sys
import time
from collections import Counter

NB1 = [(dx, dy) for dx in (-1, 0, 1) for dy in (-1, 0, 1) if (dx, dy) != (0, 0)]
NB2 = [(dx, dy) for dx in range(-2, 3) for dy in range(-2, 3) if (dx, dy) != (0, 0)]
SYMS = [lambda x, y: (x, y), lambda x, y: (-x, y), lambda x, y: (x, -y), lambda x, y: (-x, -y),
        lambda x, y: (y, x), lambda x, y: (-y, x), lambda x, y: (y, -x), lambda x, y: (-y, -x)]
DIRS = {(1, 1), (1, -1), (-1, 1), (-1, -1)}
IMM = -1

T0 = time.time()


def log(msg):
    print(f"[{time.time() - T0:7.0f}s] {msg}", file=sys.stderr, flush=True)


class CertificateError(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CertificateError(msg)


# ------------------------------------------------------------------ Life and symmetry

def step(cells):
    cnt = Counter()
    for x, y in cells:
        for dx, dy in NB1:
            cnt[(x + dx, y + dy)] += 1
    return frozenset(c for c, n in cnt.items() if n == 3 or (n == 2 and c in cells))


def iterate(cells, n):
    for _ in range(n):
        cells = step(cells)
    return cells


def norm(cells):
    if not cells:
        return ()
    mx = min(c[0] for c in cells)
    my = min(c[1] for c in cells)
    return tuple(sorted((x - mx, y - my) for x, y in cells))


def canon(cells):
    """Least translation-normalized image under the 8 grid symmetries."""
    return min(norm([f(x, y) for x, y in cells]) for f in SYMS)


def key(t):
    return ";".join(f"{x},{y}" for x, y in t) if t else "-"


def parse_cells(s):
    if s == "-":
        return ()
    return tuple(tuple(int(v) for v in c.split(",")) for c in s.split(";"))


def cheb(a, b):
    return max(abs(a[0] - b[0]), abs(a[1] - b[1]))


def dmin(A, B):
    return min(cheb(a, b) for a in A for b in B)


# ------------------------------------------------------------------ escape certificates

def envelope(cells, n):
    env, s = set(), frozenset(cells)
    for _ in range(n):
        env |= s
        s = step(s)
    return env


def dot(u, x):
    return u[0] * x[0] + u[1] * x[1]


def check_escape(K, period, debris, gliders):
    """State K = debris + gliders; debris has period `period`; gliders fly apart forever."""
    parts = set(debris)
    for _, G in gliders:
        parts |= set(G)
    require(parts == set(K), "escape: parts do not make up the state")
    require(period > 0, "escape: period must be positive")
    require(iterate(frozenset(debris), period) == frozenset(debris), "escape: debris not periodic")
    require(gliders, "escape: no gliders")
    envs = []
    for d, G in gliders:
        require(d in DIRS, "escape: bad direction")
        G = frozenset(G)
        require(iterate(G, 4) == frozenset((x + d[0], y + d[1]) for x, y in G),
                "escape: not a glider in the given direction")
        require(all(iterate(G, j) for j in range(4)), "escape: glider phase empty")
        envs.append(envelope(G, 4))
    ED = envelope(debris, period)
    for (d, _), EG in zip(gliders, envs):
        # the glider is ahead of all debris in its direction of travel, by >= 6
        require(all(dot(d, x) - dot(d, y) >= 6 for x in EG for y in ED),
                "escape: glider not ahead of debris")
    for i in range(len(gliders)):
        for j in range(i + 1, len(gliders)):
            d, e = gliders[i][0], gliders[j][0]
            EG, EH = envs[i], envs[j]
            if d == e:
                require(all(cheb(x, y) >= 3 for x in EG for y in EH),
                        "escape: parallel gliders too close")
            else:
                w = (d[0] - e[0], d[1] - e[1])
                gap = 3 * (abs(w[0]) + abs(w[1]))
                require(all(dot(w, x) - dot(w, y) >= gap for x in EG for y in EH),
                        "escape: gliders not separated by (d - e)")


# ------------------------------------------------------------------ F1: the table

def open_cert(path):
    return gzip.open(path, "rt") if path.endswith(".gz") else open(path)


def load_table(path):
    """Pass 1: read every entry, check keys are canonical and escape certificates hold."""
    table = {}
    n_esc = 0
    with open_cert(path) as f:
        for lineno, line in enumerate(f, 1):
            fields = line.rstrip("\n").split("\t")
            k = fields[0]
            K = parse_cells(k)
            require(key(canon(K)) == k, f"line {lineno}: key is not in canonical form")
            require(k not in table, f"line {lineno}: duplicate key")
            tag = fields[1]
            if tag == "d":
                t = int(fields[2])
                require(t >= 0, f"line {lineno}: negative lifetime")
                table[k] = t
            elif tag == "i":
                table[k] = IMM
            elif tag == "e":
                require(K, f"line {lineno}: empty state marked immortal")
                period = int(fields[2])
                debris = parse_cells(fields[3])
                gliders = []
                for g in fields[4:]:
                    d, cells = g.split(":")
                    gliders.append((tuple(int(v) for v in d.split(",")), parse_cells(cells)))
                try:
                    check_escape(K, period, debris, gliders)
                except CertificateError as err:
                    raise CertificateError(f"line {lineno}: {err}")
                table[k] = IMM
                n_esc += 1
            else:
                raise CertificateError(f"line {lineno}: unknown tag {tag!r}")
            if lineno % 250000 == 0:
                log(f"  read {lineno:,} entries")
    return table, n_esc


def check_transitions(path, table):
    """Pass 2: each 'd t' / 'i' entry agrees with its successor's entry."""
    with open_cert(path) as f:
        for lineno, line in enumerate(f, 1):
            fields = line.rstrip("\n").split("\t")
            K = parse_cells(fields[0])
            tag = fields[1]
            if tag == "e":
                continue
            if tag == "d" and int(fields[2]) == 0:
                require(not K, f"line {lineno}: 'd 0' entry is not empty")
                continue
            require(K, f"line {lineno}: empty state with nonzero fate")
            succ = table.get(key(canon(step(K))))
            if tag == "d":
                require(succ == int(fields[2]) - 1,
                        f"line {lineno}: successor does not die one step sooner")
            else:
                require(succ == IMM, f"line {lineno}: successor of 'i' entry is not immortal")
            if lineno % 250000 == 0:
                log(f"  checked {lineno:,} entries")


# ------------------------------------------------------------------ F2: single clusters

def clusters_by_size(nmax):
    levels = {1: {((0, 0),)}}
    for n in range(2, nmax + 1):
        nxt = set()
        for P in levels[n - 1]:
            Ps = set(P)
            for x, y in P:
                for dx, dy in NB2:
                    c = (x + dx, y + dy)
                    if c not in Ps:
                        nxt.add(canon(P + (c,)))
        levels[n] = nxt
        log(f"  {len(nxt):,} clusters of {n} cells")
    return levels


def check_singles(levels, table):
    worst = (-1, [])
    for n in range(3, 8):
        for P in levels[n]:
            f = table.get(key(P))
            require(f is not None, f"cluster {P} missing from table")
            require(f == IMM or f <= 130, f"cluster {P} lives {f} > 130 generations")
            if f > worst[0]:
                worst = (f, [P])
            elif f == worst[0]:
                worst[1].append(P)
    return worst


# ------------------------------------------------------------------ F3: envelopes

def check_envelope(P):
    seen = {}
    s = frozenset(P)
    states = []
    for t in range(200):
        if s in seen:
            break
        seen[s] = t
        states.append(s)
        s = step(s)
    else:
        raise CertificateError(f"cluster {P} not periodic within 200 generations")
    for st in states:
        require(all(min(cheb(x, c) for c in P) <= 4 for x in st),
                f"cluster {P} leaves distance 4")


# ------------------------------------------------------------------ F4: close pairs

def check_pairs(levels, table):
    """Since the two clusters are >= 3 apart, generation 1 is step(K1) | step(K2) (Life is
    local: a cell's fate depends only on its 3x3 neighbourhood), so each cluster is stepped
    once and only the union is looked up per placement."""
    smalls = sorted(levels[3]) + sorted(levels[4])
    n_place = 0
    worst = (-1, [])

    def lookup(state, desc):
        f = table.get(key(canon(state)))
        require(f is not None, f"pair {desc}: generation 1 not in table")
        require(f == IMM or f <= 129, f"pair {desc} lives {f + 1} > 130 generations")
        return f

    for i1, K1 in enumerate(sorted(levels[3])):
        S1 = step(K1)
        xs1 = [c[0] for c in K1]; ys1 = [c[1] for c in K1]
        for K2 in smalls:
            for K2o in {norm([f(x, y) for x, y in K2]) for f in SYMS}:
                S2 = list(step(K2o))
                D = [(a[0] - b[0], a[1] - b[1]) for a in K1 for b in K2o]
                xs2 = [c[0] for c in K2o]; ys2 = [c[1] for c in K2o]
                fixed = None  # fate when one side is empty after a step (independent of v)
                if not S2:
                    fixed = lookup(S1, f"{K1} + {K2o}")
                elif not S1:
                    fixed = lookup(S2, f"{K1} + {K2o}")
                for vx in range(min(xs1) - 10 - max(xs2), max(xs1) + 11 - min(xs2)):
                    for vy in range(min(ys1) - 10 - max(ys2), max(ys1) + 11 - min(ys2)):
                        d = min(max(abs(dx - vx), abs(dy - vy)) for dx, dy in D)
                        if d < 3 or d > 10:
                            continue
                        n_place += 1
                        if fixed is not None:
                            f = fixed
                        else:
                            gen1 = S1 | frozenset((x + vx, y + vy) for x, y in S2)
                            f = lookup(gen1, f"{K1} + {K2o} shifted by {(vx, vy)}")
                        if f + 1 > worst[0]:
                            worst = (f + 1, [])
                        if f + 1 == worst[0] and len(worst[1]) < 1000:
                            worst[1].append((K1, tuple(sorted((x + vx, y + vy) for x, y in K2o))))
        log(f"  first cluster {i1 + 1}/{len(levels[3])}, {n_place:,} placements")
    return n_place, worst


# ------------------------------------------------------------------ main

def main(path):
    log("F1: reading table, checking canonical keys and escape certificates")
    table, n_esc = load_table(path)
    n_die = sum(1 for f in table.values() if f != IMM)
    log(f"  {len(table):,} entries: {n_die:,} dying, {len(table) - n_die:,} immortal "
        f"({n_esc:,} by escape certificate)")
    log("F1: checking successor consistency")
    check_transitions(path, table)

    log("F2: enumerating clusters")
    levels = clusters_by_size(7)
    worst1 = check_singles(levels, table)
    log(f"  all clusters of 3..7 cells covered; longest-lived dying: {worst1[0]} generations")

    log("F3: envelopes of 3- and 4-cell clusters")
    for P in list(levels[3]) + list(levels[4]):
        check_envelope(P)
    log(f"  all {len(levels[3]) + len(levels[4])} stay within distance 4")

    log("F4: close pairs")
    n_place, worst2 = check_pairs(levels, table)
    log(f"  {n_place:,} close placements covered; longest-lived dying: {worst2[0]} generations")

    print("CERTIFICATE OK")
    print(f"  table entries:            {len(table):,}")
    print(f"  escape certificates:      {n_esc:,}")
    print(f"  clusters of 3..7 cells:   {sum(len(levels[n]) for n in range(3, 8)):,}")
    print(f"  close pair placements:    {n_place:,}")
    print(f"  longest single cluster:   {worst1[0]} generations")
    shapes = sorted({canon(set(a) | set(b)) for a, b in worst2[1]})
    print(f"  longest close pair:       {worst2[0]} generations, attained by "
          f"{len(worst2[1])} placement(s) forming {len(shapes)} pattern(s) up to symmetry:")
    for sh in shapes:
        print(f"    {key(sh)}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    try:
        main(sys.argv[1])
    except CertificateError as err:
        print(f"CERTIFICATE INVALID: {err}")
        sys.exit(1)
