"""Exploratory search for the 7-cell diehard conjecture, following the lemma plan.

Clusters = components of the graph on live cells with an edge when Chebyshev distance <= 2.
Distinct clusters are then at distance >= 3 and evolve independently for one step (L2).

Case A: single cluster of size 3..7 (any extra clusters of size <= 2 vanish at gen 1, L3).
Case B: two clusters of sizes 3+3 or 3+4 (+ possibly 1 vanishing cell).

For each case we compute the fate: dies at generation t, periodic (possibly translating),
or unresolved (no repeat within TMAX generations -- e.g. glider + debris).
"""
import sys
from collections import Counter

TMAX = 3000
NB1 = [(dx, dy) for dx in (-1, 0, 1) for dy in (-1, 0, 1) if (dx, dy) != (0, 0)]
NB2 = [(dx, dy) for dx in range(-2, 3) for dy in range(-2, 3) if (dx, dy) != (0, 0)]
SYMS = [lambda x, y: (x, y), lambda x, y: (-x, y), lambda x, y: (x, -y), lambda x, y: (-x, -y),
        lambda x, y: (y, x), lambda x, y: (-y, x), lambda x, y: (y, -x), lambda x, y: (-y, -x)]


def step(cells):
    cnt = Counter()
    for x, y in cells:
        for dx, dy in NB1:
            cnt[(x + dx, y + dy)] += 1
    return frozenset(c for c, n in cnt.items() if n == 3 or (n == 2 and c in cells))


def norm(cells):
    if not cells:
        return ()
    mx = min(c[0] for c in cells); my = min(c[1] for c in cells)
    return tuple(sorted((x - mx, y - my) for x, y in cells))


def canon_free(cells):
    return min(norm([f(x, y) for x, y in cells]) for f in SYMS)


def dist(a, b):
    return min(max(abs(x1 - x2), abs(y1 - y2)) for x1, y1 in a for x2, y2 in b)



# ---------------------------------------------------------------- escape certificate
# State = D ∪ G1..Gk where D is stationary-periodic (step^p D = D) and each Gi is a glider
# (step^4 Gi = Gi + 4-gen displacement ui, ui diagonal). Separation by linear functionals:
#   glider vs debris:   f = ui·x, min f(env Gi) - max f(env D) >= 6  (glider moves away)
#   glider vs glider:   same dir -> Chebyshev dist of envelopes >= 3 (rigid motion)
#                       else f = (ui-uj)·x, gap >= 3*|ui-uj|_1 (gap only grows)
# Pairwise Chebyshev distance >= 3 forever => no interaction (L2) => never dies.

def components(cells):
    cells = set(cells); comps = []
    while cells:
        st = [cells.pop()]; comp = set(st)
        while st:
            x, y = st.pop()
            for dx, dy in NB2:
                c = (x + dx, y + dy)
                if c in cells:
                    cells.remove(c); comp.add(c); st.append(c)
        comps.append(frozenset(comp))
    return comps


def glider_dir(c):
    if len(c) != 5:
        return None
    s = c
    env = set(c)
    for _ in range(4):
        s = step(s); env |= s
    for ux in (-1, 1):
        for uy in (-1, 1):
            if s == frozenset((x + ux, y + uy) for x, y in c):
                return (ux, uy), env
    return None


def escape_cert(state):
    comps = components(state)
    gl, deb = [], set()
    for c in comps:
        g = glider_dir(c)
        if g: gl.append(g)
        else: deb |= c
    if not gl:
        return False
    deb = frozenset(deb); denv = set(deb); s = deb
    for p in range(1, 400):
        s = step(s); denv |= s
        if s == deb: break
    else:
        return False
    def f(v, pts): return [v[0] * x + v[1] * y for x, y in pts]
    for i, (u, e) in enumerate(gl):
        if denv and min(f(u, e)) - max(f(u, denv)) < 6:
            return False
        for (v, e2) in gl[i + 1:]:
            if u == v:
                if dist(e, e2) < 3: return False
            else:
                w = (u[0] - v[0], u[1] - v[1])
                if min(f(w, e)) - max(f(w, e2)) < 3 * (abs(w[0]) + abs(w[1])): return False
    return True

# ---------------------------------------------------------------- fate with memo
# memo: normalized state -> ('die', t) | ('per', p, translated?) | ('unres',)
memo = {hash(()): ('die', 0)}


def fate(cells):
    traj = []          # normalized states along the trajectory
    seen = {}
    s = frozenset(cells)
    while True:
        k = hash(norm(s))
        if k in memo:
            res = memo[k]
            break
        if k in seen:
            p = len(traj) - seen[k]
            res = ('per', p)
            break
        if len(traj) >= 200 and len(traj) % 50 == 0 and escape_cert(s):
            res = ('esc',)
            break
        if len(traj) >= TMAX:
            res = ('unres',)
            break
        seen[k] = len(traj)
        traj.append(k)
        s = step(s)
    # backfill
    for i in range(len(traj) - 1, -1, -1):
        if res[0] == 'die':
            res = ('die', res[1] + 1)
        memo[traj[i]] = res
    return memo[traj[0]] if traj else res


def envelope_radius(cells):
    """For a resolved, non-translating pattern: max distance from the start of any cell ever alive."""
    s = frozenset(cells); seen = set(); r = 0
    while s and s not in seen:          # absolute (not normalized) states -> detects true cycles
        seen.add(s)
        r = max(r, max(min(max(abs(x - a), abs(y - b)) for a, b in cells) for x, y in s))
        s = step(s)
        if len(seen) > TMAX:
            return None                 # translating or unresolved
    return r


# ---------------------------------------------------------------- enumeration
def grow_level(level):
    """Yield each free-canonical cluster of size n+1 once, from the free classes of size n."""
    seen = set()
    for s in level:
        for f in SYMS:
            t = norm([f(x, y) for x, y in s]); ts = set(t)
            for (x, y) in t:
                for dx, dy in NB2:
                    c = (x + dx, y + dy)
                    if c not in ts:
                        k = canon_free(t + (c,))
                        h = hash(k)
                        if h not in seen:
                            seen.add(h)
                            yield k


def clusters(N):
    """free[n] for n = 1..N-1 as sets; the top level is streamed by main."""
    free = {1: {((0, 0),)}}
    for n in range(2, N):
        free[n] = set(grow_level(free[n - 1]))
        print(f"  free clusters of size {n}: {len(free[n])}", flush=True)
    return free


def all_orients(s):
    return {norm([f(x, y) for x, y in s]) for f in SYMS}


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    print("enumerating clusters")
    free = clusters(N)

    best = []          # (lifetime, description, cells)
    unresolved = []
    stats = Counter()

    def record(t, desc, cells):
        best.append((t, desc, tuple(sorted(cells))))
        best.sort(key=lambda b: -b[0])
        del best[12:]

    # ---- Case A: single clusters
    for n in range(3, N + 1):
        maxt = 0
        level = free[n] if n < N else grow_level(free[N - 1])
        total = 0
        for i, c in enumerate(level):
            total += 1
            r = fate(c)
            stats[(f"A{n}", r[0])] += 1
            if r[0] == 'die':
                maxt = max(maxt, r[1])
                record(r[1], f"cluster{n}", c)
            elif r[0] == 'unres':
                unresolved.append(c)
        print(f"case A n={n}: {total} clusters, max lifetime of dying ones = {maxt}, "
              f"memo={len(memo)}", flush=True)

    # ---- envelopes of 3- and 4-clusters (needed for L5/L6)
    env = {}
    for n in (3, 4):
        for c in free[n]:
            r = envelope_radius(c)
            assert r is not None, ("small cluster translates or unresolved", c)
            env[c] = r
    print("max envelope radius: size3 =", max(env[c] for c in free[3]),
          " size4 =", max(env[c] for c in free[4]))

    # ---- Case B: pairs (3,3) and (3,4); C1 ranges over all orientations of a 3-cluster,
    # C2 over free classes of size 3/4 placed at offset d. Far pairs (dist >= r1+r2+3) never
    # interact, so lifetime = max of the two (both small); only close pairs need simulation.
    if N >= 6:
        small_life = max(fate(c)[1] for n in (3, 4) for c in free[n] if fate(c)[0] == 'die')
        print("max lifetime of an isolated 3/4-cluster:", small_life)
        sizes2 = [3] + ([4] if N >= 7 else [])
        for n2 in sizes2:
            seen_states = set()
            cnt = 0
            for c1f in free[3]:
                for c1 in all_orients(c1f):
                    r1 = env[c1f]
                    s1 = step(frozenset(c1))
                    for c2 in free[n2]:
                        r2 = env[c2]
                        R = r1 + r2 + 3
                        s2 = step(frozenset(c2))
                        xs2 = [x for x, _ in c2]; ys2 = [y for _, y in c2]
                        for dx in range(-R - max(xs2) - 3, R + 6):
                            for dy in range(-R - max(ys2) - 3, R + 6):
                                c2d = [(x + dx, y + dy) for x, y in c2]
                                d = dist(c1, c2d)
                                if d < 3 or d >= R:
                                    continue
                                g1 = s1 | frozenset((x + dx, y + dy) for x, y in s2)  # L2
                                k = norm(g1)
                                if k in seen_states:
                                    continue
                                seen_states.add(k)
                                cnt += 1
                                r = fate(g1)
                                stats[(f"B3+{n2}", r[0])] += 1
                                if r[0] == 'die':
                                    record(r[1] + 1, f"pair3+{n2}", tuple(c1) + tuple(c2d))
                                elif r[0] == 'unres':
                                    unresolved.append(tuple(c1) + tuple(c2d))
            print(f"case B 3+{n2}: {cnt} distinct gen-1 states, memo={len(memo)}", flush=True)

    print("\nfate counts:")
    for k in sorted(stats):
        print("  ", k, stats[k])
    print("\nlongest-lived dying patterns:")
    for t, desc, c in best:
        print(f"  {t:4d}  {desc:10s} {norm(c)}")
    print(f"\nunresolved (no repeat within {TMAX} gens): {len(unresolved)}")
    for c in unresolved[:10]:
        print("  ", norm(c))


if __name__ == "__main__":
    main()
