"""Count clusters (Chebyshev-distance-<=2 connected cell sets) by size, fixed and free."""
import sys
NB2 = [(dx, dy) for dx in range(-2, 3) for dy in range(-2, 3) if (dx, dy) != (0, 0)]
SYMS = [lambda x, y: (x, y), lambda x, y: (-x, y), lambda x, y: (x, -y), lambda x, y: (-x, -y),
        lambda x, y: (y, x), lambda x, y: (-y, x), lambda x, y: (y, -x), lambda x, y: (-y, -x)]

def norm(cells):
    mx = min(c[0] for c in cells); my = min(c[1] for c in cells)
    return tuple(sorted((x - mx, y - my) for x, y in cells))

def canon_free(cells):
    return min(norm([f(x, y) for x, y in cells]) for f in SYMS)

def grow(level, canon):
    out = set()
    for s in level:
        ss = set(s)
        for (x, y) in s:
            for dx, dy in NB2:
                c = (x + dx, y + dy)
                if c not in ss:
                    out.add(canon(s + (c,)))
    return out

if __name__ == "__main__":
    N = int(sys.argv[1])
    for name, canon in [("fixed", norm), ("free", canon_free)]:
        level = {((0, 0),)}
        for n in range(2, N + 1):
            level = grow(level, canon)
            print(name, n, len(level), flush=True)
