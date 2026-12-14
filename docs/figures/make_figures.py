#!/usr/bin/env python3
"""Draw the figures for docs/escape-certificates.md (plain SVG, standard library only).

    python3 docs/figures/make_figures.py

reads docs/figures/example.json (a real escape certificate found by the search) and
writes escape-overview.svg, glider-debris.svg, glider-glider.svg, gap-lemma.svg.
"""
import json
import os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
S = 22          # pixels per cell
PAD = 34

DEBRIS, DEBRIS_ENV = "#4a4a4a", "#d9d9d9"
COLORS = [("#1f6fd1", "#cfe0f7"), ("#d1531f", "#f7dccf"), ("#2a9d4b", "#d2efd9"),
          ("#8e44ad", "#e6d5ee")]
INK = "#222"


def step(cells):
    cnt = Counter((x + dx, y + dy) for x, y in cells
                  for dx in (-1, 0, 1) for dy in (-1, 0, 1) if (dx, dy) != (0, 0))
    return frozenset(c for c, n in cnt.items() if n == 3 or (n == 2 and c in cells))


def envelope(cells, n):
    env, s = set(), frozenset(cells)
    for _ in range(n):
        env |= s
        s = step(s)
    return env


def dot(u, x):
    return u[0] * x[0] + u[1] * x[1]


class Canvas:
    """Grid coordinates with y pointing up; cell (x, y) is the unit square centred there."""

    def __init__(self, xmin, xmax, ymin, ymax, extra_bottom=0, scale=S):
        self.s = scale
        self.xmin, self.xmax, self.ymin, self.ymax = xmin, xmax, ymin, ymax
        self.w = (xmax - xmin + 1) * self.s + 2 * PAD
        self.h = (ymax - ymin + 1) * self.s + 2 * PAD + extra_bottom
        self.items = []
        self.defs = set()

    def X(self, x):
        return PAD + (x - self.xmin + 0.5) * self.s

    def Y(self, y):
        return PAD + (self.ymax - y + 0.5) * self.s

    def grid(self):
        for x in range(self.xmin, self.xmax + 2):
            px = PAD + (x - self.xmin) * self.s
            self.items.append(f'<line x1="{px}" y1="{PAD}" x2="{px}" '
                              f'y2="{PAD + (self.ymax - self.ymin + 1) * self.s}" stroke="#eee"/>')
        for y in range(self.ymin, self.ymax + 2):
            py = PAD + (y - self.ymin) * self.s
            self.items.append(f'<line x1="{PAD}" y1="{py}" '
                              f'x2="{PAD + (self.xmax - self.xmin + 1) * self.s}" y2="{py}" stroke="#eee"/>')

    def cells(self, cells, fill, inset=1.5, opacity=1.0):
        for x, y in cells:
            self.items.append(
                f'<rect x="{self.X(x) - self.s / 2 + inset}" y="{self.Y(y) - self.s / 2 + inset}" '
                f'width="{self.s - 2 * inset}" height="{self.s - 2 * inset}" rx="3" fill="{fill}" '
                f'fill-opacity="{opacity}"/>')

    def level_line(self, u, c, color, dash="6 4", label=None, label_at=0.12):
        """The line u . x = c, clipped to the drawing area."""
        lo_x, hi_x = self.xmin - 0.5, self.xmax + 0.5
        lo_y, hi_y = self.ymin - 0.5, self.ymax + 0.5
        pts = []
        if u[1] != 0:
            for x in (lo_x, hi_x):
                y = (c - u[0] * x) / u[1]
                if lo_y <= y <= hi_y:
                    pts.append((x, y))
        if u[0] != 0:
            for y in (lo_y, hi_y):
                x = (c - u[1] * y) / u[0]
                if lo_x <= x <= hi_x:
                    pts.append((x, y))
        pts = sorted(set(pts))
        if len(pts) < 2:
            return
        (x1, y1), (x2, y2) = pts[0], pts[-1]
        self.items.append(f'<line x1="{self.X(x1)}" y1="{self.Y(y1)}" x2="{self.X(x2)}" '
                          f'y2="{self.Y(y2)}" stroke="{color}" stroke-width="2" '
                          f'stroke-dasharray="{dash}"/>')
        if label:
            lx = x1 + (x2 - x1) * label_at
            ly = y1 + (y2 - y1) * label_at
            self.text(lx, ly, label, color, size=13, anchor="start", dx=6, dy=-6)

    def arrow(self, a, b, color, width=3):
        mid = f"ah{color[1:]}"
        if mid not in self.defs:
            self.defs.add(mid)
            self.items.insert(0, f'<defs><marker id="{mid}" viewBox="0 0 10 10" refX="8" refY="5" '
                                 f'markerWidth="5" markerHeight="5" orient="auto-start-reverse">'
                                 f'<path d="M0,0 L10,5 L0,10 z" fill="{color}"/></marker></defs>')
        self.items.append(f'<line x1="{self.X(a[0])}" y1="{self.Y(a[1])}" x2="{self.X(b[0])}" '
                          f'y2="{self.Y(b[1])}" stroke="{color}" stroke-width="{width}" '
                          f'marker-end="url(#{mid})"/>')

    def text(self, x, y, s, color=INK, size=14, anchor="middle", dx=0, dy=0, weight="normal",
             raw=False):
        px = x if raw else self.X(x)
        py = y if raw else self.Y(y)
        self.items.append(f'<text x="{px + dx}" y="{py + dy}" font-family="Helvetica, Arial, '
                          f'sans-serif" font-size="{size}" fill="{color}" text-anchor="{anchor}" '
                          f'font-weight="{weight}" stroke="white" stroke-width="4" paint-order="stroke" '
                          f'stroke-linejoin="round">{s}</text>')

    def save(self, name):
        body = "\n".join(self.items)
        svg = (f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.w}" height="{self.h}" '
               f'viewBox="0 0 {self.w} {self.h}">\n<rect width="100%" height="100%" fill="white"/>\n'
               f'{body}\n</svg>\n')
        with open(os.path.join(HERE, name), "w") as f:
            f.write(svg)
        print("wrote", name)


def key_line(cv, y, color, dash, text):
    """A short sample of a dashed level line followed by its description."""
    cv.items.append(f'<line x1="{PAD}" y1="{y - 5}" x2="{PAD + 36}" y2="{y - 5}" stroke="{color}" '
                    f'stroke-width="2" stroke-dasharray="{dash}"/>')
    cv.text(PAD + 46, y, text, size=13, anchor="start", raw=True)


def bbox(cells, margin):
    xs = [c[0] for c in cells]
    ys = [c[1] for c in cells]
    return min(xs) - margin, max(xs) + margin, min(ys) - margin, max(ys) + margin


def legend(cv, rows, y0):
    for i, (fill, label) in enumerate(rows):
        px, py = PAD, y0 + i * 22
        cv.items.append(f'<rect x="{px}" y="{py - 12}" width="16" height="16" rx="3" fill="{fill}"/>')
        cv.text(px + 24, py + 1, label, size=13, anchor="start", raw=True)


# ------------------------------------------------------------------ figure 1: overview

def overview(ex):
    debris = [tuple(c) for c in ex["debris"]]
    gliders = [(tuple(d), [tuple(c) for c in G]) for d, G in ex["gliders"]]
    ED = envelope(debris, ex["period"])
    allc = set(ED)
    envs = []
    for d, G in gliders:
        E = envelope(G, 4)
        envs.append(E)
        allc |= E
    xmin, xmax, ymin, ymax = bbox(allc, 3)
    cv = Canvas(xmin, xmax, ymin, ymax, extra_bottom=30 + 22 * (2 + len(gliders)), scale=11)
    cv.grid()
    cv.cells(ED, DEBRIS_ENV)
    cv.cells(debris, DEBRIS)
    for i, ((d, G), E) in enumerate(zip(gliders, envs)):
        dark, light = COLORS[i % len(COLORS)]
        cv.cells(E, light)
        cv.cells(G, dark)
        cx = sum(c[0] for c in G) / len(G)
        cy = sum(c[1] for c in G) / len(G)
        cv.arrow((cx + 1.2 * d[0], cy + 1.2 * d[1]), (cx + 3.2 * d[0], cy + 3.2 * d[1]), dark)
    y0 = PAD + (ymax - ymin + 1) * cv.s + 30
    rows = [(DEBRIS, f"debris D (period {ex['period']})"),
            (DEBRIS_ENV, f"debris envelope: union of its {ex['period']} phase(s)"
                         + (" (a still life: same as D)" if ex["period"] == 1 else ""))]
    for i, (d, _) in enumerate(gliders):
        dark, light = COLORS[i % len(COLORS)]
        rows.append((dark, f"glider G{i + 1}, moving ({d[0]:+d},{d[1]:+d}) every 4 generations; "
                           f"light: its 4 phases"))
    legend(cv, rows, y0)
    cv.save("escape-overview.svg")


# ------------------------------------------------------------------ figure 2: glider vs debris

def glider_debris(ex, which=0):
    debris = [tuple(c) for c in ex["debris"]]
    d, G = ex["gliders"][which]
    d = tuple(d)
    G = [tuple(c) for c in G]
    ED = envelope(debris, ex["period"])
    EG = envelope(G, 4)
    later = [(x + 3 * d[0], y + 3 * d[1]) for x, y in envelope(G, 4)]
    allc = set(ED) | EG | set(later)
    xmin, xmax, ymin, ymax = bbox(allc, 3)
    cv = Canvas(xmin, xmax, ymin, ymax, extra_bottom=150, scale=11)
    cv.grid()
    dark, light = COLORS[which % len(COLORS)]
    cv.cells(ED, DEBRIS_ENV)
    cv.cells(debris, DEBRIS)
    cv.cells(later, light, opacity=0.45)
    cv.cells(EG, light)
    cv.cells(G, dark)
    a = max(dot(d, y) for y in ED)
    b = min(dot(d, x) for x in EG)
    cv.level_line(d, a, DEBRIS)
    cv.level_line(d, b, dark)
    cv.level_line(d, b + 6, dark, dash="2 4")
    cx = sum(c[0] for c in G) / len(G)
    cy = sum(c[1] for c in G) / len(G)
    cv.arrow((cx + 1.2 * d[0], cy + 1.2 * d[1]), (cx + 3 * d[0], cy + 3 * d[1]), dark)
    y0 = PAD + (ymax - ymin + 1) * cv.s + 28
    key_line(cv, y0, DEBRIS, "6 4", f"d·x = {a}: the largest value of d·x on the debris envelope")
    key_line(cv, y0 + 22, dark, "6 4", f"d·x = {b}: the smallest value of d·x on the glider envelope")
    key_line(cv, y0 + 44, dark, "2 4", f"d·x = {b + 6}: the same, 12 generations later "
                                         f"(faded cells)")
    cv.text(PAD, y0 + 76, f"functional f(x) = d·x with d = ({d[0]:+d},{d[1]:+d}):  gap now "
                          f"{b} − ({a}) = {b - a} ≥ 6", size=14, anchor="start", raw=True)
    cv.text(PAD, y0 + 98, "the debris never leaves its envelope; every 4 generations the "
                          "glider's f-values grow by d·d = 2,", size=13, anchor="start", raw=True)
    cv.text(PAD, y0 + 118, "so the gap only widens, and a gap ≥ 6 = 3·|d|₁ forces Chebyshev "
                           "distance ≥ 3", size=13, anchor="start", raw=True)
    cv.save("glider-debris.svg")


# ------------------------------------------------------------------ figure 3: glider vs glider

def glider_glider(ex):
    (d, G), (e, H) = [(tuple(dd), [tuple(c) for c in GG]) for dd, GG in ex["gliders"][:2]]
    w = (d[0] - e[0], d[1] - e[1])
    EG, EH = envelope(G, 4), envelope(H, 4)
    k = 6  # also show both envelopes 4k generations later
    EG2 = [(x + k * d[0], y + k * d[1]) for x, y in EG]
    EH2 = [(x + k * e[0], y + k * e[1]) for x, y in EH]
    allc = EG | EH | set(EG2) | set(EH2)
    xmin, xmax, ymin, ymax = bbox(allc, 2)
    cv = Canvas(xmin, xmax + 14, ymin, ymax, extra_bottom=150, scale=11)
    cv.grid()
    (gd, gl), (hd, hl) = COLORS[0], COLORS[1]
    cv.cells(EG2, gl, opacity=0.45)
    cv.cells(EH2, hl, opacity=0.45)
    cv.cells(EG, gl)
    cv.cells(EH, hl)
    cv.cells(G, gd)
    cv.cells(H, hd)
    for P, u, col in ((G, d, gd), (H, e, hd)):
        cx = sum(c[0] for c in P) / len(P)
        cy = sum(c[1] for c in P) / len(P)
        cv.arrow((cx + 1.2 * u[0], cy + 1.2 * u[1]), (cx + 3.2 * u[0], cy + 3.2 * u[1]), col)
    lo = min(dot(w, x) for x in EG)
    hi = max(dot(w, y) for y in EH)
    if lo < hi:  # list order is symmetric: make G the one ahead along w
        (d, G, EG, gd), (e, H, EH, hd) = (e, H, EH, hd), (d, G, EG, gd)
        w = (-w[0], -w[1]); lo, hi = min(dot(w, x) for x in EG), max(dot(w, y) for y in EH)
    cv.level_line(w, lo, gd)
    cv.level_line(w, hi, hd)
    y0 = PAD + (ymax - ymin + 1) * cv.s + 28
    key_line(cv, y0, gd, "6 4", f"w·x = {lo}: smallest on G₁'s envelope")
    key_line(cv, y0 + 22, hd, "6 4", f"w·x = {hi}: largest on G₂'s envelope")
    y0 += 54
    cv.text(PAD, y0, f"G₁ moves d = ({d[0]:+d},{d[1]:+d}), G₂ moves e = ({e[0]:+d},{e[1]:+d}); "
                     f"functional w = d − e = ({w[0]:+d},{w[1]:+d})", size=14, anchor="start", raw=True)
    cv.text(PAD, y0 + 22, f"gap {lo} − ({hi}) = {lo - hi} ≥ 3·|w|₁ = {3 * (abs(w[0]) + abs(w[1]))}; "
                          f"every 4 generations it grows by |w|² = {w[0] ** 2 + w[1] ** 2}",
            size=13, anchor="start", raw=True)
    cv.text(PAD, y0 + 42, f"faded: both envelopes {4 * k} generations later", size=13,
            anchor="start", raw=True)
    cv.save("glider-glider.svg")


# ------------------------------------------------------------------ figure 4: gap lemma

def gap_lemma():
    u = (1, 1)
    y = (0, 0)
    ball = [(a, b) for a in range(-2, 3) for b in range(-2, 3)]
    cv = Canvas(-4, 8, -4, 8, extra_bottom=190)
    cv.grid()
    cv.cells(ball, DEBRIS_ENV)
    xs = [(a, b) for a in range(-4, 9) for b in range(-4, 9) if a + b >= 6]
    cv.cells(xs, COLORS[0][1])
    cv.cells([y], DEBRIS)
    cv.text(0, 0, "y", "white", size=13, dy=5, weight="bold")
    cv.level_line(u, 4, DEBRIS)
    cv.level_line(u, 6, COLORS[0][0])
    y0 = PAD + 13 * cv.s + 28
    key_line(cv, y0, DEBRIS, "6 4", "u·x = u·y + 2·|u|₁")
    key_line(cv, y0 + 22, COLORS[0][0], "6 4", "u·x = u·y + 3·|u|₁")
    lines = ["Example: u = (1,1), so |u|₁ = 2.",
             "Since |u·z| ≤ |u|₁·max(|z₁|,|z₂|), every cell",
             "within Chebyshev distance 2 of y (grey)",
             "has u·x ≤ u·y + 2·|u|₁. So every x with",
             "u·x ≥ u·y + 3·|u|₁ (blue) is at Chebyshev",
             "distance ≥ 3 from y."]
    for i, line in enumerate(lines):
        cv.text(PAD, y0 + 54 + 20 * i, line, size=13, anchor="start", raw=True)
    cv.save("gap-lemma.svg")


if __name__ == "__main__":
    with open(os.path.join(HERE, "example.json")) as f:
        ex = json.load(f)
    overview(ex)
    glider_debris(ex)
    glider_glider(ex)
    gap_lemma()
