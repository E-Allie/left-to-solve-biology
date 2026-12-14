"""Recover the exact symmetric matrices from rational free entries.

Indices are zero based. The missing entries enforce exact null directions
at the critical frequency and exact cancellation of the cubic terms.
"""

import json
from pathlib import Path

from intervals import I, require


def matrix(s, mid=False):
    n = 17
    label = "27m" if mid else str(s.n)
    data = json.loads(Path(__file__).with_name(f"Q{label}.json").read_text())
    q = [[None] * n for _ in range(n)]

    def put(i, j, a):
        require(q[i][j] is None, "duplicate matrix coefficient")
        q[i][j] = q[j][i] = a

    for ij, val in data["free"].items():
        i, j = map(int, ij.split(","))
        require(0 <= i <= j < n, "matrix indices")
        put(i, j, I(val) / data["scale"])
    for i, j in [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (0, 3), (1, 5)]:
        put(i, j, I(0))
    put(2, 2, I(-1))
    put(0, 4, -q[1][3])
    put(0, 5, -q[1][4])
    # g_j = Q_0j - i Q_1j.  Let Z = g_8 + i g_10.
    w, W, h = s.w, s.W, s.h2
    c = W**2 / (1 + W**2)
    d = s.d0 + W / (1 + W**2)
    # D'(1) = (c-w*d) + i (w+d+w*c).  Re(Z D'(1)) = 0.
    zr = q[0][8] + q[1][10]
    zi = zr * (c - w * d) / (w + d + w * c)
    put(1, 8, q[0][10] - zi)
    # g_9 + i g_11 = -(1+i*w) Z.
    pr, pi = zr - w * zi, zi + w * zr
    put(0, 9, -pr - q[1][11])
    put(1, 9, pi + q[0][11])
    # g_7 = (4i/3)(g_3 + i g_4/2 + g_5/2 + (1/2+h(1+iw)) Z)
    br = q[0][3] + q[1][4] / 2 + q[0][5] / 2 + zr / 2 + h * pr
    bi = -q[1][3] + q[0][4] / 2 - q[1][5] / 2 + zi / 2 + h * pi
    put(0, 7, -4 * bi / 3)
    put(1, 7, -4 * br / 3)
    put(0, 6, q[0][5] + q[1][7] / 2)
    put(1, 6, q[1][5] - q[0][7] / 2)
    if n == 17:
        put(0, 12, (q[0][14] - q[1][13]) / 3)
        put(1, 12, (q[1][14] + q[0][13]) / 3)
        put(0, 15, -q[1][16] / 3)
        put(1, 15, q[0][16] / 3)
    require(all(isinstance(x, I) for row in q for x in row), "matrix incomplete")
    return q
