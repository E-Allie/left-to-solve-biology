"""Check the quadratic form on the entire continuous frequency axis."""

from functools import lru_cache

from intervals import ONE, I, box, require
from poly import Poly, X


def det(a):
    n = len(a)

    @lru_cache(None)
    def minor(cols):
        if not cols:
            return Poly(1)
        i = n - len(cols)
        return sum(
            (1 if j % 2 == 0 else -1) * a[i][c] * minor(cols[:j] + cols[j + 1 :])
            for j, c in enumerate(cols)
        )

    return minor(tuple(range(n)))


def gram_pencils(s, q):
    """Use the formal variable X=i*frequency. Delay occurs in just one column."""
    n = len(q)
    u = X

    def column(d):
        return [Poly(0) + d.get(j, 0) for j in range(n)]

    common = [
        column({0: 1, 1: u, 2: 1 + u * u, 8: -1 - s.w * u, 9: -1, 10: u * (-1 - s.w * u), 11: -u}),
        column(
            {
                3: 1,
                4: u / 2,
                6: 1 + u * u / 2,
                7: u / 2,
                8: I(1) / 2,
                9: -s.h2,
                10: u / 2,
                11: -s.h2 * u,
            }
        ),
        column({5: 1, 6: -1, 7: u / 2}),
    ]
    if n == 17:
        common.extend([column({12: 1, 13: u / 3, 14: u * u / 3}), column({15: 1, 16: u / 3})])
    a = column({9: 1 + s.W * u, 11: u * (1 + s.W * u)})
    b = column({8: -s.K, 10: -s.K * u})
    cols = common + [a, b]
    m = len(common)
    transformed = [[sum((x * y for x, y in zip(row, c)), Poly(0)) for row in q] for c in cols]
    gram = [[sum((x.flip() * y for x, y in zip(c, t)), Poly(0)) for t in transformed] for c in cols]

    def minor(ii, jj):
        return det([[gram[i][j] for j in jj] for i in ii])

    def real_even(p):
        require(all(z.lo <= 0 <= z.hi for z in p.a[1::2]), "parity error")
        return Poly(z * (-1) ** (i // 2) if i % 2 == 0 else 0 for i, z in enumerate(p.a))

    leads = [real_even(minor(range(i), range(i))) for i in range(1, m + 1)]
    left = list(range(m)) + [m]
    right = list(range(m)) + [m + 1]
    A = real_even(minor(left, left) + minor(right, right))
    cross = minor(left, right) * 2
    B = Poly(z * (-1) ** (i // 2) if i % 2 == 0 else 0 for i, z in enumerate(cross.a))
    C = Poly(z * (-1) ** (i // 2) if i % 2 == 1 else 0 for i, z in enumerate(cross.a))
    return leads, A, B, C


def positive(p, domain):
    stack = [(domain, 0)]
    count = 0
    while stack:
        x, k = stack.pop()
        count += 1
        if p(x).lo > 0:
            continue
        require(k < 45 and p(x).hi > 0, f"polynomial positivity failed on {x}")
        stack.extend((z, k + 1) for z in x.split())
    return count


def check(s, q, low, tail=32):
    leads, A, B, C = gram_pencils(s, q)
    # Leading principal minors, on [0,1] and by reflection on [1,infinity).
    unit = I(0).hull(1)
    poly_count = sum(positive(p, unit) + positive(p.reverse(), unit) for p in leads)
    amp = A * A - B * B - C * C
    high = I(0).hull(I(1) / tail)
    for p in (A, amp):
        poly_count += positive(p.reverse(), high)
    d0 = s.d0
    dmin = d0 * low
    require(dmin.lo >= 0 and dmin.hi < d0.lo, "phase range")
    Ap, Bp, Cp = [p.derivative() for p in (A, B, C)]
    App, Bpp, Cpp = [p.derivative() for p in (Ap, Bp, Cp)]

    def trig(x, d):
        v, w = (x * d).sincos()
        return A(x) + B(x) * w + C(x) * v

    def dd(x, d):
        v, w = (x * d).sincos()
        return x * (-B(x) * v + C(x) * w)

    def fs(x, d):
        v, w = (x * d).sincos()
        return Ap(x) + (Bp(x) + d * C(x)) * w + (Cp(x) - d * B(x)) * v

    def at_edge(x, d):
        u = x.mid()
        return trig(u, d) + (x - u) * fs(x, d)

    def pp(x, d):
        v, w = (x * d).sincos()
        return (
            App(x)
            + (Bpp(x) + 2 * d * Cp(x) - d**2 * B(x)) * w
            + (Cpp(x) - 2 * d * Bp(x) - d**2 * C(x)) * v
        )

    # At the upper delay, F(1)=F'(1)=0 exactly by construction,
    # independently of these interval consistency checks.
    v, w = d0.sincos()
    y = Ap(I(1)) + (Bp(I(1)) + d0 * C(I(1))) * w + (Cp(I(1)) - d0 * B(I(1))) * v
    y0 = trig(I(1), d0)
    require(y.lo <= 0 <= y.hi and y0.lo <= 0 <= y0.hi, "inconsistent contact")
    mark = I(1)
    for j in range(3, 30):
        r = ONE >> j
        mark = box(ONE - r, ONE + r)
        close = box(d0.lo - r, d0.hi)
        if pp(mark, d0).lo > 0 and dd(mark, close).hi < 0:
            break
    else:
        raise ArithmeticError("could not isolate the double zero")
    # Adjacent closed boxes cover the rest of [0,tail] x [low*d0,d0].
    boxes = [
        (I(0).hull(mark.lower()), dmin.hull(d0), 0),
        (mark.upper().hull(tail), dmin.hull(d0), 0),
        (mark, dmin.hull(close.lower()), 0),
    ]
    count = 0
    while boxes:
        x, d, k = boxes.pop()
        count += 1
        if A(x).lo > 0 and amp(x).lo > 0:
            continue
        if trig(x, d).lo > 0:
            continue
        # If the oscillatory part is positive on both ends of an arc
        # shorter than pi, the entire arc lies in one positive half-wave.
        # Cosine is concave there, so the endpoints suffice.
        if x.hi * (d.hi - d.lo) < 3 * ONE * ONE:
            right = at_edge(x, d.upper())
            left = at_edge(x, d.lower())
            if min(right.lo, left.lo) > max(0, A(x).hi):
                continue
        # Monotonicity may remove the delay variable.
        g = dd(x, d)
        edge = d.upper() if g.hi < 0 else d.lower() if g.lo > 0 else None
        if edge is not None and at_edge(x, edge).lo > 0:
            continue
        if k > 100 or trig(x.mid(), d.mid()).hi < 0:
            raise ArithmeticError(f"spectrum failed s={x} d={d}, value={trig(x, d)}")
        if (
            edge is not None
            or (x.upper() * (d.upper() - d.lower())).hi < 3 * ONE
            and A(x).hi <= 0
            or (x.hi - x.lo) * 3 >= (d.hi - d.lo)
        ):
            boxes.extend((z, edge if edge is not None else d, k + 1) for z in x.split())
        else:
            boxes.extend((x, z, k + 1) for z in d.split())
    return dict(polynomial_boxes=poly_count, phase_boxes=count, contact_radius=f"2^-{j}")


if __name__ == "__main__":
    import sys

    from fits import Fit
    from matrix import matrix

    for n in map(int, sys.argv[1:]):
        s = Fit(n)
        print(n, check(s, matrix(s), I(0) if n == 7 else I(".90")), flush=True)
        if n == 27:
            print("mid", check(s, matrix(s, True), I(".82")), flush=True)
