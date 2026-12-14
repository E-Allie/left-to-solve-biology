"""Check transfer of the stability criteria to fixed SDM coefficients.

All inputs are exact decimals or fractions in the units of Li et al.
The only allowed conclusions are global asymptotic stability, Lyapunov
instability, and inconclusive. A delay below the first crossing is insufficient by itself to infer
global attraction. Mathematical model checks only.
"""

import argparse
import sys
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "stretch" / "certificate"))
sys.path.insert(0, str(ROOT / "verification"))
from fits import DATA
from intervals import ONE, I, box, require
from limits import CASES

EXAMPLES = {n: tuple(map(Q, row.split())) for n, row in DATA.items()}
GAS = "globally asymptotically stable"
UNSTABLE = "Lyapunov unstable"
UNKNOWN = "inconclusive"


def basal(values):
    """Propose a tight bracket, then check both signs from scratch."""
    a, b, c, d, e, alpha, g, _ = values
    with localcontext() as ctx:
        ctx.prec = 58

        def decimal(x):
            return Decimal(x.numerator) / x.denominator

        b0, e0, h, al, gamma = map(decimal, (b, e, a * d / c, alpha, g))
        low, high = b0 / (e0 + h), b0 / e0
        for _ in range(145):
            z = (low + high) / 2
            x = (z / al) ** gamma
            if z * (e0 + h * x / (1 + x)) < b0:
                low = z
            else:
                high = z
        guess = Q(z)
    b1, e1, H, alpha1, G = map(I, (b, e, a * d / c, alpha, g))

    def residual(z):
        r = (z / alpha1).pow_real(G)
        return z * (e1 + H * r / (1 + r)) - b1

    for prec in [26, 19, 13, 7]:
        margin = Q(1, 10**prec)
        l = I(guess * (1 - margin))
        u = I(guess * (1 + margin))
        if residual(l).hi < 0 < residual(u).lo:
            return l.hull(u)
    raise ArithmeticError(
        "could not certify a positive basal bracket at this precision"
    )


def exact_power(x, g, y):
    """Decide x**g == y for positive fractions only, with g=p/q reduced."""
    p, q = g.numerator, g.denominator

    def same(a, b):
        if min(a, b) == 1:
            return a == b
        # If a**p=b**q, unique factorization requires a=t**q, b=t**p.
        if q >= a.bit_length() or p >= b.bit_length():
            return False
        return a**p == b**q

    return same(x.numerator, y.numerator) and same(x.denominator, y.denominator)


def refine_unit_gain(values, K):
    """Separate exact unit gain from a bracket that merely contains one."""
    if not K.lo <= ONE <= K.hi:
        return K
    a, b, c, d, e, alpha, g, _ = values
    L = a * d / c
    # Put y=F(G_b), hence A=e+L*y. Then K=1 iff
    # g*y**2 - (g-1)*y + e/L = 0. Test rational roots exactly.
    D = (g - 1) ** 2 - 4 * g * e / L
    if D >= 0:
        root = Q(isqrt(D.numerator), isqrt(D.denominator))
        if root * root == D:
            for y in ((g - 1 - root) / (2 * g), (g - 1 + root) / (2 * g)):
                if 0 < y < 1 and exact_power(b / (alpha * (e + L * y)), g, y / (1 - y)):
                    return I(1)
    if D <= 0:
        return box(K.lo, ONE)
    return K


def crossing(values):
    """Independent physical-frequency formula for the first imaginary root."""
    G = basal(values)
    a, b, c, d, _e, alpha, g, _ = map(I, values)
    r = (G / alpha).pow_real(g)
    A = b / G
    B = a * d * g * r / (1 + r) ** 2
    K = refine_unit_gain(values, B / (A * c))
    if K.lo <= ONE:
        return G, K, None
    w2 = (
        2
        * (B**2 - (A * c) ** 2)
        / (A**2 + c**2 + ((A**2 - c**2) ** 2 + 4 * B**2).sqrt())
    )
    require(w2.lo > 0, "crossing frequency is unresolved")
    w = w2.sqrt()
    tau0 = ((A / w).atan() + (c / w).atan()) / w
    require(tau0.lo > 0, "first delay is unresolved")
    return G, K, tau0


def sufficient(values):
    """Rational tests directly matching the assumptions of the Lean lemmas."""
    a, b, c, d, e, alpha, g, t = values
    if a * d * g * t < 4 * c:
        yield "gas_of_slope"
    if t == 0:
        return
    # Each theorem permits any positive scaling r. Try its largest allowed
    # value because the remaining inequalities improve with r.
    r = min(c, Q(42, 25) / t)
    if a * d <= Q(7351, 10000) * r * r and g <= Q(4305, 1000):
        yield "chamber7"
    r = min(c, Q(7, 4) / t)
    if (
        a * d <= Q(878, 1000) * r * r
        and g <= Q(104, 25)
        and b <= Q(455, 10000) * alpha * r
    ):
        yield "chamber27"
    r = min(c, Q(59, 40) / t, e * Q(10000, 977))
    if (
        Q(53, 100) * c <= r
        and Q(203, 100) <= g <= Q(377, 100)
        and b <= Q(693, 10000) * alpha * r
        and a * d <= Q(1128, 100) * r * c
    ):
        yield "chamber13"


@dataclass(frozen=True)
class Check:
    status: str
    tests: tuple
    basal: I
    gain: I
    critical: I | None


def assess(values):
    if len(values) != 8 or not all(isinstance(v, Q) for v in values):
        raise TypeError("eight exact fractions required")
    require(
        min(values[:7]) > 0 and values[6] > 1 and values[7] >= 0,
        "positive coefficients, gamma > 1 and nonnegative delay required",
    )
    G, K, tc = crossing(values)
    t = I(values[7])
    tests = list(sufficient(values))
    if K.hi <= ONE:
        tests.append("all_delays_iff")
    if tc is not None:
        if t.lo > tc.hi:
            require(not tests, "conflicting sufficient tests")
            return Check(UNSTABLE, ("unstable_after",), G, K, tc)
        if t.hi <= tc.lo and any(values[:7] == EXAMPLES[n][:7] for n in (7, 27)):
            tests.append("stability_through_crossing")
    return Check(GAS if tests else UNKNOWN, tuple(tests), G, K, tc)


def describe(tag, c):
    print(
        tag,
        c.status,
        "(" + ", ".join(c.tests) + ")" if c.tests else "(no applicable certificate)",
    )
    print("  Basal glucose", c.basal, "  K", c.gain)
    if c.critical is not None:
        print("  First crossing (min)", c.critical)
    elif c.gain.hi <= ONE:
        print("  No finite crossing")
    else:
        print("  Gain interval contains one")
    if c.status == UNKNOWN:
        print("  No global conclusion follows from these tests.")


def examples():
    for n, values in EXAMPLES.items():
        c = assess(values)
        describe(f"Fit {n}", c)
        require(c.status == GAS, "fitted example")
        require((c.gain.lo > ONE) if n in (7, 27) else (c.gain.hi < ONE), "gain regime")
        require(assess((*values[:7], Q(0))).status == GAS, "zero-delay check")
    for n, width, g in CASES:
        vals = [
            v * (1 + Q(width) * h)
            for v, h in zip(EXAMPLES[n], (1, 1, -1, 1, -1, -1, 1, 1))
        ]
        vals[6] = Q(g)
        c = assess(tuple(vals))
        describe(f"Changed fit {n} at width {width}", c)
        require(c.status == UNSTABLE, "instability witness")
    equality = tuple(map(Q, (1, 1, 1, 1, "1/2", 1, 4, 100)))
    q = assess(equality)
    require(q.gain.lo == q.gain.hi == ONE and q.status == GAS, "unit gain")
    # A second exact case has G_b/alpha=1/2 rather than 1.
    # y=1/9 and e=3*y*(1-y)-y.
    exact = tuple(map(Q, (1, "4/27", 1, 1, "5/27", 1, 3, 250)))
    q = assess(exact)
    require(q.gain.lo == q.gain.hi == ONE and q.status == GAS, "rational unit gain")
    # This tuple is outside the five fits and the three sufficient ranges.
    # Being below its crossing cannot justify a global conclusion.
    arbitrary = tuple(map(Q, (1, 1, 1, 1, "1/2", 1, 6, 1)))
    require(
        assess(arbitrary).status == UNKNOWN, "guard against a false global conclusion"
    )
    print(
        "PASS. Five fits, zero delay, three instability examples, two unit-gain equalities and an inconclusive case."
    )


def corners():
    print("Fit | corners | K>1 | K>1 and energy test fails | covered")
    for n, nominal in EXAMPLES.items():
        large = hard = covered = 0
        for signs in product((-1, 1), repeat=7):
            values = tuple(v * Q(10 + 3 * h, 10) for v, h in zip(nominal, (*signs, 1)))
            c = assess(values)
            require(c.gain.lo > ONE or c.gain.hi < ONE, "uncertain corner regime")
            if c.gain.lo > ONE:
                large += 1
                if "gas_of_slope" not in c.tests:
                    hard += 1
                    require(
                        any(name.startswith("chamber") for name in c.tests),
                        "missing nonlinear test",
                    )
                require(I(values[7]).hi < c.critical.lo, "delay above first crossing")
            require(
                c.status == GAS and "stability_through_crossing" not in c.tests,
                "unresolved corner",
            )
            covered += 1
        expected = {6: (3, 0), 8: (3, 0), 7: (114, 8), 13: (44, 44), 27: (128, 8)}
        require(
            (large, hard) == expected[n] and covered == 128, "corner summary changed"
        )
        print(
            f"{n:3d} | {2**7:7d} | {large:3d} | {hard:25d} | {covered:7d}", flush=True
        )


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    group = ap.add_mutually_exclusive_group()
    group.add_argument(
        "--parameters",
        type=Q,
        nargs=8,
        metavar=("a", "b", "c", "d", "e", "alpha", "gamma", "tau"),
        help="test one tuple, accepting exact decimals and rational numbers",
    )
    group.add_argument(
        "--corners",
        action="store_true",
        help="check all 640 coefficient corners at 130%% of the fitted delays",
    )
    args = ap.parse_args()
    if args.parameters:
        try:
            describe("Specified model", assess(tuple(args.parameters)))
        except ArithmeticError as exc:
            ap.exit(2, f"Inconclusive. {exc}\n")
    elif args.corners:
        corners()
    else:
        examples()


if __name__ == "__main__":
    main()
