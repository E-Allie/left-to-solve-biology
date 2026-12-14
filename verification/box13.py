"""Rebuild the two-dimensional exclusion certificate for subject 13.

Decimal arithmetic proposes rational witnesses. Only the exact integer
comparisons and the coverage proof in Extension/Check13.lean are needed by
Lean. The same integer comparisons are repeated here to localize any errors.
"""

from argparse import ArgumentParser
from collections import Counter
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, localcontext
from pathlib import Path

S = 1_000_000
G = 1_000
E = 97_700
D = 11_280_000
B = 69_300
LIMIT = 960_000_000
DEST = Path(__file__).resolve().parents[1] / "Extension" / "Cells13.lean"


def floor(value):
    return int(value.to_integral_value(rounding=ROUND_FLOOR))


def propose(gl, gu, lo, hi):
    l = max(lo, LIMIT // gu)
    if not 0 < l < D:
        return None
    p = Decimal(gu) / G
    m = max(
        B,
        1
        + int(
            (B * (Decimal(D - l) / l) ** (Decimal(G) / gl)).to_integral_value(
                rounding=ROUND_CEILING
            )
        ),
    )
    if m >= S:
        return None
    t = (
        floor(
            S * min(Decimal(m) / (E + hi), (Decimal(E + hi) / (l * p)) ** (1 / (p - 1)))
        )
        - 1
    )
    if t <= 0:
        return None
    w = max(0, floor(S * (Decimal(t) / S) ** p) - 1)
    R = min(m, E + l * w // S)
    a = S - (m - R) * (198 * S - 59 * R) * S // ((80 * S - 59 * R) * (S - R)) - 1
    if a <= 0:
        return None
    W = max(0, floor(S * (Decimal(a) / S) ** p) - 1)
    if m * S >= E * S + l * W:
        return None
    return l, m, t, w, R, a, W


def check(gl, gu, lo, hi, witness):
    l, m, t, w, R, a, W = witness
    checks = [
        0 < l < D,
        l <= lo or l * gu <= LIMIT,
        m >= B,
        B**gl * (D - l) ** G <= l**G * m**gl,
        t > 0,
        w >= 0,
        w**G * S**gu <= t**gu * S**G,
        (E + hi) * t <= m * S,
        l * w * gu <= t * (E + hi) * G,
        R * S <= E * S + l * w,
        0 < R <= m,
        R < S,
        0 < a <= S,
        W >= 0,
        W**G * S**gu <= a**gu * S**G,
        (m - R) * (198 * S - 59 * R) * S <= (S - a) * (80 * S - 59 * R) * (S - R),
        m * S < E * S + l * W,
    ]
    if not all(checks):
        raise ValueError((gl, gu, lo, hi, witness, checks.index(False)))


def build(gl, gu, lo, hi, stats, depth=0):
    stats["depth"] = max(stats["depth"], depth)
    if gu * hi <= LIMIT:
        stats["simple"] += 1
        return ".done"
    witness = propose(gl, gu, lo, hi)
    if witness:
        check(gl, gu, lo, hi, witness)
        stats["excluded"] += 1
        return "(.cell " + " ".join(map(str, witness)) + ")"
    if gu - gl > 1 and ((gu - gl) * 330 > hi - lo or hi - lo <= 1):
        cut = (gl + gu) // 2
        name = "gamma"
        left = gl, cut, lo, hi
        right = cut, gu, lo, hi
    elif hi - lo > 1:
        cut = (lo + hi) // 2
        name = "level"
        left = gl, gu, lo, cut
        right = gl, gu, cut, hi
    else:
        raise ValueError(("unresolved", gl, gu, lo, hi))
    a = build(*left, stats, depth + 1)
    b = build(*right, stats, depth + 1)
    indent = "  " * (depth + 2)
    return f"(.{name} {cut}\n{indent}{a}\n{indent}{b})"


def generate():
    stats = Counter()
    with localcontext() as ctx:
        ctx.prec = 48
        tree = build(2030, 3770, 0, D, stats)
    print(
        f"{stats['simple']} direct leaves, {stats['excluded']} exclusion leaves, depth {stats['depth']}"
    )
    return (
        """import Extension.Check13

/-! A split tree covering [2.03,3.77] × [0,11.28]. The generator in
verification/box13.py is optional. Every inequality is checked in Lean. -/
namespace Bio.glucose_insulin_sdm_global_stability.UnitOrbit

def partition : Tree :=
  """
        + tree
        + """

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma partition_pass : partition.test 2030 3770 0 11280000 = true := by
  decide +kernel

theorem Family.bound {o : UnitOrbit} (h : o.Family) : o.γ*o.H ≤ 96/100 := by
  apply Tree.sound h _ _ _ _ _ partition_pass
  · norm_num [exponent]
    linarith only [h.gl]
  · norm_num [exponent]
    linarith only [h.gu]
  · norm_num [val]
    exact o.hh.le
  norm_num [val]
  linarith only [h.budget]

end Bio.glucose_insulin_sdm_global_stability.UnitOrbit
"""
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write",
        action="store_true",
        help="write Cells13.lean instead of checking its contents",
    )
    args = parser.parse_args()
    data = generate().encode("utf-8")
    if args.write:
        DEST.write_bytes(data)
    elif DEST.read_bytes() != data:
        raise SystemExit("Cells13.lean differs from generated certificate")
    else:
        print("Cells13.lean matches the verified split tree")


if __name__ == "__main__":
    main()
