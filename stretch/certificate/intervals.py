"""Closed real intervals with integer endpoints on a common 2^-224 grid.

No conversion of a real bound to a binary float is used for a decision.
The transcendental routines are only meant for the ranges in this proof.
"""

from fractions import Fraction
from math import factorial, isqrt

BITS = 224
ONE = 1 << BITS


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def up(p, q):
    return -((-p) // q)


def box(lo, hi):
    if lo > hi:
        raise ArithmeticError("reversed interval")
    z = object.__new__(I)
    z.lo = lo
    z.hi = hi
    return z


def num(x):
    return x if isinstance(x, I) else I(x)


class I:
    __slots__ = ("lo", "hi")

    def __init__(self, x=0):
        if isinstance(x, int):
            self.lo = self.hi = x * ONE
        elif isinstance(x, (str, Fraction)):
            r = Fraction(x)
            self.lo = r.numerator * ONE // r.denominator
            self.hi = up(r.numerator * ONE, r.denominator)
        else:
            raise TypeError(type(x))

    def __repr__(self):
        # Present true enclosing endpoints, rounded outward to 12 decimal places.
        scale = 10**12

        def render(x):
            whole, frac = divmod(abs(x), scale)
            return f"{'-' if x < 0 else ''}{whole}.{frac:012d}"

        return f"[{render(self.lo * scale // ONE)}, {render(up(self.hi * scale, ONE))}]"

    def __bool__(self):
        raise TypeError("test a specific endpoint")

    def __neg__(self):
        return box(-self.hi, -self.lo)

    def __add__(self, other):
        if isinstance(other, int):
            return box(self.lo + ONE * other, self.hi + ONE * other)
        if not isinstance(other, I):
            return NotImplemented
        return box(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, int):
            a, b = self.lo * other, self.hi * other
            return box(a, b) if other >= 0 else box(b, a)
        if not isinstance(other, I):
            return NotImplemented
        a, b, c, d = self.lo * other.lo, self.hi * other.lo, self.lo * other.hi, self.hi * other.hi
        return box(min(a, b, c, d) // ONE, up(max(a, b, c, d), ONE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, int):
            if other < 0:
                return -self / -other
            return box(self.lo // other, up(self.hi, other))
        if not isinstance(other, I):
            return NotImplemented
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("denominator contains zero")
        return self * box(ONE**2 // other.hi, up(ONE**2, other.lo))

    def __rtruediv__(self, other):
        return num(other) / self

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError("expected nonnegative integer exponent")
        if n == 0:
            return I(1)
        if n == 1:
            return self
        if n % 2:
            return self * (self ** (n - 1))
        a = self ** (n // 2)
        u, v = a.lo * a.lo, a.hi * a.hi
        return box(0 if a.lo <= 0 <= a.hi else min(u, v) // ONE, up(max(u, v), ONE))

    def mag(self):
        return max(abs(self.lo), abs(self.hi))

    def mid(self):
        m = (self.lo + self.hi) // 2
        return box(m, m)

    def lower(self):
        return box(self.lo, self.lo)

    def upper(self):
        return box(self.hi, self.hi)

    def split(self):
        m = (self.lo + self.hi) // 2
        require(self.lo < m < self.hi, "precision exhausted")
        return box(self.lo, m), box(m, self.hi)

    def sqrt(self):
        require(self.lo >= 0, "sqrt of negative argument")
        return box(isqrt(self.lo * ONE), isqrt(self.hi * ONE) + 1)

    def hull(self, y):
        y = num(y)
        return box(min(self.lo, y.lo), max(self.hi, y.hi))

    def exp(self):
        # By monotonicity we can evaluate the endpoints separately.
        if self.lo != self.hi:
            return box(self.lower().exp().lo, self.upper().exp().hi)
        k = max(0, self.mag().bit_length() - BITS + 1)
        z = self / (1 << k)
        require(2 * z.mag() <= ONE, "exp reduction")
        # Remainder <= 2 * (1/2)^80 / 80!.
        y = I(1)
        for j in range(79, 0, -1):
            y = 1 + (y * z) / j
        y = y + box(-1, 1)
        for _ in range(k):
            y = y**2
        return y

    def log(self):
        require(self.lo > 0, "log domain")
        if self.lo != self.hi:
            return box(self.lower().log().lo, self.upper().log().hi)
        k = self.lo.bit_length() - 1 - BITS
        m = self / (1 << k) if k >= 0 else self * (1 << -k)
        return 2 * odd_series((m - 1) / (m + 1), 1) + k * LOG2

    def pow_real(self, exponent):
        return (self.log() * exponent).exp()

    def atan(self):
        require(self.lo >= 0, "atan expects a nonnegative argument")
        if self.hi <= ONE // 2:
            return odd_series(self, -1)
        if self.lo >= 2 * ONE:
            return PI / 2 - odd_series(1 / self, -1)
        return PI / 4 + odd_series((self - 1) / (self + 1), -1)

    def sincos(self):
        # Reduce to a small point then enclose the whole interval by
        # Lipschitz continuity. Wide boxes use [-1,1].
        if self.hi - self.lo >= ONE * 2:
            return UNIT, UNIT
        if self.lo != self.hi:
            m = self.mid()
            a, b = m.sincos()
            e = box(m.lo - self.hi, self.hi - m.lo)
            return a + e, b + e
        # k is an arbitrary integer, so using the lower pi endpoint here is safe.
        k = (2 * self.lo + PI.lo // 2) // PI.lo
        z = self - PI * k / 2
        require(z.mag() <= ONE, "sin/cos reduction")
        # Taylor polynomials of degree 63 and 62. 63! exceeds 2^224.
        s = c = I(1)
        w = -(z**2)
        for j in range(62, 0, -2):
            s = 1 + (s * w) / (j * (j + 1))
            c = 1 + (c * w) / (j * (j - 1))
        s, c = s * z + box(-1, 1), c + box(-1, 1)
        return ((s, c), (c, -s), (-s, -c), (-c, s))[k % 4]


def odd_series(x, sign):
    """atanh or atan with a geometric upper bound on the discarded tail."""
    require(x.mag() * 2 <= ONE and sign in (-1, 1), "odd series argument")
    # After term 2*120+1, the dropped absolute sum <= (1/2)^243 * 4/3.
    w = sign * x**2
    r = I(0)
    for j in range(120, -1, -1):
        r = r * w + ODD[j]
    return r * x + box(-1, 1)


require(
    ONE < factorial(63) and ONE * 2 < 2**80 * factorial(80) and 4 * ONE < 3 * 2**243,
    "series remainders do not fit this precision",
)
ODD = [I(1) / (2 * i + 1) for i in range(121)]
LOG2 = 2 * odd_series(I(1) / 3, 1)
PI = 16 * odd_series(I(1) / 5, -1) - 4 * odd_series(I(1) / 239, -1)
UNIT = box(-ONE, ONE)
