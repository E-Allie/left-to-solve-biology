"""Small dense polynomials with rigorous real interval coefficients."""

from intervals import ONE, I, box, num, up


class Poly:
    def __init__(self, co=0):
        a = [num(co)] if isinstance(co, (I, int)) else [num(x) for x in co]
        while a and a[-1].lo == a[-1].hi == 0:
            a.pop()
        self.a = a

    def __len__(self):
        return len(self.a)

    def __getitem__(self, i):
        return self.a[i] if 0 <= i < len(self) else I(0)

    def __neg__(self):
        return Poly(-x for x in self.a)

    def __add__(self, q):
        q = poly(q)
        return Poly(self[i] + q[i] for i in range(max(len(self), len(q))))

    __radd__ = __add__

    def __sub__(self, q):
        return self + (-q)

    def __rsub__(self, q):
        return (-self) + q

    def __mul__(self, q):
        if isinstance(q, (I, int)):
            return Poly(x * q for x in self.a)
        if len(self) == 0 or len(q) == 0:
            return Poly()
        a = [I(0)] * (len(self) + len(q) - 1)
        for i, x in enumerate(self.a):
            if x.mag():
                for j, y in enumerate(q.a):
                    a[i + j] = a[i + j] + x * y
        return Poly(a)

    __rmul__ = __mul__

    def __truediv__(self, c):
        return Poly(x / c for x in self.a)

    def __pow__(self, k):
        if k == 0:
            return Poly(1)
        if k == 1:
            return self
        if k % 2:
            return self * (self ** (k - 1))
        a = self ** (k // 2)
        return a * a

    def __call__(self, x):
        y = I(0)
        for c in reversed(self.a):
            y = y * x + c
        return y

    def derivative(self):
        return Poly(self[i] * i for i in range(1, len(self)))

    def flip(self):
        return Poly(x if i % 2 == 0 else -x for i, x in enumerate(self.a))

    def reverse(self):
        return Poly(reversed(self.a))

    def truncate(self, n, r):
        # Coefficients from order n up, evaluated at |x| <= r,
        # are folded into the new order-n coefficient.
        if len(self) <= n + 1:
            return self
        rad = num(r).mag()
        err = 0
        for a in reversed(self.a[n + 1 :]):
            err = up((err + a.mag()) * rad, ONE)
        return Poly(self.a[:n] + [self[n] + box(-err, err)])


def poly(x):
    return x if isinstance(x, Poly) else Poly(x)


X = Poly([0, 1])
