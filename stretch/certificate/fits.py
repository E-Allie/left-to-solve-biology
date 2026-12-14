"""Published decimal parameters. Order is a, b, c, d, e, alpha, gamma, tau."""

from fractions import Fraction

from intervals import ONE, PI, I, require

# Li et al. (2012), PMC4332817, Figures 1, 2, 3, 4, 5, in that order.
DATA = {
    6: "3.77371e-5 2.16826 .1125 35.8389 .0221502 120.506 4.11393 8.25",
    8: "3.55846e-5 .550617 .05 11.4347 .00499998 126.001 2.25483 6.24999",
    7: ".000369212 1.24217 .18146 18.9992 1.0081e-6 102.628 3.31137 10.1688",
    13: ".000117609 .862168 .09 225.199 .0087969 367.165 2.9 18",
    27: "6.37576e-5 .246901 .09 32.3333 5e-5 160 3.2 21.25",
}


class Fit:
    def __init__(self, n):
        self.n = n
        self.raw = tuple(map(Fraction, DATA[n].split()))
        a, b, c, d, e, al, g, tau = map(I, self.raw)
        self.g, self.tau = g, tau
        require(all(z > 0 for z in self.raw) and g.lo > ONE, "domain")

        def balance(z):
            r = (z / al).pow_real(g)
            return z * (e + (a * d / c) * r / (1 + r)) - b

        l, u = I(32), I(160)
        require(balance(l).hi < 0 < balance(u).lo, "initial bracket")
        for _ in range(151):
            z = (l + u) / 2
            v = balance(z)
            if v.hi < 0:
                l = z
            elif v.lo > 0:
                u = z
            else:
                raise ArithmeticError("ambiguous bisection")
        self.G = l.hull(u)
        self.r = (self.G / al).pow_real(g)
        self.basal_insulin = d / c * self.r / (1 + self.r)
        self.A = b / self.G
        self.q = c / self.A
        self.s = e / self.A
        self.K = (1 - self.s) * g / (1 + self.r)
        self.simple = 4 * c / (a * d * g)
        require(0 < self.s.lo <= self.s.hi < ONE, "positive basal insulin")
        if self.K.hi < ONE:
            self.w = self.d0 = self.T = self.tau0 = None
            return
        require(self.K.lo > ONE, "unresolved Hopf regime")
        self.h2 = g * (1 - self.r) / (2 * (1 + self.r))
        a2 = 1 / self.q**2
        self.w = (
            2 * (self.K**2 - 1) / (1 + a2 + ((1 - a2) ** 2 + 4 * a2 * self.K**2).sqrt())
        ).sqrt()
        self.W = self.w / self.q
        self.d0 = PI - self.w.atan() - self.W.atan()
        self.T = self.d0 / self.w
        self.tau0 = self.T / self.A
        require(self.d0.lo > 0, "nonpositive delay angle")

    def P(self, z):
        a = z.pow_real(self.g)
        return (1 - self.s) * (a - 1) / (1 + self.r * a)


if __name__ == "__main__":
    for n in DATA:
        s = Fit(n)
        print(n, "G", s.G, "K", s.K, "simple", s.simple, "T", s.T, "tau0", s.tau0)
