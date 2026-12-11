"""Six single-law diagnostics. All entropies are in nats."""
import argparse
import csv
from functools import lru_cache
from math import exp, isqrt, log
from pathlib import Path

import numpy as np
from scipy.optimize import brentq, linprog
from scipy.special import entr

OUT = Path(__file__).resolve().parent
NAMES = ("poisson", "renyi", "evaluation", "modular", "mixture", "flag")
RNG = np.random.default_rng(703031)


def entropy(x):
    return float(entr(np.maximum(x, 0)).sum())


def radial(p, e):
    y = np.full(p, e / p)
    y[0] += 1 - e
    return y


def dyadic(p):
    c, orbit = 1, []
    while c not in orbit:
        orbit.append(c)
        c = 2*c % p
    return orbit


def clean(x):
    # Only used on inverse FFTs of probability laws.
    x = np.maximum(x.real, 0)
    return x / x.sum()


class Space:
    """Line or plane. Direction labels in the plane are quotient functionals."""
    def __init__(self, p, n, full):
        self.p, self.n, self.L = p, n, log(p)
        self.shape = (p,) * n
        self.size = p ** n
        pts = np.indices(self.shape).reshape(n, -1)
        self.labels = [] if n == 1 else [
            (pts[0] + s * pts[1]) % p for s in range(p)] + [pts[1]]
        scalars = range(1, p) if full else dyadic(p)
        self.perms = [np.ravel_multi_index(tuple((-pow(c, -1, p)*pts) % p), self.shape)
                      for c in scalars]
        if n == 2:
            self.lines = np.array([row == t for row in self.labels for t in range(p)])
            self.pack = np.column_stack((self.lines.T / p, np.ones(self.size)/self.size))
            self.reward = -np.r_[np.ones(len(self.lines)), 2.]

    def fft(self, y):
        return np.fft.fftn(y.reshape(self.shape))

    def inv(self, a):
        return clean(np.fft.ifftn(a).ravel())

    def quotients(self, y):
        return [np.bincount(row, weights=y, minlength=self.p) for row in self.labels]

    def data(self, y, only=None):
        y = np.array(y, dtype=float).flatten()
        y = y / y.sum()
        p, L, n = self.p, self.L, self.n
        h, a = entropy(y), self.fft(y)
        # All permutations index the probability law of -cY.
        q = np.mean([entropy(self.inv(a*self.fft(y[perm]))) - h for perm in self.perms])
        z = self.quotients(y)
        hs = np.array([entropy(row) for row in z])
        costs = np.r_[h/2, hs+(L-h)/2, (n*L-h)/2]
        b = max(0., min(costs))
        metrics = {}
        if only in (None, 0):
            phi = np.mean([abs(self.fft(y[perm]))**2 for perm in self.perms], axis=0)
            heat = self.inv(a*np.exp(phi-1))
            hh = entropy(heat)
            aq = hh-h
            rq = min(h, n*L-hh, *(hs[i]+entropy(zz)+L-hh
                                  for i, zz in enumerate(self.quotients(heat))))
            metrics["poisson"] = max(aq, rq)
        if only in (None, 1):
            vals = [2*log(np.sqrt(y).sum()), log(self.size*(y@y))]
            for row, zz in zip(self.labels, z):
                denom = zz[row]
                active = denom > 0
                vals.append(2*log(np.sqrt(zz).sum()) +
                            log(p*np.sum(y[active]**2/denom[active])))
            metrics["renyi"] = max(0., min(vals)/2)
        if only in (None, 2):
            total = entropy(self.inv(a**3))+entropy(self.inv(a*a*np.conj(a)))-2*h
            metrics["evaluation"] = max(total, 0.)
        if only in (None, 3):
            if n == 1:
                modular = b
            else:
                modular = sum(sorted(np.minimum(hs, L/2))[:2])-h/2
            metrics["modular"] = modular
        if only in (None, 4):
            vals = [h/2]
            if n == 1:
                vals.append(h/2+L/2 - p*y.min()*L)
            else:
                for row in self.labels:
                    minima = np.full(p, np.inf)
                    np.minimum.at(minima, row, y)
                    vals.append(h/2+L/2-p*sum(minima)*L)
                sol = linprog(self.reward, A_ub=self.pack, b_ub=y,
                              bounds=(0, None), method="highs",
                              options={"primal_feasibility_tolerance": 1e-10,
                                       "dual_feasibility_tolerance": 1e-10})
                if not sol.success:
                    raise RuntimeError(sol.message)
                vals.append(h/2+L+sol.fun*L)
            metrics["mixture"] = max(0., min(vals))
        if only in (None, 5):
            flag = b
            if n == 2:
                diff = self.inv(abs(a)**2)
                weights = np.array([diff[(row == 0) & (np.arange(self.size) != 0)].sum()
                                    for row in self.labels])
                if weights.sum() > 1e-13:
                    flag = weights @ np.minimum(costs[1:-1], min(costs[0], costs[-1])) / weights.sum()
            metrics["flag"] = flag
        def score(name, value):
            if name == "evaluation":
                return b/value if value > 1e-12 else 0.
            return value/q if q > 1e-12 else 0.
        return (h, q, b, [score(name, v) for name, v in metrics.items()])


@lru_cache(None)
def space(p, n=1, full=True):
    return Space(p, n, full)


def interval(p, length):
    return np.r_[np.ones(length)/length, np.zeros(p-length)]


def signed_digits(p):
    orbit = dyadic(p)
    y = interval(p, 1)
    e = 1/len(orbit)
    for c in orbit:
        y = (1-e)*y + e/2*(np.roll(y, c)+np.roll(y, -c))
    return y


def stationary(eta):
    def derivative(s):
        def fp(v):
            return .8*log((5-4*v)/v)
        return (2*(1-s)*fp(s*(2-s)) - fp(s)
                + 2*eta*(.4*fp(.6+.4*s)-.5*fp(s)))
    return brentq(derivative, 1e-9, .85, xtol=1e-14)


def classify(writer, label, p, n, y, full=True):
    h, q, b, scores = space(p, n, full).data(y)
    writer.writerow([label, p, n, "full" if full else "dyadic", h, q, b, *scores])


def structured():
    with (OUT / "structured.csv").open("w") as f:
        w = csv.writer(f)
        w.writerow(["law","p","n","S","H","Q","b",*NAMES])
        for e in [1e-2, 1e-4, 1e-6, 1e-8, 1e-10]:
            classify(w, f"tiny {e}", 3, 1, radial(3, e))
        q = brentq(lambda s: entropy(radial(3, s))-log(3)/2, .001, .99)
        classify(w, f"ternary q={q:.12g}", 3, 1, radial(3, q))
        for p in [3, 5]:
            eye = np.eye(p) / p
            horizontal = np.zeros((p, p))
            horizontal[0] = 1/p
            atom = np.zeros((p, p))
            atom[0,0] = 1
            mix = .23*atom + .29*eye + .31*horizontal + .17/p**2
            classify(w, "ranks 0,1,2", p, 2, mix)
        for eta in [.1, .02, .001]:
            s = stationary(eta)
            classify(w, f"stationary eta={eta} s={s:.12g}", 5, 1, radial(5,s))
        for p in [127, 257, 8191]:
            classify(w, "sparse signed digits", p, 1, signed_digits(p), False)
        for p in [7, 11, 31, 127, 257]:
            for full in ([True, False] if len(dyadic(p)) < p-1 else [True]):
                classify(w, "interval", p, 1, interval(p,isqrt(p)+1), full)
        for p, lengths in [(7,(2,4)),(11,(2,6)),(17,(2,9))]:
            classify(w, f"box {lengths}", p, 2,
                     np.outer(*(interval(p,i) for i in lengths)))
        for p in [5, 31, 257]:
            classify(w, "two points", p, 1, interval(p,2))
            classify(w, "punctured", p, 1, (1-interval(p,1))/(p-1))
        for beta in [.01,.001,.0001]:
            classify(w, f"near Haar beta={beta}", 5, 1, radial(5,1-beta))


def adversarial():
    """Pairwise mass transfers explore the closed simplex, including faces."""
    with (OUT/"search.csv").open("w") as f:
        w = csv.writer(f)
        w.writerow(["p","n","S","objective","score","Q","b","probabilities"])
        for p,n in [(3,2),(5,1),(5,2),(7,1),(11,1)]:
            for full in ([False,True] if p == 7 else [True]):
                g = space(p,n,full)
                for j,name in enumerate(NAMES):
                    record = -1.
                    for alpha in [.16, 1., 8.]:
                        y = RNG.dirichlet(np.full(g.size,alpha))
                        def value(y):
                            _, q, b, s = g.data(y,j)
                            return s[0] if q>1e-7 else -1.
                        score = value(y)
                        for step in range(75):
                            a,b = RNG.choice(g.size,2,replace=False)
                            v = y.copy()
                            if step % 11 == 0:
                                v = (1-.18)*v+.18/g.size
                            else:
                                mass = v[a]*(1 if step%5==0 else RNG.random())
                                v[a] -= mass
                                v[b] += mass
                            new = value(v)
                            if new >= score:
                                score,y = new,v
                        if score > record:
                            record,winner = score,y.copy()
                    _, q, b, s = g.data(winner,j)
                    w.writerow([p,n,"full" if full else "dyadic",name,s[0],q,b,
                                " ".join(format(t, ".17g") for t in winner)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("task",choices=["structured","search"])
    args = parser.parse_args()
    (structured if args.task=="structured" else adversarial)()
