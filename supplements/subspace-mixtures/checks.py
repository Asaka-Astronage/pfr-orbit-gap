"""Finite subgroup optimization and rank-orbit calculations. Run with python -B."""
from itertools import combinations, product
from math import log
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.sparse import csr_matrix
from scipy.special import xlogy, logsumexp


def entropy(x, axis=-1):
    x = np.maximum(x, 0)
    return -xlogy(x, x).sum(axis=axis)


class Space:
    def __init__(self, p, n):
        self.p, self.n, self.shape = p, n, (p,) * n
        pts = np.indices(self.shape).reshape(n, -1).T
        self.points = pts
        count = len(pts)
        starts, dims, laws, rows = [], [], [], []
        offset = 0
        for rank in range(n+1):
            for pivots in combinations(range(n), rank):
                free = [(i, j) for i, pivot in enumerate(pivots)
                        for j in range(pivot+1, n) if j not in pivots]
                for values in product(range(p), repeat=len(free)):
                    a = np.zeros((rank, n), dtype=int)
                    for i, j in enumerate(pivots):
                        a[i, j] = 1
                    for ij, value in zip(free, values):
                        a[ij] = value
                    labels = (pts @ a.T % p) @ (p ** np.arange(rank))
                    starts.append(offset)
                    dims.append(n-rank)
                    laws.append((labels == 0) / p**(n-rank))
                    rows.extend(labels + offset)
                    offset += p**rank
        self.haars = np.array(laws)
        self.dims = np.array(dims)
        self.starts = starts
        cols = np.tile(np.arange(count), len(dims))
        self.quotients = csr_matrix((np.ones(len(rows)), (rows, cols)),
                                    shape=(offset, count))

    def evaluate(self, batch):
        mu = np.asarray(batch).reshape(-1, self.p**self.n)
        assert np.allclose(mu.sum(axis=1), 1) and mu.min() >= -1e-15
        f = mu.reshape((-1,) + self.shape)
        axes = tuple(range(1, self.n + 1))
        cf = np.fft.fftn(f, axes=axes)
        output = np.fft.ifftn(abs(cf)**2, axes=axes).real.reshape(mu.shape)
        assert output.min() > -1e-12
        h = entropy(mu)
        k = entropy(output) - h
        proj = self.quotients @ mu.T
        qh = np.add.reduceat(-xlogy(proj, proj), self.starts, axis=0)
        costs = qh + (self.dims[:, None] * log(self.p) - h) / 2
        b = costs.min(axis=0)
        assert np.all(k / 2 <= b + 1e-10)
        return np.stack([h, k, b, np.divide(b, k, out=np.zeros_like(k),
                                           where=k > 1e-10)], axis=1)

    def search(self, rng):
        lines = self.haars[self.dims == 1]
        unit = self.haars[self.dims == 0][0]
        def run(name, laws):
            best = None
            for start in range(0, len(laws), 48):
                values = self.evaluate(laws[start:start+48])
                j = np.argmax(values[:, -1])
                if best is None or values[j,-1] > best[-1]:
                    best = values[j]
            print(name, len(laws), 'best h,k,b,b/k', *(f'{x:.9f}' for x in best))
        print('field rank subgroups', self.p, self.n, len(self.haars))
        if len(lines) == 13:
            batch = []
            for size in range(1, len(lines)+1):
                for subset in combinations(range(len(lines)), size):
                    batch.append(lines[list(subset)].mean(axis=0))
            run('all uniform nonempty line subsets', batch)
        else:
            batch = []
            for _ in range(720):
                size = rng.integers(2, len(lines)+1)
                batch.append(lines[rng.choice(len(lines), size, replace=False)].mean(axis=0))
            run('sampled uniform distinct lines', batch)
        batch = []
        for _ in range(1200):
            # Unrestricted ranks, with both sparse and spread-out weight proposals.
            ids = rng.choice(len(self.dims), rng.integers(2, 14), replace=False)
            w = rng.dirichlet(np.full(len(ids), rng.choice([0.18, 0.7, 3.])))
            batch.append(w @ self.haars[ids])
        run('weighted random subspaces', batch)
        batch = []
        for _ in range(720):
            ids = rng.choice(len(lines), rng.integers(2, len(lines)+1), replace=False)
            w = rng.dirichlet(np.full(len(ids), rng.choice([0.2, 1., 5.])))
            batch.append(w @ lines[ids])
        run('weighted distinct lines', batch)
        # Coordinate ascent on four-direction supports, solving each one-weight
        # slice on a grid with local refinement around its best grid point.
        results = []
        for _ in range(12):
            ids = rng.choice(len(lines), 4, replace=False)
            components = np.vstack([unit, lines[ids]])
            w = rng.dirichlet(np.ones(len(components)))
            for cycle in range(3):
                for i in rng.permutation(len(w)):
                    base = w.copy()
                    base[i] = 0
                    if base.sum() < 1e-12:
                        continue
                    base /= base.sum()
                    law0 = base @ components
                    law1 = components[i]
                    grid = np.linspace(0, 1, 17)
                    mix = lambda t: (1-t)*law0 + t*law1
                    ratios = self.evaluate([mix(t) for t in grid])[:, -1]
                    j = ratios.argmax()
                    opt = minimize_scalar(lambda t: -self.evaluate([mix(t)])[0,-1],
                                          bounds=(grid[max(0,j-1)], grid[min(16,j+1)]),
                                          method='bounded', options={'xatol':1e-9})
                    t = opt.x if -opt.fun > ratios[j] else grid[j]
                    old = self.evaluate([w @ components])[0,-1]
                    if self.evaluate([mix(t)])[0,-1] >= old:
                        w = (1-t)*base
                        w[i] = t
            results.append(self.evaluate([w @ components])[0])
        row = max(results, key=lambda v:v[-1])
        print('zero + four lines, optimized 12 starts', *(f'{x:.9f}' for x in row))
        radial = lambda t: (1-t)*unit + t*lines.mean(axis=0)
        t = brentq(lambda z: entropy(radial(z))-self.n*log(self.p)/2, 0, 1)
        print('uniform lines with zero label, balanced endpoints', t,
              *self.evaluate([radial(t)])[0])
        if self.n == 3:
            for size in sorted({int(self.p**0.5), self.p, self.p**2} - {1}):
                vals = self.evaluate([lines[rng.choice(len(lines), size, replace=False)].mean(axis=0)
                                      for _ in range(32)])
                print('partial spread M, min/mean/max ratio', size,
                      *[fn(vals[:,-1]) for fn in (np.min,np.mean,np.max)])


def log_rank_count(p, a, b, j):
    def lp(s):
        return s*log(p) + np.log1p(-float(p)**(-s))
    return sum((i*log(p) + lp(a-i) + lp(b-i) - lp(j-i)) for i in range(j))


def gaussian_log(p, a, j):
    return log_rank_count(p, a, j, j) - log_rank_count(p, j, j, j)


def matrix_mixture(p, d, weights):
    # Given sum column space of dimension l, the d columns are iid Haar there.
    ranks = np.arange(d+1)
    counts = np.array([log_rank_count(p, d, d, j) for j in ranks])
    rk = np.zeros((d+1,d+1))
    for a in ranks:
        logits = [log_rank_count(p, int(a), d, j) for j in range(a+1)]
        rk[a,:a+1] = np.exp(logits-logsumexp(logits))
    joins = np.zeros(d+1)
    for a in np.flatnonzero(weights):
        for b in np.flatnonzero(weights):
            js = range(max(0,a+b-d), min(a,b)+1)
            logs = np.array([gaussian_log(p,a,j)+gaussian_log(p,d-a,b-j)
                             +(a-j)*(b-j)*log(p) for j in js])
            for j, prob in zip(js, np.exp(logs-logsumexp(logs))):
                joins[a+b-j] += weights[a]*weights[b]*prob
    def h(w):
        mass = w @ rk
        return entropy(mass) + mass @ counts
    h0, h1 = h(weights), h(joins)
    b = min(h0,d*d*log(p)-h0)/2
    return h0, h1-h0, b, b/(h1-h0)


if __name__ == '__main__':
    rng = np.random.default_rng(703007)
    for p,n in [(3,3),(3,4),(5,3)]:
        Space(p,n).search(rng)
    for p,d in [(3,4),(5,8),(17,16),(101,32)]:
        for a,b,q in [(max(1,round(.29*d)),0,1.),(1,d//2,.6),(1,d,.48)]:
            w = np.zeros(d+1)
            w[a] += q
            w[b] += 1-q
            print('matrix p,d,r1,r2,weight h,k,b,b/k',p,d,a,b,q,*matrix_mixture(p,d,w))
