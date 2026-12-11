"""Search signed-permutation invariant mixtures at the balanced entropy boundary."""
from itertools import permutations, product
from math import log
import numpy as np
from scipy.optimize import minimize, brentq
from checks import Space, entropy


def run(p, n, rng):
    g = Space(p,n)
    dims = g.dims
    zero = g.haars[dims == 0][0]
    images = []
    for perm in permutations(range(n)):
        for signs in product([1,-1], repeat=n-1):
            y = g.points[:,perm] * (1,*signs) % p
            images.append(np.ravel_multi_index(y.T, g.shape))
    classes = {}
    for mu in g.haars:
        # Integer counts distinguish orbit-averaged laws at fixed rank.
        counts = np.count_nonzero(mu[np.array(images)], axis=0)
        key = (np.count_nonzero(mu), tuple(counts))
        if key not in classes:
            classes[key] = counts / counts.sum()
    orbits = np.array(list(classes.values()))
    target = n*log(p)/2
    def stats(w):
        mu = w @ orbits
        cf = np.fft.fftn(mu.reshape(g.shape))
        out = np.fft.ifftn(abs(cf)**2).real.ravel()
        return entropy(mu), entropy(out)
    def eq(w):
        return stats(w)[0]-target
    best = None
    seeds = []
    # All two-orbit boundary crossings, plus random full-dimensional starts.
    for i, hi in enumerate(orbits):
        for j, lo in enumerate(orbits):
            if entropy(hi) > target > entropy(lo):
                t = brentq(lambda x: entropy((1-x)*lo+x*hi)-target,0,1)
                w = np.zeros(len(orbits))
                w[j], w[i] = 1-t,t
                seeds.append(w)
    for _ in range(24):
        seeds.append(rng.dirichlet(np.full(len(orbits),.6)))
    for w0 in seeds:
        sol = minimize(lambda w: stats(w)[1], w0, method='SLSQP',
                       constraints=[dict(type='eq', fun=lambda w:w.sum()-1),
                                    dict(type='eq', fun=eq)],
                       bounds=[(0,1)]*len(orbits),options=dict(ftol=1e-12,maxiter=180))
        for w in [w0,sol.x]:
            if abs(w.sum()-1) < 1e-8 and abs(eq(w)) < 1e-8:
                row = g.evaluate([w @ orbits])[0]
                if best is None or row[-1] > best[0][-1]:
                    best = row, w
    print('signed permutation p,n,orbits,starts h,k,b,b/k',p,n,len(orbits),
          len(seeds),*best[0],flush=True)
    print('orbit weights',np.round(best[1],9),flush=True)


if __name__ == '__main__':
    rng = np.random.default_rng(703008)
    for p,n in [(3,3),(3,4),(5,3)]:
        run(p,n,rng)
