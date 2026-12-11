"""Independent finite checks of lattice inequalities, lifting, and matrix orbit sums."""
from math import log
import numpy as np
from checks import Space, entropy, matrix_mixture


def lattice(p,n,rng):
    g = Space(p,n)
    masks = g.haars > 0
    catalog = {tuple(mask): i for i,mask in enumerate(masks)}
    m = len(masks)
    meet = np.empty((m,m),int)
    join = np.empty_like(meet)
    for i in range(m):
        for j in range(i,m):
            k = catalog[tuple(masks[i] & masks[j])]
            meet[i,j] = meet[j,i] = k
            upper = np.all(~(masks[i] | masks[j]) | masks,axis=1)
            l = np.flatnonzero(upper & (g.dims == g.dims[i]+g.dims[j]-g.dims[k]))[0]
            join[i,j] = join[j,i] = l
    worst = np.zeros(3)
    for _ in range(32):
        w = rng.dirichlet(np.full(m,.15))
        mu = w @ g.haars
        out = np.fft.ifftn(abs(np.fft.fftn(mu.reshape(g.shape)))**2).real.ravel()
        def increments(law):
            q = g.quotients @ law
            qh = np.add.reduceat(-np.where(q>0,q*np.log(np.maximum(q,1e-300)),0),
                                 g.starts)
            return qh + g.dims*log(p)-entropy(law)
        a = increments(mu)
        a2 = increments(out)
        worst[0] = max(worst[0], np.max(a[join]+a[meet]-a[:,None]-a))
        # Every subspace, not only a median.
        worst[1] = max(worst[1], np.max(a[meet] @ w - (a-a2)))
        for alpha in [.25,.5,.75]:
            phi = g.dims[meet] @ w-alpha*g.dims
            opt = np.flatnonzero(phi >= max(phi)-1e-12)
            worst[2] = max(worst[2], np.max(alpha*a[opt]-(a[meet] @ w)[opt]))
    print('p,n; largest violations submodularity, decrement, median',p,n,*worst)
    assert max(worst) < 1e-11


def check_erasure(p,n,rng):
    g = Space(p,n)
    e,t = 1/p,1-1/p
    bit = entropy([e,t])
    lines = g.haars[g.dims == 1]
    shells = lines.copy() / t
    shells[:,0] = 0
    worst = 0.
    for u in [0.,1/(2*p),e,.5,.99]:
        for _ in range(8):
            mu = (1-u)*rng.dirichlet(np.ones(len(lines))) @ shells
            mu[0] = u
            completed = t*mu
            completed[0] += e
            h,k,_,_ = g.evaluate([mu])[0]
            _,ke,be,_ = g.evaluate([completed])[0]
            proj = g.quotients @ mu
            vals = -np.where(proj > 0, proj*np.log(np.maximum(proj,1e-300)), 0)
            qh = np.add.reduceat(vals,g.starts)
            bt = np.min(t*(qh-h/2)+g.dims*log(p)/2)
            growth = t*t*k+t*e*h
            worst = max(worst,bt-bit/2-be,be-bt-bit,
                        growth-bit-ke,ke-growth-2*bit)
    print('erasure bounds p,n,max violation',p,n,worst)
    assert worst < 1e-11


if __name__ == '__main__':
    rng = np.random.default_rng(703009)
    for p,n in [(3,3),(3,4),(5,3)]:
        lattice(p,n,rng)
    for p,n in [(3,3),(3,4),(5,3)]:
        check_erasure(p,n,rng)
    for p in [2,3]:
        g = Space(p,4)
        for w in [[0,1,0],[.13,.67,.20]]:
            w = np.array(w)
            u = g.points.reshape(-1,2,2)
            mu = np.zeros(len(u))
            mu[0] = w[0]
            directions = [(1,t) for t in range(p)]+[(0,1)]
            for x,y in directions:
                mask = np.all((x*u[:,1,:]-y*u[:,0,:]) % p == 0,axis=1)
                mu[mask] += w[1]/((p+1)*p**2)
            mu += w[2]/p**4
            err = np.max(abs(g.evaluate([mu])[0]-matrix_mixture(p,2,w)))
            print('matrix enumeration residual',p,w,err)
            assert err < 1e-11
