"""Analytic ratios, compressed Wave 8 products and an exhaustive rank-four check."""
import csv
from itertools import combinations, product
from math import comb, exp, expm1, isqrt, log, log1p, factorial

import numpy as np

from hunt import OUT, entropy, radial

P = 5
L = log(P)


def rho(x):
    return radial(P, -expm1(-x))


def g(x):
    return entropy(rho(x))


def w8_dense():
    p, n = 5, 4
    pts = np.indices((p,)*n).reshape(n,-1).T
    y = np.prod([rho(2.**i)[pts[:,i+2]] for i in range(-2,2)], axis=0)
    a = np.fft.fftn(y.reshape((p,)*n))
    def inv(phi):
        return np.maximum(0, np.fft.ifftn(phi).real.ravel())
    diff = inv(abs(a)**2)
    heat = inv(a*np.exp(abs(a)**2-1))
    h, hh = entropy(y), entropy(heat)
    q = entropy(diff)-h
    groups = [[] for _ in range(n+1)]
    for r in range(n+1):
        for pivot in combinations(range(n),r):
            free = [j for j in range(n) if j not in pivot]
            slots = [(i,j) for i,v in enumerate(pivot) for j in free if j>v]
            for entries in product(range(p),repeat=len(slots)):
                mat = np.zeros((r,n),int)
                mat[np.arange(r,dtype=int),list(pivot)] = 1
                for (i,j),x in zip(slots,entries):
                    mat[i,j] = x
                remainder = (pts[:,free]-pts[:,pivot] @ mat[:,free]) % p
                labels = remainder @ (p**np.arange(len(free)))
                z = np.bincount(labels, y)
                zh = np.bincount(labels, heat)
                cost = entropy(z)+(r*L-h)/2
                renyi = log(np.sqrt(z).sum()) + log(p**r*np.sum(y**2/z[labels]))/2
                residual = entropy(z)+entropy(zh)+r*L-hh
                generators = mat @ (p**np.arange(n-1,-1,-1))
                groups[r].append((labels, generators, cost, renyi, residual,
                                  sum(diff[labels==0])))
    all_groups = [v for rank in groups for v in rank]
    b, renyi, resid = [min(v[i] for v in all_groups) for i in (2,3,4)]
    # All complete flags. Reweight transitions by the difference measure outside W.
    def visit(r, state, best):
        if r == n:
            return best
        total, weight = 0., 0.
        for nxt in groups[r+1]:
            if np.any(nxt[0][state[1]]):
                continue
            prob = (nxt[5]-state[5])/(1-state[5])
            weight += prob
            total += prob*visit(r+1,nxt,min(best,nxt[2]))
        assert abs(weight-1) < 3e-10
        return total
    flag = visit(0,groups[0][0],groups[0][0][2])
    tc = 2*(entropy(inv(a**3))-h)
    gm = sum(min(g(2.**i)/2, g(2.**i)/2+L/2-(-expm1(-2.**i))*L) for i in range(-2,2))
    print("W8 dense ranks", list(map(len,groups)), "H Q b", h,q,b)
    print("W8 dense six ratios",max(hh-h,resid)/q,renyi/q,b/tc,b/q,gm/q,flag/q)
    return np.array([max(hh-h,resid)/q,renyi/q,b/tc,b/q,gm/q,flag/q])


def flag_bound(m,k,j):
    # For an l*k dimensional slow projection, a union bound over annihilators.
    best, chosen, failure = 0., 0, 1.
    for ell in range(1,min(m,50)+1):
        r = k*ell
        ulog = log1p(.8*expm1(-2.**(1-ell)))
        logfail = r*L+ulog*j
        if logfail >= 0:
            continue
        fail = exp(logfail)
        slow = k*sum(g(2.**-i) for i in range(1,ell+1))
        val = (1-fail)*max(0,min(k*m*g(1)-j*L,r*L-slow))/2
        if val > best:
            best, chosen, failure = val,ell,fail
    return best,chosen,failure


def compressed(m,k,padding=0,beta=.01):
    # All finite rows here have m <= 200. One extra coordinate type for padding.
    types = [(2.**i,k) for i in range(-m,m)] + [(-log(beta),padding)]
    q = sum(w*(g(2*x)-g(x)) for x,w in types)
    h = sum(w*g(x) for x,w in types)
    b = sum(w*min(g(x),L-g(x))/2 for x,w in types)
    tc = sum(2*w*(g(3*x)-g(x)) for x,w in types)
    renyi, mix = 0., 0.
    for x,w in types:
        y = rho(x)
        renyi += w*min(log(np.sqrt(y).sum()), log(5*(y@y))/2)
        mix += w*min(g(x)/2,g(x)/2+L/2-(-expm1(-x))*L)
    poisson = np.array([exp(-1)/factorial(j) for j in range(22)])
    # Rounding from omitting N>=22 bounded separately by dimension*L*P(tail).
    a0,rhi = 0., 0.
    for x,w in types:
        hj = sum(prob*g((1+2*j)*x) for j,prob in enumerate(poisson))
        a0 += w*(hj-g(x))
        rhi += w*min(g(x),L-hj)
    phi = flag_bound(m,k,k*m//4)[0]
    ndim = 2*k*m+padding
    tail_bound = ndim*L/factorial(22)
    assert tail_bound < 1e-12
    gain = sum(w*(g((2.**min(m,32))*x)-g(x)) for x,w in types)
    return [m,k,padding,ndim,h,q,b,gain/q,max(0,a0)/q,
            max(a0+entropy(poisson)+1e-12,rhi+1e-12)/q,
            renyi/q,b/tc,b/q,mix/q,max(b,phi)/q,min(h,ndim*L-h)/(2*q)]


def scaling():
    print("C1: p, exact A/Q on fair two points")
    for p in [257,65537,2147483647,2**61-1]:
        w = -expm1(-p/(2*(p-1)))
        big, small = (1-w)/2+w/p,w/p
        ah = -2*big*log(big)-(p-2)*small*log(small) - log(2)
        q = (p-2)/(p-1)*log(2)
        print(p,ah/q)
    print("C3: p, interval length, exact b/TC (no modular wrap)")
    for p in [257,8191,65537,2147483647,2**61-1]:
        m = isqrt(p)+1
        b = (log(p)-log(m))/2
        if m > 100000:
            print(p,m,">=",b/(2*log(3)))
            continue
        j = np.arange(3*m-2,dtype=np.int64)
        def choose2(t):
            return np.where(t>=0,(t+2)*(t+1)//2,0)
        counts = sum((-1)**s*comb(3,s)*choose2(j-s*m) for s in range(4))
        assert counts.sum() == m**3
        tc = 2*(entropy(counts/float(m**3))-log(m))
        print(p,m,b/tc)
    print("C4: p, n, exact modular/Q for moment curve")
    for p in [17,127,257,8191,65537]:
        n = isqrt(p)
        q = log(p) - (log(p)/p+(1-1/p)*log(2))/(p-1)
        print(p,n,(n-1)*log(p)/(2*q))
    print("C6: fixed p=3, Haar rank m, e=1/m, lower bound on flag/Q")
    for m in [32,256,4096,65536,1048576]:
        e = 1/m
        h = entropy(radial(3,e))
        e2 = 2*e-e*e
        q = entropy(radial(3,e2))-h
        fail = -expm1(m*log1p(-2*e2/3))
        print(m,q,fail,fail*(log(3)-h)/(2*q))
    print("W8 growing m: m, k, number of slow scales, upper failure probability, flag/Q >=")
    for m,k in [(128,8),(4096,8),(65536,32),(1048576,128)]:
        bound,ell,fail = flag_bound(m,k,k*m//4)
        print(m,k,ell,fail,bound/(k*L))


if __name__ == "__main__":
    dense = w8_dense()
    rows = [compressed(2,1),compressed(8,4),compressed(128,8)]
    eta,beta = .1,.01
    q0 = rows[-1][5]
    kbeta = g(-2*log(beta))-g(-log(beta))
    pad = int(np.ceil(4*q0/(eta*kbeta)))
    rows.append(compressed(192,8,pad,beta))
    with (OUT/"products.csv").open("w") as f:
        w = csv.writer(f)
        w.writerow(["m","k","padding","n","H","Q","b","gain_over_Q_N=2^min(m,32)",
                    "poisson_lo","poisson_hi","renyi","evaluation","modular",
                    "mixture","flag_lo","flag_hi"])
        w.writerows(rows)
    first = np.array(rows[0])
    assert first[8]-1e-11 <= dense[0] <= first[9]+1e-11
    np.testing.assert_allclose(dense[1:5],first[10:14],atol=1e-12)
    assert first[14]-1e-11 <= dense[5] <= first[15]+1e-11
    scaling()
