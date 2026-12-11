"""Finite sums in nats. Run with the research venv and one numerical thread."""
import os
for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[var] = "1"
from math import log, sqrt
import numpy as np


def entropy(mass):
    v = np.asarray(mass).ravel()
    v = v[v > 0]
    return -float(v @ np.log(v))


def difference(mu):
    values = np.fft.ifftn(abs(np.fft.fftn(mu)) ** 2).real
    assert values.min() > -1e-12
    values = np.maximum(values, 0)
    return values / values.sum()


def ratio(mu, enumerate_lines=False):
    p = mu.shape[0]
    n = mu.ndim
    h = entropy(mu)
    b = min(h, n * log(p) - h) / 2
    if enumerate_lines:
        assert n == 2
        x, y = np.indices(mu.shape)
        for quotient in [x] + [(y - a*x) % p for a in range(p)]:
            masses = np.bincount(quotient.ravel(), weights=mu.ravel(), minlength=p)
            b = min(b, entropy(masses) + (log(p)-h)/2)
    k = entropy(difference(mu)) - h
    return h, b, k, b/k


def show(name, mu, enum=False):
    print(f"{name:32s}", *(f"{x:.8f}" for x in ratio(mu, enum)))


def boxes():
    print("law, H, b, self-distance, b/self-distance")
    for p, n in [(11, 2), (31, 2), (101, 2), (11, 3), (31, 3), (11, 4), (7, 6)]:
        m = int(sqrt(p)/2)
        grid = np.indices((p,)*n)
        counts = np.zeros(grid.shape[1:], dtype=np.int32)
        for c in range(1, p):
            inside = (grid * c + m) % p <= 2*m
            counts += inside.all(axis=0)
        mu = counts / counts.sum()
        show(f"scaled box p={p} n={n} M={m}", mu, n == 2)
        if n in (2, 3):
            show(f"uniform box cone p={p} n={n}", (counts > 0)/(counts > 0).sum(), n == 2)
            show(f"two scaled boxes p={p} n={n}", difference(mu), n == 2)
    for p, L in [(11, 3), (31, 5), (101, 10)]:
        x, y = np.indices((p, p))
        mask = sum(((y-a*x) % p == 0) & (x != 0) for a in range(L))
        show(f"projective interval p={p} L={L}", mask/mask.sum(), True)
    for p in (3, 5, 7, 11):
        a, b, c, d = np.indices((p,)*4)
        mask = (a*d-b*c) % p == 0
        show(f"2x2 det cone p={p}", mask/mask.sum())
        a, b, c = np.indices((p,)*3)
        mask = (a*c-b*b) % p == 0
        show(f"symmetric det cone p={p}", mask/mask.sum())


def mersenne():
    print("Mersenne k, law, H/log p, gain/log p, ratio")
    for k in (5, 7, 13, 17, 19):
        p = 2**k-1
        x = np.arange(p, dtype=np.int64)
        centered = np.minimum(x, p-x)
        for label, base in [("Bohr", (centered <= int(sqrt(p)/2)).astype(float)),
                            ("Gauss", np.exp(-0.5*(centered/(sqrt(p)/3))**2))]:
            base /= base.sum()
            mu = sum(base[(x*2**j) % p] for j in range(k)) / k
            assert np.max(abs(mu-mu[(x*2) % p])) < 1e-14
            h, b, gain, res = ratio(mu)
            print(k, label, *(f"{t:.8f}" for t in (h/log(p), gain/log(p), res)))


def large_mersenne():
    print("Bohr analytic ratio enclosures (bounds rounded outward)")
    from math import ceil, floor
    for k in (127, 521, 2203, 4423):
        p = 2**k-1
        residue = 4
        for _ in range(k-2):
            residue = (residue*residue-2) % p
        assert residue == 0  # Lucas-Lehmer, for the listed prime exponents
        P = log(p)
        h0 = log(2**(k//2)+1)
        h1 = h0 + log(k)
        average = sum(min(j*log(2), P-j*log(2), h0, P-h0) for j in range(k))/k
        lower = min(h0, P-h1)/(2*(average+log(3)+2*log(k)))
        upper = (P/4)/(average-log(6)-log(k))
        print(k, floor(1000*lower)/1000, ceil(1000*upper)/1000)


def marginal_entropy(rows, masses, *cols):
    keys = np.stack([rows[c] for c in cols], axis=-1)
    _, labels = np.unique(keys, axis=0, return_inverse=True)
    return entropy(np.bincount(labels.ravel(), weights=masses))


def three():
    p = 5
    a, b, c = np.indices((p,)*3).reshape(3, -1)
    rows = dict(U=(a+b)%p, V=(a+c)%p, S=(a+b+c)%p)
    for eps in (.1, .01, .001):
        mu = np.full(p, (1-eps)/p)
        mu[0] += eps
        masses = mu[a]*mu[b]*mu[c]
        def h(*cols):
            return marginal_entropy(rows, masses, *cols)
        info = h("U","S")+h("V","S")-h("S")-h("U","V","S")
        gain = h("U")-entropy(mu)
        assert abs(info-(2*gain+entropy(mu)-h("S"))) < 1e-13
        print("three copies, radial Haar perturbation", eps, "CMI/gain", f"{info/gain:.8f}")


def four():
    p = 5
    a, b, c, d = np.indices((p,)*4).reshape(4, -1)
    s = (a+b+c+d) % p
    rows = dict(S=s, O=(s!=0).astype(int), U=(a+b)%p, V=(a+c)%p,
                T=(b+c)%p, W=(b-c)%p, Ucomp=(c+d)%p, Vcomp=(b+d)%p)
    assert np.all((rows["U"]-rows["V"]-rows["W"])%p == 0)
    def cmi(x, y, z):
        def h(*cols):
            return marginal_entropy(rows, masses, *cols)
        return h(*x,z)+h(*y,z)-h(z)-h(*x,*y,z)
    for label, mu in [("radial", np.array([.5]+[.125]*4)), ("Haar", np.full(p,1/p))]:
        masses = mu[a]*mu[b]*mu[c]*mu[d]
        for z in ("S", "O"):
            print(label, "conditioning", z, "I(U;V), I(U;T), I(U;W), I(row;col)",
                  *(f"{t:.8f}" for t in
                    (cmi(["U"],["V"],z), cmi(["U"],["T"],z), cmi(["U"],["W"],z),
                     cmi(["U","Ucomp"],["V","Vcomp"],z))))
        for key, event in [("S=1",s==1), ("[S] nonzero",s!=0)]:
            cond = np.bincount(rows["U"][event], weights=masses[event], minlength=p)/masses[event].sum()
            print(label, key, "U conditional", np.round(cond, 8).tolist())
        if label == "Haar":
            assert abs(cmi(["U","Ucomp"],["V","Vcomp"],"O")-4*log(4)/5)<1e-12


if __name__ == "__main__":
    boxes()
    mersenne()
    large_mersenne()
    three()
    four()
