"""W6 Claude audit: independent checks of w5_improve_linear §1 (beta=2 estimator) and small lemmas.

Run:  OMP_NUM_THREADS=1 python3 -I -B audit_checks.py
Everything is written from scratch (does not import Codex's checks.py).
"""
from itertools import product
from math import log, comb
import numpy as np

rng = np.random.default_rng(20261211)


# ---------------------------------------------------------------- group helpers
def cone(p, n, lines, rng):
    """Uniform indicator of a random cone: 0 plus `lines` random lines (all nonzero multiples)."""
    S = np.zeros((p,) * n, dtype=bool)
    S[(0,) * n] = True
    for _ in range(lines):
        v = rng.integers(p, size=n)
        if not v.any():
            continue
        for c in range(1, p):
            S[tuple((c * v) % p)] = True
    return S


def sumset(S, k):
    """k-fold sumset of a boolean array S (via FFT support)."""
    out = S.copy()
    for _ in range(k - 1):
        conv = np.fft.ifftn(np.fft.fftn(out.astype(float)) * np.fft.fftn(S.astype(float))).real
        out = conv > 0.5
    return out


def dil(a, c):
    """Pushforward of a measure array a by x -> c x."""
    p = a.shape[0]
    idx = (np.arange(p) * pow(int(c), -1, p)) % p
    return a[np.ix_(*([idx] * a.ndim))]


def op_hat(nu):
    """Fourier multiplier of T_nu g(x) = E_{b~nu} g(x+b):  conj(nu_hat)."""
    return np.conj(np.fft.fftn(nu))


# ---------------------------------------------------------------- estimator (4)
def estimator_hat(batches, mu, ghat, p):
    """Fourier transform of h_a in (4).  batches = list of 3 measure arrays (empirical)."""
    muh = op_hat(mu)
    K = [[muh] + [op_hat(dil(nu, c)) for c in range(1, p)] for nu in batches]
    pair = sum(K[i][u] * K[j][(1 - u) % p] * muh
               for i, j in ((0, 1), (0, 2), (1, 2)) for u in range(p)) / p
    trip = sum(K[0][u] * K[1][v] * K[2][(1 - u - v) % p]
               for u in range(p) for v in range(p)) / p**2
    return (pair - 2 * trip) * ghat


def empirical(B_idx, shape, M, rng):
    pts = B_idx[rng.integers(len(B_idx), size=M)]
    a = np.zeros(shape)
    np.add.at(a, tuple(pts.T), 1.0 / M)
    return a, pts


def from_points(pts, shape):
    a = np.zeros(shape)
    np.add.at(a, tuple(pts.T), 1.0 / len(pts))
    return a


def check_estimator(p, n, lines, Ms, trials):
    B = cone(p, n, lines, rng)
    shape = B.shape
    B_idx = np.argwhere(B)
    mu = B / B.sum()
    D = sumset(B, 4)                      # D = 4B
    ghat = np.fft.fftn(D.astype(float))
    h = np.fft.ifftn(op_hat(mu) ** 3 * ghat).real   # mu^3 g
    assert np.allclose(h[B], 1.0)          # h = 1 on B
    # (a) shift equivariance with a random shift v, (b) first-order cancellation
    nus, pts = zip(*[empirical(B_idx, shape, 7, rng) for _ in range(3)])
    v = rng.integers(p, size=n)
    sh = [from_points((P + v) % p, shape) for P in pts]
    e1 = np.fft.ifftn(estimator_hat(list(nus), mu, ghat, p)).real
    e2 = np.fft.ifftn(estimator_hat(sh, mu, ghat, p)).real
    shift_err = np.max(np.abs(e2 - np.roll(e1, tuple(-v), axis=tuple(range(n)))))
    first = max(np.max(np.abs(np.fft.ifftn(estimator_hat(
        [nus[i] if j == i else mu for j in range(3)], mu, ghat, p)).real - h)) for i in range(3))
    # (c) scaling of error: quadratic estimator vs first-order (linear) estimator
    rows = []
    for M in Ms:
        q_err, l_err, bias = [], [], np.zeros(shape)
        for _ in range(trials):
            nus = [empirical(B_idx, shape, M, rng)[0] for _ in range(3)]
            hq = np.fft.ifftn(estimator_hat(nus, mu, ghat, p)).real
            hl = np.fft.ifftn(op_hat(nus[0]) * op_hat(mu) ** 2 * ghat).real
            q_err.append(np.sqrt(np.mean((hq - h) ** 2)))
            l_err.append(np.sqrt(np.mean((hl - h) ** 2)))
            bias += hq - h
        rows.append((M, np.mean(q_err), np.mean(l_err), np.max(np.abs(bias / trials))))
    return B.sum() / B.size, shift_err, first, rows


# ---------------------------------------------------------------- small lemmas
def kl_bern(u, q):
    t = 0.0
    if u > 0:
        t += u * log(u / q)
    if u < 1:
        t += (1 - u) * log((1 - u) / (1 - q))
    return t


def half_spectrum_deficits():
    """Min over the half-spectrum of KL(xi Z_T || U_{F_p}) / log p, for invariant T."""
    out = []
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 101, 10007):
        P = log(p)
        best = float("inf")
        for u in np.linspace(0, 1, 20001):
            fc = (p * u - 1) / (p - 1)
            if abs(fc) >= 0.5 - 1e-12:
                Hxi = -(u * log(u) if u > 0 else 0) - ((1 - u) * log((1 - u) / (p - 1)) if u < 1 else 0)
                best = min(best, P - Hxi)
        out.append((p, best, best / P))
    return out


def symmetry_identity():
    """log l - log(1+(l-1)^2/(p-1)) is symmetric under l <-> p/l (used in (9))."""
    err = 0.0
    for p in (5, 13, 101, 10007):
        for l in np.linspace(1, p, 257):
            f = lambda x: log(x) - log(1 + (x - 1) ** 2 / (p - 1))
            err = max(err, abs(f(l) - f(p / l)))
    return err


def moment_bound(M, z, trials, p=5, n=2):
    """Monte Carlo of E exp(z V), V = (nu-mu)(nu'-mu)psi(x), vs exp(log3 z^2/M^2)."""
    B = cone(p, n, 3, rng)
    B_idx = np.argwhere(B)
    mu = B / B.sum()
    psi = rng.random(B.shape)
    psih = np.fft.fftn(psi)
    vals = []
    for _ in range(trials):
        a = empirical(B_idx, B.shape, M, rng)[0]
        b = empirical(B_idx, B.shape, M, rng)[0]
        V = np.fft.ifftn((op_hat(a) - op_hat(mu)) * (op_hat(b) - op_hat(mu)) * psih).real
        vals.append(V.ravel()[0])
    vals = np.array(vals)
    return np.mean(np.exp(z * vals)), np.mean(np.exp(-z * vals)), np.exp(log(3) * z * z / M / M)


if __name__ == "__main__":
    print("== estimator (4) on genuine uniform cones ==")
    for (p, n, lines) in [(2, 6, 12), (3, 4, 6), (5, 3, 4), (7, 3, 3)]:
        dens, se, fe, rows = check_estimator(p, n, lines, Ms=(8, 32, 128), trials=60)
        print(f"p={p} n={n} density={dens:.3f} shift_err={se:.1e} first_order_err={fe:.1e}")
        for M, q, l, bias in rows:
            print(f"   M={M:4d}  RMS quad={q:.4e}  RMS linear={l:.4e}  ratio={q/l:.3f}  |mean bias|max={bias:.1e}")
    print("== half-spectrum KL deficit (invariant T): p, min KL, min KL / log p ==")
    for p, b, r in half_spectrum_deficits():
        print(f"   p={p:6d}  minKL={b:.4f}  minKL/P={r:.4f}")
    print("== symmetry identity in (9): max error", f"{symmetry_identity():.1e}")
    print("== moment bound (5): E e^{zV}, E e^{-zV}, bound exp(log3 z^2/M^2) ==")
    for M in (8, 32):
        print("  ", M, *(f"{x:.5f}" for x in moment_bound(M, M / 2, 3000)))
    # binary Hamming-ball / weight example sanity
    m = 50
    K = (1 + m + comb(m, 2)) / (m + 1)
    print("== star example in F_2^m: m, K, log(m+1) - 8 log 2 (lower bd for H in 8A):",
          m, f"{K:.2f}", f"{log(m+1) - 8*log(2):.3f}")
