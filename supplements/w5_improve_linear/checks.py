"""Finite entropy and sampler checks. Run with the repository interpreter and -B."""
from itertools import combinations, product
from math import log
import numpy as np


def entropy(probs):
    a = np.asarray(probs).ravel()
    assert a.min() > -1e-11 and abs(a.sum() - 1) < 1e-9
    a = a[a > 1e-14]
    return -np.dot(a, np.log(a))


def difference(mu, nu):
    return np.fft.ifftn(np.fft.fftn(mu) * np.fft.fftn(nu).conj()).real


def dilation(mu, c):
    p = mu.shape[0]
    idx = (np.arange(p) * pow(int(c), -1, p)) % p
    return mu[np.ix_(*([idx] * mu.ndim))]


def quotient_tables(p, n):
    points = np.indices((p,) * n).reshape(n, -1).T
    for rank in range(n + 1):
        for pivots in combinations(range(n), rank):
            free = [(i, j) for i, pivot in enumerate(pivots)
                    for j in range(pivot + 1, n) if j not in pivots]
            for values in product(range(p), repeat=len(free)):
                mat = np.zeros((rank, n), dtype=int)
                mat[np.arange(rank, dtype=int), list(pivots)] = 1
                for ij, val in zip(free, values):
                    mat[ij] = val
                labels = ((points @ mat.T) % p) @ (p ** np.arange(rank))
                yield rank, labels


def evaluate(laws, p, n):
    ent = [entropy(mu) for mu in laws]
    growth = [entropy(difference(mu, mu)) - h for mu, h in zip(laws, ent)]
    best = [float("inf")] * len(laws)
    for rank, labels in quotient_tables(p, n):
        for i, mu in enumerate(laws):
            proj = np.bincount(labels, weights=mu.ravel())
            cost = entropy(proj) + ((n - rank) * log(p) - ent[i]) / 2
            best[i] = min(best[i], cost)
    for i, k in enumerate(growth):
        assert k / 2 <= best[i] + 1e-9
    return list(zip(ent, growth, best))


def plane_mixture(rng, p, n, r, count):
    coeff = np.array(list(product(range(p), repeat=r)))
    result = np.zeros((p,) * n)
    used = set()
    while len(used) < count:
        points = coeff @ rng.integers(p, size=(r, n)) % p
        inds = tuple(sorted(np.ravel_multi_index(points.T, result.shape)))
        if len(set(inds)) == p ** r and inds not in used:
            used.add(inds)
            result.ravel()[list(inds)] += 1 / (count * p ** r)
    return result


def conic(p):
    result = np.zeros((p, p, p))
    u = np.arange(p)
    for t in range(p):
        result[u, u*t % p, u*t*t % p] += 1
    result[0, 0, u] += 1
    return result / result.sum()


def bohr_case(p, n, radius, subgroup):
    x = np.indices((p,) * n)
    allowed = np.ones(p, dtype=bool)
    for c in subgroup:
        residues = np.arange(p)*c % p
        allowed &= np.minimum(residues, p-residues) <= radius
    mask = np.all(allowed[x] & allowed[(x + np.roll(x, 1, axis=0)) % p], axis=0)
    mu = mask.astype(float) / mask.sum()
    dilates = [dilation(mu, c) for c in range(1, p)]
    cone = np.mean(dilates, axis=0)
    d_avg = np.mean([entropy(difference(mu, nu)) for nu in dilates]) - entropy(mu)
    assert all(np.allclose(dilation(mu, c), mu) for c in subgroup)
    print("bohr parameters", p, n, radius, subgroup, "side", allowed.sum(), "size", mask.sum())
    for label, (h, k, b) in zip(["Y", "CY"], evaluate([mu, cone], p, n)):
        print(label, "h k b b/k", *(f"{z:.8f}" for z in (h, k, b, b/k)))
        if label == "Y":
            print("D_avg b/D_avg", f"{d_avg:.8f}", f"{b/d_avg:.8f}")


def sampler_check(p, rng):
    # Fourier transforms of probability masses. Products represent convolution.
    base = conic(p)
    coords = np.array(np.nonzero(base))
    masses = base[tuple(coords)]
    batches = []
    for _ in range(3):
        picked = coords[:, rng.choice(len(masses), size=8, p=masses)]
        a = np.zeros_like(base)
        np.add.at(a, tuple(picked), 1/8)
        batches.append(a)
    hat = np.fft.fftn(base)

    def estimator(batch):
        z = [[hat] + [np.fft.fftn(dilation(a, c)) for c in range(1, p)] for a in batch]
        pair = sum(z[i][t]*z[j][(1-t) % p]*hat
                   for i, j in combinations(range(3), 2) for t in range(p)) / p
        triple = sum(z[0][t]*z[1][s]*z[2][(1-t-s) % p]
                     for t in range(p) for s in range(p)) / (p*p)
        return pair - 2*triple

    shift = (1, 0, 1)
    shifted = [np.roll(a, shift, axis=(0, 1, 2)) for a in batches]
    residual = np.max(np.abs(np.fft.ifftn(estimator(shifted))
                             - np.roll(np.fft.ifftn(estimator(batches)), shift, axis=(0,1,2))))
    single = max(np.max(np.abs(estimator([a if i == j else base for j in range(3)]) - hat**3))
                 for i, a in enumerate(batches))
    assert max(residual, single) < 1e-12
    print("sampler p, translation error, single-batch error", p, f"{residual:.2g}", f"{single:.2g}")


if __name__ == "__main__":
    rng = np.random.default_rng(703005)
    for p in (2, 3, 5, 7):
        sampler_check(p, rng)
    for p, n, r, m in [(3, 5, 2, 9), (3, 5, 2, 27), (5, 4, 1, 5), (7, 3, 1, 7)]:
        results = evaluate([plane_mixture(rng, p, n, r, m) for _ in range(8)], p, n)
        h, k, b = np.array(results).T
        print("random p,n,r,M", p,n,r,m, "mean h,k,b and min/max b/k",
              *(f"{z:.8f}" for z in (h.mean(), k.mean(), b.mean(), (b/k).min(), (b/k).max())))
    for p in (3, 7, 13):
        h, k, b = evaluate([conic(p)], p, 3)[0]
        print("conic", p, "h k b b/k", *(f"{z:.8f}" for z in (h,k,b,b/k)))
    # Couple two coordinate lines to the two colors of the projective conic.
    p = 3
    coupled = np.zeros((p,) * 5)
    for a in range(p + 1):
        color = int(a >= (p + 1) // 2)
        line = (1, a, a*a) if a < p else (0, 0, 1)
        for u, v in product(range(p), repeat=2):
            idx = ((u, 0) if color == 0 else (0, u)) + tuple(v*z % p for z in line)
            coupled[idx] += 1
    coupled /= coupled.sum()
    h, k, b = evaluate([coupled], p, 5)[0]
    print("coupled conic", p, "h k b b/k", *(f"{z:.8f}" for z in (h,k,b,b/k)))
    bohr_case(7, 4, 2, [1, 6])
    bohr_case(13, 3, 4, [1, 3, 9])
