"""Independent numeric sanity checks for the W5 Claude audit of w4_scalar_core."""
from math import log, e
import itertools


def h2(x):
    return 0.0 if x in (0, 1) else -x * log(x) - (1 - x) * log(1 - x)


def Hmix(q, p):  # entropy of (1-q)delta_0 + q U_{F_p}
    a = q * (1 - 1 / p)
    return -a * log(a / (p - 1)) - (1 - a) * log(1 - a)


print("== supremum examples (rank one, b=min(h,P-h)/2) ==")
for p, q in ((2, .2201), (3, .2392)):
    P = log(p)
    h, hk = Hmix(q, p), Hmix(2 * q - q * q, p)
    print(p, "h-P/2=%.5f" % (h - P / 2), "b/k=%.6f" % (min(h, P - h) / 2 / (hk - h)))

print("== rare-atom ratio at u=1/32 ==", 31 / 16 * (log(32) - log(2)) / (log(32) + 1))

print("== coordinate thm: max_{q<1/2} (h2(q^2)+2q log2)/q ==",
      max((h2(q * q) + 2 * q * log(2)) / q for q in [i / 10000 for i in range(1, 5000)]))

print("== trimming lemma failure probabilities ==")
for k in (0, 1, 10, 1000):
    T = 1e5 * (1 + k)
    pE = (2 * k + 4 / e) / T
    pD = (3 * k + 6 / e) / T
    print(k, "P(notE)=%.2e P(notD)=%.2e massA0>=%.6f witness>=%.6f" % (pE, pD, 1 - pE - 8 * pD, 3 / 4 - pE))

print("== Step 3 final probability ==", 1 - e / 50 - 1 / 16)

# Brute-force the pivot on small cones in F_p^3 (random direction families).
import random
random.seed(5)
for p in (3, 5, 7):
    dirs = [v for v in itertools.product(range(p), repeat=3) if any(v)]
    proj = []
    seen = set()
    for v in dirs:
        i = next(j for j in range(3) if v[j])
        inv = pow(v[i], -1, p)
        w = tuple(x * inv % p for x in v)
        if w not in seen:
            seen.add(w); proj.append(w)
    tested = hyp = 0
    for _ in range(3000):
        fam = random.sample(proj, random.randint(1, 4))
        A = {(0, 0, 0)} | {tuple(c * x % p for x in w) for w in fam for c in range(1, p)}
        A2 = {tuple((a + b) % p for a, b in zip(x, y)) for x in A for y in A}
        K = len(A2) / len(A)
        tested += 1
        if p > K ** 4:
            hyp += 1
            A3 = {tuple((a + b) % p for a, b in zip(x, y)) for x in A2 for y in A}
            assert A3 == A2, (p, fam)
    print("pivot p=%d tested=%d hypothesis-satisfied=%d all passed" % (p, tested, hyp))

# Check the 1D cone collision identity: avg_c coll(B - cB') = s^2 + (1-s)^2/(p-1)
for p in (5, 7, 11):
    random.seed(p)
    w = [random.random() for _ in range(p)]
    S = sum(w); w = [x / S for x in w]
    s = sum(x * x for x in w)
    tot = 0
    for c in range(1, p):
        out = [0] * p
        for a in range(p):
            for b in range(p):
                out[(a - c * b) % p] += w[a] * w[b]
        tot += sum(x * x for x in out)
    print("collision identity p=%d lhs=%.12f rhs=%.12f" % (p, tot / (p - 1), s * s + (1 - s) ** 2 / (p - 1)))
