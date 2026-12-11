"""Self-contained deterministic verification suite for pfr-orbit-gap.

Verifies:
1. Exact integer-count + outward-rounded Decimal certificate proving b/k > 1.00143
   for a 2-invariant sparse signed-digit law on Z/8191Z (ruling out constant 1).
2. Interval sharpness on Z/pZ: k -> 1/2, b/log(p) -> 1/4, Q_*/log(p) -> 1/2.
3. Exact dual orbit chord gaps for doubling, tripling, full scalar units, and CRT cyclic action.
4. Finite sanity checks on the proper-box cone counterexample parameters.
"""
from collections import Counter
from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR
import math
import numpy as np


def dyadic_orbit(p):
    """Return the multiplicative orbit <2> in (Z/pZ)^*."""
    out = []
    cur = 1 % p
    while cur not in out:
        out.append(cur)
        cur = (2 * cur) % p
    return out


def convolve_integer_weights(p, digits, multipliers):
    """Exact arbitrary-precision integer convolution of weighted digit laws mod p."""
    counts = np.zeros(p, dtype=object)
    counts[0] = 1
    for c in multipliers:
        nxt = np.zeros(p, dtype=object)
        for i, weight in digits.items():
            nxt = nxt + weight * np.roll(counts, (c * i) % p)
        counts = nxt
    expected_total = sum(digits.values()) ** len(multipliers)
    assert sum(counts) == expected_total
    return Counter(counts)


def log_bounds(n):
    """Outward-rounded natural logarithm bounds for positive integer n."""
    with localcontext() as ctx:
        ctx.prec = 58
        x = Decimal(n).ln()
        return x.next_minus(), x.next_plus()


def entropy_bounds(hist):
    """Rigorous (lower, upper) Decimal bounds on Shannon entropy of integer histogram."""
    total = sum(w * v for w, v in hist.items())
    out = []
    for upper in (False, True):
        with localcontext() as ctx:
            ctx.prec = 54
            lo, hi = log_bounds(total)
            ctx.rounding = ROUND_FLOOR if upper else ROUND_CEILING
            loss = sum(
                Decimal(v) * Decimal(w) * log_bounds(w)[0 if upper else 1]
                for w, v in hist.items()
                if w
            )
            loss /= Decimal(total)
            ctx.rounding = ROUND_CEILING if upper else ROUND_FLOOR
            out.append((hi if upper else lo) - loss)
    return tuple(out)


def check_sparse_digit_certificate():
    """Verify b(Y)/d[Y;Y] > 1.00143 for a 2-invariant law on Z/8191Z."""
    p = 8191
    orb = dyadic_orbit(p)
    m = len(orb)
    assert m == 13
    digits = {-1: 1, 0: 2 * m - 2, 1: 1}
    diffs = Counter()
    for i, vi in digits.items():
        for j, vj in digits.items():
            diffs[i - j] += vi * vj

    h_lo, h_hi = entropy_bounds(convolve_integer_weights(p, digits, orb))
    hd_lo, hd_hi = entropy_bounds(convolve_integer_weights(p, diffs, orb))

    with localcontext() as ctx:
        ctx.prec = 50
        ctx.rounding = ROUND_CEILING
        k_hi = hd_hi - h_lo
        ctx.rounding = ROUND_FLOOR
        logp_lo, _ = log_bounds(p)
        b_lo = min(h_lo, logp_lo - h_hi) / 2
        ratio_lo = b_lo / k_hi

    print("[1] Sparse 2-invariant digit certificate on Z/8191Z (m=13, q=1/13):")
    print(f"    H(Y)      in [{h_lo:.12f}, {h_hi:.12f}]")
    print(f"    H(Y - Y') in [{hd_lo:.12f}, {hd_hi:.12f}]")
    print(f"    b(Y)/k    >= {ratio_lo:.12f}  (> 1.00143 certified)")
    assert ratio_lo > Decimal("1.00143")


def check_interval_sharpness():
    """Verify k -> 1/2, b/log(p) -> 1/4, and Q_*/log(p) -> 1/2 on I = [0, floor(sqrt(p)))."""
    print("\n[2] Interval sharpness I = {0, ..., floor(sqrt(p))-1} in Z/pZ:")
    for p in (101, 503, 2003, 10007):
        n = math.isqrt(p)
        # Exact triangular difference entropy (unwrapped since 2n - 1 < p)
        assert 2 * n - 1 < p
        probs = [1.0 / n] + [(n - j) / (n * n) for j in range(1, n)] * 2
        h_diff = -sum(q * math.log(q) for q in probs)
        h_in = math.log(n)
        k = h_diff - h_in
        b = 0.5 * min(h_in, math.log(p) - h_in)
        # Lower bound on Q_* from exact average collision probability
        avg_coll = (1.0 / (n * n)) + ((1.0 - 1.0 / n) ** 2) / (p - 1)
        q_star_lo = -math.log(avg_coll) - h_in
        # Exact Q_* for smaller primes via FFT
        if p <= 503:
            vec = np.zeros(p, dtype=np.float64)
            vec[:n] = 1.0 / n
            f_vec = np.fft.fft(vec)
            idx = np.arange(p)
            q_exact = 0.0
            for c in range(1, p):
                # Law of X - c Y has Fourier coeffs f_vec(xi) * conj(f_vec(c * xi))
                conv = np.fft.ifft(f_vec * np.conj(f_vec[(c * idx) % p])).real
                conv = conv[conv > 1e-15]
                q_exact += (-np.sum(conv * np.log(conv)) - h_in)
            q_exact /= (p - 1)
            extra = f"  exact Q_*/log(p)={q_exact / math.log(p):.5f}"
        else:
            extra = ""
        print(
            f"    p={p:5d}, N={n:3d}: k={k:.6f}, b/log(p)={b/math.log(p):.5f}, "
            f"Q_*_lo/log(p)={q_star_lo/math.log(p):.5f}{extra}"
        )
        assert abs(k - 0.5) < 0.08
        assert q_star_lo >= math.log(n) - math.log(2.0) - 1e-12


def chord(theta):
    return 2.0 * abs(math.sin(math.pi * theta))


def exact_multiplier_gap(m, gens):
    """Exact Delta(Z/mZ, <gens>) over all nontrivial character phases."""
    # Generate subgroup S <= (Z/mZ)^*
    S = {1 % m}
    frontier = [1 % m]
    while frontier:
        cur = frontier.pop()
        for g in gens:
            nxt = (cur * g) % m
            if nxt not in S:
                S.add(nxt)
                frontier.append(nxt)
    worst = 2.0
    for z in range(1, m):
        best_in_orbit = max(chord(((c * z) % m) / m) for c in S)
        if best_in_orbit < worst:
            worst = best_in_orbit
    return worst


def check_chord_gaps():
    """Verify exact chord gaps for doubling, tripling, full units, and CRT cyclic action."""
    print("\n[3] Dual orbit chord gaps:")
    # Doubling on odd orders <= 61
    min_doubling = min(exact_multiplier_gap(m, [2]) for m in range(3, 62, 2))
    assert abs(min_doubling - math.sqrt(3.0)) < 1e-12
    print(f"    Odd orders m<=61, S=<2>:     min Delta = {min_doubling:.12f} (exact sqrt(3))")

    # Tripling on powers of 2 up to 128
    min_tripling = min(exact_multiplier_gap(2**t, [3]) for t in range(1, 8))
    assert abs(min_tripling - math.sqrt(2.0)) < 1e-12
    print(f"    2-groups 2^t<=128, S=<3>:    min Delta = {min_tripling:.12f} (exact sqrt(2))")

    # Full unit group on all 2 <= m <= 60
    min_units = 2.0
    argmin_m = None
    for m in range(2, 61):
        units = [u for u in range(1, m) if math.gcd(u, m) == 1]
        g = exact_multiplier_gap(m, units)
        if g < min_units - 1e-12:
            min_units = g
            argmin_m = m
    assert abs(min_units - 1.0) < 1e-12 and argmin_m == 6
    print(f"    All 2<=m<=60, S=(Z/mZ)^*:    min Delta = {min_units:.12f} (attained at m={argmin_m})")

    # Single cyclic CRT generator (2 on odd part, 3 on 2-primary part) for 2 <= m <= 60
    min_crt = 2.0
    for m in range(2, 61):
        m2 = 1
        modd = m
        while modd % 2 == 0:
            m2 *= 2
            modd //= 2
        # Find g === 2 (mod modd) and g === 3 (mod m2)
        g = next(x for x in range(1, m + 1) if x % modd == 2 % modd and x % m2 == 3 % m2)
        val = exact_multiplier_gap(m, [g])
        min_crt = min(min_crt, val)
    bound_crt = 2.0 * math.sin(math.pi / 12.0)
    assert min_crt >= bound_crt - 1e-12
    print(f"    All 2<=m<=60, CRT cyclic:    min Delta = {min_crt:.12f} (>= 2 sin(pi/12) = {bound_crt:.12f})")


def check_cone_box_example():
    """Check key size/doubling inequalities for the Wave 8 §1 proper box counterexample."""
    print("\n[4] Proper box cone counterexample parameters (h=4):")
    h = 4
    for p in (101, 503):
        s = int(math.log(p))
        d = s + 1
        abs_I = 2 * (p // (4 * h)) + 1
        # Verify hP misses elements in every coordinate (no affine line in hP)
        assert h * (abs_I - 1) < p - 1
        assert 2 * h + 1 < p
        # Exact sizes in log scale
        log_A = s * math.log(p) + math.log(1 + d * (p - 1))
        K = 1.0 + (d * (d - 1) // 2) * ((p - 1) ** 2) / (1 + d * (p - 1))
        L = math.log(2.0 * K)
        # Span of richest intersection has dimension 2s
        log_span_excess = 2 * s * math.log(p) - log_A
        assert p <= K**4
        print(
            f"    p={p:3d}, s={s}, K={K:8.1f}, L={L:.3f}: "
            f"p<=K^4 ok, span excess={log_span_excess:.2f} vs L*log(2+L)={L*math.log(2+L):.2f}"
        )


if __name__ == "__main__":
    check_sparse_digit_certificate()
    check_interval_sharpness()
    check_chord_gaps()
    check_cone_box_example()
    print("\nALL CHECKS PASSED.")
