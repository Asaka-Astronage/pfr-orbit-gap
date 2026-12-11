"""Finite-law checks for the order-three GGMT array. Entropies use nats."""
import os

for variable in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
                 "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[variable] = "1"

from itertools import product
import math
import numpy as np

TOL = 1e-12
WEIGHTS = np.array([[1, 1, -2], [1, -2, 1], [-2, 1, 1]])
ROW, COL = np.indices((3, 3))
DIAG = (-ROW - COL) % 3


class Audit:
    def __init__(self):
        self.max_error = 0.0
        self.max_violation = 0.0

    def equal(self, a, b):
        error = float(np.max(np.abs(np.asarray(a) - b)))
        assert error <= TOL, (a, b, error)
        self.max_error = max(self.max_error, error)

    def nonnegative(self, value):
        assert value >= -TOL, value
        self.max_violation = max(self.max_violation, -float(value))


def entropy(prob):
    entries = prob[prob > 0]
    return -float(np.sum(entries * np.log(entries), dtype=np.longdouble))


def scale(mu, a):
    result = np.empty_like(mu)
    result[(a * np.arange(len(mu))) % len(mu)] = mu
    return result


def field_rank(matrix, p):
    matrix = np.array(matrix, dtype=int) % p
    rank = 0
    for col in range(matrix.shape[1]):
        pivots = np.flatnonzero(matrix[rank:, col])
        if not len(pivots):
            continue
        pivot = rank + pivots[0]
        matrix[[rank, pivot]] = matrix[[pivot, rank]]
        matrix[rank] = matrix[rank] * pow(int(matrix[rank, col]), -1, p) % p
        for j in range(rank + 1, len(matrix)):
            matrix[j] = (matrix[j] - matrix[j, col] * matrix[rank]) % p
        rank += 1
    return rank


def linear_law(laws, forms):
    """Direct convolution along cyclic lines, no sampling or Fourier truncation."""
    p = len(laws[0])
    coeff = np.asarray(forms, dtype=int).reshape(-1, len(laws)).T % p
    result = np.zeros((p,) * coeff.shape[1])
    result.flat[0] = 1
    for law, row in zip(laws, coeff):
        axes = tuple(np.flatnonzero(row))
        if axes:
            steps = row[list(axes)]
            result = sum(mass * np.roll(result, tuple(t * steps), axis=axes)
                         for t, mass in enumerate(law) if mass)
    return result


def sumlaw(laws):
    return linear_law(laws, np.ones(len(laws), int))


def md(laws):
    return entropy(sumlaw(laws)) - np.mean([entropy(mu) for mu in laws])


def qdist(mu, nu):
    p = len(mu)
    return np.mean([entropy(sumlaw([mu, scale(nu, a)])) for a in range(1, p)]) - (
        entropy(mu) + entropy(nu)) / 2


def distance(mu, nu):
    return entropy(sumlaw([mu, scale(nu, -1)])) - (entropy(mu) + entropy(nu)) / 2


def average_md(laws):
    p = len(laws[0])
    return np.mean([md([laws[0], scale(laws[1], a), scale(laws[2], b)])
                    for a, b in product(range(1, p), repeat=2)])


def reference_bounds(raw, flat, audit):
    p = len(raw[0])
    budget = average_md(raw)
    q = [[qdist(mu, nu) for nu in raw] for mu in raw]
    audit.nonnegative(6 * budget - sum(q[i][j] for i in range(3)
                                        for j in range(3) if i != j))
    audit.nonnegative(6 * budget - sum(q[i][i] for i in range(3)))
    for labels in ([0, 0, 0], [0, 1, 2], [2, 1, 2]):
        row = [raw[i] for i in labels]
        growth = average_md(row) + np.mean(list(map(entropy, row))) - entropy(row[-1])
        upper = sum(q[labels[-1]][j] + (entropy(raw[j])-entropy(row[-1])) / 2
                    for j in labels[:-1])
        audit.nonnegative(upper - growth)
    if p != 3 and any(not np.allclose(mu[1:], mu[1], rtol=0, atol=TOL) for mu in raw):
        return  # Fixed weighted columns need not be permutations in this case.
    k = md(raw)
    mean_h = np.mean(list(map(entropy, raw)))
    zt = linear_law(flat, [COL.ravel(), np.ones(9, int)])
    z, t = zt.sum(axis=1), zt.sum(axis=0)
    info = entropy(z) + entropy(t) - entropy(zt)
    audit.nonnegative(5*k + mean_h - entropy(t))
    audit.nonnegative(56*math.log2(3)*k + mean_h - entropy(z))
    audit.nonnegative(4*k - info)
    costs = sum(mass * distance(mu, v / mass) for mu in raw
                for mass, v in zip(t, zt.T))
    audit.nonnegative(135*math.log2(3)*k - costs)
    if p == 3:
        # Lemma 5.5: check (5.20) on every individual total fibre.
        joint = linear_law(flat, [ROW.ravel(), COL.ravel(), np.ones(9, int)])
        x, y = np.indices((p, p))
        for v in np.moveaxis(joint, -1, 0):
            v = v / v.sum()
            third = (-x-y) % p
            w = np.bincount(third.ravel(), weights=v.ravel(), minlength=p)
            delta = 2*(entropy(v.sum(axis=0))+entropy(v.sum(axis=1))+entropy(w))-3*entropy(v)
            cost = 0.
            for r, mass in enumerate(w):
                pair = np.where(third == r, v / mass, 0.)
                cost += mass * distance(pair.sum(axis=0), pair.sum(axis=1))
            audit.nonnegative(delta-cost)


def laws_for(p, case):
    x = np.arange(p)
    if case == "invariant":
        zero = [0.63, 0.41, 0.76]
        return [np.where(x == 0, z, (1 - z) / (p - 1)) for z in zero]
    weights = [2 + ((x + 1) ** 2 + 3 * i * x + 2 * i) % (p + 2 + i)
               for i in range(3)]
    return [w / w.sum() for w in weights]


def cmi_pair_total(laws, a, b):
    t = np.ones(9, int)
    joint = linear_law(laws, [a, b, t])
    return (entropy(joint.sum(axis=0)) + entropy(joint.sum(axis=1)) -
            entropy(joint.sum(axis=(0, 1))) - entropy(joint))


def fibre_stats(first, tails, outer):
    """Individual labels L_i = first_i + tail_i. Aggregate sum is of a_i first_i."""
    p = len(first[0])
    x = np.arange(p)
    pairs = [mu[:, None] * nu[(x[None, :] - x[:, None]) % p]
             for mu, nu in zip(first, tails)]
    label_h = sum(entropy(j.sum(axis=0)) for j in pairs)
    input_cond_h = np.mean([entropy(j) - entropy(j.sum(axis=0)) for j in pairs])
    # Convolution in value; the three independently sampled labels stay separate.
    spectra = []
    for a, pair in zip(outer, pairs):
        dilated = np.empty_like(pair)
        dilated[a * x % p] = pair
        spectra.append(np.fft.rfft(dilated, axis=0))
    spec = (spectra[0][:, :, None, None] * spectra[1][:, None, :, None] *
            spectra[2][:, None, None, :])
    law = np.fft.irfft(spec, n=p, axis=0)
    assert law.min() >= -1e-15
    h_cond = entropy(law) - label_h
    return h_cond - input_cond_h, h_cond, law


def grid_check(cells, audit, ref):
    p = len(cells[0][0])
    flat = sum(cells, [])
    ri = [(ROW.ravel() == i).astype(int) for i in range(3)]
    cj = [(COL.ravel() == j).astype(int) for j in range(3)]
    row_laws = [sumlaw(row) for row in cells]
    columns = list(zip(*cells))
    col_laws = [sumlaw(col) for col in columns]
    joint = linear_law(flat, ri + cj[:2])
    h_rows = sum(map(entropy, row_laws))
    h_cols = sum(map(entropy, col_laws))
    total = sumlaw(row_laws)
    info = h_rows + h_cols - entropy(joint) - entropy(total)
    fibre_d = []
    ref_gap = 0.
    for j in (0, 1):
        first = columns[j]
        tails = [sumlaw(row[j + 1:]) for row in cells]
        value, last_cond, _ = fibre_stats(first, tails, [1, 1, 1])
        fibre_d.append(value)
        audit.nonnegative(value)
        for mu, tail in zip(first, tails):
            x = np.arange(p)
            pairs = mu[:, None] * tail[(x[None, :] - x[:, None]) % p]
            labels = pairs.sum(axis=0)
            ref_gap += sum(mass * qdist(ref, law / mass)
                           for mass, law in zip(labels, pairs.T)) - qdist(ref, mu)
    for row, out in zip(cells, row_laws):
        ref_gap += qdist(ref, out) - qdist(ref, row[-1])
    audit.nonnegative(h_rows - sum(map(entropy, columns[-1])) - ref_gap)
    left = sum(md(col) for col in columns)
    slack = left - sum(fibre_d) - md(row_laws) - info
    second_info = entropy(joint) - entropy(joint.sum(axis=-1)) - last_cond
    audit.equal(slack, second_info)
    for z in [info, slack]:
        audit.nonnegative(z)
    return info


def averaged_chain(cells, audit):
    """GGMT Lemma 4.1 on G^2 for all (1,a,b), with pi(x,l)=l."""
    p = len(cells[0][0])
    x = np.arange(p)
    first = [r[0] for r in cells]
    tails = [sumlaw(r[1:]) for r in cells]
    labels = [sumlaw([mu, nu]) for mu, nu in zip(first, tails)]
    input_h = np.mean([entropy(mu) + entropy(nu) for mu, nu in zip(first, tails)])
    label_grid = np.indices((p, p, p))
    pieces = []
    for a, b in product(range(1, p), repeat=2):
        outer = [1, a, b]
        first_sum, tail_sum = [sumlaw([scale(mu, c) for mu, c in zip(laws, outer)])
                               for laws in (first, tails)]
        left = entropy(first_sum) + entropy(tail_sum) - input_h
        image = md([scale(mu, c) for mu, c in zip(labels, outer)])
        fibre, _, joint = fibre_stats(first, tails, outer)
        label_total = (label_grid[0] + a * label_grid[1] + b * label_grid[2]) % p
        reduced = np.stack([np.bincount(label_total.ravel(), weights=slice_.ravel(),
                                         minlength=p) for slice_ in joint])
        audit.equal(reduced, first_sum[:, None] * tail_sum[(x[None, :]-x[:, None]) % p])
        info = (entropy(reduced) + entropy(joint.sum(axis=0)) - entropy(joint) -
                entropy(reduced.sum(axis=0)))
        audit.nonnegative(info)
        audit.nonnegative(fibre)
        audit.nonnegative(image)
        audit.equal(left, image + fibre + info)
        pieces.append([left, image, fibre, info])
    means = np.mean(pieces, axis=0)
    audit.equal(means[0], sum(means[1:]))
    return means


def averaged_grid(cells, raw, audit):
    """Integrate the full Corollary 4.4 over row dilations at a fixed inner array."""
    p = len(raw[0])
    x, y, label = np.indices((p, p, p))
    row_laws = [sumlaw(row) for row in cells]
    row_entropies = sum(map(entropy, row_laws))
    pair_spectra = []
    for row in cells:
        mass = row[0][x] * row[1][y] * row[2][(label-x-y) % p]
        pair_spectra.append(np.fft.fft2(mass, axes=(0, 1)))
    freq = np.arange(p)
    columns = list(zip(*cells))
    tails = [[sumlaw(r[j+1:]) for r in cells] for j in (0, 1)]
    budget = average_md(raw)
    totals = []
    for a, b in product(range(1, p), repeat=2):
        outer = [1, a, b]
        aligned = [arr[np.ix_(c*freq % p, c*freq % p, freq)]
                   for arr, c in zip(pair_spectra, outer)]
        spec = (aligned[0][:, :, :, None, None] * aligned[1][:, :, None, :, None]
                * aligned[2][:, :, None, None, :])
        joint = np.fft.ifft2(spec, axes=(0, 1)).real
        assert joint.min() >= -1e-15
        weighted_rows = [scale(mu, c) for mu, c in zip(row_laws, outer)]
        weighted_cols = [[scale(mu, c) for mu, c in zip(col, outer)] for col in columns]
        info = (row_entropies + sum(entropy(sumlaw(col)) for col in weighted_cols)
                - entropy(joint) - entropy(sumlaw(weighted_rows)))
        fibres = [fibre_stats(columns[j], tails[j], outer) for j in (0, 1)]
        competitor_d = md(weighted_rows) + sum(f[0] for f in fibres)
        omitted = entropy(joint) - entropy(joint.sum(axis=1)) - fibres[1][1]
        input_d = sum(md(col) for col in weighted_cols)
        audit.equal(input_d, competitor_d + info + omitted)
        audit.nonnegative(info)
        audit.nonnegative(omitted)
        totals.append([input_d, competitor_d, info, omitted])
    input_d, competitor_d, info, omitted = np.mean(totals, axis=0)
    audit.equal(input_d, 3*budget)
    audit.equal(3*budget, competitor_d + info + omitted)
    return info, omitted


def run(p, case, audit):
    raw = laws_for(p, case)
    cells = [[scale(raw[i], w) for w in row] for i, row in enumerate(WEIGHTS)]
    flat = sum(cells, [])
    forms = [ROW.ravel(), COL.ravel(), DIAG.ravel()]
    defect = linear_law(flat, [sum(forms), np.ones(9, int)])
    audit.equal(defect.sum(), 1.)
    if p == 3:
        audit.equal(defect[0].sum(), 1.)
    else:
        assert defect[0].sum() < 1 - TOL
    if case == "invariant":
        for i, row in enumerate(cells):
            for mu in row:
                audit.equal(mu, raw[i])
    block_infos, small_infos = [], []
    for a, b in [(0, 1), (2, 1), (0, 2)]:
        # Preserve a column permutation of the input tuple in each arrangement.
        grid = [[flat[next(t for t in range(9) if forms[a][t] == i and forms[b][t] == j)]
                 for j in range(3)] for i in range(3)]
        block = grid_check(grid, audit, raw[0])
        small = cmi_pair_total(flat, forms[a], forms[b])
        audit.nonnegative(small)
        audit.nonnegative(block - small)
        block_infos.append(block)
        small_infos.append(small)
    means = averaged_chain(cells, audit)
    reference_bounds(raw, flat, audit)
    scalar = -2 % p
    audit.equal(qdist(raw[0], raw[1]), qdist(raw[0], scale(raw[1], scalar)))
    mu = raw[0]
    x = np.arange(p)
    f = mu * mu[(1 - x) % p]
    f /= f.sum()
    tv = np.abs(f - scale(f, scalar)).sum() / 2
    gap = md([f, f, scale(f, scalar)]) - md([f, f, f])
    audit.nonnegative(12 * distance(f, f) - md([f, f, scale(f, scalar)]))
    if case == "invariant" and p > 3:
        assert tv > TOL and abs(gap) > TOL
    print(f"p={p:2} {case:9} Pr[defect=0]={defect[0].sum():.12f} "
          f"H(defect|T)={entropy(defect)-entropy(defect.sum(axis=0)):.12f}")
    print("   CMI blocks (PQ,RQ,PR)", np.array(block_infos),
          "  forms", np.array(small_infos))
    print("   averaged chain (input,image,fibre,CMI)", means)
    info, omitted = averaged_grid(cells, raw, audit)
    print(f"   all relative row dilations of full grid: mean CMI={info:.12f} "
          f"mean second CMI={omitted:.12f}")
    print(f"   fixed sum=1 fibre TV vs -2={tv:.12f} weighted D minus D={gap:.12f}")


def main():
    np.set_printoptions(precision=12)
    audit = Audit()
    print("Single-threaded finite sums in nats, absolute tolerance", TOL)
    for p in (3, 5, 7, 11):
        for indices in (ROW, COL, (ROW-COL) % 3):
            assert [WEIGHTS[indices == t].sum() % p for t in range(3)] == [0]*3
        print("p", p, "integer sums for r=-i-j", [int(WEIGHTS[DIAG == t].sum()) for t in range(3)])
        incidence = [((direction == t)*WEIGHTS).ravel()
                     for direction in (ROW, COL, DIAG) for t in range(3)]
        rank = field_rank(incidence, p)
        assert rank == (6 if p == 3 else 7)
        print("   weighted partition matrix rank", rank)
        haar = [np.ones(p)/p] * 9
        defect = linear_law(haar, [((ROW+COL+DIAG)*WEIGHTS).ravel(), WEIGHTS.ravel()])
        h = entropy(defect) - entropy(defect.sum(axis=0))
        audit.equal(h, 0 if p == 3 else math.log(p))
        audit.equal(defect[0].sum(), 1 if p == 3 else 1/p)
        for a, b in [(ROW, COL), (COL, DIAG), (DIAG, ROW)]:
            audit.equal(cmi_pair_total(haar, a.ravel(), b.ravel()), 0.)
        audit.equal(grid_check([haar[:3]]*3, audit, haar[0]), 0.)
        audit.equal(md(haar[:3]), 0.)
        print(f"   Haar H(defect|T)={h:.12f}")
        for case in ("invariant", "arbitrary"):
            run(p, case, audit)
    print(f"PASS max equality error {audit.max_error:.3e}, "
          f"max inequality violation {audit.max_violation:.3e}")


if __name__ == "__main__":
    main()
