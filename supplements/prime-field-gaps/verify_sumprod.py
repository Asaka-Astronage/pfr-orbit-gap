"""Rebuild exact gap and extremal tables. Run with the project Python, no dependencies."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, isqrt, lcm, log, pi, prod, sin
from pathlib import Path
import csv

ROOT = Path(__file__).resolve().parent


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def cyclic(g, m):
    h = {1}
    x = g % m
    while x != 1:
        h.add(x)
        x = x * g % m
    return h


def norm(x, m):
    return min(x % m, (-x) % m)


def write_table(name, rows):
    with (ROOT / name).open('w', newline='') as out:
        writer = csv.DictWriter(out, fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)


@cache
def cyclotomic(n):
    # Exact division of X^n-1 by the earlier monic cyclotomic factors.
    v = [-1] + [0] * (n - 1) + [1]
    for d in divisors(n)[:-1]:
        w = cyclotomic(d)
        q = [0] * (len(v) - len(w) + 1)
        for j in reversed(range(len(q))):
            q[j] = v[j + len(w) - 1]
            for i, c in enumerate(w):
                v[j + i] -= c * q[j]
        assert not any(v)
        v = q
    return tuple(v)


@cache
def basis_bound(t):
    w = cyclotomic(t)
    v = [1] + [0] * (len(w) - 2)
    largest = 0
    for _ in range(t):
        largest = max(largest, sum(map(abs, v)))
        c = v[-1]
        v = [a - c * b for a, b in zip([0] + v[:-1], w[:-1])]
    return len(v), largest


def gap_tables():
    rows, by_order = [], defaultdict(list)
    for p in filter(prime, range(2, 501)):
        ds = divisors(p - 1)
        root = next(g for g in range(1, p) if len(cyclic(g, p)) == p - 1)
        heights = {h: min(b + norm(h*b, p) for b in range(1, p//2 + 1))
                   for h in range(2, p - 1)}
        widths = {}
        for t in ds:
            g = pow(root, (p - 1)//t, p)
            h = cyclic(g, p)
            assert h == {x for x in range(1, p) if pow(x, t, p) == 1}
            remaining, cosets = set(range(1, p)), {}
            while remaining:
                a = min(remaining)
                orbit = {a*x % p for x in h}
                cosets[a] = max(norm(x, p) for x in orbit)
                remaining -= orbit
            R = min(cosets.values())
            reps = [a for a, v in cosets.items() if v == R]
            cap_reps = list(cosets) if 6*R >= p else reps
            # Independent threshold test by checking each scalar, including the losing ones.
            assert sum(all(norm(a*x, p) <= R for x in h) for a in range(1, p)) == t*len(reps)
            assert all(any(norm(a*x, p) >= R for x in h) for a in range(1, p))
            assert R >= (t if t % 2 else t//2) and R <= p//2
            if t <= 2:
                assert R == 1
            if t == p-1:
                assert R == p//2
            if 2 in h:
                assert 3*R >= p
            if any(x in heights for x in h):
                assert min(heights[x] for x in h if x in heights)*R >= p
            if t*t >= 4*(p-t):
                assert 6*R >= p
            rank, L = basis_bound(t)
            for s in range(1, rank+1):
                assert s**s * R**(2*s) >= p**(2*s-2)
            odd_primes = [q for q in divisors(t) if q % 2 and prime(q)]
            exponent = lcm(rank, *(2*q-2 for q in odd_primes))
            assert R**exponent <= (p**(exponent-exponent//rank)
                                   *prod(q**(exponent//(2*q-2)) for q in odd_primes))
            boxes = next(i for i in range(2, p+1) if i**rank > p-1) - 1
            assert R*boxes <= L*p
            for divisor in divisors(t)[:-1]:
                assert widths[divisor] <= R
            if t % 2 == 0 and t//2 % 2:
                assert widths[t//2] == R
            widths[t] = R
            if 3**t < p:
                assert len({(a+b)%p for a in h for b in h}) == (t*(t+1)//2 if t%2 else t*t//2+1)
            if t in (3,6):
                assert R == min(a+b for a in range(1,isqrt(p)+1) for b in range(1,a+1)
                                if a*a+a*b+b*b == p)
            if t == 4:
                assert R == min(max(x, isqrt(p-x*x)) for x in range(1, isqrt(p)+1)
                                if x*x+isqrt(p-x*x)**2 == p)
            row = dict(p=p,t=t,generator=g,R=R,angle=str(Fraction(R,p)),eta_one=int(6*R>=p),
                       eta_exact='1' if 6*R>=p else f'2*sin(pi*{R}/{p})',
                       delta_display=f'{2*sin(pi*R/p):.9f}',raw_cosets=' '.join(map(str,reps)),
                       capped_cosets=' '.join(map(str,cap_reps)))
            rows.append(row)
            by_order[t].append((Fraction(R,p),p))
    write_table('eta_all.csv', rows)
    extrema = []
    for t, data in sorted(by_order.items()):
        best = min(a for a, p in data)
        extrema.append(dict(t=t,number_of_primes=len(data),min_angle=str(best),
                            raw_primes=' '.join(str(p) for a,p in data if a==best),
                            capped_primes=' '.join(str(p) for a,p in data if a==best or 6*best>=1)))
    write_table('eta_by_order.csv', extrema)
    prime_extrema = []
    for p in sorted({r['p'] for r in rows}):
        for min_t in (1,2,3):
            eligible = [r for r in rows if r['p']==p and r['t']>=min_t]
            if eligible:
                best = min(r['R'] for r in eligible)
                prime_extrema.append(dict(p=p,min_t=min_t,R=best,
                    raw_orders=' '.join(str(r['t']) for r in eligible if r['R']==best),
                    capped_orders=' '.join(str(r['t']) for r in eligible if r['R']==best or 6*best>=p)))
    write_table('eta_by_prime.csv',prime_extrema)
    print('prime scan:',len({r['p'] for r in rows}),'primes,',len(rows),'groups,',len(extrema),
          'orders,',sum(r['eta_one'] for r in rows),'capped at one')
    print('largest order below cap:', max(r['t'] for r in rows if not r['eta_one']))
    print('sample minima:',[(e['t'],e['min_angle']) for e in extrema if e['t'] in (1,2,3,4,5,6,7,8,9,10,11,12,16,20,24,30)])


def entropy(v):
    n = sum(v)
    return log(n) - sum(x*log(x) for x in v if x)/n


def diff_counts(w, c):
    m = len(w)
    out = [0]*m
    for x,u in enumerate(w):
        for y,v in enumerate(w):
            out[(x-c*y)%m] += u*v
    return out


def cyclic_groups(m):
    units = {x for x in range(m) if gcd(x,m)==1}
    groups, queue = {frozenset([1])}, [frozenset([1])]
    while queue:
        h = queue.pop()
        for x in units-h:
            v = frozenset(a*b % m for a in h for b in cyclic(x,m))
            if v not in groups:
                groups.add(v)
                queue.append(v)
    return groups


def composite_checks():
    total = 0
    for m in range(2, 61):
        for s in cyclic_groups(m):
            raw = min(Fraction(max(norm(a*c,m) for c in s),m) for a in range(1,m))
            reduced = min(Fraction(max(norm(a*c,d) for c in s),d)
                          for d in divisors(m)[1:] for a in range(1,d) if gcd(a,d)==1)
            assert raw == reduced
            for a in s-{1}:
                assert raw*(a+1)>=1
            if len(s)==sum(gcd(a,m)==1 for a in range(m)):
                assert 6*raw>=1
            m2 = m & -m
            if any((x-3)%m2==0 and (x-2)%(m//m2)==0 for x in s):
                assert 12*raw>=1
            total += 1
    print('composite divisor/CRT/scalar checks:',total,'unit subgroups, moduli 2..60')


def small_laws():
    count = 0
    for p in (2,3,5,7):
        for w in product(range(3),repeat=p):
            if not any(w):
                continue
            h = entropy(w)
            growth = [entropy(diff_counts(w,c))-h for c in range(p)]
            k = growth[1]
            for a in range(1,p):
                for b in range(p):
                    assert growth[(a+b)%p] <= 2*growth[a]+growth[b]+3*k+1e-11
            q = sum(growth[1:])/(p-1)
            assert max(growth[1:]) <= 2*q+1e-11
            assert min(h,log(p)-h) <= 49*q+5*log(2)+1e-11
            count += 1
    print('ternary-weight prime-field laws:',count,'(entropy tolerance 1e-11)')


def collisions():
    total = 0
    for m in (2,3,4,5,7,8,9,11,13,16):
        units = [x for x in range(m) if gcd(x,m)==1]
        # Exhaust through m=11, then deterministic spaced masks and edge cases.
        masks = range(1,1<<m) if m<=11 else sorted({1,(1<<m)-1,*range(1,1<<m,127)})
        for mask in masks:
            A = [x for x in range(m) if mask>>x&1]
            n = len(A)
            hist = Counter((x-y)%m for x in A for y in A)
            by_size = Counter()
            for x,v in hist.items():
                by_size[m//gcd(x,m)] += v
            P = sum(Fraction(v*v,sum(gcd(x,d)==1 for x in range(d)))
                    for d,v in by_size.items())
            counts = [Counter((x-c*y)%m for x in A for y in A) for c in units]
            assert P == Fraction(sum(sum(v*v for v in z.values()) for z in counts),len(units))
            if prime(m):
                assert P == n*n+Fraction((n*n-n)**2,m-1)
                u = min(n,Fraction(m,n))
                assert n**3/P >= (1+u)/2
            # Exact version with collision threshold (no floating point).
            B = Fraction(4*n**4,P)
            size = max(d for d in divisors(m) if d<=B)
            slices = Counter(x%(m//size) for x in A)
            assert max(slices.values())*2*n**2 >= P
            assert len(slices)*max(slices.values()) <= len(hist)
            q = sum(entropy(z.values())-log(n) for z in counts)/len(counts)
            assert q >= log(n**3/float(P))-1e-11
            total += 1
    print('uniform-set collision, ideal and cover checks:',total)


def matrix_checks():
    for p in (2,3,5):
        vectors = list(product(range(p),repeat=2))
        sl = [(a,b,c,d) for a,b,c,d in product(range(p),repeat=4) if (a*d-b*c)%p==1]
        for x,y in vectors[1:]:
            image = Counter(((a*x+b*y)%p,(c*x+d*y)%p) for a,b,c,d in sl)
            assert len(image)==p*p-1 and len(set(image.values()))==1
            for u,v in vectors:
                if (u*x+v*y)%p:
                    assert max(norm(u*i+v*j,p) for i,j in image)==p//2
    print('matrix action: all nonzero orbits/eligible pairings of SL2 at p=2,3,5')


def beyond_scan():
    for t, expected_p, expected_R in ((5,661,104),(7,4733,771),(9,7741,1228)):
        for p in range(t+1,expected_p+1,t):
            if not prime(p):
                continue
            for base in range(2,p):
                group = cyclic(pow(base,(p-1)//t,p),p)
                if len(group)==t:
                    break
            # 1 is in the group, so a below-cap witness has a signed
            # representative in this interval. Negation preserves width.
            widths = [(max(norm(a*h,p) for h in group),a) for a in range(1,(p-1)//6+1)]
            if widths and 6*min(widths)[0]<p:
                width, a = min(widths)
                assert (p,width)==(expected_p,expected_R)
                print('first subcap at order',t,':',width,'/',p,'with multiplier',a)
                break
        else:
            raise AssertionError('missing beyond-scan witness')


def invariant_sets():
    total = 0
    for p in (3,5,7,11,13,17,19):
        for group in cyclic_groups(p):
            if len(group)<2:
                continue
            remaining = set(range(1,p))
            orbits = [{0}]
            while remaining:
                orbit = {min(remaining)*h%p for h in group}
                orbits.append(orbit)
                remaining -= orbit
            for mask in range(1,1<<len(orbits)):
                A = set().union(*(o for i,o in enumerate(orbits) if mask>>i&1))
                n = len(A)
                kplus = len({(x+y)%p for x in A for y in A})
                kminus = len({(x-y)%p for x in A for y in A})
                assert n*kminus<=kplus**2
                if 0 not in A:
                    prodsize = len({x*y%p for x in A for y in A})
                    assert prodsize*len(group)<=n*n
                    overlap = [len(A & {r*y%p for y in A}) for r in range(1,p)]
                    assert sum(v for v in overlap if 2*v*prodsize**2>=n**3)*2 >= n*n
                    for r,v in enumerate(overlap,1):
                        assert len({(x-r*y)%p for x in A for y in A})*v<=kplus**2
                total += 1
    print('all nontrivial invariant unions through p=19:',total,'set/group pairs')


def extension_checks():
    total = 0
    for p in (3,5,7):
        v = next(x for x in range(2,p) if pow(x,(p-1)//2,p)==p-1)
        field = list(product(range(p),repeat=2))
        def mul(x,y):
            a,b = x
            c,d = y
            return ((a*c+v*b*d)%p,(a*d+b*c)%p)
        def powers(g):
            orbit = {(1,0)}
            x = g
            while x!=(1,0):
                orbit.add(x)
                x = mul(x,g)
            return orbit
        groups = {frozenset(powers(g)) for g in field[1:]}
        for group in groups:
            direct = min(max(norm(u*i+w*j,p) for i,j in (mul(z,h) for h in group))
                         for u,w in field for z in field if (u*z[0]+w*z[1])%p)
            trace = min(max(norm(2*mul(b,h)[0],p) for h in group)
                        for b in field if b[0])
            assert direct == trace
            if len(group)==p*p-1:
                assert direct==p//2
            total += 1
    for m in (4,8,9):
        p = 3 if m==9 else 2
        matrices = [(a,b,c,d) for a,b,c,d in product(range(m),repeat=4) if (a*d-b*c)%p]
        for power in divisors(m)[1:]:
            u = m//power
            image = {(a*u%m,c*u%m) for a,b,c,d in matrices}
            assert image == {(x,y) for x,y in product(range(m),repeat=2) if gcd(gcd(x,y),m)==u}
            assert 2*len(image)>=power**2
    for r in range(1,15):
        m = 2**r
        assert m//2 <= 2*len(cyclic(3,m))
    print('quadratic extensions:', total,'subgroup trace checks; GL2 shells mod 4,8,9; tripling mod 2^r through r=14')


def additional_checks():
    # Check non-chain cutoff and restricted units using exact collision thresholds.
    tested = 0
    for m in (6,8,9,10,12,15,18,24,30):
        ds = divisors(m)
        units = [a for a in range(m) if gcd(a,m)==1]
        for group in cyclic_groups(m):
            index = len(units)//len(group)
            for mask in (1,7,21,63,(1<<m)-1,(1<<m)//3):
                A = [x for x in range(m) if mask>>x&1]
                n = len(A)
                col = Fraction(sum(sum(v*v for v in Counter((x-h*y)%m for x in A for y in A).values())
                                   for h in group),len(group)*n**4)
                cutoff = Fraction(2*index*m,len(units))/col
                valid = [d for d in ds if d<=cutoff]
                maximal = [d for d in valid if not any(e%d==0 and e!=d for e in valid)]
                mass = max(max(Counter(x%(m//d) for x in A).values()) for d in maximal)
                assert 2*len(maximal)*mass >= col*n*n
                tested += 1
    for p in (3,5,7,11):
        # The sign flip and swap cannot both preserve any projective line.
        for x,y in [(0,1),*((1,i) for i in range(p))]:
            assert (2*x*y)%p or (x*x-y*y)%p
        assert max(norm(a,p) for a in (0,1,-1)) == 1
        m = p*p
        group = cyclic(1+p,m)
        assert min(max(norm(a*h,m) for h in group) for a in range(1,m))==p
    p = 31
    A = cyclic(5,p)
    w = [int(x in A) for x in range(p)]
    assert len(A)==3 and len({(a+b)%p for a in A for b in A})==6
    assert entropy(diff_counts(w,1))-log(3)>log(2)
    for n in (3,5,8):
        A = [2**i for i in range(n)]
        assert len({a*b for a in A for b in A})==2*n-1
        for c in A:
            hist = Counter(x-c*y for x in A for y in A)
            assert all(v==1 for x,v in hist.items() if x) and hist[0]<=n
            assert entropy(hist.values())-log(n) >= (1-1/n)*log(n)-1e-11
    print('restricted-unit and composite cutoff checks:',tested,'plus sign and product examples')


if __name__=='__main__':
    gap_tables()
    composite_checks()
    small_laws()
    collisions()
    matrix_checks()
    additional_checks()
    extension_checks()
    invariant_sets()
    beyond_scan()
    print('PASS')
