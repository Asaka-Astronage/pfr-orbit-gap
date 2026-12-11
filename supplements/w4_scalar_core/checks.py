"""Finite entropy checks for Wave 4. All entropies in nats."""
import os
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"

from itertools import combinations, product
from math import log
import numpy as np


def entropy(x):
    x = np.asarray(x)
    x = x[x > 1e-15]
    return -float(x @ np.log(x))


def subgroups(n, p):
    # Enumerate RREF bases of quotient linear forms.
    for r in range(n + 1):
        for pivots in combinations(range(n), r):
            base = np.zeros((r, n), dtype=int)
            for i, j in enumerate(pivots):
                base[i, j] = 1
            free = [(i,j) for i,j0 in enumerate(pivots) for j in range(j0+1,n) if j not in pivots]
            for entries in product(range(p), repeat=len(free)):
                for pos, value in zip(free, entries):
                    base[pos] = value
                yield base


def score(mu, p, n, coordinate=False):
    h = entropy(mu)
    ft = np.fft.fftn(mu.reshape((p,)*n))
    out = np.fft.ifftn(abs(ft)**2).real.ravel()
    assert abs(out.sum()-1) < 1e-9 and out.min() > -1e-12
    k = entropy(out)-h
    pts = np.indices((p,)*n).reshape(n,-1).T
    choices = (np.eye(n,dtype=int)[list(ids)] for r in range(n+1) for ids in combinations(range(n),r)) if coordinate else subgroups(n,p)
    b = float("inf")
    for mat in choices:
        labels = (pts @ mat.T % p) @ (p**np.arange(len(mat)))
        cost = entropy(np.bincount(labels,weights=mu)) + ((n-len(mat))*log(p)-h)/2
        b = min(b,cost)
    return b,k


def cone(points, p):
    points = np.asarray(points,dtype=int)
    n = points.shape[1]
    mu = np.zeros(p**n)
    for c in range(1,p):
        labels = (c*points%p) @ (p**np.arange(n-1,-1,-1))
        mu += np.bincount(labels,minlength=len(mu))
    return mu/mu.sum()


def print_score(name,mu,p,n,coordinate=False):
    b,k = score(mu,p,n,coordinate)
    print(f"{name:30s} p={p:3d} n={n} b={b:.8f} k={k:.8f} b/k={b/k:.8f}")


def run_boxes():
    for p,sizes in [(11,(2,4,8)),(17,(3,5,13)),(31,(3,7,21))]:
        # Independent negations about zero are symmetries for centered odd sides.
        sizes=tuple(s if s%2 else s+1 for s in sizes)
        pts=list(product(*(range(-(s//2),s//2+1) for s in sizes)))
        print_score("centered multiscale "+str(sizes),cone(pts,p),p,3,True)
    p=13
    pts=list(product(range(2),range(4),range(9)))
    print_score("uncentered (2,4,9)",cone(pts,p),p,3)
    # A no-carry digit sphere; also test a sparse set with mixed supports.
    for p in (11,19):
        sphere=[(1,x+4*y,y+4*z) for x,y,z in product(range(3),repeat=3) if x*x+y*y+z*z==5]
        sparse=[(1,0,0),(1,1,3),(0,1,1),(0,2,4),(3,0,1),(2,1,0),(4,3,2)]
        for name,pts in [("digit-sphere lift",sphere),("sparse projective set",sparse)]:
            print_score(name,cone(pts,p),p,3)



def mixture(p,n,components):
    mu=np.zeros(p**n)
    for weight,basis in components:
        b=np.asarray(basis,dtype=int).reshape(-1,n)
        coeff=np.asarray(list(product(range(p),repeat=len(b))),dtype=int).reshape(p**len(b),len(b))
        labels=(coeff @ b % p) @ (p**np.arange(n-1,-1,-1))
        mu+=weight*np.bincount(labels,minlength=len(mu))/len(labels)
    assert np.isclose(mu.sum(),1)
    return mu


def run_mixtures():
    from scipy.special import gammaln
    from scipy.stats import binom,hypergeom
    from scipy.optimize import brentq
    print("process nice",os.getpriority(os.PRIO_PROCESS,0))
    for p in (2,3,5,257,1000003):
        def h(q):
            a=q*(1-1/p)
            return -a*np.log(a/(p-1))-(1-a)*np.log1p(-a)
        q=brentq(lambda q:h(q)-log(p)/2,1e-12,1)
        print(f"point/Haar p={p} Haar weight={q:.10f} ratio={log(p)/4/(h(2*q-q*q)-h(q)):.8f}")
    for p in (5,11):
        e=np.eye(3,dtype=int)
        for name,comp in [
                ("EKR planes",[(1/3,[e[i],e[(i+1)%3]]) for i in range(3)]),
                ("weighted rooted tree",[(.17,[e[0]]),(.38,[e[0],e[1]]),(.28,[e[0],e[2]]),(.17,[e[0],e[1]+e[2]])]),
                ("noncoordinate varying ranks",[(.15,[]),(.38,[e[0]+e[1]]),(.42,[e[0],e[2]]),(.05,e)]),
                ("partial spread",[(1/4,[[1,t,t*t%p]]) for t in range(4)])]:
            print_score(name,mixture(p,3,comp),p,3)
    for n,r,p in ((32,8,101),(64,32,1009),(256,128,65537),(256,24,65537)):
        j=np.arange(n+1)
        sizes=gammaln(n+1)-gammaln(j+1)-gammaln(n-j+1)+j*log(p-1)
        def orbit_entropy(w):
            return entropy(w)+w@sizes
        inp=binom.pmf(j,r,1-1/p)
        out=np.zeros(n+1)
        for a in range(max(0,2*r-n),r+1):
            out+=hypergeom.pmf(a,n,r,r)*binom.pmf(j,2*r-a,1-1/p)
        assert np.isclose(sum(out),1)
        h=orbit_entropy(inp)
        k=orbit_entropy(out)-h
        print(f"all coordinate planes n={n} r={r} p={p} b/k={min(h,n*log(p)-h)/(2*k):.8f}")
    for p,d in ((5,3),(31,9),(1009,31),(65537,127)):
        bound=3*(d+1)/(2*(3*d*(1-1/p)-1))
        print(f"ideal mixture p={p} d={d} n={3*(d+1)*(d+2)//2} ratio in [0.5,{bound:.7f}]")


def tau_check():
    p=5
    z=np.arange(p)
    ref=np.array([.41,.13,.18,.22,.06])
    A=np.array([.5,.125,.125,.125,.125])
    B=np.array([.30,.06,.18,.32,.14])
    def dist(x,y,c):
        s=np.bincount(((z[:,None]-c*z)%p).ravel(),weights=np.outer(x,y).ravel(),minlength=p)
        return entropy(s)-(entropy(x)+entropy(y))/2
    def avg(x,y):
        return np.mean([dist(x,y,c) for c in range(1,p)])
    def fibers(x,t):
        joint=x[:,None]*x[((z[None,:]-z[:,None])*pow(t,-1,p))%p]
        w=joint.sum(axis=0)
        return w,(joint/w).T
    h_ab=avg(A,B)
    information=[]
    reference_change=[]
    a1,a2,b1,b2=np.indices((p,)*4).reshape(4,-1)
    prob=A[a1]*A[a2]*B[b1]*B[b2]
    for t in range(1,p):
        sa,fa=fibers(A,t)
        sb,fb=fibers(B,t)
        conditional=sum(sa[i]*sb[j]*avg(fa[i],fb[j]) for i,j in product(z,repeat=2))
        loss=2*h_ab-avg(sa,sb)-conditional
        # Compute I(V;Sa,Sb|D) by independent joint enumeration.
        s=(a1+t*a2)%p
        u=(b1+t*b2)%p
        def joint_h(*coords):
            code=sum(p**i*v for i,v in enumerate(coords))
            return entropy(np.bincount(code,weights=prob))
        checks=[]
        for c in range(1,p):
            v=(a1-c*b1)%p
            d=(s-c*u)%p
            checks.append(joint_h(v,d)+joint_h(s,u)-joint_h(d)-joint_h(v,s,u))
        assert abs(loss-np.mean(checks))<1e-12 and loss>=-1e-12
        change=0
        for x,sx,fx in [(A,sa,fa),(B,sb,fb)]:
            change+=avg(ref,sx)+sum(sx[i]*avg(ref,fx[i]) for i in z)-2*avg(ref,x)
        bound=entropy(sa)+entropy(sb)-entropy(A)-entropy(B)
        assert change<=bound+1e-12
        information.append(loss)
        reference_change.append(change)
    print(f"tau arbitrary pair q={h_ab:.8f} mean defect={np.mean(information):.8f} mean reference increment={np.mean(reference_change):.8f} bound={avg(A,A)+avg(B,B):.8f}")
    eta=.25
    print(f"eta=.25 mean sum of two competitor tau values minus 2 input tau={eta*np.mean(reference_change)-np.mean(information):.8f}")



def extra_checks():
    # Conditional entropy for any product of equal-size sets in a coordinate
    # is bounded by the support and averaged collision calculations.
    for p,n in ((1009,64),(65537,256),(1000003,1024)):
        L=np.array([max(1,int(p**((j+.5)/n))) for j in range(n)])
        u=np.minimum(L,p/L)
        m=sum(np.log(u))
        err=sum(np.log1p((u-1)**2/(p-1)))
        print(f"shared-scale n={n} p={p} M={m:.4f} collision error={err:.4f} b/k in [0.5,{(.5*m+log(p-1))/(m-err-log(p-1)):.7f}]")
    for p in (7,11):
        pts=np.indices((p,p,p)).reshape(3,-1).T
        A=(pts==0).any(axis=1)
        mu=A.astype(float)/sum(A)
        ft=np.fft.fftn(mu.reshape((p,)*3)).ravel()
        direct=(p*((pts @ pts.T % p==0)@mu)-1)/(p-1)
        assert np.max(abs(ft-direct))<1e-12
        print(f"cone Fourier p={p} density={np.mean(A):.6f} maximum coefficient error={np.max(abs(ft-direct)):.2g}")
    for p in (5,7):
        count=0
        for mask in range(1,2**(p+1)):
            dirs=[(1,t) for t in range(p)]+[(0,1)]
            A={(0,0)}|{(c*x%p,c*y%p) for i,(x,y) in enumerate(dirs) if mask>>i&1 for c in range(1,p)}
            B={((a+c)%p,(b+d)%p) for a,b in A for c,d in A}
            if (len(B)/len(A))**4<p:
                count+=1
                assert len(B)==(p if mask.bit_count()==1 else p*p)
        print(f"pivot p={p} checked {2**(p+1)-1} nonempty direction families, {count} satisfy strict hypothesis")



def nilpotent_check():
    for p in (3,5):
        # Traceless matrix in eight independent coordinates, tested using
        # the two remaining characteristic polynomial coefficients.
        a,b,c,d,e,f,g,h=np.indices((p,)*8,dtype=np.int32)
        i=-a-e
        minor=a*e+a*i+e*i-b*d-c*g-f*h
        det=a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
        support=(minor%p==0)&(det%p==0)
        size=int(support.sum())
        mu=support.astype(float)/size
        out=np.fft.ifftn(abs(np.fft.fftn(mu))**2).real
        k=entropy(out.ravel())-log(size)
        assert size==p**6 and k>0
        print(f"uniform nilpotent 3x3 p={p} size={size} k={k:.8f} ratio in [0.5,{(8*log(p)-log(size))/(2*k):.8f}]")


def grassmann_check():
    # Plücker coordinates for Gr(3,6) over F_3. Test individual secants
    # without allocating an array of size 3^20.
    p=3
    rng=np.random.default_rng(401)
    rows=list(combinations(range(6),3))
    def plucker(mat):
        # All determinants have integral magnitude < 100 at p=3.
        return np.rint(np.linalg.det(mat[np.array(rows)])).astype(int)%p
    def rank_mod(mat):
        a=mat.copy()%p
        rank=0
        for col in range(a.shape[1]):
            pivots=np.flatnonzero(a[rank:,col])
            if not len(pivots):
                continue
            pivot=rank+pivots[0]
            a[[rank,pivot]]=a[[pivot,rank]]
            row=a[rank]*pow(int(a[rank,col]),-1,p)%p
            a=(a-a[:,col,None]*row)%p
            a[rank]=row
            rank+=1
            if rank==len(a):
                break
        return rank
    vectors=np.array(list(product(range(p),repeat=6)),dtype=int)
    passed=0
    for _ in range(24):
        uv=rng.integers(p,size=(6,6))
        if rank_mod(uv)!=6:
            continue
        u,v=uv[:,:3],uv[:,3:]
        w=(plucker(u)-plucker(v))%p
        # A 2-vector is simple or zero precisely when its alternating matrix
        # has rank at most 2. Compare with the union of two annihilators.
        for lam in vectors:
            skew=np.zeros((6,6),dtype=int)
            for value,(a,b,c) in zip(w,rows):
                skew[b,c]+=lam[a]*value
                skew[a,c]-=lam[b]*value
                skew[a,b]+=lam[c]*value
            simple=rank_mod(skew-skew.T)<=2
            assert simple==(np.all(lam@u%p==0) or np.all(lam@v%p==0))
        passed+=1
        if passed==2:
            break
    assert passed==2
    print(f"Grassmann Gr(3,6) p=3: verified contraction locus on {passed} disjoint secants, {len(vectors)} functionals per secant")


if __name__ == "__main__":
    run_boxes()
    run_mixtures()
    tau_check()
    extra_checks()
    nilpotent_check()
    grassmann_check()
