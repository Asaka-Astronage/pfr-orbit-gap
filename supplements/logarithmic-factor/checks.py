"""Check objective/derivatives and the two obstruction computations independently."""
import csv
from itertools import product
import numpy as np
from experiment import Problem, entropy, groups

def discrete_entropy(labels, weights):
    _, inv = np.unique(labels, axis=0, return_inverse=True)
    return entropy(np.bincount(inv.ravel(),weights=weights))

def cmi(x,y,z,w):
    def h(*labels):
        return discrete_entropy(np.column_stack(labels),w)
    return h(x,*z)+h(y,*z)-h(*z)-h(x,y,*z)

def objective_check():
    rng=np.random.default_rng(807)
    for p,n in [(5,1),(7,1),(5,2),(127,1)]:
        coords=np.indices((p,)*n).reshape(n,-1)
        size=p**n
        f,j,y=rng.dirichlet(np.ones(size),3)
        for name,s in groups(p):
            def direct(a,b):
                outputs=[]
                for c in s:
                    idx=np.ravel_multi_index((coords[:,:,None]-c*coords[:,None,:])%p,(p,)*n)
                    out=np.bincount(idx.ravel(),weights=(a[:,None]*b).ravel(),minlength=size)
                    outputs.append(entropy(out))
                return np.mean(outputs)-(entropy(a)+entropy(b))/2
            ref=direct(f,j)+.1*(direct(f,y)+direct(j,y))
            pr=Problem(p,n,s,y)
            x=np.sqrt([f,j]).ravel()
            v,g,_=pr.evaluate(x,.1)
            direction=rng.normal(size=x.size)
            direction/=np.linalg.norm(direction)
            step=1e-6
            fd=(pr.evaluate(x+step*direction,.1)[0]-pr.evaluate(x-step*direction,.1)[0])/(2*step)
            assert abs(v-ref)<1e-12 and abs(fd-g@direction)<1e-7
            print('objective/gradient',p,n,name,format(abs(v-ref),'.3g'),format(abs(fd-g@direction),'.3g'))

def fibre_check():
    for p in (5,7):
        a,b,j,k=np.indices((p,)*4).reshape(4,-1) # F1,F2,J1,J2
        u=(a-j)%p
        v=(a+2*b)%p
        t1=(a+b-j-k)%p
        t2=(a+2*b-2*j-4*k)%p
        w=np.ones(p**4)/p**4
        own1=cmi(u,(a+b)%p,[t1],w)
        own2=cmi((a-2*j)%p,v,[t2],w)
        joined=cmi(u,v,[t1,t2],w)
        assert max(abs(own1),abs(own2),abs(joined-np.log(p)))<1e-12
        print('fibre',p,own1,own2,joined)
        for bias in (.1,.03,.01):
            law=np.full(p,(1-bias)/p)
            law[0]+=bias
            w=law[a]*law[b]*law[j]*law[k]
            q=discrete_entropy(u,w)-entropy(law)
            peak=max(cmi((a-c*j)%p,(a+t*b)%p,[(a+t*b-c*(j+t*k))%p],w)
                     for t,c in product(range(1,p),repeat=2))
            print('near Haar',p,bias,q,peak/q)

def growth_check():
    p=5
    m=12
    rates=2.**np.arange(-m,m)
    def g(x):
        z=-(1-1/p)*np.expm1(-x)
        safe=lambda a: np.log(np.maximum(a,1e-300))
        return -(1-z)*safe(1-z)-z*safe(z/(p-1))
    def h(j):
        return g(j*rates).sum()
    q=h(2)-h(1)
    old=q
    for j in range(1,2**m+1):
        d=h(2*j)-h(j)
        assert abs(d-(g(2**m*j)-g(2**-m*j)))<1e-12 and d<=old+1e-12
        old=d
        if j in (2,16,256,4096):
            print('product j, D_j/Q, j*delta_j/Q, gain/Q',j,d/q,j*(h(j)-h(j-1))/q,(h(j)-h(1))/q)
    # Divide all integer multiplicities by the common factor A.
    u=1.1
    for depth in (16,32,64):
        levels=np.arange(-depth,depth)
        times=2.**levels
        weights=u**(-levels)
        def weighted_d(j):
            return weights@(g(2*j*times)-g(j*times))
        initial=weighted_d(1)
        for j in range(2,1000):
            gain=weights@(g(j*times)-g((j-1)*times))
            assert weighted_d(j)-weighted_d(j-1) <= (u-1)*gain+1e-12
        print('weighted depth, D_(2^m)/D_1',depth,weighted_d(2.**depth)/initial)
    for e in (.01,.001):
        r=-np.log1p(-e)
        q=g(2*r)-g(r)
        j=round(1/e)
        print('single spike p, epsilon, Q, j, gain/Q',p,e,q,j,(g(j*r)-g(r))/q)

def summarize():
    for source in [('small.csv','sweep.csv'),('control.csv',)]:
        rows=[]
        for file in source:
            with open(file) as handle:
                rows.extend(csv.DictReader(handle))
        print(source,len(rows),'instances',*[sum(int(row[k]) for row in rows) for k in ('starts','hits','converged')],'starts/hits/converged')
        print('max |value gap|, |q|',max(abs(float(row['search_tau'])-float(row['haar_tau'])) for row in rows),
              max(abs(float(row['search_q'])) for row in rows))
        assert all(int(row['hits'])>0 for row in rows)
        assert all(abs(float(row['search_tau'])-float(row['haar_tau']))<1e-8 and abs(float(row['search_q']))<1e-8 for row in rows)

if __name__=='__main__':
    objective_check()
    fibre_check()
    growth_check()
    summarize()
