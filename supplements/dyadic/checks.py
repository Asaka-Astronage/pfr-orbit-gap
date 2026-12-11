"""Cross-check analytic estimates by exact counts or independent finite convolutions."""
import os
for key in ('OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
from scipy.special import entr,softmax
from scipy.optimize import minimize
from math import log
from search import Experiment,ent

def direct(x,p,n):
    e=np.indices((p,)*n).reshape(n,-1).T
    mods=[pow(2,j,p) for j in range((p-1).bit_length())]
    idx=lambda a:np.ravel_multi_index((a%p).T,(p,)*n)
    y=[]
    for c in mods:
        f=np.fft.fftn(x.reshape((p,)*n))
        f2=np.fft.fftn(x[idx(e*pow(c,-1,p))].reshape((p,)*n))
        y.append(np.maximum(np.fft.ifftn(f*f2.conj()).real.ravel(),0))
    return np.array(y)

def varieties():
    for p,n in [(3,i) for i in range(3,10)]+[(5,3),(5,5),(5,6)]:
        e=np.indices((p,)*n).reshape(n,-1).T
        Q=(e**2).sum(1)
        row=[]
        for fam,mask,pivot in [('graph',((Q-e[:,-1]**2-e[:,-1])%p)==0,n-1),('sphere',Q%p==1,0)]:
            x=mask/mask.sum(); y=direct(x,p,n)
            h=ent(x); d=ent(y).mean()-h
            def price(a): return log(p)-ent(a)+ent(a.reshape((p,)*n).sum(axis=pivot).ravel())
            ax=price(x); ay=np.mean([price(z) for z in y])
            deficit=n*log(p)-ent(y)
            f=np.fft.fftn(x.reshape((p,)*n)).ravel(); f[0]=0
            chi=len(x)*(y*y).sum(axis=1)-1
            assert max(chi)<=(abs(f)**2).max()*(len(x)/mask.sum()-1)+1e-10
            assert max(deficit)<=np.log1p(max(chi))+1e-10
            if fam=='graph':
                assert abs(ent(y[0])-h-(1-p**(1-n))*log(p))<1e-10
                qlaw=np.bincount(((e[:,:-1]**2).sum(axis=1)%p),minlength=p)/len(e)
                for j,z in enumerate(y):
                    if pow(2,j,p)!=1: assert abs(ent(z)-h-ent(qlaw))<1e-10
                assert abs(ax-log(p))<1e-10 and abs(d-ax+ay)<1e-10
                assert max(chi)<=(p-1)*p**(1-n)+1e-10
            else:
                assert ax>=log(p/2)-1e-10
                assert abs(mask.sum()-p**(n-1))<=(p-1)*p**(n/2-1)
            row.append((fam,round(h/(2*d),7),round(ax/(2*(ax-ay)),7)))
        print('variety stop, specified line',p,n,row)
def intervals():
    worst=0.; tests=0
    for p in [3,5,7,11,17,31,67,127,257,521]:
        g=Experiment(p,1,p)
        for m in range(2,p):
            x=(np.arange(p)<m)/m; y=g.laws(x)
            h=log(m); v=min(h,log(p/m))
            gains=ent(y)-h; D=gains.mean()
            for c,z in zip(g.mods,y):
                bound=(1+2*c*m/p)*(1+m/c)
                assert z.max()*m*m<=bound+1e-9
                assert ent(z)-h>=min(log(c),log(p/c),v)-log(6)-1e-10
            assert D>=v/2-log(12)-1e-10 and v/2<=75*D
            if 3*m<=2*p: assert gains[0]>=log(8/7)-1e-10
            else: assert D>=5*v/8-1e-10
            worst=max(worst,v/(2*D));tests+=1
    print('intervals',tests,'max global',worst)
def flags():
    rng=np.random.default_rng(233)
    for p,n in [(3,4),(5,3)]:
        g=Experiment(p,n,p); E=g.el
        layers=np.array([(E[:,i:]==0).all(1)/p**i for i in range(n+1)])
        label=g.idx(np.column_stack((np.zeros(len(E),dtype=int),E[:,1:])))
        price=lambda x:log(p)-ent(x)+ent(np.bincount(label,weights=x))
        for _ in range(120):
            theta=10**rng.uniform(-6,0)
            w=np.r_[1-theta,theta*rng.dirichlet(np.ones(n))]
            x=w@layers; y=g.laws(x); d=ent(y).mean()-ent(x)
            F=w.cumsum(); analytic=np.diff(np.r_[0,F*F])@layers
            assert np.allclose(y,analytic)
            assert price(analytic)<=(1-theta)*price(x)+1e-10
            assert theta>=1/32 or d>=.2*ent(x)-1e-10
            assert g.scores(x)[1]<=16+1e-9
        for _ in range(50):
            x=rng.dirichlet(np.ones(len(E))); y=g.laws(x); d=ent(y)-ent(x)
            assert d[1]<=3*d[0]+1e-11 and d.mean()<=(1/len(y)+1.5*(len(y)-1))*d[0]+1e-11
        print('flag + dilation identities',p,n,'passed')
def minimizer_trials():
    rg=np.random.default_rng(786)
    for p,n in [(3,2),(31,1)]:
        g=Experiment(p,n,p); N=len(g.el)
        for eta in (.25,1.,2.):
            gaps=[]
            for nu in [softmax(-(((g.el+p//2)%p-p//2)**2).sum(axis=1)/2),rg.dirichlet(np.full(N,.18))]:
                h0=ent(nu)
                costs=np.array([ent(np.bincount(l,weights=nu)) for l in g.labels])+(np.log(g.orders)-h0)/2
                haar=eta*costs.min()
                freq=np.fft.fftn(nu.reshape(g.shape))
                def tau(z):
                    x=softmax(z); h=ent(x)
                    y=np.fft.ifftn(freq*np.fft.fftn(x.reshape(g.shape)).conj()).real.ravel()
                    return ent(g.laws(x)).mean()-h+eta*(ent(y)-(h+h0)/2)
                best=haar
                for x in [nu,rg.dirichlet(np.ones(N))]:
                    sol=minimize(tau,np.log(np.maximum(x,1e-20)),method='L-BFGS-B',options={'maxiter':44})
                    best=min(best,sol.fun)
                gaps.append(haar-best)
            print('tau feasible improvement over best Haar',p,n,eta,gaps)
if __name__=='__main__':
    flags(); intervals(); varieties(); minimizer_trials()

def products():
    p=3
    x=np.array([0,.5,.5]); y=np.array([.5,.25,.25])
    def info(z,k):
        shifted=[]
        for t in range(p):
            row=np.array([1.])
            for _ in range(k): row=np.kron(row,np.roll(z,t))
            shifted.append(row)
        return ent(np.mean(shifted,axis=0))-k*ent(z)
    threshold=info(y,1)/info(x,1)
    for k in range(1,10):
        a,b=info(x,k),info(y,k)
        print('punctured F3 line support',k,'aX,aY,price',a,b,a/(2*(a-b)))
        assert b/a>=threshold-1e-12
        if b>threshold*log(3):
            break
    else: raise ArithmeticError('missing monotonicity certificate')
if __name__=='__main__':products()

def more_identities():
    from fractions import Fraction as F
    from itertools import product
    # Rigorous entropy enclosures from the atanh series, after dyadic range reduction.
    def reduced(a):
        z=(a-1)/(a+1)
        lo=sum(2*z**(2*j+1)/(2*j+1) for j in range(24))
        return lo,lo+2*z**49/(49*(1-z*z))
    def log_bounds(a):
        k=0
        while a<1: a*=2;k-=1
        while a>2: a/=2;k+=1
        u,v=reduced(a);l,h=reduced(F(2))
        return u+min(k*l,k*h),v+max(k*l,k*h)
    def hb(masses):
        both=[log_bounds(1/a) if a else (0,0) for a in masses]
        return tuple(sum(v[i]*a for v,a in zip(both,masses)) for i in (0,1))
    def ib(z,k):
        points=list(product(range(3),repeat=k))
        from math import prod
        mass=[sum(prod(z[(i-t)%3] for i in pt) for t in range(3))/3 for pt in points]
        a,b=hb(mass); l,h=hb(z)
        return a-k*h,b-k*l
    x=[F(0),F(1,2),F(1,2)]; y=[F(1,2),F(1,4),F(1,4)]
    r=ib(y,1)[1]/ib(x,1)[0]
    assert ib(y,2)[0]>r*ib(x,2)[1]
    assert ib(y,3)[0]>r*log_bounds(F(3))[1]
    print('punctured F3 exact rational log enclosures passed')
    rg=np.random.default_rng(718)
    for p,n in [(3,3),(5,3)]:
        g=Experiment(p,n,p)
        g1=Experiment(p,1,p)
        for _ in range(5):
            factors=[rg.dirichlet(np.ones(p)) for _ in range(n)]
            x=np.kron(np.kron(factors[0],factors[1]),factors[2])
            D=ent(g.laws(x)).mean()-ent(x)
            assert abs(g.scores(x)[0]*D-sum(min(ent(v),log(p)-ent(v))/2 for v in factors))<1e-10
            assert abs(D-sum(ent(g1.laws(v)).mean()-ent(v) for v in factors))<1e-10
        x=rg.dirichlet(np.ones(len(g.el))); hx=ent(x)
        sub_h=np.array([ent(np.bincount(l,weights=x)) for l in g.labels])
        for i in g.line:
            line=g.labels[i]==0
            for j,m in enumerate(g.orders):
                if (g.labels[j][line]==0).all():
                    big=sub_h[j]+(log(m)-hx)/2
                    small=sub_h[j]+(log(m/p)-sub_h[i])/2
                    assert abs(big-small-(log(p)-hx+sub_h[i])/2)<1e-12
    print('tensor minima and nested subgroup lift checks passed')
    p=5;n=1;g=Experiment(p,1,p);x=rg.dirichlet(np.ones(p))
    # Direct Shannon CMI on the four independent cells.
    for c in g.mods:
        s=np.array([sum(x[i]*x[(u-i)*pow(c,-1,p)%p] for i in range(p)) for u in range(p)])
        post=np.array([[x[i]*x[(u-i)*pow(c,-1,p)%p]/s[u] for i in range(p)] for u in range(p)])
        for a in g.mods:
            joint=np.zeros((p,p,p,p))
            for i,j,k,l in product(range(p),repeat=4):
                u=(i+c*j)%p;v=(k+c*l)%p
                joint[(i-a*k)%p,(u-a*v)%p,u,v]+=x[i]*x[j]*x[k]*x[l]
            H=lambda w:ent(w.ravel())
            cmi=H(joint.sum(axis=(2,3)))+H(joint.sum(axis=0))-H(joint.sum(axis=(0,2,3)))-H(joint)
            gain=lambda w:H(g.laws(w)[g.mods.index(a)])-H(w)
            cross=0
            for u,v in product(range(p),repeat=2):
                yy=np.bincount(((np.arange(p)[:,None]-a*np.arange(p))%p).ravel(),weights=np.outer(post[u],post[v]).ravel())
                cross+=s[u]*s[v]*(H(yy)-(H(post[u])+H(post[v]))/2)
            assert abs(2*gain(x)-gain(s)-cross-cmi)<1e-11
    print('four-cell CMI identity verified from full joint law')
if __name__=='__main__': more_identities()

def sparse_examples():
    for p,n in [(3,4),(5,3),(7,3)]:
        g=Experiment(p,n,p); e=g.el
        cut=n//2
        a=(e[:,cut:]==0).all(1); b=(e[:,:cut]==0).all(1)
        for w in (.03,.3,.5,.79,.99):
            x=w*a/a.sum()+(1-w)*b/b.sum()
            assert g.scores(x)[1]<=1/(2*max(w,1-w))+1e-10
        x=((e!=0).sum(axis=1)<=1);x=x/x.sum();y=g.laws(x)
        rho=n*(n-1)*(p-1)**2/(1+n*(p-1))**2
        assert ent(y).min()>=rho*log(n*(n-1)*(p-1)**2/2)-1e-10
        print('complementary mixture and independent-axis cone',p,n,'axis stop',ent(x)/(2*(ent(y).mean()-ent(x))))
if __name__=='__main__':sparse_examples()
