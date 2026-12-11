"""Test dyadic walks, a collision-entropy bridge, and a quotient induction."""
import os
for var in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS"):
    os.environ[var]="1"
import numpy as np
from scipy.special import xlogy
from kill import Grp, H, norm, sm
from math import ceil, log2

def entropy(x):
    return -xlogy(x,x).sum(axis=-1)

def examples(g,rng):
    p,n=g.shape[0],g.r
    N=g.N
    c=(g.el+p//2)%p-p//2
    pt=np.zeros(N); pt[0]=1
    un=np.ones(N)/N
    for e in (1e-7,1e-5,.001,.02,.1,.25,.49,.7,.95):
        yield f"lazy({e:g})",(1-e)*pt+e*un
        yield f"symmetric-step({e:g})",(1-e)*pt+e*.5*(np.roll(pt,1)+np.roll(pt,-1))
    for sig in np.geomspace(.22,p*.65,20):
        yield f"gauss({sig:.5f})",sm(-np.sum(c*c,axis=1)/(2*sig**2))
    for i in range(140):
        Q=np.linalg.qr(rng.normal(size=(n,n)))[0]
        widths=np.exp(rng.uniform(np.log(.23),np.log(.55*p),n))
        yield f"tilted{i}",sm(-.5*np.sum(((c-rng.uniform(-.5,.5,n))@Q/widths)**2,axis=1))
        ids=np.arange(1,g.nsub-1) if n>1 else np.arange(g.nsub)
        a,b=rng.choice(ids,2)
        ha=norm((g.labels[a]==rng.integers(g.nq[a])).astype(float))
        hb=norm((g.labels[b]==rng.integers(g.nq[b])).astype(float))
        yield f"mix{i}",rng.dirichlet([.4,.4,.4,.4])@np.array([ha,hb,pt,un])
        yield f"random{i}",sm(rng.normal(size=N)*rng.uniform(.2,4))
    if n==2:
        y,x=g.el.T
        for a in (0,1,2):
            graph=norm((y==(x*x+a*x)%p).astype(float))
            for e in (.01,.1,.4,.8):
                yield f"graph({a},{e})",(1-e)*graph+e*un

def subgroup_info(g):
    # Group quotient masses are formed in a single bincount by offsetting labels.
    offsets=np.r_[0,np.cumsum(g.nq)]
    labels=(np.array(g.labels)+offsets[:-1,None]).ravel()
    def entropies(x):
        masses=np.bincount(labels,np.tile(x,g.nsub),minlength=offsets[-1])
        return -np.add.reduceat(xlogy(masses,masses),offsets[:-1])
    return entropies

def spectral_cost(g,F,costs):
    active=g.el[np.abs(F.ravel())>=.5]
    mask=np.all((g.el@active.T)%g.shape[0]==0,axis=1)
    return next(cost for cost,lab in zip(costs,g.labels) if np.array_equal(mask,lab==0))

def quotient_price(g,xh,k,hq,dq):
    # Numerators are in nats. Non-positive numerical drop cannot fund positive cost.
    p=g.shape[0]
    lines=g.orders==p
    price=.5*np.maximum(0,np.log(p)-xh+hq[lines])
    drop=k-(dq[lines]-hq[lines])
    step=np.divide(price,drop,out=np.full_like(price,np.inf),where=drop>1e-13)
    step[price<2e-13]=0
    return min(xh/(2*k),step.min())/np.log(p)

def run(p,n):
    g=Grp((p,)*n)
    quotient=subgroup_info(g)
    depth=ceil(log2(p)); T=2**depth
    stats={}
    count=0
    rng=np.random.default_rng(817+100*p+n)
    for tag,x in examples(g,rng):
        x=norm(x); F=np.fft.fftn(x.reshape(g.shape))
        def inverse(f):
            return norm(np.maximum(np.fft.ifftn(f).real.ravel(),0))
        diff=inverse(np.abs(F)**2)
        hx=H(x); k=H(diff)-hx
        if k<1e-10: continue
        count+=1
        conv=inverse(F**T)
        hq=quotient(x); dq=quotient(diff)
        costs=hq+.5*(g.logH-hx)
        c2=np.log((x@x)/(diff@diff))
        assert c2>0
        folded=quotient(conv)+.5*(g.logH-H(conv))
        metrics={"walk-growth":(H(conv)-hx)/(depth*k),
                 "walk-residual":folded.min()/k,
                 "collision-bridge":costs.min()/(np.log(p)*c2),
                 "fourier-half":spectral_cost(g,F,costs)/(np.log(p)*k),
                 "line-or-stop":quotient_price(g,hx,k,hq,dq)}
        for key,value in metrics.items():
            if key not in stats or value>stats[key][0]:
                stats[key]=(value,tag)
        if tag=="lazy(1e-07)":
            dp=H(inverse(F**p))-hx
            # Nonzero scalar maps permute this specific law (p is prime).
            weighted=H(inverse(F**(p-1)))-hx
            print(f"RARE {p}^{n} H={hx:.12g} k={k:.12g} growth={H(conv)-hx:.12g} depth*k={depth*k:.12g} d_best={costs.min():.12g} logp*K2={np.log(p)*c2:.12g} Dp/k={dp/k:.8f} weighted/k={weighted/k:.8f}")
    print(f"GROUP {p}^{n} seed={817+100*p+n} tested={count} depth={depth}")
    for key,(v,tag) in stats.items():
        print(f"MAX {p}^{n} {key:17s} {v:.9f} {tag}")
    return stats

if __name__=="__main__":
    print("ratios above 1 violate the stated unit-constant tests; natural logs; OMP_NUM_THREADS="+os.environ["OMP_NUM_THREADS"])
    for p,n in ((3,2),(5,2),(7,2),(11,1),(23,1)):
        run(p,n)
