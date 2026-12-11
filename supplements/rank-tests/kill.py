"""Finite witness search. Uses the round-6 subgroup/FFT/gradient evaluator."""
import os
for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[var] = "1"
import copy
import json
import sys
from pathlib import Path
import numpy as np
from scipy.optimize import minimize, brentq

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "dyadic"))
from fp import Grp, H, sm, parts, parts_grad, eval_dict

def norm(x):
    return x / x.sum()

def evaluate(g, laws):
    k, D, costs = parts(g, *laws)
    A = costs.min()
    eta = k / (A-D) if A-D > 1e-9 and k > 1e-9 else np.inf
    return eta, k, D, A, costs

def calibration():
    archive = json.loads((HERE / "calibration.json").read_text())
    for key, p, target in [("Z/9:c_free:slsqp", 9, .853666),
                            ("Z11xZ11:embed_Z11_gauss0.8025", 11, .685266)]:
        record = next(r for r in archive if r["id"] == key)
        laws = [np.array(record[s]) for s in ("nu1", "nu2", "x1", "x2")]
        if p == 11:
            # Extract the nonconstant axis of the embedded cyclic witness.
            axis = max((0, 1), key=lambda i: H(laws[0].reshape(p,p).sum(axis=i)))
            laws = [a.reshape(p,p).sum(axis=axis) for a in laws]
        eta, *_ = evaluate(Grp((p,)), laws)
        k,D,A,count = eval_dict((p,), *laws)
        direct = k/(A-D)
        print(f"REPLAY Z/{p} fft={eta:.10f} direct={direct:.10f} subgroups={count}")
        assert abs(eta-direct)<1e-10 and abs(eta-target)<2e-6

def tensor(a,n):
    v=a
    for _ in range(n-1):
        v=np.kron(v,a)
    return v

def subview(g, idx):
    h=copy.copy(g)
    for key in ("labels","nq"):
        setattr(h,key,[getattr(g,key)[i] for i in idx])
    h.logH=g.logH[idx]
    h.nsub=len(idx)
    return h

def polish(g, start, observe, rng):
    # Optimize all four logits, including transverse directions at product starts.
    z=np.log(np.maximum(start,1e-12)) + rng.normal(0,0.04,(4,g.N))
    for T in (.012,.0005,.000012):
        laws=[sm(row) for row in z]
        eta,k,D,A,costs= evaluate(g,laws)
        ids=np.unique(np.r_[0,g.nsub-1,np.argsort(costs)[:min(g.nsub,10)]])
        h=subview(g,ids)
        eta=min(eta,1.5)
        def fun(flat):
            q=[sm(row) for row in flat.reshape(4,-1)]
            k,D,A,_,dk,dD,dA=parts_grad(h,*q,T=T)
            penalty=max(0.,.03-k)
            grad=np.array([(1-50*penalty)*a+eta*(b-c) for a,b,c in zip(dk,dD,dA)])
            grad=np.array([x*(v-x@v) for x,v in zip(q,grad)])
            return k+eta*(D-A)+25*penalty**2,grad.ravel()
        r=minimize(fun,z.ravel(),jac=True,method="L-BFGS-B",
                   options={"maxiter":40 if g.N<=150 else 19,"ftol":2e-14,"gtol":1e-10})
        z=r.x.reshape(4,-1)
        observe([sm(row) for row in z])

def search(p,n,cyclic=None):
    g=Grp((p,)*n)
    assert g.nsub==({1:3 if p==9 else 2,2:p+3,3:2*(p*p+p+1)+2}[n])
    rng=np.random.default_rng(314159+100*p+n)
    el=(g.el+p//2)%p-p//2
    u=np.full(g.N,1/g.N)
    pt=np.zeros(g.N); pt[0]=1
    records={}
    def keep(tag,laws):
        eta,k,D,A,_=evaluate(g,laws)
        old=records.get(tag)
        if old is None or eta<old[0]:
            records[tag]=(eta,k,D,A,np.array(laws))
    keep("point-uniform",[pt,u,pt,u])
    if cyclic is not None:
        keep("tensor-lift",[tensor(x,n) for x in cyclic])
    def radial(width):
        return sm(-np.sum(el**2,axis=1)/(2*width**2))
    width=brentq(lambda s:H(radial(s))-.5*np.log(g.N),.07,p)
    g0=radial(width)
    keep("balanced-Gauss",[g0]*4)
    for family in ("rotated","product","subgroup","random"):
        for j in range(55):
            if family in ("rotated","product"):
                Q=np.linalg.qr(rng.normal(size=(n,n)))[0] if family=="rotated" else np.eye(n)
                widths=width*np.exp(rng.normal(0,.55,n))
                def draw():
                    x=(el-rng.uniform(-.4,.4,n))@Q
                    return sm(-.5*np.sum((x/(widths*np.exp(rng.normal(0,.15,n))))**2,axis=1))
            elif family=="subgroup":
                ids=np.arange(1,g.nsub-1) if g.nsub>2 else np.arange(g.nsub)
                a,b=rng.choice(ids,2)
                ha=norm((g.labels[a]==0).astype(float))
                hb=norm((g.labels[b]==rng.integers(g.nq[b])).astype(float))
                blur=radial(width*np.exp(rng.normal(0,.55)))
                def draw():
                    return rng.dirichlet([.6,.6,.6,.3])@np.array([ha,hb,blur,u])
            else:
                base=rng.standard_normal(g.N)*rng.uniform(.4,4)
                def draw():
                    return sm(base+rng.normal(0,.3,g.N))
            x,y=draw(),draw()
            if j%3==0: laws=[x]*4
            elif j%3==1: laws=[x,y,x,y]
            else: laws=[x,y,draw(),draw()]
            keep(family,laws)
    for fam in list(records):
        if fam=="point-uniform": continue
        polish(g, records[fam][4], lambda q:keep(fam+"-fit",q),rng)
    for tag,(eta,k,D,A,_) in records.items():
        print(f"ARM {p:2d}^{n} {tag:19s} eta={eta:.10f} k={k:.9g} D={D:.9g} A={A:.9g}")
    tag=min(records,key=lambda t:records[t][0])
    eta,k,D,A,laws=records[tag]
    # Evaluate the PFR lower bound for the actual test pair at every arm finalist.
    def ratio(q):
        _,k,_,A,_=evaluate(g,[q[2],q[3],q[2],q[3]])
        return A/k if k>1e-9 else 0.
    C=max(ratio(r[4]) for r in records.values())
    print(f"BEST {p:2d}^{n} subgroups={g.nsub} eta={eta:.10f} eta_logp={eta*np.log(p):.8f} C_witness={C:.8f} arm={tag}",flush=True)
    return laws

if __name__=="__main__":
    print("natural logs; deterministic seed=314159+100*p+n; 55 starts/family; OMP_NUM_THREADS="+os.environ["OMP_NUM_THREADS"])
    calibration()
    saved={}
    for p in (9,11,5,7,13,17):
        cyclic=search(p,1)
        saved[f"p{p}n1"]=cyclic
        if p==9: continue
        for n in (2,3):
            saved[f"p{p}n{n}"]=search(p,n,cyclic)
    np.savez_compressed("witnesses.npz",**saved)
