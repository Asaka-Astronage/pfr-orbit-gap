"""Differential evolution for curved, correlated laws. Two objectives, all subgroups for reported records."""
import os
for var in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS"):
    os.environ[var]="1"
import numpy as np
from scipy.optimize import differential_evolution
from kill import Grp,H,sm,evaluate,subview

def run(p,n,incumbent):
    g=Grp((p,)*n)
    coords=(g.el+p//2)%p-p//2
    labels=g.labels
    coord_ids=[i for i,lab in enumerate(labels) if any(np.array_equal(lab==0,g.el[:,j]==0) for j in range(n))]
    h=subview(g,np.unique([0,g.nsub-1,*coord_ids]))
    line=np.all(g.el[:,1:]==0,axis=1).astype(float)/p
    base=evaluate(g,incumbent)[0]
    best_eta=(base,None); best_C=(0,None)
    def model(par):
        widths=np.exp(par[:n])*np.sqrt(p/(2*np.pi*np.e))
        cross,curve,mix,ref_scale,asym=par[n:]
        v=coords.astype(float)
        # A continuous interpolation of quadratic graph tubes, wrapped in the last coordinate.
        v[:,-1]=(v[:,-1]-cross*v[:,0]-curve*v[:,0]**2+p/2)%p-p/2
        if n==3:
            v[:,1]=(v[:,1]-.5*cross*v[:,0]+curve*v[:,-1]+p/2)%p-p/2
        energy=-.5*np.sum((v/widths)**2,axis=1)
        return [(1-mix)*sm(energy/scale**2)+mix*line for scale in
                (ref_scale,ref_scale*np.exp(asym),1,np.exp(asym))]
    def objectives(group,laws):
        eta,k,_,_,_=evaluate(group,laws)
        # Reuse A when the references equal the test pair.
        _,_,_,cost,_=evaluate(group,[laws[2],laws[3],laws[2],laws[3]])
        return eta,cost/k if k>1e-8 else 0
    bounds=[(-1.5,1.7)]*n+[(-2.,2.),(-.8,.8),(0.,.85),(.55,1.7),(-.4,.4)]
    for target in ("eta","C"):
        calls=0; full=0
        def loss(v):
            nonlocal calls,full,best_eta,best_C
            calls+=1
            laws=model(v)
            eta,C=objectives(h,laws)
            if eta<best_eta[0]-1e-11 or C>best_C[0]+1e-11:
                full+=1
                eta,C=objectives(g,laws)
                if eta<best_eta[0]: best_eta=(eta,v.copy())
                if C>best_C[0]: best_C=(C,v.copy())
            return min(eta,8) if target=="eta" else -C
        guess=np.r_[np.zeros(n+3),1.,0.]
        differential_evolution(loss,bounds,popsize=6,maxiter=20,polish=False,
                               tol=1e-7,seed=1701+p*100+n+(target=="C"),x0=guess)
        print(f"DE {p}^{n} target={target} proposals={calls} full={full} best_eta={best_eta[0]:.10f} best_DE_C={best_C[0]:.8f}",flush=True)
    if best_eta[1] is not None:
        print("ETA_PARAMS",p,n,best_eta[1].tolist())
    print("C_PARAMS",p,n,best_C[1].tolist())
if __name__=="__main__":
    with np.load("witnesses.npz") as ws:
        for p in (5,7,11,13,17):
            for n in (2,3): run(p,n,ws[f"p{p}n{n}"])
