"""Check the quadratic-graph obstruction to the fiberwise Fourier sufficient test."""
import os
for var in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS"):
    os.environ[var]="1"
import numpy as np
from math import log
from kill import H,norm

def test(p,r,d):
    # For r=2 only p=3 is used, with i^2=-1 in F9.
    q=p**r; n=r*(d+1); shape=(p,)*n
    E=np.indices(shape).reshape(n,-1).T
    z=E[:,:d*r].reshape(-1,d,r)
    y=E[:,d*r:]
    if r==1:
        Q=np.sum(z*z,axis=1)%p
    else:
        assert (p,r)==(3,2)
        a,b=z[:,:,0],z[:,:,1]
        Q=np.column_stack(((a*a-b*b).sum(axis=1),(2*a*b).sum(axis=1)))%p
    x=norm(np.all(Q==y,axis=1).astype(float))
    dif=np.maximum(np.fft.ifftn(abs(np.fft.fftn(x.reshape(shape)))**2).real.ravel(),0)
    k=H(dif)-H(x)
    assert abs(k-(1-q**(-d))*log(q))<1e-10
    least=np.inf; actual=np.inf; bounderr=-np.inf; touched=0; best_fraction=0; phase_best=np.inf
    for v in E:
        nonzero=np.flatnonzero(v)
        if not len(nonzero) or v[nonzero[0]]!=1: continue
        pivot=nonzero[0]
        origins=E[E[:,pivot]==0]
        pts=(origins[:,None,:]+np.arange(p)[None,:,None]*v)%p
        idx=np.ravel_multi_index(pts.transpose(2,0,1),shape)
        fibers=x[idx]; w=fibers.sum(axis=1); positive=w>0
        probs=fibers[positive]/w[positive,None]
        single=(probs>0).sum(axis=1)==1
        fraction=1-w[positive][single].sum()
        if nonzero[0]>=d*r: assert abs(fraction)<1e-10
        assert fraction<=(p-1)/q+1e-10
        best_fraction=max(best_fraction,fraction)
        power=w[positive]@(abs(np.fft.fft(probs,axis=1)[:,1:])**2)
        B=np.log1p(power@power)
        a=log(p)-H(x)+H(w)
        b=log(p)-H(dif)+H(dif[idx].sum(axis=1))
        dy=dif[idx]; wy=dy.sum(axis=1); pos=wy>0
        phase=wy[pos]@np.log(p*np.sum((dy[pos]/wy[pos,None])**2,axis=1))
        if a-phase>1e-12: phase_best=min(phase_best,.5*a/((a-phase)*log(p)))
        bounderr=max(bounderr,b-B,b-phase)
        if a-B>1e-12: least=min(least,.5*a/((a-B)*log(p)))
        if a-b>1e-12: actual=min(actual,.5*a/((a-b)*log(p)))
        if nonzero[0]>=d*r:
            assert abs(.5*a/(a-b)-.5/(1-q**(-d)))<1e-9
        touched+=1
    assert bounderr<1e-10
    print(f"GRAPH p={p} q={q} d={d} lines={touched} k={k:.9f} stop={H(x)/(2*k*log(p)):.8f} best_actual={actual:.8f} best_FFT_certificate={least:.8f} phase_certificate={phase_best:.8f} max_multihit_mass={best_fraction:.8f}")
if __name__=="__main__":
    for p,r,d in ((3,1,1),(5,1,1),(7,1,1),(3,2,1),(3,2,2),(3,1,5)):
        test(p,r,d)
