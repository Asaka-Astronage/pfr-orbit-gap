"""Adversarial epigraph search for the line-or-stop constant (all probabilities free)."""
import os
for var in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS"):
    os.environ[var]="1"
import numpy as np
from scipy.optimize import minimize
from jumps import Grp,H,sm,examples,subgroup_info,quotient_price

def attack(p,n):
    g=Grp((p,)*n)
    rng=np.random.default_rng(1874+100*p+n)
    ids=np.flatnonzero(g.orders==p)
    labs=[np.arange(g.N),*[g.labels[i] for i in ids]]
    qent=subgroup_info(g)
    def score(x):
        diff=np.maximum(np.fft.ifftn(abs(np.fft.fftn(x.reshape(g.shape)))**2).real.ravel(),0)
        k=H(diff)-H(x)
        if k<1e-7: return 0.
        return quotient_price(g,H(x),k,qent(x),qent(diff))
    all_laws=sorted(((score(x),tag,x) for tag,x in examples(g,rng)),key=lambda a:-a[0])
    starts=all_laws[:7]+[all_laws[j] for j in rng.integers(0,len(all_laws),9)]
    best=starts[0]
    for v,tag,x in starts:
        def constraints(params,jac):
            z,t=params[:-1],params[-1]
            x=sm(z); f=np.fft.fftn(x.reshape(g.shape))
            y=np.maximum(np.fft.ifftn(abs(f)**2).real.ravel(),0)
            def jets(a):
                h=[]; grad=[]
                for lab in labs:
                    masses=np.bincount(lab,weights=a)
                    h.append(H(masses))
                    if jac: grad.append(-1-np.log(np.maximum(1e-280,masses))[lab])
                return np.array(h),np.array(grad)
            hx,dx=jets(x); hy,dy=jets(y)
            k=hy-hx
            cost=.5*np.r_[hx[0],np.log(p)-hx[0]+hx[1:]]
            drop=np.log(p)*np.r_[k[0],k[0]-k[1:]]
            if not jac: return np.r_[cost-t*drop,k[0]-1e-6]
            # At the symmetric difference law all coset-entropy gradients are even.
            axes=tuple(range(1,n+1))
            dy=2*np.fft.ifftn(np.fft.fftn(dy.reshape((-1,)+g.shape),axes=axes)*f,axes=axes).real.reshape(dx.shape)
            dk=dy-dx
            dcost=.5*np.vstack((dx[0],dx[1:]-dx[0]))
            ddrop=np.log(p)*np.vstack((dk[0],dk[0]-dk[1:]))
            grad=np.vstack((dcost-t*ddrop,dk[0]))
            grad=x*(grad-(grad@x)[:,None])
            return np.column_stack((grad,np.r_[-drop,0.]))
        z=np.log(np.maximum(x,1e-10)); z-=z.max()
        params=np.r_[z,min(v,3.)]
        r=minimize(lambda w:-w[-1],params,method="SLSQP",jac=lambda w:np.r_[np.zeros(g.N),-1.],
                   bounds=[(-28.,12.)]*g.N+[(0.,6.)],constraints={"type":"ineq","fun":lambda w:constraints(w,False),"jac":lambda w:constraints(w,True)},
                   options={"maxiter":120,"ftol":1e-11})
        out=sm(r.x[:-1]); achieved=score(out)
        if achieved>best[0]: best=achieved,tag,out
    v,tag,x=best
    print(f"ATTACK {p}^{n} raw={starts[0][0]:.9f} optimized={v:.9f} start={tag} starts={len(starts)}",flush=True)
    if v>1.000001: print("LAW",p,n,x.tolist(),flush=True)
if __name__=="__main__":
    for p,n in ((3,2),(5,2),(7,2),(11,1),(23,1)): attack(p,n)
