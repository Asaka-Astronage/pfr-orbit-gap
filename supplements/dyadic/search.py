"""Finite dyadic search. All subgroup minima use the archived RREF enumerator."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"
import sys
from pathlib import Path
import numpy as np
from scipy.special import entr, softmax
from fp import Grp

def ent(x):
    return entr(np.maximum(x,0)).sum(axis=-1)

class Experiment:
    def __init__(self, m, n, base):
        self.m, self.n, self.base = m,n,base
        self.shape = (m,)*n
        if n>1:
            g = Grp(self.shape)
            self.el, self.labels, self.orders = g.el, g.labels, g.orders
        else:
            self.el = np.arange(m)[:,None]
            self.orders = np.array([v for v in range(1,m+1) if m%v==0])
            self.labels = [self.el[:,0]%(m//v) for v in self.orders]
        self.mods = [2**i%m for i in range((m-1).bit_length())]
        self.indices = np.array([self.idx(self.el*pow(c,-1,m)) for c in self.mods])
        self.axes = tuple(range(1,n+1))
        self.line = np.flatnonzero(self.orders==base)
        self.rng = np.random.default_rng(m*100+n)
        self.count = 0

    def idx(self,v):
        return np.ravel_multi_index((v%self.m).T, self.shape)

    def laws(self,x):
        a=x[self.indices].reshape((-1,)+self.shape)
        f=np.fft.fftn(x.reshape(self.shape))
        y=np.fft.ifftn(f*np.conj(np.fft.fftn(a,axes=self.axes)),axes=self.axes)
        return np.maximum(y.real.reshape(len(a),-1),0)

    def scores(self,x,verify=False):
        y=self.laws(x)
        h=ent(x); hy=ent(y)
        D=hy.mean()-h
        if D<1e-9: return np.zeros(2)
        proj=lambda z,l:ent(np.bincount(l,weights=z))
        hx=np.array([proj(x,l) for l in self.labels])
        a=np.log(self.base)-h+hx[self.line]
        qy=np.array([[proj(z,self.labels[i]) for i in self.line] for z in y])
        drop=D-(qy.mean(axis=0)-hx[self.line])
        if verify:
            for j,c in enumerate(self.mods):
                zz=np.bincount(self.idx((self.el[:,None,:]-c*self.el[None,:,:]).reshape(-1,self.n)),weights=np.outer(x,x).ravel(),minlength=len(x))
                assert np.allclose(zz,y[j],atol=1e-13)
            assert min(drop)>-1e-12
            assert np.allclose(drop,a-(np.log(self.base)-hy[:,None]+qy).mean(axis=0))
            for i in self.line:
                assert abs((hx[i]+.5*(np.log(self.base)-h))-.5*hx[i]-(np.log(self.base)-h+hx[i])/2)<1e-12
        cost=hx+(.5*np.log(self.orders)-h/2)
        ratio=np.divide(a,2*drop,out=np.full(len(a),np.inf),where=drop>1e-11)
        ratio[a<1e-11]=0
        return np.array([cost.min()/D,min(h/(2*D),min(ratio))])

    def run(self):
        m,n,rg=self.m,self.n,self.rng
        e=self.el; N=len(e); v=(e+m//2)%m-m//2
        best=[(0,None,None),(0,None,None)]
        family={}
        def test(tag,x,verify=False):
            x=np.asarray(x,dtype=float); x=x/x.sum()
            scores=self.scores(x,verify)
            self.count+=1
            family[tag]=np.maximum(family.get(tag,[0,0]),scores)
            for i in range(2):
                if scores[i]>best[i][0]:
                    best[i]=scores[i],tag,x.copy()
        unif=lambda a:a/a.sum()
        Q=(e**2).sum(axis=1)%m
        for tag,mask in [('sphere',Q==1),('cone',Q==0),('graph',(e[:,-1]-(e[:,:-1]**2).sum(1))%m==0),('punctured product',(e!=m-1).all(1))]:
            if mask.any(): test(tag,mask,True)
        for _ in range(20):
            weights=rg.dirichlet(np.full(n+1,.45))
            flag=sum(w*unif((e[:,i:]==0).all(1)) for i,w in enumerate(weights))
            test('flag',flag)
            if n>1:
                sub=np.flatnonzero(self.orders==m**(n-2))
                w=rg.dirichlet(np.ones(4))
                test('codim2',sum(b*unif(self.labels[i]==0) for b,i in zip(w,rg.choice(sub,4))))
                sel=rg.choice(self.line,rg.integers(1,len(self.line)+1),replace=False)
                test('line union',np.any([self.labels[i]==0 for i in sel],axis=0))
            test('free start',rg.dirichlet(np.full(N,rg.choice([.03,.3,2.]))))
            test('Gaussian',softmax(-.5*((v/np.exp(rg.uniform(-.8,np.log(m)/2,n)))**2).sum(1)))
            test('sparse subset',rg.random(N)<rg.uniform(.05,.8) if N>=100 else np.r_[True,rg.random(N-1)<rg.uniform(.05,.8)])
        if n==1:
            for length in range(2,m,1 if m<150 else 3):
                test('interval',e[:,0]<length)
            for seed in range(1,min(m,20)):
                orbit={seed}; t=seed*2%m
                while t not in orbit:
                    orbit.add(t); t=2*t%m
                test('dyadic orbit',np.isin(e[:,0],list(orbit)))
            for width in np.geomspace(.33,max(2,m/4),75):
                test('Gaussian',softmax(-.5*(v[:,0]/width)**2))
            if self.base!=m:
                test('p-adic layers',.23*unif(e[:,0]==0)+.49*unif(e[:,0]%self.base==0)+.28/N)
        # Unrestricted stochastic hill climbing. All atom logits can vary independently.
        for target in range(2):
            for start in (best[target][2],rg.dirichlet(np.ones(N)),softmax(-.5*(v**2).sum(1))):
                z=np.log(np.maximum(start,1e-9)); z-=z.max()
                score=self.scores(softmax(z))[target]
                for step in range(135):
                    direction=rg.normal(size=N)
                    if step%3==0: direction*=rg.random(N)<.12
                    trial=z+direction*(.04+1.0*(1-step/135)**2)
                    x=softmax(trial)
                    sc=self.scores(x)[target]
                    if sc>score:
                        score,z=sc,trial
                        test('free fit',x)
            self.scores(best[target][2],True)
        print(m,n,'subgroups',len(self.orders),'best',[(round(s,8),tag) for s,tag,_ in best],flush=True)
        print({k:np.round(v,6).tolist() for k,v in family.items()},flush=True)

if __name__=='__main__':
    for m,n,b in [(3,3,3),(3,4,3),(5,3,5),(31,1,31),(127,1,127),(257,1,257),(9,1,3),(25,1,5),(49,1,7)]:
        Experiment(m,n,b).run()
