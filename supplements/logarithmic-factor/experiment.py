"""Multistart minimization on two full simplices. All scalar labels are revealed."""
import argparse
import csv
import sys
import numpy as np
from scipy.optimize import minimize

def entropy(x):
    return -(x * np.log(np.maximum(x, 1e-300))).sum(axis=-1)

class Problem:
    def __init__(self, p, n, scalars, y):
        self.shape = (p,) * n
        self.size = p ** n
        self.ax = tuple(range(1, n+1))
        coords = np.indices(self.shape).reshape(n, -1)
        self.take = np.array([np.ravel_multi_index((-pow(int(c), -1, p)*coords) % p, self.shape) for c in scalars])
        self.undo = self.take.argsort(axis=1)
        self.y = y
        self.hy = entropy(y)
        self.yhat = self.right(y)
    def fft(self, x):
        return np.fft.fftn(x.reshape((-1,) + self.shape), axes=self.ax)
    def inv(self, x):
        return np.fft.ifftn(x, axes=self.ax).real.reshape(-1,self.size)
    def right(self, j):
        return self.fft(j[self.take])
    def output(self, fhat, jhat, both):
        probs = np.maximum(self.inv(fhat*jhat), 0.)
        value = entropy(probs).mean()
        score = self.fft(-1-np.log(np.maximum(probs,1e-30)))
        left = self.inv(score*jhat.conj()).mean(axis=0)
        if not both:
            return value, left
        right = np.take_along_axis(self.inv(score*fhat.conj()), self.undo, axis=1).mean(axis=0)
        return value, left, right
    def evaluate(self, z, eta):
        x = z.reshape(2,-1)
        norms = (x*x).sum(axis=1,keepdims=True)
        f,j = x*x/norms
        fh = self.fft(f)
        o,g,k = self.output(fh,self.right(j),True)
        a,ga = self.output(fh,self.yhat,False)
        b,gb = self.output(self.fft(j),self.yhat,False)
        hs = entropy(np.stack([f,j])).sum()
        q = o-hs/2
        penalty = a+b-hs/2-self.hy
        grad = np.stack([g+eta*ga,k+eta*gb])+(1+eta)/2*(1+np.log(np.maximum(x*x/norms,1e-30)))
        grad = 2*x/norms*(grad-(grad*x*x/norms).sum(axis=1,keepdims=True))
        return q+eta*penalty, grad.ravel(), q

def uniform(mask):
    mask = np.asarray(mask,dtype=float)
    return mask/mask.sum()

def groups(p):
    powers = {1}
    a = 2 % p
    while a not in powers:
        powers.add(a)
        a = 2*a % p
    yield 'dyadic', sorted(powers)
    if len(powers) < p-1:
        yield 'full', range(1,p)

def run(p,n,rng,writer,control=False):
    coords = np.indices((p,)*n).reshape(n,-1)
    x = coords[0]
    haars = [uniform((coords==0).all(axis=0)),uniform(np.ones(p**n))]
    if n == 2:
        z = coords[1]
        haars += [uniform(x==0)] + [uniform(z==(a*x)%p) for a in range(p)]
    for name, s in groups(p):
        laws = [('interval', uniform(x < max(2,round(np.sqrt(p)))))] if n==1 else [
            ('line-strip',uniform((x<2)&(z==0))),('triangle',uniform(x+z<=1)),
            ('noisy-line',0.85*uniform(z==0)+0.15*uniform(z==(x*x)%p))]
        if n==1 and p in (3,5,7,11,13,17,31,61,127):
            laws += [('orbit-spike',0.65*haars[0]+0.35*uniform(np.isin(x,list(s))))]
        if control:
            v = haars[1] if n == 1 else uniform(coords[1] == 0)
            laws = [('haar-mixture', .6*v+.4*haars[0])]
        for label,y in laws:
            pr = Problem(p,n,s,y)
            for eta in (.1,.05,.02):
                def obj(v):
                    return pr.evaluate(v,eta)[:2]
                hv = [pr.evaluate(np.sqrt([h,h]),eta)[0] for h in haars]
                idx = int(np.argmin(hv))
                h = haars[idx]
                starts = [[y,y],[.92*y+.08*haars[1],.8*y+.2*haars[1]],
                          [rng.dirichlet(np.full(p**n, .45)) for _ in range(2)],
                          [rng.dirichlet(np.ones(p**n)) for _ in range(2)],
                          [.93*haars[0]+.07*haars[1], .85*haars[0]+.15*haars[1]]]
                if n==2:
                    starts.append([.9*h+.1*haars[1],.85*h+.15*haars[1]])
                vals=[]
                for pair in starts:
                    res = minimize(obj,np.sqrt(pair).ravel(),jac=True,method='L-BFGS-B',
                                   options={'maxiter':160,'gtol':1e-8,'ftol':1e-14})
                    v,_,q = pr.evaluate(res.x,eta)
                    vals.append((v,q,res.success))
                best=min(vals)
                writer.writerow([p,n,name,len(s),label,eta,idx,format(hv[idx],'.12g'),
                    format(best[0],'.12g'),format(best[1],'.5g'),
                    sum(abs(v-hv[idx])<1e-8 and abs(q)<1e-8 for v,q,_ in vals),
                    len(vals),sum(ok for _,_,ok in vals)])
                sys.stdout.flush()

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('suite',choices=['small','sweep','control'])
    args=parser.parse_args()
    writer=csv.writer(sys.stdout)
    writer.writerow('p n S order Y eta haar_index haar_tau search_tau search_q hits starts converged'.split())
    rng=np.random.default_rng(703082)
    cases=[(5,1),(7,1),(5,2)] if args.suite=='small' else [
        (p,1) for p in range(3,128,2) if p not in (5,7) and all(p%d for d in range(2,int(np.sqrt(p))+1))]
    if args.suite == 'control':
        cases += [(5,1),(7,1),(5,2)]
    for p,n in cases:
        run(p,n,rng,writer,control=args.suite=="control")
