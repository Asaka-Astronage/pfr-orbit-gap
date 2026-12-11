"""Exact rational certificates, finite-field linear algebra and direct support checks."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import os
os.environ["OMP_NUM_THREADS"]="1"
import numpy as np

def bounds(k):
    p=3; d=3**k; q=d*d; T=3
    dim=comb(d+2,2); n=2*k*T*dim
    C=1/(1-F(q-1,2*q**(T*d)))
    eps=C*C*(F(1+2*d,q)+F((p-1)*comb(q,2),q**T))
    stop=F(d,4)
    line=1/(2*eps)
    full=F(T*(d+1),2)/(T*d*(1-C/q)-3)
    return n,stop,line,full

def rank(rows,q):
    a=np.array(rows,dtype=int)%q
    k=0
    for i in range(a.shape[1]):
        ix=np.flatnonzero(a[k:,i])
        if not len(ix): continue
        j=k+ix[0]; a[[k,j]]=a[[j,k]]
        a[k]=(a[k]*pow(int(a[k,i]),-1,q))%q
        f=a[:,i].copy(); f[k]=0
        a=(a-f[:,None]*a[k])%q
        k+=1
    return k

def finite(q,d):
    terms=[(i,t-i) for t in range(d+1) for i in range(t+1)]
    base=[(i,j) for i,j in terms if i+j<d]
    def multiples(t):
        mat=np.zeros((len(base),len(terms)),dtype=int)
        for row,(i,j) in enumerate(base):
            for key,val in [((i,j+1),1),((i+1,j),-t),((i,j),-t*t)]:
                mat[row,terms.index(key)]=val
        return mat
    pairs=list(combinations(range(q),2))
    points=[(((-s-t)%q),(-s*t)%q) for s,t in pairs]
    assert len(set(points))==len(points)
    evals=np.array([[pow(x,i,q)*pow(y,j,q)%q for i,j in terms] for x,y in points])
    Vs=[multiples(t) for t in range(q)]
    for (s,t),ev in zip(pairs,evals):
        A=np.vstack((Vs[s],Vs[t]))
        assert rank(A,q)==len(terms)-1 and not np.any(A@ev%q)
    for a,b in combinations(evals,2): assert rank([a,b],q)==2
    rg=np.random.default_rng(q+d)
    if q**len(terms)<10000:
        coefs=np.array(list(product(range(q),repeat=len(terms)))[1:])
    else:
        coefs=rg.integers(0,q,(1500,len(terms)))
        coefs=coefs[np.any(coefs!=0,axis=1)]
    hits=((coefs@evals.T)%q==0).sum(axis=1)
    assert 2*max(hits)<=2*d*q
    print('geometry',q,d,'tested directions',len(coefs),'max pair incidence',max(hits),'/',len(pairs))
    if q!=3 or d!=1: return
    pts=np.array(list(product(range(q),repeat=len(terms))))
    S=set()
    for A in Vs:
        for z in product(range(q),repeat=len(A)):
            S.add(tuple(np.array(z)@A%q))
    Y={tuple((np.array(x)-y)%q) for x in S for y in S}
    for x in Y: assert (evals@x%q==0).any()
    print('enumerated ambient, union, difference',len(pts),len(S),len(Y))

if __name__=='__main__':
    for k in (2,3,4,5,6):
        n,s,l,g=bounds(k)
        print('k,n,stop>=,line>=,global<=',k,n,*['%.9f'%float(x) for x in (s,l,g)])
        if k==4: assert min(s,l)>19 and g<F(52,100)
    for q,d in [(3,1),(3,2),(5,2),(7,3),(11,2)]: finite(q,d)

def extension_incidence():
    # Field construction checks the degree-nine incidence example in F_81 itself.
    q=81; d=9
    digits=np.array([[(i//3**j)%3 for j in range(4)] for i in range(q)])
    powers=3**np.arange(4)
    plus=((digits[:,None,:]+digits[None,:,:])%3)@powers
    neg=((-digits)%3)@powers
    times=np.zeros((q,q),int)
    for i,j in product(range(q),repeat=2):
        poly=np.convolve(digits[i],digits[j])
        for k in range(6,3,-1):
            poly[k-4]-=2*poly[k]; poly[k-3]-=poly[k]
        times[i,j]=(poly[:4]%3)@powers
    assert (times[1:,1:]!=0).all()  # quotient by t^4+t+2 is a field
    pair=np.array(list(combinations(range(q),2)))
    s,t=pair.T
    x=neg[plus[s,t]]; y=neg[times[s,t]]
    assert len(set(zip(x,y)))==comb(q,2)
    b=np.ones(len(x),int)
    for i in range(d):
        linear=plus[y,neg[plus[times[i,x],times[i,i]]]]
        b=times[b,linear]
    hit=(b==0).sum()
    assert hit==comb(q,2)-comb(q-d,2)
    print('F81 degree-nine polynomial hits',hit,'of',len(pair),'off-diagonal hidden points')
if __name__=='__main__': extension_incidence()

def small_joint():
    q=3
    # P_1^2 over F_3: enumerate all 729 outputs and 364 distinct prime lines.
    pts=np.array(list(product(range(q),repeat=6)))
    lines=[np.array([-t*t,-t,1])%q for t in range(q)]
    labs=[np.array([np.r_[a*v,b*v]%q for a,b in product(range(q),repeat=2)]) for v in lines]
    key=lambda a: np.ravel_multi_index((a%q).T,(q,)*6)
    ids=[key(v) for v in labs]
    w=sum(np.bincount(i,minlength=len(pts)) for i in ids)
    x=(w>0)/(w>0).sum(); mix=w/w.sum()
    T=2; d=1
    C=1/(1-(q-1)/(2*q**(T*d)))
    assert (x<=C*mix+1e-15).all()
    y=np.zeros(len(pts))
    for i in np.flatnonzero(x): y[key(pts[i]-pts)]+=x[i]*x
    S=y>0
    vals=[]
    h=lambda z: -np.sum(z[z>0]*np.log(z[z>0]))
    for v in pts[1:]:
        pivot=np.flatnonzero(v)[0]
        if v[pivot]!=1: continue
        bad=np.any([S[key(pts+j*v)] for j in (1,2)],axis=0)
        pi=key(pts-pts[:,pivot,None]*v)
        b=y@bad; fy=h(y)-h(np.bincount(pi,weights=y))
        fx=h(x)-h(np.bincount(pi,weights=x))
        assert fx<=fy+1e-12 and fy<=b*np.log(q)+1e-12
        vals.append(b)
    assert len(vals)==364
    print('full finite law: support sizes, lines, bad-probability range',sum(x>0),sum(S),len(vals),min(vals),max(vals))
if __name__=='__main__':small_joint()
