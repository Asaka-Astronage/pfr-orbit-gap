"""Two-copy conditioning, cyclotomic arrays, and concrete Bohr sets."""
import os
os.environ['OMP_NUM_THREADS']='1'
import itertools
import numpy as np
from decimal import Decimal as R, getcontext
from scipy.special import entr
from certificate import rank

getcontext().prec=100
def entropy(v): return -sum(a*a.ln() for a in v if a)
def conv(x,y,c):
    p=len(x); z=[R(0)]*p
    for i,j in itertools.product(range(p),repeat=2): z[(i-c*j)%p]+=x[i]*y[j]
    return z
def budget(x):
    p=len(x)
    return sum(entropy(conv(x,x,2**j))-entropy(x) for j in range((p-1).bit_length()))/(p-1).bit_length()
def split(x,c):
    p=len(x); s=conv(x,x,-c); iv=pow(c,-1,p)
    post=[[x[i]*x[(t-i)*iv%p]/s[t] for i in range(p)] for t in range(p)]
    diagonal=sum(w*budget(row) for w,row in zip(s,post))
    cross=R(0)
    for u,v in itertools.product(range(p),repeat=2):
        avg=sum(entropy(conv(post[u],post[v],2**j)) for j in range((p-1).bit_length()))/(p-1).bit_length()
        cross+=s[u]*s[v]*(avg-(entropy(post[u])+entropy(post[v]))/2)
    remainder=2*budget(x)-budget(s)-cross
    assert remainder>-R('1e-60')
    return budget(s),diagonal,cross,remainder

def conditioning():
    p=5
    for exponent in (4,12,30):
        e=R(10)**-exponent
        rare=[1-e+e/p]+[e/p]*(p-1)
        k=budget(rare)
        # f=(1,-1,0,0,0) gives D_uniform = t^2/p + O(t^3).
        t=(p*k).sqrt()
        near=[(1+t)/p,(1-t)/p]+[R(1)/p]*(p-2)
        den=k+budget(near)
        for c in (1,2,4):
            r=split(rare,c); h=split(near,c)
            print('two-copy',exponent,c,'sum, diagonal, cross, CMI / D',
                  *['%.9f'%float((a+b)/den) for a,b in zip(r,h)])
def cyclic(p,q):
    z=next(t for t in range(2,p) if pow(t,q,p)==1 and all(pow(t,k,p)!=1 for k in range(1,q)))
    roots=np.array([pow(z,i,p) for i in range(q)])
    rows=[]
    for i,j in itertools.product(range(q),repeat=2):
        r=np.zeros(3*q,dtype=int)
        r[i]=r[q+j]=r[2*q+(i-j)%q]=1
        rows.append(r)
        assert (roots[i]-roots[j]-roots[j]*(roots[(i-j)%q]-1))%p==0
    assert 3*q-rank(rows,p)==2
    ordinary=np.ones(q*q,dtype=int)
    A=np.repeat(roots,q)
    diagonal=np.array([[(roots[j] if (i-j)%q==h else 0) for i,j in itertools.product(range(q),repeat=2)] for h in range(q)])
    assert rank([ordinary,A],p)==2 and np.array_equal((roots@diagonal)%p,A)
    if p==73: assert all(pow(2,i,p)!=z for i in range(9)) and pow(2,9,p)==1
    e=R('1e-54')
    # Aggregate the off-zero entries instead of constructing a long vector.
    def h(t):
        b=(1-(1-e)**t)*(p-1)/p
        return entropy([1-b,b])+b*R(p-1).ln()
    rare=q*(h(q*q)-h(q))/(2*(h(q)-h(1)))
    x=np.arange(p); dist=np.abs((roots[:,None]*x+p//2)%p-p//2).max(0)
    radii=np.unique(dist)
    picks=np.unique(np.linspace(1,len(radii)-2,min(10,max(1,len(radii)-2)),dtype=int))
    results=[]
    for cutoff in radii[picks]:
        law=(dist<=cutoff).astype(float); law/=law.sum()
        if (law>0).all():continue
        X=entr(law).sum(); f=np.fft.fft(law)
        H=lambda a:entr(np.maximum(a,0)).sum()
        D=np.mean([H(np.fft.ifft(f*np.conj(f[(2**j*x)%p])).real)-X for j in range((p-1).bit_length())])
        km=H(np.fft.ifft(f**q).real)-X
        k2=H(np.fft.ifft(abs(f)**2).real)-X
        b=min(X,np.log(p)-X)/2
        results.append((int((law>0).sum()),b/D,km/k2))
    print('cyclotomic',p,q,'root',z,'nullity',2,'rare,limit',float(rare),q*q/2,'Bohr (size,b/D,Dq/k)',[(s,round(a,5),round(b,5)) for s,a,b in results])
if __name__=='__main__':
    conditioning()
    for p,q in [(31,5),(73,8),(127,7),(257,8),(257,16),(331,5),(683,11),(8191,13)]: cyclic(p,q)
