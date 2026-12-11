"""Checks independent of the optimizer and large-space enumerator."""
from collections import Counter
from decimal import Decimal as D, localcontext
from itertools import product
from math import log

import numpy as np
from hunt import entropy, interval, radial, signed_digits, space, stationary


def count_entropy(weights):
    t = sum(weights)
    return sum(-w/t*log(w/t) for w in weights if w)


for p in (5,7,17):
    n = min(p-1,4)
    pt = [tuple(pow(x,i,p) for i in range(1,n+1)) for x in range(p)]
    q = 0.
    for c in range(1,p):
        counts = Counter(tuple((a-c*b)%p for a,b in zip(x,y)) for x,y in product(pt,repeat=2))
        q += (count_entropy(counts.values())-log(p))/(p-1)
    exact = log(p)-(log(p)/p+(1-1/p)*log(2))/(p-1)
    assert abs(q-exact)<1e-12
    print("moment curve",p,q)

for p in (5,31,257):
    h,q,_,scores = space(p).data(interval(p,2))
    w = 1-np.exp(-p/(2*(p-1)))
    heat = (1-w)*interval(p,2)+w/p
    a = entropy(heat)-h
    assert abs(q-log(2)*(p-2)/(p-1))<1e-11
    assert abs(scores[0]*q-max(a,min(h,log(p)-entropy(heat))))<1e-11

for eta in (.1,.02,.001):
    s = stationary(eta)
    def objective(t):
        # One coordinate of the pair varies, the other remains at s.
        h = lambda a: entropy(radial(5,a))
        d = lambda a,b: h(a+b-a*b)-(h(a)+h(b))/2
        return d(t,s)+eta*(d(t,.6)+d(s,.6))
    deriv = (objective(s+1.e-6)-objective(s-1.e-6))/(2.e-6)
    assert abs(deriv)<3e-9
    print("stationary",eta,s,deriv)

p = 8191
y = signed_digits(p)
assert max(abs(y-y[2*np.arange(p)%p])) < 2e-14
_,q,b,_ = space(p,1,False).data(y)
assert abs(b/q-1.001439110735)<1e-9

with localcontext() as ctx:
    ctx.prec = 60
    def hd(masses):
        return -sum(x*x.ln() for x in masses)
    def law(p,e):
        return [1-e+e/p]+[e/p]*(p-1)
    for e in (D('1e-6'),D('1e-10'),D('1e-20')):
        y = law(3,e)
        q = hd(law(3,2*e-e*e))-hd(y)
        r = min(sum(x.sqrt() for x in y).ln(),(3*sum(x*x for x in y)).ln()/2)
        print("C2 decimal",e,"ratio",float(r/q))
    for beta in (D('.01'),D('.0001'),D('1e-8')):
        e = 1-beta
        h = hd(law(5,e))
        q = hd(law(5,1-beta*beta))-h
        gamma = h/2+D(5).ln()*(beta-D('.5'))
        print("C5 decimal",beta,"ratio",float(gamma/q))
print("checks passed")
