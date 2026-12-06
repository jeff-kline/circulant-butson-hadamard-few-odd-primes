"""Coset-count intervals [smin, smax] of Proposition 6.1 at n = 217800, for p = 3, 5, 11."""
import math
from sympy import factorint, n_order, totient
n=217800; fac=factorint(n)
def bad(l,n,p):
    nl=n
    while nl%l==0: nl//=l
    return n_order(l,nl)==n_order(l,nl//p)
for p,e in fac.items():
    if p==2 or e<2: continue
    N=n//p; B=D=1
    for l,c in fac.items():
        if l==p: continue
        if bad(l,n,p):
            B*=l**c
            if l==2: D=2
    E=totient(p**(e-1))
    smax=math.floor(math.exp(math.log(B/D)+math.log(p)/E)*(1+1e-12))
    lower=p*int(totient(N))/(2*N*(1-1/p**2))
    print(p,"B",B,"D",D,"smin",math.ceil(lower-1e-12),"smax",smax)
