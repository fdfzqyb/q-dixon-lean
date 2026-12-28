# Laurent polys as dict exp->int
from functools import lru_cache
def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            c[i+j]=c.get(i+j,0)+x*y
    return {k:v for k,v in c.items() if v}
def add(a,b,s=1):
    c=dict(a)
    for k,v in b.items(): c[k]=c.get(k,0)+s*v
    return {k:v for k,v in c.items() if v}
def mono(e,c=1): return {e:c}
@lru_cache(None)
def qb(n,k):
    if k<0 or k>n or n<0: return ()
    if k==0 or k==n: return ((0,1),)
    a=dict(qb(n-1,k-1)); b=dict(qb(n-1,k))
    r=add(a,{e+k:v for e,v in b.items()})
    return tuple(sorted(r.items()))
def QB(n,k): return dict(qb(n,k))

from sympy import symbols, Poly, div as sdiv
_q=symbols('q')
def topoly(a):
    m=min(a) if a else 0
    return Poly(sum(v*_q**(e-m) for e,v in a.items()),_q), m
def div(a,b):
    A,ma=topoly(a); B,mb=topoly(b)
    Q,R=sdiv(A,B)
    assert R.is_zero, 'nondiv'
    return {e[0]+ma-mb:int(c) for e,c in zip(Q.monoms(),Q.coeffs())}
def T(s,n,k):
    tot={}
    for j in range(-k,k+1):
        if k+j>n or k-j>n: continue
        e=j*(3*j-1)//2+s*j
        t=mul(QB(n,k-j),QB(n,k+j))
        tot=add(tot,{x+e:v for x,v in t.items()},(-1)**(j%2))
    return tot
def show(p):
    return ' '.join(f'{v:+d}q^{e}' for e,v in sorted(p.items()))
