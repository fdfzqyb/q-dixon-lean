from sympy import symbols, prod, cancel, expand, factor, Poly, div
q,z,t,w=symbols('q z t w')
def qp(a,m): return prod([(1-a*q**i) for i in range(m)])
def qf(n): return qp(q,n)
def qb(n,k): return 0 if k<0 or k>n else cancel(qf(n)/(qf(k)*qf(n-k)))
def S1(a,b,c,zz):
    lo=min(a,b,c)
    return sum((-1)**(j%2)*q**(j*(3*j-1)//2)*zz**j*qb(a+b+1,a+j)*qb(b+c+1,b+j)*qb(c+a+1,c+j) for j in range(-lo,lo+2))
def coeffs(a,b,c,alpha):
    lo=min(a,b,c)
    R=cancel(S1(a,b,c,t/q)/(1-t))
    # R symmetric in t<->1/t ; write as poly in w=t+1/t then basis psi_m = prod (1-q^{alpha+i}t)(1-q^{alpha+i}/t) = prod(1+q^{2(alpha+i)} - q^{alpha+i} w)
    Rn=expand(R*t**(lo+1))
    # convert: substitute numerically via solving: use sympy to express Laurent poly in w
    from sympy import Symbol
    res=[]; r=expand(R)
    deg=lo+1
    psi=lambda m: prod([(1-q**(alpha+i)*t)*(1-q**(alpha+i)/t) for i in range(m)])
    for m in range(deg,-1,-1):
        P=expand(psi(m))
        # leading coefficient in t^m
        lc_r=expand(r*t**deg).as_poly(t)
        cr=Poly(expand(r*t**deg),t).coeff_monomial(t**(deg+m))
        cp=Poly(expand(P*t**deg),t).coeff_monomial(t**(deg+m))
        cm=factor(cancel(cr/cp)); res.append((m,cm)); r=expand(cancel(r-cm*P))
    assert cancel(r)==0
    return res[::-1]
for alpha in [1]:
  for abc in [(1,1,1),(1,1,2),(1,2,2),(2,2,2),(2,2,3),(2,3,3)]:
    print(abc,coeffs(*abc,alpha))
