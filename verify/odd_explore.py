from sympy import symbols, prod, cancel, expand, factor, simplify
q,z=symbols('q z')
def qp(a,m): return prod([(1-a*q**i) for i in range(m)])
def qf(n): return qp(q,n)
def qb(n,k): return 0 if k<0 or k>n else cancel(qf(n)/(qf(k)*qf(n-k)))
def S1(a,b,c,zz):
    lo=min(a,b,c)
    return sum((-1)**(j%2)*q**(j*(3*j-1)//2)*zz**j*qb(a+b+1,a+j)*qb(b+c+1,b+j)*qb(c+a+1,c+j) for j in range(-lo,lo+2))
for a,b,c in [(1,1,1),(1,2,2),(2,2,3)]:
    s=expand(S1(a,b,c,z))
    # test symmetry z -> lam/z
    for lam in [q**-1, 1, q**-2]:
        r=cancel(s.subs(z,lam/z)/s)
        print((a,b,c),'lam',lam,'ratio',factor(r))
    print('factor S1:',factor(s))
