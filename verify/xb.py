from fractions import Fraction as F
q=F(2,7)
def qP(x,n):
    r=F(1)
    for k in range(n): r*=1-x*q**k
    return r
def qfac(n): return qP(q,n)
def qb(n,k): return qfac(n)/(qfac(k)*qfac(n-k)) if 0<=k<=n else F(0)
def pw(j): return (-1)**abs(j)*q**(j*(3*j-1)//2)
def Fd1(a,b,c,j): return qb(a+b+1,a+j)*qb(b+c+1,b+j)*qb(c+a+1,c+j)
def XB(m,a,b,c,i): return pw(m+1+i)*Fd1(m+a,m+b,m+c,m+1+i)/q**(m+1+i)/q**((m+1)*i)
def rho(m,a,b,c,i): return (1-q**i/q**a)*(1-q**i/q**b)*(1-q**i/q**c)/((1-q**(a+2*m+2+i))*(1-q**(b+2*m+2+i))*(1-q**(c+2*m+2+i)))*q**(a+b+c+2*m+2)
bad=[(m,a,b,c,i) for m in range(3) for a in range(4) for b in range(4) for c in range(4) for i in range(4) if XB(m,a,b,c,i+1)!=XB(m,a,b,c,i)*rho(m,a,b,c,i)]
print(len(bad),bad[:5])
