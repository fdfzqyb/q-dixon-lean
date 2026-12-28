from fractions import Fraction as F
q=F(2,7); t=F(-3,5)
def qP(x,n):
    r=F(1)
    for k in range(n): r*=1-x*q**k
    return r
def qfac(n): return qP(q,n)
def D(m):
    r=1/(1-q)
    for k in range(m): r=r*(-q**(k+1))/((1-q**(2*k+2))*(1-q**(2*k+3)))
    return r
def Bp(j,m): return D(m)*(1-q**(2*j)/q)*qP(q**j/q**m,2*m)*q**(m+1)/q**((m+1)*j)
def psi(m): return qP(q*t,m)*qP(q/t,m)
def hS(j): return sum(t**i for i in range(2*j-1))/t**(j-1)
print(all(hS(j)==sum(Bp(j,m)*psi(m) for m in range(j)) for j in range(1,9)))
print(all(Bp(n+3,m+1)==(1+q**(2*m+4))*Bp(n+2,m+1)/q**(m+2)-Bp(n+2,m)/q**(m+1)-Bp(n+1,m+1) for n in range(6) for m in range(6)))
print(all(Bp(n+3,0)==(1+q*q)*Bp(n+2,0)/q-Bp(n+1,0) for n in range(6)))
def pw(j): return (-1)**abs(j)*q**(j*(3*j-1)//2)
print(all(pw(m+1)*D(m)*qfac(2*m+1)==-q**((m+1)*(2*m+1)) for m in range(6)))
def Wf(a,i): return F(1) if i==0 else qP(a*q,i-1)*(1-a*q**(2*i))/qfac(i)
print(all(Bp(m+1+i,m)==Bp(m+1,m)*Wf(q**(2*m+1),i)/q**((m+1)*i) for m in range(5) for i in range(5)))
print(all(Bp(j,m)==0 for j in range(1,6) for m in range(j,8)))
