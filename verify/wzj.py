from fractions import Fraction as F
import random
def qP(x,q,n):
    r=F(1)
    for k in range(n): r*=1-x*q**k
    return r
def Wf(q,a,i): return F(1) if i==0 else qP(a*q,q,i-1)*(1-a*q**(2*i))/qP(q,q,i)
def t(q,a,b,c,N,i):
    return Wf(q,a,i)*qP(b,q,i)*qP(c,q,i)*qP(1/q**N,q,i)/(qP(a*q/b,q,i)*qP(a*q/c,q,i)*qP(a*q**(N+1),q,i))*(a*q**(N+1)/(b*c))**i
def g(q,a,b,c,N,i):
    if i==0: return F(0)
    k=i-1
    return qP(a*q,q,k)*qP(b,q,k+1)*qP(c,q,k+1)*qP(1/q**N,q,k)/(qP(q,q,k)*qP(a*q/b,q,k)*qP(a*q/c,q,k)*qP(a*q**(N+2),q,k))*(a*q**(N+1)/(b*c))**(k+1)
random.seed(3); bad=0; tot=0
for tr in range(200):
    q=F(random.choice([2,3,-2,5]),random.choice([3,7,11]))
    a=F(random.randint(-9,9) or 1,random.randint(1,9)); b=F(random.randint(-9,9) or 2,random.randint(1,9)); c=F(random.randint(-9,9) or 3,random.randint(1,9))
    N=random.randint(0,4)
    X=a*q**(N+1); A=(1-X/b)*(1-X/c); B=(1-X)*(1-X/(b*c))
    try:
        for i in range(N+2):
            tot+=1
            if A*t(q,a,b,c,N+1,i)-B*t(q,a,b,c,N,i)!=g(q,a,b,c,N,i+1)-g(q,a,b,c,N,i): bad+=1
        if g(q,a,b,c,N,N+2)!=0: bad+=1000
    except ZeroDivisionError: pass
print(bad,tot)
