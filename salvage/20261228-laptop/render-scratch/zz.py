# zeros of zeta(1/2+it) by the sign of Hardy's Z, zeta from Borwein's eta sum
import cmath,math
n=60
d=[];s=0
for i in range(n+1):
    s+=math.factorial(n+i-1)*4**i/(math.factorial(n-i)*math.factorial(2*i)); d.append(n*s)
def zeta(s): return -sum((-1)**k*(d[k]-d[n])/(k+1)**s for k in range(n))/(d[n]*(1-2**(1-s)))
def lg(z):
    r=0
    while z.real<12: r-=cmath.log(z); z+=1
    return r+(z-.5)*cmath.log(z)-z+.5*math.log(2*math.pi)+1/(12*z)-1/(360*z**3)
def Z(t): return (cmath.exp(1j*(lg(.25+.5j*t).imag-t/2*math.log(math.pi)))*zeta(.5+1j*t)).real
o=[];t=5.;h=.05
while t<95:
    if Z(t)*Z(t+h)<0:
        a,b=t,t+h
        for _ in range(40):
            m=(a+b)/2
            if Z(a)*Z(m)<=0:b=m
            else:a=m
        o.append(round(a,4))
    t+=h
print(len(o),o)
