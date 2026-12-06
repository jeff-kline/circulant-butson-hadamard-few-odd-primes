# Owner check: consequences of the largest-prime criterion for 8m <= 1e7.
def primes(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
P=primes(1200)
# Section 3: twelve pairs
pairs=[(q,r) for q in P for r in P if 11<=q<r and (1-1/q)*(1-1/r)<=8/9]
print("sec3 pairs",len(pairs),pairs)
print("sec3 exceptions",[(q,r) for q,r in pairs if pow(3,r-1,r*r)==1 or pow(q,r-1,r*r)==1])
# Enumerate powerful odd m <= 1.25e6 with >=2 prime factors, largest p>=11
LIM=10**7//8
out=[]
def rec(idx,m,fac):
    if len(fac)>=2:
        out.append(dict(fac))
    for j in range(idx,len(P)):
        p=P[j]
        if p==2: continue
        if m*p*p>LIM: break
        e=2; pe=p*p
        while m*pe<=LIM:
            fac[p]=e; rec(j+1,m*pe,fac); del fac[p]
            e+=1; pe*=p
rec(0,1,{})
surv=[]
for f in out:
    p=max(f); e=f[p]
    if p<11: continue
    if any(pow(q,p-1,p**e)==1 for q in f if q<p):
        surv.append(f)
def n(f):
    x=8
    for q,e in f.items(): x*=q**e
    return x
print("powerful m with >=2 primes:",len(out),"; largest p>=11:",sum(max(f)>=11 for f in out))
assert len(surv) == 22
for f in sorted(surv,key=n):
    print(n(f),f,"all 3mod4") if all(q%4==3 for q in f) else print(n(f),f)
