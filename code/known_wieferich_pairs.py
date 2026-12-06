# known Wieferich primes to bases 3,5,7 (from published lists; membership re-verified below)
W={3:[11,1006003],5:[20771,40487,53471161,1645333507,6692367337,188748146801],7:[5,491531]}
for s,L in W.items():
    for P in L:
        if P<=s: continue
        assert pow(s,P-1,P*P)==1
        v=0;t=P-1
        while t%s==0: t//=s;v+=1
        print(s,P,"v_s(P-1)=",v,"cofactor",t,"needs e=v+1>=2 and P<=16*s^e:", v>=1 and P<=16*s**(v+1))
def v(x,p):
    c=0
    while x%p==0: x//=p;c+=1
    return c
for s,P in [(5,1645333507),(5,188748146801),(3,1006003),(83,4871),(2903,18787),(911,318917)]:
    es=v(pow(P,s-1,s**12)-1 if pow(P,s-1,s**12)!=1 else s**12,s)
    fP=v((pow(s,P-1,P**4)-1)%P**4 or P**4,P)
    assert pow(P,s-1,s*s)==1 and pow(s,P-1,P*P)==1 and es==2 and fP==2
    print(s,P,"max e:",es,"max f:",fP,"mod4:",s%4,P%4,"column P<=16 s^e:",P<=16*s**es, "column s<=16P^f:", True)
