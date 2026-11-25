"""MMG-001: exact F2 matrix tensor identity and flip navigation.

Run: python mm_ground.py. No numeric approximation or sampled identities.
A rank target r beats 9/4 iff r**4 < n**9. Flip search is heuristic.
"""
from collections import defaultdict
from random import Random
import json
from math import isqrt


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def naive(n):
    return [(1 << (i*n+j), 1 << (j*n+k), 1 << (i*n+k))
            for i in range(n) for j in range(n) for k in range(n)]

def target(n):
    d = n*n
    return sum(1 << ((i*n+j)*d*d+(j*n+k)*d+i*n+k)
               for i in range(n) for j in range(n) for k in range(n))

def tensor(n, terms):
    d = n*n
    ans = 0
    for a,b,c in terms:
        if any(type(x) is not int or x < 0 or x.bit_length() > d for x in (a,b,c)):
            raise ValueError('factor outside declared space')
        for i in bits(a):
            for j in bits(b):
                ans ^= c << (i*d*d+j*d)
    return ans

def check(n, terms):
    return tensor(n, terms) == target(n)

def strassen():
    # A,B,C entries in row-major order, minus = plus in F2.
    return [(9,9,9),(12,1,12),(1,10,10),(8,5,5),
            (3,8,3),(5,3,8),(10,12,1)]

def power(base, a, other, b):
    def lift(x,y):
        out=0
        for u in bits(x):
            i,j=divmod(u,a)
            for v in bits(y):
                k,l=divmod(v,b)
                out |= 1 << ((i*b+k)*(a*b)+j*b+l)
        return out
    return [tuple(lift(x,y) for x,y in zip(u,v)) for u in base for v in other]

def reduce_terms(terms):
    """Exact two-factor quotient; remove zero and merge until stable."""
    terms=[tuple(t) for t in terms if all(t)]
    while True:
        before=len(terms)
        for axis in range(3):
            a,b=(axis+1)%3,(axis+2)%3
            groups=defaultdict(int)
            for t in terms:
                groups[t[a],t[b]] ^= t[axis]
            terms=[]
            for (u,v),w in groups.items():
                if w:
                    t=[0]*3;t[a]=u;t[b]=v;t[axis]=w
                    terms.append(tuple(t))
        if len(terms)==before:
            return terms

def navigate(n, start, steps, seed):
    """Each flip is exact; seeded exploration and immediate quotient reductions."""
    assert check(n,start)
    rng=Random(seed); terms=reduce_terms(start); best=terms[:]
    improvements=[]; flips=0; proposals=0
    for step in range(steps):
        axis=rng.randrange(3); groups=defaultdict(list)
        for i,t in enumerate(terms): groups[t[axis]].append(i)
        candidates=[g for g in groups.values() if len(g)>1]
        proposals+=1
        if not candidates:
            if step%100==0: terms=best[:]
            continue
        i,j=rng.sample(rng.choice(candidates),2)
        b,c=(axis+1)%3,(axis+2)%3
        if rng.randrange(2): b,c=c,b
        x,y=list(terms[i]),list(terms[j])
        x[b]^=y[b];y[c]^=x[c]
        terms[i],terms[j]=tuple(x),tuple(y)
        terms=reduce_terms(terms);flips+=1
        if len(terms)<len(best):
            assert check(n,terms)
            best=terms[:]; improvements.append([step+1,len(best)])
    assert check(n,best)
    return {'n':n,'start_rank':len(start),'rank':len(best),'target_met':len(best)**4<n**9,
            'proposals':proposals,'flips':flips,'improvements':improvements,
            'terms':best}

def navigate_with_expansion(n, start, steps, seed, ceiling=2):
    """Rank-increasing plus moves permit escape from isolated charts.
    A rank-one expansion followed by a shared-factor flip creates 3 terms
    from 2, with identical total tensor. The best admitted witness is retained.
    """
    assert check(n,start)
    rng=Random(seed); terms=reduce_terms(start); best=terms[:]
    improvements=[]; flips=plus=restarts=0
    for step in range(steps):
        if step and step%2500==0:
            terms=best[:];restarts+=1
        axis=rng.randrange(3); groups=defaultdict(list)
        for i,t in enumerate(terms):groups[t[axis]].append(i)
        candidates=[g for g in groups.values() if len(g)>1]
        if (not candidates or rng.random()<0.012) and len(terms)<len(best)+ceiling:
            i,j=rng.sample(range(len(terms)),2)
            a,b,c=axis,(axis+1)%3,(axis+2)%3
            x,y=list(terms[i]),list(terms[j]);u,v,w=x[:],x[:],y[:]
            # x_a (x_b+y_b) x_c + x_a y_b (x_c+y_c) + (x_a+y_a) y_b y_c
            u[b]^=y[b];v[b]=y[b];v[c]^=y[c];w[a]^=x[a]
            terms[i],terms[j]=tuple(u),tuple(w);terms.append(tuple(v));plus+=1
        elif candidates:
            i,j=rng.sample(rng.choice(candidates),2)
            b,c=(axis+1)%3,(axis+2)%3
            if rng.randrange(2):b,c=c,b
            x,y=list(terms[i]),list(terms[j]);x[b]^=y[b];y[c]^=x[c]
            terms[i],terms[j]=tuple(x),tuple(y);flips+=1
        else:
            terms=best[:];restarts+=1;continue
        terms=reduce_terms(terms)
        if (step%1000==0 or len(terms)<len(best)):
            assert check(n,terms)
        if len(terms)<len(best):
            best=terms[:];improvements.append([step+1,len(best)])
    assert check(n,best)
    return {'n':n,'start_rank':len(start),'rank':len(best),'target_met':len(best)**4<n**9,
            'proposals':steps,'flips':flips,'plus_moves':plus,'restarts':restarts,
            'improvements':improvements,'terms':best}

def max_rank(n):
    # Strict integer threshold, without floating point rounding.
    return isqrt(isqrt(n**9-1))

def projected_coverage(n, terms):
    """Each output coordinate restricts to an n by n identity on its inner
    index. Charge every nonzero rank-one projected term at that coordinate.
    This is necessary, not sufficient, for a whole-tensor identity.
    """
    counts=[0]*(n*n);mask=(1<<n)-1
    for a,b,c in terms:
        rows=[bool(a>>(i*n)&mask) for i in range(n)]
        cols=[bool(b&sum(1<<(j*n+k) for j in range(n))) for k in range(n)]
        for z in bits(c):
            i,k=divmod(z,n)
            counts[z]+=rows[i] and cols[k]
    return {'min':min(counts),'max':max(counts),'total':sum(counts),
            'local_required':n,'total_required':n**3}

def check_by_output(n,terms):
    """Independent exact slice orientation; verifies all forbidden terms too."""
    d=n*n
    for i in range(n):
        for k in range(n):
            rows=[0]*d
            for a,b,c in terms:
                if c>>(i*n+k)&1:
                    for x in bits(a):rows[x]^=b
            expected=[0]*d
            for j in range(n):expected[i*n+j]=1<<(j*n+k)
            if rows!=expected:return False
    return True

def campaign():
    s=strassen(); assert check(2,s)
    assert not check(2,s[:-1])
    bad=s[:];bad[0]=(s[0][0]^1,*s[0][1:]);assert not check(2,bad)
    s4=power(s,2,s,2); assert check(4,s4)
    cases=[(2,naive(2),6000,17),(3,naive(3),24000,41),(4,s4,40000,73)]
    records=[navigate(*c) for c in cases]
    expanded=[navigate_with_expansion(4,s4,160000,91,2),navigate_with_expansion(3,records[1]['terms'],100000,109,2)]
    for r in records+expanded:
        assert check_by_output(r['n'],r['terms'])
        r['coverage']=projected_coverage(r['n'],r['terms'])
        assert r['coverage']['min']>=r['n']
    assert not check_by_output(2,bad)
    return {'schema':'mmg-001','field':'F2','identity_controls':5,
            'records':records,'expanded_records':expanded,'rank_targets':{str(n):max_rank(n) for n in [2,3,4,16,32,64,81,128,256]},
            'interpretation':'finite exact rank search; no exponent claim unless strict threshold met'}

if __name__=='__main__':
    print(json.dumps(campaign(),indent=2))
