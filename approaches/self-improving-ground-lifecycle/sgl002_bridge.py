"""SGL-002: source-bound CNF to native NCR-023 recursive proof certificates."""
import json
import sys
from pathlib import Path
from hashlib import sha256
from collections import Counter

def need(x, message):
    if not x:
        raise AssertionError(message)

def bit(v):
    return 1 << (v-1)

def xor(*rows):
    return tuple(sorted(k for k,n in Counter(m for r in rows for m in r).items() if n%2))

def mul(a,b):
    return xor(tuple(x|y for x in a for y in b))

def clause(c):
    p=(0,)
    for l in c:
        p=mul(p,(bit(-l),) if l<0 else (0,bit(l)))
    return p

def imp(a,b):
    return mul((bit(a),),(0,bit(b)))

def identity(a,b,c):
    return xor(mul(imp(a,b),(0,bit(c))),mul(imp(b,c),(bit(a),)))

def run(raw):
    from navigable_compute.fleet_worker import Source,vocabulary
    from navigable_compute.recursive_fleet import Graph,describe,digest
    from navigable_compute.procedural_vocabulary import Reduction,_canonical
    from navigable_compute.procedural_vocabulary_verify import verify_reduction
    e=json.loads(raw)
    s=e["source"]
    n=s["n"]
    nodes=e["nodes"]
    need(e["schema"]=="sgl002.bridge.v1" and s["kind"]=="cnf","schema")
    need(n==19 and len(s["clauses"])==24 and len(nodes)==7,"bounded fixture")
    need(all(type(l) is int and 0<abs(l)<=n for c in s["clauses"] for l in c),"literal range")
    need(len(set(nodes))==7 and all(type(x) is int and 1<=x<=n for x in nodes),"node range")
    rows=tuple(sorted(set(clause(c) for c in s["clauses"])))
    context=sha256(json.dumps(s,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    src=Source(n,rows,context)
    v=vocabulary(src)
    # Source ANFs are independently admitted by NCR's counted fibre verifier.
    # Derive each local edge from original clause rows, not from SAT result labels.
    packets=[]
    local=[]
    for i,g in enumerate(e["groups"]):
        a,b=nodes[i:i+2]
        need((g["a"],g["b"])==(a,b),"edge identity")
        ids=g["ids"]
        need(len(ids)==4 and len(set(ids))==4 and all(type(j) is int and 0<=j<len(s["clauses"]) for j in ids),"source refs")
        ps=tuple(clause(s["clauses"][j]) for j in ids)
        target=imp(a,b)
        need(xor(*ps)==target,"source clause identity")
        p=describe(v,"source-compiler",f"local-{i}",target,tuple(("base",v.rules.index(r),0) for r in ps))
        packets.append(p);local.append(digest(p))
    def join(a,b,c,left,right,actor):
        need(identity(a,b,c)==imp(a,c),"composition identity")
        p=describe(v,actor,f"{a}-implies-{c}",imp(a,c),(("dependency",left,0),("dependency",left,bit(c)),("dependency",right,bit(a))))
        packets.append(p)
        return digest(p)
    roots=[]
    for k,i in enumerate(range(0,6,2)):
        a,b,c=nodes[i:i+3]
        r=e["train"][k]
        need((r["a"],r["b"],r["decision"])==(a,c,"UNSAT"),"training observation identity")
        roots.append(join(a,b,c,local[i],local[i+1],"training-translation"))
    h04=join(nodes[0],nodes[2],nodes[4],roots[0],roots[1],"held-observer")
    h26=join(nodes[2],nodes[4],nodes[6],roots[1],roots[2],"held-observer")
    h06=join(nodes[0],nodes[4],nodes[6],h04,roots[2],"held-observer")
    # Receiver sees the final intention before the acquired proof ancestors.
    g=Graph(v)
    g.ingest((packets[-1],))
    need(g.status(h06)=="PENDING","late dependency")
    g.ingest(tuple(reversed(packets[:-1])))
    need(all(g.status(h)=="VERIFIED" for h in (*local,*roots,h04,h26,h06)),"native recursive qualification")
    receiver=Graph.restore(vocabulary(src),g.snapshot())
    native,refs=receiver.materialize()
    for record,h in zip(e["held"][:3],(h04,h26,h06)):
        target=imp(record["a"],record["b"])
        need(record["decision"]=="UNSAT" and receiver.relation(h)==target,"cross-language intention")
        proof=Reduction(target,(),((refs[h],0),),len(target))
        need(verify_reduction(native,target,proof),"native warm verification")
        need(v.exact(target)[0]==0,"native cold source check")
    # Reverse is feasible, not a vanishing rule; compare original SAT and NCR.
    r=e["held"][3]
    need(r["decision"]=="SAT" and v.exact(imp(r["a"],r["b"]))[0] is None,"shifted intention")
    # Corrupt a legitimate packet with an unproved relation; descendants cannot admit it.
    bad=json.loads(packets[0])
    bad["relation"]=[bit(nodes[0])]
    forged=_canonical(bad)
    receiver.ingest((forged,))
    need(receiver.status(digest(forged))=="INVALID","forged relation")
    other=vocabulary(Source(n,rows,context+"-different"))
    try:
        Graph.restore(other,g.snapshot())
    except ValueError:
        pass
    else:
        raise AssertionError("changed context accepted")
    print(json.dumps(dict(qualified=len(packets),depth=g.depth,source_models=str(v.overlay.count),native_warm=3,native_cold=4,graph_audit_terms=g.work,snapshot_bytes=len(g.snapshot()),controls=3),sort_keys=True))
if __name__=="__main__":
    run(Path(sys.argv[1]).read_bytes())
