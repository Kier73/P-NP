"""Replay generic algebra exports through pinned native NCR-023."""
import json
import sys
from hashlib import sha256
from pathlib import Path
from navigable_compute.fleet_worker import Source,vocabulary
from navigable_compute.recursive_fleet import Graph,describe,digest
from navigable_compute.procedural_vocabulary import Reduction
from navigable_compute.procedural_vocabulary_verify import verify_reduction

def poly(c):
    neg=sum(1<<(-x-1) for x in c if x<0)
    pos=[1<<(x-1) for x in c if x>0]
    return tuple(sorted(neg|sum(x for i,x in enumerate(pos) if j>>i&1)
                        for j in range(1<<len(pos))))

def run(data):
    total=0
    for f in data["fixtures"]:
        s=f["source"]
        rows=tuple(sorted(set(poly(c) for c in s["clauses"])))
        context=sha256(json.dumps(s,sort_keys=True,separators=(",",":")).encode()).hexdigest()
        v=vocabulary(Source(s["n"],rows,context))
        packets=[]
        refs=[]
        for i,r in enumerate(f["certificate"]["rows"]):
            relation=tuple(map(int,r["relation"]))
            assert relation==poly(r["clause"])
            if "source" in r:
                assert poly(s["clauses"][r["source"]])==relation
                refs.append(("base",v.rules.index(relation)))
            else:
                steps=tuple((*refs[j],int(m)) for j,m in r["terms"])
                p=describe(v,"sgl004",f"step-{i}",relation,steps)
                packets.append(p)
                refs.append(("dependency",digest(p)))
        kind,h=refs[-1]
        assert kind=="dependency"
        g=Graph(v)
        g.ingest(tuple(reversed(packets)))
        assert g.status(h)=="VERIFIED"
        receiver=Graph.restore(v,g.snapshot())
        native,indices=receiver.materialize()
        target=poly([-f["a"],f["b"]])
        assert receiver.relation(h)==target
        assert verify_reduction(native,target,Reduction(target,(),((indices[h],0),),len(target)))
        assert v.exact(target)[0]==0
        total+=len(packets)
    print(json.dumps({"fixtures":len(data["fixtures"]),"native_derived":total},sort_keys=True))

if __name__=="__main__":
    run(json.loads(Path(sys.argv[1]).read_text()))
