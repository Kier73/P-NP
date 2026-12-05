// SG-036: measure active learned-clause capacity curves on the fixed held-out source set.
"use strict";
const crypto=require("crypto");
const C=require("../src/conflict_ground.js");
const P=require("../src/intention_portfolio.js");
const SEEDS=[3503502,3503503];
const CAPS=[8,16,32,64,128];
const POLICIES=[["retain-all","none",null]];
for(const policy of ["fifo","lbd-recency"])for(const cap of CAPS)
  POLICIES.push([policy+"-"+cap,policy,cap]);
POLICIES.push(["lbd-use-rate-32","lbd-use-rate",32]);
function generator(seed){
  let state=seed>>>0;
  const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return(state>>>8)%n;};
  function random(n,m,planted){
    const hidden=Array.from({length:n},()=>rnd(2)),clauses=[];
    for(let k=0;k<m;k++){
      const V=new Set();while(V.size<3)V.add(1+rnd(n));
      const clause=[...V].map(v=>rnd(2)?v:-v);
      if(planted&&!clause.some(l=>hidden[Math.abs(l)-1]===Number(l>0)))clause[0]*=-1;
      clauses.push(clause);
    }
    return {kind:"cnf",n,clauses};
  }
  for(let i=0;i<128;i++){
    const n=3+rnd(5),s=random(n,n*(i%5),false);
    if(i%9===0)s.clauses.push([]);
    if(i%13===0)s.clauses.push([1,1,-1]);
    if(i%17===0)s.clauses.push([1,1]);
  }
  const heldout=[];
  for(const n of [24,48,96,192,384])for(let j=0;j<4;j++){
    const planted=j>=2,source=random(n,Math.floor(4.26*n),planted);
    if(n>=192&&j<2)heldout.push({seed,n,j,source});
  }
  return heldout;
}
const sources=SEEDS.flatMap(generator);
if(sources.length!==8)throw new Error("expected eight held-out formulas");
const EXPECTED_HASHES={
  "3503502/192/0":"61cbb187e435616bfe1d0668667c3a7ee31d66c203909d322a44b784ffa347ce",
  "3503502/192/1":"7966eb03cd9b4f7065087f328a4df1f5ebc6305ae71d4148036857d6e9e02e7b",
  "3503502/384/0":"9768781baa63ba92a67650b601ac2a522f15490e61a81503f833890a2e401025",
  "3503502/384/1":"a1d93af3eb6486f86f2b250e302aee7321b95935db8e4eaf67dacb43e3e95d22",
  "3503503/192/0":"1b5a4b2a06635cddf720e140fbc4150d8ad9d2a2874f312629ecbadbe1f118b4",
  "3503503/192/1":"9c89c5038c62dc8cc0ee2a358f4c0592290ed8619d643fc4c0188220a395d482",
  "3503503/384/0":"0dbb04106492ba01057817003d5b862c0321e0f303c64a127bcfc0b689bdea3b",
  "3503503/384/1":"dd826e8ea7592ef5736620a1cccba4e4a55b879b5500cb58136ce2b4794a6806"
};
const tinyUnsat={kind:"cnf",n:3,clauses:Array.from({length:8},(_,mask)=>[1,2,3].map((v,i)=>(mask>>i)&1?-v:v))};
const proofRegressions=[];
for(const [name,retention,cap] of POLICIES.filter(x=>x[1]!=="none")){
  // Verify representative tight and wide capacities under both propagation schemes.
  if(![8,128].includes(cap))continue;
  for(const propagation of ["indexed","watched"]){
    const r=C.solve(tinyUnsat,{work:500000,verification:500000,retainLearned:true,
      retention,activeLearnedCap:1,propagation});
    const verified=C.verify(tinyUnsat,r,500000,{});
    const tampered={...r,learned:r.learned.map(c=>c.slice())};
    tampered.learned[tampered.learned.length-1]=[1];
    const rejected=!C.verify(tinyUnsat,tampered,500000,{});
    if(r.status!=="exact"||r.decision!=="UNSAT"||!verified||!rejected||
       r.metrics.retention.deletedLearned<1||r.metrics.retention.protectedOverflow<1||
       r.learned.length!==4)throw new Error("proof retention regression: "+name+"/"+propagation);
    proofRegressions.push({policy:name,propagation,archiveClauses:r.learned.length,
      deleted:r.metrics.retention.deletedLearned,protectedOverflow:r.metrics.retention.protectedOverflow,
      independentlyVerified:verified,tamperedRejected:rejected});
  }
}
const records=[];
const aggregate={};
for(const [name] of POLICIES)aggregate[name]={decisions:0,conflicts:0,propagations:0,learned:0,work:0,UNKNOWN:0,SAT:0,UNSAT:0};
for(const item of sources){
  const source=item.source,cap=P.cap(source),sourceHash=crypto.createHash("sha256")
    .update(JSON.stringify(source)).digest("hex"),arms={};
  const identity=item.seed+"/"+item.n+"/"+item.j;
  if(sourceHash!==EXPECTED_HASHES[identity])throw new Error("held-out source identity drift: "+identity+" got "+sourceHash);
  for(const [name,retention,activeCap] of POLICIES){
    const proposal=C.propose(source,{work:cap,verification:cap,retainLearned:true,
      diagnostics:true,branching:"activity",propagation:"indexed",
      ...(retention==="none"?{}:{retention,activeLearnedCap:activeCap})});
    let verificationWork=0,verified=false,status="UNKNOWN",decision=null;
    if(proposal.status==="proposal"){
      decision=proposal.decision;
      const audit={};
      verified=C.verify(source,{...proposal,status:"exact"},cap-proposal.metrics.work,audit);
      verificationWork=audit.work||0;
      if(!verified)throw new Error("verifier refused "+item.seed+"/"+item.n+"/"+item.j+"/"+name);
      status=decision;
    }
    const m=proposal.metrics,totalWork=m.work+verificationWork;
    if(totalWork>cap)throw new Error("work cap exceeded "+item.seed+"/"+item.n+"/"+item.j+"/"+name);
    const archive=proposal.learned||proposal.consequences||[];
    if(archive.length!==m.learned)throw new Error("proof archive length mismatch");
    const rt=m.retention||{policy:"none",activeLearned:0,deletedLearned:0};
    const q=m.diagnostics.retentionQuality;
    if(retention!=="none"){
      if(rt.activeLearned>activeCap+rt.protectedOverflow+rt.workLimitedOverflow)
        throw new Error("active-cap overflow unaccounted "+item.seed+"/"+item.n+"/"+item.j+"/"+name);
      if(rt.activeLearned+rt.deletedLearned+rt.terminalClauses!==m.learned)
        throw new Error("archive partition invariant "+item.seed+"/"+item.n+"/"+item.j+"/"+name);
      if(q.active.clauses+q.evicted.clauses!==m.learned-rt.terminalClauses)
        throw new Error("diagnostic partition invariant "+item.seed+"/"+item.n+"/"+item.j+"/"+name);
      for(const bucket of [q.active,q.evicted]){
        if(bucket.effectiveUses!==bucket.subsequentUses||bucket.effectiveUses>bucket.postAssertTouches)
          throw new Error("effective use telemetry mismatch");
      }
    }
    arms[name]={status,decision,proposalStatus:proposal.status,reason:proposal.reason||null,
      proposalWork:m.work,verificationWork,totalWork,cap,decisions:m.decisions,
      conflicts:m.conflicts,propagations:m.propagations,learned:m.learned,
      archiveClauses:archive.length,independentlyVerified:verified,retention:rt,
      quality:q||null};
    const z=aggregate[name];z.decisions+=m.decisions;z.conflicts+=m.conflicts;
    z.propagations+=m.propagations;z.learned+=m.learned;z.work+=totalWork;z[status]++;
  }
  records.push({seed:item.seed,n:item.n,j:item.j,clauses:source.clauses.length,
    sha256:sourceHash,cap,arms});
}
console.log(JSON.stringify({
  experiment:"SG-036 active learned-clause capacity curve",
  sourceSet:"same eight deterministic held-out unplanted formulas from SG036-RETENTION-HOLDOUT-001; source hashes repeated for corpus identity",
  protocol:"retain-all; FIFO and LBD-recency each at active capacities 8,16,32,64,128; LBD-use-rate cap32 as reference; fixed activity branching and indexed propagation; source-specific 3,000,000 work cap inclusive of verification",
  caps:CAPS,aggregate,proofArchiveRegression:proofRegressions,results:records
},null,2));
