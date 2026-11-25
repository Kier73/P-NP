// SG-026: source-qualified disjoint solution-cube geometry.
function makeGeometry(G) {
  "use strict";
  const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
  const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
  const budget=(x,max)=>Number.isSafeInteger(x)&&x>=0&&x<=max;
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const taut=c=>c.some(l=>c.includes(-l));
  const clean=c=>[...new Set(c)];
  function meter(limit){return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
  function summary(n,cubes,frontiers) {
    let count=0n,upper=0n,common=null;
    for(const a of cubes){count+=1n<<BigInt(n-a.length);common=common===null?new Set(a):new Set(a.filter(l=>common.has(l)));}
    for(const a of frontiers)upper+=1n<<BigInt(n-a.length);
    return {status:frontiers.length?"partial":"exact",count:frontiers.length?null:String(count),lower:String(count),upper:String(count+upper),backbone:frontiers.length||common===null?null:[...common].sort((a,b)=>Math.abs(a)-Math.abs(b)),cubes,frontierCount:frontiers.length};
  }
  // Independent replay: no producer branch heuristic or propagation implementation.
  function inspect(s,r,{verification=20000000}={},audit={}) {
    let M=meter(verification);
    try{
      if(!budget(verification,20000000)||!valid(s)||r?.source!==bind(s)||!Array.isArray(r.nodes)||!r.nodes.length||r.nodes.length>100001)return null;
      if(r.ledger!==null){let a={work:0};if(!G.verifyLedger(s,r.ledger,verification,a))return null;M.tick(a.work);}
      const C=[...s.clauses,...(r.ledger?.clauses||[])],seen=new Set(),cubes=[],frontiers=[],stack=[[0,new Set()]];
      function state(c,A){M.tick(c.length+1);let unknown=new Set();for(const l of c){if(A.has(l)||c.includes(-l))return null;if(!A.has(-l))unknown.add(l);}return [...unknown];}
      const fixed=A=>[...A].sort((a,b)=>Math.abs(a)-Math.abs(b));
      while(stack.length){
        const [i,A]=stack.pop();M.tick(A.size+1);
        if(!Number.isInteger(i)||i<0||i>=r.nodes.length||seen.has(i))return null;seen.add(i);
        const q=r.nodes[i];if(!q)return null;
        if(q.op==="frontier")frontiers.push(fixed(A));
        else if(q.op==="cube"){for(const c of s.clauses)if(state(c,A)!==null)return null;cubes.push(fixed(A));}
        else if(q.op==="zero"||q.op==="unit"){
          if(!Number.isInteger(q.clause)||q.clause<0||q.clause>=C.length)return null;
          const u=state(C[q.clause],A);
          if(q.op==="zero"){if(u===null||u.length!==0)return null;}
          else {if(u===null||u.length!==1||u[0]!==q.l)return null;stack.push([q.child,new Set([...A,q.l])]);}
        }else if(q.op==="split"){
          const l=q.l;if(!Number.isInteger(l)||!l||Math.abs(l)>s.n||A.has(l)||A.has(-l))return null;
          stack.push([q.no,new Set([...A,-l])],[q.yes,new Set([...A,l])]);
        }else return null;
      }
      if(seen.size!==r.nodes.length)return null;
      return summary(s.n,cubes,frontiers);
    }catch{return null;}finally{audit.work=M.work;}
  }
  function verify(s,r,options={},audit={}) {
    const a=inspect(s,r,options,audit);return a!==null&&r.status===a.status&&same(a,r.geometry);
  }
  function discover(s,{ledger=null,work=5000000,verification=20000000,nodeCap=20000,policy="geometry"}={}) {
    if(!valid(s)||!budget(work,20000000)||!budget(verification,20000000)||!budget(nodeCap,50000)||nodeCap<1||!["geometry","ordered"].includes(policy))throw Error("options");
    const M=meter(work),admission={work:0};
    if(ledger&&!G.verifyLedger(s,ledger,verification,admission))return {status:"UNKNOWN",reason:"ledger-refused",admissionWork:admission.work};
    const C=[...s.clauses,...(ledger?.clauses||[])].map(c=>taut(c)?null:clean(c));
    const nodes=[null],stack=[[0,new Map()]],metrics={work:0,units:0,splits:0,zeros:0,cubes:0,frontiers:0};
    while(stack.length){
      const [i,A]=stack.pop();
      try{
        M.tick(A.size+1);
        let unit=null,short=null,score=new Map(),zero=null,originalOpen=false;
        for(let j=0;j<C.length;j++){
          const c=C[j];if(c===null)continue;M.tick(c.length+1);
          let yes=false,u=[];
          for(const l of c){const b=A.get(Math.abs(l));if(b===undefined)u.push(l);else if(b===(l>0)){yes=true;break;}}
          if(yes)continue;
          if(j<s.clauses.length)originalOpen=true;
          if(!u.length){zero=j;break;}
          if(u.length===1&&unit===null)unit={l:u[0],clause:j};
          if(short===null||u.length<short.length)short=u;
          if(policy==="geometry"&&j<s.clauses.length)for(const l of u){M.tick();score.set(l,(score.get(l)||0)+1);}
        }
        if(zero!==null){nodes[i]={op:"zero",clause:zero};metrics.zeros++;continue;}
        // Soundness is judged against the original source, not learned clauses.
        if(!originalOpen){nodes[i]={op:"cube"};metrics.cubes++;continue;}
        if(unit!==null&&nodes.length+1<=nodeCap){
          const child=nodes.length;nodes.push(null);nodes[i]={op:"unit",...unit,child};
          const B=new Map(A);B.set(Math.abs(unit.l),unit.l>0);stack.push([child,B]);metrics.units++;continue;
        }
        if(nodes.length+2>nodeCap||unit!==null)throw Error("node-cap");
        let l;
        if(policy==="geometry")l=short.reduce((a,b)=>(score.get(b)||0)>(score.get(a)||0)?b:a);
        else {for(let v=1;v<=s.n;v++){M.tick();if(!A.has(v)){l=v;break;}}}
        const yes=nodes.length,no=yes+1;nodes.push(null,null);nodes[i]={op:"split",l,yes,no};
        const B=new Map(A),D=new Map(A);B.set(Math.abs(l),l>0);D.set(Math.abs(l),l<0);stack.push([no,D],[yes,B]);metrics.splits++;
      }catch(e){if(!["work","node-cap"].includes(e.message))throw e;nodes[i]={op:"frontier"};metrics.frontiers++;}
    }
    metrics.work=M.work;
    const r={source:bind(s),ledger,nodes,policy,metrics,admissionWork:admission.work};
    const audit={};const geometry=inspect(s,r,{verification},audit);
    if(!geometry)return {status:"UNKNOWN",reason:"verification-refused",metrics,admissionWork:admission.work,verificationWork:audit.work};
    return {...r,status:geometry.status,geometry,verificationWork:audit.work};
  }
  // Active global backbone probes: each tested coordinate has its own exact
  // opposite-polarity decision or remains unknown. No inferred SAT from refusal.
  function probeBackbone(s,witness,coordinates,{ledger,work=100000,verification=2000000,learning=2000000}={}){
    if(!valid(s)||!Array.isArray(witness)||witness.length!==s.n||!witness.every(b=>b===0||b===1)||!s.clauses.every(c=>c.some(l=>witness[Math.abs(l)-1]===Number(l>0)))||!Array.isArray(coordinates)||new Set(coordinates).size!==coordinates.length||!coordinates.every(v=>Number.isInteger(v)&&v>=1&&v<=s.n))throw Error("probe input");
    const h=G.openConflict(s,ledger,verification);if(h.status!=="admitted")return h;
    const probes=[];
    for(const v of coordinates){
      const l=witness[v-1]?v:-v,q=h.query([-l],{work,verification,learning});
      probes.push({l,status:q.status==="exact"?(q.decision==="UNSAT"?"fixed":"variable"):"UNKNOWN",decision:{...q,assumptions:[-l]}});
    }
    return {status:"observed",source:bind(s),witness:witness.slice(),probes,ledger:h.checkpoint(),admissionWork:h.verificationWork};
  }
  function verifyProbes(s,r,limit=20000000){
    try{
      if(r?.source!==bind(s)||r.status!=="observed"||!Array.isArray(r.witness)||r.witness.length!==s.n||!r.witness.every(b=>b===0||b===1)||!s.clauses.every(c=>c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0)))||!G.verifyLedger(s,r.ledger,limit)||!Array.isArray(r.probes)||r.probes.length>s.n)return false;
      const seen=new Set();
      for(const p of r.probes){const v=Math.abs(p.l);if(!Number.isInteger(v)||v<1||v>s.n||seen.has(v)||r.witness[v-1]!==Number(p.l>0)||!same(p.decision?.assumptions,[-p.l]))return false;seen.add(v);
        if(p.status==="UNKNOWN"){if(p.decision.status==="exact")return false;continue;}
        if(!["fixed","variable"].includes(p.status)||p.decision.decision!==(p.status==="fixed"?"UNSAT":"SAT")||!G.verifyDecision(s,r.ledger,p.decision,limit))return false;
      }return true;
    }catch{return false;}
  }

  // Independent observers receive a source restricted by an exhaustive
  // coordinate partition. No receipt is authoritative until replayed.
  function partition(s,coordinates){
    if(!valid(s)||!Array.isArray(coordinates)||coordinates.length>8||new Set(coordinates).size!==coordinates.length||!coordinates.every(v=>Number.isInteger(v)&&v>=1&&v<=s.n)||s.clauses.length+coordinates.length>50000)throw Error("partition");
    return Array.from({length:2**coordinates.length},(_,lane)=>{
      const assumptions=coordinates.map((v,i)=>lane>>i&1?v:-v);
      return {lane,assumptions,source:{kind:"cnf",n:s.n,clauses:[...s.clauses.map(c=>c.slice()),...assumptions.map(l=>[l])]}};
    });
  }
  function coalesce(s,coordinates,receipts,{verification=20000000}={}){
    try{
      if(!budget(verification,20000000))return null;
      const lanes=partition(s,coordinates);
      if(!Array.isArray(receipts)||receipts.length!==lanes.length)return null;
      const by=new Map();let work=0,upper=0n,frontierCount=0,cubes=[];
      for(const e of receipts){
        if(!Number.isInteger(e?.lane)||e.lane<0||e.lane>=lanes.length||by.has(e.lane))return null;
        const audit={};if(!verify(lanes[e.lane].source,e.receipt,{verification:verification-work},audit))return null;
        work+=audit.work;by.set(e.lane,e.receipt.geometry);
      }
      for(const {lane} of lanes){const g=by.get(lane);cubes.push(...g.cubes);const cap=1n<<BigInt(s.n-coordinates.length);upper+=BigInt(g.upper)<cap?BigInt(g.upper):cap;frontierCount+=g.frontierCount;}
      const out=summary(s.n,cubes,[]);
      return {...out,status:frontierCount?"partial":"exact",count:frontierCount?null:out.count,upper:String(upper),backbone:frontierCount?null:out.backbone,frontierCount,verificationWork:work};
    }catch{return null;}
  }
  return {discover,verify,probeBackbone,verifyProbes,partition,coalesce};
}
module.exports=makeGeometry(require('./ground_memory.js'));
