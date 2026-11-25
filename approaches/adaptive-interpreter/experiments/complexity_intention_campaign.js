const H=require('../src/complexity_intention.js'),saved=require('../evidence/projection-residuals.json');
function campaign(H,saved){
 const ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),copy=x=>JSON.parse(JSON.stringify(x));
 const holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 const oracle=s=>{for(let k=0;k<2**s.n;k++){let w=Array.from({length:s.n},(_,i)=>k>>i&1);if(holds(s,w))return w;}return null;};
 const stat=r=>({status:r.status,reason:r.reason??null,metrics:r.metrics,remaining:r.remaining?.length??null,blockers:r.blockers?.length??null});
 const universal=[];
 for(const [n,width,routes] of [[2,1,["forward"]],[3,2,["forward"]],[4,2,["forward"]],[4,2,["forward","reverse"]],[4,3,["forward"]],[5,3,["forward"]]]){
  const r=H.inspect(n,{width,routes},{work:2000000,verification:10000000});
  if(r.status!=="UNKNOWN")ok(H.verify(r),"universal replay");
  const row={n,width,routes,formulaMasks:String(1n<<BigInt(H.universe(n).length)),...stat(r)};
  if(r.status==="counterexample"){const m=H.minimize(r);ok(H.verify(m),"minimize");row.counterexample={source:m.source,witness:m.witness,generated:m.generated,routes:m.routes};}
  universal.push(row);
 }
 ok(universal[0].status==="finite-certified"&&universal[1].status==="finite-certified"&&universal[2].status==="counterexample"&&universal[3].status==="counterexample","universal control");
 const direct=[];for(let width=1;width<=3;width++){
  const g=H.obstruction(width,["forward"]),r=H.counterexample(g.source,g.witness,{width,routes:["forward"]});
  ok(r.status==="counterexample"&&H.verify(r),"explicit counterexample");
  const a=H.navigate(g.source,{width});ok(a.status==="SAT"&&H.verifyNavigation(g.source,a),"adaptive recovers");
  const family=H.obstruction(width,["forward","reverse","odd-first","even-first"]),rows=[];
  for(const policy of ["forward","reverse","odd-first","even-first","adaptive"]){
   const q=H.navigate(family.source,{width,policy});ok(H.verifyNavigation(family.source,q),"family replay");ok(q.status===(policy==="adaptive"?"SAT":"UNKNOWN"),"family status");rows.push({policy,...stat(q)});
  }
  const blocked=H.allBlocked(width),b=H.navigate(blocked.source,{width});ok(holds(blocked.source,blocked.witness)&&b.status==="UNKNOWN"&&H.verifyNavigation(blocked.source,b),"all blocked");
  direct.push({width,counterexample:{source:r.source,witness:r.witness,generated:r.generated,routes:r.routes},adaptive:stat(a),routeFamily:{source:family.source,pivots:family.pivots,witness:family.witness,rows},blocked:{source:blocked.source,witness:blocked.witness,...stat(b),obligations:b.blockers}});
 }
 let seed=31031,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const differential={sources:0,exactSAT:0,exactUNSAT:0,frontiers:0,circuitChecks:0,tamper:0};
 for(let i=0;i<96;i++){
  const n=3+rnd(4),s={kind:"cnf",n,clauses:[]};for(let j=0;j<n*(i%4);j++){const c=[];for(let k=0;k<3;k++){const v=1+rnd(n);c.push(rnd(2)?v:-v);}s.clauses.push(c);}if(i%11===0)s.clauses.push([]);
  const w=oracle(s),r=H.navigate(s,{width:3});
  ok(H.verifyNavigation(s,r),"navigation replay "+i+" "+r.reason);
  if(r.status==="SAT"){ok(w&&holds(s,r.witness),"SAT oracle");differential.exactSAT++;}
  else if(r.status==="UNSAT"){ok(!w,"UNSAT oracle");differential.exactUNSAT++;}
  else {ok(r.reason==="wide-resolvent-frontier","frontier");differential.frontiers++;}
  const bad=copy(r);if(r.status==="UNKNOWN")bad.blockers.pop();else if(r.status==="SAT")bad.witness=[];else bad.residual=[];ok(!H.verifyNavigation(s,bad),"altered receipt");differential.tamper++;
  if(n<=4){
   const g=H.apply(s,{width:3,routes:["forward"]});
   ok(g.status===(w?"SAT":"NO-CANDIDATE"),"complete dimension oracle");
   differential.circuitChecks++;
  }
  differential.sources++;
 }
 const dense=[];for(let i=0;i<saved.records.length;i++){
  const s=saved.records[i].source,r=H.navigate(s,{width:3,work:1000000});
  ok(r.status==="UNKNOWN"&&r.reason==="wide-resolvent-frontier"&&H.verifyNavigation(s,r),"dense frontier "+i);
  const bad=copy(r);bad.blockers[0].resolvent.pop();ok(!H.verifyNavigation(s,bad),"dense forgery");differential.tamper++;
  dense.push({i,n:s.n,clauses:s.clauses.length,...stat(r),firstObligation:r.blockers[0],receipt:r});
 }
 const r=H.inspect(4,{width:2,routes:["forward"]},{work:2000000}),bad=copy(r);bad.generated[0]^=1;ok(!H.verify(bad),"forged circuit witness");differential.tamper++;
 const refused=H.compile(5,{width:3,routes:["forward"],factor:1,degree:1});ok(refused.status==="UNKNOWN"&&refused.reason==="construction-cap","fixed construction cap");
 return {universal,direct,differential,dense,refused};
}
console.log(JSON.stringify(campaign(H,saved),null,2));
