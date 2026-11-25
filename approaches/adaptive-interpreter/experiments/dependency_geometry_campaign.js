const D=require('../src/dependency_geometry.js'),H=require('../src/generative_geometry.js'),saved=require('../evidence/projection-residuals.json'),prev=require('../evidence/SG-025.json');
function campaign(D,H,saved,prev){
 const ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=x=>JSON.parse(JSON.stringify(x));
 const vars=s=>Array.from({length:s.n},(_,i)=>i+1),sat=(s,w)=>s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 const enumerate=s=>Array.from({length:2**s.n},(_,k)=>vars(s).map((_,i)=>k>>i&1)).filter(w=>sat(s,w));
 const determines=(E,T,O)=>{let m=new Map();for(const w of E){const k=T.map(v=>w[v-1]).join(""),x=O.map(v=>w[v-1]).join("");if(m.has(k)&&m.get(k)!==x)return false;m.set(k,x);}return true;};
 const and=(s,a,b,z)=>s.clauses.push([-a,-b,z],[a,-z],[b,-z]),xor=(s,a,b,z)=>s.clauses.push([a,b,-z],[a,-b,z],[-a,b,z],[-a,-b,-z]),eq=(s,a,b)=>s.clauses.push([-a,b],[a,-b]);
 const stat=q=>({status:q.status,reason:q.reason??null,inputs:q.inputs??null,queries:q.queries?.length??null,work:q.metrics?.producerWork??q.decision?.metrics?.work??null,decisionVerification:q.metrics?.decisionVerification??q.decision?.verificationWork??null,admission:q.metrics?.admissionWork??q.admissionWork??null,replay:q.verificationWork??null,disagreements:q.queries?.filter(x=>x.status==="counterexample").map(x=>x.pair.difference)??null});
 const chart=r=>({status:r.status,reason:r.reason??null,count:r.count??null,lower:r.lower??null,upper:r.upper??null,dimension:r.key?.inputs.length??null,projectionClauses:r.projection?.projection.clauses.length??null,projectionWork:r.projection?.metrics.work??r.projectionMetrics?.work??null,coverWork:r.cover?.metrics.work??null,replay:r.verificationWork??null});
 let seed=28028,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const diff={sources:0,tests:0,discovery:0,determined:0,notDetermined:0,unknown:0,charts:0,roundTrips:0,wholeKeyTests:0,wholeKeyExact:0,contractedCharts:0,tamper:0};
 for(let i=0;i<100;i++){
  let n=3+rnd(5),s={kind:"cnf",n,clauses:[]};
  if(i%3===0){and(s,1,2,3);for(let j=4;j<=n;j++)if(rnd(2))and(s,j-2,j-1,j);else xor(s,j-2,j-1,j);if(i%6===0)s.clauses.push([n]);}
  else if(i%3===1){for(let j=0;j<n*2;j++){let c=[];for(let k=0;k<3;k++)c.push((rnd(2)?1:-1)*(1+rnd(n)));s.clauses.push(c)}}
  else{for(let j=1;j<n;j+=2)eq(s,j,j+1);if(i%5===0)s.clauses.push([]);}
  const E=enumerate(s),O=[n],pool=vars(s).filter(v=>v!==n),T=pool.filter(()=>rnd(2));
  const q=D.test(s,T,O);ok(D.verifyTest(s,q)&&q.status===(determines(E,T,O)?"determined":"counterexample"),"test "+i);diff.tests++;
  const d=D.discover(s,O,pool,{maxInputs:pool.length});ok(D.verify(s,d),"discover "+i);
  if(d.status==="determined"){ok(determines(E,d.inputs,O),"discovered dependency");diff.determined++;}
  else if(d.status==="not-determined"){ok(!determines(E,pool,O),"pool counterexample");diff.notDetermined++;}
  else diff.unknown++;
  diff.discovery++;
  const bad=clone(q);bad.status=q.status==="determined"?"counterexample":"determined";ok(!D.verifyTest(s,bad),"forged status");diff.tamper++;
  if(d.status==="determined"){
    const key=D.test(s,pool,O),r=D.compile(s,key);ok(r.status==="exact"&&D.verifyChart(s,r)&&r.count===String(E.length),"chart "+i);
    const h=D.admit(s,r),seen=new Set();ok(h.status==="admitted","admit");
    for(let j=0;j<E.length;j++){const w=h.unrank(String(j));ok(w&&sat(s,w)&&h.rank(w)===String(j),"navigation");seen.add(w.join(""));diff.roundTrips++;}
    ok(seen.size===E.length&&E.every(w=>seen.has(w.join("")))&&h.unrank(String(E.length))===null,"exact image");diff.charts++;
    const bad=clone(r);bad.count=String(BigInt(r.count)+1n);ok(!D.verifyChart(s,bad),"forged count");diff.tamper++;
  }
  const kd=D.discoverKey(s,{maxInputs:n});ok(D.verifyKeyDiscovery(s,kd),"whole key replay");diff.wholeKeyTests++;
  if(kd.status==="determined"){ok(determines(E,kd.inputs,vars(s)),"whole key truth");diff.wholeKeyExact++;const z=D.compile(s,kd.key,{unitContract:true});ok(D.verifyChart(s,z)&&z.status==="exact"&&z.count===String(E.length),"contracted chart");const h=D.admit(s,z);for(let j=0;j<E.length;j++){const w=h.unrank(String(j));ok(w&&sat(s,w)&&h.rank(w)===String(j),"contracted navigation");}diff.contractedCharts++;}
  diff.sources++;
 }
 const tests=[];
 function run(name,s,O,pool,T,expected,options={}){
  const d=D.discover(s,O,pool,{maxInputs:Math.min(pool.length,12),work:5000000,...options});ok(D.verify(s,d)&&d.status==="determined","control dependency "+name+" "+JSON.stringify(stat(d)));
  const key=D.test(s,T,vars(s).filter(v=>!T.includes(v)),{work:5000000}),r=D.compile(s,key);
  ok(D.verifyTest(s,key)&&key.status==="determined"&&D.verifyChart(s,r)&&r.status==="exact"&&r.count===String(expected),"control chart "+name+" "+JSON.stringify(chart(r)));
  const h=D.admit(s,r),ranks=[0n,expected/2n,expected-1n].filter(x=>x>=0n&&x<expected);
  for(const k of ranks){const w=h.unrank(String(k));ok(w&&sat(s,w)&&h.rank(w)===String(k),"control rank "+name);}
  const local=H.discover(s);tests.push({name,n:s.n,clauses:s.clauses.length,dependency:stat(d),key:stat(key),chart:chart(r),local:{status:local.status,definitions:local.gates?.length??null,free:local.free?.length??null,count:local.count??null},ranks:ranks.map(String)});
  return {d,key,r};
 }
 // A guarded equality where no exact local graph is visible within width 5:
 // every input pattern of six independent guard bits selects one implication.
 const hidden={kind:"cnf",n:8,clauses:[]};
 for(let k=0;k<64;k++){const guard=Array.from({length:6},(_,j)=>(k>>j&1)?-(j+3):j+3);hidden.clauses.push([-1,2,...guard],[1,-2,...guard]);}
 const h=run("guarded-hidden-equality",hidden,[2],[1,3,4,5,6,7,8],[1,3,4,5,6,7,8],128n);ok(h.d.inputs.includes(1),"hidden input");
 const nonlocal={kind:"cnf",n:6,clauses:[]};eq(nonlocal,1,3);xor(nonlocal,3,2,4);and(nonlocal,4,1,5);eq(nonlocal,5,6);
 run("nonlocal-mixed-chain",nonlocal,[6],[1,2],[1,2],4n);
 const partialDomain={kind:"cnf",n:4,clauses:[]};and(partialDomain,1,2,3);eq(partialDomain,3,4);partialDomain.clauses.push([1,2]);
 run("partial-domain",partialDomain,[4],[1,2],[1,2],3n);
 const high={kind:"cnf",n:130,clauses:[[-1,129],[1,-129],[-129,130],[129,-130]]};
 run("128-dimensional-key",high,[130],[1,2,3],[...Array.from({length:128},(_,i)=>i+1)],1n<<128n);
 // A multi-output key with more than twelve omitted coordinates exercises
 // the bounded OR-selector chain in the miter.
 const many={kind:"cnf",n:33,clauses:[]};for(let v=2;v<=33;v++)eq(many,1,v);
 run("multi-output-key",many,[33],[1],[1],2n);
 const fixed={kind:"cnf",n:2,clauses:[[1],[-2]]};
 run("empty-key",fixed,[1,2],[],[],1n);
 const empty={kind:"cnf",n:2,clauses:[[]]};
 run("empty-source-solution-space",empty,[1,2],[],[],0n);
 const negative={kind:"cnf",n:3,clauses:[]};
 const no=D.discover(negative,[3],[1,2]);ok(no.status==="not-determined"&&D.verify(negative,no),"pool negative");
 const refused=D.discover(negative,[3],[1,2],{work:0});ok(refused.status==="UNKNOWN"&&D.verify(negative,refused),"budget refusal");
 const bad=clone(h.d);bad.queries[0].pair.x[0]^=1;ok(!D.verify(hidden,bad),"pair forgery");diff.tamper++;
 const bad2=clone(h.r);bad2.key.inputs.pop();ok(!D.verifyChart(hidden,bad2),"key forgery");diff.tamper++;
 const dense=[];
 for(let i=0;i<saved.records.length;i++){
  const s=saved.records[i].source,O=[1],score=new Map();for(const c of s.clauses)if(c.some(l=>Math.abs(l)===1))for(const l of c){const v=Math.abs(l);if(v!==1)score.set(v,(score.get(v)||0)+1);}
  const pool=vars(s).filter(v=>v!==1).sort((a,b)=>(score.get(b)||0)-(score.get(a)||0)||a-b).slice(0,12);
  const r=D.discover(s,O,pool,{maxInputs:4,maxQueries:8,work:1000000});
  ok(D.verify(s,r),"dense replay "+i);
  const witnesses=new Set();for(const q of r.queries)if(q.pair){witnesses.add(q.pair.x.join(""));witnesses.add(q.pair.y.join(""));}
  dense.push({index:i,n:s.n,planted:saved.records[i].planted,pool,...stat(r),distinctWitnesses:witnesses.size});
 }
 const s=saved.records[8].source,ledger=prev.records[8].certificate.ledger,T=[50,82,83],O=vars(s).filter(v=>!T.includes(v));
 const key=D.test(s,T,O,{ledger,work:1000000});ok(D.verifyTest(s,key)&&key.status==="determined","learned eight-model key "+JSON.stringify(stat(key)));
 const r=D.compile(s,key,{projectionWork:5000000,coverWork:1000000});if(r.status==="exact"){ok(D.verifyChart(s,r)&&r.count==="8","learned count");const h=D.admit(s,r);for(let k=0;k<8;k++){const w=h.unrank(String(k));ok(w&&sat(s,w)&&h.rank(w)===String(k),"learned rank");}}
 const discovered=D.discoverKey(s,{ledger,work:5000000,maxInputs:8});
 ok(D.verifyKeyDiscovery(s,discovered)&&discovered.status==="determined"&&same(discovered.inputs,T),"automatic key");
 const z=D.compile(s,discovered.key,{unitContract:true});ok(D.verifyChart(s,z)&&z.status==="exact"&&z.count==="8"&&z.contraction.steps.length===93&&same(z.contraction.remaining,T),"contracted dense chart");
 const handle=D.admit(s,z),roundTrips=[];for(let k=0;k<8;k++){const w=handle.unrank(String(k));ok(w&&sat(s,w)&&handle.rank(w)===String(k),"contracted dense navigation");roundTrips.push({rank:String(k),witness:w});}
 const forged=clone(z);forged.contraction.steps[0].l*=-1;ok(!D.verifyChart(s,forged),"forged unit");diff.tamper++;
 const badKey=clone(discovered);badKey.inputs=[50,82];ok(!D.verifyKeyDiscovery(s,badKey),"forged discovered key");diff.tamper++;
 const broad=saved.records[11].source,expanded=D.discover(broad,[1],vars(broad).filter(v=>v!==1),{maxInputs:6,maxQueries:8,work:3000000});ok(D.verify(broad,expanded),"expanded pool replay");
 return {diff,tests,negative:stat(no),refused:stat(refused),dense,expandedPool:stat(expanded),learned:{key:stat(key),chart:chart(r),discovered:stat(discovered),contracted:{...chart(z),unitSteps:z.contraction.steps.length,contractionWork:z.contraction.work,remaining:z.contraction.remaining,roundTrips}}};
}
console.log(JSON.stringify(campaign(D,H,saved,prev),null,2));
