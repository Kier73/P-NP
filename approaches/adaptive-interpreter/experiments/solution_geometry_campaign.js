const G=require('../src/solution_geometry.js'),saved=require('../evidence/projection-residuals.json'),prev=require('../evidence/SG-025.json');
function campaign(G,saved,prev){
 const ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=x=>JSON.parse(JSON.stringify(x));
 const sat=(s,w)=>s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 const witness=(n,k)=>Array.from({length:n},(_,i)=>k>>i&1);
 const summarize=r=>({status:r.status,count:r.geometry?.count??null,lower:r.geometry?.lower??null,upper:r.geometry?.upper??null,cubes:r.geometry?.cubes.length??null,backbone:r.geometry?.backbone??null,frontiers:r.geometry?.frontierCount??null,metrics:r.metrics,admissionWork:r.admissionWork,verificationWork:r.verificationWork});
 let seed=26026,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},diff={cases:0,policies:0,tamper:0,geometryWork:0,orderedWork:0,geometryCubes:0,orderedCubes:0};
 for(let i=0;i<100;i++){
  const n=3+rnd(6),s={kind:"cnf",n,clauses:[]};
  for(let j=0;j<2*n;j++){let c=[];for(let k=0;k<3;k++)c.push((rnd(2)?1:-1)*(1+rnd(n)));s.clauses.push(c)}
  if(i%13===0)s.clauses.push([]);
  const expected=[];for(let j=0;j<2**n;j++){const w=witness(n,j);if(sat(s,w))expected.push(w);}
  const backbone=expected.length?expected[0].flatMap((b,v)=>expected.every(w=>w[v]===b)?[b?v+1:-v-1]:[]):null;
  for(const policy of ["geometry","ordered"]){
   const r=G.discover(s,{policy});ok(G.verify(s,r)&&r.status==="exact"&&r.geometry.count===String(expected.length)&&same(r.geometry.backbone,backbone),"differential");
   for(let j=0;j<2**n;j++){const w=witness(n,j);let k=r.geometry.cubes.filter(a=>a.every(l=>w[Math.abs(l)-1]===Number(l>0))).length;ok(k===Number(sat(s,w)),"partition differential");}
   diff.policies++;diff[policy+"Work"]+=r.metrics.work;diff[policy+"Cubes"]+=r.geometry.cubes.length;
   let bad=clone(r);bad.geometry.lower=String(BigInt(r.geometry.lower)+1n);ok(!G.verify(s,bad),"count corruption");diff.tamper++;
   bad=clone(r);bad.nodes.push({op:"cube"});ok(!G.verify(s,bad),"unreachable node");diff.tamper++;
  }diff.cases++;
 }
 const large={kind:"cnf",n:103,clauses:[[1,2],[-1,2],[3]]},r=G.discover(large);
 ok(G.verify(large,r)&&r.geometry.count===String(1n<<101n)&&same(r.geometry.backbone,[2,3]),"large");
 const partial=G.discover(large,{work:0});ok(G.verify(large,partial)&&partial.geometry.count===null&&partial.geometry.lower==="0","partial");
 const bad=clone(r);bad.nodes[0]={op:"cube"};ok(!G.verify(large,bad),"false cube");diff.tamper++;
 const controlled={kind:"cnf",n:8,clauses:[[1,2],[-1,3],[4],[-4,5]]};
 const lanes=G.partition(controlled,[1,2,8]),receipts=lanes.map(x=>({lane:x.lane,receipt:G.discover(x.source)})).reverse();
 const merged=G.coalesce(controlled,[1,2,8],receipts),whole=G.discover(controlled);
 ok(merged&&merged.status==="exact"&&merged.count===whole.geometry.count&&same(merged.backbone,whole.geometry.backbone),"coalescence");
 ok(!G.coalesce(controlled,[1,2,8],receipts.slice(1)),"omission");ok(!G.coalesce(controlled,[1,2,8],[receipts[1],...receipts.slice(1)]),"duplicate");ok(!G.coalesce(controlled,[2,1,8],receipts),"wrong manifest");
 const partialReceipts=receipts.map(e=>e.lane===1?{lane:1,receipt:G.discover(lanes[1].source,{work:0})}:e);
 const joinedPartial=G.coalesce(controlled,[1,2,8],partialReceipts);
 ok(joinedPartial?.status==="partial"&&BigInt(joinedPartial.lower)<=BigInt(merged.count)&&BigInt(joinedPartial.upper)>=BigInt(merged.count)&&BigInt(joinedPartial.upper)<=1n<<BigInt(controlled.n),"partial coalescence");
 const probeSource={kind:"cnf",n:3,clauses:[[1,2],[-1,2],[3]]};
 const probes=G.probeBackbone(probeSource,[1,1,1],[1,2,3]);
 ok(G.verifyProbes(probeSource,probes)&&same(probes.probes.map(x=>x.status),["variable","fixed","fixed"]),"probe truth");
 const forged=clone(probes);forged.probes[0].status="fixed";ok(!G.verifyProbes(probeSource,forged),"forged probe");
 const records=[];
 for(let i=0;i<saved.records.length;i++){
  const {source:s,witness:w}=saved.records[i],plain=G.discover(s,{work:1000000,nodeCap:10000}),prior=prev.records[i];
  ok(G.verify(s,plain),"plain corpus");
  if(prior.refined.count!==null){const n=BigInt(prior.refined.count);ok(BigInt(plain.geometry.lower)<=n&&BigInt(plain.geometry.upper)>=n,"prior count bounds");}
  let refined=null,active=null;
  if(prior.certificate){
   const q=G.discover(s,{ledger:prior.certificate.ledger,work:5000000});
   ok(G.verify(s,q)&&q.status==="exact"&&q.geometry.count===prior.refined.count,"prior geometry");
   if(i===8)ok(q.geometry.cubes.length===1&&q.geometry.backbone.length===93&&q.geometry.count==="8","eight model cube");
   refined={...summarize(q),certificate:q};
  }
  if(i>=10&&Array.isArray(w)){
   const h=G.probeBackbone(s,w,[1,2,3,4],{work:100000,verification:2000000,learning:2000000});
   ok(G.verifyProbes(s,h),"planted probes");
   const q=G.discover(s,{ledger:h.ledger,work:1000000,nodeCap:10000});ok(G.verify(s,q),"planted refinement");
   active={probes:h.probes.map(x=>({l:x.l,status:x.status,work:x.decision.result?.metrics?.work??null,decisionVerification:x.decision.result?.verificationWork??null,learning:x.decision.learning??null})),ledgerClauses:h.ledger.clauses.length,refined:summarize(q)};
  }
  records.push({index:i,n:s.n,planted:saved.records[i].planted,plain:summarize(plain),refined,active});
 }
 return {diff,large:summarize(r),partial:summarize(partial),coalescence:{lanes:lanes.length,count:merged.count,cubes:merged.cubes.length,backbone:merged.backbone,verificationWork:merged.verificationWork,partial:{lower:joinedPartial.lower,upper:joinedPartial.upper},rejections:3},probeControl:probes.probes.map(x=>({l:x.l,status:x.status})),records};
}
console.log(JSON.stringify(campaign(G,saved,prev),null,2));
