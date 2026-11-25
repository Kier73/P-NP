const Q=require('../src/canonical_fiber.js'),O=require('../src/quotient_obstruction.js'),saved=require('../evidence/projection-residuals.json'),prev=require('../evidence/SG-031-factored.json');
function campaign(Q,O,saved,prev){
 const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
 const holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 const oracle=s=>{for(let k=0;k<2**s.n;k++){let w=Array.from({length:s.n},(_,i)=>k>>i&1);if(holds(s,w))return true;}return false;};
 const stat=r=>({status:r.status,reason:r.reason??null,admission:r.admission??(r.status==="UNKNOWN"?null:"structural"),metrics:r.metrics});
 let seed=32032,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const diff={sources:96,observations:0,SAT:0,UNSAT:0,unknown:0,tamper:0};
 for(let i=0;i<96;i++){const n=3+rnd(5),s={kind:"cnf",n,clauses:[]};for(let j=0;j<n*(i%4);j++){let c=[];for(let k=0;k<3;k++){let v=1+rnd(n);c.push(rnd(2)?v:-v);}s.clauses.push(c);}if(i%11===0)s.clauses.push([]);
  const expected=oracle(s);for(const options of [{policy:"min-degree"},{policy:"min-fill",joinPolicy:"support"},{policy:"forward",joinFirst:true},{policy:"occurrence",admission:"decision"}]){
   const r=Q.run(s,options);diff.observations++;
   if(r.status==="UNKNOWN"){diff.unknown++;continue;}
   ok(r.status===(expected?"SAT":"UNSAT")&&Q.verifyDecision(s,r),"oracle "+i);diff[r.status]++;
   if(r.admission==="decision"){ok(!Q.verify(s,r),"scope distinction");let b=copy(r);b.witness=[];ok(!Q.verifyDecision(s,b),"bad witness");}
   else{ok(Q.verify(s,r),"structure");let b=copy(r);b.initial.push(0);ok(!Q.verify(s,b),"bad structure");}
   diff.tamper++;
  }
 }
 const dense=[];for(let i=0;i<saved.records.length;i++){
  const s=saved.records[i].source,work=Math.min(3000000,Q.contract(s)),policies={};
  for(const [name,options] of [["forward",{policy:"forward"}],["occurrence",{policy:"occurrence"}],["minDegree",{policy:"min-degree"}],["minFillSupport",{policy:"min-fill",joinPolicy:"support",admission:"decision"}]]){
   const r=Q.run(s,{...options,work});if(r.status!=="UNKNOWN")ok(Q.verifyDecision(s,r)&&r.metrics.total<=work,"dense");
   policies[name]={...stat(r),...(r.status==="SAT"?{witness:r.witness}:{})};
  }
  const exact=Object.values(policies).filter(r=>r.status!=="UNKNOWN");ok(new Set(exact.map(r=>r.status)).size<=1,"disagreement");dense.push({i,n:s.n,work,prior:prev.dense[i],policies});
 }
 // The two decision-only successes are not reusable structural receipts.
 const decisionControls=[];for(const i of [4,5]){const s=saved.records[i].source,r=Q.run(s,{policy:"min-fill",joinPolicy:"support",work:3000000});decisionControls.push({i,...stat(r)});}
 const equality=[];for(const k of [4,8,12,16,24,48]){const s={kind:"cnf",n:2*k,clauses:Array.from({length:k},(_,i)=>[[-i-1,i+k+1],[i+1,-i-k-1]]).flat()},row={pairs:k,n:s.n,residualFunctions:String(1n<<BigInt(k)),wholeDiagramNodes:String(3n*((1n<<BigInt(k))-1n)),policies:{}};for(const [name,options] of [["local",{policy:"forward"}],["whole",{policy:"forward",joinFirst:true}],["reorderedWhole",{policy:"min-degree",joinFirst:true}]]){
  const r=Q.run(s,options);if(r.status!=="UNKNOWN")ok(r.status==="SAT"&&Q.verify(s,r),"equality");row.policies[name]=stat(r);
 }equality.push(row);}
 const grids=[];for(const k of [8,16,32,64]){const s=O.grid(k),orders={row:Array.from({length:s.n/2},(_,i)=>i+1),checker:Array.from({length:s.n},(_,i)=>i+1).filter(v=>(Math.floor((v-1)/k)+(v-1)%k)%2===0)};let random=Array.from({length:s.n},(_,i)=>i+1);for(let i=random.length-1;i>0;i--){const j=rnd(i+1);[random[i],random[j]]=[random[j],random[i]];}orders.random=random.slice(0,s.n/2);
  const cuts={};for(const [name,prefix] of Object.entries(orders)){const r=O.cut(s,prefix);ok(O.verify(s,r),"cut");const bad=copy(r);bad.lower="0";ok(!O.verify(s,bad),"bad lower");diff.tamper++;cuts[name]={crossing:r.crossing,matching:r.matching.length,lower:r.lower};}
  grids.push({k,n:s.n,clauses:s.clauses.length,cuts,universalLower:String(1n<<BigInt(Math.ceil(k/160))),zeroWitness:holds(s,Array(s.n).fill(0))});
 }
 return {diff,dense,decisionControls,equality,grids};
}
console.log(JSON.stringify(campaign(Q,O,saved,prev),null,2));
