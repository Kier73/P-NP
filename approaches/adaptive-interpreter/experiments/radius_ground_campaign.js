const R=require('../src/radius_ground.js'),H=require('../src/residual_potential.js'),P=require('../src/intention_portfolio.js'),T=require('../evidence/SG-035-targets.json');
function campaign(R,H,P,T){
 const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x)),holds=(s,w)=>s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0))),dist=(a,b)=>a.reduce((z,x,i)=>z+Number(x!==b[i]),0);
 let seed=3503501;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const diff={sources:128,decisions:0,SAT:0,EXCLUDED:0,UNKNOWN:0,tamper:0,inequalityModels:0};
 for(let i=0;i<128;i++){
  const n=3+rnd(5),s={kind:"cnf",n,clauses:[]},center=Array.from({length:n},()=>rnd(2));
  for(let j=0;j<n*(i%5);j++)s.clauses.push(Array.from({length:1+rnd(3)},()=>{let v=1+rnd(n);return rnd(2)?v:-v;}));
  if(i%11===0)s.clauses.push([]);if(i%13===0)s.clauses.push([1,-1,1]);if(i%17===0)s.clauses.push([1,1]);
  const models=[];for(let u=0;u<2**n;u++){const w=Array.from({length:n},(_,j)=>u>>j&1);if(holds(s,w))models.push(w);}
  for(const k of [0,Math.min(n,2),n]){
   const expected=models.some(w=>dist(center,w)<=k)?"SAT":"EXCLUDED",r=R.run(s,center,k);ok(r.metrics.total<=P.cap(s),"cap");
   if(r.status==="UNKNOWN"){diff.UNKNOWN++;continue;}
   ok(r.status===expected&&R.verify(s,r),"radius oracle");diff.decisions++;diff[r.status]++;
   const b=copy(r);if(r.status==="SAT"){b.witness=[];}else{b.lower++;const q=R.inequality(s,r);ok(q.status==="consequence","translation");for(const w of models){ok(w.reduce((z,x,j)=>z+x*q.coefficients[j],0)>=q.rhs,"inequality entailment");diff.inequalityModels++;}}
   ok(!R.verify(s,b),"tamper");diff.tamper++;
  }
 }
 // A known satisfiable formula can exclude a radius. Reject an incomplete
 // split, a forged packing, or an attempt to convert a SAT receipt.
 const s={kind:"cnf",n:3,clauses:[[1,2],[3]]},a=[0,0,0];
 const r=R.run(s,a,1);ok(r.status==="EXCLUDED"&&R.verify(s,r),"packing fixture");
 let q=copy(r);q.proof.clauses=[0,0];ok(!R.verify(s,q),"overlap");diff.tamper++;
 const t={kind:"cnf",n:3,clauses:[[1,2],[-1,3],[-2,3]]},r2=R.run(t,a,1);ok(r2.status==="EXCLUDED"&&r2.proof.kind==="branch","branch fixture");
 q=copy(r2);q.proof.children.pop();ok(!R.verify(t,q),"missing branch");diff.tamper++;
 ok(R.run(s,a,0,{work:0}).status==="UNKNOWN","zero");
 const targets=[];
 for(const t of T.targets){
  const s=t.source,B=P.cap(s),pilot=H.repair(s,Math.floor(B/4));ok(pilot.phase&&pilot.status==="UNKNOWN","target pilot");
  const rows=[],radii=[Math.floor(Math.log2(P.length(s))),16,20,24,28,32];let best=null;
  for(const radius of radii){
   const r=R.run(s,pilot.phase,radius,{work:B-pilot.metrics.work}),row={radius,status:r.status,reason:r.reason??null,lower:r.lower??null,metrics:r.metrics,total:pilot.metrics.work+r.metrics.total};
   ok(row.total<=B,"target budget");
   if(r.status!=="UNKNOWN")ok(R.verify(s,r),"target replay");
   if(r.status==="EXCLUDED"){const i=R.inequality(s,r);ok(i.status==="consequence","target inequality");best={radius,lower:r.lower,coefficients:i.coefficients,rhs:i.rhs,consumerReplay:i.work};}
   if(r.status==="SAT")row.witness=r.witness;
   rows.push(row);if(r.status!=="EXCLUDED")break;
  }
  targets.push({n:t.n,j:t.j,cap:B,center:pilot.phase,repair:pilot.metrics,rows,best});
 }
 return {seed:3503501,diff,targets};
}
console.log(JSON.stringify(campaign(R,H,P,T),null,2));
