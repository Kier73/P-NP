const H=require('../src/factored_intention.js'),saved=require('../evidence/projection-residuals.json');
function campaign(H,saved){
 const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
 const holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 const oracle=s=>{for(let k=0;k<2**s.n;k++){const w=Array.from({length:s.n},(_,i)=>k>>i&1);if(holds(s,w))return true;}return false;};
 const stat=r=>({status:r.status,reason:r.reason??null,metrics:r.metrics});
 let seed=31032,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const diff={sources:0,exactSAT:0,exactUNSAT:0,unknown:0,tamper:0};
 for(let i=0;i<96;i++){
  const n=3+rnd(5),s={kind:"cnf",n,clauses:[]};for(let j=0;j<n*(i%4);j++){let c=[];for(let k=0;k<3;k++){let v=1+rnd(n);c.push(rnd(2)?v:-v);}s.clauses.push(c);}if(i%11===0)s.clauses.push([]);
  const r=H.run(s),expected=oracle(s);if(r.status==="UNKNOWN")diff.unknown++;else{
   ok(H.verify(s,r)&&r.status===(expected?"SAT":"UNSAT"),"oracle "+i);
   diff[r.status==="SAT"?"exactSAT":"exactUNSAT"]++;
   const bad=copy(r);bad.root=1-r.root;ok(!H.verify(s,bad),"root forgery");diff.tamper++;
  }diff.sources++;
 }
 const fixture={kind:"cnf",n:5,clauses:[[1,2,3],[-1,4,5]]},controls=[];
 for(const policy of ["forward","occurrence"]){const r=H.run(fixture,{policy});ok(r.status==="SAT"&&H.verify(fixture,r),"factor fixture");controls.push({policy,...stat(r)});}
 const dense=[];for(let i=0;i<saved.records.length;i++){
  const s=saved.records[i].source,r=H.run(s,{work:Math.min(3000000,H.contract(s))});
  if(r.status!=="UNKNOWN")ok(H.verify(s,r)&&r.metrics.total<=Math.min(3000000,H.contract(s)),"dense exact");
  dense.push({i,n:s.n,length:H.length(s),labCap:Math.min(3000000,H.contract(s)),...stat(r),...(r.status==="SAT"?{witness:r.witness}:{})});
 }
 const refused=H.run(fixture,{work:1});ok(refused.status==="UNKNOWN","tiny budget");
 return {diff,controls,dense,refused:stat(refused)};
}
console.log(JSON.stringify(campaign(H,saved),null,2));
