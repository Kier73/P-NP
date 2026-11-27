const A=require('../src/language_obstruction.js'),F=require('../src/algorithm_formation.js'),H=require('../src/residual_potential.js'),P=require('../src/intention_portfolio.js'),T=require('../evidence/SG-035-targets.json');
function campaign(A,F,H,P,T){
 const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x)),holds=(s,w)=>s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 let seed=3603601;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const diff={sources:128,decisions:0,SAT:0,UNSAT:0,UNKNOWN:0,translationAssignments:0,obstructionTests:0,tamper:0};
 for(let i=0;i<128;i++){
  const n=3+rnd(5),s={kind:"cnf",n,clauses:[]};
  for(let j=0;j<n*(i%6);j++)s.clauses.push(Array.from({length:1+rnd(3)},()=>{let v=1+rnd(n);return rnd(2)?v:-v;}));
  if(i%11===0)s.clauses.push([]);if(i%13===0)s.clauses.push([1,-1,1]);if(i%17===0)s.clauses.push([1,1]);
  let sat=false,models=[];for(let u=0;u<2**n;u++){const w=Array.from({length:n},(_,j)=>u>>j&1);models.push(w);if(holds(s,w))sat=true;}
  const t=F.contract(s);ok(t.status==="translated"&&F.verifyTranslation(s,t),"translate");for(const w of models){ok(holds(s,w)===holds(t.reduced,w),"equivalence");diff.translationAssignments++;}
  for(const mode of ["direct","formed"]){const r=mode==="direct"?A.run(s):F.run(s,{pilot:false,routeExcluded:false});const verify=mode==="direct"?A.verify:F.verify;ok((r.metrics.total??r.metrics.work)<=P.cap(s),"budget");
   if(r.status==="UNKNOWN"){diff.UNKNOWN++;continue;}ok(r.status===(sat?"SAT":"UNSAT")&&verify(s,r),"oracle "+i+"/"+mode);diff.decisions++;diff[r.status]++;
   const bad=copy(r);bad.source+="!";ok(!verify(s,bad),"source tamper");diff.tamper++;
   if(r.status==="SAT"){const b=copy(r);b.witness=[];ok(!verify(s,b),"witness tamper");diff.tamper++;}
   else{const b=copy(r);const q=b.method==="consensus-horn"?b.decision:b;q.fibers.pop();ok(!verify(s,b),"missing fiber");diff.tamper++;}
  }
  const q=A.run(s,{mode:"packing"});if(q.status==="OBSTRUCTION"){
   ok(A.verify(s,q),"packing replay");let min=n;
   // Exact enumeration of deletion masks AND coordinate renaming masks.
   // Small source only; independent brute force of algorithm space.
   for(let mask=0;mask<2**n;mask++){const k=Array.from({length:n},(_,i)=>mask>>i&1).reduce((a,b)=>a+b,0);if(k>=min)continue;
    for(let signs=0;signs<2**n;signs++){if(s.clauses.every(raw=>{const c=[...new Set(raw)];if(c.some(l=>c.includes(-l)))return true;return c.filter(l=>!(mask>>(Math.abs(l)-1)&1)&&((l>0)!==Boolean(signs>>(Math.abs(l)-1)&1))).length<=1;})){min=k;break;}}
   }
   ok(q.lower<=min,"packing lower");diff.obstructionTests++;let b=copy(q);b.cores[0].paths[0][0].id=-1;ok(!A.verify(s,b),"core tamper");diff.tamper++;
  }
 }
 function family(k,unsat){const c=2*k+1,clauses=[];for(let i=1;i<=k;i++){let a=2*i-1,b=2*i;for(let x of [a,-a])for(let y of [b,-b])clauses.push([x,y,c]);}if(unsat)clauses.push([-c]);return {kind:"cnf",n:c,clauses};}
 function conceal(s){const perm=Array.from({length:s.n},(_,i)=>i+1),sign=perm.map(()=>rnd(2)?1:-1);for(let i=perm.length-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}const clauses=s.clauses.map(c=>c.map(l=>Math.sign(l)*sign[Math.abs(l)-1]*perm[Math.abs(l)-1]));for(let i=clauses.length-1;i>0;i--){let j=rnd(i+1);[clauses[i],clauses[j]]=[clauses[j],clauses[i]];}return {kind:"cnf",n:s.n,clauses};}
 const controls=[];
 for(const k of [1,4,12,32,128,512])for(const unsat of [false,true]){const s=conceal(family(k,unsat)),r=F.run(s,{pilot:false,routeExcluded:false}),a=A.run(s),old=H.run(s);ok(r.status===(unsat?"UNSAT":"SAT")&&F.verify(s,r)&&F.verifyTranslation(s,r.translation),"hidden family");ok(r.translation.reduced.clauses.length===1,"contraction");ok((r.backdoor??r.decision.backdoor).length===0,"no backdoor");
 const b=copy(r.translation);b.steps[0].pivot=0;ok(!F.verifyTranslation(s,b),"translation forgery");diff.tamper++;
 controls.push({k,n:s.n,unsat,formation:{status:r.status,work:r.metrics.work,contractions:r.translation.steps.length,backdoor:0,attempts:r.metrics.attempts},direct:{status:a.status,reason:a.reason??null,work:a.metrics.total,backdoor:a.backdoor?.length??null},prior:{status:old.status,work:old.metrics.work}});
 }
 // End-to-end failure-triggered default route on a concealed UNSAT family.
 const s=conceal(family(64,true)),r=F.run(s,{routeExcluded:false});ok(r.status==="UNSAT"&&r.metrics.attempts[0].status==="UNKNOWN"&&r.method==="consensus-horn"&&F.verify(s,r),"automatic trigger");
 const trigger={status:r.status,work:r.metrics.work,attempts:r.metrics.attempts};
 const targets=[];
 for(const t of T.targets){const s=t.source,a=A.run(s,{mode:"packing"}),r=F.run(s,{routeExcluded:false});ok(a.status==="OBSTRUCTION"&&A.verify(s,a)&&r.status==="UNKNOWN"&&r.reason==="language-excluded"&&F.verifyFailure(s,r),"dense targets");const b=copy(a);b.cores[1]=b.cores[0];ok(!A.verify(s,b),"overlap forgery");diff.tamper++;const g=copy(r);g.gate.lower++;ok(!F.verifyFailure(s,g),"gate forgery");diff.tamper++;
 targets.push({n:t.n,j:t.j,packing:{lower:a.lower,cores:a.cores,metrics:a.metrics},formation:{status:r.status,reason:r.reason,metrics:r.metrics,translation:r.translationMetrics,gate:{lower:r.gate.lower,cores:r.gate.cores,metrics:r.gate.metrics}}});}
 ok(F.run({kind:"cnf",n:1,clauses:[[1]]},{work:0}).status==="UNKNOWN","zero budget");
 return {seed:3603601,diff,controls,trigger,targets};
}
console.log(JSON.stringify(campaign(A,F,H,P,T),null,2));
