// SG-038: source-checked conditional product navigation, adversarial controls and dense refusal.
const F=require('../src/algorithm_formation.js'),G=require('../src/conditional_product_ground.js'),
      P=require('../src/intention_portfolio.js'),T=require('../evidence/SG-035-targets.json');
function campaign(F,G,P,T){
 const ok=(v,m)=>{if(!v)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
 function family(k,unsat){
  const s={kind:"cnf",n:6*k+(unsat?3:0),clauses:[]};
  for(let i=0;i<k;i++){const a=6*i+1,b=a+1;
   for(const [j,[x,y]] of [[1,1],[1,-1],[-1,1],[-1,-1]].entries()){
    const g=a+2+j;s.clauses.push([x*a,y*b,g]);
    if(i>0)s.clauses.push([1,g]); // connected original source
   }}
  if(unsat){const x=6*k+1,y=x+1,z=x+2;
   s.clauses.push([-x,y],[x,-y],[-y,z],[y,-z],[x,z],[-x,-z],[1,x]);}
  return s;
 }
 function components(s){
  const p=Array.from({length:s.n+1},(_,i)=>i),find=a=>{while(p[a]!==a)a=p[a]=p[p[a]];return a};
  for(const c of s.clauses){const vs=[...new Set(c.map(Math.abs))];for(let i=1;i<vs.length;i++)p[find(vs[i])]=find(vs[0]);}
  return new Set(Array.from({length:s.n},(_,i)=>find(i+1))).size;
 }
 const controls=[],tamper={gate:0,plan:0,factor:0,witness:0,refutation:0};
 for(const unsat of [false,true]){
  const s=family(12,unsat),legacy=F.run(s,{pilot:false}),
        r=F.run(s,{pilot:false,routePolicy:"conditional-product"}),audit={};
  ok(components(s)===1,"original connected");
  ok(legacy.status===(unsat?"UNSAT":"SAT")&&F.verify(s,legacy),"legacy exact");
  ok(r.status===(unsat?"UNSAT":"SAT")&&r.method==="obstruction-conditional-product"&&F.verify(s,r,undefined,audit),"product exact");
  ok(r.section.plan.candidateCount===1&&r.section.plan.selection.worst<=6,"hot-start structural qualification");
  ok(r.metrics.work<=P.cap(s),"shared producer allowance");
  const gate=copy(r);gate.gate.lower++;ok(!F.verify(s,gate),"forged gate");tamper.gate++;
  const plan=copy(r);plan.section.plan.selection.worst++;ok(!F.verify(s,plan),"forged pivot plan");tamper.plan++;
  const factor=copy(r);factor.section.branches[0].components[0].proof.source+="!";ok(!F.verify(s,factor),"forged factor proof");tamper.factor++;
  if(unsat){const bad=copy(r);bad.section.branches.pop();ok(!F.verify(s,bad),"missing negative branch");tamper.refutation++;}
  else{const bad=copy(r);bad.section.witness[0]^=1;ok(!F.verify(s,bad),"forged witness");tamper.witness++;}
  controls.push({goal:unsat?"UNSAT":"SAT",n:s.n,clauses:s.clauses.length,sourceComponents:1,
   gateLower:r.gate.lower,gateBound:r.metrics.attempts.find(x=>x.method==="algorithm-space-gate").bound,
   pivotsExamined:r.section.plan.candidateCount,pivot:r.section.pivot,largestComponent:r.section.plan.selection.worst,
   branchSummary:r.section.branches.map(b=>({bit:b.bit,status:b.status,checkedComponents:b.components.length})),
   previousWork:legacy.metrics.work,conditionalWork:r.metrics.work,independentReplayWork:audit.work});
 }
 let seed=380380;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let assignments=0,partitions=0;
 for(let n=3;n<=7;n++)for(let i=0;i<14;i++){
  const s={kind:"cnf",n,clauses:[]};
  for(let j=0;j<2*n+3;j++)s.clauses.push(Array.from({length:1+rnd(3)},()=>{const v=1+rnd(n);return rnd(2)?v:-v;}));
  if(i%9===0)s.clauses.push([]);
  const v=1+rnd(n);
  for(let b=0;b<=1;b++){
   const t=G.partition(s,v,b);partitions++;
   for(let mask=0;mask<2**n;mask++){
    const w=Array.from({length:n},(_,j)=>(mask>>j)&1);if(w[v-1]!==b)continue;
    const original=s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
    const factored=!t.empty&&t.components.every(g=>g.source.clauses.every(c=>c.some(l=>w[g.variables[Math.abs(l)-1]-1]===Number(l>0))));
    ok(original===factored,"conditional identity "+n+"/"+i+"/"+v+"/"+b);
    assignments++;
   }
  }
 }
 const dense=[];
 for(const t of T.targets){
  const s=t.source,base=F.run(s,{routeExcluded:false}),r=G.run(s,base.translation.reduced,base.gate,
   {work:P.cap(s)-base.metrics.work,maxCandidates:16}),audit={};
  ok(r.status==="UNKNOWN"&&r.reason==="no-useful-section"&&G.verifyRefusal(s,base.translation.reduced,r,undefined,audit),"dense refusal");
  dense.push({source:t.n+"/"+t.j,originalVariables:s.n,obstructionLower:base.gate.lower,
   inspectedPivots:r.plan.candidateCount,largestResidual:r.plan.selection.worst,sourceActive:r.plan.active,
   planningWork:r.plan.work,sharedWork:base.metrics.work+r.metrics.work,verifiedRefusal:true});
 }
 const src=family(12,false),baseline=F.run(src,{pilot:false,routeExcluded:false}),
       zero=G.run(src,baseline.translation.reduced,baseline.gate,{work:0});
 ok(zero.status==="UNKNOWN","zero work");
 let rejected=false;try{F.run(src,{routePolicy:"unverified"});}catch(e){rejected=e.message==="options";}
 ok(rejected,"route policy validation");
 return {schema:"sg-038",controls,tamper,differential:{sources:70,partitions,assignments},dense,
  zeroWork:zero.status,invalidRoutePolicy:"rejected"};
}
console.log(JSON.stringify(campaign(F,G,P,T),null,2));
