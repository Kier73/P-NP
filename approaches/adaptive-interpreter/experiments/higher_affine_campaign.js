// SG-040: certified higher-arity affine consequences and navigated quotient controls.
const F=require('../src/algorithm_formation.js'),H=require('../src/higher_affine_ground.js'),
      S=require('../src/symbolic_separator_ground.js'),P=require('../src/intention_portfolio.js'),
      T=require('../evidence/SG-035-targets.json');
function campaign(F,H,S,P,T){
 const check=(x,m)=>{if(!x)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
 const xor=(v,r,clauses)=>{for(let m=0;m<8;m++){
  const p=((m&1)+((m>>1)&1)+((m>>2)&1))&1;
  if(p!==r)clauses.push(v.map((x,i)=>m>>i&1?-x:x));
 }};
 function source(k,type){
  const X=6*k+1,Y=X+1,U=Y+1,V=U+1,extra=type==="negative"||type==="cycle"?6:0,
        clauses=[],n=V+extra;
  xor([X,U,V],0,clauses);xor([Y,U,V],type==="complement"?1:0,clauses);
  for(let j=0;j<k;j++){const a=6*j+1,b=a+1;
   for(const [t,[u,v]] of [[1,1],[1,-1],[-1,1],[-1,-1]].entries()){
    const g=a+2+t;clauses.push([u*a,v*b,g]);
    if(j)clauses.push([X,g],[Y,g]);
   }}
  if(type==="negative"){
   const z=V+1;
   for(let p=0;p<3;p++)clauses.push([z+2*p,z+2*p+1]);
   for(let h=0;h<2;h++)for(let a=0;a<3;a++)for(let b=a+1;b<3;b++)
    clauses.push([-(z+2*a+h),-(z+2*b+h)]);
   clauses.push([X,z],[Y,z]);
  }
  if(type==="cycle"){
   const a=V+1,b=a+1,c=b+1,d=c+1,e=d+1,f=e+1;
   xor([a,b,c],0,clauses);xor([a,b,d],0,clauses);
   xor([c,e,f],0,clauses);xor([d,e,f],1,clauses);
   clauses.push([X,a],[Y,a]);
  }
  return {kind:"cnf",n,clauses};
 }
 const tamper={gate:0,local:0,composition:0,quotient:0,plan:0,factor:0,witness:0,refutation:0,affineConflict:0};
 const controls=[];
 for(const type of ["positive","complement","negative","cycle"]){
  const s=source(12,type),old=F.run(s,{pilot:false,routePolicy:"symbolic-quotient"}),
        r=F.run(s,{pilot:false,routePolicy:"higher-affine"}),audit={},
        expectation=type==="positive"||type==="complement"?"SAT":"UNSAT";
  check(old.status==="UNKNOWN","prior language refused "+type);
  check(r.status===expectation&&r.method==="obstruction-higher-affine"&&F.verify(s,r,undefined,audit),"new exact "+type);
  check(r.metrics.work<=P.cap(s)&&r.gate.lower>r.metrics.attempts.find(x=>x.method==="algorithm-space-gate").bound,"qualified gate");
  const form=r.higher.formation,af={};check(H.verifyForm(s,form,undefined,af),"form checked");
  const b=copy(r);b.gate.lower++;check(!F.verify(s,b),"gate corruption");tamper.gate++;
  const local=copy(r);local.higher.formation.scan.rows[0].clauses[0]=-1;check(!F.verify(s,local),"local source corruption");tamper.local++;
  if(type!=="cycle"){
   const derived=copy(r);derived.higher.formation.derived.pairs[0].localRows.pop();check(!F.verify(s,derived),"forged XOR support");tamper.composition++;
   const quotient=copy(r);quotient.higher.formation.quotient.variableMap[0]++;check(!F.verify(s,quotient),"bad lifted coordinate");tamper.quotient++;
   const plan=copy(r);plan.higher.plan.selection.worst++;check(!F.verify(s,plan),"bad separator");tamper.plan++;
   const factor=copy(r);factor.higher.branches[0].components[0].proof.source+="corrupted";check(!F.verify(s,factor),"bad nested proof");tamper.factor++;
   if(expectation==="SAT"){const w=copy(r);w.higher.witness[0]^=1;check(!F.verify(s,w),"bad original witness");tamper.witness++;}
   else{const incomplete=copy(r);incomplete.higher.branches.pop();check(!F.verify(s,incomplete),"missing negative branch");tamper.refutation++;}
  }else{
   const conflict=copy(r);conflict.higher.formation.derived.conflict.localRows.pop();check(!F.verify(s,conflict),"forged XOR contradiction");tamper.affineConflict++;
  }
  controls.push({type,n:s.n,clauses:s.clauses.length,oldStatus:old.status,oldWork:old.metrics.work,
   status:r.status,work:r.metrics.work,stageWork:r.metrics.attempts.at(-1).work,gateLower:r.gate.lower,
   localRows:form.scan.rows.length,rank:form.derived?.rank??null,relations:form.derived?.pairs?.length??0,
   formation:form.status,quotientVariables:form.quotient?.quotient.n??null,selected:r.higher.plan?.selection?.pivot??null,
   largestFactor:r.higher.plan?.selection?.worst??null,
   checkedFactors:r.higher.branches?.map(b=>({value:b.value,status:b.status,count:b.components.length}))??[],
   consumerReplay:audit.work,formationReplay:af.work});
 }
 const scaling=[];
 for(const k of [24,48,96])for(const negative of [false,true]){
  const s=source(k,negative?"negative":"positive"),
        r=F.run(s,{pilot:false,routePolicy:"higher-affine"}),audit={};
  check(r.status===(negative?"UNSAT":"SAT")&&F.verify(s,r,undefined,audit),"scaled exact "+k);
  scaling.push({gadgets:k,goal:negative?"UNSAT":"SAT",n:s.n,clauses:s.clauses.length,status:r.status,
   work:r.metrics.work,cap:P.cap(s),consumerReplay:audit.work,
   checkedFactors:r.higher.branches.map(b=>b.components.length)});
 }
 const models={sources:0,originalModels:0,quotientModels:0,quotientAssignments:0,affineConflicts:0,localConflicts:0,formed:0,binaryEdges:0};
 let seed=400400;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const holds=(s,w)=>s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 for(let n=4;n<=7;n++)for(let t=0;t<25;t++){
  const s={kind:"cnf",n,clauses:[]};
  if(t%4!==3){xor([1,2,3],t%2,s.clauses);xor([1,2,4],(t>>1)%2,s.clauses);}
  if(t%13===0)xor([1,2,3],1^(t%2),s.clauses);
  for(let j=0;j<t%6;j++)s.clauses.push(Array.from({length:1+rnd(3)},()=>{const v=1+rnd(n);return rnd(2)?v:-v;}));
  const f=H.form(s),audit={};check(H.verifyForm(s,f,undefined,audit),"random proof qualification "+n+"/"+t);
  let original=0;for(let v=0;v<2**n;v++){const w=Array.from({length:n},(_,i)=>v>>i&1);original+=Number(holds(s,w));}
  models.originalModels+=original;
  if(["local-conflict","affine-conflict"].includes(f.status)){
   check(original===0,"false affine refutation");models[f.status==="local-conflict"?"localConflicts":"affineConflicts"]++;
  }else if(f.status==="formed"){
   let target=0;
   for(let v=0;v<2**f.quotient.quotient.n;v++){
    const w=Array.from({length:f.quotient.quotient.n},(_,i)=>v>>i&1),
          x=S.lift(f.quotient,w);
    check(holds(s,x)===holds(f.quotient.quotient,w),"lift truth mismatch "+n+"/"+t);
    target+=Number(holds(f.quotient.quotient,w));models.quotientAssignments++;
   }
   check(target===original,"model count transfer mismatch "+n+"/"+t);
   models.formed++;models.quotientModels+=target;models.binaryEdges+=f.derived.pairs.length;
  }else check(f.status==="no-binary-consequence","unknown affine state");
  models.sources++;
 }
 const dense=[];
 for(const t of T.targets){
  const s=t.source,base=F.run(s,{routeExcluded:false}),
        r=H.run(s,base.translation.reduced,base.gate,{work:P.cap(s)-base.metrics.work,maxCandidates:16}),audit={};
  check(r.status==="UNKNOWN"&&r.reason==="no-derived-binary-ground"&&H.verifyRefusal(s,base.translation.reduced,r,undefined,audit),"dense source refusal");
  dense.push({source:t.n+"/"+t.j,n:s.n,localScopes:r.formation.scan.scopeCount,localRows:r.formation.scan.rows.length,
   binaryConsequences:r.formation.derived.pairs.length,status:r.status,reason:r.reason,
   higherWork:r.metrics.work,totalWork:r.metrics.work+base.metrics.work,
   consumerReplay:audit.work,verifiedRefusal:true});
 }
 const z=source(12,"positive"),q=F.run(z,{pilot:false,routeExcluded:false}),
       zero=H.run(z,q.translation.reduced,q.gate,{work:0});
 check(zero.status==="UNKNOWN","zero-work source");
 let rejected=false;try{F.run(z,{routePolicy:"unproven-higher-language"});}catch(e){rejected=e.message==="options";}
 check(rejected,"unsupported route");
 return {schema:"sg-040",controls,scaling,tamper,models,dense,zeroWork:zero.status,invalidRoutePolicy:"rejected"};
}
console.log(JSON.stringify(campaign(F,H,S,P,T),null,2));
