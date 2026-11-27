// SG-037: exact routing from a source-certified compiler exclusion.
const F=require('../src/algorithm_formation.js'),P=require('../src/intention_portfolio.js');
function campaign(F,P){
 const ok=(v,m)=>{if(!v)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
 function family(k,unsat){
  const s={kind:"cnf",n:6*k+(unsat?3:0),clauses:[]};
  for(let j=0;j<k;j++){const a=6*j+1,b=a+1;
   for(const [t,[x,y]] of [[1,1],[1,-1],[-1,1],[-1,-1]].entries())
    s.clauses.push([x*a,y*b,a+2+t]);}
  // Exact negative source: x=y and y=z and x!=z, without local
  // complementary-clause consensus pairs.
  if(unsat){const x=6*k+1,y=x+1,z=x+2;
   s.clauses.push([-x,y],[x,-y],[-y,z],[y,-z],[x,z],[-x,-z]);}
  return s;
 }
 const results=[];
 for(const unsat of [false,true]){
  const s=family(12,unsat),legacy=F.run(s,{pilot:false,routeExcluded:false}),
        routed=F.run(s,{pilot:false}),audit={};
  ok(legacy.status==="UNKNOWN"&&legacy.reason==="language-excluded"&&F.verifyFailure(s,legacy),"legacy exclusion");
  ok(routed.status===(unsat?"UNSAT":"SAT")&&routed.method==="obstruction-portfolio"&&F.verify(s,routed,undefined,audit),"routed exact");
  const gate=routed.metrics.attempts.find(a=>a.method==="algorithm-space-gate");
  ok(routed.metrics.work<=P.cap(s)&&routed.gate.lower>gate.bound,"charge and gate");
  ok(routed.metrics.attempts.at(-1).method==="obstruction-routed-composed","route ledger");
  const badGate=copy(routed);badGate.gate.lower++;ok(!F.verify(s,badGate),"forged gate");
  const badSource=copy(routed);badSource.fallback.source+="!";ok(!F.verify(s,badSource),"forged source");
  if(unsat){const badProof=copy(routed);badProof.fallback.learned=[];ok(!F.verify(s,badProof),"forged refutation");}
  else{const badWitness=copy(routed);badWitness.fallback.witness=Array(s.n).fill(0);ok(!F.verify(s,badWitness),"forged witness");}
  results.push({kind:unsat?"UNSAT":"SAT",n:s.n,clauses:s.clauses.length,gateLower:routed.gate.lower,
   gateLimit:gate.bound,baselineWork:legacy.metrics.work,routedWork:routed.metrics.work,
   fallback:routed.fallback.method,fallbackWork:routed.metrics.attempts.at(-1).work,
   consumerVerificationWork:audit.work,controls:unsat?["gate","source","refutation"]:["gate","source","witness"]});
 }
 ok(F.run({kind:"cnf",n:1,clauses:[[1]]},{work:0}).status==="UNKNOWN","zero budget");
 let rejected=false;try{F.run(family(12,false),{routeExcluded:"yes"});}catch(e){rejected=e.message==="options";}
 ok(rejected,"invalid option");
 return {schema:"sg-037",results,zeroWork:"UNKNOWN",optionValidation:"rejected"};
}
console.log(JSON.stringify(campaign(F,P),null,2));
