// SG-037: preserved dense corpus against the automatically routed fallback.
const F=require('../src/algorithm_formation.js'),P=require('../src/intention_portfolio.js'),
      T=require('../evidence/SG-035-targets.json');
const ok=(x,m)=>{if(!x)throw Error(m)};
const targets=[];
for(const t of T.targets){
 const s=t.source,r=F.run(s),route=r.metrics.attempts.at(-1),baseline=r.metrics.work-route.work;
 ok(r.status==="UNKNOWN"&&r.reason==="language-excluded","no invented decision");
 ok(r.gate.status==="OBSTRUCTION"&&F.verifyFailure(s,r),"independent gate replay");
 ok(route.method==="obstruction-routed-composed"&&route.status==="UNKNOWN","attempted alternate language");
 ok(r.metrics.work<=P.cap(s)&&r.metrics.work>=route.work,"bounded sharing");
 targets.push({source:t.n+"/"+t.j,gate:r.gate.lower,baselineWork:baseline,
   fallbackWork:route.work,totalWork:r.metrics.work,cap:P.cap(s),
   status:r.status,reason:r.reason,fallbackStatus:route.status,fallbackReason:route.reason});
}
console.log(JSON.stringify({schema:"sg-037-dense",targets},null,2));
