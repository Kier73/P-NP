"use strict";
const {motion,verifyMotion}=require("../008/motion.js");
const {verifyQuotient,lift}=require("../008/quotient.js");
const {role,verifyRole}=require("../008/role.js");
const {reduce,replay,restore}=require("./reduce.js");
function continueMotion(s,prior,{cap=3000000}={}){
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isSafeInteger(prior.work)||prior.work<0||prior.work>cap)throw Error("cap");
 if(prior.status!=="UNKNOWN"){if(!verifyMotion(s,prior))throw Error("prior");return {status:prior.status,work:prior.work,prior,attempts:[],terminal:"prior",witness:prior.witness??null};}
 let current=s,work=prior.work;const attempts=[];
 const out=(status,extra={})=>({status,work,prior,attempts,...extra});
 for(const q of prior.history){if(q.status!=="QUOTIENT"||!verifyQuotient(current,q))throw Error("prior history");current=q.source;}
 if(!prior.routes?.some(x=>x.name==="role"&&x.result.status==="UNKNOWN"))return out("UNKNOWN",{reason:"no-terminal-obstruction"});
 // Target only the retained terminal representation, not its original formation.
 const d=reduce(current,{cap:cap-work,mode:"mixed",width:5});work+=d.work;const attempt={reduction:d};attempts.push(attempt);
 if(d.status==="UNKNOWN")return out("UNKNOWN",{reason:"projection-budget"});
 if(!replay(current,d))throw Error("projection replay");
 if(d.status==="UNSAT")return out("UNSAT",{terminal:"projection"});
 if(!d.trace.length)return out("UNKNOWN",{reason:"no-projection"});
 const r=role(d.source,{cap:cap-work});work+=r.metrics.work;attempt.role=r;
 if(r.status==="UNKNOWN")return out("UNKNOWN",{reason:r.reason});
 if(!verifyRole(d.source,r))throw Error("role replay");
 if(r.status==="UNSAT")return out("UNSAT",{terminal:"role"});
 // Charge a conservative scan proxy for the reverse projection and checks; actual replay costs separately scoped.
 const charge=2*(d.trace.length+1)*(current.n+current.clauses.reduce((n,c)=>n+c.length+1,0)+d.source.clauses.reduce((n,c)=>n+c.length+1,0));
 if(work+charge>cap)return out("UNKNOWN",{reason:"section-budget"});
 work+=charge;let w=restore(current,d,r.witness);if(!w)return out("UNKNOWN",{reason:"projection-section"});
 for(let i=prior.history.length-1;i>=0;i--){const source=i?prior.history[i-1].source:s,x=lift(source,prior.history[i],w,cap-work);work+=x.work;if(!x.witness)return out("UNKNOWN",{reason:"affine-section"});w=x.witness;}
 return out("SAT",{terminal:"role",witness:w});
}
function verifyContinuation(s,r){
 if(r.status==="SAT")return Array.isArray(r.witness)&&r.witness.length===s.n&&r.witness.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0)));
 if(r.status!=="UNSAT")return false;
 if(r.terminal==="prior")return r.prior.status==="UNSAT"&&verifyMotion(s,r.prior);
 try{
 let current=s;if(!Array.isArray(r.prior.history)||!Array.isArray(r.attempts)||r.attempts.length!==1)return false;
 for(const q of r.prior.history){if(q.status!=="QUOTIENT"||!verifyQuotient(current,q))return false;current=q.source;}
 const a=r.attempts[0],d=a.reduction;if(!replay(current,d))return false;
 if(r.terminal==="projection")return d.status==="UNSAT";
 return r.terminal==="role"&&d.status==="REDUCED"&&a.role.status==="UNSAT"&&verifyRole(d.source,a.role);
 }catch{return false;}
}
function campaign(seed,offset,count=60){
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;},stats={negative:0,positive:0,baselineNegative:0,baselinePositive:0,finalNegative:0,finalPositive:0,recovered:0,refused:0,tamper:0},rows=[];
 const {proxy}=require("../008/transport.js"),{allocation,oracle}=require("../007/campaign.js");
 for(let t=0;t<count;t++){const h=2+rnd(5),d=2+rnd(7),allowed=Array.from({length:d},()=>{const a=[];for(let j=0;j<h;j++)if(rnd(100)<65)a.push(j);if(!a.length)a.push(rnd(h));return a;});const s=proxy(allocation(allowed,h),{seed:offset+t}),truth=oracle(allowed),p=motion(s),r=continueMotion(s,p);stats[truth?"positive":"negative"]++;if(p.status!=="UNKNOWN")stats[truth?"baselinePositive":"baselineNegative"]++;
 if(r.status==="UNKNOWN")stats.refused++;else {if(!verifyContinuation(s,r)||(r.status==="SAT")!==truth)throw Error("result");stats[truth?"finalPositive":"finalNegative"]++;if(p.status==="UNKNOWN"){stats.recovered++;if(r.status==="UNSAT"){const bad=JSON.parse(JSON.stringify(r));bad.attempts[0].reduction.trace[0].v=0;if(verifyContinuation(s,bad))throw Error("tamper");stats.tamper++;}}}
 rows.push({t,n:s.n,m:s.clauses.length,truth,baseline:p.status,status:r.status,work:r.work,increment:r.work-p.work,reason:r.reason??null,terminal:r.terminal??null,projection:r.attempts[0]?.reduction.metrics??null});}
 return {stats,rows};
}
module.exports={continueMotion,verifyContinuation,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(Number(process.argv[2]||9112626),Number(process.argv[3]||10000)),null,2));
