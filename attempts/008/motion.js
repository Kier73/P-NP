"use strict";
const {quotient,verifyQuotient,lift}=require("./quotient.js");
const {capacity,verify}=require("../007/capacity.js");
const {role,verifyRole}=require("./role.js");
const {proxy}=require("./transport.js");
const {allocation,oracle}=require("../007/campaign.js");
function motion(s,{cap=3000000,stages=4}={}){
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isInteger(stages)||stages<1||stages>16)throw Error("options");
 let work=0,current=s;const history=[],routes=[];
 const out=(status,extra={})=>({status,work,history,routes,...extra});
 for(let k=0;k<stages;k++){
  const q=quotient(current,cap-work);work+=q.work;if(q.status==="UNKNOWN")return out("UNKNOWN");
  if(!verifyQuotient(current,q))throw Error("replay");history.push(q);
  if(q.status==="UNSAT")return out("UNSAT",{terminal:"affine"});
  const progress=q.source.n<current.n||q.source.clauses.length<current.clauses.length;
  current=q.source;if(!progress)break;
 }
 for(const [name,backend,check] of [["role",role,verifyRole],["capacity",capacity,verify]]){
  const r=backend(current,{cap:cap-work});work+=r.metrics.work;routes.push({name,result:r});
  if(r.status==="UNKNOWN")continue;if(!check(current,r))throw Error("terminal replay");
  if(r.status==="UNSAT")return out("UNSAT",{terminal:name});
  let w=r.witness,ok=true;for(let i=history.length-1;i>=0;i--){const source=i?history[i-1].source:s,x=lift(source,history[i],w,cap-work);work+=x.work;if(!x.witness){ok=false;break;}w=x.witness;}
  if(ok)return out("SAT",{terminal:name,witness:w});
 }
 return out("UNKNOWN");
}
function verifyMotion(s,r){
 if(r.status==="SAT")return Array.isArray(r.witness)&&r.witness.length===s.n&&r.witness.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0)));
 if(r.status!=="UNSAT"||!Array.isArray(r.history)||!r.history.length)return false;
 let current=s;for(let i=0;i<r.history.length;i++){const q=r.history[i];if(!verifyQuotient(current,q))return false;if(q.status==="UNSAT")return i===r.history.length-1&&r.terminal==="affine";current=q.source;}
 const x=r.routes?.at(-1);return x?.name===r.terminal&&x.result.status==="UNSAT"&&(x.name==="role"?verifyRole(current,x.result):x.name==="capacity"&&verify(current,x.result));
}
function motionCampaign(seed,offset,count=60){
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const stats={negative:0,positive:0,provedNegative:0,provedPositive:0,unknown:0,tamper:0},rows=[];
 for(let t=0;t<count;t++){
 const h=2+rnd(5),d=2+rnd(7),allowed=Array.from({length:d},()=>{const r=[];for(let j=0;j<h;j++)if(rnd(100)<65)r.push(j);if(!r.length)r.push(rnd(h));return r;});
 const s=proxy(allocation(allowed,h),{seed:offset+t}),truth=oracle(allowed),r=motion(s);stats[truth?"positive":"negative"]++;
 if(r.status==="UNKNOWN")stats.unknown++;else{if(!verifyMotion(s,r)||(r.status==="SAT")!==truth)throw Error("motion");stats[truth?"provedPositive":"provedNegative"]++;if(!truth){const bad=JSON.parse(JSON.stringify(r));const q=bad.history.find(x=>x.status==="QUOTIENT"&&x.relations.length);if(q){q.relations[0].flip^=1;if(verifyMotion(s,bad))throw Error("tamper");stats.tamper++;}}}
 rows.push({t,truth,status:r.status,terminal:r.terminal??null,work:r.work,stages:r.history.length,dimensions:r.history.map(q=>q.source?.n??null),routes:r.routes.map(x=>[x.name,x.result.status,x.result.reason??null])});
 }
 return {stats,rows};
}
module.exports={motion,verifyMotion,motionCampaign};
if(require.main===module)console.log(JSON.stringify(motionCampaign(Number(process.argv[2]||8112626),Number(process.argv[3]||8000)),null,2));
