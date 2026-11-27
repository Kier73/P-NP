"use strict";
const {binary,verifyBinary,terminalPath,verifyFinish,finish}=require("../009/binary.js");
const {lift}=require("../008/quotient.js");
const {interfaceGround,verifyGround,search,verifySearch}=require("../010/interface.js");
const {verifyClosure}=require("../010/closure.js");
const {anticipate}=require("./anticipate.js");
const {motion}=require("../008/motion.js");
const {continueMotion}=require("../009/continuation.js");
const {bridge}=require("../009/cover.js");
const {guardedProxy}=require("../009/boundary.js");
const {allocation,oracle}=require("../007/campaign.js");
const {corpus}=require("../006/algebra.js");
function guided(s,{cap=3000000,maxNodes=63}={}){
 const g=interfaceGround(s,{cap});let work=g.work;const out=(status,extra={})=>({status,work,g,...extra});
 if(g.status==="UNKNOWN")return out("UNKNOWN");if(!verifyGround(s,g))throw Error("ground");if(g.status==="UNSAT")return out("UNSAT",{terminal:"backbone"});
 const c=anticipate(g.source,{cap:cap-work,rounds:2});work+=c.work;if(!verifyClosure(g.source,c))throw Error("closure");if(c.status==="UNSAT")return out("UNSAT",{terminal:"closure",c});
 let r=null,w=c.witness;
 if(c.status!=="SAT"){const F={n:g.source.n,clauses:g.source.clauses.map(a=>[...new Set(a)].sort((x,y)=>x-y)).concat(c.derived.map(a=>a.clause))};r=search(F,{cap:cap-work,maxNodes});work+=r.work;if(r.status==="UNKNOWN")return out("UNKNOWN",{c,r});if(!verifySearch(F,r))throw Error("search");if(r.status==="UNSAT")return out("UNSAT",{terminal:"search",c,r});w=r.witness;}
 const B=s.clauses.filter(a=>new Set(a).size<=2).concat(g.variables.map((v,i)=>[w[i]?v:-v]));const a=binary({n:s.n,clauses:B},{cap:cap-work});work+=a.work;
 if(a.status==="SAT"&&verifyBinary(s,a))return out("SAT",{terminal:c.status==="SAT"?"closure":"search",c,r,witness:a.witness});return out("UNKNOWN",{c,r,reason:"section"});
}
function verifyGuided(s,r){
 if(r.status==="SAT")return verifyBinary(s,r);if(r.status!=="UNSAT"||!verifyGround(s,r.g))return false;if(r.terminal==="backbone")return r.g.status==="UNSAT";
 try{if(r.g.status!=="GROUND"||!verifyClosure(r.g.source,r.c))return false;if(r.terminal==="closure")return r.c.status==="UNSAT";if(r.terminal!=="search"||r.c.status!=="UNKNOWN"||r.r.status!=="UNSAT")return false;return verifySearch({n:r.g.source.n,clauses:r.g.source.clauses.map(a=>[...new Set(a)].sort((x,y)=>x-y)).concat(r.c.derived.map(a=>a.clause))},r.r);}catch{return false;}
}
function pursue(s,p,{cap=3000000,maxNodes=63}={}){
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isSafeInteger(p.work)||p.work<0||p.work>cap)throw Error("cap");if(p.status!=="UNKNOWN"){if(!verifyFinish(s,p))throw Error("prior");return {status:p.status,work:p.work,prior:p,terminal:"prior",witness:p.witness??null};}
 let work=p.work;const {current,steps}=terminalPath(s,p.prior),r=guided(current,{cap:cap-work,maxNodes});work+=r.work;const out=(status,extra={})=>({status,work,prior:p,interface:r,...extra});
 if(r.status==="UNKNOWN")return out("UNKNOWN");if(!verifyGuided(current,r))throw Error("guide");if(r.status==="UNSAT")return out("UNSAT",{terminal:"interface"});let w=r.witness;
 for(let i=steps.length-1;i>=0;i--){const x=lift(steps[i].source,steps[i].q,w,cap-work);work+=x.work;if(!x.witness)return out("UNKNOWN",{reason:"section"});w=x.witness;}return out("SAT",{terminal:"interface",witness:w});
}
function verifyPursue(s,r){if(r.status==="SAT")return verifyBinary(s,r);if(r.status!=="UNSAT")return false;try{if(r.terminal==="prior")return r.prior.status==="UNSAT"&&verifyFinish(s,r.prior);return r.terminal==="interface"&&r.interface.status==="UNSAT"&&verifyGuided(terminalPath(s,r.prior.prior).current,r.interface);}catch{return false;}}
function campaign(seed,offset,count=80){
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;},stats={positive:0,negative:0,baselinePositive:0,baselineNegative:0,finalPositive:0,finalNegative:0,unknown:0,recovered:0,closure:0,search:0,tamper:0},rows=[];
 for(let t=0;t<count;t++){const h=2+rnd(5),d=2+rnd(7),allowed=Array.from({length:d},()=>{const a=[];for(let j=0;j<h;j++)if(rnd(100)<65)a.push(j);if(!a.length)a.push(rnd(h));return a;});const s=guardedProxy(allocation(allowed,h),offset+t),truth=oracle(allowed),p=finish(s,bridge(s,continueMotion(s,motion(s)))),r=pursue(s,p);stats[truth?"positive":"negative"]++;if(p.status!=="UNKNOWN")stats[truth?"baselinePositive":"baselineNegative"]++;if(r.status==="UNKNOWN")stats.unknown++;else {if(!verifyPursue(s,r)||(r.status==="SAT")!==truth)throw Error("oracle");stats[truth?"finalPositive":"finalNegative"]++;if(p.status==="UNKNOWN"){stats.recovered++;if(r.interface.terminal==="closure")stats.closure++;if(r.interface.terminal==="search")stats.search++;if(!truth){const q=JSON.parse(JSON.stringify(r));if(q.interface.terminal==="closure"&&q.interface.c.derived.length){q.interface.c.derived[0].conflict=-1;if(verifyPursue(s,q))throw Error("tamper");stats.tamper++;}else if(q.interface.terminal==="search"){q.interface.r.certificate.kind="invalid";if(verifyPursue(s,q))throw Error("tamper");stats.tamper++;}}}}rows.push({t,n:s.n,m:s.clauses.length,truth,base:p.status,status:r.status,work:r.work,increment:r.work-p.work,terminal:r.interface?.terminal??null,nodes:r.interface?.r?.nodes??null,derived:r.interface?.c?.derived.length??null});}
 return {stats,rows};
}
function denseCampaign(){
 const stats={negative:0,positive:0,provedNegative:0,provedPositive:0,unknown:0,closure:0,search:0},rows=[];
 for(const x of corpus(5112826,30)){const s=x.source,p=finish(s,bridge(s,continueMotion(s,motion(s)))),r=pursue(s,p);stats[x.count?"positive":"negative"]++;if(r.status==="UNKNOWN")stats.unknown++;else{if(!verifyPursue(s,r)||(r.status==="SAT")!==!!x.count)throw Error("dense");stats[x.count?"provedPositive":"provedNegative"]++;if(r.interface?.terminal==="closure")stats.closure++;if(r.interface?.terminal==="search")stats.search++;}rows.push({t:x.t,count:x.count,status:r.status,work:r.work,terminal:r.interface?.terminal??null,nodes:r.interface?.r?.nodes??null});}return {stats,rows};
}
module.exports={guided,verifyGuided,pursue,verifyPursue,campaign,denseCampaign};
if(require.main===module)console.log(JSON.stringify({matched:campaign(9113126,12000),fresh:campaign(10112626,13000,100),dense:denseCampaign()},null,2));
