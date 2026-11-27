"use strict";
const {motion}=require("../008/motion.js");
const {continueMotion}=require("./continuation.js");
const {bridge}=require("./cover.js");
const {guardedProxy}=require("./boundary.js");
const {allocation,oracle}=require("../007/campaign.js");
const {binary,verifyBinary,finish,verifyFinish}=require("./binary.js");
function terminalCampaign(seed,offset,count=60){
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const stats={negative:0,positive:0,guardNegative:0,guardPositive:0,finalNegative:0,finalPositive:0,unknown:0,recovered:0,tamper:0},rows=[];
 for(let t=0;t<count;t++){
 const h=2+rnd(5),d=2+rnd(7),allowed=Array.from({length:d},()=>{const a=[];for(let j=0;j<h;j++)if(rnd(100)<65)a.push(j);if(!a.length)a.push(rnd(h));return a;});const s=guardedProxy(allocation(allowed,h),offset+t),truth=oracle(allowed),p=bridge(s,continueMotion(s,motion(s))),r=finish(s,p);
 stats[truth?"positive":"negative"]++;if(p.status!=="UNKNOWN")stats[truth?"guardPositive":"guardNegative"]++;if(r.status==="UNKNOWN")stats.unknown++;else{if(!verifyFinish(s,r)||(r.status==="SAT")!==truth)throw Error("finish");stats[truth?"finalPositive":"finalNegative"]++;if(p.status==="UNKNOWN"){stats.recovered++;if(r.status==="UNSAT"){const bad=JSON.parse(JSON.stringify(r));if(bad.binary.certificate.kind==="paths")bad.binary.certificate.forward[0].source=-1;else bad.binary.certificate.source=-1;if(verifyFinish(s,bad))throw Error("tamper");stats.tamper++;}}}
 rows.push({t,n:s.n,m:s.clauses.length,truth,baseline:p.status,status:r.status,work:r.work,increment:r.work-p.work,terminal:r.terminal??null});
 }
 return {stats,rows};
}
function binaryCampaign(){
 let seed=9113026;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const stats={sources:0,sat:0,unsat:0,tamper:0,unknown:0};
 for(let t=0;t<240;t++){const n=1+rnd(9),clauses=[],m=rnd(25);for(let j=0;j<m;j++){const c=[],k=1+rnd(2);for(let i=0;i<k;i++)c.push((1+rnd(n))*(rnd(2)?1:-1));clauses.push(c);}const s={n,clauses};let truth=false;for(let b=0;b<2**n;b++)if(clauses.every(c=>c.some(l=>((b>>>(Math.abs(l)-1))&1)===Number(l>0)))){truth=true;break;}
 const r=binary(s);stats.sources++;if(r.status==="UNKNOWN"){stats.unknown++;continue;}if(!verifyBinary(s,r)||(r.status==="SAT")!==truth)throw Error("binary oracle");stats[truth?"sat":"unsat"]++;if(!truth){const bad=JSON.parse(JSON.stringify(r));bad.certificate.forward[0].source=-1;if(verifyBinary(s,bad))throw Error("tamper");stats.tamper++;}}
 return stats;
}
module.exports={terminalCampaign,binaryCampaign};
if(require.main===module)console.log(JSON.stringify({matched:terminalCampaign(9112926,11000),fresh:terminalCampaign(9113126,12000,80),exact:binaryCampaign()},null,2));
