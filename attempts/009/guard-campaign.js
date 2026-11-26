"use strict";
const {motion}=require("../008/motion.js");
const {continueMotion}=require("./continuation.js");
const {cover,verifyCover,bridge,verifyBridge}=require("./cover.js");
const {guardedProxy}=require("./boundary.js");
const {allocation,oracle}=require("../007/campaign.js");
const {corpus}=require("../006/algebra.js");
const {supportLedger}=require("./ledger.js");
function bridgeLedger(s,r){
 if(r.status!=="UNSAT"||!verifyBridge(s,r))return null;
 if(r.terminal==="prior")return supportLedger(s,r.prior);
 const union=sets=>new Set(sets.flatMap(a=>[...a]));let current=s,P=s.clauses.map((_,i)=>new Set([i]));
 for(const q of r.prior.prior.history){const rows=q.rows.map(x=>union(x.source.map(i=>P[i]))),rel=new Map(q.relations.map(x=>[x.v,union(x.rows.map(i=>rows[i]))]));
 P=q.sourceIds.map(i=>union([P[i],...current.clauses[i].map(l=>rel.get(Math.abs(l))||new Set())]));current=q.source;}
 const original=P.slice();for(const d of r.cover.derived)P.push(union([...d.parents,...(d.cover===null?[]:[d.cover])].map(i=>original[i])));
 const e=supportLedger(r.cover.source,r.next),supports=e.obligations.map(ids=>union(ids.map(i=>P[i]))),counts=new Map();let K=0;
 for(const S of supports)for(const i of S){const k=(counts.get(i)||0)+1;counts.set(i,k);K=Math.max(K,k);}
 if(!K)throw Error("empty");
 return {kind:e.kind,deficit:e.deficit,congestion:K,lowerEnergy:Math.ceil(e.deficit/K),sourceSupport:counts.size,obligations:supports.map(S=>[...S].sort((a,b)=>a-b)),stages:[{kind:"prior-affine",count:r.prior.prior.history.length},{kind:"guard-cover",derived:r.cover.derived.length},...e.stages]};
}
function verifyBridgeLedger(s,r,e){try{const q=bridgeLedger(s,r);return !!q&&JSON.stringify(q)===JSON.stringify(e);}catch{return false;}}
function guardCampaign(){
 let seed=9112926;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const stats={negative:0,positive:0,baselineNegative:0,baselinePositive:0,finalNegative:0,finalPositive:0,unknown:0,energy:0,tamper:0,energyTamper:0},rows=[];
 for(let t=0;t<60;t++){const h=2+rnd(5),d=2+rnd(7),allowed=Array.from({length:d},()=>{const a=[];for(let j=0;j<h;j++)if(rnd(100)<65)a.push(j);if(!a.length)a.push(rnd(h));return a;});const s=guardedProxy(allocation(allowed,h),11000+t),truth=oracle(allowed),p=continueMotion(s,motion(s)),r=bridge(s,p);
 stats[truth?"positive":"negative"]++;if(p.status!=="UNKNOWN")stats[truth?"baselinePositive":"baselineNegative"]++;
 if(r.status==="UNKNOWN")stats.unknown++;else{if(!verifyBridge(s,r)||(r.status==="SAT")!==truth)throw Error("guard result");stats[truth?"finalPositive":"finalNegative"]++;
 if(r.status==="UNSAT"){const e=bridgeLedger(s,r);if(!verifyBridgeLedger(s,r,e)||verifyBridgeLedger(s,r,{...e,lowerEnergy:e.lowerEnergy+1}))throw Error("energy");stats.energy++;stats.energyTamper++;
 if(r.terminal==="guard"){const bad=JSON.parse(JSON.stringify(r));bad.cover.derived[0].parents[0]=-1;if(verifyBridge(s,bad))throw Error("tamper");stats.tamper++;}}}
 rows.push({t,n:s.n,m:s.clauses.length,truth,baseline:p.status,status:r.status,work:r.work,increment:r.work-p.work,derived:r.cover?.derived.length??0,reason:r.reason??null});}
 const exact={sources:0,assignments:0,derived:0,tamper:0,noCover:0};
 for(let t=0;t<160;t++){const n=4+rnd(5),clauses=[[-3,1,2],[-4,1,2]];if(t%2===0)clauses.push([3,4]);else if(t%4===1)clauses.push([-3,-4]);
 for(let j=0;j<rnd(10);j++){const c=[];for(let k=0;k<3;k++)c.push((1+rnd(n))*(rnd(2)?1:-1));clauses.push(c);}
 const s={n,clauses},r=cover(s);if(!verifyCover(s,r))throw Error("cover");exact.sources++;exact.derived+=r.derived.length;
 const ev=(f,b)=>f.clauses.every(c=>c.some(l=>((b>>>(Math.abs(l)-1))&1)===Number(l>0)));
 for(let b=0;b<2**n;b++){if(ev(s,b)!==ev(r.source,b))throw Error("not equivalent");exact.assignments++;}
 if(r.derived.length){const bad=JSON.parse(JSON.stringify(r));bad.derived[0].parents[0]=-1;if(verifyCover(s,bad))throw Error("tamper");exact.tamper++;}
 }
 const s={n:4,clauses:[[-3,1,2],[-4,1,2]]},r=cover(s);if(!verifyCover(s,r)||r.derived.length)throw Error("missing cover");exact.noCover++;
 const dense={negative:0,positive:0,provedNegative:0,provedPositive:0,unknown:0};
 for(const x of corpus(5112826,30)){const p=continueMotion(x.source,motion(x.source)),r=bridge(x.source,p);dense[x.count?"positive":"negative"]++;if(r.status==="UNKNOWN")dense.unknown++;else{if(!verifyBridge(x.source,r)||(r.status==="SAT")!==!!x.count)throw Error("dense");dense[x.count?"provedPositive":"provedNegative"]++;}}
 return {stats,rows,exact,dense};
}
module.exports={bridgeLedger,verifyBridgeLedger,guardCampaign};
if(require.main===module)console.log(JSON.stringify(guardCampaign(),null,2));
