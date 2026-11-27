"use strict";
const {motion,verifyMotion}=require("./motion.js");
const {proxy,run}=require("./transport.js");
const {allocation,oracle}=require("../007/campaign.js");
const {corpus}=require("../006/algebra.js");
function masked(seed,offset,index){const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};let out;for(let t=0;t<=index;t++){const h=2+rnd(5),d=2+rnd(7),allowed=Array.from({length:d},()=>{const r=[];for(let j=0;j<h;j++)if(rnd(100)<65)r.push(j);if(!r.length)r.push(rnd(h));return r;});if(t===index)out={source:proxy(allocation(allowed,h),{seed:offset+t}),allowed,holes:h,truth:oracle(allowed)};}return out;}
function general(){
 let seed=8112826;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};const stats={sources:0,negative:0,positive:0,provedNegative:0,provedPositive:0,unknown:0};
 for(let t=0;t<200;t++){const n=rnd(10),clauses=[],m=rnd(25);for(let j=0;j<m;j++){const c=[],k=rnd(4);if(n)for(let h=0;h<k;h++)c.push((1+rnd(n))*(rnd(2)?1:-1));clauses.push(c);}const s={n,clauses};let truth=false;for(let j=0;j<2**n;j++)if(clauses.every(c=>c.some(l=>((j>>>(Math.abs(l)-1))&1)===Number(l>0)))){truth=true;break;}const r=motion(s);stats.sources++;stats[truth?"positive":"negative"]++;if(r.status==="UNKNOWN")stats.unknown++;else{if(!verifyMotion(s,r)||(r.status==="SAT")!==truth)throw Error("oracle");stats[truth?"provedPositive":"provedNegative"]++;}}
 const dense={sources:0,negative:0,positive:0,provedNegative:0,provedPositive:0,unknown:0};for(const x of corpus(5112826,30)){const r=motion(x.source);dense.sources++;dense[x.count?"positive":"negative"]++;if(r.status==="UNKNOWN")dense.unknown++;else{if(!verifyMotion(x.source,r)||(r.status==="SAT")!==!!x.count)throw Error("dense");dense[x.count?"provedPositive":"provedNegative"]++;}}
 return {small:stats,dense};
}
module.exports={masked,general};
if(require.main===module)console.log(JSON.stringify(general(),null,2));
