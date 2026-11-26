"use strict";
const {towerLevel,replay}=require("./tower.js");
function restrict(s,v,b){
 const clauses=[];for(const c of s.clauses){if(c.some(l=>Math.abs(l)===v+1&&Number(l>0)===b))continue;clauses.push(c.filter(l=>Math.abs(l)!==v+1).map(l=>Math.sign(l)*(Math.abs(l)-(Math.abs(l)>v+1?1:0))));}return {n:s.n-1,clauses};
}
function repair(s,{width=7,depth=3,cap=3000000}={}){
 if(!Number.isInteger(depth)||depth<0||depth>8||!Number.isSafeInteger(cap)||cap<0)throw Error("options");
 let work=0,nodes=0;
 function run(source,d){
  const r=towerLevel(source,{width,mode:"normalized",cap:Math.max(0,cap-work)});work+=r.metrics.work;nodes++;
  const out={level:r,upper:r.upper,lower:r.lower,branch:null};
  if(!r.complete||r.status==="UNSAT"||d===0||!source.n||work>=cap)return out;
  const counts=Array(source.n).fill(0);for(const c of source.clauses)for(const l of c)counts[Math.abs(l)-1]++;
  let best=null;for(const st of r.trace){if(best===null||st.groups.length>best.groups.length||st.groups.length===best.groups.length&&(counts[st.v]>counts[best.v]||counts[st.v]===counts[best.v]&&st.v<best.v))best=st;}
  if(!best||best.groups.length<2)return out;
  const v=best.v;const cost=2*(source.n+source.clauses.reduce((a,c)=>a+c.length+1,0));
  if(work+cost>cap)return out;work+=cost;
  const left=run(restrict(source,v,0),d-1),right=run(restrict(source,v,1),d-1);
  const u=BigInt(left.upper)+BigInt(right.upper),l=BigInt(left.lower)+BigInt(right.lower);
  out.upper=(u<BigInt(out.upper)?u:BigInt(out.upper)).toString();out.lower=(l>BigInt(out.lower)?l:BigInt(out.lower)).toString();out.branch={v,left,right};return out;
 }
 const tree=run(s,depth);return {width,depth,cap,work,nodes,upper:tree.upper,lower:tree.lower,status:tree.upper==="0"?"UNSAT":tree.lower!=="0"?"SAT":"UNKNOWN",tree};
}
function verifyRepair(s,r){
 if(!Number.isInteger(r.depth)||r.depth<0||r.depth>8)return false;
 function check(source,t,d){
  if(!t||!t.level||t.level.prefix?.length!==0||t.level.mode!=="normalized"||t.level.width!==r.width)return false;
  let u=1n<<BigInt(source.n),l=0n;
  if(t.level.complete){if(!replay(source,t.level))return false;u=BigInt(t.level.upper);l=BigInt(t.level.lower);}
  if(t.branch!==null){const {v,left,right}=t.branch;if(d===0||!Number.isInteger(v)||v<0||v>=source.n||!check(restrict(source,v,0),left,d-1)||!check(restrict(source,v,1),right,d-1))return false;const a=BigInt(left.upper)+BigInt(right.upper),b=BigInt(left.lower)+BigInt(right.lower);if(a<u)u=a;if(b>l)l=b;}
  return t.upper===u.toString()&&t.lower===l.toString();
 }
 try{return check(s,r.tree,r.depth)&&r.upper===r.tree.upper&&r.lower===r.tree.lower&&r.status===(r.upper==="0"?"UNSAT":r.lower!=="0"?"SAT":"UNKNOWN");}catch{return false;}
}
module.exports={restrict,repair,verifyRepair};
if(require.main===module){const s=require('./loss-counterexample.json').source;console.log(JSON.stringify(repair(s,{depth:4}),null,2));}
