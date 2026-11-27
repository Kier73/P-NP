"use strict";
const {repair,verifyRepair}=require("./repair.js");
function campaign(){
 let seed=5112826;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 let stats={sources:0,zero:0,baselineZero:0,repairedZero:0,unknownZero:0,positive:0,unknownPositive:0,tightened:0,checks:0};
 const rows=[];
 for(let t=0;t<30;t++){
  const n=14,clauses=[],m=66;for(let j=0;j<m;j++){const v=new Set();while(v.size<3)v.add(1+rnd(n));clauses.push([...v].map(v=>rnd(2)?v:-v));}
  const s={n,clauses};let count=0;for(let j=0;j<2**n;j++)if(clauses.every(c=>c.some(l=>((j>>>(Math.abs(l)-1))&1)===Number(l>0))))count++;
  const r=repair(s,{width:7,depth:2,cap:3000000});if(!verifyRepair(s,r)||BigInt(r.lower)>BigInt(count)||BigInt(r.upper)<BigInt(count))throw Error("fresh");
  stats.sources++;stats.checks++;stats.tightened+=Number(BigInt(r.upper)<BigInt(r.tree.level.upper));if(count===0){stats.zero++;if(r.tree.level.upper==="0")stats.baselineZero++;if(r.status==="UNSAT")stats.repairedZero++;else stats.unknownZero++;}else if(r.status==="SAT")stats.positive++;else stats.unknownPositive++;
  rows.push({t,count,baselineUpper:r.tree.level.upper,upper:r.upper,lower:r.lower,status:r.status,work:r.work,nodes:r.nodes});
 }
 return {seed:5112826,stats,rows};
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
