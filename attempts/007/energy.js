"use strict";
const {verify}=require("./capacity.js");
function energy(s,r){
 if(r.status!=="UNSAT"||!verify(s,r))return null;
 const {nodes,demands,classes,pairProofs}=r.certificate;
 const supports=[];
 for(const d of demands){const ids=new Set(),seen=new Set(),stack=[d];while(stack.length){const id=stack.pop();if(seen.has(id))continue;seen.add(id);const e=nodes[id];if(Number.isInteger(e.source))ids.add(e.source);else stack.push(...e.parents);}supports.push([...ids].sort((a,b)=>a-b));}
 for(const e of pairProofs)supports.push(e.proof.kind==="binary"?[e.proof.source]:[...new Set(e.proof.ids)].sort((a,b)=>a-b));
 const uses=new Map();let congestion=0;for(const ids of supports)for(const i of ids){const k=(uses.get(i)||0)+1;uses.set(i,k);congestion=Math.max(congestion,k);}
 const deficit=demands.length-classes.length;
 if(!congestion||deficit<=0)throw Error("invalid deficit");
 return {deficit,congestion,lowerEnergy:Math.ceil(deficit/congestion),obligations:supports.length,sourceSupport:uses.size};
}
function verifyEnergy(s,r,e){const q=energy(s,r);return !!q&&Object.keys(q).every(k=>q[k]===e?.[k]);}
function minEnergy(s){
 if(s.n>20)throw Error("oracle size");let best=s.clauses.length;
 for(let j=0;j<2**s.n;j++){let k=0;for(const c of s.clauses)if(!c.some(l=>((j>>>(Math.abs(l)-1))&1)===Number(l>0)))k++;if(k<best)best=k;}return best;
}
module.exports={energy,verifyEnergy,minEnergy};
