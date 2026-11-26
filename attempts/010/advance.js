"use strict";
const {terminalPath,verifyFinish,binary,verifyBinary}=require("../009/binary.js");
const {lift}=require("../008/quotient.js");
const {solveInterface,verifyInterface,verifyGround}=require("./interface.js");
function exactGround(s,g){
 if(!verifyGround(s,g))return false;if(g.status==="UNSAT")return true;
 const B=s.clauses.map(c=>[...new Set(c)]).filter(c=>c.length<=2&&!c.some(l=>c.includes(-l))),N=2*s.n,ix=l=>2*(Math.abs(l)-1)+Number(l>0);
 const A=Array.from({length:N},()=>[]);for(const c of B){if(!c.length)return false;const a=c[0],b=c.at(-1);A[ix(-a)].push(ix(b));A[ix(-b)].push(ix(a));}
 const reach=new Map(),V=g.variables,expected=new Set(),tr=l=>Math.sign(l)*(V.indexOf(Math.abs(l))+1);
 // DFS stack instead of producer BFS; compare full projected relation vocabulary, independent of receipt paths.
 for(const v of V)for(const a of [-v,v]){const seen=new Set(),todo=[ix(a)];while(todo.length){const u=todo.pop();if(seen.has(u))continue;seen.add(u);for(const w of A[u])if(!seen.has(w))todo.push(w);}reach.set(a,seen);}
 for(const v of V)for(const a of [-v,v])for(const u of V)for(const b of [-u,u])if(a!==b&&reach.get(a).has(ix(b)))expected.add(JSON.stringify([...new Set([-tr(a),tr(b)])].sort((x,y)=>x-y)));
 return expected.size===g.receipts.length&&g.receipts.every(r=>expected.has(JSON.stringify(r.clause)));
}
function advance(s,p,{cap=3000000,maxNodes=63}={}){
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isSafeInteger(p.work)||p.work<0||p.work>cap)throw Error("cap");
 if(p.status!=="UNKNOWN"){if(!verifyFinish(s,p))throw Error("prior");return {status:p.status,work:p.work,prior:p,terminal:"prior",witness:p.witness??null};}
 let work=p.work;const {current,steps}=terminalPath(s,p.prior),r=solveInterface(current,{cap:cap-work,maxNodes});work+=r.work;
 const out=(status,extra={})=>({status,work,prior:p,interface:r,...extra});
 if(r.status==="UNKNOWN")return out("UNKNOWN");if(!verifyInterface(current,r))throw Error("interface");
 if(r.status==="UNSAT")return out("UNSAT",{terminal:"interface"});
 let w=r.witness;for(let i=steps.length-1;i>=0;i--){const x=lift(steps[i].source,steps[i].q,w,cap-work);work+=x.work;if(!x.witness)return out("UNKNOWN",{reason:"section"});w=x.witness;}
 return out("SAT",{terminal:"interface",witness:w});
}
function verifyAdvance(s,r){if(r.status==="SAT")return verifyBinary(s,r);if(r.status!=="UNSAT")return false;try{if(r.terminal==="prior")return r.prior.status==="UNSAT"&&verifyFinish(s,r.prior);return r.terminal==="interface"&&r.interface.status==="UNSAT"&&verifyInterface(terminalPath(s,r.prior.prior).current,r.interface);}catch{return false;}}
module.exports={exactGround,advance,verifyAdvance};
