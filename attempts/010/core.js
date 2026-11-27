"use strict";
const {verifyPursue,verifyGuided}=require("./guided.js");
function localCore(s,r){
 if(r.status!=="UNSAT"||!verifyGuided(s,r))return null;
 const union=sets=>new Set(sets.flatMap(a=>[...a])),clean=c=>[...new Set(c)].sort((a,b)=>a-b),taut=c=>c.some(l=>c.includes(-l));
 const source=s.clauses.map((c,i)=>({c:clean(c),S:new Set([i])})).filter(x=>!taut(x.c));
 const bin=F=>F.filter(x=>x.c.length<=2);
 const core=(B,p)=>p.kind==="empty"?B[p.source].S:union([...p.forward,...p.backward].map(e=>B[e.source].S));
 if(r.terminal==="backbone")return [...core(bin(source),r.g.binary.certificate)].sort((a,b)=>a-b);
 const tr=l=>Math.sign(l)*(r.g.variables.indexOf(Math.abs(l))+1);
 let F=r.g.receipts.map(e=>({c:e.clause,S:new Set(e.path.map(p=>p.source))})).concat(source.filter(x=>x.c.length===3).map(x=>({c:clean(x.c.map(tr)),S:x.S})));
 for(const d of r.c.derived){const S=union([...d.steps.map(e=>F[e.source].S),F[d.conflict].S]);F.push({c:d.clause,S});}
 if(r.terminal==="closure")return [...core(bin(F),r.c.binary.certificate)].sort((a,b)=>a-b);
 function tree(F,p){if(p.kind==="binary")return core(bin(F),p.proof.certificate);const restrict=b=>{const t=b?p.v:-p.v;return [{c:[t],S:new Set()},...F.filter(x=>!x.c.includes(t)).map(x=>({c:x.c.filter(l=>l!==-t),S:x.S}))];};return union([tree(restrict(p.b),p.left),tree(restrict(1-p.b),p.right)]);}
 return [...tree(F,r.r.certificate)].sort((a,b)=>a-b);
}
function originalCore(s,r){
 if(r.status!=="UNSAT"||r.terminal!=="interface"||!verifyPursue(s,r))return null;
 const union=sets=>new Set(sets.flatMap(a=>[...a]));let current=s,P=s.clauses.map((_,i)=>new Set([i]));const p=r.prior.prior;
 function path(history){for(const q of history){const rows=q.rows.map(x=>union(x.source.map(i=>P[i]))),rel=new Map(q.relations.map(x=>[x.v,union(x.rows.map(i=>rows[i]))]));P=q.sourceIds.map(i=>union([P[i],...current.clauses[i].map(l=>rel.get(Math.abs(l))||new Set())]));current=q.source;}}
 path(p.prior.prior.history);
 if(p.cover?.status==="EXTENDED"&&p.next){const old=P.slice();for(const d of p.cover.derived)P.push(union([...d.parents,...(d.cover===null?[]:[d.cover])].map(i=>old[i])));current=p.cover.source;path(p.next.prior.history);}
 const selected=localCore(current,r.interface),support=[...union(selected.map(i=>P[i]))].sort((a,b)=>a-b);
 return {local:selected,support,lowerEnergy:1};
}
function verifyCore(s,r,c){try{const x=originalCore(s,r);return !!x&&JSON.stringify(x)===JSON.stringify(c);}catch{return false;}}
module.exports={localCore,originalCore,verifyCore};
