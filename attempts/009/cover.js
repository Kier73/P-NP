"use strict";
const {motion}=require("../008/motion.js");
const {verifyQuotient,lift}=require("../008/quotient.js");
const {continueMotion,verifyContinuation}=require("./continuation.js");
function cover(s,{cap=3000000}={}){
 if(!Number.isSafeInteger(s.n)||s.n<0||!Array.isArray(s.clauses)||s.clauses.some(c=>!Array.isArray(c)||c.length>3||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>s.n)))throw Error("source");
 if(!Number.isSafeInteger(cap)||cap<0)throw Error("cap");
 let work=0;const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 const clean=c=>[...new Set(c)].sort((a,b)=>a-b),key=c=>JSON.stringify(clean(c)),taut=c=>c.some(l=>c.includes(-l));
 const binary=new Map(),patterns=new Map(),known=new Set(),derived=[];
 const out=status=>({status,work,derived,source:status==="EXTENDED"?{n:s.n,clauses:s.clauses.concat(derived.map(x=>x.clause))}:null});
 try{
 for(let i=0;i<s.clauses.length;i++){const c=clean(s.clauses[i]);tick(c.length+1);if(taut(c))continue;known.add(key(c));if(c.length===2)binary.set(key(c),i);
 if(c.length===3)for(const g of c){tick();const A=c.filter(l=>l!==g),k=key(A);if(!patterns.has(k))patterns.set(k,new Map());patterns.get(k).set(-g,i);}}
 // Only acquire binary consequences supported by a cover of at most two source guards.
 for(const [k,guards] of patterns){if(known.has(k))continue;const A=JSON.parse(k),G=[...guards.keys()];let found=false;
 for(let i=0;i<G.length&&!found;i++)for(let j=i+1;j<G.length;j++){tick();const g=G[i],h=G[j],id=g===-h?null:binary.get(key([g,h]));if(g!==-h&&id===undefined)continue;
 derived.push({clause:A,guards:[g,h],parents:[guards.get(g),guards.get(h)],cover:id});known.add(k);found=true;break;}}
 return out("EXTENDED");
 }catch(e){if(e.message!=="work")throw e;return out("UNKNOWN");}
}
function verifyCover(s,r){
 if(r.status!=="EXTENDED"||!Array.isArray(r.derived)||!r.source||r.source.n!==s.n)return false;
 const clean=c=>[...new Set(c)].sort((a,b)=>a-b),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),known=new Set(s.clauses.map(c=>JSON.stringify(clean(c))));
 try{
 for(const d of r.derived){const A=d.clause;if(!Array.isArray(A)||A.length!==2||!same(A,clean(A))||A[0]===-A[1]||known.has(JSON.stringify(A))||!Array.isArray(d.guards)||d.guards.length!==2||!Array.isArray(d.parents)||d.parents.length!==2)return false;
 const [g,h]=d.guards;if(![g,h].every(v=>Number.isInteger(v)&&v!==0&&Math.abs(v)<=s.n)||g===h||A.some(l=>Math.abs(l)===Math.abs(g)||Math.abs(l)===Math.abs(h)))return false;
 if(d.parents.some(i=>!Number.isInteger(i)||i<0||i>=s.clauses.length)||!same(clean(s.clauses[d.parents[0]]),clean([...A,-g]))||!same(clean(s.clauses[d.parents[1]]),clean([...A,-h])))return false;
 if(g===-h){if(d.cover!==null)return false;}else if(!Number.isInteger(d.cover)||d.cover<0||d.cover>=s.clauses.length||!same(clean(s.clauses[d.cover]),clean([g,h])))return false;
 known.add(JSON.stringify(A));}
 return same(r.source.clauses,s.clauses.concat(r.derived.map(x=>x.clause)));
 }catch{return false;}
}
function bridge(s,p,{cap=3000000}={}){
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isSafeInteger(p.work)||p.work<0||p.work>cap)throw Error("cap");
 if(p.status!=="UNKNOWN"){if(!verifyContinuation(s,p))throw Error("prior");return {status:p.status,work:p.work,prior:p,terminal:"prior",witness:p.witness??null};}
 let current=s,work=p.work;
 for(const q of p.prior.history){if(q.status!=="QUOTIENT"||!verifyQuotient(current,q))throw Error("path");current=q.source;}
 // Use the last width-three admitted representation. Prior failed projection remains in p.
 const c=cover(current,{cap:cap-work});work+=c.work;
 const out=(status,extra={})=>({status,work,prior:p,cover:c,...extra});
 if(c.status!=="EXTENDED"||!c.derived.length)return out("UNKNOWN",{reason:"no-guard-consequence"});
 if(!verifyCover(current,c))throw Error("cover replay");
 const b=motion(c.source,{cap:cap-work});work+=b.work;
 const f=continueMotion(c.source,b,{cap:cap-work+b.work});work+=f.work-b.work;
 if(f.status==="UNKNOWN")return out("UNKNOWN",{next:f,reason:"translated-refusal"});
 if(!verifyContinuation(c.source,f))throw Error("next replay");
 if(f.status==="UNSAT")return out("UNSAT",{terminal:"guard",next:f});
 let w=f.witness;for(let i=p.prior.history.length-1;i>=0;i--){const source=i?p.prior.history[i-1].source:s,x=lift(source,p.prior.history[i],w,cap-work);work+=x.work;if(!x.witness)return out("UNKNOWN",{next:f,reason:"section"});w=x.witness;}
 return out("SAT",{terminal:"guard",next:f,witness:w});
}
function verifyBridge(s,r){
 if(r.status==="SAT")return Array.isArray(r.witness)&&r.witness.length===s.n&&r.witness.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0)));
 if(r.status!=="UNSAT")return false;
 try{if(r.terminal==="prior")return r.prior.status==="UNSAT"&&verifyContinuation(s,r.prior);
 let current=s;if(r.terminal!=="guard"||r.next.status!=="UNSAT")return false;
 for(const q of r.prior.prior.history){if(q.status!=="QUOTIENT"||!verifyQuotient(current,q))return false;current=q.source;}
 return verifyCover(current,r.cover)&&verifyContinuation(r.cover.source,r.next);
 }catch{return false;}
}
module.exports={cover,verifyCover,bridge,verifyBridge};
