// SG-018: intention-qualified negative decision portfolio.
function makeProof(A,C,L){
"use strict";
const binding=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=20000&&Array.isArray(s.clauses)&&s.clauses.length<=500000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=16&&c.every(x=>Number.isInteger(x)&&x!==0&&Math.abs(x)<=s.n));
function verify(s,goal,r,limit=10000000){try{if(!valid(s)||goal!=="decision"||r?.source!==binding(s)||r.goal!==goal||r.status!=="exact"||r.decision!=="UNSAT"||r.value!==null)return false;let P={"local-affine":A,"color-chart":C,"boolean-closure":L}[r.method];return !!P&&P.verify(s,r.proof,limit)}catch{return false}}
function run(s,goal,{work=5000000,verification=10000000,localWidth=5,degreeCap=3,colors=null,rowCap=20000,nodeCap=100000}={}){
if(!valid(s)||goal!=="decision"||!Number.isSafeInteger(work)||work<0||work>20000000||!Number.isSafeInteger(verification)||verification<0||verification>20000000)throw Error("source or intention");
let source=binding(s),attempts=[],left=work;
function attempt(method,P,f){let r=f(left),w=r.metrics?.work??r.work??0;left-=w;attempts.push({method,status:r.status,reason:r.reason??null,work:w,metrics:r.metrics??null});if(r.status!=="proved-unsat")return null;let z={source,goal,status:"exact",decision:"UNSAT",value:null,method,proof:r,attempts,work:work-left};return verify(s,goal,z,verification)?z:null}
let small=s.clauses.every(c=>c.length<=12);
if(left>0&&s.n<=4096&&s.clauses.length<=50000&&small){let z=attempt("local-affine",A,w=>A.solve(s,{width:localWidth,work:w}));if(z)return z}
let inferred=[...new Set(s.clauses.filter(c=>c.length>=2&&c.every(x=>x>0)).map(c=>c.length))].filter(k=>k<=16&&s.n%k===0).sort((a,b)=>a-b);
for(let k of colors===null?inferred:[colors]){if(left<=0)break;let z=attempt("color-chart",C,w=>C.solve(s,k,{work:w,verification}));if(z)return z}
if(left>0&&s.n<=512&&s.clauses.length<=20000&&small){let z=attempt("boolean-closure",L,w=>L.solve(s,{degreeCap,work:w,rowCap,nodeCap}));if(z)return z}
return {source,goal,status:"UNKNOWN",reason:"proof-portfolio-unclosed",attempts,work:work-left}
}
return {run,verify}
}
module.exports=makeProof(require('./affine_logic.js'),require('./color_logic.js'),require('./logic_closure.js'));
