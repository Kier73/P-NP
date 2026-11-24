// SG-012: finite relational Grounds with exact affine charts and semiring observations.
function makeRelations(){
"use strict";
const bit=i=>1n<<BigInt(i),par=x=>{let v=0;while(x){v^=1;x&=x-1n}return v},bits=x=>{let a=[];while(x){let b=x&-x;a.push(b.toString(2).length-1);x^=b}return a};
const integer=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,39})$/.test(x),canonical=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]*)$/.test(x);
const goals=["decision","count","partition","min-cost"];
const size=(scope,d)=>scope.reduce((a,v)=>a*d[v],1);
const unique=a=>[...new Set(a)].sort((a,b)=>a-b);
const valid=s=>s?.kind==="relations"&&Array.isArray(s.domains)&&s.domains.length>=1&&s.domains.length<=512&&s.domains.every(d=>Number.isInteger(d)&&d>=2&&d<=16)&&Array.isArray(s.affine)&&s.affine.length<=2048&&s.affine.every(e=>Array.isArray(e.vars)&&e.vars.every((v,i)=>Number.isInteger(v)&&v>=0&&v<s.domains.length&&s.domains[v]===2&&(!i||e.vars[i-1]<v))&&[0,1].includes(e.rhs))&&Array.isArray(s.factors)&&s.factors.length<=4096&&s.factors.every(f=>Array.isArray(f.scope)&&f.scope.every((v,i)=>Number.isInteger(v)&&v>=0&&v<s.domains.length&&(!i||f.scope[i-1]<v))&&Array.isArray(f.cells)&&size(f.scope,s.domains)===f.cells.length&&f.cells.length<=65536&&f.cells.every(x=>x===null||integer(x)));
const bind=s=>JSON.stringify({kind:s.kind,domains:s.domains,affine:s.affine,factors:s.factors});
function meter(limit){return {work:0,charge(n=1){if(this.work+n>limit)throw Error("budget");this.work+=n}}}
function algebra(goal){
 if(goal==="min-cost")return {zero:null,one:0n,read:x=>x===null?null:BigInt(x),plus:(a,b)=>a===null?b:b===null?a:a<b?a:b,times:(a,b)=>a===null||b===null?null:a+b};
 if(goal==="decision")return {zero:0n,one:1n,read:x=>x===null?0n:1n,plus:(a,b)=>a||b?1n:0n,times:(a,b)=>a&&b?1n:0n};
 return {zero:0n,one:1n,read:x=>x===null?0n:goal==="count"?1n:BigInt(x),plus:(a,b)=>a+b,times:(a,b)=>a*b};
}
function encodeResult(x,goal){return {value:x===null?null:String(x),...(goal==="decision"?{decision:x?"SAT":"UNSAT"}:{})}}
function rows(s){return s.affine.map(e=>[e.vars.reduce((a,i)=>a|bit(i),0n),e.rhs])}
function makeChart(s,M){
 let P=new Map(),R=rows(s);for(let i=0;i<R.length;i++){let [x,b]=R[i],w=bit(i);while(x){M.charge();let k=x.toString(2).length-1;if(!P.has(k)){P.set(k,[x,b,w]);break}let [y,c,v]=P.get(k);x^=y;b^=c;w^=v}if(!x&&b)return {contradiction:String(w)}}
 let free=s.domains.map((_,i)=>i).filter(i=>!P.has(i)),expr=Array(s.domains.length).fill(null);for(let i of free)if(s.domains[i]===2)expr[i]=[bit(i),0];
 for(let [k,[x,b]] of [...P].sort((a,b)=>a[0]-b[0])){let mask=0n,c=b;for(let j of bits(x^bit(k))){M.charge();mask^=expr[j][0];c^=expr[j][1]}expr[k]=[mask,c]}
 return {free,expressions:expr.map(x=>x===null?null:[String(x[0]),x[1]])};
}
function dependencies(f,expr){return unique(f.scope.flatMap(i=>expr[i]===null?[i]:bits(BigInt(expr[i][0]))))}
function decode(k,scope,d){let a=new Map();for(let v of scope){a.set(v,k%d[v]);k=Math.floor(k/d[v])}return a}
function index(a,scope,d){let k=0,m=1;for(let v of scope){k+=a.get(v)*m;m*=d[v]}return k}
function evaluateOriginal(f,a,expr,d){let k=0,m=1;for(let v of f.scope){let e=expr[v],x;if(e===null)x=a.get(v);else{x=e[1];for(let j of bits(BigInt(e[0])))x^=a.get(j)}k+=x*m;m*=d[v]}return f.cells[k]}
function lift(s,chart,A,M,cap){
 let out=[];for(let f of s.factors){let scope=dependencies(f,chart.expressions),n=size(scope,s.domains);if(n>cap)throw Error("width");let table=[];for(let k=0;k<n;k++){M.charge(1+f.scope.length);table.push(A.read(evaluateOriginal(f,decode(k,scope,s.domains),chart.expressions,s.domains)))}out.push({scope,table})}return out
}
function eliminate(s,chart,A,M,cap){
 const d=s.domains,F=new Map(),inc=new Map(chart.free.map(v=>[v,new Set()])),todo=new Set(chart.free),cache=new Map(),order=[];
 let next=0,peak=0;
 function add(f){let id=next++;F.set(id,f);for(let v of f.scope){M.charge();inc.get(v).add(id)}peak=Math.max(peak,f.table.length);return id}
 function remove(id){let f=F.get(id);for(let v of f.scope){M.charge();inc.get(v).delete(id)}F.delete(id)}
 function score(v){let ids=[...inc.get(v)],scope=new Set([v]);M.charge(1+ids.length);for(let id of ids)for(let w of F.get(id).scope){M.charge();scope.add(w)}let ordered=unique([...scope]);cache.set(v,{v,ids,scope:ordered,n:size(ordered,d)})}
 for(let f of lift(s,chart,A,M,cap))add(f);
 for(let v of todo)score(v);
 // Only neighbors whose incident factors change need a new scope score.
 while(todo.size){
  let best=null;for(let v of todo){M.charge();let c=cache.get(v);if(!best||c.n<best.n||c.n===best.n&&c.v<best.v)best=c}
  let {v,ids,scope,n}=best;if(n>cap)throw Error("width");peak=Math.max(peak,n);
  let fs=ids.map(id=>F.get(id)),remain=scope.filter(i=>i!==v),B=Array(size(remain,d)).fill(A.zero);
  for(let k=0;k<n;k++){M.charge(1+fs.length);let a=decode(k,scope,d),value=A.one;for(let f of fs)value=A.times(value,f.table[index(a,f.scope,d)]);let j=index(a,remain,d);B[j]=A.plus(B[j],value)}
  for(let id of ids)remove(id);add({scope:remain,table:B});todo.delete(v);cache.delete(v);order.push(v);
  for(let w of remain)score(w);
 }
 let value=A.one;for(let f of F.values()){M.charge();value=A.times(value,f.table[0])}return {value,order,peak}
}
function verify(s,goal,r,limit=10000000,telemetry=null,cap=65536){
 let M=meter(limit);try{
 if(!valid(s)||!goals.includes(goal)||r?.status!=="exact"||r.source!==bind(s)||r.goal!==goal||r.method!=="affine-relation")return false;
 M.charge(s.affine.reduce((a,e)=>a+e.vars.length+1,0)+s.factors.reduce((a,f)=>a+f.cells.length+f.scope.length,0));let c=r.proof?.chart;if(!c)return false;
 const A=algebra(goal),R=rows(s),match=v=>{let e=encodeResult(v,goal);return r.value===e.value&&(goal!=="decision"||r.decision===e.decision)};
 if("contradiction" in c){if(!canonical(c.contradiction)||c.contradiction.length>700)return false;let w=BigInt(c.contradiction);if(w<=0n||w>=bit(R.length))return false;let x=0n,b=0;for(let i of bits(w)){x^=R[i][0];b^=R[i][1]}return !x&&b===1&&match(A.zero)}
 if(!Array.isArray(c.free)||!Array.isArray(c.expressions)||c.expressions.length!==s.domains.length||!c.free.every((v,i)=>Number.isInteger(v)&&v>=0&&v<s.domains.length&&(!i||c.free[i-1]<v)))return false;
 let free=new Set(c.free),binfree=c.free.filter(i=>s.domains[i]===2).reduce((x,i)=>x|bit(i),0n),E=[];
 // independent low-pivot rank calculation establishes completeness.
 let P=new Map();for(let [x,b] of R){while(x){M.charge();let k=x&-x;if(!P.has(k)){P.set(k,[x,b]);break}let [y,z]=P.get(k);x^=y;b^=z}if(!x&&b)return false}
 if(c.free.length!==s.domains.length-P.size)return false;
 for(let i=0;i<s.domains.length;i++){let e=c.expressions[i];if(s.domains[i]!==2){if(e!==null||!free.has(i))return false;E.push(null);continue}if(!Array.isArray(e)||e.length!==2||!canonical(e[0])||e[0].length>160||![0,1].includes(e[1]))return false;let x=BigInt(e[0]);if(x<0n||(x&~binfree)!==0n||free.has(i)&&(x!==bit(i)||e[1]!==0))return false;E.push([x,e[1]])}
 for(let e of s.affine){let x=0n,b=e.rhs;for(let i of e.vars){M.charge();x^=E[i][0];b^=E[i][1]}if(x||b)return false}
 // All free coordinates occur unchanged. Chart image is injective, contained in
 // the affine source, and has the same dimension: therefore it is onto.
 let order=r.proof.order;if(!Array.isArray(order)||order.length!==free.size||new Set(order).size!==free.size||order.some(v=>!free.has(v)))return false;
 // Separate checker: recursively enumerate source-factor restrictions, then
 // contract separator rows by summing only the eliminated coordinate.
 let d=s.domains,F=[];
 function walk(scope,visit,a=new Map(),j=0){if(j===scope.length){visit(a);return}let v=scope[j];for(let x=0;x<d[v];x++){a.set(v,x);walk(scope,visit,a,j+1)}a.delete(v)}
 // Reverse traversal makes little-endian table indexing explicit via keyed tuples.
 const lookup=(scope,a)=>scope.map(v=>a.get(v)).join(",");
 for(let f of s.factors){let scope=unique(f.scope.flatMap(v=>E[v]===null?[v]:bits(E[v][0])));if(size(scope,d)>cap)return false;let table=new Map();
 walk(scope,a=>{M.charge(1+f.scope.length);let original=f.scope.map(v=>{if(E[v]===null)return a.get(v);let [m,b]=E[v];return bits(m).reduce((x,i)=>x^a.get(i),b)});let k=0;for(let i=original.length-1;i>=0;i--)k=k*d[f.scope[i]]+original[i];table.set(lookup(scope,a),A.read(f.cells[k]))});F.push({scope,table})}
 for(let v of order){let fs=F.filter(f=>f.scope.includes(v)),scope=unique(fs.flatMap(f=>f.scope)).filter(i=>i!==v);if(size(scope,d)*d[v]>cap)return false;let table=new Map();walk(scope,a=>{let value=A.zero;for(let j=0;j<d[v];j++){a.set(v,j);M.charge(1+fs.length);let z=A.one;for(let f of fs)z=A.times(z,f.table.get(lookup(f.scope,a)));value=A.plus(value,z)}a.delete(v);table.set(lookup(scope,a),value)});F=F.filter(f=>!fs.includes(f));F.push({scope,table})}
 let value=A.one;for(let f of F){M.charge();value=A.times(value,f.table.get(""))}return match(value)
 }catch{return false}finally{if(telemetry)telemetry.work=M.work}
}
function run(s,goal,{work=3000000,verification=10000000,cells=65536}={}){
 if(!valid(s)||!goals.includes(goal))throw Error("source or intention");
 if(!Number.isSafeInteger(work)||work<0||work>20000000||!Number.isSafeInteger(verification)||verification<0||verification>20000000||!Number.isInteger(cells)||cells<1||cells>65536)throw Error("budget");
 let M=meter(work),A=algebra(goal),source=bind(s),audit={work:0};
 const unknown=reason=>({source,goal,status:"UNKNOWN",value:null,attempts:[{method:"affine-relation",status:reason,work:M.work,verificationWork:audit.work}]});
 try{M.charge(s.affine.reduce((a,e)=>a+e.vars.length+1,0)+s.factors.reduce((a,f)=>a+f.cells.length+f.scope.length,0));let chart=makeChart(s,M),out="contradiction" in chart?{value:A.zero,order:[],peak:0}:eliminate(s,chart,A,M,cells),r={source,goal,status:"exact",method:"affine-relation",...encodeResult(out.value,goal),proof:{chart,order:out.order},metrics:{free:chart.free?.length??null,peak:out.peak}};
 if(!verify(s,goal,r,verification,audit,cells))return unknown("verification-refused");r.attempts=[{method:r.method,status:"verified",work:M.work,verificationWork:audit.work}];return r
 }catch(e){if(["budget","width"].includes(e.message))return unknown(e.message);throw e}
}
return {run,verify}
}
module.exports = makeRelations();
