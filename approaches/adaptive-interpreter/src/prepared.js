// SG-013: source-qualified reusable contraction plans and retained boundaries.
function makePrepared(){
"use strict";
const bit=i=>1n<<BigInt(i),bits=x=>{let a=[];while(x){let z=x&-x;a.push(z.toString(2).length-1);x^=z}return a},uniq=a=>[...new Set(a)].sort((a,b)=>a-b),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),size=(s,d)=>s.reduce((a,v)=>a*d[v],1);
const valid=s=>s?.kind==="relations"&&Array.isArray(s.domains)&&s.domains.length>0&&s.domains.length<=512&&s.domains.every(x=>Number.isInteger(x)&&x>=2&&x<=16)&&Array.isArray(s.affine)&&s.affine.length<=2048&&s.affine.every(e=>Array.isArray(e.vars)&&same(e.vars,uniq(e.vars))&&e.vars.every(i=>Number.isInteger(i)&&s.domains[i]===2)&&[0,1].includes(e.rhs))&&Array.isArray(s.factors)&&s.factors.length<=4096&&s.factors.every(f=>Array.isArray(f.scope)&&same(f.scope,uniq(f.scope))&&f.scope.every(i=>Number.isInteger(i)&&i>=0&&i<s.domains.length)&&Array.isArray(f.cells)&&f.cells.length===size(f.scope,s.domains)&&f.cells.length<=65536&&f.cells.every(x=>x===null||typeof x==="string"&&/^(0|-?[1-9][0-9]{0,39})$/.test(x)));
const shape=s=>JSON.stringify({domains:s.domains,affine:s.affine,scopes:s.factors.map(f=>f.scope)});
const source=s=>JSON.stringify({kind:s.kind,domains:s.domains,affine:s.affine,factors:s.factors});
const goals=["decision","count","partition","min-cost"];
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget-config");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("budget");this.work+=n}}}
function algebra(g){if(g==="min-cost")return {z:null,o:0n,read:x=>x===null?null:BigInt(x),add:(a,b)=>a===null?b:b===null?a:a<b?a:b,mul:(a,b)=>a===null||b===null?null:a+b};if(g==="decision")return {z:0n,o:1n,read:x=>x===null?0n:1n,add:(a,b)=>a||b?1n:0n,mul:(a,b)=>a&&b?1n:0n};return {z:0n,o:1n,read:x=>x===null?0n:g==="count"?1n:BigInt(x),add:(a,b)=>a+b,mul:(a,b)=>a*b}}
function chart(s,boundary,M){
 const n=s.domains.length,B=new Set(boundary),pivots=new Map(),rowMask=e=>e.vars.reduce((x,i)=>x|bit(i),0n);
 // Prioritize nonboundary pivots: requested boundary coordinates stay free if possible.
 const priority=Array.from({length:n},(_,i)=>i).sort((a,b)=>Number(B.has(a))-Number(B.has(b))||b-a);
 for(let i=0;i<s.affine.length;i++){let x=rowMask(s.affine[i]),r=s.affine[i].rhs,w=bit(i);for(let k of priority){if(!(x&bit(k)))continue;M.tick();if(!pivots.has(k)){pivots.set(k,{x,r,w});break}let z=pivots.get(k);x^=z.x;r^=z.r;w^=z.w}if(x===0n&&r)return {contradiction:String(w)}}
 if(boundary.some(i=>pivots.has(i)))throw Error("dependent-boundary");
 let free=Array.from({length:n},(_,i)=>i).filter(i=>!pivots.has(i)),E=Array(n).fill(null);
 for(let i of free)if(s.domains[i]===2)E[i]=[bit(i),0];
 for(let k of priority.slice().reverse())if(pivots.has(k)){let {x,r}=pivots.get(k),m=0n;for(let j of bits(x^bit(k))){M.tick();m^=E[j][0];r^=E[j][1]}E[k]=[m,r]}
 return {free,expressions:E.map(e=>e&&[String(e[0]),e[1]])}
}
function deps(f,c){return uniq(f.scope.flatMap(i=>c.expressions[i]===null?[i]:bits(BigInt(c.expressions[i][0]))))}
function assignment(k,scope,d){let a=[];for(let v of scope){a[v]=k%d[v];k=Math.floor(k/d[v])}return a}
function idx(a,scope,d){let k=0,m=1;for(let i of scope){k+=a[i]*m;m*=d[i]}return k}
function gather(s,f,c,scope,M,cap){let n=size(scope,s.domains);if(n>cap)throw Error("width");let out=[];for(let k=0;k<n;k++){let a=assignment(k,scope,s.domains),x=[];for(let i of f.scope){M.tick();let e=c.expressions[i];x[i]=e===null?a[i]:bits(BigInt(e[0])).reduce((v,j)=>v^a[j],e[1])}out.push(idx(x,f.scope,s.domains))}return out}
function prepare(s,boundary=[],{work=3000000,cells=65536}={}){
 if(!valid(s)||!Array.isArray(boundary)||!same(boundary,uniq(boundary))||boundary.some(i=>!Number.isInteger(i)||i<0||i>=s.domains.length)||!Number.isInteger(cells)||cells<1||cells>65536)throw Error("source");
 const M=meter(work),d=s.domains;
 try{if(size(boundary,d)>cells)throw Error("width");M.tick(s.affine.reduce((a,e)=>a+e.vars.length+1,0)+s.factors.reduce((a,f)=>a+f.scope.length+1,0));let c=chart(s,boundary,M),nodes=[],active=new Set(),order=[];
 if(!("contradiction" in c)){
 for(let i=0;i<s.factors.length;i++){let f=s.factors[i],scope=deps(f,c);nodes.push({kind:"leaf",factor:i,scope,gather:gather(s,f,c,scope,M,cells)});active.add(i)}
 let todo=new Set(c.free.filter(v=>!boundary.includes(v)));
 while(todo.size){let best=null;for(let v of todo){M.tick();let inputs=[...active].filter(i=>nodes[i].scope.includes(v)),joint=uniq([v,...inputs.flatMap(i=>nodes[i].scope)]),n=size(joint,d);if(!best||n<best.n||n===best.n&&v<best.v)best={v,inputs,joint,n}}
 let {v,inputs,joint,n}=best;if(n>cells)throw Error("width");let scope=joint.filter(i=>i!==v);inputs.forEach(i=>active.delete(i));active.add(nodes.length);nodes.push({kind:"eliminate",v,inputs,joint,scope});order.push(v);todo.delete(v)}
 nodes.push({kind:"output",scope:boundary,inputs:[...active]});
 }
 return {status:"prepared",plan:{schema:"relational-plan.v1",shape:shape(s),boundary,chart:c,nodes,order,cells},work:M.work}
 }catch(e){if(["budget","width","dependent-boundary"].includes(e.message))return {status:"UNKNOWN",reason:e.message,work:M.work};throw e}
}
function verifyPlan(s,p,limit=10000000,telemetry=null){
 let M=meter(limit);try{
 if(!valid(s)||p?.schema!=="relational-plan.v1"||p.shape!==shape(s)||!Array.isArray(p.boundary)||!same(p.boundary,uniq(p.boundary))||p.boundary.some(i=>!Number.isInteger(i)||i<0||i>=s.domains.length)||!Number.isInteger(p.cells)||p.cells<1||p.cells>65536||size(p.boundary,s.domains)>p.cells)return false;
 const d=s.domains,c=p.chart,R=s.affine.map(e=>[e.vars.reduce((x,i)=>x|bit(i),0n),e.rhs]);if(!c||!Array.isArray(p.nodes)||!Array.isArray(p.order))return false;
 if("contradiction" in c){if(typeof c.contradiction!=="string"||!/^[1-9][0-9]{0,699}$/.test(c.contradiction))return false;let w=BigInt(c.contradiction),x=0n,b=0;if(w>=bit(R.length))return false;for(let i of bits(w)){M.tick();x^=R[i][0];b^=R[i][1]}return x===0n&&b===1&&!p.nodes.length&&!p.order.length}
 let P=new Map();for(let [x,b] of R){while(x){M.tick();let k=x&-x;if(!P.has(k)){P.set(k,[x,b]);break}let [y,z]=P.get(k);x^=y;b^=z}if(!x&&b)return false}
 if(!Array.isArray(c.free)||!same(c.free,uniq(c.free))||c.free.length!==d.length-P.size||c.free.some(v=>!Number.isInteger(v)||v<0||v>=d.length)||!Array.isArray(c.expressions)||c.expressions.length!==d.length||p.boundary.some(i=>!c.free.includes(i)))return false;
 let free=new Set(c.free),mask=c.free.filter(i=>d[i]===2).reduce((x,i)=>x|bit(i),0n),E=[];
 for(let i=0;i<d.length;i++){let e=c.expressions[i];if(d[i]!==2){if(e!==null||!free.has(i))return false;E.push(null);continue}
 if(!Array.isArray(e)||e.length!==2||typeof e[0]!=="string"||!/^(0|[1-9][0-9]{0,159})$/.test(e[0])||![0,1].includes(e[1]))return false;let x=BigInt(e[0]);if((x&~mask)!==0n||free.has(i)&&(x!==bit(i)||e[1]!==0))return false;E.push([x,e[1]])}
 for(let e of s.affine){let x=0n,b=e.rhs;for(let i of e.vars){M.tick();x^=E[i][0];b^=E[i][1]}if(x||b)return false}
 let interior=c.free.filter(i=>!p.boundary.includes(i));if(!same(uniq(p.order),interior)||p.order.length!==interior.length||p.nodes.length!==s.factors.length+interior.length+1)return false;
 let active=new Map();
 for(let i=0;i<s.factors.length;i++){let f=s.factors[i],node=p.nodes[i],scope=uniq(f.scope.flatMap(v=>E[v]===null?[v]:bits(E[v][0])));if(node?.kind!=="leaf"||node.factor!==i||!same(node.scope,scope)||size(scope,d)>p.cells||!Array.isArray(node.gather)||node.gather.length!==size(scope,d))return false;
 // Independent reverse mixed-radix evaluation.
 for(let k=0;k<node.gather.length;k++){let a=assignment(k,scope,d),j=0;for(let t=f.scope.length-1;t>=0;t--){M.tick();let v=f.scope[t],e=E[v],x=e===null?a[v]:bits(e[0]).reduce((z,w)=>z^a[w],e[1]);j=j*d[v]+x}if(node.gather[k]!==j)return false}active.set(i,scope)}
 for(let j=0;j<interior.length;j++){M.tick();let v=p.order[j],i=s.factors.length+j,n=p.nodes[i],inputs=[...active].filter(([,scope])=>scope.includes(v)).map(([id])=>id),joint=uniq([v,...inputs.flatMap(id=>active.get(id))]),scope=joint.filter(x=>x!==v);if(n?.kind!=="eliminate"||n.v!==v||!same(n.inputs,inputs)||!same(n.joint,joint)||!same(n.scope,scope)||size(joint,d)>p.cells)return false;inputs.forEach(id=>active.delete(id));active.set(i,scope)}
 let out=p.nodes.at(-1);return out?.kind==="output"&&same(out.scope,p.boundary)&&same(out.inputs,[...active.keys()])&&[...active.values()].every(s=>s.every(i=>p.boundary.includes(i)));
 }catch{return false}finally{if(telemetry)telemetry.work=M.work}
}
function open(s,p,{verification=10000000}={}){
 let audit={work:0};if(!verifyPlan(s,p,verification,audit))throw Error("invalid-plan");
 // Own the admitted plan; external mutation cannot alter its meaning.
 p=JSON.parse(JSON.stringify(p));let caches=new Map(),d=s.domains.slice();
 function query(s,g,{work=3000000}={}){
 if(!valid(s)||shape(s)!==p.shape||!goals.includes(g))throw Error("source-or-intention");
 let M=meter(work),A=algebra(g),prior=caches.get(g),values=[],dirty=[],keys=s.factors.map(f=>JSON.stringify(f.cells)),computed=0,reused=0,peak=0;
 try{if("contradiction" in p.chart)return {status:"exact",goal:g,source:source(s),boundary:p.boundary.slice(),values:Array(size(p.boundary,d)).fill(A.z===null?null:String(A.z)),work:0,computed:0,reused:0,peak:0};
 for(let [i,n] of p.nodes.entries()){M.tick();dirty[i]=!prior||(n.kind==="leaf"?prior.keys[n.factor]!==keys[n.factor]:n.inputs.some(j=>dirty[j]));if(!dirty[i]){values[i]=prior.values[i];reused++;continue}computed++;
 if(n.kind==="leaf"){M.tick(n.gather.length);values[i]=n.gather.map(j=>A.read(s.factors[n.factor].cells[j]))}
 else if(n.kind==="eliminate"){let B=Array(size(n.scope,d)).fill(A.z);for(let k=0;k<size(n.joint,d);k++){M.tick(1+n.inputs.length);let a=assignment(k,n.joint,d),v=A.o;for(let j of n.inputs)v=A.mul(v,values[j][idx(a,p.nodes[j].scope,d)]);let t=idx(a,n.scope,d);B[t]=A.add(B[t],v)}values[i]=B}
 else {let B=[];for(let k=0;k<size(n.scope,d);k++){M.tick(1+n.inputs.length);let a=assignment(k,n.scope,d),v=A.o;for(let j of n.inputs)v=A.mul(v,values[j][idx(a,p.nodes[j].scope,d)]);B.push(v)}values[i]=B}peak=Math.max(peak,values[i].length)}
 caches.set(g,{keys,values});return {status:"exact",goal:g,source:source(s),boundary:p.boundary.slice(),values:values.at(-1).map(x=>x===null?null:String(x)),work:M.work,computed,reused,peak}
 }catch(e){if(e.message==="budget")return {status:"UNKNOWN",goal:g,reason:"budget",work:M.work};throw e}
 }
 return {query,admissionWork:audit.work}
}
function verifyObservation(s,p,r,limit=10000000,telemetry=null){
 let M=meter(limit);try{
 let audit={work:0};if(!verifyPlan(s,p,limit,audit))return false;M.tick(audit.work);
 if(r?.status!=="exact"||!goals.includes(r.goal)||r.source!==source(s)||!same(r.boundary,p.boundary)||!Array.isArray(r.values)||r.values.length!==size(p.boundary,s.domains))return false;
 let A=algebra(r.goal),d=s.domains,arr=[];if("contradiction" in p.chart)return r.values.every(x=>x===(A.z===null?null:String(A.z)));
 // Recompute all node values with independent separator-first contraction.
 for(let n of p.nodes){if(n.kind==="leaf"){arr.push(n.gather.map(j=>{M.tick();return A.read(s.factors[n.factor].cells[j])}));continue}
 let B=[];for(let k=0;k<size(n.scope,d);k++){let a=assignment(k,n.scope,d),z=A.z;
 for(let v=0;v<(n.kind==="eliminate"?d[n.v]:1);v++){if(n.kind==="eliminate")a[n.v]=v;let y=A.o;for(let j of n.inputs){M.tick();y=A.mul(y,arr[j][idx(a,p.nodes[j].scope,d)])}M.tick();z=A.add(z,y)}B.push(z)}arr.push(B)}
 return same(arr.at(-1).map(x=>x===null?null:String(x)),r.values)
 }catch{return false}finally{if(telemetry)telemetry.work=M.work}
}
return {prepare,verifyPlan,open,verifyObservation}
}
module.exports = makePrepared();
