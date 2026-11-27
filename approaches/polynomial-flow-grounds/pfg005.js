"use strict";
function campaign(){
"use strict";
const ok=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i),cmp=(a,b)=>a<b?-1:a>b?1:0;
const canon=p=>[...p].sort(cmp),pk=p=>canon(p).join(","),toggle=(a,x)=>a.has(x)?a.delete(x):a.add(x);
const add=(a,b)=>{const c=new Set(a);for(const x of b)toggle(c,x);return c},zero=()=>new Set(),one=()=>new Set([0n]);
const poly=(...x)=>new Set(x);
function meter(cap){return{work:0,tick(n=1){if(this.work+n>cap)throw Error("work");this.work+=n}}}
const valid=s=>s&&Number.isInteger(s.n)&&s.n>=1&&s.n<=256&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
function mul(a,b,M,cap){let c=zero();for(const x of a)for(const y of b){M.tick();toggle(c,x|y);if(c.size>cap)throw Error("terms")}return c}
function degree(x){let n=0;while(x){x&=x-1n;n++}return n}
function lead(p){let m=null,d=-1;for(let x of p){let k=degree(x);if(k>d||k===d&&x>m){m=x;d=k}}return m}
function basis(M,cap,eqCap=4096,check=false){
 const rows=new Map();let constant=false;
 function put(p){M.tick(p.size+1);if(constant)return;let q=new Set(p);
 while(q.size){let k=lead(q),r=rows.get(k);M.tick(q.size);
 if(!r){if(q.size>cap)throw Error("terms");if(k===0n){constant=true;rows.clear();rows.set(0n,one());return}if(rows.size>=eqCap)throw Error("equations");rows.set(k,q);return}
 M.tick(r.size);
 if(check){const a=canon(q),b=canon(r),c=[];let i=0,j=0;while(i<a.length||j<b.length){if(j===b.length||i<a.length&&a[i]<b[j])c.push(a[i++]);else if(i===a.length||b[j]<a[i])c.push(b[j++]);else{i++;j++}}q=new Set(c)}
 else for(let x of r)toggle(q,x);
 if(q.size>cap)throw Error("terms");
 }
 }
 return {put,finish:()=>[...rows.values()].sort((a,b)=>pk(a)<pk(b)?-1:pk(a)>pk(b)?1:0),size:()=>rows.size};
}
function norm(ps,M,cap,check=false){let B=basis(M,cap,4096,check);for(let p of ps)B.put(p);return B.finish()}
function initial(s,M,cap){return norm(s.clauses.map(c=>{let p=one();for(let l of c)p=mul(p,l>0?poly(0n,bit(l-1)):poly(bit(-l-1)),M,cap);return p}),M,cap)}
function split(p,v,M){let a=zero(),b=zero(),mask=bit(v);for(let x of p){M.tick();if(x&mask)a.add(x^mask);else b.add(x)}return {a,b}}
function elim(P,v,M,cap,eqCap,selector=false){
let rest=[],inc=[];for(let p of P){let q=split(p,v,M);if(q.a.size)inc.push(q);else rest.push(p)}
const pivot=inc.find(q=>q.a.size===1&&q.a.has(0n));
let B=basis(M,cap,eqCap),method=pivot?"functional":selector?"selector":"rank";for(let p of rest)B.put(p);
function put(p){B.put(p)}
if(pivot){for(let q of inc)if(q!==pivot)put(add(q.b,mul(q.a,pivot.b,M,cap)))}
else if(selector){let w=zero();for(let {b} of inc){let p=mul(w,b,M,cap);M.tick(w.size+b.size+p.size);w=add(add(w,b),p);if(w.size>cap)throw Error("terms")}
for(let {a,b} of inc)put(add(b,mul(a,w,M,cap)))}
else{for(let i=0;i<inc.length;i++){
let {a,b}=inc[i];put(add(b,mul(a,b,M,cap)));
for(let j=0;j<i;j++)put(add(mul(a,inc[j].b,M,cap),mul(inc[j].a,b,M,cap)));
}}
return {P:B.finish(),method,incident:inc.length}
}
function value(p,x){let y=0;for(let m of p)if((m&x)===m)y^=1;return y}
const holds=(s,x)=>s.clauses.every(c=>c.some(l=>Boolean(x&bit(Math.abs(l)-1))===(l>0)));
const encode=P=>P.map(p=>canon(p).map(String));
function run(s,policy,cap=2000000,terms=2048,eqCap=4096){
ok(valid(s)&&["forward","reverse","adaptive","guided","selector"].includes(policy),"source");
let M=meter(cap),stages=[],history=[],peak=0,trials=0,failedTrials=0,trialWork=0,functional=0,rank=0;
try{let P=initial(s,M,terms),remaining=Array.from({length:s.n},(_,i)=>i);if(policy==="reverse")remaining.reverse();
const measure=P=>P.reduce((a,p)=>a+p.size,0);
peak=measure(P);
while(P.length&&!(P.length===1&&P[0].has(0n)&&P[0].size===1)&&remaining.length){
let v=remaining[0],next;
let probe=true;
if(policy==="guided"){
 let count=0,constant=false;
 for(let p of P){let q=split(p,v,M);if(q.a.size){count++;if(q.a.size===1&&q.a.has(0n))constant=true}}
 if(!count){remaining.shift();continue}
 if(count<=2||constant){next=elim(P,v,M,terms,eqCap);probe=false}
}
if(policy==="adaptive"||policy==="guided"&&probe){
// Look at source incidence and a conservative pair cost before choosing at most 4 actual compiler trials.
let scores=remaining.map(v=>{let count=0,size=0,constant=false;for(let p of P){let q=split(p,v,M);if(q.a.size){count++;size+=q.a.size+q.b.size;if(q.a.size===1&&q.a.has(0n))constant=true}}return {v,count,estimate:constant?size:count*size}}).filter(q=>policy!=="guided"||q.count);
scores.sort((a,b)=>a.estimate-b.estimate||a.v-b.v);
let best=null;
for(let {v:w} of scores.slice(0,4)){
let before=M.work;trials++;
try{let candidate=elim(P,w,M,terms,eqCap),score=measure(candidate.P)+candidate.P.length;
if(!best||score<best.score||score===best.score&&M.work-before<best.cost)best={v:w,candidate,score,cost:M.work-before};
}catch(e){if(!["terms","equations"].includes(e.message))throw e;failedTrials++}
trialWork+=M.work-before;
}
if(!best)throw Error("all-trials");v=best.v;next=best.candidate;
}else if(!next)next=elim(P,v,M,terms,eqCap,policy==="selector");
history.push({v,P});stages.push({v,method:next.method,after:encode(next.P)});if(next.method==="functional")functional++;else rank++;
P=next.P;remaining=remaining.filter(w=>w!==v);peak=Math.max(peak,measure(P));
}
let sat=P.length===0,witness=0n;
if(sat){for(let {v,P} of history.reverse()){
let mask=bit(v);function check(x){for(let p of P){M.tick(p.size+1);if(value(p,x))return false}return true}
if(!check(witness)){witness|=mask;ok(check(witness),"reconstruct")}
}ok(holds(s,witness),"original witness")}
else ok(P.length===1&&P[0].size===1&&P[0].has(0n),"unfinished");
return {status:sat?"SAT":"UNSAT",witness:sat?String(witness):null,stages,stats:{work:M.work,peak,trialWork,trials,failedTrials,functional,rank}};
}catch(e){if(["work","terms","equations","all-trials"].includes(e.message))return {status:"UNKNOWN",reason:e.message,stats:{work:M.work,peak,trialWork,trials,failedTrials,functional,rank},completed:stages.length};throw e}
}
// Independent replay via cofactor products. Product computes sorted parity rather than toggles.
// For nonfunctional pivots, diagonal b*c and symmetrized off-diagonal b_i*c_j+b_j*c_i.
function verify(s,c,cap=6000000,terms=2048,eqCap=4096){
let M=meter(cap);
try{
if(!valid(s)||!["SAT","UNSAT"].includes(c?.status)||!Array.isArray(c.stages)||c.stages.length>s.n)return {ok:false,work:M.work};
function prod(a,b){let raw=[];for(let x of a)for(let y of b){M.tick();raw.push(x|y)}raw.sort(cmp);let out=zero();for(let i=0;i<raw.length;){let j=i+1;while(j<raw.length&&raw[j]===raw[i])j++;if((j-i)%2)out.add(raw[i]);i=j}if(out.size>terms)throw Error("terms");return out}
let P=norm(s.clauses.map(c=>{let p=one();for(let l of c)p=prod(p,l>0?poly(0n,bit(l-1)):poly(bit(-l-1)));return p}),M,terms,true),seen=new Set();
for(let st of c.stages){
if(!P.length||P.length===1&&P[0].size===1&&P[0].has(0n)||!Number.isInteger(st.v)||st.v<0||st.v>=s.n||seen.has(st.v))return {ok:false,work:M.work};
seen.add(st.v);let mask=bit(st.v),rest=[],pairs=[];
for(let p of P){let lo=zero(),hi=zero(),used=false;for(let x of p){M.tick();if(x&mask){used=true;toggle(hi,x^mask)}else{lo.add(x);toggle(hi,x)}}if(used)pairs.push({lo,hi});else rest.push(p)}
let pivot=pairs.find(q=>{let a=add(q.lo,q.hi);return a.size===1&&a.has(0n)});
if(pivot?st.method!=="functional":!["rank","selector"].includes(st.method))return {ok:false,work:M.work};
let B=basis(M,terms,eqCap,true);for(let p of rest)B.put(p);function put(p){B.put(p)}
if(pivot){for(let q of pairs)if(q!==pivot)put(add(prod(add(one(),pivot.lo),q.lo),prod(pivot.lo,q.hi)))}
else if(st.method==="selector"){
let noLow=one();for(let q of pairs)noLow=prod(noLow,add(one(),q.lo));let w=add(one(),noLow);
for(let q of pairs)put(add(prod(noLow,q.lo),prod(w,q.hi)));
}
else for(let i=0;i<pairs.length;i++){
let q=pairs[i];put(prod(q.lo,q.hi));for(let j=0;j<i;j++){let r=pairs[j];put(add(prod(q.lo,r.hi),prod(r.lo,q.hi)))}
}
P=B.finish();if(JSON.stringify(encode(P))!==JSON.stringify(st.after))return {ok:false,work:M.work};
}
let sat=P.length===0,unsat=P.length===1&&P[0].size===1&&P[0].has(0n);
if(c.status==="UNSAT")return {ok:unsat&&c.witness===null,work:M.work};
if(!sat||typeof c.witness!=="string"||!/^(0|[1-9][0-9]*)$/.test(c.witness)||c.witness.length>bit(s.n).toString().length)return {ok:false,work:M.work};
let x=BigInt(c.witness);M.tick(s.clauses.reduce((a,c)=>a+c.length+1,0));return {ok:x<bit(s.n)&&holds(s,x),work:M.work};
}catch{return {ok:false,work:M.work}}
}
function brute(s){for(let x=0n;x<bit(s.n);x++)if(holds(s,x))return "SAT";return "UNSAT"}
let seed=0x1243abn;function rand(n){seed^=seed<<13n;seed^=seed>>17n;seed^=seed<<5n;seed&=0xffffffffn;return Number(seed%BigInt(n))}
let random=0,unsat=0,unknown=0,tamper=0;
for(let i=0;i<240;i++){let n=3+rand(6),s={n,clauses:Array.from({length:3+rand(28)},()=>{let vs=[];while(vs.length<3){let v=1+rand(n);if(!vs.includes(v))vs.push(v)}return vs.map(v=>rand(2)?v:-v)})};let truth=brute(s);if(truth==="UNSAT")unsat++;
for(let policy of ["forward","guided","selector"]){let c=run(s,policy);if(c.status==="UNKNOWN"){unknown++;continue}let v=verify(s,c);ok(c.status===truth&&v.ok,"random");random++;
if(c.stages.length){let bad={...c,stages:c.stages.map(x=>({...x,after:x.after.map(a=>a.slice())}))};bad.stages[0].after.push(["0"]);ok(!verify(s,bad).ok,"tamper");tamper++}}}
function summary(s,policy,budget){let c=run(s,policy,budget),v=c.status==="UNKNOWN"?{ok:false,work:0}:verify(s,c,12000000);if(c.status!=="UNKNOWN")ok(v.ok,"structured check");return {status:c.status,reason:c.reason??null,...c.stats,checker:v.work,completed:c.completed??c.stages.length}}
function xorClause(vars,target){let C=[];for(let x=0;x<2**vars.length;x++){let p=0;for(let i=0;i<vars.length;i++)p^=(x>>i)&1;if(p!==target)C.push(vars.map((v,i)=>(x>>i)&1?-v:v))}return C}
let structured=[];
for(let n of [8,16,32,64]){
let a={n:2*n,clauses:[]},b={n,clauses:[]},c={n,clauses:[]};
for(let i=1;i<=n;i++)a.clauses.push([i,-(n+i)],[-i,n+i]);
for(let i=1;i<n-1;i++)b.clauses.push(...xorClause([i,i+1,i+2],i%2));b.clauses.push([1],[-2]);
for(let i=2;i<=n;i++)c.clauses.push([1,i],[-1,-i]);
let q=[a,b,c].map(x=>summary(x,"forward",6000000));ok(q.every(r=>r.status==="SAT"),"structured");
structured.push({n,equality:q[0],linear:q[1],star:q[2]});
}
let dense=[];
for(let i=0;i<12;i++){let n=18,s={n,clauses:Array.from({length:78},()=>{let vs=[];while(vs.length<3){let v=1+rand(n);if(!vs.includes(v))vs.push(v)}return vs.map(v=>rand(2)?v:-v)})};let a=summary(s,"forward",300000),g=summary(s,"guided",300000);let sel=summary(s,"selector",300000),truth=brute(s);for(let x of [a,g,sel])if(x.status!=="UNKNOWN")ok(x.status===truth,"dense brute");dense.push({i,truth,forward:a,guided:g,selector:sel})}
let selectorControls=[];
for(let k of [4,8,16,32,64]){
let s={n:2*k+1,clauses:[]};for(let i=1;i<=k;i++)s.clauses.push([1,i+1],[-1,k+i+1]);
let r=summary(s,"forward",6000000),a=summary(s,"selector",6000000);ok(a.status==="SAT","selector hub");if(r.status!=="UNKNOWN")ok(r.status==="SAT","rank hub");
selectorControls.push({k,rank:r,selector:a});
}
let selectorObstruction=[];
for(let k of [4,8,12,16]){
let s={n:k+1,clauses:[]};for(let i=1;i<=k;i++)s.clauses.push([1,-(i+1)]);
let r=summary(s,"forward",300000),a=summary(s,"selector",300000);ok(r.status==="SAT","rank obstruction control");if(a.status!=="UNKNOWN")ok(a.status==="SAT","selector obstruction");
selectorObstruction.push({k,exactSelectorTerms:(2**k-1),rank:r,selector:a});
}
let c=run({n:1,clauses:[[1],[-1]]},"guided");ok(c.status==="UNSAT"&&verify({n:1,clauses:[[1],[-1]]},c).ok,"contradiction");
ok(run({n:2,clauses:[[1,2]]},"guided",0).status==="UNKNOWN","budget");
return {random,unsat,unknown,tamper,structured,dense,selectorControls,selectorObstruction,contradiction:true,budgetRefused:true};
}
console.log(JSON.stringify(campaign(),null,2));
