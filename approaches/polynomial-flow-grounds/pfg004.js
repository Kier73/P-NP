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
function norm(ps,M,cap){let m=new Map();for(const p of ps){M.tick(p.size+1);if(p.size>cap)throw Error("terms");if(p.size===1&&p.has(0n))return [one()];if(p.size)m.set(pk(p),p)}return [...m.entries()].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0).map(x=>x[1])}
function initial(s,M,cap){return norm(s.clauses.map(c=>{let p=one();for(let l of c)p=mul(p,l>0?poly(0n,bit(l-1)):poly(bit(-l-1)),M,cap);return p}),M,cap)}
function split(p,v,M){let a=zero(),b=zero(),mask=bit(v);for(let x of p){M.tick();if(x&mask)a.add(x^mask);else b.add(x)}return {a,b}}
function elim(P,v,M,cap,eqCap){
let rest=[],inc=[];for(let p of P){let q=split(p,v,M);if(q.a.size)inc.push(q);else rest.push(p)}
const pivot=inc.find(q=>q.a.size===1&&q.a.has(0n));
let out=rest.slice(),method=pivot?"functional":"rank";
function put(p){M.tick();if(out.length>=eqCap)throw Error("equations");out.push(p)}
if(pivot){for(let q of inc)if(q!==pivot)put(add(q.b,mul(q.a,pivot.b,M,cap)))}
else{for(let i=0;i<inc.length;i++){
let {a,b}=inc[i];put(add(b,mul(a,b,M,cap)));
for(let j=0;j<i;j++)put(add(mul(a,inc[j].b,M,cap),mul(inc[j].a,b,M,cap)));
}}
return {P:norm(out,M,cap),method,incident:inc.length}
}
function value(p,x){let y=0;for(let m of p)if((m&x)===m)y^=1;return y}
const holds=(s,x)=>s.clauses.every(c=>c.some(l=>Boolean(x&bit(Math.abs(l)-1))===(l>0)));
const encode=P=>P.map(p=>canon(p).map(String));
function run(s,policy,cap=2000000,terms=2048,eqCap=4096){
ok(valid(s)&&["forward","reverse","adaptive","guided"].includes(policy),"source");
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
}else if(!next)next=elim(P,v,M,terms,eqCap);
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
let P=norm(s.clauses.map(c=>{let p=one();for(let l of c)p=prod(p,l>0?poly(0n,bit(l-1)):poly(bit(-l-1)));return p}),M,terms),seen=new Set();
for(let st of c.stages){
if(!P.length||P.length===1&&P[0].size===1&&P[0].has(0n)||!Number.isInteger(st.v)||st.v<0||st.v>=s.n||seen.has(st.v))return {ok:false,work:M.work};
seen.add(st.v);let mask=bit(st.v),rest=[],pairs=[];
for(let p of P){let lo=zero(),hi=zero(),used=false;for(let x of p){M.tick();if(x&mask){used=true;toggle(hi,x^mask)}else{lo.add(x);toggle(hi,x)}}if(used)pairs.push({lo,hi});else rest.push(p)}
let pivot=pairs.find(q=>{let a=add(q.lo,q.hi);return a.size===1&&a.has(0n)});
if(st.method!==(pivot?"functional":"rank"))return {ok:false,work:M.work};
function put(p){if(rest.length>=eqCap)throw Error("equations");rest.push(p);M.tick()}
if(pivot){for(let q of pairs)if(q!==pivot)put(add(prod(add(one(),pivot.lo),q.lo),prod(pivot.lo,q.hi)))}
else for(let i=0;i<pairs.length;i++){
let q=pairs[i];put(prod(q.lo,q.hi));for(let j=0;j<i;j++){let r=pairs[j];put(add(prod(q.lo,r.hi),prod(r.lo,q.hi)))}
}
P=norm(rest,M,terms);if(JSON.stringify(encode(P))!==JSON.stringify(st.after))return {ok:false,work:M.work};
}
let sat=P.length===0,unsat=P.length===1&&P[0].size===1&&P[0].has(0n);
if(c.status==="UNSAT")return {ok:unsat&&c.witness===null,work:M.work};
if(!sat||typeof c.witness!=="string"||!/^(0|[1-9][0-9]*)$/.test(c.witness)||c.witness.length>bit(s.n).toString().length)return {ok:false,work:M.work};
let x=BigInt(c.witness);M.tick(s.clauses.reduce((a,c)=>a+c.length+1,0));return {ok:x<bit(s.n)&&holds(s,x),work:M.work};
}catch{return {ok:false,work:M.work}}
}
function brute(s){for(let x=0n;x<bit(s.n);x++)if(holds(s,x))return "SAT";return "UNSAT"}
let seed=0x1243abn;function rand(n){seed^=seed<<13n;seed^=seed>>17n;seed^=seed<<5n;seed&=0xffffffffn;return Number(seed%BigInt(n))}
let random=0,unsat=0,unknown=0,tamper=0,rankSteps=0,functionalSteps=0;
for(let i=0;i<240;i++){let n=3+rand(6),s={n,clauses:Array.from({length:3+rand(28)},()=>{let vs=[];while(vs.length<3){let v=1+rand(n);if(!vs.includes(v))vs.push(v)}return vs.map(v=>rand(2)?v:-v)})};let truth=brute(s);if(truth==="UNSAT")unsat++;
for(let policy of ["forward","adaptive","guided"]){let c=run(s,policy);if(c.status==="UNKNOWN"){unknown++;continue}let v=verify(s,c);ok(c.status===truth&&v.ok,"random");random++;rankSteps+=c.stats.rank;functionalSteps+=c.stats.functional;
if(c.stages.length){let bad={...c,stages:c.stages.map(x=>({...x,after:x.after.map(a=>a.slice())}))};bad.stages[0].after.push(["0"]);ok(!verify(s,bad).ok,"tamper");tamper++}}}
function xorClause(vars,target){let C=[];for(let x=0;x<2**vars.length;x++){let p=0;for(let i=0;i<vars.length;i++)p^=(x>>i)&1;if(p!==target)C.push(vars.map((v,i)=>(x>>i)&1?-v:v))}return C}
function summary(s,policy,budget=2000000){let c=run(s,policy,budget),v=c.status==="UNKNOWN"?{ok:false,work:0}:verify(s,c,12000000);if(c.status!=="UNKNOWN")ok(v.ok,"structured check");return {status:c.status,reason:c.reason??null,...c.stats,checker:v.work}}
let equality=[],linear=[],hidden=[];
for(let n of [4,8,16,32,64]){
let s={n:2*n,clauses:[]};for(let i=1;i<=n;i++)s.clauses.push([i,-(n+i)],[-i,n+i]);
let a=summary(s,"forward",6000000),b=summary(s,"adaptive",6000000);ok(a.status==="SAT"&&b.status==="SAT","equality");equality.push({pairs:n,explicitFrontier:(1n<<BigInt(n)).toString(),forward:a,adaptive:b});
}
for(let n of [8,16,32,64]){
let s={n,clauses:[]};for(let i=1;i<n-1;i++)s.clauses.push(...xorClause([i,i+1,i+2],i%2));s.clauses.push([1],[-2]);
let a=summary(s,"forward",6000000),b=summary(s,"adaptive",6000000);ok(a.status==="SAT"&&b.status==="SAT","linear");linear.push({n,forward:a,adaptive:b});
}
// A star with central coordinate numbered first. Generic rank elimination
// produces many pair constraints; adaptive trial seeks leaf coordinates.
for(let n of [8,16,32,64]){
let s={n,clauses:[]};for(let i=2;i<=n;i++)s.clauses.push([1,i],[-1,-i]); // equality-like, nonfunctional in raw clause equations
let a=summary(s,"forward",6000000),b=summary(s,"adaptive",6000000);ok(b.status==="SAT","star");if(a.status!=="UNKNOWN")ok(a.status==="SAT","star forward");hidden.push({n,forward:a,adaptive:b});
}
let guided=[];
for(let n of [8,16,32,64]){
 let a={n:2*n,clauses:[]},b={n,clauses:[]},c={n,clauses:[]};
 for(let i=1;i<=n;i++)a.clauses.push([i,-(n+i)],[-i,n+i]);
 for(let i=1;i<n-1;i++)b.clauses.push(...xorClause([i,i+1,i+2],i%2));b.clauses.push([1],[-2]);
 for(let i=2;i<=n;i++)c.clauses.push([1,i],[-1,-i]);
 let q=[a,b,c].map(s=>summary(s,"guided",6000000));ok(q.every(r=>r.status==="SAT"),"guided control");
 guided.push({n,equality:q[0],linear:q[1],star:q[2]});
}
let dense=[];
for(let i=0;i<12;i++){let n=18,s={n,clauses:Array.from({length:78},()=>{let vs=[];while(vs.length<3){let v=1+rand(n);if(!vs.includes(v))vs.push(v)}return vs.map(v=>rand(2)?v:-v)})};let a=summary(s,"forward",300000),b=summary(s,"adaptive",300000);let g=summary(s,"guided",300000);dense.push({i,guided:g.status,guidedReason:g.reason,guidedWork:g.work,forward:a.status,forwardReason:a.reason,adaptive:b.status,adaptiveReason:b.reason,forwardWork:a.work,adaptiveWork:b.work});if(a.status!=="UNKNOWN"&&b.status!=="UNKNOWN")ok(a.status===b.status,"dense divergence")}
let c=run({n:1,clauses:[[1],[-1]]},"adaptive");ok(c.status==="UNSAT"&&verify({n:1,clauses:[[1],[-1]]},c).ok,"contradiction");
ok(run({n:2,clauses:[[1,2]]},"adaptive",0).status==="UNKNOWN","budget");
return {guided,randomComparisons:random,randomUnsat:unsat,randomRefusals:unknown,tamperRefusals:tamper,rankSteps,functionalSteps,equality,linear,hidden,dense,contradiction:true,budgetRefused:true};
}
console.log(JSON.stringify(campaign(),null,2));
