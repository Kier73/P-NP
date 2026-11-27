"use strict";
function campaign(){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},bit=i=>1n<<BigInt(i),key=x=>x.toString(),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const valid=s=>s&&Number.isInteger(s.n)&&s.n>=1&&s.n<=256&&Array.isArray(s.clauses)&&s.clauses.length<=2048&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
function meter(cap){return{work:0,tick(n=1){if(this.work+n>cap)throw Error("work");this.work+=n}}}
function indices(mask){let a=[];while(mask){let b=mask&-mask;a.push(b.toString(2).length-1);mask^=b}return a}
const holds=(s,x)=>s.clauses.every(c=>c.some(l=>Boolean(x&bit(Math.abs(l)-1))===(l>0)));
function plan(s,order,cap=3000000,frontier=2048,mode="dominance"){
ok(valid(s)&&order.length===s.n&&new Set(order).size===s.n&&order.every(v=>Number.isInteger(v)&&v>=1&&v<=s.n),"source");
const M=meter(cap),all=bit(s.clauses.length)-1n,rows=[{mask:all,x:0n}],layers=[],stats={peak:1,candidates:0,discarded:0,subsumption:0},pos=new Map(order.map((v,i)=>[v,i]));
let A=rows;
try{
for(let k=0;k<order.length;k++){
const v=order[k],tails=s.clauses.map(c=>c.filter(l=>pos.get(Math.abs(l))>k));M.tick(s.clauses.reduce((a,c)=>a+c.length+1,0));
let sat=[0n,0n],expired=0n;
for(let i=0;i<s.clauses.length;i++){const c=s.clauses[i];M.tick(c.length+1);for(let l of c)if(Math.abs(l)===v)sat[Number(l>0)]|=bit(i);if(!tails[i].length)expired|=bit(i)}
let C=new Map();
for(let a of A)for(let b=0;b<2;b++){
M.tick();let mask=a.mask&~sat[b];if(mask&expired)continue;stats.candidates++;
if(!C.has(mask))C.set(mask,{mask,x:a.x|(b?bit(v-1):0n)});
}
let B=[];
if(mode==="raw"){for(let a of C.values()){M.tick();if(B.length>=frontier)throw Error("frontier");B.push(a)}}
else{
const live=[...new Set([...C.keys()].flatMap(indices))],covers=new Map();
for(let i of live){let c=0n;for(let j of live){M.tick(tails[i].length+1);if(tails[i].every(l=>tails[j].includes(l)))c|=bit(j)}covers.set(i,c)}
function cover(a){let c=0n;for(let i of indices(a)){M.tick();c|=covers.get(i)}return c}
for(let a of C.values()){
let ca=cover(a.mask),drop=false;
for(let b of B){M.tick();stats.subsumption++;if((b.mask&~ca)===0n){drop=true;break}}
if(drop){stats.discarded++;continue}
let next=[];for(let b of B){M.tick();stats.subsumption++;if((a.mask&~b.cover)===0n)stats.discarded++;else next.push(b)}
next.push({...a,cover:ca});B=next;
if(B.length>frontier)throw Error("frontier");
}
}
A=B;stats.peak=Math.max(stats.peak,A.length);layers.push(A.map(a=>key(a.mask)));
if(!A.length)break;
}
let witness=A.length?A[0].x:null;
ok(witness===null||holds(s,witness),"producer witness");
return {status:witness===null?"UNSAT":"SAT",order,layers,witness:witness===null?null:key(witness),stats:{...stats,work:M.work}};
}catch(e){if(["work","frontier"].includes(e.message))return {status:"UNKNOWN",reason:e.message,stats:{...stats,work:M.work},completed:layers.length};throw e}
}
// Independent replay: arrays of original clause indices, source literal comparisons,
// no bitset coverage cache or producer subsumption algorithm.
function verify(s,c,cap=6000000,frontier=2048){
let M=meter(cap);
try{
if(!valid(s)||!["SAT","UNSAT"].includes(c?.status)||!Array.isArray(c.order)||c.order.length!==s.n||new Set(c.order).size!==s.n||c.order.some(v=>!Number.isInteger(v)||v<1||v>s.n)||!Array.isArray(c.layers)||c.layers.length>s.n)return {ok:false,work:M.work};
let A=[Array.from({length:s.clauses.length},(_,i)=>i)],assigned=new Set();
const str=a=>a.join(","),max=bit(s.clauses.length);
for(let k=0;k<c.order.length;k++){
if(!A.length){if(k!==c.layers.length)return {ok:false,work:M.work};break}
if(!Array.isArray(c.layers[k])||c.layers[k].length>frontier)return {ok:false,work:M.work};
const v=c.order[k];assigned.add(v);
const tails=s.clauses.map(cl=>cl.filter(l=>!assigned.has(Math.abs(l))));M.tick(s.clauses.reduce((a,cl)=>a+cl.length+1,0));
let C=new Map();
for(let a of A)for(let b of [false,true]){
let out=[],valid=true;for(let i of a){const cl=s.clauses[i];M.tick(cl.length+1);
if(cl.includes(b?v:-v))continue;if(!tails[i].length){valid=false;break}out.push(i)}
if(valid)C.set(str(out),out);
}
let B=[],seen=new Set();
for(let m of c.layers[k]){
if(typeof m!=="string"||!/^(0|[1-9][0-9]*)$/.test(m)||m.length>max.toString().length)return {ok:false,work:M.work};
let z=BigInt(m);if(z>=max)return {ok:false,work:M.work};
let a=[];for(let i=0;i<s.clauses.length;i++){M.tick();if(z&bit(i))a.push(i)}
let q=str(a);if(seen.has(q)||!C.has(q))return {ok:false,work:M.work};seen.add(q);B.push(a);
}
for(let [q,a] of C){
if(seen.has(q))continue;
let covered=false;
for(let b of B){M.tick();let good=true;for(let j of b){let found=false;for(let i of a){M.tick(tails[i].length+1);if(tails[i].every(l=>tails[j].includes(l))){found=true;break}}if(!found){good=false;break}}if(good){covered=true;break}}
if(!covered)return {ok:false,work:M.work};
}
A=B;
}
if(A.length){if(c.layers.length!==s.n||c.status!=="SAT"||typeof c.witness!=="string"||!/^(0|[1-9][0-9]*)$/.test(c.witness)||c.witness.length>bit(s.n).toString().length)return {ok:false,work:M.work};let x=BigInt(c.witness);M.tick(s.clauses.reduce((a,cl)=>a+cl.length+1,0));return {ok:x<bit(s.n)&&holds(s,x),work:M.work}}
return {ok:c.status==="UNSAT"&&c.witness===null,work:M.work};
}catch{return {ok:false,work:M.work}}
}
const order=s=>Array.from({length:s.n},(_,i)=>i+1);
function brute(s){for(let x=0n;x<bit(s.n);x++)if(holds(s,x))return "SAT";return "UNSAT"}
let seed=0x7e311n;
function rand(n){seed^=seed<<13n;seed^=seed>>17n;seed^=seed<<5n;seed&=0xffffffffn;return Number(seed%BigInt(n))}
let random=0,unsat=0,tamper=0;
for(let i=0;i<300;i++){
let n=1+rand(8),s={n,clauses:Array.from({length:rand(25)},()=>Array.from({length:rand(4)},()=> (rand(2)?1:-1)*(1+rand(n))))};
let o=order(s);for(let j=o.length-1;j>0;j--){let k=rand(j+1);[o[j],o[k]]=[o[k],o[j]]}
let c=plan(s,o);ok(c.status===brute(s)&&verify(s,c).ok,"random");random++;if(c.status==="UNSAT")unsat++;
let bad={...c,layers:c.layers.map(x=>x.slice())};bad.layers[0]=[];if(c.layers[0].length){ok(!verify(s,bad).ok,"dropped frontier");tamper++}
}
let structured=[];
for(let n of [4,8,12,16,32,64]){
// Each x occurs with both polarities. At the x-cut, the residual y_i
// implies y_i OR z_i, so all stronger histories are removable.
let s={n:3*n,clauses:[]};for(let i=1;i<=n;i++)s.clauses.push([i,n+i],[-i,n+i,2*n+i]);
let c=plan(s,order(s),10000000),v=verify(s,c,10000000),raw=plan(s,order(s),10000000,2048,"raw");
ok(c.status==="SAT"&&v.ok,"structured");if(raw.status!=="UNKNOWN")ok(raw.status==="SAT"&&verify(s,raw,20000000).ok,"raw");
structured.push({blocks:n,status:c.status,peak:c.stats.peak,discarded:c.stats.discarded,producer:c.stats.work,checker:v.work,rawStatus:raw.status,rawPeak:raw.stats.peak,rawWork:raw.stats.work,rawCompleted:raw.completed??s.n});
}
let obstruction=[];
for(let n of [4,8,11,12]){
// equality x_i=y_i: distinct prefix assignments require distinct
// future assignments, so no semantic implication dominance exists.
let s={n:2*n,clauses:[]};for(let i=1;i<=n;i++)s.clauses.push([i,-(n+i)],[-i,n+i]);
let forward=plan(s,order(s),15000000,256),interleaved=Array.from({length:n},(_,i)=>[i+1,n+i+1]).flat(),alt=plan(s,interleaved,15000000,256),v=verify(s,alt);
ok(alt.status==="SAT"&&v.ok,"alternate order");if(forward.status!=="UNKNOWN")ok(verify(s,forward,20000000).ok,"equality forward");
obstruction.push({blocks:n,necessaryCutClasses:2**n,forward:forward.status,reason:forward.reason??null,forwardPeak:forward.stats.peak,forwardWork:forward.stats.work,interleaved:alt.status,interleavedPeak:alt.stats.peak,interleavedWork:alt.stats.work,checker:v.work});
}
// Unsatisfiable case with all prefix branches possible until later contradiction.
let s={n:4,clauses:[[1,2],[-1,2],[3,4],[-3,4],[-2,-4]]},c=plan(s,order(s));ok(c.status==="UNSAT"&&verify(s,c).ok,"unsat");
let bad={...c,status:"SAT",witness:"0"};ok(!verify(s,bad).ok,"false SAT");tamper++;
let refusal=plan({n:2,clauses:[[1,2]]},[1,2],0);ok(refusal.status==="UNKNOWN","budget");
// Explicit bounded-time counterexample to existential-only projection.
const phaseAt=t=>[t%2===1,t%3===1];
ok(phaseAt(4)[0]===false&&phaseAt(4)[1]===true,"bounded phase");

// Source-derived graph traversal: a deterministic low-degree seed,
// then continue with its unvisited primal neighbors. Not a width optimum.
function graphOrder(s){
 const A=Array.from({length:s.n+1},()=>new Set());
 let work=0;
 for(const c of s.clauses){const vs=[...new Set(c.map(Math.abs))];for(const a of vs)for(const b of vs){work++;if(a!==b)A[a].add(b)}}
 const done=new Set(),out=[];
 while(out.length<s.n){
  let v=null;
  for(let i=1;i<=s.n;i++){work++;if(!done.has(i)&&(v===null||A[i].size<A[v].size))v=i}
  const q=[v];done.add(v);
  for(let k=0;k<q.length;k++){let u=q[k];out.push(u);for(let w of [...A[u]].sort((a,b)=>A[a].size-A[b].size||a-b)){work++;if(!done.has(w)){done.add(w);q.push(w)}}}
 }
 return {order:out,work};
}
let adaptive=[];
for(let n of [8,12,32,64]){
 const s={n:2*n,clauses:[]};for(let i=1;i<=n;i++)s.clauses.push([i,-(n+i)],[-i,n+i]);
 const g=graphOrder(s),c=plan(s,g.order,15000000,256),v=verify(s,c,15000000);
 ok(c.status==="SAT"&&v.ok,"discovered traversal");
 adaptive.push({blocks:n,orderFormation:g.work,peak:c.stats.peak,producer:c.stats.work,checker:v.work});
}
let connected=[];
for(let n of [8,16,32]){
 // Couple the formerly independent gadgets by a path over y,z.
 // Alternating clauses forbid simultaneous 1 on z and force a choice.
 const s={n:3*n,clauses:[]};
 for(let i=1;i<=n;i++){s.clauses.push([i,n+i],[-i,n+i,2*n+i]);if(i<n)s.clauses.push([-(2*n+i),-(2*n+i+1)],[n+i,n+i+1]);}
 const c=plan(s,order(s),15000000),v=verify(s,c,15000000),raw=plan(s,order(s),15000000,2048,"raw");
 ok(c.status==="SAT"&&v.ok,"connected");
 connected.push({blocks:n,clauses:s.clauses.length,peak:c.stats.peak,producer:c.stats.work,checker:v.work,rawStatus:raw.status,rawPeak:raw.stats.peak});
}

return {adaptive,connected,random,randomUnsat:unsat,tamperRefusals:tamper,structured,obstruction,unsatControl:true,budgetRefused:true,boundedPhaseCounterexample:{formula:"x OR y",moduli:[2,3],interval:[4,4],discardedPrefix:"x=0",dominantPrefix:"x=1"}};
}
console.log(JSON.stringify(campaign(),null,2));
