"use strict";
function campaign(){
"use strict";
const ok=(x,m)=>{if(!x)throw Error(m)};
const mod=(x,m)=>(x%m+m)%m;
const bit=i=>1n<<BigInt(i);
const parity=x=>{let v=0;while(x){x&=x-1n;v^=1}return v};
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
function egcd(a,b){let x=1n,y=0n;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y]}return [a,x]}
function validateRec(s){ok(Number.isInteger(s.r)&&s.r>=1&&s.r<=256&&typeof s.p==="bigint"&&s.p>=bit(s.r)&&s.p<bit(s.r+1)&&typeof s.init==="bigint"&&s.init>=0n&&s.init<bit(s.r),"recurrence domain")}
function jump(s,t){
validateRec(s);ok(typeof t==="bigint"&&t>=0n,"coordinate");
const top=bit(s.r);let work=0;
function mul(a,b){let z=0n;while(b){work++;if(b&1n)z^=a;b>>=1n;a<<=1n;if(a&top)a^=s.p}return z}
let a=1n,x=s.r===1?s.p^top:2n;
while(t){if(t&1n)a=mul(a,x);t>>=1n;if(t)x=mul(x,x)}
const first=a;let window=0n;
for(let i=0;i<s.r;i++){window|=BigInt(parity(a&s.init))<<BigInt(i);a<<=1n;if(a&top)a^=s.p}
return {window,work,first};
}
function step(s,x){return (x>>1n)|(BigInt(parity(x&(s.p^bit(s.r))))<<BigInt(s.r-1))}
function matrixJump(s,t){
validateRec(s);
let cols=Array.from({length:s.r},(_,i)=>step(s,bit(i))),v=s.init;
function apply(c,x){let y=0n;for(let j=0;j<c.length;j++)if(x&bit(j))y^=c[j];return y}
while(t){if(t&1n)v=apply(cols,v);t>>=1n;if(t)cols=cols.map(c=>apply(cols,c))}
return v;
}
function decide(s,start,end=null){
ok(typeof start==="bigint"&&start>=0n&&(end===null||typeof end==="bigint"&&end>=start),"interval");
let {window,work}=jump(s,start), length=end===null?s.r:Number(end-start+1n>BigInt(s.r)?BigInt(s.r):end-start+1n);
let relevant=window&(bit(length)-1n),hit=null;
if(relevant){let i=0;while(!(relevant&bit(i)))i++;hit=start+BigInt(i)}
return {hit,window,length,work};
}
function verifyRec(s,start,end,c){
try{validateRec(s);if(typeof start!=="bigint"||start<0n||end!==null&&(typeof end!=="bigint"||end<start))return false;
const w=matrixJump(s,start);
const l=end===null?s.r:Number(end-start+1n<BigInt(s.r)?end-start+1n:BigInt(s.r));
if(c.window!==w||c.length!==l)return false;
for(let i=0;i<l;i++)if(w&bit(i))return c.hit===start+BigInt(i);
return c.hit===null;}catch{return false}
}
function validTerms(terms){ok(Array.isArray(terms)&&terms.length<=256,"term budget");for(const term of terms){ok(Array.isArray(term)&&term.length<=256,"constraint budget");for(const c of term)ok(Array.isArray(c)&&c.length===2&&typeof c[0]==="bigint"&&c[0]>0n&&typeof c[1]==="bigint"&&c[1]>=0n&&c[1]<c[0],"congruence")}}
function firstAt(a,m,start){return start+mod(a-start,m)}
function mergeTerm(term,start,end){
let a=0n,m=1n,work=0;
for(let i=0;i<term.length;i++){
const [n,b]=term[i], [g,x]=egcd(m,n);
work++;
if((b-a)%g!==0n){for(let j=0;j<i;j++){let [u,v]=term[j];if((b-v)%gcd(n,u)!==0n)return {kind:"incompatible",pair:[j,i],work}}throw Error("CRT pair theorem")}
const k=mod((b-a)/g*x,n/g);a+=m*k;m*=n/g;a=mod(a,m);
}
const t=firstAt(a,m,start);
return {kind:"class",a,m,hit:end!==null&&t>end?null:t,work};
}
function phaseDecide(terms,start,end){
validTerms(terms);ok(typeof start==="bigint"&&start>=0n&&(end===null||typeof end==="bigint"&&end>=start),"interval");
let proofs=terms.map(t=>mergeTerm(t,start,end)),hit=null;
for(const c of proofs)if(c.kind==="class"&&c.hit!==null&&(hit===null||c.hit<hit))hit=c.hit;
return {proofs,hit};
}
function verifyPhase(terms,start,end,c){
try{validTerms(terms);if(typeof start!=="bigint"||start<0n||end!==null&&(typeof end!=="bigint"||end<start)||!Array.isArray(c.proofs)||c.proofs.length!==terms.length)return false;
let best=null;
for(let i=0;i<terms.length;i++){
let p=c.proofs[i],term=terms[i];
if(p.kind==="incompatible"){
if(!Array.isArray(p.pair)||p.pair.length!==2||!p.pair.every(j=>Number.isInteger(j)&&j>=0&&j<term.length))return false;
let [u,v]=term[p.pair[0]],[m,a]=term[p.pair[1]];
if((a-v)%gcd(u,m)===0n)return false;continue;
}
if(p.kind!=="class"||typeof p.a!=="bigint"||typeof p.m!=="bigint"||p.a<0n||p.a>=p.m)return false;
let l=1n;for(const [m,a] of term){l=l/gcd(l,m)*m;if(p.a%m!==a)return false}
if(p.m!==l)return false;
const t=p.a>=start?p.a:p.a+((start-p.a+l-1n)/l)*l;
const h=end!==null&&t>end?null:t;
if(p.hit!==h)return false;if(h!==null&&(best===null||h<best))best=h;
}
return c.hit===best;}catch{return false}
}
let seed=0x99cafe1n;
function rand(){seed^=seed<<13n;seed^=seed>>17n;seed^=seed<<5n;seed&=0xffffffffn;return seed}
const rnd=n=>Number(rand()%BigInt(n));
let recurrenceChecks=0,hugeChecks=0,phaseChecks=0,phaseUnbounded=0,noHits=0,tamper=0,phaseNoHits=0;
for(let i=0;i<256;i++){
let r=1+rnd(16),s={r,p:bit(r)|(rand()&(bit(r)-1n)),init:rand()&(bit(r)-1n)};
let start=BigInt(rnd(200)),end=start+BigInt(rnd(40)),c=decide(s,start,end);
let v=s.init;for(let t=0n;t<start;t++)v=step(s,v);
let h=null;for(let t=start;t<=end;t++){if(v&1n){h=t;break}v=step(s,v)}
ok(c.hit===h&&verifyRec(s,start,end,c),"bounded recurrence");recurrenceChecks++;if(h===null)noHits++;
const big=10n**100n+rand(),u=decide(s,big,null);ok(verifyRec(s,big,null,u),"huge recurrence");hugeChecks++;
ok(!verifyRec(s,start,end,{...c,window:c.window^1n}),"tamper recurrence");tamper++;
}
// Exhaustive order <=4, all coefficient and initial masks, start 0..5,
// compare both bounded and unbounded using the exact finite-state orbit.
let exhaustive=0;
for(let r=1;r<=4;r++)for(let p=0n;p<bit(r);p++)for(let init=0n;init<bit(r);init++){
let s={r,p:p|bit(r),init};for(let start=0n;start<6n;start++){
let v=init;for(let t=0n;t<start;t++)v=step(s,v);let seen=new Set(),h=null,t=start;
while(!seen.has(v)){seen.add(v);if(v&1n){h=t;break}v=step(s,v);t++}
let c=decide(s,start,null);ok(c.hit===h&&verifyRec(s,start,null,c),"exhaustive recurrence");exhaustive++;
}}
for(let i=0;i<400;i++){
let terms=Array.from({length:rnd(5)},()=>Array.from({length:rnd(5)},()=>{let m=BigInt(1+rnd(12));return [m,rand()%m]}));
let start=BigInt(rnd(80)),end=start+BigInt(rnd(120)),c=phaseDecide(terms,start,end),h=null;
for(let t=start;t<=end;t++)if(terms.some(q=>q.every(([m,a])=>t%m===a))){h=t;break}
ok(c.hit===h&&verifyPhase(terms,start,end,c),"phase bounded");phaseChecks++;if(h===null)phaseNoHits++;
// lcm(1,...,12)=27720, sufficient for complete periodic brute oracle.
let u=phaseDecide(terms,start,null),v=null;for(let t=start;t<start+27720n;t++)if(terms.some(q=>q.every(([m,a])=>t%m===a))){v=t;break}
ok(u.hit===v&&verifyPhase(terms,start,null,u),"phase unbounded");phaseUnbounded++;
ok(!verifyPhase(terms,start,end,{...c,hit:c.hit===null?start:null}),"tamper phase");tamper++;
}
const primes=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n,59n,61n,67n,71n,73n,79n,83n,89n,97n];
let delayed=[];
for(const k of [4,8,12,16,20,25]){
const ps=primes.slice(0,k),M=ps.reduce((a,b)=>a*b,1n),terms=[ps.map(p=>[p,p-1n])];
const c=phaseDecide(terms,0n,M-1n),n=phaseDecide(terms,0n,M-2n);
ok(c.hit===M-1n&&n.hit===null&&verifyPhase(terms,0n,M-1n,c)&&verifyPhase(terms,0n,M-2n,n),"delayed");
let start=10n**100n+123n,huge=phaseDecide(terms,start,null);
ok(verifyPhase(terms,start,null,huge)&&huge.hit%M===M-1n&&huge.hit-start<M,"huge phase");
delayed.push({clocks:k,period:M.toString(),first_hit:c.hit.toString(),exact_scalar_rank:M.toString(),crt_merges:c.proofs[0].work,huge_first_hit:huge.hit.toString()});
}
const clash=[[[6n,1n],[10n,2n]]], bad=phaseDecide(clash,0n,null);ok(bad.hit===null&&verifyPhase(clash,0n,null,bad),"incompatible");
ok(!verifyPhase(clash,0n,null,{...bad,proofs:[{kind:"incompatible",pair:[0,0]}]}),"forged contradiction");tamper++;
const compatible=[[[6n,1n],[10n,3n]]],good=phaseDecide(compatible,0n,null);ok(good.hit===13n&&verifyPhase(compatible,0n,null,good),"shared gcd");
ok(!verifyPhase(compatible,0n,null,{...good,proofs:[{...good.proofs[0],m:60n}]}),"nonminimal modulus");tamper++;
// SAT embedding: all Boolean assignments occur in the CRT clock product,
// without assuming SAT is efficiently solvable by the phase language.
let satEmbeddings=0;
for(let n=1;n<=7;n++)for(let x=0;x<2**n;x++){
let q=primes.slice(0,n).map((p,i)=>[p,BigInt((x>>i)&1)]),c=phaseDecide([q],0n,null);
ok(verifyPhase([q],0n,null,c)&&q.every(([p,a])=>c.hit%p===a),"assignment embedding");satEmbeddings++;
}
return {recurrenceChecks,hugeChecks,exhaustiveRecurrenceChecks:exhaustive,recurrenceBoundedNoHits:noHits,phaseChecks,phaseUnbounded,phaseBoundedNoHits:phaseNoHits,tamperRefusals:tamper,satAssignmentEmbeddings:satEmbeddings,delayed};
}
console.log(JSON.stringify(campaign(),null,2));
