// SG-014: multi-observer time-coordinate frontier and independent congruence replay.
function makeObservers(T){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},lcm=(a,b)=>a/gcd(a,b)*b,mod=(x,m)=>(x%m+m)%m;
const bind=s=>JSON.stringify({coeff:s.coeff,initial:s.initial}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length>=1&&s.coeff.length<=12&&Array.isArray(s.initial)&&s.initial.length===s.coeff.length&&[...s.coeff,...s.initial].every(x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,38})$/.test(x));
function inverse(a,m){let x=1n,y=0n,b=m;while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}ok(a===1n,"inverse");return mod(x,m)}
function merge(a,m,b,n){let g=gcd(m,n);if((b-a)%g)return null;let q=n/g,k=q===1n?0n:mod((b-a)/g*inverse(m/g,q),q);return mod(a+m*k,m*q)}
function meter(limit){return {work:0,tick(){if(this.work>=limit)throw Error("join-budget");this.work++}}}
function at(o,t){return o.states[t<o.states.length?t:o.mu+(t-o.mu)%o.period][0]}
function constraints(os){return os.map(o=>({m:BigInt(o.period),r:o.states.flatMap((x,i)=>i>=o.mu&&x[0]===0?[BigInt(i%o.period)]:[])}))}
function join(C,limit=1000000,cap=100000){
 let M=meter(limit),P=1n,F=Array(C.length+1).fill(1n);for(let j=C.length-1;j>=0;j--)F[j]=lcm(F[j+1],C[j].m);
 let A=new Map([[0n,0n]]),layers=[],peak=1;
 try{for(let j=0;j<C.length;j++){let {m,r}=C[j],Q=lcm(P,m),keep=gcd(Q,F[j+1]),B=new Map(),g=gcd(P,m),buckets=new Map();
 for(let b of r){M.tick();let k=b%g,list=buckets.get(k)||[];list.push(b);buckets.set(k,list)}
 for(let a of A.values())for(let b of buckets.get(a%g)||[]){M.tick();let z=merge(a,P,b,m),key=z%keep;if(!B.has(key)){if(B.size>=cap)throw Error("frontier-cap");B.set(key,z)}}
 layers.push({period:String(Q),retainedModulus:String(keep),classes:B.size});A=B;P=Q;peak=Math.max(peak,A.size);if(!A.size)break}
 return {status:A.size?"compatible":"empty",witness:A.size?String(A.values().next().value):null,period:String(F[0]),peak,layers,work:M.work}
 }catch(e){if(["join-budget","frontier-cap"].includes(e.message))return {status:"UNKNOWN",reason:e.message,work:M.work,peak,layers};throw e}
}
// Independent replay: maintain only projected residue sets, solve the two-modulus
// CRT in the opposite orientation and verify every retained frontier cardinality.
function replay(C,expected,limit=1000000,cap=100000){
 let M=meter(limit),P=1n,A=new Set([0n]),F=Array(C.length+1).fill(1n);for(let i=C.length-1;i>=0;i--)F[i]=lcm(C[i].m,F[i+1]);let layers=[];
 try{for(let j=0;j<C.length;j++){let {m,r}=C[j],old=gcd(P,F[j]),Q=lcm(P,m),keep=gcd(Q,F[j+1]),B=new Set(),g=gcd(old,m),h=old/g;
 // keep divides lcm(old,m): no forgotten prefix coordinate is needed.
 if(lcm(old,m)%keep!==0n)return false;
 for(let a of A)for(let b of r){M.tick();if((a-b)%g)continue;let k=h===1n?0n:mod((a-b)/g*inverse(m/g,h),h);let x=mod(b+m*k,keep);B.add(x);if(B.size>cap)return false}
 layers.push({period:String(Q),retainedModulus:String(keep),classes:B.size});A=B;P=Q;if(!A.size)break}
 return !A.size&&same(layers,expected)
 }catch{return false}
}
function exclude(s,moduli,{orbitLimit=50000,joinWork=1000000,frontier=100000,verification=5000000}={}){
 ok(valid(s)&&Array.isArray(moduli)&&moduli.length>0&&moduli.length<=32&&new Set(moduli).size===moduli.length&&moduli.every(p=>Number.isInteger(p)&&p>=2&&p<=1000),"source");
 ok([joinWork,frontier,verification].every(n=>Number.isSafeInteger(n)&&n>=1&&n<=20000000),"budget");
 let os=[],attempts=[],states=0;for(let p of moduli){let o=T.modOrbit(s,p,orbitLimit);states+=o.states?.length??o.visited;attempts.push({modulus:p,status:o.status,visited:o.states?.length??o.visited});if(o.status==="exact")os.push(o)}
 const base={source:bind(s),attempts,orbitVisits:states};
 if(!os.length)return {...base,status:"UNKNOWN",reason:"no-closed-orbit"};
 // Try growing the collection; use a closed subset, never interpret a refusal as exclusion.
 let spent=0,last=null;for(let k=1;k<=os.length;k++){let O=os.slice(0,k),prefix=Math.max(...O.map(o=>o.mu)),prefixWitness=null;for(let t=0;t<prefix;t++)if(O.every(o=>at(o,t)===0)){prefixWitness=t;break}
 let C=constraints(O),J=join(C,Math.max(0,joinWork-spent),frontier);spent+=J.work;last={prefixWitness,...J};
 if(prefixWitness===null&&J.status==="empty"){let r={...base,status:"proved-no-zero",orbits:O,proof:{prefix,layers:J.layers},metrics:{joinWork:spent,peak:J.peak,combinedPeriod:J.period}};if(verify(s,r,verification,frontier))return r;return {...base,status:"UNKNOWN",reason:"verification-refused",residual:last,joinWork:spent}}
 if(J.status==="UNKNOWN")return {...base,status:"UNKNOWN",reason:J.reason,residual:last,joinWork:spent}
 if(J.status==="compatible"){let a=BigInt(J.witness),p=BigInt(J.period);if(a<BigInt(prefix))a+=((BigInt(prefix)-a+p-1n)/p)*p;last.witness=String(a)}
 }
 return {...base,status:"UNKNOWN",reason:"compatible-observations",residual:last,joinWork:spent}
}
function verify(s,r,limit=5000000,cap=100000){try{if(!valid(s)||r?.status!=="proved-no-zero"||r.source!==bind(s)||!Array.isArray(r.orbits)||r.orbits.length<1||r.orbits.length>32||new Set(r.orbits.map(o=>o.modulus)).size!==r.orbits.length||!r.orbits.every(o=>T.checkOrbit(s,o)))return false;
 let prefix=Math.max(...r.orbits.map(o=>o.mu));if(prefix!==r.proof.prefix)return false;for(let t=0;t<prefix;t++)if(r.orbits.every(o=>at(o,t)===0))return false;
 return replay(constraints(r.orbits),r.proof.layers,limit,cap)
 }catch{return false}}
return {exclude,verify,join,replay}
}
module.exports=makeObservers(require('./temporal.js'));
