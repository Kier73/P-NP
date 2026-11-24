// SG-015: compose cyclotomic time projection with integer spectral dominance.
function makeScaled(E){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},integer=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,38})$/.test(x),valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length>=1&&s.coeff.length<=12&&Array.isArray(s.initial)&&s.initial.length===s.coeff.length&&[...s.coeff,...s.initial].every(integer);
const bind=s=>JSON.stringify({coeff:s.coeff,initial:s.initial}),trim=p=>{while(p.length>1&&!p.at(-1))p.pop();return p},zero=p=>p.length===1&&p[0]===0n,add=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0n)+(q[i]||0n)));
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
function mul(a,b,M){let p=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){M.tick();p[i+j]+=a[i]*b[j]}return trim(p)}
function div(a,b,M){let p=a.slice(),q=Array(Math.max(1,a.length-b.length+1)).fill(0n);while(!zero(p)&&p.length>=b.length){let k=p.length-b.length,c=p.at(-1);q[k]=c;for(let j=0;j<b.length;j++){M.tick();p[k+j]-=c*b[j]}trim(p)}return {q:trim(q),r:p}}
const char=s=>[...s.coeff.map(x=>-BigInt(x)),1n];
function recognize(s,M,maxScale,maxPeriod){
 let d=s.coeff.length,C=char(s),phis=[null],found=[],L=1,scales=new Map();
 for(let k=1;k<=2*d*d;k++){let p=Array(k+1).fill(0n);p[0]=-1n;p[k]=1n;for(let j=1;j<k;j++)if(k%j===0){let x=div(p,phis[j],M);ok(zero(x.r),"cyclotomic");p=x.q}phis.push(p);if(p.length>C.length)continue;
 for(let a=1;a<=maxScale;a++){let q=p.map((x,i)=>x*BigInt(a)**BigInt(p.length-1-i)),e=0;while(C.length>=q.length){let r=div(C,q,M);if(!zero(r.r))break;C=r.q;e++}if(e){found.push({a,k,e});L=L/gcd(L,k)*k;scales.set(a,Math.max(e,scales.get(a)||0))}if(C.length===1)break}
 if(C.length===1)break}
 if(C.length!==1)return {reason:"unrecognized-spectral-factor",residual:C.map(String),factors:found};
 if(L>maxPeriod)return {reason:"period-budget",period:L,factors:found};
 return {period:L,bases:[...scales].sort(([a],[b])=>a-b).map(([a,e])=>({a,e})),factors:found}
}
function projected(s,L,bases,M){
 let Q=[1n];for(let {a,e} of bases){let b=BigInt(a)**BigInt(L);for(let j=0;j<e;j++)Q=mul(Q,[-b,1n],M)}
 let d=Q.length-1,coeff=Q.slice(0,-1).map(x=>String(-x)),A=s.initial.map(BigInt);for(let i=A.length;i<L*d;i++){let v=0n;for(let j=0;j<s.coeff.length;j++){M.tick();v+=BigInt(s.coeff[j])*A[i-s.coeff.length+j]}A.push(v)}
 return {Q,sources:Array.from({length:L},(_,r)=>({coeff,initial:Array.from({length:d},(_,i)=>String(A[r+L*i]))})),candidates:bases.map(({a})=>String(BigInt(a)**BigInt(L)))}
}
function verify(s,r,{work=10000000,bits=65536}={}){try{let M=meter(work);if(!valid(s)||r?.source!==bind(s)||!["proved-zero","proved-no-zero"].includes(r.status))return false;
 let {period:L,bases,classes}=r.proof||{};if(!Number.isInteger(L)||L<1||L>120||!Array.isArray(bases)||!bases.length||bases.length>12||!bases.every((b,i)=>Number.isInteger(b.a)&&b.a>=1&&b.a<=64&&Number.isInteger(b.e)&&b.e>=1&&b.e<=12&&(!i||b.a>bases[i-1].a))||bases.reduce((a,b)=>a+b.e,0)>s.coeff.length||!Array.isArray(classes))return false;
 const {Q,sources}=projected(s,L,bases,M),C=char(s),red=p=>div(p,C,M).r;let x=red([0n,1n]),power=[1n],n=L;while(n){if(n%2)power=red(mul(power,x,M));n=Math.floor(n/2);if(n)x=red(mul(x,x,M))}
 let h=[0n];for(let i=Q.length-1;i>=0;i--)h=add(red(mul(h,power,M)),[Q[i]]);if(!zero(h))return false;
 if(r.status==="proved-zero"){if(!integer(r.time)||BigInt(r.time)<0n||classes.length!==1)return false;let c=classes[0],t=BigInt(r.time);return Number.isInteger(c.r)&&c.r>=0&&c.r<L&&t%BigInt(L)===BigInt(c.r)&&c.receipt.status==="proved-zero"&&BigInt(c.receipt.time)===t/BigInt(L)&&E.verify(sources[c.r],c.receipt,{work,bits})}
 return classes.length===L&&classes.every((c,i)=>c.r===i&&c.receipt.status==="proved-no-zero"&&E.verify(sources[i],c.receipt,{work,bits}));
 }catch{return false}}
function solve(s,{work=3000000,verification=10000000,bits=32768,maxScale=8,maxPeriod=120}={}){
 ok(valid(s)&&Number.isInteger(maxScale)&&maxScale>=1&&maxScale<=64&&Number.isInteger(maxPeriod)&&maxPeriod>=1&&maxPeriod<=120,"source");let M=meter(work),source=bind(s);
 try{let a=recognize(s,M,maxScale,maxPeriod);if(a.reason)return {status:"UNKNOWN",source,...a,work:M.work};let {period:L,bases,factors}=a,{sources,candidates}=projected(s,L,bases,M),classes=[],nestedWork=0;
 for(let i=0;i<L;i++){let S=sources[i];if([...S.coeff,...S.initial,...candidates].some(x=>x.length>40))return {status:"UNKNOWN",source,reason:"projected-source-size",period:L,residue:i,work:M.work,nestedWork};
 let q=E.solve(S,{candidates,work:Math.max(0,work-M.work-nestedWork),verification,bits});nestedWork+=q.metrics?.work??q.work??0;if(q.status==="UNKNOWN")return {status:"UNKNOWN",source,reason:"residual-refused",residue:i,residual:q,work:M.work,nestedWork};
 if(q.status==="proved-zero"){let t=BigInt(i)+BigInt(L)*BigInt(q.time),r={status:"proved-zero",source,time:String(t),proof:{period:L,bases,classes:[{r:i,receipt:q}]},metrics:{work:M.work,nestedWork,factors}};return verify(s,r,{work:verification,bits})?r:{status:"UNKNOWN",source,reason:"verification-refused",work:M.work,nestedWork}}
 classes.push({r:i,receipt:q})}
 let r={status:"proved-no-zero",source,proof:{period:L,bases,classes},metrics:{work:M.work,nestedWork,factors}};return verify(s,r,{work:verification,bits})?r:{status:"UNKNOWN",source,reason:"verification-refused",work:M.work,nestedWork}
 }catch(e){if(e.message==="work")return {status:"UNKNOWN",source,reason:"work",work:M.work};throw e}}
return {solve,verify}
}
module.exports=makeScaled(require('./exponential_orbit.js'));
