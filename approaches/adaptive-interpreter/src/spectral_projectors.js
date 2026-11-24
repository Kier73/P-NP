// SG-016: exact coprime characteristic projection and source-qualified components.
function makeDecomposition(){
"use strict";
const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},ok=(x,m)=>{if(!x)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const integer=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,79})$/.test(x),valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length>=1&&s.coeff.length<=12&&Array.isArray(s.initial)&&s.initial.length===s.coeff.length&&[...s.coeff,...s.initial].every(integer);
const bind=s=>JSON.stringify({coeff:s.coeff,initial:s.initial});
const trim=a=>{while(a.length>1&&!a.at(-1))a.pop();return a},zero=a=>a.length===1&&a[0]===0n;
const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n))),neg=a=>a.map(x=>-x);
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return{work:0,tick(){if(this.work>=limit)throw Error("work");this.work++}}}
function mul(a,b,M){let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){M.tick();c[i+j]+=a[i]*b[j]}return trim(c)}
function div(a,b,M){ok(b.at(-1)===1n,"monic");let q=Array(Math.max(1,a.length-b.length+1)).fill(0n),r=a.slice();while(!zero(r)&&r.length>=b.length){let j=r.length-b.length,c=r.at(-1);q[j]=c;for(let i=0;i<b.length;i++){M.tick();r[i+j]-=c*b[i]}trim(r)}return {q:trim(q),r}}
const char=s=>[...s.coeff.map(x=>-BigInt(x)),1n];
function determinant(A,M){let n=A.length;if(!n)return 1n;let a=A.map(r=>r.slice()),p=1n,sign=1n;for(let k=0;k<n-1;k++){let i=k;while(i<n&&!a[i][k])i++;if(i===n)return 0n;if(i!==k){[a[i],a[k]]=[a[k],a[i]];sign=-sign}let v=a[k][k];for(let i=k+1;i<n;i++){for(let j=k+1;j<n;j++){M.tick();let t=a[i][j]*v-a[i][k]*a[k][j];ok(t%p===0n,"det");a[i][j]=t/p}a[i][k]=0n}p=v}return sign*a[n-1][n-1]}
function seq(s,n,M){let a=s.initial.map(BigInt);while(a.length<n){let k=a.length-s.coeff.length,v=0n;for(let j=0;j<s.coeff.length;j++){M.tick();v+=BigInt(s.coeff[j])*a[k+j]}a.push(v)}return a}
function factorsValid(F,d){return Array.isArray(F)&&F.length>0&&F.length<=d&&F.every(f=>Array.isArray(f)&&f.length>=2&&f.length<=d+1&&f.every(integer)&&f.at(-1)==="1")&&F.reduce((n,f)=>n+f.length-1,0)===d}
function verify(s,r,limit=10000000){try{let M=meter(limit);if(!valid(s)||r?.status!=="exact"||r.source!==bind(s)||!factorsValid(r.factors,s.coeff.length)||!integer(r.D)||BigInt(r.D)<=0n||!Array.isArray(r.components)||r.components.length!==r.factors.length)return false;
 let C=char(s),F=r.factors.map(f=>f.map(BigInt)),D=BigInt(r.D),product=[1n],sum=[0n],d=C.length-1;for(let f of F)product=mul(product,f,M);if(!same(product.map(String),C.map(String)))return false;
 let a=seq(s,2*d,M);
 for(let i=0;i<F.length;i++){let c=r.components[i],f=F[i];if(!c||!Array.isArray(c.projector)||c.projector.length<1||c.projector.length>d||!c.projector.every(integer)||!Array.isArray(c.initial)||c.initial.length!==f.length-1||!c.initial.every(integer))return false;
 let P=c.projector.map(BigInt);if(!zero(div(mul(f,P,M),C,M).r)||!zero(div(add(P,[-D]),f,M).r))return false;sum=add(sum,P);
 for(let j=0;j<c.initial.length;j++){let v=0n;for(let k=0;k<P.length;k++){M.tick();v+=P[k]*a[j+k]}if(v!==BigInt(c.initial[j]))return false}}
 return zero(div(add(sum,[-D]),C,M).r)
 }catch{return false}}
function split(s,F,{work=3000000,verification=10000000}={}){ok(valid(s)&&factorsValid(F,s.coeff.length),"source");let M=meter(work),source=bind(s);try{
 let C=char(s),f=F.map(a=>a.map(BigInt)),d=C.length-1,product=[1n];for(let q of f)product=mul(product,q,M);if(!same(product.map(String),C.map(String)))return {source,status:"UNKNOWN",reason:"factor-product",work:M.work};
 // The CRT map sends coefficients of the cofactor times a polynomial of
 // degree below the factor to its residues. Solve the single Bezout identity.
 let columns=[],cofactors=[];for(let q of f){let h=div(C,q,M).q;cofactors.push(h);for(let j=0;j<q.length-1;j++)columns.push([...Array(j).fill(0n),...h])}
 let A=Array.from({length:d},(_,i)=>columns.map(c=>c[i]||0n)),D=determinant(A,M);if(!D)return {source,status:"UNKNOWN",reason:"non-coprime-factors",work:M.work};
 let numer=columns.map((_,j)=>determinant(A.map((row,i)=>row.map((v,k)=>k===j?(i===0?1n:0n):v)),M));if(D<0n){D=-D;numer=numer.map(x=>-x)}let g=numer.reduce((g,x)=>gcd(g,x),D);D/=g;numer=numer.map(x=>x/g);
 let a=seq(s,2*d,M),at=0,components=f.map((q,i)=>{let P=mul(cofactors[i],numer.slice(at,at+=q.length-1),M),initial=Array.from({length:q.length-1},(_,j)=>P.reduce((v,x,k)=>{M.tick();return v+x*a[j+k]},0n));return {projector:P.map(String),initial:initial.map(String)}});
 let r={source,status:"exact",D:String(D),factors:F,components,work:M.work};return verify(s,r,verification)?r:{source,status:"UNKNOWN",reason:"verification-refused",work:M.work}
 }catch(e){if(e.message==="work")return{source,status:"UNKNOWN",reason:"work",work:M.work};throw e}}
function discover(s,{maxDet=32,maxTrace=12,maxPeriod=120,work=3000000}={}){ok(valid(s)&&Number.isInteger(maxDet)&&maxDet>=1&&maxDet<=256&&Number.isInteger(maxTrace)&&maxTrace>=0&&maxTrace<=64&&Number.isInteger(maxPeriod)&&maxPeriod>=1&&maxPeriod<=240,"source");let M=meter(work),C=char(s);try{
 for(let A=2;A<=maxDet;A++)for(let a=-maxTrace;a<=maxTrace;a++){if(a*a>=4*A||C.length<4)continue;let q=[BigInt(A),BigInt(-a),1n],{q:h,r}=div(C,q,M);if(!zero(r))continue;
 // Compute x^L mod h incrementally, without materializing a degree-L polynomial.
 let v=[1n];for(let L=1;L<=maxPeriod;L++){v=div([0n,...v],h,M).r;if(same(v.map(String),["1"]))return {status:"exact",a,A,period:L,factors:[q.map(String),h.map(String)],work:M.work}}}
 return {status:"UNKNOWN",reason:"quadratic-periodic-factor-search",work:M.work}
 }catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"work",work:M.work};throw e}}
return {split,verify,discover}
}
module.exports=makeDecomposition();
