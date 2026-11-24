// SG-014: polynomial recurrence language and verified quadratic-factor zero certificates.
function makePolynomial(){
"use strict";
const bind=s=>JSON.stringify({coeff:s.coeff,initial:s.initial}),ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const integer=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,39})$/.test(x);
const valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length>=1&&s.coeff.length<=12&&Array.isArray(s.initial)&&s.initial.length===s.coeff.length&&[...s.coeff,...s.initial].every(integer);
const fact=n=>{let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a};
function trim(a){while(a.length>1&&a.at(-1)===0n)a.pop();return a}
function mul(a,b){let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)}
function evalPoly(a,x){return a.reduceRight((y,z)=>y*x+z,0n)}
function choose(n,k){let a=1n;for(let j=1;j<=k;j++)a=a*BigInt(n-j+1)/BigInt(j);return a}
function shiftLaw(d){return Array.from({length:d},(_,j)=>String((d-j)%2?choose(d,j):-choose(d,j)))}
function reconstruct(s){let d=s.coeff.length,D=fact(d-1),diff=s.initial.map(BigInt),p=Array(d).fill(0n),f=[1n];for(let j=0;j<d;j++){let scale=D/fact(j)*diff[0];for(let k=0;k<f.length;k++)p[k]+=scale*f[k];f=mul(f,[-BigInt(j),1n]);diff=diff.slice(1).map((x,i)=>x-diff[i])}return {D,p:trim(p)}}
function divideQuadratic(p,c){if(p.length<3)return null;let a=p.slice(),q=Array(p.length-2).fill(0n);for(let i=a.length-1;i>=2;i--){q[i-2]=a[i];a[i-2]+=c*a[i];a[i]=0n}return a[0]===0n&&a[1]===0n?trim(q):null}
function sqrt(n){if(n<0n)return null;let a=0n,b=1n<<BigInt(Math.ceil(n.toString(2).length/2)+1);while(b-a>1n){let m=(a+b)/2n;if(m*m<=n)a=m;else b=m}return a*a===n?a:null}
function verify(s,r){try{if(!valid(s)||r?.source!==bind(s)||!same(s.coeff,shiftLaw(s.coeff.length)))return false;let p=r.proof;if(!p||!integer(p.D)||BigInt(p.D)<=0n||!Array.isArray(p.factors)||p.factors.length>5||!p.factors.every(integer)||!integer(p.scale)||BigInt(p.scale)===0n)return false;
 let a=[BigInt(p.scale)];for(let c of p.factors)a=mul(a,[-BigInt(c),0n,1n]);if(a.length>s.coeff.length)return false;
 for(let i=0;i<s.initial.length;i++)if(evalPoly(a,BigInt(i))!==BigInt(p.D)*BigInt(s.initial[i]))return false;
 if(r.status==="proved-no-zero")return p.factors.every(c=>sqrt(BigInt(c))===null);
 if(r.status==="proved-zero")return integer(r.time)&&BigInt(r.time)>=0n&&evalPoly(a,BigInt(r.time))===0n;
 return false}catch{return false}}
function solve(s,{factorLimit=10000}={}){ok(valid(s)&&Number.isInteger(factorLimit)&&factorLimit>=1&&factorLimit<=1000000,"source");const source=bind(s);if(!same(s.coeff,shiftLaw(s.coeff.length)))return {source,status:"UNKNOWN",reason:"non-polynomial-law"};
 let {D,p}=reconstruct(s),a=p.slice(),factors=[],work=0;if(a.length===1&&a[0]===0n)return {source,status:"UNKNOWN",reason:"zero-polynomial-use-direct-witness",work};
 for(let c=0;c<=factorLimit&&a.length>1;c++){for(let sign of c===0?[1]:[1,-1]){let v=BigInt(c*sign);for(;;){work++;let q=divideQuadratic(a,v);if(!q)break;factors.push(String(v));a=q;if(a.length===1)break}if(a.length===1)break}}
 if(a.length!==1)return {source,status:"UNKNOWN",reason:"unfactored-polynomial",work,residual:a.map(String)};
 let proof={D:String(D),scale:String(a[0]),factors},root=factors.map(c=>sqrt(BigInt(c))).find(x=>x!==null),r={source,status:root===undefined?"proved-no-zero":"proved-zero",proof,work,...(root===undefined?{}:{time:String(root)})};
 return verify(s,r)?r:{source,status:"UNKNOWN",reason:"verification-refused",work}
}
return {solve,verify,shiftLaw}
}
module.exports=makePolynomial();
