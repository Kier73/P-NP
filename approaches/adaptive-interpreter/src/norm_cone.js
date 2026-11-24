// SG-016: projective norm cancellation for equal-determinant quadratic components.
function makeCone(D){
"use strict";
const ok=(x,m)=>{if(!x)throw Error(m)},abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},mod=(x,m)=>(x%m+m)%m;
const valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length===4&&Array.isArray(s.initial)&&s.initial.length===4&&[...s.coeff,...s.initial].every(x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,39})$/.test(x)),bind=s=>JSON.stringify({coeff:s.coeff,initial:s.initial});
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
function data(s,p){if(!D.verify(s,p)||p.factors.length!==2||p.factors.some(x=>x.length!==3))return null;let [A,na]=p.factors[0].map(BigInt),[B,nb]=p.factors[1].map(BigInt),a=-na,b=-nb;if(A!==B||A<2n||a===b||a*a>=4n*A||b*b>=4n*A)return null;
 let [x,y]=p.components[0].initial.map(BigInt),[z,w]=p.components[1].initial.map(BigInt),d=4n*A-a*a,e=4n*A-b*b,N=(2n*y-a*x)**2n+d*x*x,K=(2n*w-b*z)**2n+e*z*z;if(!N||!K)return null;
 let C=[K,-N,K*d-N*e],g=C.reduce((g,v)=>gcd(g,v),0n);return {A,a,b,N,K,C:C.map(v=>v/g)}}
function prime(p){if(!Number.isInteger(p)||p<2||p>31)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true}
function test(C,p,k,M){let n=p**k,m=BigInt(n),sets=C.map(c=>{let S=[new Set(),new Set()];for(let j=0;j<n;j++){M.tick();S[j%p===0?0:1].add(Number(mod(c*BigInt(j)**2n,m)))}return S});let pairs=0;
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let x of sets[0][a])for(let y of sets[1][b]){M.tick();pairs++;let z=(n-(x+y)%n)%n;if(sets[2][1].has(z)||((a||b)&&sets[2][0].has(z)))return {empty:false,pairs}}
 return {empty:true,pairs}
}
function verify(s,r,limit=10000000){try{let M=meter(limit);if(!valid(s)||r?.status!=="proved-no-zero"||r.source!==bind(s)||!r.proof)return false;let q=r.proof,V=data(s,q.decomposition);if(!V||!Array.isArray(q.coefficients)||q.coefficients.join(",")!==V.C.map(String).join(",")||!Array.isArray(q.norms)||q.norms.join(",")!==[V.N,V.K].map(String).join(",")||!prime(q.prime)||!Number.isInteger(q.depth)||q.depth<1||q.depth>8||q.prime**q.depth>4096)return false;
 // Independent checker: for every pair of square residues and primitive flag,
 // search the complementary residue of the third coordinate.
 let n=q.prime**q.depth,m=BigInt(n),p=q.prime,table=Array.from({length:n},()=>0),A=new Map(),B=new Map();
 for(let i=0;i<n;i++){M.tick();let mask=i%p?2:1,t=Number(mod(V.C[2]*BigInt(i)**2n,m));table[t]|=mask;for(let [C,S] of [[V.C[0],A],[V.C[1],B]]){let j=Number(mod(C*BigInt(i)**2n,m));S.set(j,(S.get(j)||0)|mask)}}
 for(let [a,x] of A)for(let [b,y] of B){M.tick();let z=table[(n-(a+b)%n)%n];if(z&&(z&2||x&2||y&2))return false}return true
 }catch{return false}}
function solve(s,{work=3000000,verification=10000000,maxDet=32,maxTrace=12}={}){ok(valid(s)&&Number.isInteger(maxDet)&&maxDet>=2&&maxDet<=256&&Number.isInteger(maxTrace)&&maxTrace>=1&&maxTrace<=64,"source");let M=meter(work),source=bind(s);try{let C=[...s.coeff.map(x=>-BigInt(x)),1n],p=null;
 for(let A=2;A<=maxDet&&!p;A++)for(let a=-maxTrace;a<=maxTrace&&!p;a++)for(let b=a+1;b<=maxTrace;b++){if(a*a>=4*A||b*b>=4*A)continue;M.tick();let v=[BigInt(A*A),-BigInt(A*(a+b)),BigInt(2*A+a*b),-BigInt(a+b),1n];if(v.some((x,i)=>x!==C[i]))continue;let r=D.split(s,[[String(A),String(-a),"1"],[String(A),String(-b),"1"]],{work:work-M.work,verification});M.tick(r.work);if(r.status==="exact")p=r}
 if(!p)return {source,status:"UNKNOWN",reason:"no-equal-determinant-quadratic-factors",work:M.work};let V=data(s,p);if(!V)return {source,status:"UNKNOWN",reason:"zero-component",work:M.work};
 for(let prime of [2,3,5,7,11,13,17,19,23,29,31])for(let depth=1;depth<=Math.min(8,prime===2?5:2);depth++){let r=test(V.C,prime,depth,M);if(r.empty){let q={source,status:"proved-no-zero",proof:{decomposition:p,coefficients:V.C.map(String),norms:[String(V.N),String(V.K)],prime,depth,primitivePairs:r.pairs},metrics:{work:M.work}};return verify(s,q,verification)?q:{source,status:"UNKNOWN",reason:"verification-refused",work:M.work}}}
 return {source,status:"UNKNOWN",reason:"locally-compatible-cone",proof:{decomposition:p,coefficients:V.C.map(String),norms:[String(V.N),String(V.K)]},work:M.work}
 }catch(e){if(e.message==="work")return {source,status:"UNKNOWN",reason:"work",work:M.work};throw e}}
return {solve,verify}
}
module.exports=makeCone(require('./spectral_projectors.js'));
