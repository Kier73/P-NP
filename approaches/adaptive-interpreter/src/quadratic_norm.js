// SG-015: quadratic algebraic norm, periodic decomposition and finite divisor bound.
function makeQuadratic(){
"use strict";
const abs=x=>x<0n?-x:x,mod=(x,p)=>(x%p+p)%p,ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const integer=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]*)$/.test(x),valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length>=2&&s.coeff.length<=12&&Array.isArray(s.initial)&&s.initial.length===s.coeff.length&&[...s.coeff,...s.initial].every(x=>integer(x)&&x.length<=40),bind=s=>JSON.stringify({coeff:s.coeff,initial:s.initial});
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
function seq(s,n,M){let a=s.initial.map(BigInt);while(a.length<n){let k=a.length-s.coeff.length,v=0n;for(let j=0;j<s.coeff.length;j++){M.tick();v+=BigInt(s.coeff[j])*a[k+j]}a.push(v)}return a}
function quad(a,x,y,n,M){let v=[x,y];while(v.length<n){M.tick();v.push(BigInt(a)*v.at(-1)-2n*v.at(-2))}return v}
function sqrt(n){let a=0n,b=1n<<BigInt(Math.ceil(n.toString(2).length/2)+1);while(b-a>1n){let m=(a+b)>>1n;if(m*m<=n)a=m;else b=m}return a*a===n?a:null}
function parityPrime(C,N){for(let p of [3n,5n,11n,13n,19n,29n,37n,43n,53n,59n,61n,67n,83n,101n])if(C%p===0n&&N%p!==0n&&!Array.from({length:Number(p)},(_,i)=>BigInt(i)**2n%p).includes(2n))return Number(p);return null}
function decompose(s,a,L,M){let A=seq(s,L+2,M),X=quad(a,1n,0n,L+2,M),Y=quad(a,0n,1n,L+2,M),p=X[L]-1n,q=Y[L],r=X[L+1],t=Y[L+1]-1n,D=p*t-q*r; if(!D)return null;
 let x=(A[L]-A[0])*t-q*(A[L+1]-A[1]),y=p*(A[L+1]-A[1])-r*(A[L]-A[0]);if(D<0n){D=-D;x=-x;y=-y}
 function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
 let g=gcd(gcd(D,x),y);D/=g;x/=g;y/=g;
 let V=quad(a,x,y,L+s.coeff.length+2,M),W=Array.from({length:L},(_,i)=>D*A[i]-V[i]);
 // Exact source recurrence on both components, plus initial agreement.
 if(!identity(s,a,D,x,y,W,M))return null;return {D,x,y,W}}
function identity(s,a,D,x,y,W,M){
 let d=s.coeff.length,L=W.length,V=quad(a,x,y,d+2,M),initial=s.initial.map(BigInt),c=s.coeff.map(BigInt);
 for(let i=0;i<d;i++)if(V[i]+W[i%L]!==D*initial[i])return false;
 for(let i=0;i<2;i++){let sum=0n;for(let j=0;j<d;j++){M.tick();sum+=c[j]*V[i+j]}if(sum!==V[i+d])return false}
 for(let i=0;i<L;i++){let sum=0n;for(let j=0;j<d;j++){M.tick();sum+=c[j]*W[(i+j)%L]}if(sum!==W[(i+d)%L])return false}return true
}
function certify(s,a,L,{D,x,y,W},M){
 let d=8n-BigInt(a*a),N=(2n*y-BigInt(a)*x)**2n+d*x*x;
 if(!N)return {reason:"zero-quadratic-component"};
 let e=0,odd=N;while(odd%2n===0n){odd/=2n;e++}let root=sqrt(odd);if(root===null)return {reason:"nonsquare-odd-norm",norm:String(N)};
 let rows=[],cutoff=0;
 for(let r=0;r<L;r++){let w=W[r],C=d*w*w;if(!C)return {reason:"zero-periodic-component",residue:r,norm:String(N)};
 let p=L%2===0&&(r+e)%2===0?null:parityPrime(C,N);
 if(p===null&&!(L%2===0&&(r+e)%2===0))return {reason:"square-parity-unproved",residue:r,norm:String(N),constant:String(C)};
 let n=0,v=4n*N,lim=(C+1n)**2n;while(v<=lim){M.tick();v*=2n;n++}cutoff=Math.max(cutoff,n);rows.push({prime:p,cutoff:n})}
 let values=seq(s,cutoff,M),z=values.slice(0,cutoff).findIndex(x=>x===0n);
 return {status:z>=0?"proved-zero":"proved-no-zero",...(z>=0?{time:String(z)}:{}),proof:{a,period:L,D:String(D),initial:[String(x),String(y)],periodic:W.map(String),norm:String(N),squareOddPart:String(root),twos:e,rows,cutoff},metrics:{work:M.work}}
}
function verify(s,r,limit=10000000){try{let M=meter(limit);if(!valid(s)||r?.source!==bind(s)||!["proved-zero","proved-no-zero"].includes(r.status))return false;
 let p=r.proof;if(!p||!Number.isInteger(p.a)||Math.abs(p.a)>2||!Number.isInteger(p.period)||p.period<1||p.period>120||!integer(p.D)||BigInt(p.D)<=0n||!Array.isArray(p.initial)||p.initial.length!==2||!p.initial.every(integer)||!Array.isArray(p.periodic)||p.periodic.length!==p.period||!p.periodic.every(integer))return false;
 let a=p.a,L=p.period,D=BigInt(p.D),[x,y]=p.initial.map(BigInt),W=p.periodic.map(BigInt);if(!identity(s,a,D,x,y,W,M))return false;
 let d=8n-BigInt(a*a),N=(2n*y-BigInt(a)*x)**2n+d*x*x;if(N<=0n||p.norm!==String(N)||!Number.isInteger(p.twos)||p.twos<0||p.twos>4096||!integer(p.squareOddPart)||BigInt(p.squareOddPart)<=0n||BigInt(p.squareOddPart)%2n!==1n||BigInt(p.squareOddPart)**2n*(1n<<BigInt(p.twos))!==N||!Array.isArray(p.rows)||p.rows.length!==L||!Number.isInteger(p.cutoff)||p.cutoff<0||p.cutoff>4096)return false;
 for(let i=0;i<L;i++){let C=d*W[i]**2n,row=p.rows[i];if(!C||!row||!Number.isInteger(row.cutoff)||row.cutoff<0||row.cutoff>p.cutoff)return false;
 if(row.prime===null){if(L%2!==0||(i+p.twos)%2!==0)return false}else{let q=row.prime;if(!Number.isInteger(q)||q<3||q>101||Array.from({length:q-2},(_,i)=>i+2).some(x=>q%x===0)||C%BigInt(q)!==0n||N%BigInt(q)===0n||Array.from({length:q},(_,i)=>i*i%q).includes(2))return false}
 if(4n*N*(1n<<BigInt(row.cutoff))<=(C+1n)**2n)return false}
 // Independent recurrence replay: do not use the producer's seq helper.
 let A=s.initial.map(BigInt),n=p.cutoff;if(r.status==="proved-zero"&&(!integer(r.time)||BigInt(r.time)<0n||BigInt(r.time)>=BigInt(n)))return false;
 for(let i=0;i<n;i++){if(i>=A.length){let v=0n;for(let j=s.coeff.length-1;j>=0;j--){M.tick();v+=BigInt(s.coeff[j])*A[i-s.coeff.length+j]}A.push(v)}if(r.status==="proved-zero"&&BigInt(i)===BigInt(r.time))return A[i]===0n;if(r.status==="proved-no-zero"&&A[i]===0n)return false}
 return r.status==="proved-no-zero"
 }catch{return false}}
function solve(s,{work=3000000,verification=10000000,maxPeriod=60}={}){ok(valid(s)&&Number.isInteger(maxPeriod)&&maxPeriod>=1&&maxPeriod<=120,"source");let M=meter(work),source=bind(s),residual=null;try{for(let a of [1,-1,0,2,-2])for(let L=1;L<=maxPeriod;L++){let c=decompose(s,a,L,M);if(!c)continue;let r=certify(s,a,L,c,M);if(r.status){r.source=source;if(verify(s,r,verification))return r;return {source,status:"UNKNOWN",reason:"verification-refused",work:M.work}}residual={a,period:L,...r};break}
 return {source,status:"UNKNOWN",reason:"quadratic-norm-residual",residual,work:M.work}
 }catch(e){if(e.message==="work")return {source,status:"UNKNOWN",reason:"work",work:M.work,residual};throw e}}
return {solve,verify}
}
module.exports=makeQuadratic();
