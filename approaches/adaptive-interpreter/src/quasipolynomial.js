// SG-015: certified cyclotomic time decomposition and discrete integer-root isolation.
function makeQuasi(){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),abs=x=>x<0n?-x:x,sgn=x=>x<0n?-1:x>0n?1:0;
const valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length>=1&&s.coeff.length<=12&&Array.isArray(s.initial)&&s.initial.length===s.coeff.length&&[...s.coeff,...s.initial].every(x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,38})$/.test(x));
const bind=s=>JSON.stringify({coeff:s.coeff,initial:s.initial}),integer=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]*)$/.test(x);
const trim=p=>{while(p.length>1&&p.at(-1)===0n)p.pop();return p},zero=p=>p.length===1&&p[0]===0n;
function add(p,q){return trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0n)+(q[i]||0n)))}
function mul(p,q,M){let a=Array(p.length+q.length-1).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++){M.tick();a[i+j]+=p[i]*q[j]}return trim(a)}
function divide(p,q,M){let a=p.slice(),r=Array(Math.max(1,p.length-q.length+1)).fill(0n);ok(q.at(-1)===1n,"monic");while(!zero(a)&&a.length>=q.length){let k=a.length-q.length,c=a.at(-1);r[k]=c;for(let j=0;j<q.length;j++){M.tick();a[j+k]-=c*q[j]}trim(a)}return {quotient:trim(r),remainder:a}}
function evalP(p,x,M){let v=0n;for(let j=p.length-1;j>=0;j--){M.tick();v=v*x+p[j]}return v}
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
const char=s=>[...s.coeff.map(x=>-BigInt(x)),1n];
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
function cyclotomic(n,M){let polys=[null];for(let k=1;k<=n;k++){let p=Array(k+1).fill(0n);p[0]=-1n;p[k]=1n;for(let j=1;j<k;j++)if(k%j===0){let q=divide(p,polys[j],M);ok(zero(q.remainder),"cyclotomic division");p=q.quotient}polys.push(p)}return polys}
function recognize(s,M,maxPeriod){let d=s.coeff.length,p=char(s),period=1,e=0,orders=[],P=[null];for(let i=1;i<=2*d*d;i++){let phi=Array(i+1).fill(0n);phi[0]=-1n;phi[i]=1n;for(let j=1;j<i;j++)if(i%j===0){let q=divide(phi,P[j],M);ok(zero(q.remainder),"cyclotomic division");phi=q.quotient}P.push(phi);if(P[i].length>p.length)continue;let k=0;while(p.length>=P[i].length){let q=divide(p,P[i],M);if(!zero(q.remainder))break;p=q.quotient;k++}if(k){orders.push([i,k]);period=period/gcd(period,i)*i;e=Math.max(e,k)}if(p.length===1)break}
 if(p.length!==1)return {reason:"non-cyclotomic-factor",residual:p.map(String),orders};if(period>maxPeriod)return {reason:"period-budget",period,e,orders};return {period,e,orders}}
function samples(s,L,e,M){let n=L*e,d=s.coeff.length,a=s.initial.map(BigInt);for(let i=d;i<n;i++){let v=0n;for(let j=0;j<d;j++){M.tick();v+=BigInt(s.coeff[j])*a[i-d+j]}a.push(v)}return Array.from({length:L},(_,r)=>Array.from({length:e},(_,k)=>a[r+k*L]))}
const factorial=n=>{let v=1n;for(let i=2;i<=n;i++)v*=BigInt(i);return v};
function interpolate(a,M){let d=a.length,D=factorial(d-1),p=[0n],basis=[1n],v=a.slice();for(let j=0;j<d;j++){let c=v[0]*(D/factorial(j));p=add(p,basis.map(x=>x*c));v=v.slice(1).map((x,i)=>x-v[i]);if(j+1<d)basis=mul(basis,[-BigInt(j),1n],M)}return {D,p}}
function bin(n,k){let v=1n;for(let j=1;j<=k;j++)v=v*BigInt(n-j+1)/BigInt(j);return v}
function diff(p,M){let q=Array(Math.max(1,p.length-1)).fill(0n);for(let i=1;i<p.length;i++)for(let j=0;j<i;j++){M.tick();q[j]+=p[i]*bin(i,j)}return trim(q)}
function bound(p){if(p.length===1)return 0n;let a=abs(p.at(-1)),b=0n;for(let x of p.slice(0,-1)){let z=(abs(x)+a-1n)/a;if(z>b)b=z}return 1n+b}
function append(R,a,b,s){if(a>b)return;let last=R.at(-1);if(last&&last[2]===s&&last[1]+1n===a)last[1]=b;else R.push([a,b,s])}
function signPlan(p,lo,hi,M){
 let lower=null,R=[];if(lo===hi||p.length===1){append(R,lo,hi,sgn(evalP(p,lo,M)));return {runs:R,lower}}
 lower=signPlan(diff(p,M),lo,hi-1n,M);
 function first(a,b,fn){let l=a,h=b+1n;while(l<h){let m=(l+h)>>1n;if(fn(m))h=m;else l=m+1n}return l}
 for(let i=0;i<lower.runs.length;i++){let [a,b,s]=lower.runs[i];if(i===lower.runs.length-1)b++;
 if(!s){append(R,a,b,sgn(evalP(p,a,M)));continue}
 let q=first(a,b,x=>BigInt(s)*evalP(p,x,M)>=0n),r=first(q,b,x=>BigInt(s)*evalP(p,x,M)>0n);
 append(R,a,q-1n,-s);append(R,q,r-1n,0);append(R,r,b,s)}
 return {runs:R,lower}
}
function encode(t){return {runs:t.runs.map(([a,b,s])=>[String(a),String(b),s]),lower:t.lower?encode(t.lower):null}}
function checkSigns(p,lo,hi,t,M){
 if(!t||!Array.isArray(t.runs)||!t.runs.length||t.runs.length>2*p.length+1)return false;let runs=[],next=lo;
 for(let row of t.runs){if(!Array.isArray(row)||row.length!==3||!integer(row[0])||!integer(row[1])||![-1,0,1].includes(row[2]))return false;let a=BigInt(row[0]),b=BigInt(row[1]);if(a!==next||b<a||b>hi)return false;next=b+1n;runs.push([a,b,row[2]])}if(next!==hi+1n)return false;
 if(lo===hi||p.length===1)return t.lower===null&&runs.every(([a,b,s])=>sgn(evalP(p,a,M))===s&&sgn(evalP(p,b,M))===s);
 // Verify the difference polynomial by an independent triangular shift construction.
 let shifted=[0n];for(let i=p.length-1;i>=0;i--)shifted=add(mul(shifted,[1n,1n],M),[p[i]]);let q=add(shifted,p.map(x=>-x));
 if(!checkSigns(q,lo,hi-1n,t.lower,M))return false;
 // On each interval covered by one sign of Delta, p is monotone; both endpoints
 // of each claimed sign intersection must have exactly that sign.
 for(let [a,b,s] of runs)for(let [l,h] of t.lower.runs){M.tick();let c=BigInt(l)>a?BigInt(l):a,d=BigInt(h)+1n<b?BigInt(h)+1n:b;if(c<=d&&(sgn(evalP(p,c,M))!==s||sgn(evalP(p,d,M))!==s))return false}
 return true
}
function verify(s,r,limit=10000000){try{
 let M=meter(limit);if(!valid(s)||r?.source!==bind(s)||!["proved-zero","proved-no-zero"].includes(r.status))return false;
 let {period:L,exponent:e,classes}=r.proof||{};if(!Number.isInteger(L)||L<1||L>4096||!Number.isInteger(e)||e<1||e>s.coeff.length||!Array.isArray(classes))return false;
 // Verify divisibility of (x^L-1)^e by the characteristic polynomial using
 // modular multiplication and binary powers, not the producer's factorization.
 let C=char(s),reduce=a=>divide(a,C,M).remainder,base=reduce([0n,1n]),power=[1n],k=L;while(k){if(k%2)power=reduce(mul(power,base,M));k=Math.floor(k/2);if(k)base=reduce(mul(base,base,M))}
 power=add(power,[-1n]);let z=[1n];for(let i=0;i<e;i++)z=reduce(mul(z,power,M));if(!zero(z))return false;
 let A=samples(s,L,e,M);
 if(r.status==="proved-zero"&&(!integer(r.time)||BigInt(r.time)<0n||classes.length!==1))return false;
 if(r.status==="proved-no-zero"&&classes.length!==L)return false;
 for(let i=0;i<classes.length;i++){let c=classes[i],v=c.residue;if(!Number.isInteger(v)||v<0||v>=L||r.status==="proved-no-zero"&&v!==i||!integer(c.D)||BigInt(c.D)<=0n||!Array.isArray(c.p)||c.p.length<1||c.p.length>e||!c.p.every(integer))return false;
 let p=c.p.map(BigInt),D=BigInt(c.D);if(p.length>1&&p.at(-1)===0n)return false;
 for(let j=0;j<e;j++)if(evalP(p,BigInt(j),M)!==D*A[v][j])return false;
 if(r.status==="proved-zero"){let t=BigInt(r.time);return t%BigInt(L)===BigInt(v)&&evalP(p,t/BigInt(L),M)===0n}
 if(zero(p)||c.bound!==String(bound(p))||!checkSigns(p,0n,BigInt(c.bound),c.signs,M)||c.signs.runs.some(x=>x[2]===0))return false}
 return r.status==="proved-no-zero"
 }catch{return false}}
function solve(s,{work=3000000,verification=10000000,maxPeriod=4096}={}){
 ok(valid(s)&&Number.isInteger(maxPeriod)&&maxPeriod>=1&&maxPeriod<=4096,"source");let M=meter(work),source=bind(s);
 try{let rec=recognize(s,M,maxPeriod);if(rec.reason)return {status:"UNKNOWN",source,...rec,work:M.work};let {period:L,e,orders}=rec,A=samples(s,L,e,M),classes=[],root=null;
 for(let v=0;v<L;v++){let {D,p}=interpolate(A[v],M),b=bound(p),c={residue:v,D:String(D),p:p.map(String),bound:String(b)};
 if(zero(p)){root=BigInt(v);classes=[c];break}
 let signs=signPlan(p,0n,b,M),z=signs.runs.find(r=>r[2]===0);if(z){root=BigInt(v)+BigInt(L)*z[0];classes=[c];break}c.signs=encode(signs);classes.push(c)}
 let r={source,status:root===null?"proved-no-zero":"proved-zero",...(root===null?{}:{time:String(root)}),proof:{period:L,exponent:e,classes},metrics:{orders,work:M.work,classes:classes.length}};
 return verify(s,r,verification)?r:{source,status:"UNKNOWN",reason:"verification-refused",work:M.work}
 }catch(e){if(e.message==="work")return {source,status:"UNKNOWN",reason:"work",work:M.work};throw e}
}
return {solve,verify}
}
module.exports=makeQuasi();
