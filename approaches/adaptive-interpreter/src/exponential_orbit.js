// SG-015: integer spectral bases, exact dominance tail and generalized finite differences.
function makeDominance(){
"use strict";
const abs=x=>x<0n?-x:x,sgn=x=>x<0n?-1:x>0n?1:0,zero=p=>p.length===1&&p[0]===0n,same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ok=(x,m)=>{if(!x)throw Error(m)};
const integer=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]*)$/.test(x),bind=s=>JSON.stringify({coeff:s.coeff,initial:s.initial}),valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length>=1&&s.coeff.length<=12&&Array.isArray(s.initial)&&s.initial.length===s.coeff.length&&[...s.coeff,...s.initial].every(x=>integer(x)&&x.length<=40);
function meter(work,bits){ok(Number.isSafeInteger(work)&&work>=0&&work<=20000000&&Number.isInteger(bits)&&bits>=64&&bits<=65536,"budget");return {work:0,tick(){if(this.work>=work)throw Error("work");this.work++},bound(x){if(abs(x).toString(2).length>bits)throw Error("bit-budget");return x}}}
const trim=p=>{while(p.length>1&&p.at(-1)===0n)p.pop();return p};
function add(p,q){return trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0n)+(q[i]||0n)))}
function mul(p,q,M){let r=Array(p.length+q.length-1).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++){M.tick();r[i+j]=M.bound(r[i+j]+p[i]*q[j])}return trim(r)}
function evalP(p,n,M){let v=0n;for(let i=p.length-1;i>=0;i--){M.tick();v=M.bound(v*n+p[i])}return v}
function pow(b,n,M){let r=1n;while(n){M.tick();if(n&1n)r=M.bound(r*b);n>>=1n;if(n)b=M.bound(b*b)}return r}
function divide(p,b,M){let q=Array(p.length-1).fill(0n);q[q.length-1]=p.at(-1);for(let i=q.length-2;i>=0;i--){M.tick();q[i]=p[i+1]+b*q[i+1]}return {q,r:p[0]+b*q[0]}}
function det(A,M){let a=A.map(r=>r.slice()),n=a.length,sign=1n,prev=1n;for(let k=0;k<n-1;k++){let i=k;while(i<n&&!a[i][k])i++;if(i===n)return 0n;if(i!==k){[a[i],a[k]]=[a[k],a[i]];sign=-sign}let p=a[k][k];for(let i=k+1;i<n;i++){for(let j=k+1;j<n;j++){M.tick();let v=M.bound(a[i][j]*p-a[i][k]*a[k][j]);ok(v%prev===0n,"Bareiss division");a[i][j]=v/prev}a[i][k]=0n}prev=p}return sign*a[n-1][n-1]}
function reconstruct(s,rootLimit,M,candidates=null){let C=[...s.coeff.map(x=>-BigInt(x)),1n],roots=[];for(let b of (candidates===null?Array.from({length:rootLimit},(_,i)=>[BigInt(i+1),-BigInt(i+1)]).flat():candidates.map(BigInt))){if(C.length===1)break;let m=0;while(C.length>1){let {q,r}=divide(C,b,M);if(r)break;C=q;m++}if(m)roots.push({b,m})}if(C.length!==1)return {residual:C.map(String),reason:"non-integer-or-out-of-range-root"};
 let columns=roots.flatMap(({b,m})=>Array.from({length:m},(_,j)=>[b,j])),n=s.coeff.length,A=Array.from({length:n},(_,i)=>columns.map(([b,j])=>pow(b,BigInt(i),M)*pow(BigInt(i),BigInt(j),M))),v=s.initial.map(BigInt),D=det(A,M);ok(D!==0n,"singular basis");let coef=columns.map((_,j)=>det(A.map((row,i)=>row.map((x,k)=>k===j?v[i]:x)),M));if(D<0n){D=-D;coef=coef.map(x=>-x)}let at=0;return {D,terms:roots.map(({b,m})=>({b,m,p:trim(coef.slice(at,at+=m))}))}
}
function shift(p,r,M){let q=[0n];for(let j=p.length-1;j>=0;j--)q=add(mul(q,[BigInt(r),2n],M),[p[j]]);return q}
function parity(terms,r,M){let A=new Map();for(let {b,p} of terms){let B=b*b,q=shift(p,r,M).map(x=>x*(r?b:1n));A.set(B,add(A.get(B)||[0n],q))}return [...A].filter(([,p])=>!zero(p)).sort(([a],[b])=>a<b?-1:a>b?1:0).map(([b,p])=>({b,p}))}
function evalE(T,n,M){let v=0n;for(let {b,p} of T){M.tick();let c=evalP(p,n,M);if(c)v=M.bound(v+M.bound(c*pow(b,n,M)))}return v}
// Tail dominance with a short, exact certificate. For n>=N, the largest base's
// polynomial has fixed sign and magnitude >= |lead| n^degree / 2.
function tail(T,M){let {b:a,p}=T.at(-1),lead=abs(p.at(-1)),K=Math.max(...T.map(t=>t.p.length-1)),S=T.slice(0,-1).reduce((s,t)=>s+t.p.reduce((v,x)=>v+abs(x),0n),0n),low=p.slice(0,-1).reduce((s,x)=>s+abs(x),0n),N=1n+2n*low/lead;
 if(!S)return {N:String(N),q:"1",h:"0"};
 let b=T.at(-2).b,q=(b+a-b-1n)/(a-b);if(q<1n)q=1n; // ceil(b/(a-b))
 let h=BigInt(Math.max(1,4*K));while(pow(2n,h,M)*lead<=2n*S*pow(q*(h+1n),BigInt(K),M)){M.tick();h*=2n}
 let X=q*h;if(X>N)N=X;return {N:String(N),q:String(q),h:String(h)}
}
function verifyTail(T,t,M){if(!t||![t.N,t.q,t.h].every(integer))return false;let N=BigInt(t.N),q=BigInt(t.q),h=BigInt(t.h),{b:a,p}=T.at(-1),lead=abs(p.at(-1)),K=Math.max(...T.map(t=>t.p.length-1)),low=p.slice(0,-1).reduce((s,x)=>s+abs(x),0n),S=T.slice(0,-1).reduce((s,t)=>s+t.p.reduce((v,x)=>v+abs(x),0n),0n);
 if(N<1n||N*lead<=2n*low)return false;if(!S)return q===1n&&h===0n;
 return q>=1n&&q*(a-T.at(-2).b)>=T.at(-2).b&&h>=BigInt(Math.max(1,4*K))&&N>=q*h&&pow(2n,h,M)*lead>2n*S*pow(q*(h+1n),BigInt(K),M)
}
function delta(T,b,M,independent=false){return T.map(t=>{let p=t.p,q=[0n];if(independent){for(let j=p.length-1;j>=0;j--)q=add(mul(q,[1n,1n],M),[p[j]])}else{q=Array(p.length).fill(0n);for(let i=0;i<p.length;i++){let c=1n;for(let j=0;j<=i;j++){M.tick();q[j]+=p[i]*c;if(j<i)c=c*BigInt(i-j)/BigInt(j+1)}}}
 return {b:t.b,p:add(q.map(x=>x*t.b),p.map(x=>-x*b))}}).filter(t=>!zero(t.p))}
function append(R,a,b,s){if(a>b)return;let last=R.at(-1);if(last&&last[2]===s&&last[1]+1n===a)last[1]=b;else R.push([a,b,s])}
function signs(T,lo,hi,M){let R=[],lower=null;if(!T.length||lo===hi||T.length===1&&T[0].p.length===1){append(R,lo,hi,sgn(evalE(T,lo,M)));return {runs:R,lower}}
 let b=T[0].b;lower=signs(delta(T,b,M),lo,hi-1n,M);
 function first(a,b,fn){let l=a,h=b+1n;while(l<h){let m=(l+h)>>1n;if(fn(m))h=m;else l=m+1n}return l}
 for(let i=0;i<lower.runs.length;i++){let [a,z,s]=lower.runs[i];if(i===lower.runs.length-1)z++;if(!s){append(R,a,z,sgn(evalE(T,a,M)));continue}let q=first(a,z,n=>BigInt(s)*evalE(T,n,M)>=0n),r=first(q,z,n=>BigInt(s)*evalE(T,n,M)>0n);append(R,a,q-1n,-s);append(R,q,r-1n,0);append(R,r,z,s)}return {runs:R,lower}
}
function enc(t){return {runs:t.runs.map(([a,b,s])=>[String(a),String(b),s]),lower:t.lower?enc(t.lower):null}}
function check(T,lo,hi,t,M){if(!t||!Array.isArray(t.runs)||!t.runs.length||t.runs.length>2*T.reduce((a,t)=>a+t.p.length,0)+3)return false;let next=lo,R=[];for(let row of t.runs){if(!Array.isArray(row)||row.length!==3||!integer(row[0])||!integer(row[1])||![-1,0,1].includes(row[2]))return false;let a=BigInt(row[0]),b=BigInt(row[1]);if(a!==next||a>b||b>hi)return false;R.push([a,b,row[2]]);next=b+1n}if(next!==hi+1n)return false;
 if(!T.length||lo===hi||T.length===1&&T[0].p.length===1)return t.lower===null&&R.every(([a,b,s])=>sgn(evalE(T,a,M))===s&&sgn(evalE(T,b,M))===s);
 if(!check(delta(T,T[0].b,M,true),lo,hi-1n,t.lower,M))return false;for(let [a,b,s] of R)for(let [l,h] of t.lower.runs){M.tick();let c=BigInt(l)>a?BigInt(l):a,d=BigInt(h)+1n<b?BigInt(h)+1n:b;if(c<=d&&(sgn(evalE(T,c,M))!==s||sgn(evalE(T,d,M))!==s))return false}return true
}
function verify(s,r,{work=10000000,bits=65536}={}){try{let M=meter(work,bits);if(!valid(s)||r?.source!==bind(s)||!["proved-zero","proved-no-zero"].includes(r.status))return false;let p=r.proof;if(!p||!integer(p.D)||BigInt(p.D)<=0n||!Array.isArray(p.terms)||!p.terms.length||p.terms.length>s.coeff.length)return false;
 let T=[],C=[1n],seen=new Set();for(let t of p.terms){if(!integer(t.b)||BigInt(t.b)===0n||seen.has(t.b)||!Number.isInteger(t.m)||t.m<1||t.m>s.coeff.length||!Array.isArray(t.p)||!t.p.length||t.p.length>t.m||!t.p.every(integer))return false;seen.add(t.b);let b=BigInt(t.b),a=t.p.map(BigInt);if(a.length>1&&a.at(-1)===0n)return false;T.push({b,p:a});for(let j=0;j<t.m;j++){C=mul(C,[-b,1n],M);if(C.length>s.coeff.length+1)return false}}
 if(!same(C.map(String),[...s.coeff.map(x=>String(-BigInt(x))),"1"]))return false;for(let i=0;i<s.initial.length;i++)if(evalE(T,BigInt(i),M)!==BigInt(p.D)*BigInt(s.initial[i]))return false;
 if(r.status==="proved-zero"){if(!integer(r.time)||BigInt(r.time)<0n)return false;let n=BigInt(r.time);return evalE(parity(T,Number(n%2n),M),n/2n,M)===0n}
 if(!Array.isArray(p.classes)||p.classes.length!==2)return false;for(let i=0;i<2;i++){let U=parity(T,i,M),c=p.classes[i];if(!U.length||!verifyTail(U,c.tail,M)||!check(U,0n,BigInt(c.tail.N)-1n,c.signs,M)||c.signs.runs.some(x=>x[2]===0))return false}return true
 }catch{return false}}
function solve(s,{rootLimit=64,work=3000000,bits=32768,verification=10000000,candidates=null}={}){ok(valid(s)&&Number.isInteger(rootLimit)&&rootLimit>=1&&rootLimit<=1024&&(candidates===null||Array.isArray(candidates)&&candidates.length<=12&&candidates.every(x=>integer(x)&&x!=="0"&&x.length<=40)&&new Set(candidates).size===candidates.length),"source");let M=meter(work,bits),source=bind(s),phase="recognition";try{let a=reconstruct(s,rootLimit,M,candidates);if(a.reason)return {source,status:"UNKNOWN",...a,work:M.work};let proof={D:String(a.D),terms:a.terms.map(t=>({b:String(t.b),m:t.m,p:t.p.map(String)})),classes:[]},r={source,status:"proved-no-zero",proof};
 phase="sign-isolation";for(let i=0;i<2;i++){let T=parity(a.terms,i,M);if(!T.length){r.status="proved-zero";r.time=String(i);break}let t=tail(T,M),z=signs(T,0n,BigInt(t.N)-1n,M),root=z.runs.find(x=>x[2]===0);if(root){r.status="proved-zero";r.time=String(2n*root[0]+BigInt(i));break}proof.classes.push({tail:t,signs:enc(z)})}
 r.metrics={work:M.work};return verify(s,r,{work:verification,bits})?r:{source,status:"UNKNOWN",reason:"verification-refused",work:M.work}
 }catch(e){if(["work","bit-budget"].includes(e.message))return {source,status:"UNKNOWN",reason:e.message,phase,work:M.work};throw e}}
return {solve,verify}
}
module.exports=makeDominance();
