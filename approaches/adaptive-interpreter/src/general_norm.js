// SG-016: branch-qualified norm, valuation and modular equation certificates.
function makeNorm(D,P){
"use strict";
const ok=(x,m)=>{if(!x)throw Error(m)},abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},mod=(a,b)=>(a%b+b)%b;
const integer=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,79})$/.test(x),bind=s=>JSON.stringify({coeff:s.coeff,initial:s.initial}),valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length>=3&&s.coeff.length<=12&&Array.isArray(s.initial)&&s.initial.length===s.coeff.length&&[...s.coeff,...s.initial].every(integer);
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
function seq(c,a,n,M){c=c.map(BigInt);a=a.map(BigInt);while(a.length<n){let v=0n;for(let j=0;j<c.length;j++){M.tick();v+=c[j]*a[a.length-c.length+j]}a.push(v)}return a}
function sqrt(n){if(n<0n)return null;let a=0n,b=1n<<BigInt(Math.ceil(n.toString(2).length/2)+1);while(b-a>1n){let m=(a+b)>>1n;if(m*m<=n)a=m;else b=m}return a*a===n?a:null}
function power(a,n,m){let v=1n;while(n){if(n&1n)v=v*a%m;a=a*a%m;n>>=1n}return v}
function data(s,p,L,M){
 if(!D.verify(s,p)||p.factors.length!==2||p.factors[0].length!==3||!Number.isInteger(L)||L<1||L>240)return null;
 let [A,na]=p.factors[0].map(BigInt),a=-na;if(A<2n||A>256n||a*a>=4n*A)return null;
 let c=p.factors[1].slice(0,-1).map(x=>String(-BigInt(x))),w=seq(c,p.components[1].initial,L+c.length,M);if(w.slice(0,c.length).some((x,i)=>x!==w[L+i]))return null;
 let x=BigInt(p.components[0].initial[0]),y=BigInt(p.components[0].initial[1]);w=w.slice(0,L);let g=w.reduce((z,t)=>gcd(z,t),gcd(x,y));g=gcd(g,BigInt(p.D));x/=g;y/=g;w=w.map(v=>v/g);
 let N=(2n*y-a*x)**2n+(4n*A-a*a)*x*x;return {A,a,x,y,w,N,disc:4n*A-a*a,L,scale:BigInt(p.D)/g}
}
function prime(p){if(!Number.isInteger(p)||p<2||p>256)return false;for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true}
function valuation(x,p){if(!x)return Infinity;let k=0;while(x%p===0n){x/=p;k++}return k}
// At consecutive terms, if v_p(v_j)<v_p(A)+v_p(v_(j-1)), then
// v_p(v_(j+1))=v_p(v_j) and induction fixes all subsequent valuations.
function stable(V,p,M,limit=64){let P=BigInt(p);if(V.A%P||V.a%P===0n)return null;let x=V.x,y=V.y,d=valuation(V.A,P);
 for(let j=1;j<=limit;j++){M.tick();let k=valuation(y,P);if(k<d+valuation(x,P))return {prime:p,start:j,value:k};[x,y]=[y,V.a*y-V.A*x]}return null}
function checkStable(V,t,M){if(!t||!prime(t.prime)||!Number.isInteger(t.start)||t.start<1||t.start>4096||!Number.isInteger(t.value)||t.value<0)return false;
 let p=BigInt(t.prime);if(V.A%p||V.a%p===0n)return false;let x=V.x,y=V.y;for(let i=1;i<t.start;i++){M.tick();[x,y]=[y,V.a*y-V.A*x]}return valuation(y,p)===t.value&&t.value<valuation(V.A,p)+valuation(x,p)}
// A branch is n=r mod L' (L' even). Check a finite orbit of N*A^n mod m.
// Its eventual cycle must contain no square-compatible values.
function local(V,r,step,C,m,M){let p=BigInt(m),x=mod(V.N*power(V.A,BigInt(r),p),p),b=power(V.A,BigInt(step),p),seen=new Map(),states=[],sq=new Set(Array.from({length:m},(_,i)=>i*i%m));
 while(!seen.has(x)){M.tick();seen.set(x,states.length);states.push(Number(x));x=x*b%p}
 let mu=seen.get(x),last=-1;for(let j=0;j<states.length;j++){M.tick();if(sq.has(Number(mod(BigInt(states[j])-C,p)))){if(j>=mu)return null;last=j}}
 return {modulus:m,states,mu,cutoff:last<0?0:r+step*last+1}
}
function checkLocal(V,r,step,C,t,M){if(!t||!Number.isInteger(t.modulus)||t.modulus<2||t.modulus>4096||!Array.isArray(t.states)||!t.states.length||t.states.length>t.modulus||new Set(t.states).size!==t.states.length||!t.states.every(x=>Number.isInteger(x)&&x>=0&&x<t.modulus)||!Number.isInteger(t.mu)||t.mu<0||t.mu>=t.states.length||!Number.isInteger(t.cutoff)||t.cutoff<0)return false;
 let m=BigInt(t.modulus),sq=new Set(Array.from({length:t.modulus},(_,i)=>i*i%t.modulus));if(BigInt(t.states[0])!==mod(V.N*power(V.A,BigInt(r),m),m))return false;let b=power(V.A,BigInt(step),m);
 for(let i=0;i<t.states.length;i++){M.tick();if(BigInt(t.states[i])*b%m!==BigInt(t.states[i+1]??t.states[t.mu]))return false;
 if(sq.has(Number(mod(BigInt(t.states[i])-C,m)))&&(i>=t.mu||r+step*i>=t.cutoff))return false}return true}
function padicSource(V,w,p,k){return {A:String(V.A),a:String(V.a),x:String(V.x),y:String(V.y),target:String(-w),p,k}}
function incompatible(o,r,step){return o.kind==="empty"||o.kind==="class"&&(BigInt(o.residue)-BigInt(r))%gcd(BigInt(o.period),BigInt(step))!==0n}
function padicPair(a,b){return a.kind==="class"&&b.kind==="class"&&(BigInt(a.residue)-BigInt(b.residue))%gcd(BigInt(a.period),BigInt(b.period))!==0n}
function checkPadic(V,r,step,w,t,M){if(!Array.isArray(t.observers)||t.observers.length<1||t.observers.length>2)return false;let O=[];for(let q of t.observers){M.tick();if(!q||!Number.isInteger(q.p)||!Number.isInteger(q.k)||t.cutoff<q.k||!P.verify(padicSource(V,w,q.p,q.k),q.receipt))return false;O.push(q.receipt)}return O.length===1?incompatible(O[0],r,step):padicPair(O[0],O[1])}
function checkBranch(V,r,step,t,M){let w=V.w[r%V.L],C=V.disc*w*w,square=sqrt(V.N*(r%2?V.A:1n))!==null;if(!t||!Number.isInteger(t.cutoff)||t.cutoff<0||t.cutoff>4096)return false;
 if(t.kind==="square-bound")return square&&C>0n&&4n*V.N*V.A**BigInt(t.cutoff)>(C+1n)**2n;
 if(t.kind==="zero-nonsquare")return C===0n&&!square&&t.cutoff===0;
 if(t.kind==="valuation")return checkStable(V,t.stable,M)&&t.cutoff>=t.stable.start&&valuation(w,BigInt(t.stable.prime))!==t.stable.value;
 if(t.kind==="local-norm")return checkLocal(V,r,step,C,t,M);
 if(t.kind==="padic-time")return checkPadic(V,r,step,w,t,M);
 return false}
function verify(s,r,limit=10000000){try{let M=meter(limit);if(!valid(s)||r?.source!==bind(s)||!["proved-zero","proved-no-zero"].includes(r.status)||!r.proof)return false;let p=r.proof,V=data(s,p.decomposition,p.period,M);if(!V||p.norm!==String(V.N)||p.scale!==String(V.scale)||!Number.isInteger(p.cutoff)||p.cutoff<0||p.cutoff>4096)return false;
 if(r.status==="proved-zero"){if(!integer(r.time)||BigInt(r.time)<0n||BigInt(r.time)>=BigInt(p.cutoff))return false;return seq(s.coeff,s.initial,Number(r.time)+1,M)[Number(r.time)]===0n}
 if(V.N===0n)return p.cutoff===0&&V.w.every(x=>x!==0n)&&Array.isArray(p.branches)&&!p.branches.length;
 let step=V.L%2?2*V.L:V.L;if(!Array.isArray(p.branches)||p.branches.length!==step)return false;for(let i=0;i<step;i++)if(!checkBranch(V,i,step,p.branches[i],M)||p.branches[i].cutoff>p.cutoff)return false;
 return seq(s.coeff,s.initial,p.cutoff,M).slice(0,p.cutoff).every(x=>x!==0n)
 }catch{return false}}
function solve(s,{work=3000000,verification=10000000,maxDet=32,maxTrace=12,maxPeriod=120,moduli=[3,4,5,7,8,9,11,13,16,17,19,23,25,27,32,49,64,81,121,125,128,243,256,512,1024],prefix=64,padicDepth=16}={}){
 ok(valid(s)&&Array.isArray(moduli)&&moduli.length<=64&&moduli.every(x=>Number.isInteger(x)&&x>=2&&x<=4096)&&Number.isInteger(prefix)&&prefix>=1&&prefix<=4096&&Number.isInteger(padicDepth)&&padicDepth>=1&&padicDepth<=128,"source");let M=meter(work),source=bind(s);
 try{let f=D.discover(s,{maxDet,maxTrace,maxPeriod,work});M.tick(f.work);if(f.status!=="exact")return {source,status:"UNKNOWN",reason:f.reason,work:M.work};let p=D.split(s,f.factors,{work:work-M.work,verification});M.tick(p.work);if(p.status!=="exact")return {source,status:"UNKNOWN",reason:p.reason,work:M.work};let V=data(s,p,f.period,M);ok(V!==null,"projection");
 let proof={decomposition:p,period:f.period,norm:String(V.N),scale:String(V.scale),cutoff:0,branches:[]};
 function finish(status,time){let r={source,status,...(time===undefined?{}:{time:String(time)}),proof,metrics:{work:M.work}};return verify(s,r,verification)?r:{source,status:"UNKNOWN",reason:"verification-refused",work:M.work}}
 // Positive control / exact early witness, independent of tail applicability.
 let values=seq(s.coeff,s.initial,prefix,M),z=values.slice(0,prefix).findIndex(x=>!x);if(z>=0){proof.cutoff=z+1;return finish("proved-zero",z)}
 if(!V.N){let j=V.w.findIndex(x=>!x);if(j<0)return finish("proved-no-zero");proof.cutoff=j+1;return finish("proved-zero",j)}
 let stableProofs=[];for(let j=2;j<=Number(V.A);j++)if(prime(j)&&V.A%BigInt(j)===0n){let t=stable(V,j,M);if(t)stableProofs.push(t)}
 let step=V.L%2?2*V.L:V.L,residual=[];
 for(let r=0;r<step;r++){let w=V.w[r%V.L],C=V.disc*w*w,square=sqrt(V.N*(r%2?V.A:1n))!==null,t=null;
 if(square&&C){let n=0,v=4n*V.N;while(v<=(C+1n)**2n&&n<4096){M.tick();v*=V.A;n++}if(v>(C+1n)**2n)t={kind:"square-bound",cutoff:n}}
 if(!t&&!C&&!square)t={kind:"zero-nonsquare",cutoff:0};
 if(!t){let h=stableProofs.find(h=>valuation(w,BigInt(h.prime))!==h.value);if(h)t={kind:"valuation",stable:h,cutoff:h.start}}
 if(!t)for(let m of moduli){let h=local(V,r,step,C,m,M);if(h){t={kind:"local-norm",...h};break}}
 let timeClasses=[];
 if(!t)for(let p=2;p<=Number(V.A);p++){if(!prime(p)||V.A%BigInt(p)||V.a%BigInt(p)===0n)continue;let q=P.solve(padicSource(V,w,p,padicDepth),{work:Math.max(0,work-M.work)});M.tick(q.work??0);if(q.status!=="exact")continue;let h={p,k:padicDepth,receipt:q};if(incompatible(q,r,step)){t={kind:"padic-time",observers:[h],cutoff:padicDepth};break}let other=timeClasses.find(a=>padicPair(a.receipt,q));if(other){t={kind:"padic-time",observers:[other,h],cutoff:padicDepth};break}timeClasses.push(h)}
 if(t&&t.cutoff<=4096){proof.branches.push(t);proof.cutoff=Math.max(proof.cutoff,t.cutoff)}else{proof.branches.push(null);residual.push({residue:r,step,N:String(V.N),A:String(V.A),C:String(C),squareClass:square?"square":"nonsquare",timeClasses:timeClasses.map(x=>({p:x.p,k:x.k,kind:x.receipt.kind,period:x.receipt.period??null,residue:x.receipt.residue??null}))})}}
 if(residual.length)return {source,status:"UNKNOWN",reason:"norm-equation-residual",proof,residual,work:M.work};
 z=seq(s.coeff,s.initial,proof.cutoff,M).slice(0,proof.cutoff).findIndex(x=>!x);return finish(z<0?"proved-no-zero":"proved-zero",z<0?undefined:z)
 }catch(e){if(e.message==="work")return {source,status:"UNKNOWN",reason:"work",work:M.work};throw e}}
return {solve,verify}
}
module.exports=makeNorm(require('./spectral_projectors.js'),require('./padic_time.js'));
