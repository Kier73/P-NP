// SG-017: compose finite scalar observations and lifted p-adic time classes.
function makeMixedTime(D,P,T,O){
"use strict";
const ok=(x,m)=>{if(!x)throw Error(m)},mod=(x,m)=>(x%m+m)%m,same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const integer=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,39})$/.test(x),valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length>=3&&s.coeff.length<=12&&Array.isArray(s.initial)&&s.initial.length===s.coeff.length&&[...s.coeff,...s.initial].every(integer),bind=s=>JSON.stringify({coeff:s.coeff,initial:s.initial});
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return{work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
function seq(c,a,n,M){c=c.map(BigInt);a=a.map(BigInt);while(a.length<n){let v=0n;for(let j=0;j<c.length;j++){M.tick();v+=c[j]*a[a.length-c.length+j]}a.push(v)}return a}
function data(s,d,L,M){if(!D.verify(s,d)||d.factors.length!==2||d.factors[0].length!==3||!Number.isInteger(L)||L<1||L>240)return null;let [A,na]=d.factors[0].map(BigInt),a=-na;if(A<2n||A>256n)return null;let c=d.factors[1].slice(0,-1).map(x=>String(-BigInt(x))),w=seq(c,d.components[1].initial,L+c.length,M);if(w.slice(0,c.length).some((x,i)=>x!==w[L+i]))return null;
 let [x,y]=d.components[0].initial.map(BigInt);return {A,a,x,y,L,w:w.slice(0,L)}}
function source(V,r,p,k){return {A:String(V.A),a:String(V.a),x:String(V.x),y:String(V.y),target:String(-V.w[r]),p,k}}
function prime(p){if(!Number.isInteger(p)||p<2||p>256)return false;for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true}
function constraints(V,r,os,ps){let C=[{m:BigInt(V.L),r:[BigInt(r)]}];for(let o of os)C.push({m:BigInt(o.period),r:o.states.flatMap((v,i)=>i>=o.mu&&v[0]===0?[BigInt(i%o.period)]:[])});for(let q of ps){let t=q.receipt;if(t.kind==="empty")C.push({m:1n,r:[]});else if(t.kind==="class")C.push({m:BigInt(t.period),r:[BigInt(t.residue)]})}return C}
function verify(s,r,{work=10000000,joinWork=5000000,frontier=100000}={}){try{let M=meter(work);if(!valid(s)||r?.source!==bind(s)||r.status!=="proved-no-zero"||!r.proof)return false;let q=r.proof,V=data(s,q.decomposition,q.period,M);if(!V||!Array.isArray(q.orbits)||q.orbits.length>32||new Set(q.orbits.map(o=>o.modulus)).size!==q.orbits.length||!q.orbits.every(o=>T.checkOrbit(s,o))||!Array.isArray(q.branches)||q.branches.length!==V.L||!Number.isInteger(q.cutoff)||q.cutoff<0||q.cutoff>100000)return false;
 let cutoff=Math.max(0,...q.orbits.map(o=>o.mu));for(let r=0;r<V.L;r++){let b=q.branches[r];if(!b||!Array.isArray(b.padic)||b.padic.length>32||new Set(b.padic.map(t=>t.p)).size!==b.padic.length)return false;for(let t of b.padic){M.tick();if(!P.verify(source(V,r,t.p,t.k),t.receipt))return false;cutoff=Math.max(cutoff,t.k)}if(!O.replay(constraints(V,r,q.orbits,b.padic),b.layers,joinWork,frontier))return false}
 return q.cutoff===cutoff&&seq(s.coeff,s.initial,cutoff,M).slice(0,cutoff).every(x=>x!==0n)
 }catch{return false}}
function solve(s,{work=3000000,verification=10000000,joinWork=1000000,frontier=100000,maxDet=32,maxTrace=12,maxPeriod=120,moduli=[2,3,5,7,11,13],depth=16,orbitLimit=10000}={}){ok(valid(s)&&Array.isArray(moduli)&&moduli.length<=32&&new Set(moduli).size===moduli.length&&moduli.every(m=>Number.isInteger(m)&&m>=2&&m<=1000)&&Number.isInteger(depth)&&depth>=1&&depth<=128&&Number.isInteger(orbitLimit)&&orbitLimit>=1&&orbitLimit<=100000,"source");
 let M=meter(work),sourceId=bind(s);try{let f=D.discover(s,{work,maxDet,maxTrace,maxPeriod});M.tick(f.work);if(f.status!=="exact")return {source:sourceId,status:"UNKNOWN",reason:f.reason,work:M.work};let d=D.split(s,f.factors,{work:work-M.work,verification});M.tick(d.work);if(d.status!=="exact")return {source:sourceId,status:"UNKNOWN",reason:d.reason,work:M.work};let V=data(s,d,f.period,M);if(!V)return {source:sourceId,status:"UNKNOWN",reason:"invalid-projection",work:M.work};
 let os=[],attempts=[],cutoff=0;for(let m of moduli){let o=T.modOrbit(s,m,orbitLimit);let visits=o.states?.length??o.visited;M.tick(visits);attempts.push({modulus:m,status:o.status,visited:visits});if(o.status==="exact"){os.push(o);cutoff=Math.max(cutoff,o.mu)}}
 let primes=[];for(let p=2;p<=Number(V.A);p++)if(prime(p)&&V.A%BigInt(p)===0n&&V.a%BigInt(p)!==0n)primes.push(p);
 let branches=[],residual=[];for(let r=0;r<V.L;r++){let ps=[];for(let p of primes){let q=P.solve(source(V,r,p,depth),{work:work-M.work});M.tick(q.work??0);if(q.status==="exact"){ps.push({p,k:depth,receipt:q});cutoff=Math.max(cutoff,depth)}}
 let C=constraints(V,r,os,ps),z=O.join(C,joinWork,frontier);M.tick(z.work);branches.push({padic:ps,layers:z.layers});if(z.status!=="empty")residual.push({residue:r,...z})}
 let proof={decomposition:d,period:V.L,orbits:os,cutoff,branches};if(residual.length)return {source:sourceId,status:"UNKNOWN",reason:"compatible-mixed-time-classes",proof,residual,attempts,work:M.work};
 let prefix=seq(s.coeff,s.initial,cutoff,M).slice(0,cutoff).findIndex(x=>!x);if(prefix>=0)return {source:sourceId,status:"UNKNOWN",reason:"prefix-zero",time:String(prefix),work:M.work};
 let r={source:sourceId,status:"proved-no-zero",proof,attempts,metrics:{work:M.work}};return verify(s,r,{work:verification,joinWork:verification,frontier})?r:{source:sourceId,status:"UNKNOWN",reason:"verification-refused",work:M.work}
 }catch(e){if(e.message==="work")return {source:sourceId,status:"UNKNOWN",reason:"work",work:M.work};throw e}}
return {solve,verify}
}
module.exports=makeMixedTime(require('./spectral_projectors.js'),require('./padic_time.js'),require('./temporal.js'),require('./observers.js'));
