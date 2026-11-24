const Q=require('../src/quasipolynomial.js'),E=require('../src/exponential_orbit.js');
function campaign(Q,E){
const ok=(b,m)=>{if(!b)throw Error(m)},abs=x=>x<0n?-x:x;let seed=73192,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
function mul(a,b){let p=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)p[i+j]+=a[i]*b[j];return p}
function poly(a,n){return a.reduceRight((x,y)=>x*n+y,0n)}
function source(C,f){let d=C.length-1;return {coeff:C.slice(0,-1).map(x=>String(-x)),initial:Array.from({length:d},(_,i)=>String(f(BigInt(i))))}}
function powerLaw(d){let C=[1n];for(let i=0;i<d;i++)C=mul(C,[-1n,1n]);return C}
function proofNodes(t){return t?t.runs.length+proofNodes(t.lower):0}
let polynomial=0,quasi=0,exponential=0,tamper=0,records=[],refusals=[];
function testQ(name,s,f,hasZero){let r=Q.solve(s);ok(r.status===(hasZero?"proved-zero":"proved-no-zero")&&Q.verify(s,r),name+" "+JSON.stringify(r));if(hasZero)ok(f(BigInt(r.time))===0n,"witness");else{let bad=JSON.parse(JSON.stringify(r));bad.proof.classes[0].signs.runs[0][2]*=-1;ok(!Q.verify(s,bad),"sign forgery");tamper++}let forged=JSON.parse(JSON.stringify(r));forged.proof.classes[0].p[0]=String(BigInt(forged.proof.classes[0].p[0])+1n);ok(!Q.verify(s,forged),"identity forgery");tamper++;return r}
for(let d=1;d<=7;d++)for(let j=0;j<12;j++){let p=Array.from({length:d+1},()=>BigInt(rnd(11)-5));if(!p[d])p[d]=1n;let f=n=>poly(p,n),s=source(powerLaw(d+1),f);let z=false;for(let i=0n;i<=6n;i++)if(f(i)===0n)z=true;testQ("small-polynomial",s,f,z);polynomial++}
const huge=10n**36n+123n,large=[
 ["linear-distant-zero",n=>n-huge,2,true],
 ["integer-gap-at-distant-crossing",n=>2n*(n-huge)-1n,2,false],
 ["double-root",n=>(n-10n**17n)**2n,3,true],
 ["near-double-root-no-zero",n=>(n-10n**17n)**2n+1n,3,false],
 ["all-modulus-obstruction",n=>(n*n-13n)*(n*n-17n)*(n*n-221n),7,false]
];for(let [name,f,d,z] of large){let s=source(powerLaw(d),f),r=testQ(name,s,f,z);records.push({name,source:s,status:r.status,time:r.time??null,metrics:r.metrics,certificate:r,signIntervals:r.proof.classes.reduce((a,c)=>a+proofNodes(c.signs),0)})}
for(let L of [2,3,4,5,6,8,10])for(let t=0;t<8;t++){let e=L<=4?2:1,C=Array(L+1).fill(0n);C[0]=-1n;C[L]=1n;if(e===2)C=mul(C,C);let a=Array.from({length:L},()=>BigInt(rnd(11)-5)),b=a.map(()=>e===2?BigInt(rnd(7)-3):0n),f=n=>a[Number(n%BigInt(L))]+b[Number(n%BigInt(L))]*(n/BigInt(L));let z=false;for(let i=0n;i<100n;i++)if(f(i)===0n)z=true;testQ("periodic-polynomial",source(C,f),f,z);quasi++}
let C=mul(powerLaw(2),[1n,1n,1n]),f=n=>n-huge+[0n,1n,2n][Number(n%3n)],s=source(C,f),r=Q.solve(s);ok(r.status==="proved-zero"&&Q.verify(s,r)&&f(BigInt(r.time))===0n,"quasi huge");records.push({name:"periodic-distant-zero",source:s,status:r.status,time:r.time,metrics:r.metrics,certificate:r});
C=mul(mul([ -1n,0n,0n,1n],[-1n,0n,0n,1n]),[1n,2n,1n]);f=n=>(n+1n)*([2n,3n,4n][Number(n%3n)])+((-1n)**n);s=source(C,f);r=testQ("mixed-period-no-zero",s,f,false);records.push({name:"mixed-period-no-zero",source:s,status:r.status,metrics:r.metrics,certificate:r});
let C12=mul([1n,0n,0n,0n,1n],[1n,1n,1n,1n,1n,1n,1n]),f12=n=>[1n,2n,3n,4n,-1n,-2n,-3n,-4n][Number(n%8n)]+10n*[1n,2n,3n,4n,5n,6n,-21n][Number(n%7n)];s=source(C12,f12);r=testQ("period56",s,f12,false);ok(r.proof.period===56,"period");records.push({name:"period56",source:s,status:r.status,metrics:r.metrics,certificate:r});let refusal=Q.solve(s,{maxPeriod:32});ok(refusal.reason==="period-budget","period refusal");refusals.push({name:"period-cap",result:refusal});
function testE(name,terms,expected){let C=[1n];for(let {b,p} of terms)for(let i=0;i<p.length;i++)C=mul(C,[-b,1n]);let f=n=>terms.reduce((v,t)=>v+poly(t.p,n)*t.b**n,0n),s=source(C,f),r=E.solve(s);ok(r.status===(expected?"proved-zero":"proved-no-zero")&&E.verify(s,r),name+" "+JSON.stringify(r));if(expected)ok(f(BigInt(r.time))===0n,"exp witness");else{let bad=JSON.parse(JSON.stringify(r));bad.proof.classes[0].tail.N="0";ok(!E.verify(s,bad),"tail forgery");tamper++}let bad=JSON.parse(JSON.stringify(r));bad.proof.terms[0].p[0]=String(BigInt(bad.proof.terms[0].p[0])+1n);ok(!E.verify(s,bad),"exp identity forgery");tamper++;return {name,source:s,status:r.status,time:r.time??null,metrics:r.metrics,certificate:r}}
for(let t=0;t<40;t++){let terms=[{b:2n,p:[BigInt(rnd(9)-4),BigInt(rnd(7)-3)||1n]},{b:-2n,p:[BigInt(rnd(7)-3)]},{b:3n,p:[BigInt(rnd(7)-3)||1n]}];let f=n=>terms.reduce((v,t)=>v+poly(t.p,n)*t.b**n,0n),z=false;for(let n=0n;n<128n;n++)if(f(n)===0n)z=true;testE("mixed-exponential",terms,z);exponential++}
let x=testE("five-mode-competing-signs",[{b:-3n,p:[-5n,1n]},{b:3n,p:[6n]},{b:2n,p:[-11n,2n]}],false);records.push(x);
x=testE("zero-at-32",[{b:2n,p:[-(3n**32n)]},{b:3n,p:[2n**32n]}],true);ok(x.time==="32","target root");records.push(x);
x=testE("repeated-root-near-zero",[{b:2n,p:[-123n,1n]},{b:-2n,p:[1n]},{b:1n,p:[-1n]}],false);records.push(x);
let Cbad=mul([2n,-1n,1n],[1n,0n,0n,1n]),sb={coeff:Cbad.slice(0,-1).map(x=>String(-x)),initial:["1","2","3","4","5"]};let a=Q.solve(sb),b=E.solve(sb);ok(a.status==="UNKNOWN"&&b.status==="UNKNOWN","unexpected admission");refusals.push({name:"non-integer-characteristic-factors",quasi:a,exponential:b});
let too=E.solve(records.find(x=>x.name==="zero-at-32").source,{bits:64});ok(too.status==="UNKNOWN"&&too.reason==="bit-budget","bit cap");refusals.push({name:"exponential-bit-cap",result:too});
return {polynomial,quasi,exponential,tamper,records,refusals}
}
console.log(JSON.stringify(campaign(Q,E),null,2));
