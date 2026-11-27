"use strict";
function cycleControl(){
 const results=[];
 for(const [n,seed] of [[10,17],[14,41],[20,93]]){
  const p=Array.from({length:n},(_,i)=>i);let r=seed;
  for(let i=n-1;i>0;i--){r=(Math.imul(r,1664525)+1013904223)>>>0;let j=r%(i+1);[p[i],p[j]]=[p[j],p[i]]}
  const enc=x=>p.reduce((v,j,i)=>v|(((x>>>i)&1)<<j),0);
  const dec=x=>p.reduce((v,j,i)=>v|(((x>>>j)&1)<<i),0);
  const step=(a,x)=>{let s=dec(x),lo=s&15,hi=s>>>4;if(a===0)lo=((lo<<1)&15)|(lo>>>3);if(a===1)lo^=((s>>>1)&(s>>>2))&1;if(a===2)lo^=((s>>>4)&(s>>>2))&1;hi=((hi<<1)&((1<<(n-4))-1))|(hi>>>(n-5));return enc(lo|(hi<<4))};
  const T=1000000000039n,gcd=(a,b)=>b?gcd(b,a%b):a,period=(n-4)/gcd(n-4,3),bound=16*period;
  let queries=0,maxCycle=0,oracleChecks=0,oracleWork=0;
  const starts=Array.from({length:n===10?1024:128},(_,i)=>n===10?i:((Math.imul(i+13,2654435761)>>>0)&((1<<n)-1)));
  const block=x=>{for(let a=0;a<3;a++){x=step(a,x);queries++}return x};
  for(const x of starts){
    let y=block(x),length=1;while(y!==x&&length<=bound){y=block(y);length++}
    if(y!==x||length>bound)throw Error("period bound violated");
    maxCycle=Math.max(maxCycle,length);
    let z=x;for(let i=0;i<Number(T%BigInt(length));i++)z=block(z);
    let a=x;for(let i=0;i<257;i++){for(let j=0;j<3;j++){a=step(j,a);oracleWork++}}
    let b=x;for(let i=0;i<257%length;i++)b=block(b);
    if(a!==b)throw Error("cycle check failed");
    let h=[x],q=x;for(let i=1;i<length;i++){for(let j=0;j<3;j++){q=step(j,q);oracleWork++}h.push(q)}
    if(z!==h[Number(T%BigInt(length))])throw Error("long check failed");oracleChecks++;
  }
  results.push({n,seed,starts:starts.length,highPeriod:period,provedBound:bound,maxCycle,checks:oracleChecks,sourceActionCalls:queries,independentAuditCalls:oracleWork});
 }
 return results;
}
if(require.main===module)console.log(JSON.stringify(cycleControl(),null,2));
