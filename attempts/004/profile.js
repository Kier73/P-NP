"use strict";
function profile(source,{cap=3000000,seed=404,rounds=8,batch=8,restarts=4}={}){
 if(!Number.isSafeInteger(source.n)||source.n<0||!Array.isArray(source.clauses)||source.clauses.some(c=>!Array.isArray(c)||c.length>3||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>source.n)))throw Error("source");
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isInteger(rounds)||rounds<1||rounds>32||!Number.isInteger(batch)||batch<1||batch>32||!Number.isInteger(restarts)||restarts<1||restarts>32)throw Error("options");
 let work=0,sweeps=0,fixes=0,forced=0,tries=0,conflicts=0,best=null;
 const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;};
 const out=(status,witness=null)=>({status,witness,metrics:{work,sweeps,fixes,forced,tries,conflicts,best,cap}});
 try{
 const C=[];for(const c of source.clauses){tick(c.length+1);const d=[...new Set(c)];if(!d.some(l=>d.includes(-l)))C.push(d);}
 const n=source.n;
 const valid=w=>source.clauses.every(c=>{tick(c.length+1);return c.some(l=>w[Math.abs(l)-1]===Number(l>0));});
 for(let attempt=0;attempt<restarts;attempt++){
  tries++;const a=Array(n).fill(-1);tick(n);
  const E=[];const O=Array.from({length:n},()=>[]);const CE=[];
  for(let i=0;i<C.length;i++){const list=[];for(const l of C[i]){tick();const j=E.length,v=Math.abs(l)-1;E.push({v,i,l});O[v].push(j);list.push(j);}CE.push(list);}
  // Source-bound unit propagation; contradiction only excludes this provisional prefix.
  const propagate=()=>{let change=true;while(change){change=false;for(const c of C){tick(c.length+1);let sat=false,unknown=0,last=0;for(const l of c){const b=a[Math.abs(l)-1];if(b===Number(l>0)){sat=true;break;}if(b===-1){unknown++;last=l;}}if(sat)continue;if(!unknown)return false;if(unknown===1){a[Math.abs(last)-1]=Number(last>0);forced++;change=true;}}}return true;};
  if(!propagate()){conflicts++;continue;}
  let fmsg=Array(E.length).fill(0),qmsg=E.map(()=>.48+.04*rnd()),bias=Array.from({length:n},()=>.02*(rnd()-.5));tick(2*E.length+n);
  let failed=false,round=0;
  while(a.includes(-1)){
   round++;let active=0;const live=CE.map(es=>{tick(es.length+1);const sat=es.some(j=>a[E[j].v]===Number(E[j].l>0));if(sat)return [];const es1=es.filter(j=>a[E[j].v]===-1);active+=es1.length;return es1;});
   if(!active){for(let v=0;v<n;v++){tick();if(a[v]===-1)a[v]=0;}break;}
   const rho=2**(-Math.min(12,2+round)); // advisory finite-scale profile, not exact rational partition evaluation
   let total=[];
   for(let k=0;k<rounds;k++){
    const next=Array(E.length).fill(0);tick(E.length);
    for(const es of live)for(const j of es){tick(es.length+1);let p=1;for(const h of es)if(h!==j)p*=qmsg[h];const u=-Math.log(Math.max(1e-12,1-(1-rho)*p));next[j]=.5*fmsg[j]+.5*(E[j].l>0?u:-u);}
    total=bias.slice();tick(n);
    for(let j=0;j<E.length;j++){tick();total[E[j].v]+=next[j];}
    for(const es of live)for(const j of es){tick();const v=E[j].v,h=total[v]-next[j],p=1/(1+Math.exp(Math.max(-40,Math.min(40,h))));qmsg[j]=.5*qmsg[j]+.5*(E[j].l>0?p:1-p);}
    fmsg=next;sweeps++;
   }
   const ranked=[];for(let v=0;v<n;v++){tick();if(a[v]===-1)ranked.push([v,Math.abs(total[v]),Number(total[v]>=0)]);}
   ranked.sort((x,y)=>y[1]-x[1]||x[0]-y[0]);tick(ranked.length*Math.ceil(Math.log2(ranked.length+1)));
   for(const [v,_,b] of ranked.slice(0,batch)){if(a[v]!==-1)continue;tick();a[v]=b;fixes++;if(!propagate()){failed=true;conflicts++;break;}}
   if(failed)break;
  }
  if(!failed&&valid(a))return out("SAT",a);
  const remain=a.filter(b=>b===-1).length;best=best===null?remain:Math.min(best,remain);
 }
 return out("UNKNOWN");
 }catch(e){if(e.message!=="work")throw e;return out("UNKNOWN");}
}
function finiteOracle(source,prefix=[]){
 const n=source.n,B=n+2,base=1n<<BigInt(B),m=source.clauses.length,scale=base**BigInt(m);
 let z=0n,count=0n,marks=Array(n).fill(0n);
 for(let j=0;j<2**n;j++){if(prefix.some((b,i)=>b!==((j>>i)&1)))continue;const energy=source.clauses.filter(c=>!c.some(l=>((j>>>(Math.abs(l)-1))&1)===Number(l>0))).length;const term=base**BigInt(m-energy);z+=term;if(energy===0){count++;for(let i=0;i<n;i++)marks[i]+=BigInt((j>>i)&1);}}
 return {z,scale,count,marks,integer:z/scale,decide:2n*z>=scale};
}
function campaign(target){
 let seed=4112626;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};let cases=0,prefixes=0,marked=0,oracleSat=0,profileSat=0,profileUnknown=0;
 for(let k=0;k<160;k++){const n=rnd(9),clauses=[],m=rnd(17);for(let j=0;j<m;j++){const c=[],w=rnd(4);if(n)for(let l=0;l<w;l++)c.push((1+rnd(n))*(rnd(2)?1:-1));clauses.push(c);}const s={n,clauses};const r=finiteOracle(s);if(r.integer!==r.count||r.decide!==(r.count>0n)||4n*(r.z-r.count*r.scale)>r.scale)throw Error("finite gap");cases++;oracleSat+=Number(r.count>0n);
 let p=[];if(r.count>0n)for(let i=0;i<n;i++){const q=finiteOracle(s,[...p,0]);prefixes++;if(q.decide)p.push(0);else p.push(1);}if(r.count>0n&&!clauses.every(c=>c.some(l=>p[Math.abs(l)-1]===Number(l>0))))throw Error("prefix");
 for(let i=0;i<n;i++){let z=0n;const B=1n<<BigInt(n+2);for(let j=0;j<2**n;j++)if((j>>i)&1){const e=clauses.filter(c=>!c.some(l=>((j>>>(Math.abs(l)-1))&1)===Number(l>0))).length;z+=B**BigInt(m-e);}if(z/r.scale!==r.marks[i])throw Error("mark");marked++;}
 const q=profile(s,{cap:20000});if(q.status==="SAT"){if(r.count===0n||!clauses.every(c=>c.some(l=>q.witness[Math.abs(l)-1]===Number(l>0))))throw Error("profile witness");profileSat++;}else profileUnknown++;
 }
 const dense=profile(target);
 return {seed:4112626,cases,prefixes,marked,oracleSat,profileSat,profileUnknown,dense};
}
function profileIndexed(source,{cap=3000000,seed=404,rounds=8,batch=8,restarts=4}={}){
 if(!Number.isSafeInteger(source.n)||source.n<0||!Array.isArray(source.clauses)||source.clauses.some(c=>!Array.isArray(c)||c.length>3||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>source.n)))throw Error("source");
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isInteger(rounds)||rounds<1||rounds>32||!Number.isInteger(batch)||batch<1||batch>32||!Number.isInteger(restarts)||restarts<1||restarts>32)throw Error("options");
 let work=0,sweeps=0,fixes=0,forced=0,tries=0,conflicts=0,best=null;
 const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;};
 const out=(status,witness=null)=>({status,witness,metrics:{work,sweeps,fixes,forced,tries,conflicts,best,cap}});
 try{
 const C=[];for(const c of source.clauses){tick(c.length+1);const d=[...new Set(c)];if(!d.some(l=>d.includes(-l)))C.push(d);}
 const n=source.n;
 const valid=w=>source.clauses.every(c=>{tick(c.length+1);return c.some(l=>w[Math.abs(l)-1]===Number(l>0));});
 for(let attempt=0;attempt<restarts;attempt++){
  tries++;const a=Array(n).fill(-1);tick(n);
  const E=[];const O=Array.from({length:n},()=>[]);const CE=[];
  for(let i=0;i<C.length;i++){const list=[];for(const l of C[i]){tick();const j=E.length,v=Math.abs(l)-1;E.push({v,i,l});O[v].push(j);list.push(j);}CE.push(list);}
  // Source-bound unit propagation; contradiction only excludes this provisional prefix.
  const satCount=Array(C.length).fill(0),freeCount=C.map(c=>c.length),queue=[];
  const assign=(v,b)=>{if(a[v]!==-1)return a[v]===b;a[v]=b;for(const j of O[v]){tick();const {i,l}=E[j];freeCount[i]--;if(b===Number(l>0))satCount[i]++;if(!satCount[i]&&freeCount[i]<=1)queue.push(i);}return true;};
  for(let i=0;i<C.length;i++){tick();if(freeCount[i]<=1)queue.push(i);}
  const propagate=()=>{for(let k=0;k<queue.length;k++){tick();const i=queue[k];if(satCount[i])continue;if(!freeCount[i])return false;if(freeCount[i]===1){for(const j of CE[i]){tick();if(a[E[j].v]===-1){assign(E[j].v,Number(E[j].l>0));forced++;break;}}}}queue.length=0;return true;};
  if(!propagate()){conflicts++;continue;}
  let fmsg=Array(E.length).fill(0),qmsg=E.map(()=>.48+.04*rnd()),bias=Array.from({length:n},()=>.02*(rnd()-.5));tick(2*E.length+n);
  let failed=false,round=0;
  while(a.includes(-1)){
   round++;let active=0;const live=CE.map(es=>{tick(es.length+1);const sat=es.some(j=>a[E[j].v]===Number(E[j].l>0));if(sat)return [];const es1=es.filter(j=>a[E[j].v]===-1);active+=es1.length;return es1;});
   if(!active){for(let v=0;v<n;v++){tick();if(a[v]===-1)a[v]=0;}break;}
   const rho=2**(-Math.min(12,2+round)); // advisory finite-scale profile, not exact rational partition evaluation
   let total=[];
   for(let k=0;k<rounds;k++){
    const next=new Map();
    for(const es of live)for(const j of es){tick(es.length+1);let p=1;for(const h of es)if(h!==j)p*=qmsg[h];const u=-Math.log(Math.max(1e-12,1-(1-rho)*p));next.set(j,.5*(fmsg[j]??0)+.5*(E[j].l>0?u:-u));}
    total=bias.slice();tick(n);
    for(const [j,val] of next){tick();total[E[j].v]+=val;}
    for(const es of live)for(const j of es){tick();const v=E[j].v,h=total[v]-next.get(j),p=1/(1+Math.exp(Math.max(-40,Math.min(40,h))));qmsg[j]=.5*qmsg[j]+.5*(E[j].l>0?p:1-p);}
    for(const [j,val] of next){tick();fmsg[j]=val;}sweeps++;
   }
   const ranked=[];for(let v=0;v<n;v++){tick();if(a[v]===-1)ranked.push([v,Math.abs(total[v]),Number(total[v]>=0)]);}
   ranked.sort((x,y)=>y[1]-x[1]||x[0]-y[0]);tick(ranked.length*Math.ceil(Math.log2(ranked.length+1)));
   for(const [v,_,b] of ranked.slice(0,batch)){if(a[v]!==-1)continue;tick();assign(v,b);fixes++;if(!propagate()){failed=true;conflicts++;break;}}
   if(failed)break;
  }
  if(!failed&&valid(a))return out("SAT",a);
  const remain=a.filter(b=>b===-1).length;best=best===null?remain:Math.min(best,remain);
 }
 return out("UNKNOWN");
 }catch(e){if(e.message!=="work")throw e;return out("UNKNOWN");}
}

module.exports={profile,profileIndexed,finiteOracle,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('../002/fresh-counterexample.json').source),null,2));
