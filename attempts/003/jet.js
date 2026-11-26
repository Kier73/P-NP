"use strict";
function jet(source,{cap=3000000,maxWidth=16,order=null}={}){
 if(!Number.isSafeInteger(source.n)||source.n<0||!Array.isArray(source.clauses)||source.clauses.some(c=>!Array.isArray(c)||c.length>3||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>source.n)))throw Error("source");
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isInteger(maxWidth)||maxWidth<0||maxWidth>24)throw Error("options");
 const n=source.n,m=source.clauses.length;
 if(order!==null&&(!Array.isArray(order)||order.length>n||new Set(order).size!==order.length||!order.every(v=>Number.isInteger(v)&&v>=0&&v<n)))throw Error("order");
 const D=1n<<BigInt(n),I=Array.from({length:n},()=>new Set()),remaining=new Set(),trace=[];
 let work=0,gauge=0n,peak=0,rows=0,reason=null,formed=false;
 const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 function attach(f){for(const v of f.scope)I[v].add(f);peak=Math.max(peak,f.scope.length);}
 function put(scope,values){let low=values[0];for(const a of values){tick();if(a<low)low=a;}const normalized=[];for(const a of values){tick();normalized.push(a-low);}gauge+=low;if(scope.length)attach({scope,values:normalized});}
 function score(v){const all=new Set();for(const f of I[v]){tick(f.scope.length+1);for(const u of f.scope)if(u!==v)all.add(u);}return {v,scope:[...all].sort((a,b)=>a-b),count:I[v].size};}
 function out(status){
  const r={status,reason,order:trace.slice(),denominator:D.toString(),lower:formed?gauge.toString():null,metrics:{work,peakScope:peak,rows,stages:trace.length,maxWidth,cap}};
  if(status==="EXACT"){const code=gauge%D;r.energy=Number(gauge/D);r.code=code.toString();r.witness=Array.from({length:n},(_,i)=>Number((code>>BigInt(i))&1n));r.poleNumerator=((BigInt(m)+1n)*D-gauge).toString();r.decision=r.energy===0?"SAT":"UNSAT";}return r;
 }
 try{
  for(let v=0;v<n;v++){tick();remaining.add(v);put([v],[0n,1n<<BigInt(v)]);}
  for(const c of source.clauses){tick(c.length+1);const scope=[...new Set(c.map(l=>Math.abs(l)-1))].sort((a,b)=>a-b),values=[];for(let b=0;b<2**scope.length;b++){tick(c.length+1);values.push(c.some(l=>((b>>scope.indexOf(Math.abs(l)-1))&1)===Number(l>0))?0n:D);}put(scope,values);}
  formed=true;
  while(remaining.size){
   let best=null;
   if(order!==null){if(trace.length===order.length){reason="prefix";return out("UNKNOWN");}best=score(order[trace.length]);}
   else for(const v of remaining){const t=score(v);if(!best||t.scope.length<best.scope.length||t.scope.length===best.scope.length&&(t.count<best.count||t.count===best.count&&v<best.v))best=t;}
   if(best.scope.length>maxWidth){reason="interface-width";return out("UNKNOWN");}
   const {v,scope}=best,bucket=[...I[v]],maps=bucket.map(f=>f.scope.map(u=>u===v?-1:scope.indexOf(u))),values=[];
   for(let b=0;b<2**scope.length;b++){tick();let lo=null;for(let x=0;x<2;x++){let value=0n;for(let i=0;i<bucket.length;i++){tick(maps[i].length+1);let k=0;for(let j=0;j<maps[i].length;j++){const p=maps[i][j];k|=(p===-1?x:((b>>p)&1))<<j;}value+=bucket[i].values[k];}if(lo===null||value<lo)lo=value;}values.push(lo);rows++;}
   let low=values[0];for(const a of values){tick();if(a<low)low=a;}const normalized=[];for(const a of values){tick();normalized.push(a-low);}
   tick(bucket.reduce((a,f)=>a+f.scope.length,scope.length));gauge+=low;for(const f of bucket)for(const u of f.scope)I[u].delete(f);if(scope.length)attach({scope,values:normalized});
   trace.push(v);remaining.delete(v);
  }
  tick(n+source.clauses.reduce((a,c)=>a+c.length+1,0));const r=out("EXACT");
  if(source.clauses.filter(c=>!c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0))).length!==r.energy)throw Error("jet witness invariant");return r;
 }catch(e){if(e.message!=="work")throw e;reason="work";return out("UNKNOWN");}
}
function independent(source,r,{cap=15000000}={}){
 if(r.status!=="EXACT"||!Array.isArray(r.order)||r.order.length!==source.n||new Set(r.order).size!==source.n||!r.order.every(v=>Number.isInteger(v)&&v>=0&&v<source.n))return false;
 const n=source.n,D=2n**BigInt(n),F=[];let work=0;const charge=k=>{work+=k;if(work>cap)throw Error("cap");};
 function table(S,fn){const T=new Map();for(let j=0;j<2**S.length;j++){charge(S.length+1);const bits=S.map((_,i)=>Number((BigInt(j)>>BigInt(i))&1n));T.set(bits.join(""),fn(bits));}return {S,T};}
 try{
 for(let v=0;v<n;v++)F.push(table([v],b=>BigInt(b[0])*(2n**BigInt(v))));
 for(const c of source.clauses){const S=[...new Set(c.map(l=>Math.abs(l)-1))];F.push(table(S,b=>c.some(l=>b[S.indexOf(Math.abs(l)-1)]===Number(l>0))?0n:D));}
 for(const v of r.order){const B=[],R=[];for(const f of F){charge(f.S.length+1);(f.S.includes(v)?B:R).push(f);}const S=[...new Set(B.flatMap(f=>f.S).filter(x=>x!==v))];if(S.length>24)return false;const G=table(S,b=>{let best=null;const a=new Map(S.map((u,j)=>[u,b[j]]));for(const x of [0,1]){a.set(v,x);let sum=0n;for(const f of B){charge(f.S.length+1);sum+=f.T.get(f.S.map(u=>a.get(u)).join(""));}if(best===null||sum<best)best=sum;}return best;});F.length=0;F.push(...R,G);}
 const q=F.reduce((sum,f)=>sum+f.T.get(""),0n);
 if(q.toString()!==r.lower||D.toString()!==r.denominator||Number(q/D)!==r.energy||(q%D).toString()!==r.code||((BigInt(source.clauses.length)+1n)*D-q).toString()!==r.poleNumerator||r.decision!==(q/D===0n?"SAT":"UNSAT"))return false;
 return Array.isArray(r.witness)&&r.witness.length===n&&r.witness.every((b,i)=>b===Number(((q%D)>>BigInt(i))&1n))&&source.clauses.filter(c=>!c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0))).length===r.energy;
 }catch{return false;}
}
function oracle(source){const D=1n<<BigInt(source.n);let best=null;for(let j=0;j<2**source.n;j++){const E=source.clauses.filter(c=>!c.some(l=>((j>>>(Math.abs(l)-1))&1)===Number(l>0))).length;const v=BigInt(E)*D+BigInt(j);if(best===null||v<best)best=v;}return best.toString();}
function campaign(target){
 let seed=3112626;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};let stats={exact:0,sat:0,unsat:0,tamperRejected:0};
 for(let i=0;i<320;i++){let n=rnd(9),clauses=[],m=rnd(20);for(let j=0;j<m;j++){const c=[],kmax=rnd(4);if(n)for(let k=0;k<kmax;k++)c.push((1+rnd(n))*(rnd(2)?1:-1));clauses.push(c);}const s={n,clauses},r=jet(s);if(r.status!=="EXACT"||r.lower!==oracle(s)||!independent(s,r))throw Error("oracle");stats.exact++;stats[r.decision.toLowerCase()]++;if(independent(s,{...r,poleNumerator:(BigInt(r.poleNumerator)+1n).toString()}))throw Error("tamper");stats.tamperRejected++;}
 const structured=[];
 for(const n of [32,128,384]){const s={n,clauses:[[1],...Array.from({length:n-1},(_,i)=>[[-i-1,i+2],[i+1,-i-2]]).flat()]};const r=jet(s,{order:Array.from({length:n},(_,i)=>i)});if(r.status!=="EXACT"||r.energy!==0||!r.witness.every(x=>x===1)||!independent(s,r))throw Error("chain "+n);structured.push({family:"equality",n,...r,witness:undefined});}
 for(const n of [32,128,384,1024]){const s={n,clauses:Array.from({length:n/2},(_,i)=>[i+1,i+1+n/2])};const order=Array.from({length:n/2},(_,i)=>[i,i+n/2]).flat(),r=jet(s,{order});if(r.status!=="EXACT"||r.energy!==0||!independent(s,r))throw Error("factor "+n+" "+r.reason);structured.push({family:"independent",n,...r,witness:undefined});}
 return {seed:3112626,stats,structured,dense:jet(target)};
}
module.exports={jet,independent,oracle,campaign};
if(require.main===module) console.log(JSON.stringify(campaign(require('../002/fresh-counterexample.json').source),null,2));
