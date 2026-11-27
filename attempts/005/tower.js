"use strict";
function towerLevel(s,{width=5,cap=3000000,prefix=[],mode='copy'}={}){
 if(!Number.isSafeInteger(s.n)||s.n<0||!Array.isArray(s.clauses)||s.clauses.some(c=>!Array.isArray(c)||c.length>3||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>s.n)))throw Error("source");
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isInteger(width)||width<3||width>14||!Array.isArray(prefix)||prefix.length>s.n||!prefix.every(x=>x===0||x===1)||!['copy','normalized'].includes(mode))throw Error("options");
 let work=0,peak=0,splits=0,copies=0,rows=0,formed=0;const n=s.n,I=Array.from({length:n},()=>new Set()),F=new Map(),trace=[],stages=[];
 const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 const pow=k=>1n<<BigInt(k),bound=pow(n-prefix.length);
 function attach(scope,val){let id=formed++;const f={id,scope,val};F.set(id,f);for(const v of scope)I[v].add(id);peak=Math.max(peak,scope.length);return f;}
 function detach(f){F.delete(f.id);for(const v of f.scope)I[v].delete(f.id);}
 function evalAt(f,w){let k=0;for(let i=0;i<f.scope.length;i++){tick();k|=w[f.scope[i]]<<i;}return f.val[k];}
 const w=Array(n).fill(0);
 try{
 const C=[...s.clauses,...prefix.map((b,i)=>[b?i+1:-i-1])];
 for(const c of C){tick(c.length+1);const scope=[...new Set(c.map(l=>Math.abs(l)-1))].sort((a,b)=>a-b),val=[];for(let b=0;b<2**scope.length;b++){tick(c.length+1);val.push(c.some(l=>((b>>scope.indexOf(Math.abs(l)-1))&1)===Number(l>0))?1n:0n);}attach(scope,val);}
 // Fixed source-derived order: initial distinct-neighbor degree, then incidence count, then variable.
 const order=Array.from({length:n},(_,v)=>{const S=new Set();for(const id of I[v]){const f=F.get(id);tick(f.scope.length+1);for(const u of f.scope)if(u!==v)S.add(u);}return {v,d:S.size,c:I[v].size};}).sort((a,b)=>a.d-b.d||a.c-b.c||a.v-b.v).map(x=>x.v);
 tick(n*Math.ceil(Math.log2(n+1)));
 for(const v of order){
  const bucket=[...I[v]].map(id=>F.get(id)).sort((a,b)=>b.scope.length-a.scope.length||a.id-b.id);
  tick(bucket.length*Math.ceil(Math.log2(bucket.length+1))+1);
  const groups=[];
  for(const f of bucket){let best=null,bs=null;for(const g of groups){tick(g.scope.length+f.scope.length+1);const S=[...new Set([...g.scope,...f.scope])].sort((a,b)=>a-b);if(S.length<=width&&(!bs||S.length<bs.length)){best=g;bs=S;}}if(best){best.scope=bs;best.fs.push(f);}else groups.push({scope:f.scope.slice(),fs:[f]});}
  if(!groups.length)groups.push({scope:[v],fs:[]});
  copies+=groups.length;splits+=groups.length-1;
  const ids=[];
  for(let gi=0;gi<groups.length;gi++){const g=groups[gi],takeMax=mode==='normalized'&&gi>0;
   const S=g.scope.filter(u=>u!==v),maps=g.fs.map(f=>f.scope.map(u=>u===v?-1:S.indexOf(u))),vals=[];
   for(let b=0;b<2**S.length;b++){tick();let sum=0n;for(let x=0;x<2;x++){let prod=1n;for(let i=0;i<g.fs.length;i++){tick(maps[i].length+1);let k=0;for(let j=0;j<maps[i].length;j++){const p=maps[i][j];k|=(p===-1?x:(b>>p)&1)<<j;}prod*=g.fs[i].val[k];}sum=takeMax?(sum>prod?sum:prod):sum+prod;}vals.push(sum);rows++;}
   for(const f of g.fs){tick(f.scope.length+1);detach(f);}
   tick(S.length+1);attach(S,vals);ids.push(g.fs.map(f=>f.id));
  }
  trace.push({v,groups:ids});stages.push({v,bucket});
 }
 let raw=1n;for(const f of F.values()){tick();if(f.scope.length)throw Error("scope");raw*=f.val[0];}
 const upper=raw<bound?raw:bound;
 // Construct a source candidate using original bucket factors at the selected reverse coordinates.
 let lower=0n,witness=null,cube=null;
 if(upper>0n){
 for(let k=stages.length-1;k>=0;k--){const {v,bucket}=stages[k];let score=[];for(const b of [0,1]){w[v]=b;let p=1n;for(const f of bucket){tick();p*=evalAt(f,w);}score.push(p);}w[v]=Number(score[1]>score[0]);}
 const holds=C.every(c=>{tick(c.length+1);return c.some(l=>w[Math.abs(l)-1]===Number(l>0));});
 if(holds){
 witness=w.slice();cube=w.slice();const A=C.filter(c=>!c.some(l=>c.includes(-l)));
 const occ=Array.from({length:n},()=>[]),counts=A.map((c,i)=>{tick(c.length+1);let k=0;for(const l of c)if(w[Math.abs(l)-1]===Number(l>0)){k++;occ[Math.abs(l)-1].push(i);}return k;});
 let free=0;for(let v=prefix.length;v<n;v++){tick(occ[v].length+1);const ds=new Map();for(const i of occ[v])ds.set(i,(ds.get(i)||0)+1);if([...ds].every(([i,k])=>counts[i]>k)){for(const [i,k] of ds)counts[i]-=k;cube[v]=-1;free++;}}
 lower=pow(free);
 }
 }
 if(splits===0)lower=upper;
 return {status:upper===0n?"UNSAT":lower>0n?"SAT":"UNKNOWN",complete:true,width,prefix,mode,raw:raw.toString(),upper:upper.toString(),lower:lower.toString(),witness,cube,trace,metrics:{work,peak,splits,copies,rows,formed}};
 }catch(e){if(e.message!=="work")throw e;return {status:"UNKNOWN",complete:false,width,prefix,mode,raw:null,upper:bound.toString(),lower:"0",witness:null,cube:null,trace:[],metrics:{work,peak,splits,copies,rows,formed}};}
}
function replay(s,r,{cap=15000000}={}){
 if(!r.complete||!Array.isArray(r.trace)||r.trace.length!==s.n||!Number.isInteger(r.width)||r.width<3||r.width>14||!Array.isArray(r.prefix)||r.prefix.length>s.n||!r.prefix.every(x=>x===0||x===1)||!['copy','normalized'].includes(r.mode))return false;
 let work=0;const tick=(k=1)=>{work+=k;if(work>cap)throw Error("work");};
 const F=new Map(),seen=new Set(),C=[...s.clauses,...r.prefix.map((b,i)=>[b?i+1:-i-1])];let next=0,copies=0,splits=0;
 function table(scope,fn){const values=new Map();for(let j=0;j<2**scope.length;j++){tick(scope.length+1);const bits=scope.map((_,i)=>(j>>i)&1);values.set(bits.join(""),fn(new Map(scope.map((u,i)=>[u,bits[i]]))));}F.set(next++,{scope,values});}
 try{
 for(const c of C){const S=[...new Set(c.map(l=>Math.abs(l)-1))].sort((a,b)=>a-b);table(S,a=>c.some(l=>a.get(Math.abs(l)-1)===Number(l>0))?1n:0n);}
 for(const st of r.trace){
 const v=st.v;if(!Number.isInteger(v)||v<0||v>=s.n||seen.has(v)||!Array.isArray(st.groups)||!st.groups.length)return false;seen.add(v);
 const bucket=[];for(const [id,f] of F){tick(f.scope.length+1);if(f.scope.includes(v))bucket.push(id);}
 const flat=st.groups.flat();if(flat.length!==bucket.length||new Set(flat).size!==flat.length||flat.some(id=>!bucket.includes(id))||st.groups.some(g=>!Array.isArray(g)||(!g.length&&bucket.length)))return false;
 if(!bucket.length&&st.groups.length!==1)return false;
 copies+=st.groups.length;splits+=st.groups.length-1;
 for(let gi=0;gi<st.groups.length;gi++){const ids=st.groups[gi],takeMax=r.mode==='normalized'&&gi>0;const G=ids.map(id=>F.get(id)),S=[...new Set(G.flatMap(f=>f.scope).filter(u=>u!==v))].sort((a,b)=>a-b);if(S.length+1>r.width)return false;
 table(S,a=>{let sum=0n;for(const x of [0,1]){a.set(v,x);let p=1n;for(const f of G){tick(f.scope.length+1);p*=f.values.get(f.scope.map(u=>a.get(u)).join(""));}sum=takeMax?(sum>p?sum:p):sum+p;}return sum;});for(const id of ids)F.delete(id);
 }
 }
 let raw=1n;for(const f of F.values()){if(f.scope.length)return false;raw*=f.values.get("");}const bound=1n<<BigInt(s.n-r.prefix.length),u=raw<bound?raw:bound;
 if(raw.toString()!==r.raw||u.toString()!==r.upper||copies!==r.metrics.copies||splits!==r.metrics.splits)return false;
 let l=0n;if(r.witness!==null){if(!Array.isArray(r.witness)||r.witness.length!==s.n||!r.witness.every(b=>b===0||b===1)||!C.every(c=>c.some(v=>r.witness[Math.abs(v)-1]===Number(v>0))))return false;if(!Array.isArray(r.cube)||r.cube.length!==s.n||!r.cube.every((b,i)=>b===-1||b===r.witness[i]))return false;if(!C.every(c=>c.some(v=>c.includes(-v)||r.cube[Math.abs(v)-1]===Number(v>0))))return false;l=1n<<BigInt(r.cube.filter(b=>b===-1).length);}
 else if(r.cube!==null)return false;
 if(splits===0)l=u;
 return l.toString()===r.lower&&r.status===(u===0n?"UNSAT":l>0n?"SAT":"UNKNOWN");
 }catch{return false;}
}
function amplify(s,r,k=1){
 // For Z at tau=2^-(n+2), use C bounds and tail <=1/4. Amplification is energy powering, not independent-copy powering.
 if(!Number.isInteger(k)||k<1||k>1000)throw Error("power");
 const Q=1n<<BigInt((s.n+2)*k),err=1n<<BigInt(s.n-r.prefix.length);
 return {power:k,denominator:Q.toString(),lowerNumerator:(BigInt(r.lower)*Q).toString(),upperNumerator:(BigInt(r.upper)*Q+err).toString(),errorNumerator:err.toString(),decision:BigInt(r.upper)===0n?"UNSAT":BigInt(r.lower)>0n?"SAT":"UNKNOWN"};
}
function campaign(target){
 let seed=5112626;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const oracle=(s,p)=>{let count=0n;for(let j=0;j<2**s.n;j++)if(p.every((b,i)=>b===((j>>i)&1))&&s.clauses.every(c=>c.some(l=>((j>>>(Math.abs(l)-1))&1)===Number(l>0))))count++;return count;};
 let stats={sources:0,levels:0,splitLevels:0,positive:0,negative:0,unknown:0,tamper:0,strictTightening:0,exact:0};
 for(let t=0;t<240;t++){const n=rnd(9),m=rnd(22),clauses=[];for(let j=0;j<m;j++){const c=[],k=rnd(4);if(n)for(let h=0;h<k;h++)c.push((1+rnd(n))*(rnd(2)?1:-1));clauses.push(c);}const s={n,clauses},p=Array.from({length:rnd(n+1)},()=>rnd(2)),truth=oracle(s,p);stats.sources++;let prev=1n<<BigInt(n-p.length);
 for(const width of [3,5,8]){const r=towerLevel(s,{width,prefix:p});if(!r.complete||!replay(s,r)||BigInt(r.lower)>truth||BigInt(r.upper)<truth)throw Error("oracle");stats.levels++;stats.splitLevels+=Number(r.metrics.splits>0);stats[r.status==="SAT"?"positive":r.status==="UNSAT"?"negative":"unknown"]++;stats.exact+=Number(BigInt(r.upper)===truth&&BigInt(r.lower)===truth);if(BigInt(r.upper)<prev){stats.strictTightening++;prev=BigInt(r.upper);}if(replay(s,{...r,raw:(BigInt(r.raw)+1n).toString()}))throw Error("tamper");stats.tamper++;}}
 const controls=[];
 for(const n of [32,128,384,1024]){const s={n,clauses:Array.from({length:n/2},(_,i)=>[i+1,i+1+n/2])};const r=towerLevel(s,{width:3});if(!r.complete||r.lower!==(3n**BigInt(n/2)).toString()||r.upper!==r.lower||!replay(s,r))throw Error("independent "+n);controls.push({family:"pairs",n,lower:r.lower,metrics:r.metrics});}
 // Odd parity cycle is unsatisfiable; width-three local contraction captures global conflict.
 for(const n of [31,127,383]){const clauses=[];for(let i=1;i<n;i++)clauses.push([-i,i+1],[i,-i-1]);clauses.push([n,1],[-n,-1]);const s={n,clauses};const r=towerLevel(s,{width:3});if(!r.complete||r.status!=="UNSAT"||!replay(s,r))throw Error("cycle");controls.push({family:"odd-parity",n,upper:r.upper,metrics:r.metrics});}
 const dense=[];for(const width of [3,5,7]){const r=towerLevel(target,{width,cap:1000000});if(r.complete&&!replay(target,r))throw Error("dense replay");dense.push(r);}
 return {seed:5112626,stats,controls,dense};
}
function normalizedCampaign(){
 let seed=5112726;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 let stats={sources:0,levels:0,splitLevels:0,strict:0,exact:0,unknown:0,sat:0,unsat:0,tamper:0,nontrivial:0};
 for(let i=0;i<120;i++){const n=8+rnd(5),m=2*n+rnd(2*n),clauses=[],w=Array.from({length:n},()=>rnd(2));
 for(let j=0;j<m;j++){let v=new Set();while(v.size<3)v.add(1+rnd(n));const c=[...v].map(v=>rnd(2)?v:-v);if(i%2===0&&!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]=-c[0];clauses.push(c);}
 const s={n,clauses};let count=0n;for(let j=0;j<2**n;j++)if(clauses.every(c=>c.some(l=>((j>>>(Math.abs(l)-1))&1)===Number(l>0))))count++;
 stats.sources++;
 for(const width of [3,5,7]){const a=towerLevel(s,{width,mode:"copy"}),b=towerLevel(s,{width,mode:"normalized"});if(!a.complete||!b.complete||!replay(s,a)||!replay(s,b)||BigInt(b.upper)>BigInt(a.upper)||BigInt(b.upper)<count||BigInt(b.lower)>count)throw Error("normalized oracle");stats.levels++;stats.splitLevels+=Number(b.metrics.splits>0);stats.strict+=Number(BigInt(b.upper)<BigInt(a.upper));stats.nontrivial+=Number(BigInt(b.upper)<(1n<<BigInt(n)));stats.exact+=Number(BigInt(b.upper)===count&&BigInt(b.lower)===count);stats[b.status==="SAT"?"sat":b.status==="UNSAT"?"unsat":"unknown"]++;if(replay(s,{...b,raw:(BigInt(b.raw)+1n).toString()}))throw Error("tamper");stats.tamper++;}
 }
 return stats;
}
module.exports={towerLevel,replay,amplify,campaign,normalizedCampaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('../002/fresh-counterexample.json').source),null,2));
