"use strict";
function campaign(native,apiOnly){
"use strict";
const ok=(p,m)=>{if(!p)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x)),range=n=>Array.from({length:n},(_,i)=>i),inter=(a,b)=>a.filter(x=>b.includes(x)),sort=a=>a.slice().sort((a,b)=>a-b),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),meter=()=>({work:0,t(n=1){this.work+=n;}});
const mat=(r,c,fn)=>range(r).map(i=>range(c).map(j=>fn(i,j)));
function form(s,M){
 ok(s.kind==="relations"&&s.affine.length===0&&s.domains.every(d=>d===2)&&s.factors.length>=2&&s.factors.length<=64,"source");
 const n=s.factors.length,adj=range(n).map(()=>[]),seen=new Set();
 for(let i=0;i<n;i++){const f=s.factors[i];ok(f.scope.length<=10&&f.scope.length>=2&&eq(f.scope,sort([...new Set(f.scope)]))&&f.scope.every(v=>Number.isInteger(v)&&v>=0&&v<s.domains.length)&&f.cells.length===2**f.scope.length&&f.cells.every(c=>c===null||c==="1"),"factor");M.t(f.cells.length+f.scope.length);}
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){M.t(s.factors[i].scope.length*s.factors[j].scope.length);if(inter(s.factors[i].scope,s.factors[j].scope).length){adj[i].push(j);adj[j].push(i);}}
 ok(adj.filter(a=>a.length===1).length===2&&adj.every(a=>a.length===1||a.length===2),"not path");
 const order=[];let v=adj.findIndex(a=>a.length===1),last=-1;
 while(v!==undefined){ok(!seen.has(v),"cycle");seen.add(v);order.push(v);const q=adj[v].find(w=>w!==last);last=v;v=q;}
 ok(order.length===n,"disconnected");
 const bags=order.map(i=>s.factors[i].scope),blocks=[bags[0].filter(v=>!bags[1].includes(v)),...bags.slice(1).map((b,i)=>inter(b,bags[i])),bags.at(-1).filter(v=>!bags.at(-2).includes(v))];
 ok(blocks.every(b=>b.length>0&&b.length<=5)&&new Set(blocks.flat()).size===s.domains.length&&blocks.flat().length===s.domains.length&&blocks.every(b=>b.every(v=>v>=0&&v<s.domains.length)),"interface partition");
 for(let i=0;i<n;i++){M.t(bags[i].length);ok(eq(sort([...blocks[i],...blocks[i+1]]),bags[i]),"scope not adjacent interfaces");}
 return {order,blocks,positions:new Map(order.map((v,i)=>[v,i])),sizes:blocks.map(b=>2**b.length)};
}
function rawEdge(s,p,i,M){
 const f=s.factors[p.order[i]],L=p.blocks[i],R=p.blocks[i+1],pos=new Map(f.scope.map((v,j)=>[v,j]));
 return mat(p.sizes[i],p.sizes[i+1],(a,b)=>{let z=0;for(let k=0;k<L.length;k++)z|=((a>>k)&1)<<pos.get(L[k]);for(let k=0;k<R.length;k++)z|=((b>>k)&1)<<pos.get(R[k]);M.t(1+f.scope.length);return f.cells[z]!==null;});
}
function classes(raw,p,i,compressed,M){
 const groups=[],id=[],map=new Map(),n=p.sizes[i];
 for(let x=0;x<n;x++){
  let k=String(x);
  if(compressed){const left=i?raw[i-1].map(row=>Number(row[x])).join(""):"",right=i<raw.length?raw[i][x].map(Number).join(""):"";M.t(1+left.length+right.length);k=left+"/"+right;}
  else M.t();
  if(!map.has(k)){map.set(k,groups.length);groups.push([]);}
  id[x]=map.get(k);groups[id[x]].push(x);
 }
 return {groups,id};
}
function qualifiedEdge(s,p,i,parts,M){
 // Separate source replay: Horner coordinate indexing, verify every raw pair
 // maps to a constant class pair, never assume a hash or a chosen representative.
 const f=s.factors[p.order[i]],L=p.blocks[i],R=p.blocks[i+1],A=parts[i],B=parts[i+1],out=mat(A.groups.length,B.groups.length,()=>null);
 for(let a=0;a<p.sizes[i];a++)for(let b=0;b<p.sizes[i+1];b++){
  let index=0;for(let j=f.scope.length-1;j>=0;j--){const v=f.scope[j],k=L.indexOf(v);index=2*index+(k>=0?(a>>k)&1:(b>>R.indexOf(v))&1);}
  const x=A.id[a],y=B.id[b],value=f.cells[index]!==null;M.t(1+f.scope.length);
  if(out[x][y]===null)out[x][y]=value;else ok(out[x][y]===value,"unqualified quotient");
 }
 return out;
}
function members(part,allowed,M){
 const sets=part.groups.map(()=>[]);for(let v=0;v<part.id.length;v++){M.t();if(allowed.has(v))sets[part.id[v]].push(v);}return sets;
}
function mult(A,B,M){
 ok(A[0].length===B.length,"matrix dimensions");const O=mat(A.length,B[0].length,()=>0n);
 for(let i=0;i<A.length;i++)for(let k=0;k<B.length;k++){M.t();if(A[i][k]===0n)continue;for(let j=0;j<B[0].length;j++){M.t();if(B[k][j]!==0n)O[i][j]+=A[i][k]*B[k][j];}}
 return O;
}
function buildTree(leaves,M,l=0,r=leaves.length){if(r-l===1)return {l,r,A:leaves[l]};const mid=(l+r)>>1,L=buildTree(leaves,M,l,mid),R=buildTree(leaves,M,mid,r);return {l,r,L,R,A:mult(L.A,R.A,M)};}
function updateTree(t,leaves,dirty,M){
 if(!dirty.some(i=>i>=t.l&&i<t.r))return t;
 if(!t.L){t.A=leaves[t.l];return t;}updateTree(t.L,leaves,dirty,M);updateTree(t.R,leaves,dirty,M);t.A=mult(t.L.A,t.R.A,M);return t;
}
function leaf(h,i,M){
 const S=h.members;
 if(i===0){M.t(S[0].length);return [S[0].map(a=>BigInt(a.length))];}
 if(i===S.length){M.t(S.at(-1).length);return S.at(-1).map(()=>[1n]);}
 const E=h.edges[i-1];M.t(E.length*E[0].length);return E.map(r=>r.map((b,j)=>b?BigInt(S[i][j].length):0n));
}
function open(s,compressed){
 const M=meter(),p=form(s,M),raw=p.order.map((_,i)=>rawEdge(s,p,i,M)),parts=p.blocks.map((_,i)=>classes(raw,p,i,compressed,M));
 const allowed=p.sizes.map(n=>new Set(range(n))),h={s:copy(s),p,raw,parts,allowed,compressed,M};
 h.edges=raw.map((_,i)=>qualifiedEdge(s,p,i,parts,M));h.members=parts.map((v,i)=>members(v,allowed[i],M));h.leaves=range(parts.length+1).map(i=>leaf(h,i,M));h.tree=buildTree(h.leaves,M);return h;
}
function refresh(h,ids){
 const dirty=sort([...new Set(ids)].filter(i=>i>=0&&i<h.leaves.length));for(const i of dirty)h.leaves[i]=leaf(h,i,h.M);
 updateTree(h.tree,h.leaves,dirty,h.M);
}
function restrict(h,i,allowed){
 h.allowed[i]=new Set(allowed);h.members[i]=members(h.parts[i],h.allowed[i],h.M);refresh(h,[i]);
}
function revise(h,id,index,value){
 const i=h.p.positions.get(id);ok(i!==undefined&&index>=0&&index<h.s.factors[id].cells.length&&(value===null||value==="1"),"revision");
 h.s.factors[id].cells[index]=value;h.raw[i]=rawEdge(h.s,h.p,i,h.M);
 if(h.compressed){for(const j of [i,i+1]){h.parts[j]=classes(h.raw,h.p,j,true,h.M);h.members[j]=members(h.parts[j],h.allowed[j],h.M);}}
 const edges=h.compressed?[i-1,i,i+1].filter(j=>j>=0&&j<h.raw.length):[i];
 for(const j of edges)h.edges[j]=qualifiedEdge(h.s,h.p,j,h.parts,h.M);
 refresh(h,h.compressed?[i,i+1,i+2]:[i+1]);
}
function result(h){
 const count=h.tree.A[0][0];if(!count)return {count,witness:null};
 const path=[];function visit(t,a,b){if(!t.L){path.push(b);return;}for(let k=0;k<t.L.A[0].length;k++){h.M.t();if(t.L.A[a][k]&&t.R.A[k][b]){visit(t.L,a,k);visit(t.R,k,b);return;}}throw Error("path");}
 visit(h.tree,0,0);const w=Array(h.s.domains.length).fill(0);
 for(let i=0;i<h.parts.length;i++){const x=h.members[i][path[i]][0];ok(x!==undefined,"empty class");for(let j=0;j<h.p.blocks[i].length;j++){h.M.t();w[h.p.blocks[i][j]]=(x>>j)&1;}}
 // Independent full source witness + restriction check.
 for(const f of h.s.factors){let z=0;for(let j=f.scope.length-1;j>=0;j--)z=2*z+w[f.scope[j]];h.M.t(f.scope.length+1);ok(f.cells[z]!==null,"original witness");}
 for(let i=0;i<h.p.blocks.length;i++){let x=0;for(let j=0;j<h.p.blocks[i].length;j++)x|=w[h.p.blocks[i][j]]<<j;h.M.t(h.p.blocks[i].length);ok(h.allowed[i].has(x),"intention witness");}
 return {count,witness:w};
}
function oracle(s,p,allowed){
 const M=meter(),raw=p.order.map((_,i)=>rawEdge(s,p,i,M));let v=range(p.sizes[0]).map(x=>allowed[0].has(x)?1n:0n);
 for(let i=0;i<raw.length;i++){const w=range(p.sizes[i+1]).map(()=>0n);for(let a=0;a<v.length;a++)for(let b=0;b<w.length;b++){M.t();if(raw[i][a][b]&&allowed[i+1].has(b))w[b]+=v[a];}v=w;}
 return v.reduce((a,b)=>a+b,0n);
}
// Stronger direct baseline: retain original transition rows and prefix
// count vectors. Recompute only the affected suffix; reconstruct a witness
// by backtracking nonzero prefix entries against original relations.
function prefixOpen(s){
 const M=meter(),p=form(s,M),raw=p.order.map((_,i)=>rawEdge(s,p,i,M)),allowed=p.sizes.map(n=>new Set(range(n))),h={s:copy(s),p,raw,allowed,M,v:[]};
 prefixRepair(h,0);return h;
}
function prefixRepair(h,start){
 if(start===0){h.v[0]=range(h.p.sizes[0]).map(x=>h.allowed[0].has(x)?1n:0n);h.M.t(h.p.sizes[0]);start=1;}
 for(let i=start;i<h.p.sizes.length;i++){
  const prev=h.v[i-1],next=range(h.p.sizes[i]).map(()=>0n),A=h.raw[i-1];
  for(let a=0;a<prev.length;a++){h.M.t();if(!prev[a])continue;for(let b=0;b<next.length;b++){h.M.t();if(A[a][b]&&h.allowed[i].has(b))next[b]+=prev[a];}}
  h.v[i]=next;
 }
}
function prefixResult(h){
 const v=h.v.at(-1);h.M.t(v.length);const count=v.reduce((a,b)=>a+b,0n);if(!count)return count;
 const codes=[v.findIndex(x=>x>0n)];for(let i=h.raw.length-1;i>=0;i--){const b=codes[0],j=h.v[i].findIndex((x,a)=>{h.M.t();return x>0n&&h.raw[i][a][b];});ok(j>=0,"prefix witness");codes.unshift(j);}
 const w=Array(h.s.domains.length).fill(0);for(let i=0;i<codes.length;i++)for(let j=0;j<h.p.blocks[i].length;j++){h.M.t();w[h.p.blocks[i][j]]=(codes[i]>>j)&1;}
 for(const f of h.s.factors){let z=0;for(let j=f.scope.length-1;j>=0;j--)z=2*z+w[f.scope[j]];h.M.t(f.scope.length+1);ok(f.cells[z]!==null,"prefix original witness");}
 for(let i=0;i<codes.length;i++){h.M.t(h.p.blocks[i].length);ok(h.allowed[i].has(codes[i]),"prefix restrictions");}
 return count;
}
function fixture(seed,n,width){
 let x=seed>>>0;const next=()=>x=(Math.imul(x,1664525)+1013904223)>>>0;
 const vars=range((n+1)*width);for(let i=vars.length-1;i;i--){const j=next()%(i+1);[vars[i],vars[j]]=[vars[j],vars[i]];}
 const B=range(n+1).map(i=>sort(vars.slice(i*width,(i+1)*width))),N=2**width;
 const types=B.map((_,i)=>{const v=range(N);for(let j=N-1;j;j--){const k=next()%(j+1);[v[j],v[k]]=[v[k],v[j]];}return v.map(x=>x%4);});
 const factors=range(n).map(i=>{const scope=sort([...B[i],...B[i+1]]),cells=range(N*N).map(z=>{const val=v=>(z>>scope.indexOf(v))&1,code=b=>b.reduce((a,v,j)=>a+(val(v)<<j),0),a=types[i][code(B[i])],b=types[i+1][code(B[i+1])];return ((a+b+i)%4!==0&&((a^b)!==3||i%2===0))?"1":null;});return {scope,cells};});
 for(let i=factors.length-1;i;i--){const j=next()%(i+1);[factors[i],factors[j]]=[factors[j],factors[i]];}
 return {kind:"relations",domains:vars.map(()=>2),affine:[],factors};
}
function run(seed,n,width,rounds,nativeChecks){
 const s=fixture(seed,n,width),h=open(s,true),r=open(s,false),prefix=prefixOpen(s),formation=h.M.work,rawFormation=r.M.work,initial=h.parts.map(x=>x.groups.length),initialRaw=h.p.sizes.reduce((a,b)=>a+b,0),initialClasses=initial.reduce((a,b)=>a+b,0);
 let nativeWork=0,checkedNative=0,zero=0,nonzero=0,changes=0,restrictions=0,fullWork=0,split=0;const evidence=[];
 for(let t=0;t<rounds;t++){
  if(t%4===0){const i=(t*7+1)%n,id=h.p.order[i],index=(seed+13*t)%s.factors[id].cells.length,value=h.s.factors[id].cells[index]===null?"1":null,before=h.parts.reduce((a,b)=>a+b.groups.length,0);revise(h,id,index,value);revise(r,id,index,value);prefix.s.factors[id].cells[index]=value;prefix.raw[i]=rawEdge(prefix.s,prefix.p,i,prefix.M);prefixRepair(prefix,i+1);changes++;if(h.parts.reduce((a,b)=>a+b.groups.length,0)>before)split++;}
  else{const i=(t*5+2)%(n+1),N=h.p.sizes[i],allowed=t%11===0?[]:range(N).filter(x=>t%3===0||((x+t)%3!==0));restrict(h,i,allowed);restrict(r,i,allowed);prefix.allowed[i]=new Set(allowed);prefixRepair(prefix,i);restrictions++;}
  const a=result(h),b=result(r),o=oracle(h.s,h.p,h.allowed);ok(a.count===b.count&&b.count===o&&prefixResult(prefix)===o,"exact count");
  const cold=open(h.s,false);for(let i=0;i<h.allowed.length;i++)if(h.allowed[i].size!==h.p.sizes[i])restrict(cold,i,[...h.allowed[i]]);ok(result(cold).count===o,"cold exact");fullWork+=cold.M.work;
  if(o)nonzero++;else zero++;
  if(t<nativeChecks){const src=copy(h.s);for(let i=0;i<h.allowed.length;i++)if(h.allowed[i].size!==h.p.sizes[i])src.factors.push({scope:h.p.blocks[i],cells:range(h.p.sizes[i]).map(x=>h.allowed[i].has(x)?"1":null)});
   const q=native.run(src,"count",{work:20000000,verification:20000000,cells:65536});ok(q.status==="exact"&&BigInt(q.value)===o,"SG-012 original count");nativeWork+=q.attempts[0].work+q.attempts[0].verificationWork;checkedNative++;
  }
  evidence.push({t,count:String(o),classes:h.parts.map(x=>x.groups.length),compressedWork:h.M.work,rawWork:r.M.work});
 }
 // Force a bad merger between inequivalent neighboring states; source replay
 // must reject rather than trust the producer's proposed partition.
 const bad=h.parts.map(p=>({groups:p.groups.map(g=>g.slice()),id:p.id.slice()}));let at=bad.findIndex(p=>p.groups.length>1);ok(at>=0,"distinct classes");bad[at].groups[0].push(...bad[at].groups[1]);bad[at].groups.splice(1,1);bad[at].id=bad[at].id.map(x=>x===1?0:x>1?x-1:x);
 let refused=false;try{for(const i of [at-1,at].filter(i=>i>=0&&i<n))qualifiedEdge(h.s,h.p,i,bad,meter());}catch{refused=true;}ok(refused,"false equivalence");
 return {seed,n,width,variables:s.domains.length,rounds,initialRaw,initialClasses,initial,finalClasses:h.parts.map(x=>x.groups.length),formation,rawFormation,compressed:h.M.work,rawIncremental:r.M.work,rawPrefix:prefix.M.work,fullWork,nativeWork,checkedNative,zero,nonzero,changes,restrictions,split,refused:1,evidence};
}
if(apiOnly)return {fixture,form,rawEdge,classes,qualifiedEdge,members,oracle,prefixOpen,prefixRepair,prefixResult};
const rows=[run(441,5,3,16,4),run(883,12,4,36,2),run(1973,24,5,48,0)];
const totals={};for(const k of ["rounds","initialRaw","initialClasses","formation","rawFormation","compressed","rawIncremental","rawPrefix","fullWork","nativeWork","checkedNative","zero","nonzero","changes","restrictions","split","refused"])totals[k]=rows.reduce((a,r)=>a+r[k],0);
return {version:"SGL-006",rows,totals};
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require("../adaptive-interpreter/src/relations.js")),null,2));
