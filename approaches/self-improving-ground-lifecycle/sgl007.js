"use strict";
function campaign(native,previous){
"use strict";
const A=previous(native,true),ok=(p,m)=>{if(!p)throw Error(m)},clone=x=>JSON.parse(JSON.stringify(x)),range=n=>Array.from({length:n},(_,i)=>i),meter=()=>({work:0,t(n=1){this.work+=n;}}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function open(s){
 const M=meter(),p=A.form(s,M),raw=p.order.map((_,i)=>A.rawEdge(s,p,i,M)),parts=p.blocks.map((_,i)=>A.classes(raw,p,i,true,M)),edges=raw.map((_,i)=>A.qualifiedEdge(s,p,i,parts,M)),allowed=p.sizes.map(n=>new Set(range(n))),members=parts.map((x,i)=>A.members(x,allowed[i],M));
 const h={s:clone(s),p,raw,parts,edges,allowed,members,M,v:[]};repair(h,0);return h;
}
function repair(h,start){
 if(start===0){h.v[0]=h.members[0].map(x=>BigInt(x.length));h.M.t(h.members[0].length);start=1;}
 for(let i=start;i<h.parts.length;i++){
  const E=h.edges[i-1],v=h.v[i-1],w=h.members[i].map(()=>0n);
  for(let a=0;a<v.length;a++){h.M.t();if(!v[a])continue;for(let b=0;b<w.length;b++){h.M.t();if(E[a][b])w[b]+=v[a]*BigInt(h.members[i][b].length);}}h.v[i]=w;
 }
}
function result(h){
 const v=h.v.at(-1);h.M.t(v.length);const count=v.reduce((a,b)=>a+b,0n);if(!count)return count;
 const path=[v.findIndex(x=>x>0n)];
 for(let i=h.edges.length-1;i>=0;i--){const b=path[0],a=h.v[i].findIndex((x,j)=>{h.M.t();return x>0n&&h.edges[i][j][b];});ok(a>=0,"quotient witness");path.unshift(a);}
 const w=Array(h.s.domains.length).fill(0);
 for(let i=0;i<path.length;i++){const code=h.members[i][path[i]][0];ok(code!==undefined,"member");for(let j=0;j<h.p.blocks[i].length;j++){h.M.t();w[h.p.blocks[i][j]]=(code>>j)&1;}}
 for(const f of h.s.factors){let z=0;for(let j=f.scope.length-1;j>=0;j--)z=2*z+w[f.scope[j]];h.M.t(1+f.scope.length);ok(f.cells[z]!==null,"original witness");}
 for(let i=0;i<path.length;i++){let x=0;for(let j=0;j<h.p.blocks[i].length;j++)x|=w[h.p.blocks[i][j]]<<j;h.M.t(h.p.blocks[i].length);ok(h.allowed[i].has(x),"original intention");}
 return count;
}
function coords(p,f,i,index,M){
 let a=0,b=0;for(let j=0;j<p.blocks[i].length;j++){M.t();a|=((index>>f.scope.indexOf(p.blocks[i][j]))&1)<<j;}for(let j=0;j<p.blocks[i+1].length;j++){M.t();b|=((index>>f.scope.indexOf(p.blocks[i+1][j]))&1)<<j;}return [a,b];
}
function isolate(P,x,M){
 const groups=P.groups.map(g=>g.slice()),old=P.id[x];M.t(P.id.length);
 if(groups[old].length>1){groups[old]=groups[old].filter(v=>v!==x);groups.push([x]);}
 const id=[];for(let i=0;i<groups.length;i++)for(const v of groups[i]){M.t();id[v]=i;}return {groups,id};
}
// Receiver validates a complete disjoint refinement of the already admitted
// partition, not a claim about a fresh untrusted quotient.
function refinement(old,next,x,M){
 const n=old.id.length,seen=new Set(),parent=[];
 if(!Array.isArray(next.id)||next.id.length!==n||!Array.isArray(next.groups)||next.groups.some(g=>!g.length))return null;
 for(let i=0;i<next.groups.length;i++){const g=next.groups[i],p=old.id[g[0]];for(const v of g){M.t();if(!Number.isInteger(v)||v<0||v>=n||seen.has(v)||next.id[v]!==i||old.id[v]!==p)return null;seen.add(v);}parent.push(p);}
 if(seen.size!==n||next.groups[next.id[x]]?.length!==1)return null;
 return parent;
}
function delta(h,i,index,value,proposals=null){
 const f=h.s.factors[h.p.order[i]],M=h.M;
 if(!Number.isInteger(index)||index<0||index>=f.cells.length||(value!==null&&value!=="1")||f.cells[index]===value)return false;
 const [a,b]=coords(h.p,f,i,index,M);
 // Independent inverse indexing of the single source cell.
 let z=0;for(let j=f.scope.length-1;j>=0;j--){const v=f.scope[j],k=h.p.blocks[i].indexOf(v);z=2*z+(k>=0?(a>>k)&1:(b>>h.p.blocks[i+1].indexOf(v))&1);M.t();}
 if(z!==index||h.raw[i][a][b]!== (f.cells[index]!==null))return false;
 const L=proposals?.[0]??isolate(h.parts[i],a,M),R=proposals?.[1]??isolate(h.parts[i+1],b,M),pl=refinement(h.parts[i],L,a,M),pr=refinement(h.parts[i+1],R,b,M);if(!pl||!pr)return false;
 const updates=[];
 for(const j of [i-1,i,i+1].filter(j=>j>=0&&j<h.edges.length)){
  const old=h.edges[j],left=j===i?pl:j===i+1?pr:range(old.length),right=j===i-1?pl:j===i?pr:range(old[0].length);
  const E=left.map(x=>right.map(y=>{M.t();return old[x][y];}));
  if(j===i){if(E[L.id[a]][R.id[b]]!== (f.cells[index]!==null))return false;E[L.id[a]][R.id[b]]=value!==null;}
  updates.push([j,E]);
 }
 // Commit only after verification. All unaffected pairs inherit qualified old
 // blocks; the sole changed pair is singleton x singleton.
 f.cells[index]=value;h.raw[i][a][b]=value!==null;h.parts[i]=L;h.parts[i+1]=R;
 for(const [j,E] of updates)h.edges[j]=E;
 for(const j of [i,i+1])h.members[j]=A.members(h.parts[j],h.allowed[j],M);
 repair(h,i);
 return true;
}
function rawDelta(h,i,index,value){
 const f=h.s.factors[h.p.order[i]],[a,b]=coords(h.p,f,i,index,h.M);f.cells[index]=value;h.raw[i][a][b]=value!==null;A.prefixRepair(h,i+1);
}
function run(seed,n,width,rounds){
 const s=A.fixture(seed,n,width),h=open(s),raw=A.prefixOpen(s),form=h.M.work,rawForm=raw.M.work;let changes=0,controls=0,nonzero=0,zero=0,crossover=null,shadowCells=0,first=null;const samples=[];
 for(let t=0;t<rounds;t++){
  if(t%16===0){const i=(t*7+1)%n,f=h.s.factors[h.p.order[i]],index=(seed+13*t)%f.cells.length,value=f.cells[index]===null?"1":null,[a,b]=coords(h.p,f,i,index,meter());
   const old=h.parts[i],bad=clone(old);bad.id[a]=(bad.id[a]+1)%bad.groups.length;
   const beforeControl=h.M.work,snapshot=JSON.stringify({s:h.s,parts:h.parts,edges:h.edges});ok(!delta(h,i,index,value,[bad,isolate(h.parts[i+1],b,meter())]),"forged partition");ok(JSON.stringify({s:h.s,parts:h.parts,edges:h.edges})===snapshot,"atomic refusal");controls++;
   // Refusal control is not a production-route cost: reset to before valid update.
   h.M.work=beforeControl;
   ok(delta(h,i,index,value),"delta admit");rawDelta(raw,i,index,value);changes++;
   for(const j of [i-1,i,i+1].filter(j=>j>=0&&j<n)){const audit=meter(),fresh=A.qualifiedEdge(h.s,h.p,j,h.parts,audit);ok(eq(fresh,h.edges[j]),"full requalification shadow");shadowCells+=audit.work;}
  }else{
   const i=(t*5+2)%(n+1),N=h.p.sizes[i],allowed=t%13===0?[]:t%3===0?range(N):range(N).filter(x=>(x+t)%3!==0);
   h.allowed[i]=new Set(allowed);h.members[i]=A.members(h.parts[i],h.allowed[i],h.M);repair(h,i);raw.allowed[i]=new Set(allowed);A.prefixRepair(raw,i);
  }
  const c=result(h),d=A.prefixResult(raw),o=A.oracle(h.s,h.p,h.allowed);ok(c===d&&d===o,"count agreement");
  if(c)nonzero++;else zero++;
  if(crossover===null&&h.M.work<=raw.M.work)crossover=t+1;
  if(t===0||t===rounds-1||t%32===31)samples.push({t,count:String(c),quotient:h.M.work,raw:raw.M.work,classes:h.parts.reduce((v,p)=>v+p.groups.length,0)});
 }
 return {seed,n,width,rounds,form,rawForm,quotient:h.M.work,raw:raw.M.work,changes,controls,nonzero,zero,crossover,shadowCells,finalClasses:h.parts.reduce((v,p)=>v+p.groups.length,0),samples};
}
const rows=[run(441,5,3,96),run(883,12,4,192),run(1973,24,5,256)];
const totals={};for(const k of ["rounds","form","rawForm","quotient","raw","changes","controls","nonzero","zero","shadowCells"])totals[k]=rows.reduce((v,r)=>v+r[k],0);
return {version:"SGL-007",rows,totals};
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require("../adaptive-interpreter/src/relations.js"),require("./sgl006.js")),null,2));
