"use strict";
function campaign(inventory){
"use strict";
const ok=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i),mask=n=>(1n<<BigInt(n))-1n,vs=x=>{let a=[];while(x){let b=x&-x;a.push(b.toString(2).length-1);x^=b}return a};
const valid=s=>s&&Number.isInteger(s.n)&&s.n>=1&&s.n<=256&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=4&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
function meter(cap){return{work:0,tick(n=1){if(this.work+n>cap)throw Error("work");this.work+=n}}}
function arena(M,nodeCap=50000){
 let N=[{op:"0",scope:0n},{op:"1",scope:0n}],K=new Map();
 function add(k,q){M.tick();if(K.has(k))return K.get(k);if(N.length>=nodeCap)throw Error("nodes");let i=N.length;N.push(q);K.set(k,i);return i}
 function lit(l){return add("l"+l,{op:"lit",l,scope:bit(Math.abs(l)-1)})}
 function gate(op,ids){
  M.tick(ids.length+1);let a=[],ann=op==="and"?0:1,identity=1-ann;
  for(let i of ids){
   if(op==="xor"){if(i===0)continue}
   else{if(i===ann)return ann;if(i===identity)continue}
   if(N[i].op===op)a.push(...N[i].a);else a.push(i)
  }
  a.sort((x,y)=>x-y);let b=[];
  for(let i=0;i<a.length;){let j=i+1;while(j<a.length&&a[j]===a[i])j++;if(op!=="xor"||(j-i)%2)b.push(a[i]);i=j}
  if(op==="xor"){if(!b.length)return 0}
  else{
   const literals=new Set(b.filter(i=>N[i].op==="lit").map(i=>N[i].l));
   for(let l of literals){M.tick();if(literals.has(-l))return ann}
   const set=new Set(b),other=op==="and"?"or":"and";
   b=b.filter(i=>{if(N[i].op!==other)return true;M.tick(N[i].a.length);return !N[i].a.some(j=>set.has(j))});
   if(!b.length)return identity;
  }
  if(b.length===1)return b[0];
  return add(op+":"+b.join(","),{op,a:b,scope:b.reduce((m,i)=>m|N[i].scope,0n)})
 }
 function table(v,data){let len=2**v.length;M.tick(Math.ceil(len/64));if(data===0n)return 0;if(data===mask(len))return 1;let h=data.toString(16);return add("t:"+v.join(",")+":"+h,{op:"table",v:v.slice(),h,scope:v.reduce((m,i)=>m|bit(i),0n)})}
 function factors(ids){let a=[];for(let i of ids){M.tick();if(i===0)return [0];if(i===1)continue;if(N[i].op==="and")a.push(...N[i].a);else a.push(i)}return [...new Set(a)].sort((x,y)=>x-y)}
 function scalar(i,x,m=new Map()){
  M.tick();if(m.has(i))return m.get(i);let q=N[i],y;
  if(i<2)y=i;else if(q.op==="lit")y=Number(Boolean(x&bit(Math.abs(q.l)-1))===(q.l>0));
  else if(q.op==="table"){let k=0;for(let j=0;j<q.v.length;j++){M.tick();if(x&bit(q.v[j]))k+=2**j}let p=q.h.length-1-Math.floor(k/4);y=p<0?0:(parseInt(q.h[p],16)>>(k%4))&1}
  else if(q.op==="and")y=Number(q.a.every(j=>scalar(j,x,m)));
  else if(q.op==="or")y=Number(q.a.some(j=>scalar(j,x,m)));
  else{y=0;for(let j of q.a)y^=scalar(j,x,m)}
  m.set(i,y);return y;
 }
 const charge=n=>M.tick(Math.max(1,Math.ceil(n/64)));
 function stripes(len,b){let z=mask(b),span=2*b;while(span<len){charge(len);z|=z<<BigInt(span);span*=2}return z}
 function insert(data,k,j){let n=2**k,b=2**j;for(let s=n/2;s>=b;s/=2){charge(2*n);data=(data|(data<<BigInt(s)))&stripes(2*n,s)}charge(2*n);return data|(data<<BigInt(b))}
 function remove(data,k,j,b){let n=2**(k-1),w=2**j;charge(2*n);let x=(data>>BigInt(b*w))&stripes(2*n,w);for(let s=w;s<n;s*=2){charge(2*n);x=(x|(x>>BigInt(s)))&stripes(2*n,2*s)}return x&mask(n)}
 function cofactor(i,v,b,m=new Map()){
  M.tick();if(!(N[i].scope&bit(v)))return i;if(m.has(i))return m.get(i);let q=N[i],r;
  if(q.op==="lit")r=Number(b===(q.l>0?1:0));
  else if(q.op==="table"){let j=q.v.indexOf(v);r=table(q.v.filter(w=>w!==v),remove(BigInt("0x"+q.h),q.v.length,j,b))}
  else r=gate(q.op,q.a.map(j=>cofactor(j,v,b,m)));
  m.set(i,r);return r;
 }
 function vector(i,v,m=new Map()){
  M.tick();if(m.has(i))return m.get(i);let q=N[i],len=2**v.length,r;
  if(i<2)r=i?mask(len):0n;
  else if(q.op==="lit"){r=stripes(len,2**v.indexOf(Math.abs(q.l)-1));if(q.l>0)r^=mask(len)}
  else if(q.op==="table"){r=BigInt("0x"+q.h);let curr=q.v.slice();for(let j=0;j<v.length;j++)if(curr[j]!==v[j]){r=insert(r,curr.length,j);curr.splice(j,0,v[j])}}
  else{r=q.op==="and"?mask(len):0n;for(let j of q.a){let a=vector(j,v,m);charge(len);r=q.op==="and"?r&a:q.op==="or"?r|a:r^a}}
  m.set(i,r);return r
 }
 function anf(v,data){
  let n=2**v.length,a=Array.from({length:n},(_,i)=>Number((data>>BigInt(i))&1n));M.tick(n);
  for(let j=0;j<v.length;j++)for(let k=0;k<n;k++)if(k&(1<<j)){M.tick();a[k]^=a[k^(1<<j)]}
  let terms=[];for(let i=0;i<n;i++)if(a[i])terms.push(i);
  if(terms.length>8||terms.some(t=>vs(BigInt(t)).length>2))return null;
  return gate("xor",terms.map(t=>gate("and",v.flatMap((w,j)=>t&(1<<j)?[lit(w+1)]:[]))))
 }
 return {N,lit,gate,table,factors,scalar,cofactor,vector,anf,remove};
}
function source(A,s){return A.factors(s.clauses.map(c=>A.gate("or",c.map(A.lit))))}
function bucket(A,F,v){let inc=[],rest=[],scope=0n;for(let i of F)if(A.N[i].scope&bit(v)){inc.push(i);scope|=A.N[i].scope}else rest.push(i);return {inc,rest,scope}}
function choose(A,F,rem,M,policy){
 if(policy==="forward"||policy==="hybrid-forward"||policy==="guided")return rem[0];
 let best=null;for(let v of rem){let scope=0n,count=0;for(let i of F){M.tick();if(A.N[i].scope&bit(v)){scope|=A.N[i].scope;count++}}let score=vs(scope).length*10000+count;if(!best||score<best.score)best={v,score}}return best.v;
}

function tails(A,inc,v,M){
 let P=[],N=[];
 for(let i of inc){let q=A.N[i],ids=q.op==="lit"?[i]:q.op==="or"?q.a:null;if(!ids||ids.some(j=>A.N[j].op!=="lit"))return null;
 let a=ids.map(j=>A.N[j].l);M.tick(a.length+1);let p=a.includes(v+1);if(!p&&!a.includes(-v-1))return null;
 (p?P:N).push(a.filter(l=>Math.abs(l)!==v+1))
 }return {P,N}
}
function schema(A,inc,v,M,limit=24){
 let q=tails(A,inc,v,M);if(!q)return null;let {P,N}=q;
 if(!P.length||!N.length)return {out:1,mode:"pure",pairs:0,skipped:0};
 let key=c=>c.slice().sort((a,b)=>a-b).join(","),neg=new Set(N.map(key)),common=P.filter(p=>neg.has(key(p))),shared=new Set(common.map(key));
 let left=P.filter(p=>!shared.has(key(p))),right=N.filter(n=>!shared.has(key(n)));M.tick(P.length+N.length);
 if(left.length>right.length)[left,right]=[right,left];
 // Each right-side tail occupies one bit in a signed literal incidence index.
 let idx=new Map();for(let j=0;j<right.length;j++)for(let l of right[j]){M.tick();idx.set(l,(idx.get(l)||0n)|bit(j))}
 let all=(1n<<BigInt(right.length))-1n,live=[],skipped=0,cache=new Map();
 for(let p of left){let k=p.filter(l=>{M.tick();return idx.has(-l)}).sort((a,b)=>a-b).join(","),rest;
 if(cache.has(k))rest=cache.get(k);else{let cover=0n;for(let l of p){M.tick();cover|=idx.get(-l)||0n}rest=all&~cover;cache.set(k,rest)}
 skipped+=right.length-vs(rest).length;
 for(let j of vs(rest)){M.tick();live.push([p,right[j]]);if(live.length>limit)return null}
 }
 let out=A.gate("and",[...common.map(c=>A.gate("or",c.map(A.lit))),...live.map(([p,n])=>A.gate("or",[...p,...n].map(A.lit)))]);
 return {out,mode:"schema",pairs:live.length,skipped,groups:cache.size,consensus:common.length}
}
function incidenceChoice(A,F,rem,M){
 for(let i of F){M.tick();if(A.N[i].op==="lit")return Math.abs(A.N[i].l)-1}
 let counts=new Map();
 for(let i of F){let q=A.N[i],ids=q.op==="lit"?[i]:q.op==="or"?q.a:null;
 if(ids&&ids.every(j=>A.N[j].op==="lit")){for(let j of ids){M.tick();let l=A.N[j].l,v=Math.abs(l)-1,a=counts.get(v)||[0,0,0,0n];a[l>0?0:1]++;a[3]|=q.scope;counts.set(v,a)}}
 else for(let v of vs(q.scope)){M.tick();let a=counts.get(v)||[0,0,0,0n];a[2]++;a[3]|=q.scope;counts.set(v,a)}
 }
 let best=null;for(let v of rem){M.tick();let [p,n,c,scope]=counts.get(v)||[0,0,0,0n];let score=c===0?(p*n)*16+p+n:1000+vs(scope).length*16+c+p+n;if(!best||score<best.score)best={v,score}}return best.v
}


 // The meta-language is itself a Boolean circuit over three formal arguments.
 // Synthesize a minimum tree-size expression from the finite truth algebra.
 function synthesize(M){
  let known=new Map(),layers=[[],[]];
  function put(t,e,c){M.tick();if(known.has(t))return;let q={t,e,c};known.set(t,q);layers[c].push(q)}
  for(let i=0;i<3;i++){let t=0;for(let x=0;x<8;x++)if(x&(1<<i))t|=1<<x;put(t,i,1)}
  put(0,"0",1);put(255,"1",1);
  for(let c=2;c<=9;c++){layers[c]=[];
   for(let a=1;a<c-1;a++){let b=c-1-a;if(a>b)continue;for(let l of layers[a])for(let r of layers[b])for(let op of ["and","or","xor"]){M.tick();let t=op==="and"?l.t&r.t:op==="or"?l.t|r.t:l.t^r.t;put(t,[op,l.e,r.e],c)}}
  }
  return known
 }
 function formalEval(e,x){if(Number.isInteger(e))return (x>>e)&1;if(e==="0"||e==="1")return Number(e);let a=formalEval(e[1],x),b=formalEval(e[2],x);return e[0]==="and"?a&b:e[0]==="or"?a|b:a^b}
 function shapeSize(e){return Array.isArray(e)?1+shapeSize(e[1])+shapeSize(e[2]):1}
 function truth(e){let t=0;for(let x=0;x<8;x++)t|=formalEval(e,x)<<x;return t}
 function applyFormal(A,e,args){if(Number.isInteger(e))return args[e];if(e==="0"||e==="1")return Number(e);return A.gate(e[0],[applyFormal(A,e[1],args),applyFormal(A,e[2],args)])}
 function qualifyRules(){
  let M=meter(1000000),D=synthesize(M),rules=[];
  for(let op of ["or","and"]){let dual=op==="or"?"and":"or",lhs=[op,[dual,0,1],[dual,0,2]],best=D.get(truth(lhs));ok(best&&best.c<shapeSize(lhs),"missing factoring");
   rules.push({op,dual,lhs,rhs:best.e,from:shapeSize(lhs),to:best.c})
  }
  // Synthesize alternatives for a bounded family of deeper contexts.
  // Candidate shapes are generated, not supplied with their answer.
  let contexts=[];
  for(let op of ["and","or","xor"])for(let inner of ["and","or","xor"])for(let tail of ["and","or","xor"]){
   let lhs=[op,[inner,0,1],[tail,0,2]],best=D.get(truth(lhs));M.tick();
   if(best&&best.c<shapeSize(lhs))contexts.push({lhs,rhs:best.e,from:shapeSize(lhs),to:best.c})
  }
  let mux=["or",["and",0,1],["and",["xor","1",0],2]],best=D.get(truth(mux));ok(best&&best.c<shapeSize(mux),"mux synthesis");
  contexts.push({lhs:mux,rhs:best.e,from:shapeSize(mux),to:best.c});
  return {rules,contexts,formation:M.work,functions:D.size}
 }
 const library=qualifyRules();
 function miter(lhs,rhs){
  let n=3,C=[];
  function emit(e){if(Number.isInteger(e))return e+1;let z=++n;if(typeof e==="string"){C.push([e==="1"?z:-z]);return z}let a=emit(e[1]),b=emit(e[2]);for(let x=0;x<8;x++){let A=x&1,B=(x>>1)&1,Z=(x>>2)&1,t=e[0]==="and"?A&B:e[0]==="or"?A|B:A^B;if(Z!==t)C.push([A?-a:a,B?-b:b,Z?-z:z])}return z}
  let a=emit(lhs),b=emit(rhs);C.push([a,b],[-a,-b]);return {n,clauses:C}
 }
 // Extract a common set from two cofactor outputs. No semantic equality
 // is assumed between different DAG identities. The synthesized rule is
 // instantiated on whole subcircuits, not on source-variable truth samples.
 function factor(A,l,h,M){
  if(l===h)return {out:l,changed:false};
  let L=A.N[l].op==="and"?A.N[l].a:[l],H=A.N[h].op==="and"?A.N[h].a:[h],set=new Set(H),C=[],R=[];
  for(let i of L){M.tick();(set.has(i)?C:R).push(i)}
  if(!C.length)return {out:A.gate("or",[l,h]),changed:false};
  let common=new Set(C),S=H.filter(i=>{M.tick();return !common.has(i)}),rule=library.rules.find(r=>r.op==="or");
  return {out:applyFormal(A,rule.rhs,[A.gate("and",C),A.gate("and",R),A.gate("and",S)]),changed:true};
 }

const holds=(s,x)=>s.clauses.every(c=>c.some(l=>Boolean(x&bit(Math.abs(l)-1))===(l>0)));
function run(s,policy,cap=300000,width=14){
 ok(valid(s)&&["forward","circuit","hybrid","hybrid-forward","guided","schema","schema-forward","recursive","recursive-forward","memo"].includes(policy),"source");let M=meter(cap),A=arena(M),stages=[],hist=[],stats={circuit:0,table:0,anf:0,peakFactors:0,maxWidth:0,tableCells:0,translationTrials:0,translationAccepted:0,schema:0,pure:0,unit:0,pairs:0,skipped:0,groups:0,consensus:0,factor:0,memo:0};
 try{
 let F=source(A,s),rem=Array.from({length:s.n},(_,i)=>i);
 while(F.length&&F[0]!==0&&rem.length){
 stats.peakFactors=Math.max(stats.peakFactors,F.length);
 let v=policy==="schema"||policy==="recursive"?incidenceChoice(A,F,rem,M):["schema-forward","recursive-forward","memo"].includes(policy)?rem[0]:choose(A,F,rem,M,policy),{inc,rest,scope}=bucket(A,F,v);M.tick(F.length);rem=rem.filter(w=>w!==v);if(!inc.length)continue;
 let V=vs(scope),W=V.filter(w=>w!==v),out,mode;stats.maxWidth=Math.max(stats.maxWidth,V.length);
 let unit=(policy.startsWith("schema")||policy.startsWith("recursive"))?inc.find(i=>A.N[i].op==="lit"):undefined;
 let sr=unit===undefined&&(policy.startsWith("schema")||policy.startsWith("recursive"))?schema(A,inc,v,M):null;
 if(unit!==undefined){let b=Number(A.N[unit].l>0),m=new Map();out=A.gate("and",inc.map(i=>A.cofactor(i,v,b,m)));mode="unit"}
 else if(sr){out=sr.out;mode=sr.mode;stats.pairs+=sr.pairs;stats.skipped+=sr.skipped;stats.groups+=sr.groups??0;stats.consensus+=sr.consensus??0}
 else if(policy.startsWith("hybrid")&&V.length<=width&&V.length>=3){
 let data=A.vector(A.gate("and",inc),V),j=V.indexOf(v),p=A.remove(data,V.length,j,0)|A.remove(data,V.length,j,1);let a=W.length<=6?A.anf(W,p):null;
 if(a!==null){out=a;mode="anf"}else{out=A.table(W,p);mode="table"}stats.tableCells+=2**V.length;
 }else{
 let use=policy.startsWith("recursive")||policy==="memo",m0=new Map(),m1=new Map();
 let l=A.gate("and",inc.map(i=>A.cofactor(i,v,0,use?m0:undefined))),h=A.gate("and",inc.map(i=>A.cofactor(i,v,1,use?m1:undefined)));
 if(policy.startsWith("recursive")){let r=factor(A,l,h,M);out=r.out;mode=r.changed?"factor":"circuit"}else{out=A.gate("or",[l,h]);mode="circuit"}
 if(use)stats.memo++;
 }
 if(policy==="guided"&&V.length<=8&&W.length>=2&&out>=2){
 function size(root){let seen=new Set(),todo=[root],cost=0;while(todo.length){let i=todo.pop();M.tick();if(seen.has(i))continue;seen.add(i);let q=A.N[i];cost+=1+(q.a?.length??0)+(q.op==="table"?Math.ceil(2**q.v.length/64):0);if(q.a)todo.push(...q.a)}return cost}
 let before=size(out);
 if(before>=16){
  stats.translationTrials++;
  let data=A.vector(out,W),a=W.length<=6?A.anf(W,data):null;
  let candidate=a===null?A.table(W,data):a,form=a===null?"table":"anf";
  if(size(candidate)*3<before){out=candidate;mode=form;stats.translationAccepted++;stats.tableCells+=2**W.length}
 }
 }
 stats[mode]++;hist.push({v,inc});stages.push({v,mode,out});F=A.factors([...rest,out]);
 }
 ok(!F.length||F[0]===0,"unfinished");let x=0n;
 if(!F.length){for(let {v,inc} of hist.reverse()){let m=new Map();if(!inc.every(i=>A.scalar(i,x,m))){x|=bit(v);m=new Map();ok(inc.every(i=>A.scalar(i,x,m)),"witness")}}ok(holds(s,x),"source witness")}
 return {status:F.length?"UNSAT":"SAT",witness:F.length?null:String(x),stages,nodes:A.N,stats:{...stats,work:M.work,nodes:A.N.length}};
 }catch(e){if(["work","nodes"].includes(e.message)||e instanceof RangeError)return {status:"UNKNOWN",reason:e instanceof RangeError?"stack":e.message,stats:{...stats,work:M.work,nodes:A.N.length},completed:stages.length};throw e}
}
function verify(s,c,cap=12000000,width=14){
 let M=meter(cap),A=arena(M,120000);
 try{
 if(!valid(s)||!["SAT","UNSAT"].includes(c?.status)||!Array.isArray(c.stages)||c.stages.length>s.n||!Array.isArray(c.nodes)||c.nodes.length>50000)return {ok:false,work:M.work};
 let imported=new Map([[0,0],[1,1]]);
 function load(i){M.tick();if(!Number.isInteger(i)||i<0||i>=c.nodes.length)throw Error("node");if(imported.has(i))return imported.get(i);let q=c.nodes[i],r;
 if(q.op==="lit"){if(!Number.isInteger(q.l)||!q.l||Math.abs(q.l)>s.n)throw Error("lit");r=A.lit(q.l)}
 else if(q.op==="table"){if(!Array.isArray(q.v)||q.v.length>width||q.v.some((v,j)=>!Number.isInteger(v)||v<0||v>=s.n||j&&v<=q.v[j-1])||typeof q.h!=="string"||! /^[1-9a-f][0-9a-f]*$/.test(q.h)||q.h.length>Math.ceil(2**q.v.length/4))throw Error("table");let d=BigInt("0x"+q.h);if(d>mask(2**q.v.length))throw Error("table");r=A.table(q.v,d)}
 else if(["and","or","xor"].includes(q.op)){if(!Array.isArray(q.a)||q.a.length<2||q.a.some(j=>!Number.isInteger(j)||j<0||j>=i))throw Error("gate");r=A.gate(q.op,q.a.map(load))}
 else throw Error("op");imported.set(i,r);return r;
 }
 let F=source(A,s),seen=new Set();
 function circuit(inc,v,split=false){
 let S=new Set(),todo=inc.slice();while(todo.length){let i=todo.pop();M.tick();if(S.has(i)||!(A.N[i].scope&bit(v)))continue;S.add(i);if(A.N[i].a)todo.push(...A.N[i].a)}
 let maps=[new Map(),new Map()];for(let i of [...S].sort((a,b)=>a-b)){let q=A.N[i];for(let b=0;b<2;b++){let r;
 if(q.op==="lit")r=Number((q.l>0)===Boolean(b));
 else if(q.op==="table"){let W=q.v.filter(w=>w!==v),d=0n;for(let t=0;t<2**W.length;t++){let x=b?bit(v):0n;for(let j=0;j<W.length;j++){M.tick();if(t&(1<<j))x|=bit(W[j])}if(A.scalar(i,x))d|=bit(t)}r=A.table(W,d)}
 else r=A.gate(q.op,q.a.map(j=>maps[b].get(j)??j));maps[b].set(i,r);
 }}let ends=maps.map(m=>A.gate("and",inc.map(i=>m.get(i)??i)));return split?ends:A.gate("or",ends);
 }
 for(let st of c.stages){
 if(!F.length||F[0]===0||!Number.isInteger(st.v)||st.v<0||st.v>=s.n||seen.has(st.v))return {ok:false,work:M.work};let v=st.v;seen.add(v);let {inc,rest,scope}=bucket(A,F,v);M.tick(F.length);if(!inc.length)return {ok:false,work:M.work};
 let out=load(st.out);if(A.N[out].scope&~(scope&~bit(v)))return {ok:false,work:M.work};
 if(st.mode==="factor"){
 let [l,h]=circuit(inc,v,true),L=A.N[l].op==="and"?A.N[l].a:[l],H=A.N[h].op==="and"?A.N[h].a:[h];let C=L.filter(i=>{M.tick();return H.includes(i)}),S=new Set(C);if(!C.length)return {ok:false,work:M.work};
 let expected=A.gate("and",[...C,A.gate("or",[A.gate("and",L.filter(i=>!S.has(i))),A.gate("and",H.filter(i=>!S.has(i)))])]);
 if(expected!==out)return {ok:false,work:M.work};
 }else if(st.mode==="unit"){
 if(!inc.some(i=>A.N[i].op==="lit")||circuit(inc,v)!==out)return {ok:false,work:M.work}
 }else if(st.mode==="schema"||st.mode==="pure"){
 let q=tails(A,inc,v,M);if(!q)return {ok:false,work:M.work};
 if(st.mode==="pure"&&(q.P.length&&q.N.length))return {ok:false,work:M.work};
 let ids=[],left=[],right=[];
 function sameTail(a,b){M.tick(a.length+1);return a.length===b.length&&a.every(l=>b.includes(l))}
 // Distinct proof method for shared-tail extraction: compare canonical
 // sorted tails using a merge scan, then reconstruct the shared obligations.
 let A1=q.P.map(c=>({c,k:JSON.stringify(c.slice().sort((a,b)=>a-b))})).sort((a,b)=>a.k<b.k?-1:a.k>b.k?1:0);
 let A2=q.N.map(c=>({c,k:JSON.stringify(c.slice().sort((a,b)=>a-b))})).sort((a,b)=>a.k<b.k?-1:a.k>b.k?1:0);
 let i=0,j=0;
 while(i<A1.length||j<A2.length){M.tick();
 if(j===A2.length||i<A1.length&&A1[i].k<A2[j].k)left.push(A1[i++].c);
 else if(i===A1.length||A2[j].k<A1[i].k)right.push(A2[j++].c);
 else{if(!sameTail(A1[i].c,A2[j].c))return {ok:false,work:M.work};ids.push(A.gate("or",A1[i].c.map(A.lit)));i++;j++}}
 
 // Independent grouped checker: postings as arrays, not producer bit masks.
 // Group by the exact relevant signed literals; once per group compute
 // uncovered right indices by set union and full coverage scan.
 let post=new Map();for(let j=0;j<right.length;j++)for(let l of right[j]){M.tick();if(!post.has(l))post.set(l,[]);post.get(l).push(j)}
 let groups=new Map();for(let p of left){let k=p.filter(l=>{M.tick();return post.has(-l)}).sort((a,b)=>a-b).join(",");if(!groups.has(k))groups.set(k,[]);groups.get(k).push(p)}
 for(let g of groups.values()){let covered=new Set();for(let l of g[0])for(let j of post.get(-l)||[]){M.tick();covered.add(j)}
 let misses=[];for(let j=0;j<right.length;j++){M.tick();if(!covered.has(j))misses.push(j)}
 for(let p of g)for(let j of misses){M.tick(p.length+right[j].length+1);ids.push(A.gate("or",[...p,...right[j]].map(A.lit)))}
 }
 if(A.gate("and",ids)!==out)return {ok:false,work:M.work}
 }else if(st.mode==="circuit"){if(circuit(inc,v)!==out)return {ok:false,work:M.work}}
 else if(["table","anf"].includes(st.mode)){
 let W=vs(scope&~bit(v));if(W.length+1>width)return {ok:false,work:M.work};
 for(let t=0;t<2**W.length;t++){let x=0n;for(let j=0;j<W.length;j++){M.tick();if(t&(1<<j))x|=bit(W[j])}let m=new Map(),lo=inc.every(i=>A.scalar(i,x,m));m=new Map();let hi=inc.every(i=>A.scalar(i,x|bit(v),m));if(A.scalar(out,x)!==Number(lo||hi))return {ok:false,work:M.work}}
 }else return {ok:false,work:M.work};F=A.factors([...rest,out]);
 }
 if(c.status==="UNSAT")return {ok:F.length===1&&F[0]===0&&c.witness===null,work:M.work};
 if(F.length||typeof c.witness!=="string"||!/^(0|[1-9][0-9]*)$/.test(c.witness)||c.witness.length>bit(s.n).toString().length)return {ok:false,work:M.work};
 let x=BigInt(c.witness);M.tick(s.clauses.reduce((a,c)=>a+c.length+1,0));return {ok:x<bit(s.n)&&holds(s,x),work:M.work}
 }catch{return {ok:false,work:M.work}}
}
function brute(s){for(let x=0n;x<bit(s.n);x++)if(holds(s,x))return "SAT";return "UNSAT"}
let seed=0x1243abn;function rand(n){seed^=seed<<13n;seed^=seed>>17n;seed^=seed<<5n;seed&=0xffffffffn;return Number(seed%BigInt(n))}
function gen(n,m){return {n,clauses:Array.from({length:m},()=>{let v=[];while(v.length<3){let i=1+rand(n);if(!v.includes(i))v.push(i)}return v.map(i=>rand(2)?i:-i)})}}

function summary(s,p,cap=300000){let c=run(s,p,cap),v=c.status==="UNKNOWN"?{ok:false,work:0}:verify(s,c);if(c.status!=="UNKNOWN")ok(v.ok,"check "+p+" "+JSON.stringify(v));return {status:c.status,reason:c.reason??null,...c.stats,checker:v.work,completed:c.completed??c.stages.length}}

let meta=[];
for(let r of library.rules){
 let s=miter(r.lhs,r.rhs),c=run(s,"schema");ok(c.status==="UNSAT"&&verify(s,c).ok,"self qualification");
 let wrong=miter(r.lhs,0),w=run(wrong,"schema");ok(w.status==="SAT"&&verify(wrong,w).ok,"false law");
 meta.push({...r,qualification:{producer:c.stats.work,checker:verify(s,c).work,n:s.n,clauses:s.clauses.length},falseCandidate:{witness:w.witness,producer:w.stats.work,checker:verify(wrong,w).work}});
}
let contextAudit=[];
for(let r of library.contexts){
 let s=miter(r.lhs,r.rhs),c=run(s,"schema"),v=verify(s,c);ok(c.status==="UNSAT"&&v.ok,"context qualification");
 // Flip the candidate result, making the miter satisfiable on every formal input.
 let wrong=miter(r.lhs,["xor","1",r.rhs]),w=run(wrong,"schema"),z=verify(wrong,w);ok(w.status==="SAT"&&z.ok,"context negative");
 contextAudit.push({...r,positive:{producer:c.stats.work,checker:v.work},negative:{producer:w.stats.work,checker:z.work,witness:w.witness}});
}
let small=0,tamper=0,unknown=0,unsat=0;
for(let i=0;i<240;i++){let n=3+rand(6),s=gen(n,3+rand(28)),truth=brute(s);if(truth==="UNSAT")unsat++;for(let p of ["recursive","recursive-forward","memo"]){let c=run(s,p);if(c.status==="UNKNOWN"){unknown++;continue}ok(c.status===truth&&verify(s,c).ok,"small "+JSON.stringify({s,p,status:c.status,truth,verify:verify(s,c)}));small++;if(c.stages.length){let st=c.stages[0],bad={...c,stages:[{...st,out:st.out===0?1:0},...c.stages.slice(1)]};ok(!verify(s,bad).ok,"tamper");tamper++}}}
let dense=[];for(let i=0;i<12;i++){let s=gen(18,78),truth=brute(s),row={i,truth};for(let p of ["schema","recursive","recursive-forward","memo"]) {let q=summary(s,p);if(q.status!=="UNKNOWN")ok(q.status===truth,"dense");row[p]=q}dense.push(row)}
let heldout=[];for(let i=0;i<16;i++){let s=gen(12+i%3,48+4*(i%4)),truth=brute(s),row={i,truth};for(let p of ["schema","recursive","recursive-forward","memo"]){let q=summary(s,p);if(q.status!=="UNKNOWN")ok(q.status===truth,"heldout");row[p]=q}heldout.push(row)}
let large=[];for(let n of [24,32,40])for(let i=0;i<4;i++){let s=gen(n,Math.floor(4.3*n)),row={n,i};for(let p of ["schema","recursive","recursive-forward","memo"])row[p]=summary(s,p);let d=Object.values(row).filter(q=>q?.status&&q.status!=="UNKNOWN");ok(d.every(q=>q.status===d[0].status),"large");large.push(row)}
// Controlled arbitrary subcircuits in place of the three formal arguments.
let lift=0,work=0;
for(let i=0;i<160;i++){
 let M=meter(1000000),A=arena(M),args=[];
 for(let j=0;j<3;j++){let a=A.lit(1+rand(6)),b=A.lit((rand(2)?1:-1)*(1+rand(6))),c=A.lit(1+rand(6));args.push(A.gate(rand(2)?"and":"or",[a,A.gate("xor",[b,c])]))}
 for(let r of [...library.rules,...library.contexts]){let l=applyFormal(A,r.lhs,args),h=applyFormal(A,r.rhs,args);for(let x=0n;x<64n;x++){ok(A.scalar(l,x)===A.scalar(h,x),"lift");lift++}}work+=M.work
}
ok(run({n:2,clauses:[[1,2]]},"recursive",0).status==="UNKNOWN","budget");
return {library,meta,contextAudit,small,tamper,unknown,unsat,dense,heldout,large,lift,liftWork:work,budgetRefused:true};
}
console.log(JSON.stringify(campaign(),null,2));
