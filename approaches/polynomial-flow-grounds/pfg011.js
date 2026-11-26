"use strict";
function campaign(inventory){
"use strict";
const ok=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i),mask=n=>(1n<<BigInt(n))-1n,vs=x=>{let a=[];while(x){let b=x&-x;a.push(b.toString(2).length-1);x^=b}return a};
const valid=s=>s&&Number.isInteger(s.n)&&s.n>=1&&s.n<=256&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=16&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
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


 // Demand-directed search on the original source. Each leaf is justified
 // by a falsified original clause; each internal split covers both choices.
 // This conventional DPLL baseline is deliberately independent of projection.
 function direct(s,cap=300000){
 let M=meter(cap),nodes=0,prop=0;
 try{
 function rec(k,x){
 M.tick();nodes++;
 let counts=new Map(),forced=null,all=true;
 for(let i=0;i<s.clauses.length;i++){let c=s.clauses[i],un=[],sat=false;M.tick();
 for(let l of c){M.tick();let b=bit(Math.abs(l)-1);if(!(k&b))un.push(l);else if(Boolean(x&b)===(l>0)){sat=true;break}}
 if(sat)continue;all=false;if(!un.length)return {proof:{leaf:i}};
 if(un.length===1){forced=un[0];break}
 for(let l of un){M.tick();let v=Math.abs(l)-1;counts.set(v,(counts.get(v)||0)+1)}
 }
 if(all)return {x};
 if(forced!==null){let v=Math.abs(forced)-1,b=bit(v),r=rec(k|b,forced>0?x|b:x);prop++;if(r.x!==undefined)return r;return {proof:{unit:forced,child:r.proof}}}
 let v=-1,best=-1;for(let [w,c] of counts){M.tick();if(c>best){v=w;best=c}}ok(v>=0,"branch");
 let b=bit(v),l=rec(k|b,x);if(l.x!==undefined)return l;let h=rec(k|b,x|b);if(h.x!==undefined)return h;
 return {proof:{v,lo:l.proof,hi:h.proof}}
 }
 let r=rec(0n,0n);return {status:r.x===undefined?"UNSAT":"SAT",witness:r.x===undefined?null:String(r.x),proof:r.proof??null,stats:{work:M.work,nodes,prop}}
 }catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"work",stats:{work:M.work,nodes,prop}};throw e}
 }
 function verifyDirect(s,c,cap=12000000){
 let M=meter(cap);try{
 if(!valid(s)||!["SAT","UNSAT"].includes(c?.status))return {ok:false,work:M.work};
 if(c.status==="SAT"){if(typeof c.witness!=="string"||! /^(0|[1-9][0-9]*)$/.test(c.witness)||c.witness.length>bit(s.n).toString().length)return {ok:false,work:M.work};let x=BigInt(c.witness);M.tick(s.clauses.reduce((n,c)=>n+c.length+1,0));return {ok:x<bit(s.n)&&holds(s,x),work:M.work}}
 function visit(p,a){
 M.tick();if(!p||typeof p!=="object")return false;
 if(Number.isInteger(p.leaf)){let c=s.clauses[p.leaf];if(!c)return false;M.tick(c.length+1);return c.every(l=>a.has(Math.abs(l)-1)&&a.get(Math.abs(l)-1)!==(l>0))}
 if(Number.isInteger(p.unit)){let l=p.unit,v=Math.abs(l)-1;if(!l||v>=s.n||a.has(v))return false;let forced=false;
 for(let c of s.clauses){M.tick(c.length+1);if(c.includes(l)&&c.every(q=>q===l||a.has(Math.abs(q)-1)&&a.get(Math.abs(q)-1)!==(q>0))){forced=true;break}}
 if(!forced)return false;a.set(v,l>0);let r=visit(p.child,a);a.delete(v);return r}
 let v=p.v;if(!Number.isInteger(v)||v<0||v>=s.n||a.has(v))return false;a.set(v,false);let l=visit(p.lo,a);a.set(v,true);let h=visit(p.hi,a);a.delete(v);return l&&h
 }
 return {ok:c.witness===null&&visit(c.proof,new Map()),work:M.work}
 }catch{return {ok:false,work:M.work}}
 }
 // Three-valued observer, conservative under arbitrary partial assignments.
 function observe(A,F,k,x,M){
 let memo=new Map();
 function read(i){M.tick();if(memo.has(i))return memo.get(i);let q=A.N[i],r;
 if(i<2)r=i;else if(q.op==="lit"){let b=bit(Math.abs(q.l)-1);r=k&b?Number(Boolean(x&b)===(q.l>0)):2}
 else if(q.op==="table"){r=(q.scope&~k)?2:A.scalar(i,x)}
 else if(q.op==="xor"){r=0;for(let j of q.a){let z=read(j);if(z===2){r=2;break}r^=z}}
 else {let ann=q.op==="and"?0:1;r=1-ann;for(let j of q.a){let z=read(j);if(z===ann){r=ann;break}if(z===2)r=2}}
 memo.set(i,r);return r
 }
 let r=1;for(let i of F){let z=read(i);if(z===0)return 0;if(z===2)r=2}return r
 }
 function demand(A,F,M){
 let scope=F.reduce((m,i)=>m|A.N[i].scope,0n),order=vs(scope),counts=new Map();
 // Score live literal occurrences once, not all projected assignments.
 let seen=new Set(),todo=F.slice();while(todo.length){let i=todo.pop();M.tick();if(seen.has(i))continue;seen.add(i);let q=A.N[i];if(q.op==="lit"){let v=Math.abs(q.l)-1;counts.set(v,(counts.get(v)||0)+1)}if(q.a)todo.push(...q.a)}
 order.sort((a,b)=>(counts.get(b)||0)-(counts.get(a)||0)||a-b);
 let visits=0;
 function rec(k,x){M.tick();visits++;let r=observe(A,F,k,x,M);if(r===0)return {proof:{leaf:true}};if(r===1)return {x};
 let v=order.find(v=>!(k&bit(v)));ok(v!==undefined,"unknown full");let b=bit(v),l=rec(k|b,x);if(l.x!==undefined)return l;let h=rec(k|b,x|b);if(h.x!==undefined)return h;return {proof:{v,lo:l.proof,hi:h.proof}}
 }
 let r=rec(0n,0n);return {...r,visits}
 }
 function checkDemand(A,F,p,M){
 // Independently evaluate interval sets {0},{1},{0,1}, rather than the
 // producer's scalar Kleene recursion. Each leaf must exclude 1.
 function visit(q,k,x){
 M.tick();if(!q||typeof q!=="object")return false;
 if(q.leaf===true){
 let memo=new Map();
 function val(i){M.tick();if(memo.has(i))return memo.get(i);let a=A.N[i],z;
 if(i<2)z=1<<i;else if(a.op==="lit"){let b=bit(Math.abs(a.l)-1);z=k&b?1<<Number(Boolean(x&b)===(a.l>0)):3}
 else if(a.op==="table")z=a.scope&~k?3:1<<A.scalar(i,x);
 else{z=a.op==="and"?2:1;for(let j of a.a){let t=val(j),r=0;for(let u=0;u<2;u++)for(let v=0;v<2;v++)if((z&(1<<u))&&(t&(1<<v)))r|=1<<(a.op==="and"?u&v:a.op==="or"?u|v:u^v);z=r}}
 memo.set(i,z);return z
 }
 return F.some(i=>val(i)===1)
 }
 let v=q.v;if(!Number.isInteger(v)||v<0||v>=256||k&bit(v)||!F.some(i=>A.N[i].scope&bit(v)))return false;let b=bit(v);return visit(q.lo,k|b,x)&&visit(q.hi,k|b,x|b)
 }
 return visit(p,0n,0n)
 }


 // Discover positive demand clauses and negative pairwise resource
 // conflicts. A Hall obstruction is a sufficient UNSAT condition, not
 // a full translation of arbitrary CNF to matching.
 function hall(s,cap=300000){
 let M=meter(cap),stats={demands:0,resources:0,derived:0,matching:0};
 try{
 let neg=new Map(),occ=new Map(),candidates=[],skip=new Set();
 for(let i=0;i<s.clauses.length;i++){
 let c=s.clauses[i];M.tick(c.length+1);
 if(c.length===2&&c[0]<0&&c[1]<0&&c[0]!==c[1]){let a=-c[0],b=-c[1];neg.set(Math.min(a,b)+":"+Math.max(a,b),i)}
 for(let l of c){let q=occ.get(Math.abs(l))||[];q.push({l,i});occ.set(Math.abs(l),q)}
 }
 // One positive resolvent can expose an encoded long disjunction.
 for(let [v,a] of occ){M.tick(a.length+1);if(a.length!==2||a[0].i===a[1].i||a[0].l!==-a[1].l)continue;
 let p=s.clauses[a[0].i].filter(l=>Math.abs(l)!==v),q=s.clauses[a[1].i].filter(l=>Math.abs(l)!==v);
 M.tick(p.length+q.length);if(!p.length||!q.length||[...p,...q].some(l=>l<=0))continue;
 let V=[...new Set([...p,...q])].sort((a,b)=>a-b);if(V.length<2)continue;
 candidates.push({V,origin:{resolve:[a[0].i,a[1].i],pivot:v}});skip.add(a[0].i);skip.add(a[1].i);stats.derived++;
 }
 for(let i=0;i<s.clauses.length;i++){let c=s.clauses[i];M.tick(c.length+1);if(c.length&&c.every(l=>l>0)&&!skip.has(i))candidates.push({V:[...new Set(c)].sort((a,b)=>a-b),origin:{clause:i}})}
 candidates.sort((a,b)=>a.V.length-b.V.length);
 let demands=[],used=new Set();for(let d of candidates){M.tick(d.V.length+1);if(d.V.some(v=>used.has(v)))continue;demands.push(d);d.V.forEach(v=>used.add(v))}
 stats.demands=demands.length;
 if(demands.length<2||neg.size===0)return {status:"UNKNOWN",reason:"shape",stats:{...stats,work:M.work}};
 // Connected components of conflict graph, greedily partition into
 // certified cliques if a component is not complete.
 let adj=new Map([...used].map(v=>[v,new Set()]));for(let k of neg.keys()){M.tick();let [a,b]=k.split(":").map(Number);if(used.has(a)&&used.has(b)){adj.get(a).add(b);adj.get(b).add(a)}}
 let seen=new Set(),resources=[];
 for(let a of used){M.tick();if(seen.has(a))continue;let todo=[a],V=[];seen.add(a);
 for(let i=0;i<todo.length;i++){let v=todo[i];V.push(v);M.tick();for(let b of adj.get(v)){M.tick();if(!seen.has(b)){seen.add(b);todo.push(b)}}}
 let cliques=[];for(let v of V){let found=false;for(let C of cliques){M.tick(C.length+1);if(C.every(w=>adj.get(v).has(w))){C.push(v);found=true;break}}if(!found)cliques.push([v])}
 resources.push(...cliques)
 }
 stats.resources=resources.length;
 let owner=new Map();resources.forEach((C,i)=>C.forEach(v=>owner.set(v,i)));
 let edges=demands.map(d=>[...new Set(d.V.map(v=>owner.get(v)))]);
 let right=new Map(),left=new Map();
 function augment(i,S){M.tick();for(let j of edges[i]){M.tick();if(S.has(j))continue;S.add(j);if(!right.has(j)||augment(right.get(j),S)){right.set(j,i);left.set(i,j);return true}}return false}
 for(let i=0;i<demands.length;i++)augment(i,new Set());
 stats.matching=left.size;
 if(left.size===demands.length)return {status:"UNKNOWN",reason:"no-obstruction",stats:{...stats,work:M.work}};
 let L=new Set(),R=new Set(),todo=[];for(let i=0;i<demands.length;i++)if(!left.has(i)){L.add(i);todo.push(i)}
 for(let k=0;k<todo.length;k++){let i=todo[k];M.tick();for(let j of edges[i]){M.tick();if(R.has(j))continue;R.add(j);let h=right.get(j);if(h!==undefined&&!L.has(h)){L.add(h);todo.push(h)}}}
 ok(L.size>R.size,"Hall gap");
 let cert={demands:[...L].map(i=>demands[i]),resources:[...R].map(j=>resources[j].filter(v=>[...L].some(i=>demands[i].V.includes(v))))};
 return {status:"UNSAT",witness:null,cert,stats:{...stats,work:M.work}}
 }catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"work",stats:{...stats,work:M.work}};throw e}
 }
 function verifyHall(s,c,cap=12000000){
 let M=meter(cap);try{
 if(!valid(s)||c?.status!=="UNSAT"||c.witness!==null||!Array.isArray(c.cert?.demands)||!Array.isArray(c.cert?.resources))return {ok:false,work:M.work};
 let D=c.cert.demands,R=c.cert.resources,used=new Set(),covered=new Set();
 if(D.length<=R.length||D.length>s.n||R.length>s.n)return {ok:false,work:M.work};
 for(let d of D){if(!Array.isArray(d.V)||!d.V.length||d.V.some(v=>!Number.isInteger(v)||v<1||v>s.n))return {ok:false,work:M.work};
 let C;
 if(Number.isInteger(d.origin?.clause)){C=s.clauses[d.origin.clause];if(!C)return {ok:false,work:M.work}}
 else {let a=d.origin?.resolve,v=d.origin?.pivot;if(!Array.isArray(a)||a.length!==2||a[0]===a[1]||!a.every(Number.isInteger)||!Number.isInteger(v)||v<1||v>s.n)return {ok:false,work:M.work};let p=s.clauses[a[0]],q=s.clauses[a[1]];if(!p||!q||p.includes(v)&&p.includes(-v)||q.includes(v)&&q.includes(-v)||!(p.includes(v)&&q.includes(-v)||p.includes(-v)&&q.includes(v)))return {ok:false,work:M.work};C=[...p,...q].filter(l=>Math.abs(l)!==v)}
 M.tick(C.length+d.V.length);if(C.some(l=>l<=0)||JSON.stringify([...new Set(C)].sort((a,b)=>a-b))!==JSON.stringify(d.V))return {ok:false,work:M.work};
 for(let v of d.V){if(used.has(v))return {ok:false,work:M.work};used.add(v)}
 }
 let pairs=new Set();for(let c of s.clauses){M.tick(c.length+1);if(c.length===2&&c[0]<0&&c[1]<0&&c[0]!==c[1])pairs.add(Math.min(-c[0],-c[1])+":"+Math.max(-c[0],-c[1]))}
 for(let C of R){if(!Array.isArray(C)||!C.length)return {ok:false,work:M.work};for(let i=0;i<C.length;i++){let v=C[i];M.tick();if(!used.has(v)||covered.has(v))return {ok:false,work:M.work};covered.add(v);for(let j=0;j<i;j++){let w=C[j];M.tick();if(!pairs.has(Math.min(v,w)+":"+Math.max(v,w)))return {ok:false,work:M.work}}}}
 return {ok:covered.size===used.size,work:M.work}
 }catch{return {ok:false,work:M.work}}
 }
 function combined(s,cap=300000,reserve=true){
 // Cheap source gate; if it passes, a bounded sufficient certificate
 // attempt. Direct search then projection use only unspent producer work.
 let M=meter(cap),neg=0,pos=0;
 try{for(let c of s.clauses){M.tick(c.length+1);if(c.length===2&&c.every(l=>l<0))neg++;if(c.length&&c.every(l=>l>0))pos++}
 let attempts=[];
 if(neg>=s.n&&pos>=2){let a=hall(s,Math.min(cap-M.work,Math.floor(cap/5)));M.tick(a.stats.work);attempts.push({route:"hall",status:a.status,work:a.stats.work});if(a.status==="UNSAT"){let v=verifyHall(s,a);ok(v.ok,"portfolio Hall");return {status:a.status,route:"hall",work:M.work,checker:v.work,attempts}}}
 let a=direct(s,reserve?Math.min(cap-M.work,Math.floor(cap*2/3)):cap-M.work);M.tick(a.stats.work);attempts.push({route:"direct",status:a.status,work:a.stats.work});
 if(a.status!=="UNKNOWN"){let v=verifyDirect(s,a);ok(v.ok,"portfolio direct");return {status:a.status,route:"direct",work:M.work,checker:v.work,attempts}}
 let b=run(s,"obstruction",cap-M.work);M.tick(b.stats.work);attempts.push({route:"projection",status:b.status,work:b.stats.work});if(b.status!=="UNKNOWN"){let v=verify(s,b);ok(v.ok,"portfolio projection");return {status:b.status,route:"projection",work:M.work,checker:v.work,attempts}}
 return {status:"UNKNOWN",route:null,work:M.work,checker:0,attempts}
 }catch(e){if(e.message==="work")return {status:"UNKNOWN",route:null,work:M.work,checker:0};throw e}
 }


function extract(s,M){
 let D=new Map();
 for(let i=0;i<s.clauses.length;i++){
 let c=s.clauses[i];M.tick(c.length+1);if(!c.length||c.length>4)continue;
 let V=[...new Set(c.map(l=>Math.abs(l)-1))].sort((a,b)=>a-b);if(V.length!==c.length)continue;
 let k=V.join(","),q=D.get(k)||{V,post:new Map()};let a=0;
 for(let l of c){M.tick();if(l<0)a|=1<<V.indexOf(-l-1)}
 let p=q.post.get(a)||[];p.push(i);q.post.set(a,p);D.set(k,q)
 }
 let rows=[];
 for(let q of D.values())for(let b=0;b<2;b++){
 let I=[],complete=true;
 for(let a=0;a<2**q.V.length;a++){M.tick();let p=0;for(let t=a;t;t&=t-1)p^=1;if(p===b)continue;
 let z=q.post.get(a);if(!z){complete=false;break}I.push(...z)}
 if(complete)rows.push({a:q.V.reduce((m,v)=>m|bit(v),0n),b,I})
 }
 return rows
}
function affine(s,cap=300000,search=true,contract=true){
 let M=meter(cap),stats={rows:0,rank:0,free:s.n,steps:0,visits:0,covered:0,implied:0},trace=[];
 try{
 let rows=extract(s,M),B=new Map(),used=new Set();stats.rows=rows.length;
 if(!rows.length)return {status:"UNKNOWN",reason:"no-affine",stats:{...stats,work:M.work},trace};
 for(let r of rows)for(let i of r.I){M.tick();used.add(i)}stats.covered=used.size;
 let ops=[];
 for(let i=0;i<rows.length;i++){
 let {a,b}=rows[i],add=[];
 while(a){M.tick();let v=vs(a&-a)[0];if(!B.has(v)){B.set(v,{a,b,i});break}let q=B.get(v);a^=q.a;b^=q.b;add.push(q.i);M.tick()}
 ops.push({add,a:String(a),b});stats.rank=B.size;stats.free=s.n-B.size;stats.steps++;
 trace.push({pending:rows.length-i-1,rank:B.size,free:stats.free,potential:rows.length-i-1+stats.free,work:M.work});
 if(!a&&b)return {status:"UNSAT",witness:null,cert:{groups:rows.map(r=>r.I),ops,kind:"contradiction"},stats:{...stats,work:M.work},trace}
 }
 let forms=Array.from({length:s.n},(_,v)=>({a:bit(v),b:0}));
 for(let v of [...B.keys()].sort((a,b)=>b-a)){let q=B.get(v),a=0n,b=q.b;for(let j of vs(q.a&~bit(v))){M.tick();a^=forms[j].a;b^=forms[j].b}forms[v]={a,b}}
 let implied=[];
 if(contract)for(let i=0;i<s.clauses.length;i++)if(!used.has(i)){
 let c=s.clauses[i],D=new Map(),impossible=false;
 for(let l of c){let q=forms[Math.abs(l)-1],a=q.a,b=q.b^Number(l<0);M.tick();while(a){M.tick();let v=vs(a&-a)[0];if(!D.has(v)){D.set(v,{a,b});break}let h=D.get(v);a^=h.a;b^=h.b}if(!a&&b){impossible=true;break}}
 if(impossible){implied.push(i);used.add(i);stats.implied++}
 }
 let C=s.clauses.filter((_,i)=>!used.has(i)),free=Array.from({length:s.n},(_,i)=>i).filter(v=>!B.has(v));
 function parity(a){let p=0;while(a){M.tick();a&=a-1n;p^=1}return p}
 function obs(k,x){let unknown=false;for(let c of C){let sat=false,maybe=false;M.tick();for(let l of c){M.tick();let q=forms[Math.abs(l)-1];if(q.a&~k){maybe=true;continue}if((parity(q.a&x)^q.b)===Number(l>0)){sat=true;break}}if(!sat&&!maybe)return 0;if(!sat)unknown=true}return unknown?2:1}
 function rec(k,x){M.tick();stats.visits++;let z=obs(k,x);if(z===0)return {proof:{leaf:true}};if(z===1)return {x};if(!search)return null;
 let v=free.find(v=>!(k&bit(v)));ok(v!==undefined,"free");let b=bit(v),l=rec(k|b,x);if(!l||l.x!==undefined)return l;let h=rec(k|b,x|b);if(!h||h.x!==undefined)return h;return {proof:{v,lo:l.proof,hi:h.proof}}}
 let r=rec(0n,0n);if(!r)return {status:"UNKNOWN",reason:"nonlinear",stats:{...stats,work:M.work},trace};
 let cert={groups:rows.map(r=>r.I),ops,kind:"residual",implied,proof:r.proof??null};
 if(r.x===undefined)return {status:"UNSAT",witness:null,cert,stats:{...stats,work:M.work},trace};
 let x=0n;for(let v=0;v<s.n;v++){M.tick();if(parity(forms[v].a&r.x)^forms[v].b)x|=bit(v)}
 M.tick(s.clauses.reduce((a,c)=>a+c.length+1,0));ok(holds(s,x),"witness");
 return {status:"SAT",witness:String(x),cert,stats:{...stats,work:M.work},trace}
 }catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"work",stats:{...stats,work:M.work},trace};throw e}
}
function verifyAffine(s,c,cap=12000000){
 let M=meter(cap);try{
 if(!valid(s)||!["SAT","UNSAT"].includes(c?.status)||!Array.isArray(c.cert?.groups)||!Array.isArray(c.cert?.ops)||c.cert.groups.length>s.clauses.length)return {ok:false,work:M.work};
 if(c.status==="SAT"){if(typeof c.witness!=="string"||! /^(0|[1-9][0-9]*)$/.test(c.witness)||c.witness.length>bit(s.n).toString().length)return {ok:false,work:M.work};let x=BigInt(c.witness);M.tick(s.clauses.reduce((a,c)=>a+c.length+1,0));return {ok:x<bit(s.n)&&holds(s,x),work:M.work}}
 if(c.witness!==null)return {ok:false,work:M.work};
 let rows=[],used=new Set();
 for(let I of c.cert.groups){
 if(!Array.isArray(I)||!I.length||I.length>s.clauses.length)return {ok:false,work:M.work};
 let V=new Set();for(let i of I){if(!Number.isInteger(i)||i<0||i>=s.clauses.length||used.has(i))return {ok:false,work:M.work};used.add(i);for(let l of s.clauses[i]){M.tick();V.add(Math.abs(l)-1)}}
 V=[...V].sort((a,b)=>a-b);if(!V.length||V.length>4)return {ok:false,work:M.work};
 let b=null;for(let t=0;t<2**V.length;t++){let x=0n,p=0;for(let j=0;j<V.length;j++){M.tick();if(t&(1<<j)){x|=bit(V[j]);p^=1}}
 let h=I.every(i=>{let q=s.clauses[i];M.tick(q.length+1);return q.some(l=>Boolean(x&bit(Math.abs(l)-1))===(l>0))});let z=h?p:1-p;if(b===null)b=z;else if(b!==z)return {ok:false,work:M.work}}
 rows.push({a:new Set(V),b})
 }
 let out=[],B=new Map(),contradiction=false;
 for(let i=0;i<c.cert.ops.length;i++){
 let op=c.cert.ops[i];if(i>=rows.length||!Array.isArray(op.add)||op.add.length>s.n)return {ok:false,work:M.work};
 let a=new Set(rows[i].a),b=rows[i].b;
 for(let j of op.add){M.tick();if(!Number.isInteger(j)||j<0||j>=i||!out[j].a.size)return {ok:false,work:M.work};for(let v of out[j].a){M.tick();if(a.has(v))a.delete(v);else a.add(v)}b^=out[j].b}
 let m=0n;for(let v of a){M.tick();m|=bit(v)}if(String(m)!==op.a||b!==op.b)return {ok:false,work:M.work};out.push({a,b});
 if(!a.size&&b){contradiction=true;break}if(a.size){let v=Math.min(...a);if(B.has(v))return {ok:false,work:M.work};B.set(v,{a,b})}
 }
 if(c.cert.kind==="contradiction")return {ok:contradiction,work:M.work};
 if(c.cert.kind!=="residual"||contradiction||out.length!==rows.length)return {ok:false,work:M.work};
 let forms=Array.from({length:s.n},(_,v)=>({a:new Set([v]),b:0}));
 for(let v of [...B.keys()].sort((a,b)=>b-a)){let q=B.get(v),a=new Set(),b=q.b;for(let j of q.a)if(j!==v){M.tick();b^=forms[j].b;for(let k of forms[j].a){M.tick();if(a.has(k))a.delete(k);else a.add(k)}}forms[v]={a,b}}
 // Independently check every claimed implied clause by enumerating
 // combinations of its at most 16 falsification equations. Use a
 // set-based row reduction instead of enumerating free assignments.
 if(!Array.isArray(c.cert.implied)||c.cert.implied.length>s.clauses.length)return {ok:false,work:M.work};
 for(let i of c.cert.implied){
 if(!Number.isInteger(i)||i<0||i>=s.clauses.length||used.has(i))return {ok:false,work:M.work};
 let D=new Map(),bad=false;for(let l of s.clauses[i]){let q=forms[Math.abs(l)-1],a=new Set(q.a),b=q.b^Number(l<0);M.tick();
 while(a.size){M.tick();let v=Math.max(...a);if(!D.has(v)){D.set(v,{a,b});break}let h=D.get(v);for(let w of h.a){M.tick();if(a.has(w))a.delete(w);else a.add(w)}b^=h.b}
 if(!a.size&&b){bad=true;break}}
 if(!bad)return {ok:false,work:M.work};used.add(i)
 }
 let C=s.clauses.filter((_,i)=>!used.has(i));
 function visit(p,A){M.tick();if(!p||typeof p!=="object")return false;
 if(p.leaf===true)return C.some(c=>{M.tick(c.length+1);return c.every(l=>{let q=forms[Math.abs(l)-1],b=q.b;for(let v of q.a){M.tick();if(!A.has(v))return false;b^=A.get(v)}return b!==Number(l>0)})});
 let v=p.v;if(!Number.isInteger(v)||v<0||v>=s.n||B.has(v)||A.has(v))return false;A.set(v,0);let l=visit(p.lo,A);A.set(v,1);let h=visit(p.hi,A);A.delete(v);return l&&h}
 return {ok:visit(c.cert.proof,new Map()),work:M.work}
 }catch{return {ok:false,work:M.work}}
}
function parityClauses(V,b){let C=[];for(let a=0;a<2**V.length;a++){let p=0;for(let x=a;x;x&=x-1)p^=1;if(p!==b)C.push(V.map((v,j)=>a&(1<<j)?-v:v))}return C}
function tseitin(k,odd){let V=Array.from({length:k},()=>[]),n=0;function edge(i,j){V[i].push(++n);V[j].push(n)}for(let i=0;i<k;i++)edge(i,(i+1)%k);for(let i=0;i<k/2;i++)edge(i,i+k/2);return {n,clauses:V.flatMap((v,i)=>parityClauses(v,Number(odd&&i===0)))}}
function af(s,cap=300000,search=true,contract=true){let c=affine(s,cap,search,contract),v=c.status==="UNKNOWN"?{ok:false,work:0}:verifyAffine(s,c);if(c.status!=="UNKNOWN")ok(v.ok,"affine verify");return {status:c.status,reason:c.reason??null,...c.stats,checker:v.work,trace:c.trace}}

const holds=(s,x)=>s.clauses.every(c=>c.some(l=>Boolean(x&bit(Math.abs(l)-1))===(l>0)));
function run(s,policy,cap=300000,width=14){
 ok(valid(s)&&["forward","circuit","hybrid","hybrid-forward","guided","schema","schema-forward","recursive","recursive-forward","memo","obstruction"].includes(policy),"source");let M=meter(cap),A=arena(M),stages=[],hist=[],profile=[],terminal=null,stats={circuit:0,table:0,anf:0,peakFactors:0,maxWidth:0,tableCells:0,translationTrials:0,translationAccepted:0,schema:0,pure:0,unit:0,pairs:0,skipped:0,groups:0,consensus:0,factor:0,memo:0,demand:0};
 try{
 let F=source(A,s),rem=Array.from({length:s.n},(_,i)=>i);
 while(F.length&&F[0]!==0&&rem.length){
 if(policy==="obstruction"&&profile.length>=2&&profile.at(-1).edges>=1200&&profile.at(-1).width<=20){terminal=demand(A,F,M);stats.demand=terminal.visits;break}
 stats.peakFactors=Math.max(stats.peakFactors,F.length);
 let v=policy==="schema"||policy==="recursive"||policy==="obstruction"?incidenceChoice(A,F,rem,M):["schema-forward","recursive-forward","memo"].includes(policy)?rem[0]:choose(A,F,rem,M,policy),{inc,rest,scope}=bucket(A,F,v);M.tick(F.length);rem=rem.filter(w=>w!==v);if(!inc.length)continue;
 let V=vs(scope),W=V.filter(w=>w!==v),out,mode;stats.maxWidth=Math.max(stats.maxWidth,V.length);
 let unit=(policy.startsWith("schema")||(policy.startsWith("recursive")||policy==="obstruction"))?inc.find(i=>A.N[i].op==="lit"):undefined;
 let sr=unit===undefined&&(policy.startsWith("schema")||(policy.startsWith("recursive")||policy==="obstruction"))?schema(A,inc,v,M):null;
 if(unit!==undefined){let b=Number(A.N[unit].l>0),m=new Map();out=A.gate("and",inc.map(i=>A.cofactor(i,v,b,m)));mode="unit"}
 else if(sr){out=sr.out;mode=sr.mode;stats.pairs+=sr.pairs;stats.skipped+=sr.skipped;stats.groups+=sr.groups??0;stats.consensus+=sr.consensus??0}
 else if(policy.startsWith("hybrid")&&V.length<=width&&V.length>=3){
 let data=A.vector(A.gate("and",inc),V),j=V.indexOf(v),p=A.remove(data,V.length,j,0)|A.remove(data,V.length,j,1);let a=W.length<=6?A.anf(W,p):null;
 if(a!==null){out=a;mode="anf"}else{out=A.table(W,p);mode="table"}stats.tableCells+=2**V.length;
 }else{
 let use=(policy.startsWith("recursive")||policy==="obstruction")||policy==="memo",m0=new Map(),m1=new Map();
 let l=A.gate("and",inc.map(i=>A.cofactor(i,v,0,use?m0:undefined))),h=A.gate("and",inc.map(i=>A.cofactor(i,v,1,use?m1:undefined)));
 if((policy.startsWith("recursive")||policy==="obstruction")){let r=factor(A,l,h,M);out=r.out;mode=r.changed?"factor":"circuit"}else{out=A.gate("or",[l,h]);mode="circuit"}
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
 let seen=new Set(),stack=F.slice(),edges=0;while(stack.length){let i=stack.pop();if(seen.has(i))continue;seen.add(i);let q=A.N[i];edges+=q.a?.length??0;if(q.a)stack.push(...q.a)}
 profile.push({v,mode,width:V.length,work:M.work,live:seen.size,allocated:A.N.length,edges,factors:F.length});
 }
 ok(terminal||!F.length||F[0]===0,"unfinished");let sat=terminal?terminal.x!==undefined:!F.length,x=terminal?.x??0n;
 if(sat){for(let {v,inc} of hist.reverse()){let m=new Map();if(!inc.every(i=>A.scalar(i,x,m))){x|=bit(v);m=new Map();ok(inc.every(i=>A.scalar(i,x,m)),"witness")}}ok(holds(s,x),"source witness")}
 return {status:sat?"SAT":"UNSAT",witness:sat?String(x):null,terminal:terminal?{proof:terminal.proof??null}:null,profile,stages,nodes:A.N,stats:{...stats,work:M.work,nodes:A.N.length}};
 }catch(e){if(["work","nodes"].includes(e.message)||e instanceof RangeError)return {status:"UNKNOWN",reason:e instanceof RangeError?"stack":e.message,stats:{...stats,work:M.work,nodes:A.N.length},completed:stages.length,profile};throw e}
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
 if(c.status==="UNSAT")return {ok:c.witness===null&&(c.terminal?checkDemand(A,F,c.terminal.proof,M):F.length===1&&F[0]===0),work:M.work};
 if((F.length&&!c.terminal)||typeof c.witness!=="string"||!/^(0|[1-9][0-9]*)$/.test(c.witness)||c.witness.length>bit(s.n).toString().length)return {ok:false,work:M.work};
 let x=BigInt(c.witness);M.tick(s.clauses.reduce((a,c)=>a+c.length+1,0));return {ok:x<bit(s.n)&&holds(s,x),work:M.work}
 }catch{return {ok:false,work:M.work}}
}
function brute(s){for(let x=0n;x<bit(s.n);x++)if(holds(s,x))return "SAT";return "UNSAT"}
let seed=0x1243abn;function rand(n){seed^=seed<<13n;seed^=seed>>17n;seed^=seed<<5n;seed&=0xffffffffn;return Number(seed%BigInt(n))}
function gen(n,m){return {n,clauses:Array.from({length:m},()=>{let v=[];while(v.length<3){let i=1+rand(n);if(!v.includes(i))v.push(i)}return v.map(i=>rand(2)?i:-i)})}}

function summary(s,p,cap=300000){let c=run(s,p,cap),v=c.status==="UNKNOWN"?{ok:false,work:0}:verify(s,c);if(c.status!=="UNKNOWN")ok(v.ok,"check "+p+" "+JSON.stringify(v));return {status:c.status,reason:c.reason??null,...c.stats,checker:v.work,completed:c.completed??c.stages.length}}



for(let r of library.rules){let q=miter(r.lhs,r.rhs),c=run(q,"schema");ok(c.status==="UNSAT"&&verify(q,c).ok,"law")}
function ds(s,cap=300000){let c=direct(s,cap),v=c.status==="UNKNOWN"?{ok:false,work:0}:verifyDirect(s,c);if(c.status!=="UNKNOWN")ok(v.ok,"direct check");return {status:c.status,reason:c.reason??null,...c.stats,checker:v.work}}
function ps(s,p,cap=300000){let c=run(s,p,cap),v=c.status==="UNKNOWN"?{ok:false,work:0}:verify(s,c);if(c.status!=="UNKNOWN")ok(v.ok,"projection check");return {status:c.status,reason:c.reason??null,...c.stats,checker:v.work,completed:c.completed??c.stages.length}}
let small=0,refused=0,tamper=0;
for(let i=0;i<240;i++){let n=3+rand(6),s=gen(n,3+rand(28)),truth=brute(s),a=affine(s);if(a.status==="UNKNOWN"){refused++;continue}ok(a.status===truth&&verifyAffine(s,a).ok,"small "+i);small++;if(a.status==="UNSAT"){let bad={...a,cert:{...a.cert,groups:[[s.clauses.length],...a.cert.groups.slice(1)]}};ok(!verifyAffine(s,bad).ok,"tamper");tamper++}}
let dense=[],heldout=[],large=[];
for(let i=0;i<12;i++){let s=gen(18,78),truth=brute(s),a=af(s),d=ds(s);if(a.status!=="UNKNOWN")ok(a.status===truth,"dense");ok(d.status===truth,"direct");dense.push({i,truth,affine:a,direct:d})}
for(let i=0;i<16;i++){let s=gen(12+i%3,48+4*(i%4)),truth=brute(s),a=af(s);if(a.status!=="UNKNOWN")ok(a.status===truth,"heldout");heldout.push({i,truth,affine:a})}
for(let n of [24,32,40])for(let i=0;i<4;i++){let s=gen(n,Math.floor(4.3*n)),a=af(s),d=ds(s);if(a.status!=="UNKNOWN"&&d.status!=="UNKNOWN")ok(a.status===d.status,"large");large.push({n,i,affine:a,direct:d})}
let graph=[];
for(let k of [8,16,24,32,48,64,96,128,160])for(let odd of [true,false]){
 let s=tseitin(k,odd),a=af(s),d=ds(s),p=ps(s,"obstruction"),h=hall(s);ok(a.status===(odd?"UNSAT":"SAT"),"Tseitin");for(let q of [d,p,h])if(q.status!=="UNKNOWN")ok(q.status===a.status,"graph control");
 graph.push({k,n:s.n,m:s.clauses.length,odd,affine:a,direct:d,projection:p,hall:{status:h.status,reason:h.reason??null,work:h.stats.work}})
}
let mixed=[],mixedUnsat=0;
for(let i=0;i<240;i++){
 let n=4+rand(5),s=gen(n,3+rand(20)),count=1+rand(5);for(let j=0;j<count;j++){let V=[];while(V.length<3){let v=1+rand(n);if(!V.includes(v))V.push(v)}s.clauses.push(...parityClauses(V,rand(2)))}
 let t=brute(s),a=affine(s),v=verifyAffine(s,a);ok(a.status===t&&v.ok,"mixed "+i+" "+JSON.stringify({s,t,a,v}));if(t==="UNSAT"){mixedUnsat++;let bad={...a,cert:{...a.cert,groups:[[s.clauses.length],...a.cert.groups.slice(1)]}};ok(!verifyAffine(s,bad).ok,"mixed tamper");tamper++}mixed.push({status:a.status,kind:a.cert.kind,work:a.stats.work,checker:v.work,rank:a.stats.rank,free:a.stats.free,visits:a.stats.visits})
}

// Concealed signed coordinate permutations of connected parity sources.
let transported=[];
for(let k of [16,48,96,160])for(let odd of [true,false]){
 let a=tseitin(k,odd),V=Array.from({length:a.n},(_,i)=>i+1),sign=V.map(()=>rand(2)?1:-1);
 for(let j=V.length-1;j>0;j--){let t=rand(j+1);[V[j],V[t]]=[V[t],V[j]]}
 let s={n:a.n,clauses:a.clauses.map(c=>c.map(l=>Math.sign(l)*sign[Math.abs(l)-1]*V[Math.abs(l)-1]))};
 for(let j=s.clauses.length-1;j>0;j--){let t=rand(j+1);[s.clauses[j],s.clauses[t]]=[s.clauses[t],s.clauses[j]]}
 let q=af(s);ok(q.status===(odd?"UNSAT":"SAT"),"signed transport");transported.push({k,odd,...q});
}
// Rank alone cannot bound the nonlinear residual. Attach an independent
// pigeonhole contradiction to an affine subsystem, and a connected link
// which is satisfied when the affine anchor is zero.
let nonlinear=[];
for(let k of [4,5,6,7,8]){
 let n=k*(k-1),s={n:n+3,clauses:[]};
 for(let i=0;i<k;i++)s.clauses.push(Array.from({length:k-1},(_,j)=>i*(k-1)+j+1));
 for(let j=0;j<k-1;j++)for(let i=0;i<k;i++)for(let h=i+1;h<k;h++)s.clauses.push([-(i*(k-1)+j+1),-(h*(k-1)+j+1)]);
 s.clauses.push(...parityClauses([n+1,n+2,n+3],0),[-n-1,1]);
 let a=af(s),h=hall(s),v=h.status==="UNSAT"?verifyHall(s,h):{ok:false,work:0};ok(a.status!=="SAT"&&h.status==="UNSAT"&&v.ok,"nonlinear obstruction");
 nonlinear.push({k,n:s.n,affine:a,hall:{status:h.status,work:h.stats.work,checker:v.work}})
}
// Connected parity backbone plus implied nonlinear clauses.
// x_i=x_(i+1) along a path; the long-range disjunctions are tautologies
// on the affine fibre but not syntactically tautological in the source.
let implication=[];
for(let n of [16,32,64,128,240]){
 let s={n,clauses:[]};for(let i=1;i<n;i++)s.clauses.push(...parityClauses([i,i+1],0));
 for(let i=2;i<n;i++)s.clauses.push([1,-i,n]);
 let a=af(s,300000,true,false),b=af(s,300000,true,true);
 ok(a.status==="SAT"&&b.status==="SAT"&&b.implied===n-2,"implied family");
 implication.push({n,uncontracted:a,contracted:b})
}
// On a large-free-dimension affine fibre, clauses involving three
// dependent coordinates are implied even before choosing free bits.
let fibre=[];
for(let k of [4,8,16,32,64,80]){
 let s={n:3*k,clauses:[]};for(let i=0;i<k;i++){let a=3*i+1,b=a+1,c=a+2;s.clauses.push(...parityClauses([a,b,c],0))}
 for(let i=0;i<k;i++){let a=3*i+1,b=a+1,c=a+2;s.clauses.push([a,-b,c]); // not implied (odd falsifying? 010 has odd parity, so yes)
 if(i+1<k)s.clauses.push([-a,3*(i+1)+1,3*(i+1)+2,3*(i+1)+3]); // not necessarily implied; retained
 }
 let a=af(s,300000,true,false),b=af(s,300000,true,true);ok(a.status!=="UNSAT"&&b.status!=="UNSAT","fibre");fibre.push({k,n:s.n,uncontracted:a,contracted:b});
}
let implicationForgery={n:4,clauses:[...parityClauses([1,2],0),[3],[-3,4],[-4]]};
let q=affine(implicationForgery);ok(q.status==="UNSAT"&&verifyAffine(implicationForgery,q).ok,"implied negative baseline");
 // Use a valid residual-UNSAT certificate, forge removal of a non-implied
 // clause on a separate source with no unit parity extraction for that clause.
let forgedSource={n:5,clauses:[...parityClauses([1,2],0),[3,4],[3,-4],[-3,5],[-3,-5]]};
let forgedCert=affine(forgedSource);ok(forgedCert.status==="UNSAT"&&forgedCert.cert.kind==="residual"&&verifyAffine(forgedSource,forgedCert).ok,"residual baseline");
let altered={...forgedCert,cert:{...forgedCert.cert,implied:[2]}};ok(!verifyAffine(forgedSource,altered).ok,"implied forgery");
let potentialChecks=0;
for(let q of [...graph.map(x=>x.affine),...transported,...nonlinear.map(x=>x.affine)]){let prev=q.rows+q.free+q.rank;for(let t of q.trace){ok(t.potential===t.pending+t.free&&prev-t.potential>=1&&prev-t.potential<=2,"potential");prev=t.potential;potentialChecks++}}
ok(affine(tseitin(8,true),0).status==="UNKNOWN","zero cap");
return {small,refused,tamper,dense,heldout,large,graph,mixed,mixedUnsat,transported,nonlinear,potentialChecks,implication,fibre,impliedForgeryRefused:true};
}
console.log(JSON.stringify(campaign(),null,2));
