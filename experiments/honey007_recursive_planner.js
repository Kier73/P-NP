// HONEY-007: recursive intention-aware signed honeycomb tiling.
// Run: node experiments/honey007_recursive_planner.js
// Compare sparse direct, fully recursive pruned Strassen, and adaptive
// hybrids minimizing add + w*mul for w in {1,4,16}. Exact zeros and
// requested masks drive local support propagation; no data-dependent
// zero pruning. Rectangular/ragged shapes zero padded to powers of two.
// Costs count executed variable products and add/sub/negate separately,
// exclude compile/memory overhead, and do not claim wall-clock speed.
// The recursive law is standard Strassen, not a new exponent.
// Independent dense reference for every output, with execution counters
// checked against compiled cost. Memoized planner, direct or signed node.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),mod=(x,p)=>(x%p+p)%p;
 const U=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]];
 const V=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]];
 const D=[[1,0,0,1,-1,0,1],[0,0,1,0,1,0,0],[0,1,0,1,0,0,0],[1,-1,1,0,0,1,0]];
 const cut=(A,n)=>rg(4).map(q=>rg(n*n/4).map(x=>A[(Math.floor(x/(n/2))+(q>>1)*n/2)*n+x%(n/2)+(q&1)*n/2]));
 const join=(Q,n)=>rg(n*n).map(x=>{let i=Math.floor(x/n),j=x%n,h=n/2;return Q[(i>=h?2:0)+(j>=h?1:0)][(i%h)*h+j%h];});
 const zero=n=>Array(n).fill(0);
 function compile(n,A,B,O,w,mode,memo){
  const key=n+"|"+A.join("")+"|"+B.join("")+"|"+O.join("");
  if(memo.has(key))return memo.get(key);
  let mul=0,add=0,actual=O.map((v,x)=>{if(!v)return 0;let i=Math.floor(x/n),j=x%n,k=0;for(let t=0;t<n;t++)k+=A[i*n+t]&&B[t*n+j]?1:0;mul+=k;add+=Math.max(0,k-1);return +(k>0);});
  let direct={n,A,B,O:actual,mul,add,kind:"direct",tiles:0};
  if(n===1||mul===0||mode==="direct"){memo.set(key,direct);return direct;}
  const a=cut(A,n),b=cut(B,n),o=cut(actual,n),sz=n*n/4,children=[],costs={mul:0,add:0},spec=[];
  function combineMask(Q,coef){return rg(sz).map(x=>+(Q.some((q,i)=>coef[i]&&q[x])));}
  function linearCost(Q,coef){let cnt=0;for(let x=0;x<sz;x++){let terms=coef.filter((v,i)=>v&&Q[i][x]);if(terms.length)cnt+=terms.length-1+ +(terms[0]<0);}return cnt;}
  for(let h=0;h<7;h++){
   let ca=combineMask(a,U[h]),cb=combineMask(b,V[h]),co=combineMask(o,D.map(r=>r[h])),ch=compile(n/2,ca,cb,co,w,mode,memo);
   children.push(ch);spec.push({ca,cb,co});
   if(ch.mul){costs.mul+=ch.mul;costs.add+=ch.add+linearCost(a,U[h])+linearCost(b,V[h]);}
  }
  for(let q=0;q<4;q++)for(let x=0;x<sz;x++)if(o[q][x]){
    let terms=D[q].filter((v,h)=>v&&children[h].O[x]);if(terms.length)costs.add+=terms.length-1+ +(terms[0]<0);
  }
  let signed={n,A,B,O:actual,...costs,kind:"signed",tiles:1+children.reduce((s,c)=>s+c.tiles,0),children};
  let best=mode==="signed"||signed.mul*w+signed.add<direct.mul*w+direct.add?signed:direct;
  memo.set(key,best);return best;
 }
 function execute(plan,A,B,p,ops){
  let {n,O}=plan;
  if(plan.kind==="direct"){
   return O.map((v,x)=>{if(!v)return 0;let i=Math.floor(x/n),j=x%n,s=0,first=true;for(let k=0;k<n;k++)if(plan.A[i*n+k]&&plan.B[k*n+j]){let z=mod(A[i*n+k]*B[k*n+j],p);ops.mul++;if(first){s=z;first=false;}else{s=mod(s+z,p);ops.add++;}}return s;});
  }
  let a=cut(A,n),b=cut(B,n),am=cut(plan.A,n),bm=cut(plan.B,n),o=cut(O,n),sz=n*n/4;
  function lin(Q,M,coef,x){let s=0,first=true;for(let i=0;i<coef.length;i++)if(coef[i]&&M[i][x]){let c=coef[i],v=Q[i][x];if(first){s=c*v;if(c<0)ops.add++;first=false;}else{s+=c*v;ops.add++;}}return mod(s,p);}
  let H=plan.children.map((ch,h)=>ch.mul?execute(ch,rg(sz).map(x=>lin(a,am,U[h],x)),rg(sz).map(x=>lin(b,bm,V[h],x)),p,ops):zero(sz));
  let mask=plan.children.map(c=>c.O);
  return join(o.map((q,i)=>q.map((v,x)=>v?lin(H,mask,D[i],x):0)),n);
 }
 const tasks=[];
 for(let n of [2,3,4,5,8,12,16,24,32,48,64])tasks.push({name:"dense "+n,m:n,k:n,n});
 for(let n of [8,16,32,64]){
  tasks.push({name:"band "+n,m:n,k:n,n,a:(i,j)=>Math.abs(i-j)<=2,b:(i,j)=>Math.abs(i-j)<=2});
  tasks.push({name:"triangle "+n,m:n,k:n,n,a:(i,j)=>i<=j,b:(i,j)=>i<=j});
  tasks.push({name:"diagonal "+n,m:n,k:n,n,o:(i,j)=>i===j});
  tasks.push({name:"window "+n,m:n,k:n,n,o:(i,j)=>i<n/4&&j>=3*n/4});
  tasks.push({name:"ragged "+n,m:n-1,k:n,n:n/2,a:(i,j)=>(i*3+j*7)%11<5,b:(i,j)=>(i*5+j*3)%13<6,o:(i,j)=>(i+j)%3!==0});
 }
 let rows=[],checks=0,executions=0;
 for(let t of tasks){
  let n=1;while(n<Math.max(t.m,t.k,t.n))n*=2;
  const mk=(m,k,f)=>rg(n*n).map(x=>+(Math.floor(x/n)<m&&x%n<k&&(!f||f(Math.floor(x/n),x%n))));
  let a=mk(t.m,t.k,t.a),b=mk(t.k,t.n,t.b),o=mk(t.m,t.n,t.o);
  const modes=[["direct",1],["signed",1],["hybrid1",1],["hybrid4",4],["hybrid16",16]];
  const plans=modes.map(([name,w])=>({name,w,plan:compile(n,a,b,o,w,name.startsWith("hybrid")?"hybrid":name,new Map())}));
  let seed=1973,rand=p=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p;};
  for(let p of [2,7,101])for(let trial=0;trial<3;trial++){
   let A=a.map(x=>x?rand(p):0),B=b.map(x=>x?rand(p):0);
   let C=o.map((v,x)=>v?mod(rg(n).reduce((s,k)=>s+A[Math.floor(x/n)*n+k]*B[k*n+x%n],0),p):0);
   for(let {plan} of plans){
    let ops={mul:0,add:0},got=execute(plan,A,B,p,ops);
    if(got.some((x,i)=>x!==C[i])||ops.mul!==plan.mul||ops.add!==plan.add)throw Error(JSON.stringify({name:t.name,p,ops,expected:[plan.mul,plan.add]}));
    checks+=o.filter(Boolean).length;executions++;
   }
  }
  rows.push({name:t.name,padded:n,requested:o.filter(Boolean).length,plans:plans.map(({name,plan})=>({name,mul:plan.mul,add:plan.add,tiles:plan.tiles,total:plan.mul+plan.add}))});
 }
 return {rows,checks,executions};
}
console.log(JSON.stringify(run(),null,2));
