// HONEY-008: common linear observations and deferred cancellation boundaries.
// Run: node experiments/honey008_shared_boundaries.js
// Dictionary: direct or eight row/inner/column permutations of classical
// Strassen in 2x2x2 tiles, remainder tiles direct. Every candidate is
// verified against its local tensor over integers. Share normalized input
// forms and aggregate product channels with equal normalized decoder
// columns before decoding. Independent baseline optimizes each tile
// locally then accumulates tile outputs. Joint compares three global
// assignments; exhaustive if at most two flexible tiles. No new rank
// decomposition claimed. Counts include negations and no memory/time.
// Edges are abstract DAG incidences, not physical routing or hop costs.
// Independent reference arithmetic and execution counters verified.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),mod=(x,p)=>(x%p+p)%p;
 const U=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],V=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],D=[[1,0,0,1,-1,0,1],[0,0,1,0,1,0,0],[0,1,0,1,0,0,0],[1,-1,1,0,0,1,0]];
 const key=x=>JSON.stringify(x),normalize=x=>{let a=x.slice().sort((a,b)=>a[0]-b[0]),s=a[0]?.[1]<0?-1:1;return [a.map(([i,v])=>[i,v*s]),s];};
 function terms(t,A,B,O,shape,perm){
  let {m,k,n}=shape,{I,K,J}=t,out=[];
  const emit=(u,v,d)=>{u=u.filter(([i])=>A[i]);v=v.filter(([i])=>B[i]);d=d.filter(([i])=>O[i]);if(!u.length||!v.length||!d.length)return;
   let [a,s]=normalize(u),[b,r]=normalize(v);out.push({a,b,d:d.map(([i,x])=>[i,x*s*r])});};
  if(perm===-1){for(let i of I)for(let q of K)for(let j of J)emit([[i*k+q,1]],[[q*n+j,1]],[[i*n+j,1]]);}
  else if(I.length===2&&K.length===2&&J.length===2){
   let aa=rg(4).map(x=>I[(x>>1)^(perm&1)]*k+K[(x&1)^((perm>>1)&1)]),
   bb=rg(4).map(x=>K[(x>>1)^((perm>>1)&1)]*n+J[(x&1)^((perm>>2)&1)]),
   oo=rg(4).map(x=>I[(x>>1)^(perm&1)]*n+J[(x&1)^((perm>>2)&1)]);
   for(let h=0;h<7;h++)emit(aa.flatMap((i,x)=>U[h][x]?[[i,U[h][x]]]:[]),bb.flatMap((i,x)=>V[h][x]?[[i,V[h][x]]]:[]),oo.flatMap((i,x)=>D[x][h]?[[i,D[x][h]]]:[]));
  }
  return out;
 }
 function plan(tiles,shared){
  const aa=new Map(),bb=new Map(),products=[],groups=new Map();
  let adds=0,mul=0,edges=0;
  function form(f,map,scope){let id=scope+key(f);if(!map.has(id)){map.set(id,{f,id});adds+=f.length-1;edges+=f.length;}return id;}
  tiles.forEach((tile,ti)=>tile.forEach((t,pi)=>{
   let a=form(t.a,aa,shared?"":`${ti}:${pi}:`),b=form(t.b,bb,shared?"":`${ti}:${pi}:`),id=products.length;
   products.push({a,b});mul++;edges+=2;
   let [d,s]=normalize(t.d),gkey=shared?key(d):`${ti}:${pi}`;
   if(!groups.has(gkey))groups.set(gkey,{d,list:[],tile:ti});groups.get(gkey).list.push([id,s]);edges++;
  }));
  const sink=new Map();
  for(let g of groups.values()){
   adds+=g.list.length-1+(g.list[0][1]<0?1:0);
   for(let [i,s] of g.d){let z=shared?String(i):`${g.tile}:${i}`;if(!sink.has(z))sink.set(z,[]);sink.get(z).push([g,s]);edges++;}
  }
  let final=new Map();
  for(let [z,list] of sink){adds+=list.length-1+(list[0][1]<0?1:0);let o=Number(z.split(":").pop());if(!final.has(o))final.set(o,[]);final.get(o).push(list);}
  for(let lists of final.values())adds+=lists.length-1;
  return {aa,bb,products,groups,final,mul,adds,edges,linearForms:aa.size+bb.size,decoderGroups:groups.size};
 }
 function execute(P,A,B,p){
  let m=0,a=0;
  function sum(list){let s=0;for(let i=0;i<list.length;i++){let [x,c]=list[i];if(i===0){s=c*x;if(c<0)a++;}else{s+=c*x;a++;}}return mod(s,p);}
  let av=new Map([...P.aa].map(([k,v])=>[k,sum(v.f.map(([i,c])=>[A[i],c]))])),bv=new Map([...P.bb].map(([k,v])=>[k,sum(v.f.map(([i,c])=>[B[i],c]))]));
  let prods=P.products.map(v=>{m++;return mod(av.get(v.a)*bv.get(v.b),p);});
  let gv=new Map([...P.groups.values()].map(g=>[g,sum(g.list.map(([i,s])=>[prods[i],s]))]));
  let out=new Map([...P.final].map(([i,lists])=>[i,sum(lists.map(list=>[sum(list.map(([g,s])=>[gv.get(g),s])),1]))]));
  if(m!==P.mul||a!==P.adds)throw Error(JSON.stringify({m,a,expected:[P.mul,P.adds]}));return out;
 }
 const fixtures=[];
 for(let n of [2,3,4,5,6,8,12,16,24,32])fixtures.push({name:`dense ${n}`,m:n,k:n,n});
 for(let [m,k,n] of [[2,4,3],[3,5,4],[5,6,3],[7,9,5],[13,17,9]])fixtures.push({name:`uneven ${m}x${k}x${n}`,m,k,n});
 for(let n of [4,8,16,24])for(let kind of ["band","triangle","window","ragged"]){let f={name:`${kind} ${n}`,m:n,k:n,n};if(kind==="band"){f.a=(i,j)=>Math.abs(i-j)<=2;f.b=f.a;}if(kind==="triangle"){f.a=(i,j)=>i<=j;f.b=f.a;}if(kind==="window")f.o=(i,j)=>i<n/2&&j>=n/2;if(kind==="ragged"){f.a=(i,j)=>(i*3+j*5)%7<4;f.b=(i,j)=>(i*7+j*3)%11<6;f.o=(i,j)=>(i+j)%3!==0;}fixtures.push(f);}
 const partition=n=>rg(Math.ceil(n/2)).map(i=>rg(Math.min(2,n-2*i)).map(j=>2*i+j));
 let rows=[],checks=0,executions=0,symbolic=0;
 for(let f of fixtures){
  let {m,k,n}=f,A=rg(m*k).map(i=>+(!f.a||f.a(Math.floor(i/k),i%k))),B=rg(k*n).map(i=>+(!f.b||f.b(Math.floor(i/n),i%n))),O=rg(m*n).map(i=>+(!f.o||f.o(Math.floor(i/n),i%n)));
  let ts=partition(m).flatMap(I=>partition(k).flatMap(K=>partition(n).map(J=>({I,K,J}))));
  let choices=ts.map(t=>[-1,...(t.I.length===2&&t.K.length===2&&t.J.length===2?rg(8):[])].map(perm=>terms(t,A,B,O,f,perm)));
  // Every candidate verified symbolically against its tile, on sparse maps.
  for(let ti=0;ti<ts.length;ti++){
   let expected=new Map();
   for(let i of ts[ti].I)for(let q of ts[ti].K)for(let j of ts[ti].J)if(A[i*k+q]&&B[q*n+j]&&O[i*n+j])expected.set(key([i*k+q,q*n+j,i*n+j]),1);
   for(let candidate of choices[ti]){
    let got=new Map();
    for(let t of candidate)for(let [a,u] of t.a)for(let [b,v] of t.b)for(let [o,d] of t.d){let z=key([a,b,o]);got.set(z,(got.get(z)||0)+u*v*d);symbolic++;}
    if([...new Set([...got.keys(),...expected.keys()])].some(z=>(got.get(z)||0)!==(expected.get(z)||0)))throw Error("coefficient");
   }
  }
  for(let w of [1,4,16]){
   const score=P=>P.mul*w+P.adds,local=choices.map(c=>c.reduce((x,y)=>score(plan([x],false))<=score(plan([y],false))?x:y)),baseline=plan(local,false),sharedLocal=plan(local,true);
   let direct=choices.map(c=>c[0]),signed=choices.map(c=>c[1]||c[0]),options=[local,direct,signed],best=options.reduce((a,b)=>score(plan(a,true))<=score(plan(b,true))?a:b);
   let joint=plan(best,true);
   // Exact enumeration of all joint dictionary choices for <=2 tiles with
   // signed options. Otherwise compare three global candidates only.
   let flexible=choices.map((c,i)=>c.length>1?i:-1).filter(i=>i>=0);
   if(flexible.length<=2){
    let v=direct.slice();
    function search(i){if(i===flexible.length){let p=plan(v,true);if(score(p)<score(joint))joint=p;return;}let t=flexible[i];for(let c of choices[t]){v[t]=c;search(i+1);}}
    search(0);
   }
   if(score(joint)>score(baseline))throw Error("joint cost");
   let seed=12345,rand=p=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p;};
   for(let p of [2,7,101])for(let trial=0;trial<3;trial++){
    let a=A.map(v=>v?rand(p):0),b=B.map(v=>v?rand(p):0),c=O.map((v,i)=>v?mod(rg(k).reduce((s,q)=>s+a[Math.floor(i/n)*k+q]*b[q*n+i%n],0),p):0);
    for(let P of [baseline,sharedLocal,joint]){let got=execute(P,a,b,p);for(let i=0;i<c.length;i++)if((got.get(i)||0)!==c[i])throw Error("reference");checks+=O.filter(Boolean).length;executions++;}
   }
   let stats=P=>({mul:P.mul,add:P.adds,cost:score(P),forms:P.linearForms,groups:P.decoderGroups,edges:P.edges});
   rows.push({name:f.name,w,tiles:ts.length,baseline:stats(baseline),sharedSame:stats(sharedLocal),joint:stats(joint),exhaustive:flexible.length<=2});
  }
 }
 return {rows,checks,executions,symbolic};
}
console.log(JSON.stringify(run(),null,2));
