// HONEY-001 to 004: exact negative-space honeycomb compiler.
// Run: node experiments/honey001_layered_convolution.js
// Axial positions A_ik=(i-sk,-sk), B_lj=(sl,j+sl). Extra cyclic
// layer tags are +color(k), -color(l). Requested outputs at (i,j,0).
// Edge k--l iff an unwanted pair can land on a requested axial cell.
// Proper coloring is necessary and sufficient for exact coefficient
// isolation in this family. Exact minimum coloring for toy fixtures.
// Layer zero is observed; nonzero layers may contain nonzero products.
// Outside the requested support, unknown values are latent, not zeros.
// Structural zeros are inferred only from known input support.
// Guard rings are visualization/metadata, not physical isolation.
// Sparse convolution reference evaluates every supported input pair;
// requiredProducts counts a separate direct intention compiler, not
// convolution work. Bounding volume is a proxy, not measured FFT cost.
// No dense matrix multiplication exponent claim.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),key=(a,b)=>`${a},${b}`, mod=(x,p)=>(x%p+p)%p;
 const fixtures=[
 {name:"dense 2x2",m:2,k:2,n:2},
 {name:"dense 3x3",m:3,k:3,n:3},
 {name:"dense 4x4",m:4,k:4,n:4},
 {name:"rectangular 2x5x3",m:2,k:5,n:3},
 {name:"uneven 3x4x5",m:3,k:4,n:5,a:(i,k)=>k<=i+1,b:(k,j)=>j<5-k},
 {name:"triangular 4x4",m:4,k:4,n:4,a:(i,k)=>i<=k,b:(k,j)=>k<=j},
 {name:"banded 5x5",m:5,k:5,n:5,a:(i,k)=>Math.abs(i-k)<=1,b:(k,j)=>Math.abs(k-j)<=1},
 {name:"dense 4x4 one entry",m:4,k:4,n:4,o:(i,j)=>i===0&&j===3},
 {name:"dense 4x4 diagonal",m:4,k:4,n:4,o:(i,j)=>i===j},
 {name:"ragged 5x6x3",m:5,k:6,n:3,a:(i,k)=>k===(i%6)||k===(i+2)%6,b:(k,j)=>(k+j)%3===0,o:(i,j)=>(i+j)%2===0}
 ];
 const dist=(a,b)=>Math.max(Math.abs(a[0]-b[0]),Math.abs(a[1]-b[1]),Math.abs(a[0]+a[1]-b[0]-b[1]));
 function color(adj){
   const k=adj.length, order=rg(k).sort((i,j)=>adj[j].size-adj[i].size), c=Array(k).fill(-1);
   function visit(i,N){if(i===k)return true;let u=order[i];for(let v=0;v<N;v++){if([...adj[u]].some(w=>c[w]===v))continue;c[u]=v;if(visit(i+1,N))return true;c[u]=-1;}return false;}
   for(let N=1;N<=k;N++)if(visit(0,N))return {N,tags:c.slice()};
   throw Error("color");
 }
 function compile(f,shear){
   const A=rg(f.m).flatMap(i=>rg(f.k).filter(k=>!f.a||f.a(i,k)).map(k=>({i,k,x:i-shear*k,y:-shear*k})));
   const B=rg(f.k).flatMap(k=>rg(f.n).filter(j=>!f.b||f.b(k,j)).map(j=>({k,j,x:shear*k,y:j+shear*k})));
   const O=rg(f.m).flatMap(i=>rg(f.n).filter(j=>!f.o||f.o(i,j)).map(j=>[i,j]));
   const wanted=new Set(O.map(([i,j])=>key(i,j))),adj=rg(f.k).map(()=>new Set()), expected=new Map(), aliases=[];
   for(let a=0;a<A.length;a++)for(let b=0;b<B.length;b++){
     let x=A[a],y=B[b],out=key(x.x+y.x,x.y+y.y);
     if(!wanted.has(out))continue;
     if(x.k===y.k){if(!expected.has(out))expected.set(out,[]);expected.get(out).push([a,b]);}
     else{adj[x.k].add(y.k);adj[y.k].add(x.k);aliases.push([a,b,out]);}
   }
   const {N,tags}=color(adj);
   function certificate(tags,N){
     let got=new Map(),bad=0,checked=0;
     for(let a=0;a<A.length;a++)for(let b=0;b<B.length;b++){
       let x=A[a],y=B[b],out=key(x.x+y.x,x.y+y.y);
       if(!wanted.has(out))continue;
       let admitted=mod(tags[x.k]-tags[y.k],N)===0;
       let required=x.i+y.j>=0&&x.k===y.k;
       if(admitted!==required)bad++;
       if(admitted){if(!got.has(out))got.set(out,[]);got.get(out).push([a,b]);}checked++;
     }
     return {bad,checked,got};
   }
   let cert=certificate(tags,N);if(cert.bad)throw Error("alias");
   if(aliases.length&&certificate(Array(f.k).fill(0),1).bad!==aliases.length)throw Error("negative");
   // A second, independent reference of output dependencies, not using geometry.
   for(let [i,j] of O){
     let ref=rg(f.k).flatMap(k=>{let a=A.findIndex(v=>v.i===i&&v.k===k),b=B.findIndex(v=>v.k===k&&v.j===j);return a<0||b<0?[]:[[a,b]]});
     if(JSON.stringify(ref)!==JSON.stringify(cert.got.get(key(i,j))||[]))throw Error("reference");
   }
   const xmin=Math.min(...A.map(v=>v.x))+Math.min(...B.map(v=>v.x)),xmax=Math.max(...A.map(v=>v.x))+Math.max(...B.map(v=>v.x)),ymin=Math.min(...A.map(v=>v.y))+Math.min(...B.map(v=>v.y)),ymax=Math.max(...A.map(v=>v.y))+Math.max(...B.map(v=>v.y));
   let layers={active:0,structuralZero:0,latent:0,guard1:0,guard2:0};
   for(let i=-2;i<f.m+2;i++)for(let j=-2;j<f.n+2;j++){
     if(i>=0&&i<f.m&&j>=0&&j<f.n){
       let possible=rg(f.k).some(k=>(!f.a||f.a(i,k))&&(!f.b||f.b(k,j)));
       if(!possible)layers.structuralZero++;
       else if(wanted.has(key(i,j)))layers.active++;else layers.latent++;
     }else{let d=Math.min(...rg(f.m).flatMap(a=>rg(f.n).map(b=>dist([i,j],[a,b]))));if(d===1)layers.guard1++;if(d===2)layers.guard2++;}
   }
   return {A,B,O,N,tags,cert,aliases,volume:(xmax-xmin+1)*(ymax-ymin+1)*N,layers,edges:adj.reduce((s,v)=>s+v.size,0)/2};
 }
 let rows=[],checks=0,negative=0,coefs=0;
 for(const f of fixtures){
   let configs=[1,2,3,4,5].map(s=>({s,...compile(f,s)})), best=configs.reduce((a,b)=>a.volume<=b.volume?a:b);
   for(const g of configs){
     coefs+=g.A.length*g.B.length*g.O.length;
     if(g.aliases.length)negative++;
     for(const p of [2,3,7,31,101])for(let trial=0;trial<12;trial++){
       let state=12345+trial,rand=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%p;};
       let a=g.A.map(rand),b=g.B.map(rand),conv=new Map();
       // Explicit sparse three-dimensional group convolution: axial position
       // plus cyclic color layer. No reference product or dependency list used.
       for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){
         let x=g.A[i],y=g.B[j],z=key(x.x+y.x,x.y+y.y)+","+mod(g.tags[x.k]-g.tags[y.k],g.N);
         conv.set(z,mod((conv.get(z)||0)+a[i]*b[j],p));
       }
       for(let [i,j] of g.O){
         let ref=0;
         for(let k=0;k<f.k;k++){let x=g.A.findIndex(v=>v.i===i&&v.k===k),y=g.B.findIndex(v=>v.k===k&&v.j===j);if(x>=0&&y>=0)ref+=a[x]*b[y];}
         if((conv.get(key(i,j)+",0")||0)!==mod(ref,p))throw Error("dense mismatch");checks++;
       }
     }
   }
   rows.push({name:f.name,shape:[f.m,f.k,f.n],inputCells:[best.A.length,best.B.length],requested:best.O.length,requiredProducts:[...best.cert.got.values()].reduce((s,v)=>s+v.length,0),fullDenseProducts:f.m*f.k*f.n,unitShear:{layers:configs[0].N,tags:configs[0].tags,aliases:configs[0].aliases.length,volume:configs[0].volume},best:{shear:best.s,layers:best.N,tags:best.tags,volume:best.volume},frontier:configs.map(g=>[g.s,g.N,g.volume]),typedSpace:best.layers});
 }
 return {rows,checks,coefs,negative,configurations:fixtures.length*5};
}
console.log(JSON.stringify(run(),null,2));
