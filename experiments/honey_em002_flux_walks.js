// HONEY-EM-002: exact pi-flux dark transfer in signed honeycomb walks.
// Run: node experiments/honey_em002_flux_walks.js
// Real signed adjacency H is a discrete tight-binding model, not a
// full Maxwell solver. Face flux is the product of edge signs. For a
// connected simply connected patch, face signs specify the gauge class.
// Enumerate all 2^F flux patterns on 1 and 7 hexagons. A pair a,b is dark
// iff (H^k)_{ba}=0 for k=0..N-1 (Cayley-Hamilton gives all powers).
// BigInt exact signed walk counts. Shortest-distance moment is an early
// screening heuristic; report its false positives. Perturb one edge
// magnitude in the single pi-flux ring as a negative control.
// Darkness is transfer isolation, not bilinear rank compression.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),key=(x,y)=>`${x},${y}`;
 const offs=[[2,0],[1,1],[-1,1],[-2,0],[-1,-1],[1,-1]];
 function graph(R){
  let vs=[],vm=new Map(),es=[],em=new Map(),fs=[];
  function vert(x,y){let k=key(x,y);if(!vm.has(k)){vm.set(k,vs.length);vs.push([x,y]);}return vm.get(k);}
  function edge(a,b){let k=key(Math.min(a,b),Math.max(a,b));if(!em.has(k)){em.set(k,es.length);es.push([a,b]);}return em.get(k);}
  for(let q=-R;q<=R;q++)for(let r=-R;r<=R;r++)if(Math.abs(q+r)<=R){let v=offs.map(([x,y])=>vert(3*q+x,q+2*r+y));fs.push(v.map((a,i)=>edge(a,v[(i+1)%6])));}
  let rows=fs.map((f,i)=>({v:f.reduce((x,e)=>x^(1n<<BigInt(e)),0n),rhs:1<<i})),piv=[];
  for(let e=0;e<es.length;e++){let i=piv.length,j=rows.findIndex((r,j)=>j>=i&&((r.v>>BigInt(e))&1n));if(j<0)continue;[rows[i],rows[j]]=[rows[j],rows[i]];for(let k=0;k<rows.length;k++)if(k!==i&&((rows[k].v>>BigInt(e))&1n)){rows[k].v^=rows[i].v;rows[k].rhs^=rows[i].rhs;}piv.push(e);}
  if(piv.length!==fs.length)throw Error("face rank");
  const parity=x=>{let p=0;while(x){x&=x-1;p^=1;}return p;};
  function weights(flux){let w=es.map(()=>1);piv.forEach((e,i)=>w[e]=parity(rows[i].rhs&flux)?-1:1);if(fs.some((f,i)=>f.reduce((x,e)=>x*w[e],1)!==(((flux>>i)&1)?-1:1)))throw Error("flux");return w;}
  let dist=vs.map((_,a)=>{let d=vs.map(()=>Infinity);d[a]=0;let queue=[a];for(let i=0;i<queue.length;i++){let u=queue[i];for(let [x,y] of es){let v=x===u?y:y===u?x:-1;if(v>=0&&d[v]===Infinity){d[v]=d[u]+1;queue.push(v);}}}return d;});
  return {vs,es,fs,weights,dist};
 }
 function analyze(G,w){
  const N=G.vs.length,edges=G.es.map(([a,b],e)=>[a,b,BigInt(w[e])]);
  let early=0,dark=0,falsePos=0,checked=0,pairs=[];
  for(let a=0;a<N;a++){
   let v=rg(N).map(i=>BigInt(i===a)),alive=rg(N).map(i=>i!==a),first=rg(N).map(()=>false);
   for(let k=0;k<N;k++){
    for(let b=a+1;b<N;b++){if(k===G.dist[a][b])first[b]=v[b]===0n;if(v[b])alive[b]=false;checked++;}
    let u=rg(N).map(()=>0n);for(let [x,y,s] of edges){u[x]+=s*v[y];u[y]+=s*v[x];}v=u;
   }
   for(let b=a+1;b<N;b++){early+=+first[b];dark+=+alive[b];falsePos+=+(first[b]&&!alive[b]);if(alive[b])pairs.push([a,b]);}
  }
  return {early,dark,falsePos,checked,pairs};
 }
 let rows=[];
 for(let R of [0,1]){
  let G=graph(R),hist={},stats={early:0,dark:0,falsePos:0,checked:0},best=null,zero=null,broken=null;
  for(let flux=0;flux<1<<G.fs.length;flux++){
   let w=G.weights(flux),a=analyze(G,w);
   for(let k of Object.keys(stats))stats[k]+=a[k];
   hist[a.dark]=(hist[a.dark]||0)+1;
   if(!flux)zero=a;
   if(!best||a.dark>best.dark)best={flux,...a};
  }
  if(R===0){let w=G.weights(1);w[0]*=2;broken=analyze(G,w);}
  rows.push({R,vertices:G.vs.length,edges:G.es.length,faces:G.fs.length,fluxPatterns:1<<G.fs.length,...stats,hist,zeroFluxDark:zero.dark,best:{flux:best.flux,dark:best.dark,pairs:best.pairs},brokenSymmetry:broken});
 }
 return rows;
}
console.log(JSON.stringify(run(),null,2));
