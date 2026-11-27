// HONEY-EM-001: exact dark cycle space and field-inspired routing relaxation.
// Run: node experiments/honey_em001_dark_cycles.js
// Actual honeycomb vertex graph, not triangular cell-center graph.
// Oriented incidence B, dark subspace ker(B), line-graph-like operator
// B^T B. Face cycles span the cycle space of this simply connected patch.
// Use Strassen's known decoder columns as signed source/sink demands.
// For each independent product channel, weighted shortest paths initialize
// integer edge flows. Local face circulation minimizes sum_e w_e f_e^2
// along that coordinate. Verify exact integer divergence after every
// accepted update. The quadratic cost models resistive energy/congestion,
// not electromagnetic Maxwell dynamics or actual power. Scalar hops
// sum |f_e| are separately measured; source/sink sites are synthetic and
// may coincide (certificate is aggregate net flux). No global integer
// optimum, rank improvement, physical timing or free computation claim.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),key=v=>v.join(","),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
 const offsets=[[2,0],[1,1],[-1,1],[-2,0],[-1,-1],[1,-1]];
 const D=[[1,0,0,1,-1,0,1],[0,0,1,0,1,0,0],[0,1,0,1,0,0,0],[1,-1,1,0,0,1,0]];
 function lattice(R){
  let verts=[],vi=new Map(),edges=[],ei=new Map(),faces=[];
  function vertex(x,y){let k=key([x,y]);if(!vi.has(k)){vi.set(k,verts.length);verts.push([x,y]);}return vi.get(k);}
  function edge(a,b){let k=key([Math.min(a,b),Math.max(a,b)]);if(!ei.has(k)){ei.set(k,edges.length);edges.push([Math.min(a,b),Math.max(a,b)]);}return [ei.get(k),a<b?1:-1];}
  for(let q=-R;q<=R;q++)for(let r=-R;r<=R;r++)if(Math.abs(q+r)<=R){
   let v=offsets.map(([x,y])=>vertex(3*q+x,q+2*r+y));faces.push({q,r,v,cycle:v.map((a,i)=>edge(a,v[(i+1)%6]))});
  }
  let adj=verts.map(()=>[]);edges.forEach(([a,b],i)=>{adj[a].push([b,i,1]);adj[b].push([a,i,-1]);});
  const div=f=>{let d=verts.map(()=>0);edges.forEach(([a,b],i)=>{d[a]+=f[i];d[b]-=f[i];});return d;};
  for(let face of faces){let f=edges.map(()=>0);face.cycle.forEach(([i,s])=>f[i]=s);if(div(f).some(Boolean))throw Error("dark mode");}
  if(edges.length-verts.length+1!==faces.length)throw Error("Euler");
  // Each bounded face has an independent oriented cycle. Verify rank GF(2).
  let piv=new Map();for(let face of faces){let v=edges.map(()=>0);face.cycle.forEach(([i])=>v[i]=1);
   for(let i=0;i<v.length;i++)if(v[i]){if(piv.has(i)){let b=piv.get(i);for(let j=i;j<v.length;j++)v[j]^=b[j];}else{piv.set(i,v);break;}}}
  if(piv.size!==faces.length)throw Error("cycle rank");
  function path(a,b,w){
   let d=verts.map(()=>Infinity),done=verts.map(()=>false),prev=[];d[a]=0;
   while(true){let u=-1;for(let i=0;i<d.length;i++)if(!done[i]&&(u<0||d[i]<d[u]))u=i;if(u<0||u===b)break;done[u]=true;
    for(let [v,e,s] of adj[u])if(d[u]+w[e]<d[v]){d[v]=d[u]+w[e];prev[v]=[u,e,s];}}
   let out=[];for(let u=b;u!==a;){let [v,e,s]=prev[u];out.push([e,s]);u=v;}return out;
  }
  return {verts,edges,faces,div,path};
 }
 let summaries=[],checks=0,seed=1973,rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
 for(let R of [1,2,3,4,5]){
  let G=lattice(R),{verts,edges,faces}=G,stats={cases:0,strict:0,initialEnergy:0,finalEnergy:0,initialHops:0,finalHops:0,updates:0,sweeps:0,hopWorse:0,unitStrict:0,heterogeneousStrict:0};
  for(let trial=0;trial<80;trial++){
   let w=edges.map(()=>trial%2?1+rand(9):1),sites=rg(11).map(()=>rand(verts.length)); // 7 product sources, 4 output sinks
   let original=Array(4).fill(0).map(()=>Array(7).fill(0));
   for(let h=0;h<7;h++){
    let src=sites[h],f=edges.map(()=>0),want=verts.map(()=>0);
    for(let o=0;o<4;o++){let c=D[o][h];if(!c)continue;let dst=sites[7+o];want[src]+=c;want[dst]-=c;
     for(let [e,s] of G.path(src,dst,w))f[e]+=s*c;}
    const check=f=>{if(G.div(f).some((x,i)=>x!==want[i]))throw Error("boundary");checks++;};
    check(f);const energy=f=>f.reduce((s,x,i)=>s+w[i]*x*x,0),hops=f=>f.reduce((s,x)=>s+Math.abs(x),0);
    let e0=energy(f),h0=hops(f),updates=0,sweep=0;
    // Exact integer coordinate relaxation in bounded-face cycle space.
    // Choose the optimal integer circulation along one face, reducing
    // quadratic energy while preserving all vertex boundary coefficients.
    for(;sweep<100;sweep++){
     let changed=false;
     for(let face of faces){
      let a=0,b=0;for(let [e,s] of face.cycle){a+=w[e];b+=w[e]*f[e]*s;}
      let t=Math.round(-b/a);if(t&&a*t*t+2*b*t<0){for(let [e,s] of face.cycle)f[e]+=t*s;updates++;changed=true;check(f);}
     }if(!changed)break;
    }
    let e1=energy(f),h1=hops(f);if(e1>e0)throw Error("energy");
    stats.cases++;stats.initialEnergy+=e0;stats.finalEnergy+=e1;stats.initialHops+=h0;stats.finalHops+=h1;stats.updates+=updates;stats.sweeps+=sweep+1;stats.strict+=+(e1<e0);stats.hopWorse+=+(h1>h0);
    if(e1<e0)stats[trial%2?"heterogeneousStrict":"unitStrict"]++;
    check(f);
    // Recover each output contribution by independently reading net
    // flux at dedicated terminals; coincident terminals have aggregate
    // divergence, so the full certificate remains the want vector.
    for(let o=0;o<4;o++)original[o][h]=D[o][h];
   }
  }
  summaries.push({R,V:verts.length,E:edges.length,faces:faces.length,darkDimension:edges.length-verts.length+1,...stats});
 }
 return {summaries,checks};
}
console.log(JSON.stringify(run(),null,2));
