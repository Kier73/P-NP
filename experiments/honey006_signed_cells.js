// HONEY-006: signed seven-cell cancellation and exact binary local synthesis.
// Run: node experiments/honey006_signed_cells.js
// The dense seven-product certificate is classical Strassen, not a new
// rank result. Apply all 8 row/inner/column swaps, prune certified zeros
// and unrequested outputs. All 16^3 combinations of 2x2 input/output masks.
// Additional GF(2)-only rank-one span synthesis: enumerate outer products
// inside the output row space, attain the flattening lower bound iff
// they span it. Coefficient tests independent of candidate selection.
// Operation counts include linear additions/subtractions (unit signs);
// no runtime or exponent claim. No reliance on numerical input zeros.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),pop=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
 const U=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]];
 const V=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]];
 const D=[[1,0,0,1,0,0,0].map((x,i)=>i===4?-1:i===6?1:x),[0,0,1,0,1,0,0],[0,1,0,1,0,0,0],[1,-1,1,0,0,1,0]];
 function span(vs){let B=Array(16).fill(0),r=0;function reduce(v){for(let i=15;i>=0;i--)if(v>>i&1&&B[i])v^=B[i];return v;}function add(v){v=reduce(v);if(!v)return false;let i=31-Math.clz32(v);B[i]=v;r++;return true;}vs.forEach(add);return {reduce,add,rank:()=>r};}
 const outer=(u,v)=>rg(4).reduce((w,i)=>w|((u>>i&1)?v<<(4*i):0),0);
 function raw(am,bm,om,method,perm=[0,0,0]){
   const [ri,ki,cj]=perm, ai=rg(4).map(x=>((x>>1)^ri)*2+((x&1)^ki)),bi=rg(4).map(x=>((x>>1)^ki)*2+((x&1)^cj)),oi=rg(4).map(x=>((x>>1)^ri)*2+((x&1)^cj));
   let cells=[];
   if(method==="strassen"){
    for(let h=0;h<7;h++){
     let u=Array(4).fill(0),v=u.slice(),d=u.slice();
     for(let x=0;x<4;x++){if(am>>ai[x]&1)u[ai[x]]=U[h][x];if(bm>>bi[x]&1)v[bi[x]]=V[h][x];if(om>>oi[x]&1)d[oi[x]]=D[x][h];}
     if(u.some(Boolean)&&v.some(Boolean)&&d.some(Boolean))cells.push({u,v,d});
    }
   }else for(let i=0;i<2;i++)for(let k=0;k<2;k++)for(let j=0;j<2;j++){
    let a=i*2+k,b=k*2+j,o=i*2+j;if((am>>a&1)&&(bm>>b&1)&&(om>>o&1))cells.push({u:rg(4).map(x=>+(x===a)),v:rg(4).map(x=>+(x===b)),d:rg(4).map(x=>+(x===o))});
   }
   return cells;
 }
 function target(am,bm,om){return raw(am,bm,om,"direct").reduce((rows,{u,v,d})=>rows.map((r,i)=>r^(d[i]?outer(u.reduce((s,x,j)=>s|(x<<j),0),v.reduce((s,x,j)=>s|(x<<j),0)):0)),[0,0,0,0]);}
 function verify(cells,am,bm,om,p){
   for(let o=0;o<4;o++)for(let a=0;a<4;a++)for(let b=0;b<4;b++){
    let expected=+(Boolean(am>>a&1)&&Boolean(bm>>b&1)&&Boolean(om>>o&1)&&(a&1)===(b>>1)&&(a>>1)===(o>>1)&&(b&1)===(o&1));
    let got=cells.reduce((s,c)=>s+c.u[a]*c.v[b]*c.d[o],0);
    if((got-expected)%p)throw Error(JSON.stringify({am,bm,om,p,o,a,b,got,expected}));
   }
 }
 function synth(am,bm,om){
   let rows=target(am,bm,om),W=span(rows),rank=W.rank(),terms=[],Q=span([]);
   for(let u=am;u;u=(u-1)&am)for(let v=bm;v;v=(v-1)&bm){
    let w=outer(u,v);if(!W.reduce(w)&&Q.add(w))terms.push({u,v,w});
   }
   if(Q.rank()!==rank)return null;
   const coeff=rows.map(w=>{for(let s=0;s<1<<rank;s++)if(terms.reduce((a,t,i)=>a^((s>>i&1)?t.w:0),0)===w)return s;throw Error("span");});
   return terms.map(({u,v},i)=>({u:rg(4).map(j=>u>>j&1),v:rg(4).map(j=>v>>j&1),d:coeff.map(x=>x>>i&1)}));
 }
 function cost(cells){let adds=cells.reduce((s,c)=>s+c.u.filter(Boolean).length+c.v.filter(Boolean).length-2,0)+rg(4).reduce((s,o)=>s+Math.max(0,cells.filter(c=>c.d[o]).length-1),0);return {mul:cells.length,adds,total:cells.length+adds};}
 let counts={cases:0,coefficients:0,rankOptimal:0,synthBetter:0,permutedBetter:0,allFieldGain:0},hist={},examples=[],dense;
 for(let am=0;am<16;am++)for(let bm=0;bm<16;bm++)for(let om=0;om<16;om++){
  let direct=raw(am,bm,om,"direct"),base=raw(am,bm,om,"strassen"),best=base;
  for(let s=0;s<8;s++){let c=raw(am,bm,om,"strassen",[s&1,s>>1&1,s>>2&1]);if(c.length<best.length||c.length===best.length&&cost(c).adds<cost(best).adds)best=c;}
  for(let p of [2,3,5,31,101])verify(best,am,bm,om,p);
  let all=best.length<direct.length?best:direct, syn=synth(am,bm,om),gf2=all;
  if(syn){verify(syn,am,bm,om,2);counts.rankOptimal++;if(syn.length<gf2.length){gf2=syn;counts.synthBetter++;if(examples.length<6)examples.push({am,bm,om,direct:cost(direct),strassen:cost(best),synth:cost(syn),certificate:syn});}}
  if(best.length<base.length)counts.permutedBetter++;
  if(all.length<direct.length)counts.allFieldGain++;
  counts.cases++;counts.coefficients+=5*64+(syn?64:0);
  let gain=direct.length-gf2.length;hist[gain]=(hist[gain]||0)+1;
  if(am===15&&bm===15&&om===15)dense={direct:cost(direct),signed:cost(best),rankOneSpanAttained:!!syn};
 }
 // Fixed Strassen certificate over integers: each forbidden coefficient
 // has signed path sum zero. Count actual nonzero and canceled paths.
 const cells=raw(15,15,15,"strassen");let paths=0,canceledMonomials=0,cancelPaths=0;
 for(let o=0;o<4;o++)for(let a=0;a<4;a++)for(let b=0;b<4;b++){
  let v=cells.map(c=>c.u[a]*c.v[b]*c.d[o]).filter(Boolean);paths+=v.length;if(v.length&&v.reduce((s,x)=>s+x,0)===0){canceledMonomials++;cancelPaths+=v.length;}
 }
 return {counts,hist,dense,paths,canceledMonomials,cancelPaths,examples};
}
console.log(JSON.stringify(run(),null,2));
