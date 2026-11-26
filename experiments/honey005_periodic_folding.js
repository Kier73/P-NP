// HONEY-005: periodic folding of negative-space honeycomb layers.
// Run: node experiments/honey005_periodic_folding.js
// Search axial periods p>=m,q>=n and shears 1..3. Color the inner-index
// conflict graph after periodic wrap. Exact min coloring for toy sizes.
// All pairs independently certified, including wrap-around aliases.
// Encoders sum colliding cells; tests use independent sparse convolution
// of encoded maps and ordinary matrix multiplication reference.
// Volume p*q*L is the ambient group order, not measured arithmetic cost.
// FFT over a splitting field could use that many pointwise variable
// products, plus transforms; characteristic dividing group order needs
// another convolution method. Dense square baseline remains n^3.
// No claim of improved dense exponent.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),mod=(x,m)=>(x%m+m)%m,key=(x,y)=>`${x},${y}`;
 const fixtures=[
 ["dense 2",2,2,2],["dense 3",3,3,3],["dense 4",4,4,4],["dense 5",5,5,5],["rectangle",2,5,3],
 ["uneven",3,4,5,(i,k)=>k<=i+1,(k,j)=>j<5-k],
 ["triangle",4,4,4,(i,k)=>i<=k,(k,j)=>k<=j],
 ["band",5,5,5,(i,k)=>Math.abs(i-k)<=1,(k,j)=>Math.abs(k-j)<=1],
 ["corner",4,4,4,null,null,(i,j)=>i===0&&j===3],
 ["diagonal",4,4,4,null,null,(i,j)=>i===j],
 ["ragged",5,6,3,(i,k)=>k===i||k===(i+2)%6,(k,j)=>(k+j)%3===0,(i,j)=>(i+j)%2===0]
 ];
 function colors(adj){
  let k=adj.length,order=rg(k).sort((a,b)=>adj[b].size-adj[a].size),v=Array(k).fill(-1);
  function go(i,n){if(i===k)return true;let x=order[i];for(let c=0;c<n;c++){if([...adj[x]].some(y=>v[y]===c))continue;v[x]=c;if(go(i+1,n))return true;v[x]=-1;}return false;}
  for(let n=1;n<=k;n++)if(go(0,n))return {n,v:v.slice()};
 }
 let rows=[],tested=0,certified=0,checks=0;
 for(const [name,m,k,n,as,bs,os] of fixtures){
  let A=rg(m).flatMap(i=>rg(k).filter(t=>!as||as(i,t)).map(t=>[i,t])),B=rg(k).flatMap(t=>rg(n).filter(j=>!bs||bs(t,j)).map(j=>[t,j])),O=rg(m).flatMap(i=>rg(n).filter(j=>!os||os(i,j)).map(j=>[i,j]));
  let best=null,unit=null;
  for(let p=m;p<=m+2*(k-1);p++)for(let q=n;q<=n+2*(k-1);q++)for(let shear=1;shear<=3;shear++){
   let wanted=new Set(O.map(([i,j])=>key(i,j))),adj=rg(k).map(()=>new Set());
   for(let [i,t] of A)for(let [l,j] of B){
     if(t===l)continue;let d=shear*(l-t),x=mod(i+d,p),y=mod(j+d,q);
     if(wanted.has(key(x,y))){adj[t].add(l);adj[l].add(t);}
   }
   let {n:L,v}=colors(adj),volume=p*q*L;
   tested++;
   // Independent exact coefficient verifier: each admitted pair contributes
   // precisely to its required output, if any. No numerical cancellation.
   for(let [i,t] of A)for(let [l,j] of B){
     let d=shear*(l-t),observed=mod(v[t]-v[l],L)===0&&wanted.has(key(mod(i+d,p),mod(j+d,q)));
     let expected=t===l&&wanted.has(key(i,j));
     if(observed!==expected)throw Error("coefficient");
     certified++;
   }
   let c={p,q,shear,L,tags:v,volume};
   if(p===m&&q===n&&shear===1)unit=c;
   if(!best||volume<best.volume)best=c;
  }
  // Test folded convolution with explicit collisions summed in input
  // encoding. Each output coefficient is compared against ordinary MM.
  for(let prime of [2,7,31,101])for(let trial=0;trial<20;trial++){
    let seed=1973+trial,rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%prime;};
    let a=A.map(rand),b=B.map(rand),{p,q,shear,L,tags}=best;
    let encode=(list,values,left)=>{let map=new Map();list.forEach(([i,j],idx)=>{let x=left?i-shear*j:shear*i,y=left?-shear*j:j+shear*i,t=left?tags[j]:-tags[i],z=[mod(x,p),mod(y,q),mod(t,L)].join(",");map.set(z,mod((map.get(z)||0)+values[idx],prime));});return map;};
    let F=encode(A,a,true),G=encode(B,b,false),H=new Map();
    for(let [x,u] of F)for(let [y,v] of G){let s=x.split(",").map(Number),t=y.split(",").map(Number),z=[mod(s[0]+t[0],p),mod(s[1]+t[1],q),mod(s[2]+t[2],L)].join(",");H.set(z,mod((H.get(z)||0)+u*v,prime));}
    for(let [i,j] of O){let ref=0;for(let t=0;t<k;t++){let x=A.findIndex(v=>v[0]===i&&v[1]===t),y=B.findIndex(v=>v[0]===t&&v[1]===j);if(x>=0&&y>=0)ref+=a[x]*b[y];}if((H.get([i,j,0].join(","))||0)!==mod(ref,prime))throw Error("reference");checks++;}
  }
  rows.push({name,shape:[m,k,n],requested:O.length,unit,best,denseBaseline:m*k*n});
 }
 return {rows,tested,certified,checks};
}
console.log(JSON.stringify(run(),null,2));
