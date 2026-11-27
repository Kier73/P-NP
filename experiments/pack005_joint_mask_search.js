// PACK-005C: exact joint binary source-mask and target-subset search.
// Run: node experiments/pack005_joint_mask_search.js
// For each nonempty binary source mask, classify each diagonal as an
// invertible scalar multiple of its original bilinear map. Form an
// undirected conflict graph for surviving targets using the actual
// off-diagonal coefficient maps; maximum independent set is solved
// exactly by branch and bound. Zero discarded inputs and project outputs.
// This is exhaustive over binary masks and target subsets for d=1,
// not arbitrary encoders/decoders/field weights or scalar rank.
// Effort compression uses Pass's interval-effort metric (s/(s+t))^2.
// Source: https://arxiv.org/html/2610.28627v2
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),mod=(x,p)=>(x%p+p)%p;
 function local(c,a,b,t,p){
  const s=a+b-1,m=c+2,last=m-1, R=rg(m).map(()=>rg(m).map(()=>new Map()));
  for(let k=0;k<m;k++)for(let q=0;q<(k===last?s:b);q++)for(let l=0;l<a;l++){
   let outputs=rg(c).map(r=>{
    let W=rg(c).map(()=>Array(s+t).fill(0));
    if(k===last){if(Math.floor(q/t)===r)W[r][l+b+q%t]++;}
    else{if(k===r)W[r][l+q]++;if(k===r+1)W[r][l+t+q]--;}
    let sum=Array(s+c*t).fill(0);
    for(let j=0;j<c;j++)for(let z=0;z<s+t;z++)sum[j*t+z]+=W[j][z];
    let Z=[sum.slice(0,s)];
    for(let j=0;j<c;j++)Z.push(rg(s).map(z=>(Z[j][z+t]||0)-(W[j][z+t]||0)));
    Z.push(sum.slice(s,s+b));return Z;
   });
   for(let i=0;i<m;i++)for(let o=0;o<(i===last?b:s);o++){
    let v=outputs.map(Z=>mod(Z[i][o],p));if(v.some(Boolean))R[i][k].set(v.join(","),v);
   }
  }
  return R.map(row=>row.map(M=>[...M.values()]));
 }
 function test(c,a,b,t,p){
  const s=a+b-1,last=c+1,n=c*c,R=local(c,a,b,t,p),words=rg(c+2).flatMap(i=>rg(c+2).map(j=>[i,j])).filter(([i,j])=>(i===last)===(j===last)),w=words.length;
  const rows=words.map(([i,j])=>words.map(([k,l])=>R[i][k].flatMap(v=>R[l][j].map(u=>v.flatMap(x=>u.map(y=>mod(x*y,p)))))));
  const one=Array(n).fill(1),dot=(v,u)=>mod(v.reduce((x,y,k)=>x+y*u[k],0),p);
  const expected=rows.map((row,i)=>row[i].map(v=>dot(v,one)));
  const base=expected.map(e=>e.findIndex(Boolean));
  const all=(1<<n)-1;
  function evaluate(mask){
    let u=rg(n).map(i=>(mask>>i)&1),active=u.reduce((x,y)=>x+y,0),valid=0;
    for(let i=0;i<w;i++){
      let sc=dot(rows[i][i][base[i]],u),orig=expected[i][base[i]],scale=0;
      while(mod(scale*orig,p)!==sc)scale++;
      if(scale&&rows[i][i].every((v,z)=>dot(v,u)===mod(scale*expected[i][z],p)))valid|=1<<i;
    }
    let adj=rg(w).map(()=>0);
    for(let i=0;i<w;i++)if(valid>>i&1)for(let j=i+1;j<w;j++)if(valid>>j&1){
      if(rows[i][j].some(v=>dot(v,u))||rows[j][i].some(v=>dot(v,u))){adj[i]|=1<<j;adj[j]|=1<<i;}
    }
    function pop(x){let n=0;while(x){x&=x-1;n++;}return n;}
    let best=0,chosen=0;
    function dfs(left,take,k){
      if(k+pop(left)<=best)return;
      if(!left){best=k;chosen=take;return;}
      let pivot=-1,degree=-1;
      for(let i=0;i<w;i++)if(left>>i&1){let d=pop(adj[i]&left);if(d>degree){degree=d;pivot=i;}}
      if(!degree){best=k+pop(left);chosen=take|left;return;}
      let rem=left&~(1<<pivot);
      dfs(rem&~adj[pivot],take|1<<pivot,k+1);
      dfs(rem,take,k);
    }
    dfs(valid,0,0);
    return {mask,active,targets:best,words:words.filter((_,i)=>chosen>>i&1),ratio:best/active,effortCompression:(best/active)*(s/(s+t))**2};
  }
  const bestBySource=new Map();
  for(let mask=1;mask<=all;mask++){
   let v=evaluate(mask),old=bestBySource.get(v.active);
   if(!old||old.targets<v.targets)bestBySource.set(v.active,v);
  }
  const frontier=[...bestBySource.values()].sort((a,b)=>a.active-b.active), best=frontier.reduce((a,b)=>a.ratio>=b.ratio?a:b);
  if(frontier[n-1].targets!==w)throw Error("baseline failure");
  return {c,a,b,t,p,w,n,masks:all,baseline:w/n,best,frontier:frontier.map(v=>[v.active,v.targets])};
 }
 let rows=[];
 for(let p of [2,3,5,17])for(let [c,a,b,t] of [[2,2,2,3],[2,3,2,3],[2,4,3,5],[3,2,2,2],[3,2,2,3],[3,3,3,3],[3,4,3,3]])rows.push(test(c,a,b,t,p));
 return rows;
}
console.log(JSON.stringify(run(),null,2));
