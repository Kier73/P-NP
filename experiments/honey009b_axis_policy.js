// HONEY-009B: independent placement of linear transformations.
// Run: node experiments/honey009b_axis_policy.js
// Mode bits 1,2,4: hoist A encoding, B encoding, output decoding.
// Mode 8: direct. Exact additive scalar-hop accounting on same local
// layered grid, no contention/memory/initial placement cost. Closed form
// selects each bit iff its saved arithmetic exceeds 3 extra scalar hops
// per affected link (output also needs 3 extra additions). Exhaustive
// cost cross-check against all 9 modes. Fixed 2x2 tiling, not new rank.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),mod=(x,p)=>(x%p+p)%p;
 const U=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],V=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],D=[[1,0,0,1,-1,0,1],[0,0,1,0,1,0,0],[0,1,0,1,0,0,0],[1,-1,1,0,0,1,0]];
 const linearCost=M=>M.reduce((s,row)=>s+row.filter(Boolean).length-1+ +(row.find(Boolean)<0),0);
 const [a,b,d]=[U,V,D].map(linearCost);
 function predict(r,s,t,mode){
  let tiles=r*s*t,x=r*s*(t-1),y=s*t*(r-1),z=r*t*(s-1);
  if(mode===8)return {mul:8*tiles,add:4*tiles+4*z,hops:4*(x+y+z)};
  let A=mode&1,B=mode&2,C=mode&4;
  return {mul:7*tiles,add:a*(A?r*s:tiles)+b*(B?s*t:tiles)+d*(C?r*t:tiles)+(C?7:4)*z,hops:(A?7:4)*x+(B?7:4)*y+(C?7:4)*z};
 }
 function execute(A,B,r,s,t,p,mode){
  let ct={mul:0,add:0,hops:0};
  const lin=(v,M)=>M.map(row=>{let acc=0,first=true;for(let i=0;i<row.length;i++)if(row[i]){if(first){acc=row[i]*v[i];if(row[i]<0)ct.add++;first=false;}else{acc+=row[i]*v[i];ct.add++;}}return mod(acc,p);});
  const mul=(x,y)=>{ct.mul++;return mod(x*y,p);},add=(x,y)=>{ct.add++;return mod(x+y,p);},send=v=>{ct.hops+=v.length;return v.slice();};
  let acc=Array(r*t);
  for(let k=s-1;k>=0;k--){
   let aa=rg(r).map(i=>mode&1&&mode!==8?lin(A[i*s+k],U):A[i*s+k]),bb=rg(t).map(j=>mode&2&&mode!==8?lin(B[k*t+j],V):B[k*t+j]),next=Array(r*t);
   for(let i=0;i<r;i++)for(let j=0;j<t;j++){
    let x=aa[i],y=bb[j],v;
    if(mode===8)v=rg(4).map(o=>add(mul(x[2*(o>>1)],y[o&1]),mul(x[2*(o>>1)+1],y[2+(o&1)])));
    else {if(!(mode&1))x=lin(x,U);if(!(mode&2))y=lin(y,V);v=x.map((z,h)=>mul(z,y[h]));if(!(mode&4))v=lin(v,D);}
    if(j<t-1)aa[i]=send(aa[i]);if(i<r-1)bb[j]=send(bb[j]);let pos=i*t+j;
    if(k<s-1){let prev=send(acc[pos]);v=v.map((z,h)=>add(z,prev[h]));}next[pos]=v;
   }acc=next;
  }
  if(mode&4&&mode!==8)acc=acc.map(v=>lin(v,D));
  let expected=predict(r,s,t,mode);if(Object.keys(ct).some(k=>ct[k]!==expected[k]))throw Error(JSON.stringify({ct,expected}));
  return acc;
 }
 let checks=0,executions=0,policyChecks=0,rows=[];
 for(let r of [1,2,3,5,8,16])for(let s of [1,2,4,7])for(let t of [1,3,6]){
  let counts=rg(9).map(mode=>predict(r,s,t,mode));
  for(let w of [1,4,16])for(let h of [0,0.25,1,1.5,1.75,2,4]){
   let score=c=>w*c.mul+c.add+h*c.hops;
   let bits=+(a>3*h)+2*+(b>3*h)+4*+(d>3+3*h),chosen=score(counts[bits])<score(counts[8])?bits:8;
   if(score(counts[chosen])!==Math.min(...counts.map(score)))throw Error("policy");policyChecks++;
  }
  let seed=1973,rand=p=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p;};
  for(let p of [2,7,101,65521]){
   let A=rg(r*s).map(()=>rg(4).map(()=>rand(p))),B=rg(s*t).map(()=>rg(4).map(()=>rand(p))),ref=execute(A,B,r,s,t,p,8);
   for(let mode=0;mode<9;mode++){let got=execute(A,B,r,s,t,p,mode);if(got.some((v,i)=>v.some((z,j)=>z!==ref[i][j])))throw Error("product");checks+=4*r*t;executions++;}
  }
  if(r===16&&s===7&&t===6)rows.push({r,s,t,counts,tradeoffs:[0,1,1.5,1.75,2].map(h=>({h,best:rg(9).reduce((a,b)=>4*counts[a].mul+counts[a].add+h*counts[a].hops<=4*counts[b].mul+counts[b].add+h*counts[b].hops?a:b)}))});
 }
 return {linearCosts:{a,b,d},checks,executions,policyChecks,rows};
}
console.log(JSON.stringify(run(),null,2));
