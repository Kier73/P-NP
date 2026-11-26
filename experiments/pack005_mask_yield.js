// PACK-005B: characterize the diagonal blocks of cross-talk-free masks.
// Run: node experiments/pack005_mask_yield.js
// A target survives if every coefficient row of its weighted diagonal
// block equals a common nonzero scalar times its unweighted block.
// Each target may be independently rescaled by the inverse scalar.
// Cross-block constraints include ALL original balanced targets.
// Projective masks enumerate every nonzero kernel direction for nullity <= 3.
// This tests only scalar weighting of fixed source-product copies, not
// changes of encoders, decoders, supports, or actual scalar rank.
// Source: https://arxiv.org/html/2610.28627v2 sections 3.1-3.2.
function run(){
 const mod=(x,p)=>(x%p+p)%p, rg=n=>Array.from({length:n},(_,i)=>i);
 function basis(n,p){
   let rows=new Map();
   function add(v){v=v.map(x=>mod(x,p));for(let j=0;j<n;j++){if(!v[j])continue;if(rows.has(j)){let b=rows.get(j),k=v[j];for(let i=j;i<n;i++)v[i]=mod(v[i]-k*b[i],p);}else{let k=1;while(mod(k*v[j],p)!==1)k++;rows.set(j,v.map(x=>mod(x*k,p)));return;}}}
   function kernel(){return rg(n).filter(j=>!rows.has(j)).map(j=>{let v=rg(n).map(i=>+(i===j));for(let i=n-1;i>=0;i--)if(rows.has(i)){let r=rows.get(i);v[i]=mod(-r.slice(i+1).reduce((s,x,k)=>s+x*v[i+1+k],0),p);}return v;});}
   return {add,rows,kernel};
 }
 function local(c,a,b,t,p){
   let s=a+b-1,m=c+2,last=m-1,B=rg(m).map(()=>rg(m).map(()=>basis(c,p)));
   for(let k=0;k<m;k++)for(let q=0;q<(k===last?s:b);q++)for(let l=0;l<a;l++){
     let outputs=rg(c).map(r=>{
       let W=rg(c).map(()=>Array(s+t).fill(0));
       if(k===last){if(Math.floor(q/t)===r)W[r][l+b+q%t]++;}
       else {if(k===r)W[r][l+q]++;if(k===r+1)W[r][l+t+q]--;}
       let sum=Array(s+c*t).fill(0);
       for(let j=0;j<c;j++)for(let v=0;v<s+t;v++)sum[j*t+v]+=W[j][v];
       let Z=[sum.slice(0,s)];
       for(let j=0;j<c;j++)Z.push(rg(s).map(v=>(Z[j][v+t]||0)-(W[j][v+t]||0)));
       Z.push(sum.slice(s,s+b));return Z;
     });
     for(let i=0;i<m;i++)for(let o=0;o<(i===last?b:s);o++){
       let v=outputs.map(Z=>Z[i][o]),z=mod(v.reduce((s,x)=>s+x,0),p);
       if(i===k&&z!==+(o===(k===last?l+q-a+1:l+q)))throw Error("diag");
       if(i!==k&&z&&(k!==last||i===last))throw Error("leakage");
       B[i][k].add(v);
     }
   }
   return B.map(R=>R.map(B=>[...B.rows.values()]));
 }
 const dot=(a,b,p)=>mod(a.reduce((v,x,i)=>v+x*b[i],0),p);
 function test(c,a,b,t,p,d){
   let m=c+2,last=m-1,n=c**(2*d),R=local(c,a,b,t,p);
   let words=[[]];for(let j=0;j<2*d;j++)words=words.flatMap(w=>rg(m).map(k=>[...w,k]));
   words=words.filter(w=>w.filter((k,j)=>j<d?k!==last:k===last).length===d);
   function block(i,k){
     let product=[[1]];
     for(let j=0;j<2*d;j++){let rows=j<d?R[words[i][j]][words[k][j]]:R[words[k][j]][words[i][j]];
       product=product.flatMap(v=>rows.map(r=>v.flatMap(x=>r.map(y=>mod(x*y,p)))));if(!product.length)break;}
     return product;
   }
   const one=Array(n).fill(1),C=basis(n,p);
   outer:for(let i=0;i<words.length;i++)for(let k=0;k<words.length;k++)if(i!==k){
     for(let v of block(i,k)){if(dot(v,one,p))throw Error("cross");C.add(v);if(C.rows.size===n-1)break outer;}
   }
   const K=C.kernel(),diag=words.map((_,i)=>block(i,i));
   // Classify all masks in low-dimensional kernel up to nonzero global scaling.
   let masks=[];
   if(K.length<=3){
     for(let q=1;q<p**K.length;q++){
       let coeff=rg(K.length).map(i=>Math.floor(q/p**i)%p);
       if(coeff.find(Boolean)!==1)continue;
       let lambda=rg(n).map(i=>mod(coeff.reduce((s,x,j)=>s+x*K[j][i],0),p));
       let good=0,zero=0,bad=0,scales=[];
       for(let rows of diag){
         let anchor=rows.find(v=>dot(v,one,p)!==0);
         if(!anchor)throw Error("zero target");
         let base=dot(anchor,one,p),scale=0;
         while(mod(scale*base,p)!==dot(anchor,lambda,p))scale++;
         if(rows.some(v=>dot(v,lambda,p)!==mod(scale*dot(v,one,p),p)))bad++;
         else if(scale===0)zero++;
         else {good++;scales.push(scale);}
       }
       masks.push({lambda,active:lambda.filter(Boolean).length,good,zero,bad,uniformGood:scales.every(x=>x===scales[0])});
     }
   }
   let full=masks.filter(m=>m.good===words.length),sparse=masks.filter(m=>m.active<n);
   let frontier=sparse.sort((x,y)=>y.good/x.active-x.good/y.active)[0]||null;
   return {c,a,b,t,p,d,n,targets:words.length,nullity:K.length,kernel:K,fullMasks:full.length,minFullSources:full.length?Math.min(...full.map(m=>m.active)):null,bestSparse:frontier,masks:K.length>1?masks:[]};
 }
 let out=[];
 for(let p of [2,3,5,17])for(let [c,a,b,t,d] of [[2,2,2,3,1],[2,2,2,3,2],[2,3,2,3,1],[2,4,3,5,1],[2,2,2,4,1],[3,2,2,2,1],[3,2,2,3,1],[3,2,2,4,1],[4,2,2,3,1]])out.push(test(c,a,b,t,p,d));
 return out;
}
console.log(JSON.stringify(run(),null,2));
