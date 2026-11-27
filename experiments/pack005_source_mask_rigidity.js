// PACK-005: source-mask rigidity of Pass's balanced primal/dual tensor.
// Run with node experiments/pack005_source_mask_rigidity.js.
// Theorem 3.1 encoding/decoding at eta=1, coefficient-by-coefficient.
// For each target input/output block pair, collect the span of the vector
// of contributions from the c individual source products, over all left,
// right and output coefficient indices. Tensor these local spans, using
// transposed blocks in dual positions. Require every cross-target row to
// annihilate a mask lambda of length c^(2d). All-ones lies in the kernel by
// grade triangularity. A rank of n-1 proves no other masks exist.
// A larger kernel is only a cross-talk certificate, not proof of correct
// diagonal blocks or of a packing with fewer operations. No extra sources.
// Source: https://arxiv.org/html/2610.28627v2 sections 3.1-3.2.
function run(){
 const mod=(x,p)=>(x%p+p)%p;
 function basis(n,p){
   const rows=new Map();
   function add(v){v=v.map(x=>mod(x,p));for(let j=0;j<n;j++){if(!v[j])continue;if(rows.has(j)){const b=rows.get(j),k=v[j];for(let i=j;i<n;i++)v[i]=mod(v[i]-k*b[i],p);}else{let k=1;while(mod(k*v[j],p)!==1)k++;v=v.map(x=>mod(x*k,p));rows.set(j,v);return true;}}return false;}
   return {add,rows};
 }
 const range=n=>Array.from({length:n},(_,i)=>i);
 function local(c,a,b,t,p){
   const s=a+b-1, m=c+2, last=c+1, lens=range(m).map(i=>i===last?s:b), outs=range(m).map(i=>i===last?b:s);
   const at=(v,j)=>v[j]||0;
   function decode(W){
     let sum=Array(s+c*t).fill(0);
     for(let j=0;j<c;j++)for(let k=0;k<s+t;k++)sum[j*t+k]+=W[j][k];
     const Z=[sum.slice(0,s)];
     for(let j=0;j<c;j++)Z.push(range(s).map(k=>at(Z[j],k+t)-at(W[j],k+t)));
     Z.push(sum.slice(s,s+b));return Z;
   }
   const bs=range(m).map(i=>range(m).map(k=>basis(c,p)));
   const leakage=range(m).map(()=>range(m).map(()=>false));
   let checks=0;
   for(let k=0;k<m;k++)for(let q=0;q<lens[k];q++)for(let l=0;l<a;l++){
     const contributions=[];
     for(let r=0;r<c;r++){
       let W=range(c).map(()=>Array(s+t).fill(0));
       if(k===last){if(Math.floor(q/t)===r)W[r][l+b+q%t]+=1;}
       else{if(k===r)W[r][l+q]+=1;if(k===r+1)W[r][l+t+q]-=1;}
       contributions.push(decode(W));
     }
     for(let i=0;i<m;i++)for(let o=0;o<outs[i];o++){
       let row=contributions.map(Z=>mod(Z[i][o],p)), sum=mod(row.reduce((x,y)=>x+y,0),p);
       if(i===k){let expected=+(o===(k===last?l+q-(a-1):l+q));if(sum!==expected)throw Error("diagonal mismatch");}
       else if(sum){if(k!==last||i===last)throw Error("wrong leakage direction");leakage[i][k]=true;}
       bs[i][k].add(row);checks++;
     }
   }
   return {rows:bs.map(z=>z.map(B=>[...B.rows.values()])),leakage,checks};
 }
 const kron=(a,b,p)=>a.flatMap(x=>b.map(y=>mod(x*y,p)));
 function test(c,a,b,t,p,d){
   let m=c+2,last=c+1,n=c**(2*d),L=local(c,a,b,t,p);
   let words=[[]];for(let j=0;j<2*d;j++)words=words.flatMap(w=>range(m).map(k=>[...w,k]));
   words=words.filter(w=>w.reduce((h,k,j)=>h+ +(j<d?k!==last:k===last),0)===d);
   let B=basis(n,p),pairs=0,rows=0,allPairs=words.length*(words.length-1);
   // Tensor of local source-contribution spaces; dual swaps input/output indices.
   outer:for(let i=0;i<words.length;i++)for(let k=0;k<words.length;k++){
     if(i===k)continue;pairs++;
     let localRows=words[i].map((v,j)=>j<d?L.rows[v][words[k][j]]:L.rows[words[k][j]][v]);
     if(localRows.some(r=>r.length===0))continue;
     let product=[[1]];for(const rs of localRows)product=product.flatMap(v=>rs.map(r=>kron(v,r,p)));
     for(const v of product){if(mod(v.reduce((x,y)=>x+y,0),p))throw Error("balanced leakage");B.add(v);rows++;if(B.rows.size===n-1)break outer;}
   }
   // If full rank n-1, all further equations are redundant by grading;
   // otherwise all cross pairs were processed.
   return {c,a,b,t,p,d,targets:words.length,sources:n,local_checks:L.checks,cross_pairs_examined:pairs,cross_pairs_total:allPairs,constraint_rows:rows,rank:B.rows.size,nullity:n-B.rows.size};
 }
 let rows=[];
 for(const p of [2,3,5,17,47])for(const [c,a,b,t,d] of [[2,2,2,3,1],[2,2,3,4,1],[3,2,2,2,1],[3,3,3,3,1],[4,3,3,2,1],[5,3,4,2,1],[2,2,2,3,2],[3,2,2,2,2]])rows.push(test(c,a,b,t,p,d));
 return rows;
}
console.log(JSON.stringify(run(),null,2));
