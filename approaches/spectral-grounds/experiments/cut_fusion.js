// SG-002: general cut-fusion witness; dependency-free exact checks.
const fusionExperiment = function fusionExperiment(){
  const assert=(v,m)=>{if(!v)throw Error(m)};
  const cross=(mask,i,j)=>((mask>>i)&1)!==((mask>>j)&1);
  function sparseRank(entries,mask,n,p){
    const rows=new Map(),cols=new Map(),cells=[];
    for(const x of entries){const a=x.filter((_,i)=>mask>>i&1).join(","),b=x.filter((_,i)=>!(mask>>i&1)).join(",");if(!rows.has(a))rows.set(a,rows.size);if(!cols.has(b))cols.set(b,cols.size);cells.push([rows.get(a),cols.get(b)])}
    const mat=Array.from({length:rows.size},()=>Array(cols.size).fill(0));
    for(const [i,j] of cells)mat[i][j]=(mat[i][j]+1)%p;
    let r=0;
    for(let j=0;j<cols.size&&r<mat.length;j++){
      let i=r;while(i<mat.length&&mat[i][j]===0)i++;
      if(i===mat.length)continue;
      [mat[r],mat[i]]=[mat[i],mat[r]];let inv=1;while(inv*mat[r][j]%p!==1)inv++;
      for(let k=r+1;k<mat.length;k++){const f=mat[k][j]*inv%p;for(let l=j;l<cols.size;l++)mat[k][l]=((mat[k][l]-f*mat[r][l])%p+p)%p}
      r++;
    }
    return r;
  }
  const reports=[];
  for(let n=3;n<=6;n++){
    // Exactly one representative of each nontrivial unordered cut: vertex 0 on its first side.
    const cuts=Array.from({length:(1<<(n-1))-1},(_,i)=>2*i+1);
    const edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
    let cutPairs=0,rankChecks=0,powerChecks=0;
    for(let a=0;a<cuts.length;a++)for(let b=a+1;b<cuts.length;b++){
      assert(edges.some(([i,j])=>cross(cuts[a],i,j)!==cross(cuts[b],i,j)),"distinct cuts not separated");
      cutPairs++;
    }
    for(const [i,j] of edges)for(const mask of cuts)for(const q of [2,3,4])for(const p of [2,3,5]){
      const T=Array.from({length:q},(_,k)=>Array.from({length:n},(_,l)=>l===i||l===j?k:0));
      const U=[Array(n).fill(q)]; // Fresh local coordinate on every party.
      const r=cross(mask,i,j)?q:1;
      assert(sparseRank(T,mask,n,p)===r,"wire rank mismatch");
      assert(sparseRank(U,mask,n,p)===1,"unit rank mismatch");
      assert(sparseRank([...T,...U],mask,n,p)===r+1,"block-sum rank mismatch");
      rankChecks+=3;
    }
    // For alpha=m/d and q=2^d, the strict inequality is checked after
    // raising both positive sides to d. No floating-point radicals.
    for(let d=2;d<=12;d++)for(let m=1;m<d;m++){
      const q=2n**BigInt(d),lhs=(q+1n)**BigInt(m)*2n**BigInt(d-m),rhs=(2n**BigInt(m)+1n)**BigInt(d);
      assert(lhs>rhs,"fusion inequality failed");powerChecks++;
    }
    reports.push({parties:n,cuts:cuts.length,edges:edges.length,distinctCutPairsSeparated:cutPairs,exactRankChecks:rankChecks,exactPowerChecks:powerChecks});
  }
  return reports;
};
console.log(JSON.stringify(fusionExperiment(), null, 2));
