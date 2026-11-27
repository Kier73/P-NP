// HEX-002: rotational Fourier decomposition in a periodic hexagonal Weyl algebra.
// Run: node experiments/hex002_rotation_sectors.js
// n odd prime, GF(p) with primitive n-th and 6th roots, and a normalization
// for the chirped Fourier matrix U_{ij}=zeta^(ij-i^2/2) making V^6=I.
// Conjugation by V implements R(p,q)=(-q,p+q) on Weyl coordinates.
// Fourier eigenspaces of V give a Z_6 grading on M_n, with block i,j
// of grade i-j. Exact block products skip absent grades, not numerical zeros.
// Count scalar multiplications in the already transformed basis only;
// dense change of basis is NOT included and all 36 grade pairs sum to n^3.
// No general exponent improvement. Tests compare with independent dense
// multiplication in original matrix coordinates.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i);
 const prime=p=>p>1&&rg(Math.floor(Math.sqrt(p))-1).every(i=>p%(i+2));
 const rows=[];
 for(const n of [3,5,7,11,13,17,19,23,31]){
  let fixture;
  for(let p=6*n+1;p<20000;p+=6*n){
   if(!prime(p))continue;
   const mod=x=>((x%p)+p)%p, pow=(a,k)=>{let v=1;k=((k%(p-1))+(p-1))%(p-1);while(k){if(k&1)v=mod(v*a);a=mod(a*a);k>>=1;}return v;};
   let z=2;while(z<p&&!(pow(z,n)===1&&z!==1))z++;if(z===p)continue;
   let eta=2;while(eta<p&&!(pow(eta,6)===1&&pow(eta,3)!==1&&pow(eta,2)!==1))eta++;if(eta===p)continue;
   const zero=(r=n,c=n)=>rg(r).map(()=>Array(c).fill(0)),I=rg(n).map(i=>rg(n).map(j=>+(i===j)));
   const mm=(A,B)=>A.map(row=>rg(B[0].length).map(j=>mod(row.reduce((s,x,k)=>s+x*B[k][j],0))));
   const scale=(A,k)=>A.map(row=>row.map(x=>mod(x*k)));
   const eq=(A,B)=>A.every((r,i)=>r.every((v,j)=>v===B[i][j]));
   const h=(n+1)/2,phase=k=>pow(z,((k%n)+n)%n);
   const U=rg(n).map(i=>rg(n).map(j=>phase(i*j-h*i*i)));
   let U6=I;for(let k=0;k<6;k++)U6=mm(U6,U);
   const s=U6[0][0];if(!eq(U6,scale(I,s)))throw Error("U6");
   let c=1;while(c<p&&mod(pow(c,6)*s)!==1)c++;if(c===p)continue;
   const V=scale(U,c), powers=[I];for(let k=1;k<6;k++)powers.push(mm(powers[k-1],V));
   const proj=rg(6).map(g=>rg(n).map(i=>rg(n).map(j=>mod(pow(6,-1)*powers.reduce((s,M,k)=>mod(s+pow(eta,-g*k)*M[i][j]),0)))));
   function basisColumns(M){
    const piv=new Map(), cols=[];
    for(let j=0;j<M[0].length;j++){let v=M.map(r=>r[j]);for(let i=0;i<n;i++){if(!v[i])continue;if(piv.has(i)){let b=piv.get(i),c=v[i];v=v.map((x,k)=>mod(x-c*b[k]));}else{piv.set(i,v.map(x=>mod(x*pow(v[i],-1))));cols.push(M.map(r=>r[j]));break;}}}
    return cols;
   }
   const groups=proj.map(basisColumns),dims=groups.map(g=>g.length),cols=groups.flat(),P=rg(n).map(i=>cols.map(v=>v[i]));
   function inv(M){let A=M.map((r,i)=>[...r,...I[i]]);for(let i=0;i<n;i++){let j=i;while(j<n&&!A[j][i])j++;if(j===n)throw Error("singular");[A[i],A[j]]=[A[j],A[i]];A[i]=A[i].map(x=>mod(x*pow(A[i][i],-1)));for(let k=0;k<n;k++)if(k!==i){let q=A[k][i];A[k]=A[k].map((x,j)=>mod(x-q*A[i][j]));}}return A.map(r=>r.slice(n));}
   const Q=inv(P),labels=groups.flatMap((g,i)=>g.map(()=>i));
   const grade=(i,j)=>(labels[i]-labels[j]+6)%6;
   if(!eq(mm(V,P),P.map(r=>r.map((x,j)=>mod(x*pow(eta,labels[j]))))))throw Error("eigen");
   const X=rg(n).map(i=>rg(n).map(j=>+(i===(j+1)%n))),Z=rg(n).map(i=>rg(n).map(j=>i===j?phase(i):0));
   const Wm=rg(n).map(i=>rg(n).map(j=>i===(j+n-1)%n?phase(j-h):0));
   if(!eq(mm(V,X),mm(Z,V))||!eq(mm(V,Z),mm(Wm,V)))throw Error("rotation intertwining");
   let seed=1492,rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p;};
   function sparse(S){return rg(n).map(i=>rg(n).map(j=>S.includes(grade(i,j))?rand():0));}
   function calc(A,B,S,T){let C=zero(),cost=0;for(let i=0;i<n;i++)for(let k=0;k<n;k++)if(S.includes(grade(i,k)))for(let j=0;j<n;j++)if(T.includes(grade(k,j))){C[i][j]=mod(C[i][j]+A[i][k]*B[k][j]);cost++;}return {C,cost};}
   const costs={};let checks=0;
   for(const [name,S,T] of [["invariant",[0],[0]],["single",[1],[2]],["two",[0,1],[0,5]],["three",[0,2,4],[0,2,4]],["dense",rg(6),rg(6)]]){
     for(let trial=0;trial<8;trial++){
       let A=sparse(S),B=sparse(T),a=mm(mm(P,A),Q),b=mm(mm(P,B),Q),{C,cost}=calc(A,B,S,T);
       if(!eq(mm(mm(P,C),Q),mm(a,b)))throw Error("product");
       if(C.some((r,i)=>r.some((x,j)=>x&&!S.some(s=>T.some(t=>(s+t)%6===grade(i,j))))))throw Error("grading");
       costs[name]=cost;checks++;
     }
   }
   let gradePairs=0,sum=0;for(let g=0;g<6;g++)for(let j=0;j<6;j++){const {C,cost}=calc(sparse([g]),sparse([j]),[g],[j]);sum+=cost;gradePairs++;}
   if(sum!==n**3)throw Error("cost accounting");
   fixture={n,p,z,eta,normalization:c,dims,costs,checks,gradePairs,allPairCost:sum};break;
  }
  if(!fixture)throw Error("no field "+n);rows.push(fixture);
 }
 return rows;
}
console.log(JSON.stringify(run(),null,2));
