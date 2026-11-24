// SG-003 exact graph-apartment certificates and cut-cone obstruction.
const study = function study(){
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const parity=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
  const image=(a,n,x)=>{let y=0;for(let i=0;i<n;i++)y|=parity((a>>>(i*n)&((1<<n)-1))&x)<<i;return y};
  const rank=(a,n)=>Math.log2(new Set(Array.from({length:1<<n},(_,x)=>image(a,n,x))).size);
  const span=b=>{let s=[0];for(let v of b)s=s.concat(s.map(x=>x^v));return new Set(s)};
  function independent(b,v){const p=[];for(let w of [...b,v]){for(let i=31;i>=0;i--)if(w>>>i&1){if(p[i])w^=p[i];else{p[i]=w;break}}}return p.filter(Boolean).length===b.length+1}
  function extend(b,choices){let out=[...b];for(let v of choices)if(independent(out,v))out.push(v);return out}
  const graph=(a,n)=>Array.from({length:1<<n},(_,x)=>x|(image(a,n,x)<<n));
  function construct(a,b,n){
    const A=graph(a,n),B=graph(b,n),bs=new Set(B),intersection=extend([],A.filter(v=>bs.has(v))),ap=extend(intersection,A).slice(intersection.length),bp=extend(intersection,B).slice(intersection.length),partial=[...intersection,...ap,...bp],basis=extend(partial,Array.from({length:2*n},(_,i)=>1<<i));
    return {basis,intersection:intersection.length,aCount:ap.length,bCount:bp.length};
  }
  function verify(a,b,n,c){
    const {basis,intersection:k,aCount:r,bCount:s}=c;
    if(!Number.isInteger(k)||k<0||k>n||r!==n-k||s!==n-k||basis.length!==2*n||basis.some(v=>!Number.isInteger(v)||v<=0||v>=1<<(2*n)))return false;
    if(span(basis).size!==1<<(2*n))return false;
    const common=basis.slice(0,k),aBasis=[...common,...basis.slice(k,k+r)],bBasis=[...common,...basis.slice(k+r,k+r+s)];
    const A=span(aBasis),B=span(bBasis);
    return A.size===1<<n&&B.size===1<<n&&graph(a,n).every(v=>A.has(v))&&graph(b,n).every(v=>B.has(v));
  }
  const profiles=[];
  for(let n=1;n<=4;n++){
    const N=1<<(n*n),counts=Array(n+1).fill(0),ranks=Array.from({length:N},(_,a)=>rank(a,n));
    for(let r of ranks)counts[r]++;
    const checks=n<=3?N:256;
    let bad=0;
    for(let b=0;b<checks;b++){
      const a=(b*73)%N,other=a^b,c=construct(a,other,n);
      assert(verify(a,other,n,c),"invalid apartment");
      assert(n-c.intersection===ranks[b],"incorrect distance");
      if(b===0||b===checks-1){const altered={...c,basis:[...c.basis]};altered.basis[0]=altered.basis[1];assert(!verify(a,other,n,altered),"tampering accepted");bad++}
    }
    const h={};
    if(n<=3)for(let B=1;B<N;B++){
      const arr=Array(n+1).fill(0);
      for(let W=0;W<N;W++)arr[ranks[W]]+=parity(B&W)?-1:1;
      const k=ranks[B];if(h[k])assert(JSON.stringify(h[k])===JSON.stringify(arr),"rank class inconsistency");else h[k]=arr;
    }
    profiles.push({dimension:n,matrices:N,rankCounts:counts,apartmentCertificates:checks,tamperedRejected:bad,characterProfiles:h});
  }
  const h=profiles[2].characterProfiles;
  assert(JSON.stringify(h)===JSON.stringify({"1":[1,17,6,-24],"2":[1,1,-10,8],"3":[1,-7,14,-8]}),"unexpected Fourier profiles");
  // 1.414213 < sqrt(2) < 1.414214, 1.732050 < sqrt(3) < 1.732051.
  const M=1000000n,l2=1414213n,u2=1414214n,l3=1732050n,u3=1732051n;
  assert(l2*l2<2n*M*M&&u2*u2>2n*M*M&&l3*l3<3n*M*M&&u3*u3>3n*M*M,"invalid radical enclosure");
  const lower=M-10n*u2+8n*l3;
  assert(lower>0n,"no cut exclusion");
  // Candidate radial cut metric (1,(1+8sqrt(3))/10,sqrt(3)).
  // Fourier coefficients multiplied by 10: 176-192sqrt(3), 0, -56+32sqrt(3).
  assert(176n*M-192n*l3<0n&&-56n*M+32n*u3<0n,"candidate not CND");
  assert(M+8n*l3>10n*u2,"distortion not strict");
  return {profiles,cutObstruction:{characterRank:2,coefficient:"1 - 10 sqrt(2) + 8 sqrt(3)",rationalLowerBound:`${lower}/${M}`,optimalDistortion:"(1 + 8 sqrt(3))/(10 sqrt(2))",candidateDistances:["1","(1 + 8 sqrt(3))/10","sqrt(3)"],candidateFourier10:["176 - 192 sqrt(3)","0","-56 + 32 sqrt(3)"]}};
};
console.log(JSON.stringify(study(), null, 2));
