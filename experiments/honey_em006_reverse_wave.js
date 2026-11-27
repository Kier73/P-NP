// HONEY-EM-006: reverse-wave library of exact compression paths.
// Run: node experiments/honey_em006_reverse_wave.js
// GF(2), dense 2x2. Start with classical rank-seven Strassen. Apply
// inverse reduction (split a factor) and a flip before normalization,
// retaining rank-eight states with an immediate certified reduction.
// Expand the rank-eight plateau backward with a 12000-state cap.
// Every stored path edge is independently checked; each tensor audited.
// The stored depth is a witness length, not necessarily globally shortest.
// Lift paths under 8 row/inner/column index swaps. Coverage tests include
// conventional-start and reverse-seeded random walks restricted to rank
// eight; reverse-seeded coverage is intentionally in-distribution.
// This is a finite explicit library, not compressed field prediction,
// and no new best-known rank or asymptotic result is asserted.
// Flip graph: https://arxiv.org/abs/2212.01175
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),cmp=(a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2],key=S=>S.map(x=>x.join(",")).sort().join(";");
 function norm(S){S=S.filter(a=>a.every(Boolean));outer:while(true){for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){let a=S[i],b=S[j],d=0,k=-1;for(let l=0;l<3;l++)if(a[l]!==b[l]){d++;k=l;}if(d<=1){let c=a.slice();if(d)c[k]^=b[k];else c[0]=0;S.splice(j,1);if(c.every(Boolean))S[i]=c;else S.splice(i,1);continue outer;}}return S.sort(cmp);}}
 function moves(S){let M=[];for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)for(let k=0;k<3;k++)if(S[i][k]===S[j][k])M.push([i,j,k],[j,i,k]);return M;}
 function flip(S,[i,j,k]){let l=(k+1)%3,h=(k+2)%3,a=S[i].slice(),b=S[j].slice();a[l]^=b[l];b[h]^=a[h];let T=S.slice();T[i]=a;T[j]=b;return norm(T);}
 const initial=[];for(let i=0;i<2;i++)for(let j=0;j<2;j++)for(let k=0;k<2;k++)initial.push([1<<(2*i+k),1<<(2*k+j),1<<(2*i+j)]);
 const target=initial.reduce((v,[a,b,c])=>v^(1n<<BigInt((31-Math.clz32(a))*16+(31-Math.clz32(b))*4+31-Math.clz32(c))),0n);
 function verify(S){let T=0n;for(let [a,b,c] of S)for(let i=0;i<4;i++)if(a>>i&1)for(let j=0;j<4;j++)if(b>>j&1)for(let k=0;k<4;k++)if(c>>k&1)T^=1n<<BigInt(i*16+j*4+k);if(T!==target)throw Error("tensor");}
 let seven=[9,12,1,8,3,5,10].map((u,i)=>[u,[9,1,10,5,8,3,12][i],[9,12,10,5,3,8,1][i]]);verify(seven);
 // Generate plateau entry points by inverse reduction followed by
 // a flip, before normalization. No arbitrary incorrect states.
 let entries=new Map(),attempts=0;
 for(let i=0;i<seven.length;i++)for(let a=0;a<3;a++)for(let x=1;x<16;x++)if(x!==seven[i][a]){
  let L=seven[i].slice(),R=L.slice();L[a]=x;R[a]^=x;let split=seven.filter((_,j)=>j!==i).concat([L,R]);
  for(let m of moves(split)){let C=flip(split,m);attempts++;if(C.length!==8)continue;let k=key(C);if(entries.has(k))continue;
   let reduction=moves(C).map(m=>flip(C,m)).find(v=>v.length<8);if(reduction){verify(C);verify(reduction);entries.set(k,{S:C,next:reduction,depth:1});}
  }
 }
 // Independent axes permutations of row, inner, column (8 symmetries).
 function perm(v,x,y){let w=0;for(let i=0;i<4;i++)if(v>>i&1)w|=1<<(((i>>1)^x)*2+((i&1)^y));return w;}
 function sym(S,p){let i=p&1,k=p>>1&1,j=p>>2&1;return S.map(([a,b,c])=>[perm(a,i,k),perm(b,k,j),perm(c,i,j)]).sort(cmp);}
 const map=new Map(entries),queue=[...entries.values()],cap=12000;let edges=0;
 for(let i=0;i<queue.length&&map.size<cap;i++){
  let node=queue[i];for(let m of moves(node.S)){let C=flip(node.S,m);edges++;if(C.length!==8)continue;let k=key(C);if(map.has(k))continue;
   // Reverse transition is certified independently, rather than assumed.
   if(!moves(C).some(m=>key(flip(C,m))===key(node.S)))throw Error("reverse");
   verify(C);let v={S:C,next:node.S,depth:node.depth+1};map.set(k,v);queue.push(v);if(map.size>=cap)break;
  }
 }
 function lookup(S){for(let p=0;p<8;p++){let v=map.get(key(sym(S,p)));if(v)return {node:v,p};}return null;}
 let depths={};for(let v of map.values())depths[v.depth]=(depths[v.depth]||0)+1;
 let paths=0,maxDepth=0,nonlocal=0;
 for(let node of map.values()){
  let v=node,d=0;while(v){if(!moves(v.S).some(m=>key(flip(v.S,m))===key(v.next)))throw Error("path");verify(v.next);d++;if(v.next.length<8)break;v=map.get(key(v.next));if(!v)throw Error("missing");}
  if(d!==node.depth)throw Error("depth");paths++;maxDepth=Math.max(maxDepth,d);
  if(d>1&&!moves(node.S).some(m=>flip(node.S,m).length<8))nonlocal++;
 }
 let seed=1973,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;};
 let trials=[];
 for(let source of ["conventional","reverse-seed"]){
  let stats={states:0,exact:0,symmetry:0,immediate:0,nonlocalHits:0,walksWithHit:0};
  for(let trial=0;trial<80;trial++){
   let S=source==="conventional"?initial:queue[rand(entries.size)].S,hit=false;
   for(let step=0;step<80;step++){
    let M=moves(S),f=lookup(S),direct=M.some(m=>flip(S,m).length<8);stats.states++;stats.exact+=+map.has(key(S));stats.symmetry+=+!!f;stats.immediate+=+direct;
    if(f){hit=true;if(!direct)stats.nonlocalHits++;
     // Apply whole stored path under inverse (self-inverse) symmetry.
     let v=f.node,real=S;
     while(v){let dest=sym(v.next,f.p);if(!moves(real).some(m=>key(flip(real,m))===key(dest)))throw Error("lift path");verify(dest);real=dest;if(real.length<8)break;v=map.get(key(v.next));if(!v)throw Error("lookup path");}
     if(real.length>=8)throw Error("not compressed");
    }
    let same=M.map(m=>flip(S,m)).filter(v=>v.length===8);if(!same.length)break;S=same[rand(same.length)];
   }stats.walksWithHit+=+hit;
  }trials.push({source,...stats});
 }
 return {attempts,entries:entries.size,states:map.size,edges,depths,paths,maxDepth,nonlocal,initialCovered:!!lookup(initial),trials};
}
console.log(JSON.stringify(run(),null,2));
