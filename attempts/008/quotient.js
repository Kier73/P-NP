"use strict";
function quotient(s,cap=1000000){
 if(!Number.isSafeInteger(s.n)||s.n<0||!Array.isArray(s.clauses)||s.clauses.some(c=>!Array.isArray(c)||c.length>3||c.some(l=>!Number.isSafeInteger(l)||l===0||Math.abs(l)>s.n)))throw Error("source");
 if(!Number.isSafeInteger(cap)||cap<0)throw Error("cap");
 let work=0;const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 const bit=v=>1n<<BigInt(v-1),basis=new Map(),groups=new Map(),rows=[],pure=new Set();
 const pivot=a=>a.toString(2).length;
 const out=(status,extra={})=>({status,work,...extra});
 function insert(mask,rhs,proof,B=basis){
  while(mask){tick();const p=pivot(mask),b=B.get(p);if(!b){B.set(p,{mask,rhs,proof});return null;}mask^=b.mask;rhs^=b.rhs;proof^=b.proof;}
  return rhs?proof:null;
 }
 const ids=p=>{const a=[];for(let i=0;i<rows.length;i++){tick();if((p>>BigInt(i))&1n)a.push(i);}return a;};
 try{
  for(let i=0;i<s.clauses.length;i++){const c=s.clauses[i];tick(c.length+1);if(c.some(l=>c.includes(-l)))continue;const vars=[...new Set(c.map(Math.abs))].sort((a,b)=>a-b),k=vars.join(",");if(!groups.has(k))groups.set(k,{vars,ids:[]});groups.get(k).ids.push(i);}
  for(const g of groups.values()){
   const {vars,ids:source}=g,allowed=[],all=2**vars.length;
   for(let b=0;b<all;b++){tick();if(source.every(i=>{tick(s.clauses[i].length+1);return s.clauses[i].some(l=>((b>>vars.indexOf(Math.abs(l)))&1)===Number(l>0));}))allowed.push(b);}
   const parity=(a,b)=>{let p=0,k=a&b;while(k){p^=1;k&=k-1;}return p;};
   const local=[];
   for(let a=0;a<all;a++)for(let rhs=0;rhs<2;rhs++){
    if(!a&&!rhs)continue;tick(allowed.length+1);if(!allowed.every(b=>parity(a,b)===rhs))continue;
    local.push({a,rhs});const vs=vars.filter((_,j)=>(a>>j)&1),id=rows.length;rows.push({vars:vs,rhs,source:source.slice()});
    const p=insert(vs.reduce((m,v)=>m|bit(v),0n),rhs,1n<<BigInt(id));
    if(p!==null)return out("UNSAT",{rows,contradiction:ids(p)});
   }
   const hull=Array.from({length:all},(_,b)=>b).filter(b=>local.every(e=>{tick();return parity(e.a,b)===e.rhs;}));
   if(hull.length===allowed.length)for(const i of source)pure.add(i);
  }
  // Express each original coordinate as a parity of free coordinates, with exact proof of its expression.
  const forms=new Map();
  for(let v=1;v<=s.n;v++){
   tick();const b=basis.get(v);if(!b){forms.set(v,{mask:bit(v),rhs:0,proof:0n});continue;}
   let mask=b.mask^bit(v),rhs=b.rhs,proof=b.proof;
   for(let i=1;i<v;i++){tick();if(!(mask&bit(i)))continue;const f=forms.get(i);if(f.mask===bit(i)&&!f.rhs&&!f.proof)continue;mask^=bit(i)^f.mask;rhs^=f.rhs;proof^=f.proof;}
   forms.set(v,{mask,rhs,proof});
  }
  const by=new Map(),mapping=[],representatives=[],relations=[];
  for(let v=1;v<=s.n;v++){tick();const f=forms.get(v),k=f.mask.toString();let rep=by.get(k);
   if(!f.mask){mapping.push({rep:0,flip:f.rhs});relations.push({v,rep:0,flip:f.rhs,rows:ids(f.proof)});}
   else if(rep===undefined){by.set(k,v);representatives.push(v);mapping.push({rep:v,flip:0});}
   else{const r=forms.get(rep),flip=f.rhs^r.rhs;mapping.push({rep,flip});relations.push({v,rep,flip,rows:ids(f.proof^r.proof)});}
  }
  const idx=new Map(representatives.map((v,i)=>[v,i+1])),clauses=[],sourceIds=[];
  for(let i=0;i<s.clauses.length;i++){const c=s.clauses[i];tick(c.length+1);if(pure.has(i))continue;const d=[];let taut=false;for(const l of c){const {rep,flip}=mapping[Math.abs(l)-1],b=Number(l>0)^flip;if(!rep){if(b===0){taut=true;break;}continue;}d.push((b?1:-1)*idx.get(rep));}if(taut||d.some(l=>d.includes(-l)))continue;clauses.push([...new Set(d)].sort((a,b)=>a-b));sourceIds.push(i);}
  return out("QUOTIENT",{rows,mapping,representatives,relations,pure:[...pure].sort((a,b)=>a-b),sourceIds,source:{n:representatives.length,clauses}});
 }catch(e){if(e.message!=="work")throw e;return out("UNKNOWN");}
}
function verifyQuotient(s,q){
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 try{
  if(!["UNSAT","QUOTIENT"].includes(q.status)||!Array.isArray(q.rows))return false;
  for(const r of q.rows){
   if(!Array.isArray(r.source)||!r.source.length||new Set(r.source).size!==r.source.length||r.source.some(i=>!Number.isInteger(i)||i<0||i>=s.clauses.length)||!Array.isArray(r.vars)||new Set(r.vars).size!==r.vars.length||![0,1].includes(r.rhs))return false;
   const S=[...new Set(r.source.flatMap(i=>s.clauses[i].map(Math.abs)))];if(S.length>3||r.vars.some(v=>!S.includes(v)))return false;
   for(let b=0;b<2**S.length;b++){const a=new Map(S.map((v,i)=>[v,(b>>i)&1]));if(r.source.every(i=>s.clauses[i].some(l=>a.get(Math.abs(l))===Number(l>0)))&&r.vars.reduce((p,v)=>p^a.get(v),0)!==r.rhs)return false;}
  }
  const combine=ids=>{if(!Array.isArray(ids)||new Set(ids).size!==ids.length||ids.some(i=>!Number.isInteger(i)||i<0||i>=q.rows.length))throw Error("ids");const S=new Set();let rhs=0;for(const i of ids){const r=q.rows[i];rhs^=r.rhs;for(const v of r.vars){if(S.has(v))S.delete(v);else S.add(v);}}return {vars:[...S].sort((a,b)=>a-b),rhs};};
  if(q.status==="UNSAT"){const c=combine(q.contradiction);return c.rhs===1&&c.vars.length===0;}
  if(!Array.isArray(q.mapping)||q.mapping.length!==s.n||!Array.isArray(q.representatives)||!Array.isArray(q.relations)||!Array.isArray(q.pure)||new Set(q.pure).size!==q.pure.length||q.pure.some(i=>!Number.isInteger(i)||i<0||i>=s.clauses.length))return false;
  const reps=q.representatives;if(new Set(reps).size!==reps.length||reps.some(v=>!Number.isInteger(v)||v<1||v>s.n))return false;
  const rel=new Map();for(const r of q.relations){if(!Number.isInteger(r.v)||r.v<1||r.v>s.n||rel.has(r.v)||r.rep===r.v||!(r.rep===0||reps.includes(r.rep))||![0,1].includes(r.flip))return false;const c=combine(r.rows),vars=(r.rep?[r.v,r.rep]:[r.v]).sort((a,b)=>a-b);if(!same(c.vars,vars)||c.rhs!==r.flip)return false;rel.set(r.v,r);}
  for(let v=1;v<=s.n;v++){const a=q.mapping[v-1];if(!a||![0,1].includes(a.flip))return false;if(reps.includes(v)){if(a.rep!==v||a.flip!==0||rel.has(v))return false;}else if(!rel.has(v)||rel.get(v).rep!==a.rep||rel.get(v).flip!==a.flip)return false;}
  const clauses=[],sourceIds=[],skip=new Set(q.pure);
  for(let i=0;i<s.clauses.length;i++){if(skip.has(i))continue;const d=[];let taut=false;for(const l of s.clauses[i]){const {rep,flip}=q.mapping[Math.abs(l)-1];const b=Number(l>0)^flip;if(rep===0){if(b===0){taut=true;break;}}else d.push((b?1:-1)*(reps.indexOf(rep)+1));}if(taut||d.some(l=>d.includes(-l)))continue;clauses.push([...new Set(d)].sort((a,b)=>a-b));sourceIds.push(i);}
  return q.source.n===reps.length&&same(clauses,q.source.clauses)&&same(sourceIds,q.sourceIds);
 }catch{return false;}
}
function lift(s,q,w,cap=1000000){
 let work=0;const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};const B=new Map(),bit=v=>1n<<BigInt(v-1);
 function insert(mask,rhs){while(mask){tick();let p=mask.toString(2).length,b=B.get(p);if(!b){B.set(p,{mask,rhs});return true;}mask^=b.mask;rhs^=b.rhs;}return rhs===0;}
 try{
 if(!Array.isArray(w)||w.length!==q.source.n||!w.every(x=>x===0||x===1))return {witness:null,work};
 for(const r of q.rows)if(!insert(r.vars.reduce((m,v)=>m|bit(v),0n),r.rhs))return {witness:null,work};
 const used=new Set(q.source.clauses.flatMap(c=>c.map(Math.abs)));
 for(const i of used)if(!insert(bit(q.representatives[i-1]),w[i-1]))return {witness:null,work};
 const a=Array(s.n).fill(0);for(let v=1;v<=s.n;v++){tick();const r=B.get(v);if(!r)continue;let b=r.rhs;for(let i=1;i<v;i++){tick();if(r.mask&bit(i))b^=a[i-1];}a[v-1]=b;}
 return {witness:s.clauses.every(c=>{tick(c.length+1);return c.some(l=>a[Math.abs(l)-1]===Number(l>0));})?a:null,work};
 }catch(e){if(e.message!=="work")throw e;return {witness:null,work};}
}
module.exports={quotient,verifyQuotient,lift};
