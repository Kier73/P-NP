"use strict";
function parityGraph(N,seed=6102){
 if(N<4||N%2)throw Error("vertices");
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const edges=Array.from({length:N},(_,i)=>[i,(i+1)%N]);
 let matching=null;for(let trial=0;trial<10000;trial++){const a=Array.from({length:N},(_,i)=>i);for(let j=N-1;j>0;j--){const k=rnd(j+1);[a[j],a[k]]=[a[k],a[j]];}const pairs=[];for(let j=0;j<N;j+=2)pairs.push([a[j],a[j+1]]);if(pairs.every(([u,v])=>Math.abs(u-v)!==1&&Math.abs(u-v)!==N-1)){matching=pairs;break;}}
 if(!matching)throw Error("matching");edges.push(...matching);
 const incident=Array.from({length:N},()=>[]);edges.forEach(([u,v],i)=>{incident[u].push(i+1);incident[v].push(i+1);});
 const clauses=[];for(let v=0;v<N;v++)for(let b=0;b<8;b++){const parity=((b&1)^((b>>1)&1)^((b>>2)&1));if(parity!==Number(v===0))clauses.push(incident[v].map((e,i)=>((b>>i)&1)?-e:e));}
 return {n:edges.length,clauses};
}
function affine(s,{cap=3000000}={}){
 let work=0;const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 const groups=new Map(),rows=[],basis=new Map(),trace=[];
 const out=(status,proof=null,witness=null)=>({status,proof,witness,metrics:{work,groups:groups.size,rows:rows.length,rank:basis.size}});
 try{
 for(let i=0;i<s.clauses.length;i++){const c=s.clauses[i];tick(c.length+1);if(c.some(l=>c.includes(-l)))continue;const S=[...new Set(c.map(l=>Math.abs(l)-1))].sort((a,b)=>a-b),key=S.join(",");if(!groups.has(key))groups.set(key,{S,ids:[]});groups.get(key).ids.push(i);}
 const bit=v=>1n<<BigInt(v),constant=bit(s.n);
 for(const {S,ids} of groups.values()){
 const allowed=[];for(let b=0;b<2**S.length;b++){tick();if(ids.every(i=>{tick(s.clauses[i].length+1);return s.clauses[i].some(l=>((b>>S.indexOf(Math.abs(l)-1))&1)===Number(l>0));}))allowed.push(b);}
 for(let mask=0;mask<2**S.length;mask++)for(let rhs=0;rhs<2;rhs++){
 if(!mask&&!rhs)continue;let ok=true;for(const b of allowed){tick(S.length+1);let p=0;for(let j=0;j<S.length;j++)p^=((mask&b)>>j)&1;if(p!==rhs){ok=false;break;}}if(!ok)continue;
 let value=rhs?constant:0n;for(let j=0;j<S.length;j++)if((mask>>j)&1)value|=bit(S[j]);const id=rows.length;rows.push({ids:ids.slice(),vars:S.filter((_,j)=>(mask>>j)&1),rhs});
 let combination=1n<<BigInt(id);
 while(value& (constant-1n)){tick();let pivot=(value&(constant-1n)).toString(2).length-1;const old=basis.get(pivot);if(!old){basis.set(pivot,{value,combination});break;}value^=old.value;combination^=old.combination;}
 if(value===constant){const ids=[];for(let j=0;j<rows.length;j++){tick();if((combination>>BigInt(j))&1n)ids.push(j);}return out("UNSAT",{rows:ids.map(i=>rows[i])});}
 }
 }
 // A solution of the affine relaxation is advisory until checked against every clause.
 let w=Array(s.n).fill(0);for(const [v,{value}] of [...basis].sort((a,b)=>a[0]-b[0])){let b=Number((value>>BigInt(s.n))&1n);for(let i=0;i<v;i++){tick();if((value>>BigInt(i))&1n)b^=w[i];}w[v]=b;}
 if(s.clauses.every(c=>{tick(c.length+1);return c.some(l=>w[Math.abs(l)-1]===Number(l>0));}))return out("SAT",null,w);
 return out("UNKNOWN");
 }catch(e){if(e.message!=="work")throw e;return out("UNKNOWN");}
}
function verifyAffine(s,r){
 if(r.status==="SAT")return Array.isArray(r.witness)&&r.witness.length===s.n&&r.witness.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0)));
 if(r.status!=="UNSAT"||!Array.isArray(r.proof?.rows))return false;
 const parity=new Set();let rhs=0;
 for(const e of r.proof.rows){if(!Array.isArray(e.ids)||!e.ids.length||!Array.isArray(e.vars)||new Set(e.vars).size!==e.vars.length||!(e.rhs===0||e.rhs===1)||e.ids.some(i=>!Number.isInteger(i)||i<0||i>=s.clauses.length))return false;
 const S=[...new Set(e.ids.flatMap(i=>s.clauses[i].map(l=>Math.abs(l)-1)))];if(S.length>3||e.vars.some(v=>!S.includes(v)))return false;
 for(let k=0;k<2**S.length;k++){const a=new Map(S.map((v,i)=>[v,(k>>i)&1]));if(e.ids.every(i=>s.clauses[i].some(l=>a.get(Math.abs(l)-1)===Number(l>0)))&&e.vars.reduce((p,v)=>p^a.get(v),0)!==e.rhs)return false;}
 for(const v of e.vars){if(parity.has(v))parity.delete(v);else parity.add(v);}rhs^=e.rhs;
 }
 return !parity.size&&rhs===1;
}
module.exports={parityGraph,affine,verifyAffine};
