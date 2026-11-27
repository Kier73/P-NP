"use strict";
function pack(s,{width=5,cap=1000000}={}){
 if(!Number.isInteger(width)||width<3||width>12||!Number.isSafeInteger(cap)||cap<0)throw Error("options");
 const n=s.n,C=s.clauses,scope=C.map(c=>[...new Set(c.map(l=>Math.abs(l)-1))]),I=Array.from({length:n},()=>[]),used=new Set(),blocks=[];
 let work=0,rows=0,count=1n;
 const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 try{
 for(let i=0;i<C.length;i++){tick(C[i].length+1);if(!scope[i].length)return {complete:true,upper:"0",blocks:[{vars:[],ids:[i],count:"0"}],metrics:{work,rows}};for(const v of scope[i])I[v].push(i);}
 for(let i=0;i<C.length;i++){
 tick(scope[i].length+1);if(scope[i].some(v=>used.has(v)))continue;
 const V=new Set(scope[i]),seen=new Set(),ids=[],queue=[...scope[i]];
 for(let q=0;q<queue.length;q++)for(const j of I[queue[q]]){
  tick(scope[j].length+1);if(seen.has(j))continue;seen.add(j);if(scope[j].some(v=>used.has(v)))continue;
  const fresh=scope[j].filter(v=>!V.has(v));if(V.size+fresh.length>width)continue;
  for(const v of fresh){V.add(v);queue.push(v);}
 }
 const vars=[...V].sort((a,b)=>a-b),check=new Set();for(const v of vars)for(const j of I[v]){tick(scope[j].length+1);if(!check.has(j)){check.add(j);if(scope[j].every(u=>V.has(u)))ids.push(j);}}
 let z=0n;for(let k=0;k<2**vars.length;k++){tick();rows++;let ok=true;for(const j of ids){tick(C[j].length+1);if(!C[j].some(l=>((k>>vars.indexOf(Math.abs(l)-1))&1)===Number(l>0))){ok=false;break;}}if(ok)z++;}
 for(const v of vars)used.add(v);count*=z;blocks.push({vars,ids,count:z.toString()});if(!count)break;
 }
 const upper=count*(1n<<BigInt(n-used.size));return {complete:true,upper:upper.toString(),blocks,metrics:{work,rows,covered:used.size}};
 }catch(e){if(e.message!=="work")throw e;return {complete:false,upper:(1n<<BigInt(n)).toString(),blocks:[],metrics:{work,rows}};}
}
function verifyPack(s,r){
 if(!r.complete||!Array.isArray(r.blocks))return false;
 let count=1n;const used=new Set();
 try{for(const b of r.blocks){if(!Array.isArray(b.vars)||!Array.isArray(b.ids)||b.vars.length>12||new Set(b.vars).size!==b.vars.length||b.vars.some(v=>!Number.isInteger(v)||v<0||v>=s.n||used.has(v))||b.ids.some(i=>!Number.isInteger(i)||i<0||i>=s.clauses.length||s.clauses[i].some(l=>!b.vars.includes(Math.abs(l)-1))))return false;let z=0n;for(let k=0;k<2**b.vars.length;k++){const w=new Map(b.vars.map((v,i)=>[v,(k>>i)&1]));if(b.ids.every(i=>s.clauses[i].some(l=>w.get(Math.abs(l)-1)===Number(l>0))))z++;}if(z.toString()!==b.count)return false;count*=z;for(const v of b.vars)used.add(v);}
 return (count*(1n<<BigInt(s.n-used.size))).toString()===r.upper;
 }catch{return false;}
}
function admitWitness(s,w){
 if(!Array.isArray(w)||w.length!==s.n||!w.every(x=>x===0||x===1)||!s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0))))return {lower:"0",cube:null};
 const cube=w.slice(),C=s.clauses.filter(c=>!c.some(l=>c.includes(-l)));
 for(let v=0;v<s.n;v++){const old=cube[v];cube[v]=-1;if(!C.every(c=>c.some(l=>cube[Math.abs(l)-1]===Number(l>0))))cube[v]=old;}
 return {lower:(1n<<BigInt(cube.filter(x=>x===-1).length)).toString(),cube};
}
function verifyCube(s,r){return Array.isArray(r.cube)&&r.cube.length===s.n&&r.cube.every(x=>x===-1||x===0||x===1)&&s.clauses.every(c=>c.some(l=>c.includes(-l)||r.cube[Math.abs(l)-1]===Number(l>0)))&&(1n<<BigInt(r.cube.filter(x=>x===-1).length)).toString()===r.lower;}
module.exports={pack,verifyPack,admitWitness,verifyCube};
