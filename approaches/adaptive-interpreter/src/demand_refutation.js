// SG-033: demand-directed RUP qualification of the contradiction dependency cone.
function makeDemand(){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),canon=c=>[...new Set(c)].sort((a,b)=>a-b),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
function check(s,rows,work=20000000,audit={}){
 let used=0,checked=0,dependencies=0,scans=0,neededCount=0;
 const tick=(k=1)=>{if(used+k>work)throw Error("work");used+=k;};
 try{
  if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>20000000||!Array.isArray(rows)||!rows.length||rows.length>100000||!Array.isArray(rows.at(-1))||rows.at(-1).length!==0)return false;
  const clauses=[],units=[],empties=[],occ=new Map();
  function add(c,j){
   tick(c.length+1);if(c.some(l=>c.includes(-l)))return;
   const id=clauses.length;clauses.push({c,j});if(!c.length)empties.push(id);if(c.length===1)units.push(id);
   for(const l of c){let a=occ.get(l);if(!a){a=[];occ.set(l,a);}a.push(id);}
  }
  for(const c of s.clauses)add(canon(c),-1);
  for(let j=0;j<rows.length;j++){const c=rows[j];if(!Array.isArray(c)||c.length>s.n||!c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n)||!same(c,canon(c))||c.some(l=>c.includes(-l)))return false;add(c,j);}
  // Each proof check uses only strictly earlier rows. A propagation
  // reason is not yet authority: it adds an obligation to the queue.
  // Descending verification proves the reachable dependency cone.
  const needed=new Set([rows.length-1]);neededCount=1;
  function requireRow(id){const j=clauses[id].j;if(j>=0&&!needed.has(j)){needed.add(j);neededCount++;}}
  function rup(j){
   const a=new Int8Array(s.n+1);a.fill(-1);const why=new Int32Array(s.n+1);why.fill(-1);const Q=[];
   tick(s.n+1);
   function put(l,id){tick();const v=Math.abs(l),b=Number(l>0);if(a[v]!==-1)return a[v]===b?null:{id,v};a[v]=b;why[v]=id;Q.push(l);return null;}
   function close(conflict){
    const todo=[];if(conflict.id>=0)todo.push(conflict.id);if(conflict.v&&why[conflict.v]>=0)todo.push(why[conflict.v]);
    const seen=new Set();
    while(todo.length){const id=todo.pop();tick();if(seen.has(id))continue;seen.add(id);requireRow(id);dependencies++;for(const l of clauses[id].c){tick();const v=Math.abs(l);if(a[v]!==Number(l>0)&&why[v]>=0)todo.push(why[v]);}}
    return true;
   }
   for(const id of empties){tick();if(clauses[id].j<j)return close({id});}
   for(const l of rows[j]){const z=put(-l,-1);if(z)return close(z);}
   for(const id of units){tick();if(clauses[id].j>=j)break;const z=put(clauses[id].c[0],id);if(z)return close(z);}
   for(let h=0;h<Q.length;h++)for(const id of occ.get(-Q[h])||[]){
    tick();const e=clauses[id];if(e.j>=j)break;let sat=false,unknown=0,u=0;scans++;tick(e.c.length+1);
    for(const l of e.c){const v=a[Math.abs(l)];if(v===Number(l>0)){sat=true;break;}if(v===-1){unknown++;u=l;}}
    if(sat)continue;if(!unknown)return close({id});if(unknown===1){const z=put(u,id);if(z)return close(z);}
   }
   return false;
  }
  for(let j=rows.length-1;j>=0;j--){tick();if(!needed.has(j))continue;checked++;if(!rup(j))return false;}
  return true;
 }catch{return false;}finally{Object.assign(audit,{work:used,checked,needed:neededCount,dependencies,scans,rows:Array.isArray(rows)?rows.length:0});}
}
return {check};
}
module.exports=makeDemand();
