// SG-033: persistent two-watched-literal RUP admission under a bounded meter.
function makeWatched(){
"use strict";
const canon=c=>[...new Set(c)].sort((a,b)=>a-b),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
function check(s,rows,work=20000000,audit={}){
 let used=0,checks=0,visits=0,moves=0,inspections=0;
 const tick=(k=1)=>{if(used+k>work)throw Error("work");used+=k;};
 try{
  if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>20000000||!Array.isArray(rows)||!rows.length||rows.length>100000||!Array.isArray(rows.at(-1))||rows.at(-1).length!==0)return false;
  const watch=Array.from({length:2*s.n+1},()=>[]),clauses=[],units=[];let empty=false;tick(2*s.n+1);
  function add(c){
   tick(c.length+1);if(c.some(l=>c.includes(-l)))return;
   if(!c.length){empty=true;return;}if(c.length===1){units.push(c[0]);return;}
   const id=clauses.length;clauses.push({c,w:[0,1]});watch[c[0]+s.n].push(id);watch[c[1]+s.n].push(id);
  }
  for(const c of s.clauses)add(canon(c));
  function rup(c){
   if(empty)return true;
   const a=new Int8Array(s.n+1);a.fill(-1);tick(s.n+1);const Q=[];
   function put(l){tick();let v=Math.abs(l),b=Number(l>0);if(a[v]>=0)return a[v]===b;a[v]=b;Q.push(l);return true;}
   const value=l=>a[Math.abs(l)]<0?-1:Number(a[Math.abs(l)]===Number(l>0));
   for(const l of c)if(!put(-l))return true;
   for(const l of units)if(!put(l))return true;
   for(let h=0;h<Q.length;h++){
    const l=-Q[h],L=watch[l+s.n];let k=0;
    while(k<L.length){
     tick();visits++;const id=L[k],q=clauses[id],b=q.c[q.w[0]]===l?0:1;
     if(q.c[q.w[b]]!==l)throw Error("watch");
     const other=q.c[q.w[1-b]],z=value(other);
     if(z===1){k++;continue;}
     let replacement=-1;
     for(let i=0;i<q.c.length;i++){tick();inspections++;if(i!==q.w[0]&&i!==q.w[1]&&value(q.c[i])!==0){replacement=i;break;}}
     if(replacement>=0){q.w[b]=replacement;L[k]=L[L.length-1];L.pop();watch[q.c[replacement]+s.n].push(id);moves++;continue;}
     if(z===0||!put(other))return true;
     k++;
    }
   }
   return false;
  }
  for(const c of rows){if(!Array.isArray(c)||c.length>s.n||!c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n)||!same(c,canon(c))||c.some(l=>c.includes(-l)))return false;checks++;if(!rup(c))return false;add(c);}
  return empty;
 }catch{return false;}finally{Object.assign(audit,{work:used,checks,visits,moves,inspections,rows:Array.isArray(rows)?rows.length:0});}
}
return {check};
}
module.exports=makeWatched();
