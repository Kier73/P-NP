// SG-011: polynomial circuit construction and source-bound structural verification.
function makeSymbolic(){
"use strict";
const bit=i=>1n<<BigInt(i),pop=x=>{let n=0;while(x){x&=x-1n;n++}return n};
const valid=s=>s?.kind==="permanent-pattern"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=256&&Array.isArray(s.rows)&&s.rows.length===s.n&&s.rows.every(row=>Array.isArray(row)&&row.every((j,k)=>Number.isInteger(j)&&j>=0&&j<s.n&&(k===0||row[k-1]<j)));
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,rows:s.rows});
function verify(s,goal,r,limit=10000000,telemetry=null){
 let work=0;const charge=(n=1)=>{if(work+n>limit)throw Error("budget");work+=n};
 try{
 if(!valid(s)||goal!=="symbolic-permanent"||r?.status!=="exact"||r.goal!==goal||r.source!==bind(s)||r.method!=="symbolic-frontier")return false;
 const c=r.circuit;if(!c||!Array.isArray(c.gates)||!Array.isArray(c.layers)||c.layers.length!==s.n+1||c.gates.length>limit||!Number.isInteger(c.output))return false;
 const G=c.gates,used=new Set();
 const match=(id,expected)=>{charge();if(!Number.isInteger(id)||id<0||id>=G.length||JSON.stringify(G[id])!==JSON.stringify(expected))throw Error("gate");used.add(id);};
 match(0,["const","0"]);match(1,["const","1"]);
 const inputs=new Map();let k=2;
 for(let i=0;i<s.n;i++)for(let j of s.rows[i]){match(k,["input",i,j]);inputs.set(i+","+j,k++)}
 let current=new Map([["0",1]]);
 if(JSON.stringify(c.layers[0])!==JSON.stringify([["0",1]]))return false;
 // Independently derive each live column's last occurrence from the original pattern.
 let last=Array(s.n).fill(-1);for(let i=0;i<s.n;i++)for(let j of s.rows[i])last[j]=i;
 for(let i=0;i<s.n;i++){
   let expected=new Map(),closed=0n,live=0n;
   for(let j=0;j<s.n;j++){charge();if(last[j]===i)closed|=bit(j);if(last[j]>i)live|=bit(j);}
   for(let [x,id] of current)for(let j of s.rows[i]){
     charge();let a=BigInt(x),b=bit(j);
     if(a&b)continue;let y=a|b;if((y&closed)!==closed)continue;
     // Every admissible transition contributes exactly one multiplication gate.
     match(k,["mul",id,inputs.get(i+","+j)]);let q=String(y&live),list=expected.get(q)||[];list.push(k++);expected.set(q,list);
   }
   let next=new Map();
   for(let [q,list] of expected){let id=list[0];for(let j=1;j<list.length;j++){match(k,["add",id,list[j]]);id=k++;}next.set(q,id)}
   if(JSON.stringify(c.layers[i+1])!==JSON.stringify([...next]))return false;current=next;
 }
 // A column never present in the support makes every permutation impossible.
 const output=last.some(x=>x<0)?0:(current.get("0")??0);
 return c.output===output&&k===G.length&&used.size===G.length&&r.value===null;
 }catch{return false}finally{if(telemetry)telemetry.work=work}
}
function run(s,goal,{work=3000000,width=12,verification=10000000}={}){
 if(!valid(s)||goal!=="symbolic-permanent")throw Error("source or intention");
 if(!Number.isSafeInteger(work)||work<0||work>20000000||!Number.isInteger(width)||width<0||width>16||!Number.isSafeInteger(verification)||verification<0||verification>20000000)throw Error("budget");
 let count=0,source=bind(s),peak=1,maxWidth=0,attempts=[];
 function charge(n=1){if(count+n>work)throw Error("budget");count+=n}
 function unknown(reason,check=0){return {status:"UNKNOWN",source,goal,value:null,attempts:[{method:"symbolic-frontier",work:count,verificationWork:check,status:reason}]}}
 try{
 const n=s.n,G=[["const","0"],["const","1"]],inputs=[],S=[],F=Array(n+1).fill(0n);
 for(let i=0;i<n;i++){let map=new Map(),mask=0n;for(let j of s.rows[i]){charge();map.set(j,G.length);G.push(["input",i,j]);mask|=bit(j)}inputs.push(map);S.push(mask)}
 for(let i=n-1;i>=0;i--)F[i]=F[i+1]|S[i];
 let P=0n,A=new Map([["0",1]]),layers=[[...A]];
 for(let i=0;i<n;i++){
  let w=pop((P&F[i])|S[i]);maxWidth=Math.max(w,maxWidth);if(w>width)throw Error("width");
  let B=new Map(),close=F[i]&~F[i+1];
  for(let [x,id] of A)for(let j of s.rows[i]){charge();let b=bit(j),a=BigInt(x);if(a&b)continue;let y=a|b;if((y&close)!==close)continue;
   let q=String(y&F[i+1]),list=B.get(q)||[];list.push(G.length);G.push(["mul",id,inputs[i].get(j)]);B.set(q,list)}
  A=new Map();for(let [q,list] of B){let id=list[0];for(let k=1;k<list.length;k++){charge();G.push(["add",id,list[k]]);id=G.length-1}A.set(q,id)}
  P|=S[i];peak=Math.max(peak,A.size);layers.push([...A])
 }
 const output=pop(F[0])<n?0:A.get("0")??0;
 const r={source,goal,status:"exact",method:"symbolic-frontier",value:null,circuit:{gates:G,layers,output},metrics:{width:maxWidth,peak,gates:G.length,arithmeticGates:G.filter(g=>g[0]==="add"||g[0]==="mul").length}};
 let audit={work:0};if(!verify(s,goal,r,verification,audit))return unknown("verification-refused",audit.work);
 r.attempts=[{method:r.method,work:count,verificationWork:audit.work,status:"verified"}];return r
 }catch(e){if(["width","budget"].includes(e.message))return unknown(e.message);throw e}
}
function evaluate(c,entries){let a=[];for(let [op,i,j] of c.gates){if(op==="const")a.push(BigInt(i));else if(op==="input")a.push(BigInt(entries[i][j]));else if(op==="add")a.push(a[i]+a[j]);else if(op==="mul")a.push(a[i]*a[j]);else throw Error("gate")}return a[c.output]}
return {run,verify,evaluate}
}
module.exports = makeSymbolic();
