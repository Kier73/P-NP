"use strict";
// ATTEMPT-001: exact bounded existential projection and independent replay.
function projected(source,limit=null){
  const {n,clauses}=source;
  if(!Number.isSafeInteger(n)||n<0||!Array.isArray(clauses)||clauses.some(c=>!Array.isArray(c)||c.length>3||c.some(l=>!Number.isSafeInteger(l)||l===0||Math.abs(l)>n)))throw Error("invalid compact 3-CNF");
  const L=1+n+clauses.reduce((a,c)=>a+1+c.length,0);
  const cap=limit===null?L:limit;
  if(!Number.isSafeInteger(cap)||cap<1||cap>L)throw Error("limit");
  const canon=c=>[...new Set(c)].sort((a,b)=>a-b);
  const taut=c=>c.some(l=>c.includes(-l));
  const key=c=>c.join(",");
  const holds=w=>clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
  let C=new Map(),trace=[],pairs=0,peak=0;
  for(const c0 of clauses){const c=canon(c0);if(!taut(c))C.set(key(c),c);}
  const result=(status,witness=null)=>({status,witness,trace,metrics:{L,cap,pairs,peak}});
  if(C.size>cap)return result("UNKNOWN");
  peak=C.size;
  const remaining=new Set(Array.from({length:n},(_,i)=>i+1));
  while(C.size&&remaining.size){
    if(C.has(""))return result("UNSAT");
    let best=null;
    for(const v of remaining){
      let pos=[],neg=[],D=new Map();
      for(const [k,c] of C){if(c.includes(v))pos.push(c);else if(c.includes(-v))neg.push(c);else D.set(k,c);}
      if(D.size>cap)continue;
      let overflow=false;
      outer:for(const a of pos)for(const b of neg){
        pairs++;
        const c=canon([...a.filter(l=>l!==v),...b.filter(l=>l!==-v)]);
        if(!taut(c))D.set(key(c),c);
        if(D.size>cap){overflow=true;break outer;}
      }
      if(!overflow&&(!best||D.size<best.D.size))best={v,pos,neg,D};
    }
    if(!best)return result("UNKNOWN");
    trace.push({v:best.v,pos:best.pos,neg:best.neg});
    C=best.D;remaining.delete(best.v);peak=Math.max(peak,C.size);
  }
  if(C.has(""))return result("UNSAT");
  if(C.size)return result("UNKNOWN");
  const w=Array(n).fill(0);
  for(let i=trace.length-1;i>=0;i--){
    const {v,pos,neg}=trace[i];
    const otherFalse=c=>c.every(l=>Math.abs(l)===v||w[Math.abs(l)-1]!==Number(l>0));
    const p=pos.some(otherFalse),q=neg.some(otherFalse);
    if(p&&q)throw Error("projection invariant");
    w[v-1]=Number(p);
  }
  if(!holds(w))throw Error("source witness");
  return result("SAT",w);
}
function replay(source,r){
  const {n,clauses}=source;
  if(r.status==="SAT")return Array.isArray(r.witness)&&r.witness.length===n&&r.witness.every(b=>b===0||b===1)&&clauses.every(c=>c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0)));
  if(r.status!=="UNSAT"||!Array.isArray(r.trace)||r.trace.length>n)return false;
  const L=1+n+clauses.reduce((a,c)=>a+1+c.length,0);
  const normalize=c=>[...new Set(c)].sort((a,b)=>a-b);
  const add=(m,c)=>{c=normalize(c);if(!c.some(l=>c.includes(-l)))m.set(c.join(","),c);};
  let C=new Map(),seen=new Set();
  for(const c of clauses)add(C,c);
  for(const step of r.trace){
    const v=step.v;if(!Number.isSafeInteger(v)||v<1||v>n||seen.has(v))return false;seen.add(v);
    const D=new Map(),P=[],N=[];
    for(const c of C.values()){
      if(c.includes(v))P.push(c);else if(c.includes(-v))N.push(c);else add(D,c);
    }
    for(const p of P)for(const q of N){
      add(D,[...p.filter(l=>l!==v),...q.filter(l=>l!==-v)]);
      if(D.size>L)return false;
    }
    C=D;
  }
  return C.has("");
}
function campaign(){
  let seed=20261126;
  const rnd=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n;};
  const brute=s=>{for(let a=0;a<2**s.n;a++)if(s.clauses.every(c=>c.some(l=>((a>>>(Math.abs(l)-1))&1)===Number(l>0))))return true;return false;};
  let counts={SAT:0,UNSAT:0,UNKNOWN:0},tamper=0,checks=0;
  const check=s=>{const r=projected(s);counts[r.status]++;const b=brute(s);if(r.status!=="UNKNOWN"){if(!replay(s,r)||b!==(r.status==="SAT"))throw Error("differential");checks++;}if(r.status==="UNSAT"&&r.trace.length&& !s.clauses.some(c=>c.length===0)){if(replay(s,{...r,trace:[{v:0}]}))throw Error("tamper");tamper++;}return r;};
  check({n:0,clauses:[]});check({n:0,clauses:[[]]});
  for(let i=0;i<480;i++){let n=1+rnd(9),m=rnd(5*n+1),clauses=[];for(let j=0;j<m;j++){let c=[];for(let k=0;k<1+rnd(3);k++)c.push((1+rnd(n))*(rnd(2)?1:-1));clauses.push(c);}check({n,clauses});}
  const rows=[];for(const k of [8,16,32,64,128]){let s={n:2*k,clauses:Array.from({length:k},(_,i)=>[i+1,k+i+1])};let r=projected(s);if(r.status!=="SAT"||!replay(s,r))throw Error("factor family");rows.push({k,distinctResiduals:(2n**BigInt(k)).toString(),peak:r.metrics.peak,pairs:r.metrics.pairs});}
  // Dense, balanced random clauses exercise the actual L-sized frontier cap.
  let stress={SAT:0,UNSAT:0,UNKNOWN:0},firstUnknown=null;
  for(let t=0;t<24;t++){const n=36,clauses=[];for(let j=0;j<155;j++){let v=new Set();while(v.size<3)v.add(1+rnd(n));clauses.push([...v].map(x=>rnd(2)?x:-x));}let s={n,clauses};const r=projected(s);stress[r.status]++;if(r.status!=="UNKNOWN"&&!replay(s,r))throw Error("stress replay");if(r.status==="UNKNOWN"&&!firstUnknown)firstUnknown=s;}
  return {seed:20261126,counts,checks,tamper,rows,stress,firstUnknown};
}
module.exports={projected,replay,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
