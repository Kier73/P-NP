const H=require('../src/intention_portfolio.js'),W=require('../src/watched_refutation.js'),M=require('../src/ground_memory.js');
function holdout(H,W,M){
 let seed=3303351;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const ok=(b,m)=>{if(!b)throw Error(m)},records=[];
 for(const n of [24,48,96,192])for(let j=0;j<4;j++){
  const w=Array.from({length:n},()=>rnd(2)),clauses=[],planted=j>=2;
  for(let k=0;k<Math.floor(4.26*n);k++){const V=new Set();while(V.size<3)V.add(1+rnd(n));const c=[...V].map(v=>rnd(2)?v:-v);if(planted&&!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]*=-1;clauses.push(c);}
  const s={kind:"cnf",n,clauses},policies={};
  for(const policy of ["conflict","composed"]){const r=H.run(s,{policy});ok(r.metrics.work<=H.cap(s),"envelope");if(r.status!=="UNKNOWN")ok(H.verify(s,r),"replay");if(planted)ok(r.status!=="UNSAT","planted");policies[policy]={status:r.status,reason:r.reason??null,method:r.method??null,metrics:r.metrics,...(r.status==="SAT"?{witness:r.witness}:{})};}
  ok(new Set(Object.values(policies).filter(r=>r.status!=="UNKNOWN").map(r=>r.status)).size<=1,"disagreement");
  records.push({n,j,planted,source:s,policies});
 }
 // Direct adversarial proof rows on satisfiable sources: a checker must
 // never qualify an empty conclusion, even with untrusted prior rows.
 let forgeries=0;
 for(let i=0;i<128;i++){const n=3+rnd(5),w=Array.from({length:n},()=>rnd(2)),clauses=[];for(let k=0;k<2*n;k++){const c=[1+rnd(n),1+rnd(n),1+rnd(n)].map(v=>rnd(2)?v:-v);if(!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]*=-1;clauses.push(c);}
  const s={kind:"cnf",n,clauses},rows=Array.from({length:4+rnd(8)},()=>{const V=new Set();for(let j=0;j<1+rnd(3);j++)V.add(1+rnd(n));return [...V].map(v=>rnd(2)?v:-v).sort((a,b)=>a-b);}).concat([[]]);ok(!W.check(s,rows,200000,{}),"forged proof");forgeries++;
 }
 return {seed:3303351,records,forgeries};
}
console.log(JSON.stringify(holdout(H,W,M),null,2));
