const interpreter = require('../src/index.js');
function campaign(S){
 const ok=(b,m)=>{if(!b)throw Error(m)};
 let seed=19741;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function direct(A){const n=A.length;let sum=0n;function rec(i,used,v){if(i===n){sum+=v;return}for(let j=0;j<n;j++)if(!(used>>j&1)&&A[i][j])rec(i+1,used|1<<j,v*A[i][j])}rec(0,0,1n);return sum}
 let samples=0,tamper=0,patterns=0;const records=[];
 for(let n=1;n<=7;n++)for(let t=0;t<12;t++){
 let s={kind:"permanent-pattern",n,rows:Array.from({length:n},()=>Array.from({length:n},(_,j)=>j).filter(()=>rnd(3)>0))},r=S.run(s,"symbolic-permanent");ok(r.status==="exact"&&S.verify(s,"symbolic-permanent",r),"compile");
 for(let k=0;k<4;k++){let A=s.rows.map(row=>Array.from({length:n},(_,j)=>row.includes(j)?BigInt(rnd(9)-4):0n));ok(S.evaluate(r.circuit,A)===direct(A),"polynomial evaluation mismatch");samples++}
 let bad=JSON.parse(JSON.stringify(r));bad.circuit.output=(bad.circuit.output+1)%bad.circuit.gates.length;ok(!S.verify(s,"symbolic-permanent",bad),"output forgery");tamper++;
 let id=r.circuit.gates.findIndex(g=>g[0]==="mul");if(id>=0){bad=JSON.parse(JSON.stringify(r));bad.circuit.gates[id]=["add",...bad.circuit.gates[id].slice(1)];ok(!S.verify(s,"symbolic-permanent",bad),"gate forgery");tamper++}patterns++;
 }
 for(let n of [32,128,256]){
 let s={kind:"permanent-pattern",n,rows:Array.from({length:n},(_,i)=>[i-1,i,i+1].filter(j=>j>=0&&j<n))},r=S.run(s,"symbolic-permanent");ok(r.status==="exact","tridiagonal compile");
 for(let k=0;k<4;k++){let A=s.rows.map(row=>Array.from({length:n},(_,j)=>row.includes(j)?BigInt(rnd(9)-4):0n));let f=1n,g=A[0][0];for(let i=1;i<n;i++)[f,g]=[g,A[i][i]*g+A[i-1][i]*A[i][i-1]*f];ok(S.evaluate(r.circuit,A)===g,"recurrence oracle");samples++}
 records.push({name:"tridiagonal-"+n,n,status:r.status,...r.metrics,attempts:r.attempts});
 }
 for(let n of [8,12,24,48]){let s={kind:"permanent-pattern",n,rows:Array.from({length:n},()=>Array.from({length:n},(_,i)=>i))},r=S.run(s,"symbolic-permanent");ok(r.status===(n<=12?"exact":"UNKNOWN"),"dense budget");if(r.status==="exact"){let f=1n;for(let i=1;i<=n;i++)f*=BigInt(i);ok(S.evaluate(r.circuit,Array.from({length:n},()=>Array(n).fill(1n)))===f,"factorial");samples++}records.push({name:"unrestricted-"+n,n,status:r.status,...r.metrics,attempts:r.attempts})}
 let s={kind:"permanent-pattern",n:2,rows:[[0,1],[0,1]]};ok(S.run(s,"symbolic-permanent",{verification:0}).status==="UNKNOWN","unverified symbolic accepted");
 return {patterns,substitutions:samples,tamperRejections:tamper,records,verificationRefused:true}
}
console.log(JSON.stringify(campaign({...interpreter,evaluate:interpreter.evaluateCircuit}), null, 2));
