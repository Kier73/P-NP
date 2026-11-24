const G=require('../src/implication_ground.js'),P=require('../src/portfolio.js');
function campaign(G,P){
let seed=90713,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},records=[];
const sat=(s,a)=>s.clauses.every(c=>c.some(l=>a[Math.abs(l)-1]===Number(l>0)));
for(let n of [24,48,96])for(let planted of [false,true])for(let i=0;i<2;i++){let s={kind:"cnf",n,clauses:[]},w=Array.from({length:n},()=>rnd(2));for(let j=0;j<Math.floor(4.26*n);j++){let c=[];while(c.length<3){let v=1+rnd(n);if(!c.some(l=>Math.abs(l)===v))c.push(rnd(2)?v:-v)}if(planted&&!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]=-c[0];s.clauses.push(c)}if(planted&&!sat(s,w))throw Error("plant");let V=[1,2,3,4],r=G.prepare(s,V,{width:8,work:1000000}),p=P.run(s,"decision",{work:1000000,width:12});if(p.status==="exact"&&!P.verify(s,"decision",p))throw Error("baseline");let observed=null;if(r.status==="exact"){let a=G.admit(s,r);observed=Array.from({length:16},(_,j)=>a.observe(V.map((_,i)=>(j>>i)&1)));if(planted&&observed[w.slice(0,4).reduce((a,x,i)=>a+(x<<i),0)].status!=="possible")throw Error("plant projected");if(observed.some(x=>x.status==="possible"&&!sat(s,x.witness)))throw Error("witness");observed=observed.map(x=>x.status)}
records.push({source:s,planted,witness:planted?w:null,projection:{status:r.status,reason:r.reason??null,metrics:r.metrics,remaining:r.remaining??null,refusals:r.refusals??null,observed},baseline:{status:p.status,decision:p.decision,method:p.method??null,work:p.attempts.reduce((a,x)=>a+x.work,0)}})}
return {records}
}
console.log(JSON.stringify(campaign(G,P),null,2));
