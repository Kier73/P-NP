const C=require('../src/color_logic.js'),A=require('../src/affine_logic.js'),L=require('../src/logic_closure.js'),P=require('../src/proof_portfolio.js');
function campaign(C,A,L,P){
 const ok=(b,m)=>{if(!b)throw Error(m)};
 function cnf(n,E,k){let s={n:n*k,clauses:[]},x=(v,c)=>v*k+c+1;for(let v=0;v<n;v++){s.clauses.push(Array.from({length:k},(_,c)=>x(v,c)));for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)s.clauses.push([-x(v,i),-x(v,j)])}for(let [u,v] of E)for(let c=0;c<k;c++)s.clauses.push([-x(u,c),-x(v,c)]);return s}
 let n=5,E=Array.from({length:5},(_,i)=>[i,(i+1)%5]),records=[],tamper=0,colors=[0,1,0,1,2];
 for(let k=2;k<=7;k++){let s=cnf(n,E,k),r=C.solve(s,k);ok(r.status==="proved-unsat"&&C.verify(s,r),"color certificate");
 let a=null,p=null;if(k<=4){let a0=A.solve(s,{width:5,work:1000000}),p0=L.solve(s,{degreeCap:k,work:1000000,nodeCap:20000});a={status:a0.status,reason:a0.reason??null,metrics:a0.metrics};p={status:p0.status,reason:p0.reason??null,metrics:p0.metrics,verified:p0.status==="proved-unsat"?L.verify(s,p0):null};}
 let bad=JSON.parse(JSON.stringify(r));bad.oddCycle[1]=bad.oddCycle[0];ok(!C.verify(s,bad),"corrupted cycle");tamper++;
 if(r.steps.length){let bad=JSON.parse(JSON.stringify(r));bad.steps[0].twins[0]=bad.steps[0].original[0];ok(!C.verify(s,bad),"corrupted chart");tamper++;}
 let sat=cnf(n,E,k+1);let col=C.solve(sat,k+1);ok(col.status==="UNKNOWN","false refutation");let w=Array.from({length:sat.n},(_,i)=>Number(colors[Math.floor(i/(k+1))]===i%(k+1)));ok(sat.clauses.every(c=>c.some(x=>w[Math.abs(x)-1]===Number(x>0))),"positive coloring witness");let integrated=null;if(k===3){let src={kind:"cnf",...s},p=P.run(src,"decision",{work:500000,colors:3});ok(p.method==="color-chart"&&P.verify(src,"decision",p),"portfolio graph fallback");integrated={method:p.method,work:p.work,attempts:p.attempts.map(x=>({method:x.method,status:x.status,work:x.work}))};}
 records.push({vertices:n,edges:E.length,colors:k,variables:s.n,clauses:s.clauses.length,metrics:r.metrics,affine:a,polynomial:p,positiveControl:col.status,positiveWitnessVerified:true,integrated,certificate:k===3?r:null});
 E=[...E,...E.flatMap(([u,v])=>[[u,v+n],[v,u+n]]),...Array.from({length:n},(_,i)=>[i+n,2*n])];colors=[...colors,...colors,k+1];n=2*n+1;
 }
 return {records,tamperRejections:tamper};
}
console.log(JSON.stringify(campaign(C,A,L,P),null,2));
