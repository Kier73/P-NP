const interpreter = require('../src/index.js');
const legacy = require('../src/portfolio.js');
function campaign(I,legacy){
 const ok=(v,m)=>{if(!v)throw Error(m)},goals=["decision","count","partition","min-cost"];let seed=72193;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function brute(s){let count=0n,sum=0n,min=null,a=Array(s.domains.length).fill(0);
 function rec(i){if(i<a.length){for(let j=0;j<s.domains[i];j++){a[i]=j;rec(i+1)}return}
 if(s.affine.some(e=>e.vars.reduce((x,j)=>x^a[j],0)!==e.rhs))return;
 let p=1n,c=0n;for(let f of s.factors){let k=0,m=1;for(let j of f.scope){k+=a[j]*m;m*=s.domains[j]}let v=f.cells[k];if(v===null)return;p*=BigInt(v);c+=BigInt(v)}count++;sum+=p;if(min===null||c<min)min=c}
 rec(0);return {decision:count?"1":"0",count:String(count),partition:String(sum),"min-cost":min===null?null:String(min)}}
 let differential=0,tamper=0,chartTamper=0,contradictions=0,records=[];
 for(let n=2;n<=7;n++)for(let t=0;t<15;t++){
 let domains=Array.from({length:n},()=>rnd(3)===0?3:2),b=domains.flatMap((d,i)=>d===2?[i]:[]),affine=Array.from({length:rnd(4)},()=>({vars:b.filter(()=>rnd(2)),rhs:rnd(2)}));
 let factors=Array.from({length:1+rnd(6)},()=>{let scope=Array.from({length:n},(_,i)=>i).filter(()=>rnd(3)===0).slice(0,3),len=scope.reduce((a,i)=>a*domains[i],1);return {scope,cells:Array.from({length:len},()=>rnd(5)===0?null:String(rnd(7)-3))}});
 let s={kind:"relations",domains,affine,factors},expected=brute(s);
 for(let goal of goals){let r=I.run(s,goal);ok(r.status==="exact"&&r.value===expected[goal]&&I.verify(s,goal,r),"relation differential");ok(!I.verify(s,goal,{...r,value:r.value==="0"?"1":"0"}),"forged value");tamper++;if(goal==="count"){let q=JSON.parse(JSON.stringify(r));if(q.proof.chart.contradiction!==undefined){contradictions++;q.proof.chart.contradiction="0"}else{let c=q.proof.chart;c.free=c.free.slice(1)}ok(!I.verify(s,goal,q),"forged chart");chartTamper++}differential++}
 }
 function brief(name,s,goal,r){return {name,variables:s.domains?.length??s.n,goal,status:r.status,value:r.value,decision:r.decision??null,metrics:r.metrics??null,attempts:r.attempts}}
 // A typed transition system: each time step has a ternary state and a binary
 // command, with the command duplicated through an affine alias.  Weighted
 // transitions are signed; zero-weight feasible transitions remain admitted.
 for(let n of [16,64,128]){
 let domains=[...Array(n+1).fill(3),...Array(2*n).fill(2)],affine=[],factors=[];
 for(let i=0;i<n;i++){let u=n+1+i,v=n+1+n+i;affine.push({vars:[u,v],rhs:0});let cells=[];for(let b=0;b<2;b++)for(let y=0;y<3;y++)for(let x=0;x<3;x++)cells.push((y===(x+b)%3||y===(x+2)%3)?String((i+x+2*y+b)%7-3):null);factors.push({scope:[i,i+1,v],cells})}
 factors.push({scope:[0],cells:["1",null,null]},{scope:[n],cells:[null,"1",null]});
 let s={kind:"relations",domains,affine,factors};
 let D=[{c:1n,z:1n,m:1n},{c:0n,z:0n,m:null},{c:0n,z:0n,m:null}];
 for(let i=0;i<n;i++){let N=Array.from({length:3},()=>({c:0n,z:0n,m:null}));for(let x=0;x<3;x++)for(let b=0;b<2;b++)for(let y=0;y<3;y++){let v=factors[i].cells[x+3*y+9*b];if(v===null)continue;let w=BigInt(v),z=N[y];z.c+=D[x].c;z.z+=D[x].z*w;if(D[x].m!==null){let m=D[x].m+w;if(z.m===null||m<z.m)z.m=m}}D=N}
 let expected={decision:D[1].c?"1":"0",count:String(D[1].c),partition:String(D[1].z),"min-cost":D[1].m===null?null:String(D[1].m+1n)};
 for(let g of goals){let r=I.run(s,g,{work:12000000,cells:64});ok(r.status==="exact"&&r.value===expected[g]&&I.verify(s,g,r),"transition chain "+n+" "+g+" "+JSON.stringify(r.attempts));records.push(brief("typed-transition-"+n,s,g,r))}
 }
 // Same source, distinct observations: cancellation is not infeasibility.
 let zero={kind:"relations",domains:[2],affine:[],factors:[{scope:[0],cells:["1","-1"]}]};
 for(let g of goals){let r=I.run(zero,g);ok(r.value===brute(zero)[g],"zero cancellation");records.push(brief("signed-cancellation",zero,g,r))}
 let dense={kind:"relations",domains:Array(20).fill(2),affine:[],factors:[]};for(let i=0;i<20;i++)for(let j=i+1;j<20;j++)dense.factors.push({scope:[i,j],cells:["1","1","1",null]});
 let u=I.run(dense,"count",{cells:64});ok(u.status==="UNKNOWN","dense admitted");records.push(brief("dense-width-refusal",dense,"count",u));
 let v=I.run(zero,"count",{verification:0});ok(v.status==="UNKNOWN","verification refused");records.push(brief("verification-refusal",zero,"count",v));
 // Mixed Boolean source: constraints on aliases of chain coordinates, clause
 // order and variable identities scrambled; count by independent 2-bit recurrence.
 let mixed=[];
 for(let n of [16,32,64]){
 let copies=6,N=n*copies,C=[];for(let i=0;i<n;i++)for(let j=1;j<copies;j++){let a=i*copies+1,b=a+j;C.push([a,-b],[-a,b])}
 for(let i=1;i<n;i++)C.push([-(i*copies+2),-((i-1)*copies+3)]);
 for(let i=2;i<n;i++)C.push([i*copies+4,(i-1)*copies+5,(i-2)*copies+6]);
 let perm=Array.from({length:N},(_,i)=>i+1);for(let i=N-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}C=C.map(c=>c.map(l=>Math.sign(l)*perm[Math.abs(l)-1]));for(let i=C.length-1;i>0;i--){let j=rnd(i+1);[C[i],C[j]]=[C[j],C[i]]}
 let s={kind:"cnf",n:N,clauses:C},D=new Map([[0,1n]]);for(let i=0;i<n;i++){let B=new Map();for(let [x,c] of D)for(let b=0;b<2;b++){if(i&&b&&(x&1)||i>=2&&x===0&&!b)continue;let y=((x<<1)|b)&3;B.set(y,(B.get(y)||0n)+c)}D=B}let expect=String([...D.values()].reduce((a,b)=>a+b,0n));
 let old=legacy.run(s,"count",{width:12,work:3000000}),r=I.run(s,"count",{strategy:"composed",work:12000000,cells:64});
 ok(old.status==="UNKNOWN"&&r.status==="exact"&&r.value===expect&&I.verify(s,"count",r),"mixed source "+n);
 let bad=JSON.parse(JSON.stringify(r));bad.proof.groups.pop();ok(!I.verify(s,"count",bad),"missing source group");tamper++;
 mixed.push({...brief("mixed-alias-chain-"+n,s,"count",r),clauses:C.length,legacy:old.status,oracle:expect})
 }
 let cnfChecks=0;for(let n=2;n<=7;n++)for(let t=0;t<12;t++){let C=Array.from({length:2*n},()=>Array.from({length:1+rnd(3)},()=> (rnd(2)?1:-1)*(1+rnd(n)))),s={kind:"cnf",n,clauses:C};let expected=0n;for(let x=0;x<2**n;x++)if(C.every(c=>c.some(l=>Boolean(x>>>(Math.abs(l)-1)&1)===(l>0))))expected++;let r=I.run(s,"count",{strategy:"composed"});ok(r.status==="exact"&&r.value===String(expected)&&I.verify(s,"count",r),"mixed differential");cnfChecks++}
 return {differential,tamper,chartTamper,contradictions,cnfChecks,records,mixed}
}
console.log(JSON.stringify(campaign(interpreter,legacy), null, 2));
