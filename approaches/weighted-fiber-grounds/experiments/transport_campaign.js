"use strict";
function campaign(D,B,T){
 const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
 let seed=51831;function next(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n}
 function brute(s){let count=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))count++;return String(count)}
 let small=0;for(let j=0;j<64;j++){let n=1+next(8),clauses=[];for(let i=0,m=next(14);i<m;i++){let c=[];for(let k=0,w=next(4);k<w;k++){let v=1+next(n);c.push(next(2)?v:-v)}clauses.push(c)}let s={kind:"cnf",n,clauses},K=Array.from({length:n},(_,i)=>i+1).filter(()=>next(3)===0),r=D.bank().run(s,K);ok(r.status==="exact"&&r.count===brute(s)&&D.verify(s,r),"small "+j+" "+JSON.stringify(r.metrics));small++}
 function fixture(k){let n=1,clauses=[],pos=0,neg=0;
 for(let i=0;i<k;i++){let x=++n,y=++n;if(i&1)[x,y]=[y,x];let b=i%3===0?-1:1;if(b>0)pos++;else neg++;if(i%4>=2)x=-x;if(i%5>=2)y=-y;
  clauses.push([b,x],[x,y]);if(i%2===0)clauses.push([b,x,x],[b,x,y],[y,-y,x]);
 }
 return {s:{kind:"cnf",n,clauses},count:String(2n**BigInt(pos)*3n**BigInt(neg)+3n**BigInt(pos)*2n**BigInt(neg)),pos,neg};
 }
 let rows=[];for(let k of [12,48,120,240]){const {s,count,pos,neg}=fixture(k),bank=D.bank(),a=bank.run(s,[1]),base=B.bank().run(s,[1]),warm=bank.run(s,[1]);for(const r of [a,warm])ok(r.status==="exact"&&r.count===count&&D.verify(s,r),"transport "+k+" "+JSON.stringify(r.metrics));ok(base.status==="exact"&&base.count===count&&B.verify(s,base),"baseline");ok(a.templates.length===1&&a.metrics.shared===k-1&&warm.metrics.reused===1,"share");
 const g=a.groups[0],w=a.templates[g.template].receipt.weights,local=T.pull(w,g.map,1,{tick(){}});ok(JSON.stringify(local)===JSON.stringify(["3","2"]),"boundary pullback");
 rows.push({n:s.n,regions:k,positive:pos,negative:neg,count,templates:a.templates.length,baselineTemplates:base.templates.length,cold:a.metrics,warm:warm.metrics,baseline:base.metrics,receiptBytes:JSON.stringify(a).length,baselineBytes:JSON.stringify(base).length});
 }
 const {s}=fixture(12),r=D.bank().run(s,[1]);let tamper=0;for(const edit of [q=>q.groups[0].map[0]*=-1,q=>q.groups[0].map[1]=q.groups[0].map[0],q=>q.groups[0].map=[2,1,3],q=>q.templates[0].key="bad",q=>q.templates[0].receipt.weights[0]="0",q=>q.groups[0].ids.pop(),q=>q.count="0"]){let q=copy(r);edit(q);ok(!D.verify(s,q),"tamper");tamper++}
 const q={kind:"cnf",n:5,clauses:[[1,3],[3,4],[-2,5],[3,5]]},a=D.bank().run(q,[1,2]);ok(a.status==="exact"&&a.count===brute(q)&&D.verify(q,a),"two-bit");
 const map=[-2,1,3],inverse=T.inverse(map);ok(JSON.stringify(T.compose(map,inverse))==="[1,2,3]","composition");let values=["0","1","2","3"],pull=T.pull(values,map,2,{tick(){}});ok(JSON.stringify(pull)==='["2","0","3","1"]',"two bit pull");
 ok(D.bank().run(s,[1],{work:0}).status==="UNKNOWN","work");ok(D.bank().run(s,[1],{verification:0}).status==="UNKNOWN","verification");ok(D.bank().run(s,[1],{boundaryCap:0}).status==="UNKNOWN","boundary");
 return {study:"DGN-008",small,tamperRejected:tamper,budgetControls:3,twoBitTransport:true,rows};
}
const D=require('../src/coordinate_transport.js');
console.log(JSON.stringify(campaign(D,require('../src/persistent_regions.js'),D.transport),null,2));
