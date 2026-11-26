"use strict";
function pigeonholes(h){
 let n=(h+1)*h;const clauses=[];const X=(p,j)=>p*h+j+1;
 for(let p=0;p<=h;p++){
 const c=Array.from({length:h},(_,j)=>X(p,j));
 if(h<=3)clauses.push(c);else{let prev=++n;clauses.push([c[0],c[1],prev]);for(let j=2;j<h-2;j++){let next=++n;clauses.push([-prev,c[j],next]);prev=next;}clauses.push([-prev,c[h-2],c[h-1]]);}
 }
 for(let j=0;j<h;j++)for(let p=0;p<=h;p++)for(let q=p+1;q<=h;q++)clauses.push([-X(p,j),-X(q,j)]);
 return {n,clauses};
}
module.exports={pigeonholes};
