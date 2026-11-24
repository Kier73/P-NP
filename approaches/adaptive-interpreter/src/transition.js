"use strict";
// Compose the verified boundary observation with a stationary transition algebra.
const prepared=require("./prepared.js"),temporal=require("./temporal.js");
const baseGoal=g=>g==="count-mod"?"count":g==="partition-mod"?"partition":g;
function kernel(s,p,r,g){
 if(p.boundary.length!==2||s.domains[p.boundary[0]]!==s.domains[p.boundary[1]]||r.goal!==baseGoal(g))throw Error("transition-boundary");
 const n=s.domains[p.boundary[0]];
 return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>r.values[i+n*j]));
}
function openTransition(s,p,g,{verification=10000000,work=3000000,...options}={}){
 const h=prepared.open(s,p,{verification}),r=h.query(s,baseGoal(g),{work});
 if(r.status!=="exact"||!prepared.verifyObservation(s,p,r,verification))return {status:"UNKNOWN",reason:"boundary-observation-refused"};
 const K=kernel(s,p,r,g),t=temporal.open(K,g,options);
 return {status:"prepared",boundaryObservation:JSON.parse(JSON.stringify(r)),jump(time,options){return {boundaryObservation:JSON.parse(JSON.stringify(r)),timeObservation:t.jump(time,options)}}};
}
function verifyTransition(s,p,r,limit=10000000){
 try{if(!prepared.verifyObservation(s,p,r.boundaryObservation,limit))return false;
 return temporal.verify(kernel(s,p,r.boundaryObservation,r.timeObservation.goal),r.timeObservation,limit);
 }catch{return false}
}
module.exports={openTransition,verifyTransition};
