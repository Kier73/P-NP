"use strict";
const {algebra,verify,corpus}=require("./algebra.js");
function campaign(seed,count){
 let stats={sources:0,zero:0,positive:0,proved:0,unknownZero:0,unknownPositive:0,tamper:0};const rows=[];
 for(const x of corpus(seed,count)){const r=algebra(x.source,{degree:5});stats.sources++;stats[x.count===0?"zero":"positive"]++;if(r.status==="UNSAT"){if(x.count!==0||!verify(x.source,r))throw Error("false certificate");stats.proved++;if(verify(x.source,{...r,certificate:{...r.certificate,root:r.certificate.root-1}}))throw Error("tamper");stats.tamper++;}else stats[x.count===0?"unknownZero":"unknownPositive"]++;
 rows.push({t:x.t,count:x.count,status:r.status,metrics:r.metrics});}
 return {seed,count,stats,rows};
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign(Number(process.argv[2]||5112826),Number(process.argv[3]||30)),null,2));
