// SG-027: discover locally certified total functional graphs and navigate their exact residual image.
function makeGenerative(G) {
  "use strict";
  const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),copy=x=>JSON.parse(JSON.stringify(x));
  const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
  const uniq=x=>[...new Set(x)].sort((a,b)=>a-b),scope=c=>uniq(c.map(Math.abs)),taut=c=>c.some(l=>c.includes(-l));
  const bounded=(x,max)=>Number.isSafeInteger(x)&&x>=0&&x<=max;
  function meter(limit){if(!bounded(limit,20000000))throw Error("budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
  function index(inputs,a){let k=0;for(let i=0;i<inputs.length;i++)k+=a.get(inputs[i])*(2**i);return k;}
  function decode(free,gates,bits,M=null){const a=new Map(free.map((v,i)=>[v,bits[i]]));for(let j=gates.length-1;j>=0;j--){const g=gates[j];M?.tick(g.inputs.length+1);a.set(g.output,g.table[index(g.inputs,a)]);}return a;}
  function candidates(s,width,M){
    const scopes=new Map(),inc=new Map(),cs=s.clauses.map(c=>scope(c));
    for(let i=0;i<cs.length;i++){const v=cs[i];M.tick(v.length+1);if(!v.length||v.length>width||taut(s.clauses[i]))continue;scopes.set(v.join(","),v);for(const x of v){if(!inc.has(x))inc.set(x,[]);inc.get(x).push(i);}}
    const out=[];
    for(const v of scopes.values()){
      const V=new Set(v),ids=new Set();for(const x of v)for(const i of inc.get(x)||[]){M.tick();if(cs[i].every(y=>V.has(y)))ids.add(i);}
      for(const output of v){
        const inputs=v.filter(x=>x!==output),pool=[...ids].filter(i=>cs[i].includes(output)&&(v.length===1||cs[i].length>1)).sort((a,b)=>a-b);
        if(!pool.length)continue;
        const table=[];let good=true;
        for(let k=0;k<2**inputs.length;k++){
          let allowed=[];
          for(let b=0;b<2;b++){
            const a=new Map(inputs.map((x,j)=>[x,k>>j&1]));a.set(output,b);
            let yes=true;for(const i of pool){const c=s.clauses[i];M.tick(c.length+1);if(!c.some(l=>a.get(Math.abs(l))===Number(l>0))){yes=false;break;}}
            if(yes)allowed.push(b);
          }
          if(allowed.length!==1){good=false;break;}table.push(allowed[0]);
        }
        if(good)out.push({output,inputs,table,clauses:pool});
      }
    }
    return out;
  }
  function select(s,cs,M){
    const free=new Set(Array.from({length:s.n},(_,i)=>i+1)),gates=[];let remaining=cs;
    while(remaining.length){
      const usage=new Map();for(const g of remaining)for(const v of g.inputs){M.tick();usage.set(v,(usage.get(v)||0)+1);}
      let best=null;
      for(const g of remaining){M.tick();if(!best||(usage.get(g.output)||0)<(usage.get(best.output)||0)||((usage.get(g.output)||0)===(usage.get(best.output)||0)&&(g.clauses.length>best.clauses.length||g.clauses.length===best.clauses.length&&g.output>best.output)))best=g;}
      gates.push(best);free.delete(best.output);
      remaining=remaining.filter(g=>{M.tick();return g.output!==best.output&&!g.inputs.includes(best.output);});
    }
    return {free:[...free],gates};
  }
  // Pull back only residual clauses; selected complete local graphs already
  // imply their own clauses. Supports are discovered lazily, per clause.
  function pull(s,free,gates,width,M,independent=false){
    const covered=new Set(gates.flatMap(g=>g.clauses)),defs=new Map(gates.map(g=>[g.output,g])),pos=new Map(free.map((v,i)=>[v,i+1])),clauses=[],scopes=[];
    for(let id=0;id<s.clauses.length;id++){
      const c=s.clauses[id];M.tick(c.length+1);if(covered.has(id)||taut(c))continue;
      const need=new Set(),leaves=new Set(),todo=scope(c);
      while(todo.length){const v=todo.pop();M.tick();if(need.has(v))continue;need.add(v);const g=defs.get(v);if(g)todo.push(...g.inputs);else leaves.add(v);}
      const V=uniq(leaves);if(V.length>width)throw Error("residual-width");
      const local=gates.filter(g=>{M.tick();return need.has(g.output);});
      let bad=0;
      for(let k=0;k<2**V.length;k++){
        M.tick();const b=V.map((_,j)=>k>>j&1);
        let sat;
        if(independent){
          const values=new Map(V.map((v,j)=>[v,b[j]]));
          // Evaluate the graph recursively from its free coordinates.
          function value(v){M.tick();if(values.has(v))return values.get(v);const g=defs.get(v);let at=0;for(let j=0;j<g.inputs.length;j++)at+=value(g.inputs[j])*2**j;const x=g.table[at];values.set(v,x);return x;}
          sat=c.some(l=>value(Math.abs(l))===Number(l>0));
        }else{const a=decode(V,local,b,M);sat=c.some(l=>a.get(Math.abs(l))===Number(l>0));}
        if(!sat){clauses.push(V.map((v,j)=>b[j]?-pos.get(v):pos.get(v)));bad++;if(clauses.length>49999)throw Error("residual-cap");}
      }
      scopes.push({clause:id,width:V.length,forbidden:bad});
    }
    // The existing cube engine requires at least one coordinate; if the chart
    // has no free coordinates, fix a synthetic dummy to zero, preserving count.
    if(!free.length)clauses.push([-1]);
    return {source:{kind:"cnf",n:Math.max(1,free.length),clauses},scopes};
  }
  function replay(s,r,{verification=20000000}={},audit={}){
    let M;try{
      M=meter(verification);if(!valid(s)||r?.source!==bind(s)||!bounded(r.residualWidth,12)||!Array.isArray(r.gates)||r.gates.length>s.n)return null;
      const free=new Set(Array.from({length:s.n},(_,i)=>i+1));
      for(const g of r.gates){
        if(!g||!free.has(g.output)||!Array.isArray(g.inputs)||g.inputs.length>7||!same(uniq(g.inputs),g.inputs)||g.inputs.some(v=>v===g.output||!free.has(v))||!Array.isArray(g.table)||g.table.length!==2**g.inputs.length||!g.table.every(b=>b===0||b===1)||!Array.isArray(g.clauses)||!g.clauses.length||!same(uniq(g.clauses),g.clauses))return null;
        const V=[...g.inputs,g.output],allowed=Array(2**V.length).fill(true);
        for(const i of g.clauses){
          if(!Number.isInteger(i)||i<0||i>=s.clauses.length||!s.clauses[i].every(l=>V.includes(Math.abs(l))))return null;
          const c=s.clauses[i];let mask=0,want=0;for(const l of c){M.tick();const bit=2**V.indexOf(Math.abs(l));if(mask&bit&&Boolean(want&bit)!==(l<0)){mask=-1;break;}mask|=bit;if(l<0)want|=bit;}
          if(mask<0)continue;for(let k=0;k<allowed.length;k++){M.tick();if((k&mask)===want)allowed[k]=false;}
        }
        for(let k=0;k<g.table.length;k++){M.tick();if(allowed[k]!== (g.table[k]===0)||allowed[k+g.table.length]!== (g.table[k]===1))return null;}
        free.delete(g.output);
      }
      if(!same([...free],r.free))return null;
      const q=pull(s,r.free,r.gates,r.residualWidth,M,true);
      if(!same(q.source,r.residual)||!same(q.scopes,r.scopes))return null;
      const a={};if(!G.verify(q.source,r.cover,{verification:verification-M.work},a))return null;M.tick(a.work);
      const g=r.cover.geometry;
      if(r.status!==g.status||r.count!==g.count||r.lower!==g.lower||r.upper!==g.upper)return null;
      return g;
    }catch{return null;}finally{if(M)audit.work=M.work;}
  }
  function verify(s,r,options={},audit={}){return replay(s,r,options,audit)!==null;}
  function discover(s,{width=5,residualWidth=8,work=5000000,verification=20000000,coverWork=5000000,nodeCap=20000}={}){
    if(!valid(s)||!bounded(width,8)||width<1||!bounded(residualWidth,12)||!bounded(coverWork,20000000))throw Error("options");
    const M=meter(work);let metrics={candidates:0,definitions:0,work:0};
    try{
      const cs=candidates(s,width,M);metrics.candidates=cs.length;
      const {free,gates}=select(s,cs,M);metrics.definitions=gates.length;
      const q=pull(s,free,gates,residualWidth,M);metrics.work=M.work;
      const cover=G.discover(q.source,{work:coverWork,verification,nodeCap});
      if(!cover.geometry)return {status:"UNKNOWN",reason:"cover-refused",metrics};
      const {status,count,lower,upper}=cover.geometry;
      const r={source:bind(s),status,count,lower,upper,free,gates,residualWidth,residual:q.source,scopes:q.scopes,cover,metrics};
      const audit={};if(!verify(s,r,{verification},audit))return {status:"UNKNOWN",reason:"verification-refused",metrics,verificationWork:audit.work};
      return {...r,verificationWork:audit.work};
    }catch(e){if(["work","residual-width","residual-cap"].includes(e.message)||e instanceof RangeError)return {status:"UNKNOWN",reason:e instanceof RangeError?"stack":e.message,metrics:{...metrics,work:M.work}};throw e;}
  }
  function admit(s,r,options={}){
    const S=copy(s),R=copy(r),audit={};if(!verify(S,R,options,audit)||R.status!=="exact")return {status:"UNKNOWN",reason:"exact-chart-required",verificationWork:audit.work};
    const n=R.residual.n,segments=[];let count=0n;
    for(const cube of R.cover.geometry.cubes){const fixed=new Map(cube.map(l=>[Math.abs(l),Number(l>0)])),V=Array.from({length:n},(_,i)=>i+1).filter(v=>!fixed.has(v)),size=1n<<BigInt(V.length);segments.push({fixed,V,start:count,end:count+size});count+=size;}
    const validWitness=w=>Array.isArray(w)&&w.length===S.n&&w.every(b=>b===0||b===1)&&S.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
    function unrank(k){
      if(typeof k!=="string"||!/^(0|[1-9][0-9]*)$/.test(k)||k.length>1234)return null;
      const t=BigInt(k);if(t>=count)return null;const q=segments.find(q=>t>=q.start&&t<q.end);let j=t-q.start;
      const b=Array(n).fill(0);for(const [v,x] of q.fixed)b[v-1]=x;for(const v of q.V){b[v-1]=Number(j&1n);j>>=1n;}
      const a=decode(R.free,R.gates,b),w=Array.from({length:S.n},(_,i)=>a.get(i+1));return validWitness(w)?w:null;
    }
    function rank(w){if(!validWitness(w))return null;const b=R.free.length?R.free.map(v=>w[v-1]):[0],q=segments.find(q=>[...q.fixed].every(([v,x])=>b[v-1]===x));if(!q)return null;let k=q.start;for(let j=0;j<q.V.length;j++)if(b[q.V[j]-1])k+=1n<<BigInt(j);return String(k);}
    return {status:"admitted",count:String(count),verificationWork:audit.work,rank,unrank};
  }
  return {discover,verify,admit};
}
module.exports=makeGenerative(require('./solution_geometry.js'));
