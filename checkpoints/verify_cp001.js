// Verify immutable local artifact identities and outcome accounting.
// The CI workflow independently executes the four generators before this check.
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");
const root = path.resolve(__dirname, "..");
const read = p => JSON.parse(fs.readFileSync(path.join(root,p),"utf8"));
const cp = read("checkpoints/CP-001.json");
assert.equal(cp.schema,"p-np.research-checkpoint.v1");
assert.equal(cp.id,"CP-001");
assert.equal(cp.conjectures.classical,"unresolved");
assert.equal(cp.conjectures.algebraic,"no-counterexample-found");
assert.equal(cp.conjectures.rankPrice,"full-spectral-price-exclusion-unresolved");
assert.equal(cp.conjectures.network,"no-near-unit-unequal-power-restriction-found");
for(const a of cp.artifacts){
  assert.match(a.path,/^approaches\/spectral-grounds\/(evidence|experiments|papers)\/[A-Za-z0-9_.-]+$/);
  const b=fs.readFileSync(path.join(root,a.path));
  const sha=crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");
  assert.equal(sha,a.gitBlobSha,a.path);
}
const base="approaches/spectral-grounds/evidence/";
const j=read(base+"SG-010.json"), f=read(base+"conjecture-benchmarks.json");
const a=read(base+"adaptive-checkpoint.json"),g=read(base+"graph-identity-checkpoint.json");
const count=(rows,s)=>rows.filter(r=>r.status===s).length;
assert.deepEqual(cp.outcomes.joint,{cases:j.cases,affineQueries:j.queries,norms:j.norms,rankChecks:j.rankChecks});
assert.deepEqual(cp.outcomes.frontier,{satExact:count(f.sat,"exact"),satUnknown:count(f.sat,"unknown-width")+count(f.sat,"unknown-work"),permanentExact:count(f.permanent,"exact"),permanentUnknown:count(f.permanent,"unknown-width")+count(f.permanent,"unknown-work")});
assert.equal(cp.budget.frontierWidth,f.budgets.width);
assert.equal(cp.budget.candidateTransitions,f.budgets.candidateTransitions);
for(const r of [...f.sat,...f.permanent]){
  if(r.status==="exact"){assert.notEqual(r.value,null);if(r.expected!==null)assert.equal(r.value,r.expected);}
  else {assert.equal(r.value,null);if("decision" in r)assert.equal(r.decision,"UNKNOWN");}
}
assert.deepEqual(cp.outcomes.adaptive,{parityExact:a.sat.filter(r=>r.decision==="SAT"||r.decision==="UNSAT").length,permanentExact:count(a.permanent,"exact"),permanentUnknown:count(a.permanent,"unknown-rank")});
assert(a.corruptedParityRejected && a.corruptedFactorRejected);
for(const r of a.permanent)if(r.status==="exact")assert.equal(r.value,r.expected);
const m4=g.records.find(r=>r.m===4&&r.a===1&&r.b===1);
assert.deepEqual(cp.outcomes.graph,{positiveControls:count(g.records,"exact-proportional"),rejectedCandidates:count(g.records,"excluded-by-nonzero-residual"),nearUnitM4Residual:m4.residual,modulus:g.prime});
for(const r of g.records){
  const d=((r.norm.value*r.targetNorm-r.overlap.value**2)%g.prime+g.prime)%g.prime;
  assert.equal(d,r.residual);
  if(r.status==="exact-proportional"){assert(r.exact&&r.exact.residual==="0"&&BigInt(r.exact.overlap)!==0n);}
  else assert.notEqual(d,0);
}
console.log("CP-001: "+cp.artifacts.length+" artifact identities and all outcome classes verified.");
