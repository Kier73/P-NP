// SG-036 follow-up: matched portfolio-stage ablation on the dense residual set.
"use strict";
const P = require("../src/intention_portfolio.js");
const T = require("../evidence/SG-035-targets.json");
const policies = ["conflict", "repair", "hall", "short", "composed"];
const rows = [];
for (const target of T.targets) {
  const source = target.source;
  const cap = P.cap(source);
  const arms = [];
  for (const policy of policies) {
    const result = P.run(source, { policy, work: cap, seed: 33033 });
    if (result.metrics.work > cap) {
      throw new Error(`work cap exceeded: ${target.n}/${target.j}/${policy}`);
    }
    let independentlyVerified = null;
    if (result.status === "SAT" || result.status === "UNSAT") {
      const audit = {};
      independentlyVerified = P.verify(source, result, cap, audit);
      if (!independentlyVerified) {
        throw new Error(`decision failed independent verification: ${target.n}/${target.j}/${policy}`);
      }
    }
    arms.push({
      policy,
      status: result.status,
      reason: result.reason ?? null,
      method: result.method ?? null,
      work: result.metrics.work,
      cap: result.metrics.cap,
      verification: result.metrics.verification ?? null,
      attempts: result.metrics.attempts.map(a => ({
        method: a.method,
        status: a.status,
        reason: a.reason ?? null,
        decision: a.decision ?? null,
        work: a.work,
        flips: a.flips ?? null,
        restarts: a.restarts ?? null
      })),
      independentlyVerified
    });
  }
  rows.push({ source: { n: target.n, j: target.j }, cap, arms });
}
const summary = rows.map(row => ({
  source: row.source,
  cap: row.cap,
  arms: row.arms.map(a => ({
    policy: a.policy,
    status: a.status,
    reason: a.reason,
    work: a.work,
    stages: a.attempts.map(s => ({ method: s.method, status: s.status, work: s.work, flips: s.flips, restarts: s.restarts })),
    independentlyVerified: a.independentlyVerified
  }))
}));
console.log(JSON.stringify({
  experiment: "SG-036 portfolio-stage ablation",
  protocol: "same four SG-035 residuals, same seed, same full source-specific cap; one policy per isolated run",
  policies,
  results: summary
}, null, 2));
