// SG-036: matched initial-phase ablation for the conflict solver.
"use strict";
const C = require("../src/conflict_ground.js");
const P = require("../src/intention_portfolio.js");
const T = require("../evidence/SG-035-targets.json");
const rows = [];
for (const target of T.targets) {
  const source = target.source;
  const cap = P.cap(source);
  const repair = P.repair(source, Math.floor(cap / 64), 33033);
  if (!Array.isArray(repair.phase) || repair.phase.length !== source.n) {
    throw new Error(`repair did not produce a complete phase: ${target.n}/${target.j}`);
  }
  const phases = [
    ["all-zero", Array(source.n).fill(0)],
    ["all-one", Array(source.n).fill(1)],
    ["repair-best", repair.phase],
    ["repair-best-inverted", repair.phase.map(x => 1 - x)]
  ];
  const arms = [];
  for (const [name, phase] of phases) {
    const remaining = cap - repair.metrics.work;
    const proposal = C.propose(source, { work: remaining, initialPhase: phase, propagation: "indexed" });
    let verification = 0;
    let verified = false;
    let finalStatus = "UNKNOWN";
    let reason = proposal.reason ?? null;
    if (proposal.status === "proposal") {
      const audit = {};
      verified = C.verify(source, { ...proposal, status: "exact" }, remaining - proposal.metrics.work, audit);
      verification = audit.work ?? 0;
      if (verified) {
        finalStatus = proposal.decision;
        reason = null;
      } else {
        reason = "verification-refused-or-cap";
      }
    }
    const total = repair.metrics.work + proposal.metrics.work + verification;
    if (total > cap) throw new Error(`combined budget exceeded: ${target.n}/${target.j}/${name}`);
    arms.push({
      phase: name,
      status: finalStatus,
      proposalStatus: proposal.status,
      reason,
      repairWork: repair.metrics.work,
      repairFlips: repair.metrics.flips,
      repairRestarts: repair.metrics.restarts,
      proposalWork: proposal.metrics.work,
      verificationWork: verification,
      totalWork: total,
      cap,
      decisions: proposal.metrics.decisions ?? null,
      conflicts: proposal.metrics.conflicts ?? null,
      propagations: proposal.metrics.propagations ?? null,
      learned: proposal.metrics.learned ?? null,
      independentlyVerified: verified
    });
  }
  rows.push({ source: { n: target.n, j: target.j }, arms });
}
console.log(JSON.stringify({
  experiment: "SG-036 initial-phase ablation",
  protocol: "same source and cap; identical repair prelude charged in every arm; only initial phase varies; indexed propagation fixed",
  results: rows
}, null, 2));
