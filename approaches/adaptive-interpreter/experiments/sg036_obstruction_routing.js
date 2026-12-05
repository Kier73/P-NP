// SG-036 follow-up: measure whether a qualified language exclusion can route
// the original intention into the composed portfolio under the same work cap.
"use strict";
const A = require("../src/language_obstruction.js");
const F = require("../src/algorithm_formation.js");
const P = require("../src/intention_portfolio.js");
const targets = require("../evidence/SG-035-targets.json");

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

const results = [];
for (const target of targets.targets) {
  const source = target.source;
  const cap = P.cap(source);

  // Matched baseline: qualify the obstruction, but do not dispatch a fallback.
  const direct = F.run(source, { pilot: false, routeExcluded: false });
  assert(
    direct.status === "UNKNOWN" &&
      direct.reason === "language-excluded" &&
      F.verifyFailure(source, direct),
    `baseline obstruction did not independently verify for ${target.n}/${target.j}`
  );

  // Treatment: same source, same cap, with the composed portfolio enabled.
  const routed = F.run(source, { pilot: false, routeExcluded: true });
  const dispatch = routed.metrics.attempts.find(
    (attempt) => attempt.method === "obstruction-routed-composed"
  );
  assert(dispatch, `composed fallback was not dispatched for ${target.n}/${target.j}`);
  assert(routed.metrics.work <= cap, `shared work cap exceeded for ${target.n}/${target.j}`);
  assert(dispatch.work === routed.route?.work ||
    routed.method === "obstruction-portfolio",
    `fallback accounting is not represented in the result for ${target.n}/${target.j}`
  );

  if (routed.method === "obstruction-portfolio") {
    assert(
      (routed.status === "SAT" || routed.status === "UNSAT") && F.verify(source, routed),
      `routed decision did not independently verify for ${target.n}/${target.j}`
    );
  } else {
    assert(
      routed.status === "UNKNOWN" &&
        routed.reason === "language-excluded" &&
        routed.route?.status === "UNKNOWN" &&
        F.verifyFailure(source, routed),
      `routed refusal did not preserve the qualified obstruction for ${target.n}/${target.j}`
    );
  }

  results.push({
    source: { n: target.n, j: target.j },
    cap,
    baseline: {
      status: direct.status,
      reason: direct.reason,
      work: direct.metrics.work
    },
    routed: {
      status: routed.status,
      method: routed.method ?? null,
      reason: routed.reason ?? null,
      work: routed.metrics.work,
      fallback: {
        status: dispatch.status,
        reason: dispatch.reason,
        work: dispatch.work
      },
      independentlyVerified:
        routed.method === "obstruction-portfolio"
          ? F.verify(source, routed)
          : F.verifyFailure(source, routed)
    }
  });
}

console.log(JSON.stringify({
  experiment: "SG-036 obstruction-directed composed routing",
  protocol: "matched source and cap; pilot disabled in both arms",
  targetCount: results.length,
  results
}, null, 2));
