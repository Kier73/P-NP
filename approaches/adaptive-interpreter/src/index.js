"use strict";
const numeric = require("./portfolio.js");
const symbolic = require("./symbolic.js");
const relations = require("./relations.js");
const backend = source => source?.kind === "relations" ? relations : source?.kind === "permanent-pattern" ? symbolic : numeric;
const mixed = require("./mixed.js");
const proof = require("./proof_portfolio.js");
const composer = require("./proof_composer.js");
const projected = require("./projected_proof.js");
const projectedProof = {
  run(source,goal,budgets){if(goal!=="decision")throw Error("intention");const p=projected.solve(source,budgets);return p.status==="proved-unsat"?{source:p.source,goal,status:"exact",decision:"UNSAT",value:null,method:"projected-proof",proof:p}:{source:p.source,goal,status:"UNKNOWN",decision:"UNKNOWN",method:"projected-proof",proof:p}},
  verify(source,goal,r,budget){return goal==="decision"&&r?.goal===goal&&r.status==="exact"&&r.decision==="UNSAT"&&r.value===null&&r.method==="projected-proof"&&r.source===r.proof?.source&&projected.verify(source,r.proof,budget)}
};
const composedProof = {
  run(source,goal,budgets){if(goal!=="decision")throw Error("intention");const p=composer.solve(source,budgets);return p.status==="proved-unsat"?{source:p.source,goal,status:"exact",decision:"UNSAT",value:null,method:"composed-proof",proof:p}:{source:p.source,goal,status:"UNKNOWN",decision:"UNKNOWN",method:"composed-proof",proof:p}},
  verify(source,goal,r,budget){return goal==="decision"&&r?.goal===goal&&r.status==="exact"&&r.decision==="UNSAT"&&r.value===null&&r.method==="composed-proof"&&r.source===r.proof?.source&&composer.verify(source,r.proof,budget)}
};
exports.run = (source, goal, budgets) => (source?.kind === "cnf" && budgets?.strategy === "projected-proof" ? projectedProof : source?.kind === "cnf" && budgets?.strategy === "composed-proof" ? composedProof : source?.kind === "cnf" && budgets?.strategy === "proof" ? proof : source?.kind === "cnf" && budgets?.strategy === "composed" ? mixed : backend(source)).run(source, goal, budgets);
exports.verify = (source, goal, receipt, budget) => (source?.kind === "cnf" && receipt?.method === "projected-proof" ? projectedProof : source?.kind === "cnf" && receipt?.method === "composed-proof" ? composedProof : source?.kind === "cnf" && ["local-affine","color-chart","boolean-closure"].includes(receipt?.method) ? proof : source?.kind === "cnf" && receipt?.method === "mixed-cnf" ? mixed : backend(source)).verify(source, goal, receipt, budget);
exports.evaluateCircuit = symbolic.evaluate;
exports.prepared = require("./prepared.js");
exports.temporal = require("./temporal.js");
exports.transition = require("./transition.js");
exports.recurrence = require("./recurrence.js");
exports.observers = require("./observers.js");

exports.spectralProjectors = require("./spectral_projectors.js");
exports.padicTime = require("./padic_time.js");
exports.generalNorm = require("./general_norm.js");
exports.normCone = require("./norm_cone.js");

exports.multiNorm = require("./multi_norm.js");
exports.stateNorm = require("./state_norm.js");
exports.normalizedBlocks = require("./normalized_blocks.js");
exports.mixedTime = require("./mixed_time.js");

exports.phaseOrbit = require("./phase_orbit.js");
exports.logicClosure = require("./logic_closure.js");
exports.affineLogic = require("./affine_logic.js");
exports.colorLogic = require("./color_logic.js");
exports.proof = proof;

exports.proofComposer = composer;

exports.implicationGround = require("./implication_ground.js");
exports.projectedProof = projected;

exports.projectionFabric = require("./projection_fabric.js");

exports.separatorGround = require("./separator_ground.js");
exports.separatorCount = require("./separator_count.js");

exports.hierarchicalCount = require("./hierarchical_count.js");
exports.conflictGround = require("./conflict_ground.js");

exports.groundMemory = require("./ground_memory.js");

exports.denseCount = require("./dense_count.js");

exports.solutionGeometry = require("./solution_geometry.js");

exports.generativeGeometry = require("./generative_geometry.js");

exports.dependencyGeometry = require("./dependency_geometry.js");

exports.persistentPaired = require("./persistent_paired.js");

exports.utilityMemory = require("./utility_memory.js");

exports.complexityIntention = require("./complexity_intention.js");
exports.factoredIntention = require("./factored_intention.js");

exports.canonicalFiber = require("./canonical_fiber.js");
exports.quotientObstruction = require("./quotient_obstruction.js");

exports.intentionPortfolio = require("./intention_portfolio.js");
exports.demandRefutation = require("./demand_refutation.js");
exports.watchedRefutation = require("./watched_refutation.js");

exports.residualPotential = require("./residual_potential.js");

exports.radiusGround = require("./radius_ground.js");

exports.languageObstruction = require("./language_obstruction.js");
exports.algorithmFormation = require("./algorithm_formation.js");
exports.conditionalProductGround = require("./conditional_product_ground.js");
exports.symbolicSeparatorGround = require("./symbolic_separator_ground.js");
exports.higherAffineGround = require("./higher_affine_ground.js");
exports.affineHotStart = require("./affine_hot_start.js");
