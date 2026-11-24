"use strict";
const numeric = require("./portfolio.js");
const symbolic = require("./symbolic.js");
const relations = require("./relations.js");
const backend = source => source?.kind === "relations" ? relations : source?.kind === "permanent-pattern" ? symbolic : numeric;
const mixed = require("./mixed.js");
const proof = require("./proof_portfolio.js");
exports.run = (source, goal, budgets) => (source?.kind === "cnf" && budgets?.strategy === "proof" ? proof : source?.kind === "cnf" && budgets?.strategy === "composed" ? mixed : backend(source)).run(source, goal, budgets);
exports.verify = (source, goal, receipt, budget) => (source?.kind === "cnf" && ["local-affine","color-chart","boolean-closure"].includes(receipt?.method) ? proof : source?.kind === "cnf" && receipt?.method === "mixed-cnf" ? mixed : backend(source)).verify(source, goal, receipt, budget);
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
