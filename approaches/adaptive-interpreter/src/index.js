"use strict";
const numeric = require("./portfolio.js");
const symbolic = require("./symbolic.js");
const relations = require("./relations.js");
const backend = source => source?.kind === "relations" ? relations : source?.kind === "permanent-pattern" ? symbolic : numeric;
const mixed = require("./mixed.js");
exports.run = (source, goal, budgets) => (source?.kind === "cnf" && budgets?.strategy === "composed" ? mixed : backend(source)).run(source, goal, budgets);
exports.verify = (source, goal, receipt, budget) => (source?.kind === "cnf" && receipt?.method === "mixed-cnf" ? mixed : backend(source)).verify(source, goal, receipt, budget);
exports.evaluateCircuit = symbolic.evaluate;
