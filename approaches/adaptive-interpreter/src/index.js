"use strict";
const numeric = require("./portfolio.js");
const symbolic = require("./symbolic.js");
const relations = require("./relations.js");
const backend = source => source?.kind === "relations" ? relations : source?.kind === "permanent-pattern" ? symbolic : numeric;
exports.run = (source, goal, budgets) => backend(source).run(source, goal, budgets);
exports.verify = (source, goal, receipt, budget) => backend(source).verify(source, goal, receipt, budget);
exports.evaluateCircuit = symbolic.evaluate;
