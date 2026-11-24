"use strict";
const fs = require("node:fs");
const mixed = require("../adaptive-interpreter/src/mixed.js");
const { source, goal } = JSON.parse(fs.readFileSync(0, "utf8"));
const start = process.hrtime.bigint();
const receipt = mixed.run(source, goal);
const produced = process.hrtime.bigint();
const verified = receipt.status === "exact" && mixed.verify(source, goal, receipt);
const checked = process.hrtime.bigint();
if (receipt.status === "exact" && !verified) throw Error("source verification failed");
process.stdout.write(JSON.stringify({
  result: verified ? (goal === "decision" ? receipt.decision : String(receipt.value)) : "UNKNOWN",
  verified, receipt, produce_ns: String(produced-start), check_ns: String(checked-produced)
}, (_, value) => typeof value === "bigint" ? value.toString() : value));
