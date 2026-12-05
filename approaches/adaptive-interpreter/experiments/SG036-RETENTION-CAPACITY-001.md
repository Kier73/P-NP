# SG-036 — Active learned-clause capacity curve

**Experiment:** SG036-RETENTION-CAPACITY-001  
**Sources:** eight fixed unplanted formulas from SG036-RETENTION-HOLDOUT-001  
**Active learned-clause caps:** 8, 16, 32, 64, 128  
**Work cap:** 3,000,000 per source and policy

## Question

Does the LBD-first retention advantage persist across a range of active learned-clause capacities, or was the cap of 32 a lucky setting?

## Protocol

Using the same eight deterministic source formulas as the held-out experiment, compare retain-all with FIFO and LBD-recency at equal active capacities of 8, 16, 32, 64, and 128. LBD-use-rate at cap 32 is retained as a reference, not retuned. All arms use the same activity branching, indexed propagation, formula, and 3,000,000 source-specific work cap. Verification, if reached, is included in that cap.

The test records decisions, conflicts, propagations, learned count, active/deleted/terminal proof counts, retained-vs-evicted quality, and exact source SHA-256 digests. Small UNSAT fixtures verify that representative tight and wide capacities still preserve the complete independently checkable proof archive and reject tampered proofs.

## Results

Pending cross-platform workflow.

## Interpretation discipline

This is a capacity-sensitivity experiment on the same held-out source corpus, not another independent generalization sample. A higher decision/conflict/propagation count under this implementation-specific work meter is search activity, not wall-clock performance or mathematical progress. UNKNOWN remains distinct from SAT and UNSAT.

## Validation

Dedicated workflow runs on Ubuntu and Windows. Reproduction: \`node approaches/adaptive-interpreter/experiments/sg036_retention_capacity.js\`.
