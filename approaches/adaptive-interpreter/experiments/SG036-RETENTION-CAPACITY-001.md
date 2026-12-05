# SG-036 — Active learned-clause capacity curve

**Experiment:** SG036-RETENTION-CAPACITY-001  
**Sources:** eight fixed unplanted formulas from SG036-RETENTION-HOLDOUT-001  
**Active learned-clause caps:** 8, 16, 32, 64, 128  
**Work cap:** 3,000,000 per source and policy

## Question

Does the LBD-first retention advantage persist across a range of active learned-clause capacities, or was cap 32 a lucky setting?

## Protocol

Using the same eight deterministic source formulas as the held-out experiment, compare retain-all with FIFO and LBD-recency at equal active capacities of 8, 16, 32, 64, and 128. LBD-use-rate at cap 32 is retained as a fixed reference, not retuned. All arms use the same activity branching, indexed propagation, formula, and 3,000,000 source-specific work cap. Verification, if reached, is included in that cap.

The test asserts the exact eight SHA-256 identities from SG036-RETENTION-HOLDOUT-001 before running any arm. It records decisions, conflicts, propagations, learned count, active/deleted/terminal proof counts, and retained-vs-evicted quality. Small UNSAT fixtures test the tight and wide capacity endpoints under indexed and watched propagation; each requires an actual eviction, live-reason protection, independent RUP acceptance, and tamper rejection.

## Results

The dedicated workflow passed on Ubuntu and Windows with byte-identical results. All 96 large-instance arms (8 sources × 12 policies) returned UNKNOWN(work); no SAT or UNSAT proposal was produced, so independent verification was not reached on the large cases.

| Policy | Decisions | Conflicts | Propagations |
|---|---:|---:|---:|
| Retain-all | 4,506 | 3,179 | 173,695 |
| FIFO, cap 8 | 15,872 | 10,322 | 558,380 |
| FIFO, cap 16 | 14,772 | 9,749 | 520,738 |
| FIFO, cap 32 | 12,098 | 8,334 | 445,081 |
| FIFO, cap 64 | 8,928 | 6,290 | 343,013 |
| FIFO, cap 128 | 6,401 | 4,449 | 242,094 |
| LBD-recency, cap 8 | 15,613 | 10,305 | 572,921 |
| LBD-recency, cap 16 | 15,045 | 10,149 | 576,002 |
| LBD-recency, cap 32 | 13,862 | 9,573 | 547,100 |
| LBD-recency, cap 64 | 11,684 | 8,267 | 480,256 |
| LBD-recency, cap 128 | 8,217 | 5,796 | 326,836 |
| LBD-use-rate, cap 32 | 14,045 | 9,640 | 556,074 |

The capacity curve is strongly non-monotonic in relation to the amount of search activity: smaller databases permit many more decisions under the fixed abstract work meter. For FIFO, decisions decline at every step from cap 8 through 128. LBD-recency peaks at cap 8 for decisions and cap 16 for propagations, then declines as the cap grows.

The policy ranking depends on capacity:

| Cap | FIFO decisions | LBD-recency decisions | LBD-recency relative to FIFO |
|---:|---:|---:|---:|
| 8 | 15,872 | 15,613 | -1.6% |
| 16 | 14,772 | 15,045 | +1.8% |
| 32 | 12,098 | 13,862 | +14.6% |
| 64 | 8,928 | 11,684 | +30.9% |
| 128 | 6,401 | 8,217 | +28.4% |

At cap 8, the quality ranking is not better by decision count; FIFO is slightly ahead. At cap 16 it has a small advantage. At caps 32–128, LBD-first clearly wins, with its largest relative edge at cap 64. The LBD-first advantage therefore becomes more important as the active database has room to retain more competing clauses. When the cap is extremely tight, simply keeping the active set very small dominates the difference between these two rankings in several of the measured metrics.

## Interpretation

- The result from the prior experiments was not tied to cap 32: LBD-recency beats FIFO in decisions at caps 16, 32, 64, and 128, and the lead is substantial from 32 upward.
- Cap 8 is a different regime: FIFO produces slightly more decisions, while LBD-recency produces more propagations. This is not a clean ranking winner.
- Smaller active databases produce more search operations under the meter. This is consistent with lower propagation/index inspection cost, but more decisions or conflicts do not mean the solver is closer to a proof.
- The apparent throughput peak at a very small cap could represent efficient search or destructive forgetting that increases repeated work. All large arms remain UNKNOWN, so this test cannot discriminate between those explanations.
- The best active capacity cannot be selected from these results. A subsequent test must give the policies a larger work envelope and measure verified outcomes, proof production, and/or reproducible progress indicators—not only decisions.
- The work meter is implementation-specific and is not wall-clock time. These eight formulas are a fixed corpus reused for capacity sensitivity, not another independent generalization sample. No conclusion about satisfiability or P vs NP follows.

## Proof-archive regression

All eight endpoint regressions passed: FIFO and LBD-recency at caps 8 and 128, each under indexed and watched propagation. Every small blocked-UNSAT run evicted an active learned clause, preserved the four-clause proof archive, protected a live reason, passed independent RUP verification, and rejected a tampered proof.

## Validation

- Dedicated workflow [run 47548743981](https://github.com/Kier73/P-NP/actions/runs/47548743981) — passed on Ubuntu and Windows with byte-identical output.
- The experiment asserts all eight expected held-out formula hashes before executing the matrix.
- Reproduction: node approaches/adaptive-interpreter/experiments/sg036_retention_capacity.js.
