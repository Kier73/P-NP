# SG-036 — Held-out learned-clause retention generalization

**Experiment:** SG036-RETENTION-HOLDOUT-001  
**Fresh sources:** eight unplanted random 3-CNF formulas  
**Sizes:** n=192 and n=384, two formulas each per seed  
**Seeds:** 3503502 and 3503503  
**Clause density:** floor(4.26n)  
**Active learned-clause cap:** 32  
**Work cap:** 3,000,000 per arm

## Question

Do the apparent gains from LBD-first and effective-use-aware retention persist on new formulas generated after the original SG-035 four-source tuning set?

## Source construction

Uses the SG-034/035 deterministic random 3-CNF generator family: unique triples of variables, independent literal signs, and approximately 4.26 clauses per variable. The exact random-call schedule is preserved by executing the same 128-source small-instance differential-generation prelude before generating the held-out cases. New seeds 3503502 and 3503503 produce two unplanted instances at each of n=192 and n=384. Hidden random assignments are generated internally by the common generator function but no planted clauses are added for j=0,1; assignments are discarded and never passed to any solver. “Unplanted” does not mean UNSAT.

Each formula is bound by its SHA-256 digest over canonical JSON with fields kind, n, and clauses, so the generated corpus can be independently reproduced and identified. The solver receives only the CNF source object.

| Seed | n | j | Clauses | SHA-256 |
|---|---:|---:|---:|---|
| 3503502 | 192 | 0 | 817 | 61cbb187e435616bfe1d0668667c3a7ee31d66c203909d322a44b784ffa347ce |
| 3503502 | 192 | 1 | 817 | 7966eb03cd9b4f7065087f328a4df1f5ebc6305ae71d4148036857d6e9e02e7b |
| 3503502 | 384 | 0 | 1,635 | 9768781baa63ba92a67650b601ac2a522f15490e61a81503f833890a2e401025 |
| 3503502 | 384 | 1 | 1,635 | a1d93af3eb6486f86f2b250e302aee7321b95935db8e4eaf67dacb43e3e95d22 |
| 3503503 | 192 | 0 | 817 | 1b5a4b2a06635cddf720e140fbc4150d8ad9d2a2874f312629ecbadbe1f118b4 |
| 3503503 | 192 | 1 | 817 | 9c89c5038c62dc8cc0ee2a358f4c0592290ed8619d643fc4c0188220a395d482 |
| 3503503 | 384 | 0 | 1,635 | 0dbb04106492ba01057817003d5b862c0321e0f303c64a127bcfc0b689bdea3b |
| 3503503 | 384 | 1 | 1,635 | dd826e8ea7592ef5736620a1cccba4e4a55b879b5500cb58136ce2b4794a6806 |

## Protocol

Compare retain-all, FIFO, LBD-recency, LBD-FIFO, LBD-effective-use-rate, and LBD-effective-use-count. Every policy receives the same 3,000,000 source-specific work cap and active learned-clause cap 32 (for bounded policies), with the same activity branching and indexed propagation. Proposal verification, if any, is charged against the same cap. Outcomes remain distinct: SAT and UNSAT require independent verification; UNKNOWN is not reclassified.

The implementation preserves the complete ordered learned proof archive and protects clauses still referenced as live assignment reasons. A terminal empty clause in an UNSAT certificate is accounted as a proof marker, not as an active or evicted propagation clause. The metrics expose that distinction.

## Results

The dedicated workflow passed on Ubuntu and Windows with byte-identical output. All 48 large-instance arms returned UNKNOWN(work); no SAT or UNSAT proposal was produced and independent verification was not reached on these eight held-out sources.

| Policy | Decisions | Conflicts | Propagations |
|---|---:|---:|---:|
| Retain-all | 4,506 | 3,179 | 173,695 |
| FIFO | 12,098 | 8,334 | 445,081 |
| LBD then recency | 13,862 | 9,573 | 547,100 |
| LBD then FIFO | 13,871 | 9,493 | 551,488 |
| LBD then use-rate | 14,045 | 9,640 | 556,074 |
| LBD then use-count | 13,846 | 9,593 | 554,592 |

Under the same abstract work cap, each LBD-first policy produced about 3.07 times as many decisions as retain-all and about 14.5% more than FIFO. This is the robust result of the holdout: LBD-first retention generalizes better than FIFO and retain-all on all eight tested sources.

The more specific tie-breaker result is weaker. LBD/use-rate led the aggregate by only 1.25% over LBD/FIFO and 1.3% over LBD/recency. The size-stratified totals show scale dependence:

| n | Retain-all | FIFO | LBD/recency | LBD/FIFO | LBD/use-rate | LBD/use-count |
|---|---:|---:|---:|---:|---:|---:|
| 192 | 2,657 | 7,634 | 8,663 | 8,728 | 8,530 | 8,661 |
| 384 | 1,849 | 4,464 | 5,199 | 5,143 | 5,515 | 5,185 |

Use-rate trails the best other tie-breakers on both n=192 seeds, but leads on both n=384 formulas in the second seed and both n=384 formulas combined. The old SG-035 development set had suggested a different scale pattern. Thus the marginal win for use-rate is not stable enough to promote it as a universal tie-breaker. The consistent signal is LBD-first retention; the best second-order ranking remains open.

### What stayed active?

The pooled active/evicted diagnostics show that effective-use-aware ranking does separate the populations, but the resulting correlation should not be confused with independent evidence of usefulness:

| Policy | Active mean LBD | Evicted mean LBD | Active effective-use rate | Evicted effective-use rate |
|---|---:|---:|---:|---:|
| FIFO | 11.39 | 10.37 | 11.28% | 8.04% |
| LBD then recency | 5.04 | 10.24 | 11.31% | 15.24% |
| LBD then FIFO | 5.19 | 10.35 | 14.39% | 15.01% |
| LBD then use-rate | 5.35 | 10.28 | 22.91% | 15.70% |
| LBD then use-count | 5.27 | 10.50 | 20.41% | 14.62% |

The rate policy's retained clauses have a higher subsequent effective-use rate than its evicted clauses, as expected from using that rate as a tie-breaker. It also has the highest aggregate throughput in this sample, but only by a small margin. The active/evicted separation does not prove these clauses are intrinsically more useful outside the solver trajectories that selected them.

### Proof archive and interruption atomicity

All ten bounded-policy proof-archive regressions passed: five policies under indexed propagation and the same five under watched propagation. Each small blocked-UNSAT run preserved its four-clause archive after eviction, passed independent RUP verification, and rejected a tampered archive.

The additional interruption sweep tested 1,025 work budgets under each propagation method (2,050 runs total). It recorded 2,626 learned-clause construction attempts and 5 budget refusals under indexed propagation, and 2,587 attempts and 13 refusals under watched propagation. In 3 indexed and 7 watched refusals, the solver had already learned clauses before the subsequent clause-construction precharge was refused. In every case, the active learned count + evicted learned count + terminal proof markers equalled the complete proof archive; no partial learned clause was left committed.

This exposed and fixed an interrupted-operation boundary: clause construction now precharges the full insertion cost before mutating the working database or proof archive. The work cap therefore stops the operation before the state transition, rather than leaving a half-inserted clause.

## Interpretation

- LBD-first retention's large throughput advantage over FIFO and retain-all persisted on eight fresh formulas from the same generator family.
- Effective-use-rate and effective-use-count are not stable universal winners. Their small aggregate differences shift with source size and seed.
- The stronger invariant is now explicit and tested: an interrupted clause insertion is atomic, and the active/evicted partition plus terminal proof markers reconciles exactly with the full archive.
- All eight sources remain UNKNOWN(work) under every policy. More decisions, propagations, or conflicts under this implementation-specific meter are search activity, not elapsed-time speedup or mathematical progress.
- These eight sources are a held-out sample from the same generator family, not an independent distribution or a general theorem. No conclusion about satisfiability or P vs NP follows.

## Validation

- Dedicated workflow [run 47548316275](https://github.com/Kier73/P-NP/actions/runs/47548316275) — passed on Ubuntu and Windows with byte-identical output.
- The same workflow verifies the proof archive and atomic insertion interruption sweeps on both platforms.
- Reproduction: node approaches/adaptive-interpreter/experiments/sg036_retention_heldout.js.
