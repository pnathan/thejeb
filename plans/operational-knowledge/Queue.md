# Unified proof queue and run record

[Plan](README.md) · [All 498 cards](proof-queue.tsv) · [Evidence by card](checked.tsv) · [Source statements](source-claims.tsv) · [Annotated bibliography](../../annotated-bibliography.pdf) · [Theorem graph](../../tools/theorems/README.md)

| Scope | Checked | Open | Total |
|---|---:|---:|---:|
| S cards | 87 | 33 | 120 |
| T cards | 60 | 53 | 113 |
| L cards | 90 | 36 | 126 |
| R02 comparisons and processes | 23 | 9 | 32 |
| Operators and data | 50 | 15 | 65 |
| Vigneaux | 25 | 17 | 42 |
| **All** | **335** | **163** | **498** |

The [first run](Wave1.md) checked 86 original cards. The second run added 151 original cards and 20 Shannon cards. R02.01–20 include the earlier deterministic proofs. Totals count obligations, so one declaration can support several rows. The previous run added 47 checked cards in [operators and data](OperatorData.md) and [Vigneaux](Vigneaux.md). A later run added 17 cards across R02.21–23, OD.52–55, OD.64–65, V.04–09 and V.17–18. V.10–13 cover action composition, pullbacks and measurability. V.14–16, V.19–22 and V.28 add eight checked cards, including a nonzero Shannon class when a fair binary law is available. V.26 checks the finite path and V.41 checks the law-dependent comparison. A [separate comparison](Reading43.md) treats action costs, extension counts and empirical models. The 56 source work orders have their own acceptance criteria. Their review remains pending.

## What to read first

1. In [InformationCohomology](../../lean/Ste/Operational/InformationCohomology.lean) inspect `common_H0`, `class_eq_iff` and `scope_rank_formula`. The graph uses one edge per occupied joint cell. Doubling every world preserves the dimension, as checked by `duplicate_rank`.
2. In [EntropyEquality](../../lean/Ste/Operational/EntropyEquality.lean), `info_zero` tests the joint masses against the conditional product on **all** pairs. In [Weighted](../../lean/Ste/Operational/Literature/R02/Weighted.lean), `information_bridge` uses a change of weights preserving marginals. [CrossRatio](../../lean/Ste/Operational/CrossRatio.lean) proves the conditional product formula independently by summing four-cell identities.
3. In [Synthesis](../../lean/Ste/Operational/Synthesis.lean), `log_class` compares the joint log mass with the log ratio modulo vertex potentials. `scope_summary` combines the section count with the conditional-entropy criterion. It explicitly assumes that the greatest common abstraction equals the observed overlap. [WeightedExamples](../../lean/Ste/Operational/WeightedExamples.lean) tests the consequences of dropping the support or overlap conditions.
4. In [InformationFunctor](../../lean/Ste/Operational/InformationFunctor.lean), `index_functor` takes the product of the reversed budget order and two scope orders to rational vector spaces. [NoiseExample](../../lean/Ste/Operational/NoiseExample.lean) exhibits a class that restricts to zero and a local query that remains answerable for every budget.
5. In [Time](../../lean/Ste/Operational/Literature/R02/Time.lean), `fair_bit_example` explains why the next step is a precise process model. Read [the passage comparison](R02.md) before extending the finite result.

## Remaining cards by topic

Run `python3 plans/operational-knowledge/open_cards.py` to group the live queue. Counts refer to cards. The original S, T and L assignments are distinct from the later R02, OD and V work.

| Group | Ready | Waiting | Open work by topic |
|---|---:|---:|---|
| S · 33 | 2 | 31 | Action menus and partitions 10, repairs 8, persistence 8, applications 7 |
| T · 53 | 2 | 51 | Unit scopes 16, comparison maps and homotopies 13, certificates 10, Dowker duality 8, boxes 6 |
| L · 36 | 2 | 34 | Simplex and skeleton 13, graph examples 9, connecting maps 7, topology examples 7 |
| R02 · 9 | 3 | 6 | Recovery, rates and process lattice 7, independent sources 1, deadlines 1 |
| OD · 15 | 9 | 6 | Prediction 4, control 3, frontier 3, translations 2, local sections 2, reward 1 |
| V · 17 | 3 | 14 | Binary uniqueness 3, paths and rigidity 4, components and classification 5, resolutions 4, comparison 1 |

The [shared decision conjecture](SharedDecision.md) and its SD1–10 proof packets are outside these counts. SD1–3 and the qualitative criterion for a shared binary test are checked. The two conjectured inequalities are open.

## Dispatch

21 cards have their Lean prerequisites. V.23 also needs an original paper that has yet to be acquired. The other 142 cards list missing proof dependencies. The new priorities are below. Also available are R02.31, OD.45, OD.49, OD.56–62, V.23 and V.37.

| ID | Owner | First proof packet |
|---|---|---|
| R02.24 | Terra | Define exact, almost-sure and bounded-delay recovery for initialized machines. State the coupling explicitly. |
| R02.25 | Sol | Add stationarity before deriving entropy-rate convergence from block subadditivity. |
| V.27 | Sol | Resolve the terminal indexing convention before using the interior lifting hypotheses. |
| L72 | Luna | Split mass on a nonempty vertex support with a delta function. Compare with the checked normalized-lift obstruction. |
| L52 | Luna | Define the cone operator on a full simplex and handle a repeated least vertex. |
| T11 | Terra | Define feasible rectangle actions and prove the membership criterion. |
| T27 | Terra | Prove the order-reversing correspondence for the flipped relation. |
| S31 | Sol | Define coverage by a finite menu of actions. Keep the context quantifier inside the assertion. |
| S47 | Sol | Show that a deletion repairs a finite family exactly when it hits every minimal conflict. |

The original task ID, goal, owner and hints remain intact in [obligations.tsv](obligations.tsv). In the merged table, `dependencies` gives dispatch prerequisites and `original_dependencies` preserves the original schedule. The realized proofs let T91–92 use the basic pullback directly and L105 use the incidence graph without the functor. S76, S89 and T79 now link to the relevant Shannon tasks. These are planning dependencies. Lean imports and theorem applications determine logical dependencies. The fields `actual_file`, `declarations` and `contributor` identify the proof that ran. The assigned owner can differ from the contributor.

## Reproduce locally

Use Lean and Mathlib v4.32.0 from the pinned project. From the repository root run

```sh
python3 plans/operational-knowledge/verify.py --lean
```

The full default Lake build passed locally with the decision results and channel comparison. The verifier checks reports byte for byte as well as file hashes, dependency closure, card status and the axiom lists. Without `--lean` it checks the saved reports and queue without recompilation. Existing warnings in other project modules remain. There is no remote CI result for this run.

| Audit | Declarations | Output |
|---|---:|---|
| [First wave](Audit.lean) | 162 | [Types and axioms](declarations.txt) |
| [Shannon readings](AuditR02.lean) | 19 | [Types and axioms](declarations-R02.txt) |
| [Integrated additions](AuditNext.lean) | 378 | [Types and axioms](declarations-Next.txt) |
| [Vigneaux](AuditR21.lean) | 6 | [Types and axioms](declarations-R21.txt) |
| [Ordered knowledge](R22.lean) | 14 | [Types and axioms](declarations-R22.txt) |
| [Rough approximations](R23.lean) | 10 | [Types and axioms](declarations-R23.txt) |
| [Task profiles](TaskData.lean) | 11 | [Types and axioms](declarations-TaskData.txt) |
| [Operator and data results](AuditOperators.lean) | 112 | [Types and axioms](declarations-Operators.txt) |
| [Evidence and action](AuditR39.lean) | 20 | [Types and axioms](declarations-R39.txt) |
| [Contexts, processes and action costs](AuditContexts.lean) | 142 | [Types and axioms](declarations-Contexts.txt) |
| [Conditioning actions](AuditOperators2.lean) | 26 | [Types and axioms](declarations-Operators2.txt) |
| [Reconstruction and prediction](AuditPrediction.lean) | 16 | [Types and axioms](declarations-Prediction.txt) |
| [Local and global decisions](AuditSufficiency.lean) | 56 | [Types and axioms](declarations-Sufficiency.txt) |
| [R51 channel comparison](AuditChannels.lean) | 31 | [Types and axioms](declarations-Channels.txt) |
| [Shared decision bounds](AuditShared.lean) | 2 | [Types and axioms](declarations-Shared.txt) |
| [Shared thresholds and qualitative detection](AuditThresholds.lean) | 18 | [Types and axioms](declarations-Thresholds.txt) |
| [Vigneaux cochains, Shannon class and first rigidity results](AuditLowDegree.lean) | 74 | [Types and axioms](declarations-LowDegree.txt) |

The [decision comparisons](DecisionSufficiency.md) add 87 declarations to the audits. They cover all finite action menus for a known coarsening, a sharp local tolerance, an expected value bound, and the limitation of binary comparisons for unrelated channels. These are supplementary results outside the original card counts.

The 16 declarations in the prediction audit cover two supplementary comparisons. [Labeled singleton tests](Reading43.md) recover a positive finite law on at least three worlds. [Prediction](OperatorReading.md) compares two linear maps on payoffs, linking equality of the maps to the Shannon lattice and the incidence class. Both comparisons sit outside the 498 scheduled cards.

The contexts audit contains 91 declarations for 17 existing cards and 51 additional definitions and results, including the section-count bounds, conditional policy cost, parity example and unchanged joint entropy. The 51 are supplemental and do not inflate the card count.

The R39 audit is a separate literature comparison. It includes a policy reduction at any budget, the four-world example and a curvature test. It leaves the card counts unchanged. See the [reading note](Lazarev.md).

All 1,097 reported declarations use subsets of `propext`, `Classical.choice` and `Quot.sound`. The audits check the formal statements. They cannot certify that a translation captures the author's intended model. Keep source review, comparison to published cohomology complexes and manuscript approval separate.
