# Unified proof queue and run record

[Plan](README.md) · [All 391 cards](proof-queue.tsv) · [Evidence by card](checked.tsv) · [Source statements](source-claims.tsv) · [Annotated bibliography](../../annotated-bibliography.pdf)

| Scope | Checked | Open | Total |
|---|---:|---:|---:|
| S cards | 87 | 33 | 120 |
| T cards | 60 | 53 | 113 |
| L cards | 90 | 36 | 126 |
| R02 comparisons and processes | 20 | 12 | 32 |
| **All** | **257** | **134** | **391** |

The [first run](Wave1.md) checked 86 original cards. This run adds 151 original cards and 20 Shannon cards. R02.01–20 include the earlier deterministic proofs. Totals count obligations, so one declaration can support several rows. The 23 source work orders have their own acceptance criteria. Their review remains pending.

## What to read first

1. In [InformationCohomology](../../lean/Ste/Operational/InformationCohomology.lean) inspect `common_H0`, `class_eq_iff` and `scope_rank_formula`. The graph uses one edge per occupied joint cell. Doubling every world preserves the dimension, as checked by `duplicate_rank`.
2. In [EntropyEquality](../../lean/Ste/Operational/EntropyEquality.lean), `info_zero` tests the joint masses against the conditional product on **all** pairs. In [Weighted](../../lean/Ste/Operational/Literature/R02/Weighted.lean), `information_bridge` uses a change of weights preserving marginals. [CrossRatio](../../lean/Ste/Operational/CrossRatio.lean) proves the conditional product formula independently by summing four-cell identities.
3. In [Synthesis](../../lean/Ste/Operational/Synthesis.lean), `log_class` compares the joint log mass with the log ratio modulo vertex potentials. `scope_summary` combines the section count with the conditional-entropy criterion. It explicitly assumes that the greatest common abstraction equals the observed overlap. [WeightedExamples](../../lean/Ste/Operational/WeightedExamples.lean) tests the consequences of dropping the support or overlap conditions.
4. In [InformationFunctor](../../lean/Ste/Operational/InformationFunctor.lean), `index_functor` takes the product of the reversed budget order and two scope orders to rational vector spaces. [NoiseExample](../../lean/Ste/Operational/NoiseExample.lean) exhibits a class that restricts to zero and a local query that remains answerable for every budget.
5. In [Time](../../lean/Ste/Operational/Literature/R02/Time.lean), `fair_bit_example` explains why the next step is a precise process model. Read [the passage comparison](R02.md) before extending the finite result.

## Dispatch

The eight rows below have no outstanding card dependencies. The remaining 126 open cards each list the IDs they await. A coordinator still checks each signature and import before release. Prioritize the first two rows. Use separate files for the prefix-law and machine interfaces if working concurrently.

| ID | Owner | First proof packet |
|---|---|---|
| R02.21 | Sol | Define compatible laws on finite words. Prove that deleting the last symbol pushes the longer law to the shorter law. Treat zero-mass words explicitly. |
| R02.22 | Terra | Define a run from an initial machine state. Prove the concatenation law for state and output. |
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

The full default Lake build passed locally (2,299 jobs). The verifier reran the three reports byte for byte and checked file hashes, dependency closure, card status and the axiom lists. Without `--lean` it checks the saved reports and queue without recompilation. Existing warnings in other project modules remain. There is no remote CI result for this run.

| Audit | Declarations | Output |
|---|---:|---|
| [First wave](Audit.lean) | 162 | [Types and axioms](declarations.txt) |
| [Shannon readings](AuditR02.lean) | 19 | [Types and axioms](declarations-R02.txt) |
| [Integrated additions](AuditNext.lean) | 378 | [Types and axioms](declarations-Next.txt) |

All 559 reported declarations use subsets of `propext`, `Classical.choice` and `Quot.sound`. The audits check the formal statements. They cannot certify that a translation captures the author's intended model. Keep source review, comparison to published cohomology complexes and manuscript approval separate.
