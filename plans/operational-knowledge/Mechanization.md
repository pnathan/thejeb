# From a paper to independently checked Lean declarations

The [23 initial work orders](source-proofs.tsv) cover the [21 source groups](Sources.md). R11 contains two papers. R18 is one article in two installments. Split each newly identified article, version with a changed theorem, or supporting text into its own record before assigning it. A work order is an extraction task. It carries no presumption about what the original proves.

## Coverage rule

Every paper used gets a verified copy or an explicit acquisition blocker, a full annotation and an inventory of its mathematical content. Every mathematical assertion we rely on, including a comparison or counterexample, needs a kernel-checked declaration with matching hypotheses. Prove it from first principles, import a checked result after proving the translation, or mechanize the source proof with all its dependencies. Historical facts require primary evidence. A formal proof cannot settle attribution.

Begin with a full inventory for R01, R02, R03, R09 and R18–21. For each source first prove the results actually used, then expand to a full-paper queue wherever the argument depends on the paper as a whole, its definitions are interdependent, a precise extract is impossible, or full coverage is chosen. No fixed upper limit on the number of source cards. A gap in a used dependency keeps its consumer blocked. A historical mention alone does not require proving unrelated results.

| Coverage recorded per edition | Required evidence |
|---|---|
| Inventory | One row per definition, numbered statement, material unnumbered assertion, example and proof dependency, plus an explicit note for nonmathematical sections. |
| Adaptation | A checked specialization or variant and a side-by-side account of differences. No credit for the full original theorem. |
| Cited results complete | Every used source statement checked as stated, including its dependency closure and translation to this library. |
| Full mathematical coverage | Every mathematical item in the inventory audited, including auxiliary claims, examples and appendices. Record external inputs and their proof provenance. Any unresolved item prevents this designation. |

## How to split a paper

The coordinator assigns stable IDs like `R02.v1.004` in reading order **after** verifying the original. IDs refer to the ledger. They are independent of source numbering. Use `lean/Ste/Operational/Literature/R02/` for Lean files, one owner per file and one namespace per edition. Keep source definitions independent of downstream applications. Put comparisons into a later file importing both libraries to avoid import cycles.

| Suffix | Dispatch to a worker | Ready when |
|---|---|---|
| A | Inventory a single section and locate every assumption, including definitions imported from earlier pages. | Verified original with page map. |
| B | Transcribe one mathematical statement in plain notation, with quantifiers and boundary cases. Split conjunctions, implications and existence versus uniqueness. | A reviewed against the displayed source. |
| C | Provide one Lean definition or a checked equivalence to an existing definition. | B approved. Type-check one representative example. |
| D | Elaborate the literal Lean signature and list its dependencies. | C released. Coordinator checks universes and any implicit instances. |
| E01… | Prove one intermediate assertion each. Use separate cards for well-definedness, positivity, summation, naturality and changes of base as needed. | D and relevant dependency signatures approved, prerequisite proofs released. |
| F | Assemble the source statement from the released lemmas, or give a wrapper around an existing theorem with the exact signature. | All used E cards checked. |
| G | Relate the source theorem to a project declaration. Check each implication and write a failure example for a rejected converse where possible. | F and the local module released. |
| H | Independent reader audits the statement, source locator, assumptions, proof dependencies and axiom report. | G and a clean pinned build. |

For an external input first search the pinned libraries. If the input is missing, open a new source record and recursively split only the required dependency closure unless full coverage is selected. Treat cyclic references as one combined proof problem with explicit prior hypotheses. Stop at checked imports with recorded provenance and the approved foundations in [the validation gate](README.md#validation-and-hard-stop). Never introduce an axiom for a cited theorem.

**Example packet family for R02.** After the original notation is verified, one worker defines the source relation on deterministic observations. Give the two directions of factorization through the observed image separate cards. Prove order reversal, the joint universal property and the common universal property one at a time. Compare the last with T64 using a commuting square. Check what the original assumes about distributions and identify exactly which distance, if any, it defines. Record where the proof in this project supplies an argument the source omits. No theorem numbers have been inferred from secondary accounts.

**Example packet family for R20–21.** Recreate each paper's object and arrow types, product domain, coefficient functor, treatment of zero-mass events and conditioning operation separately. Verify identity, associativity and equivariance. Extract the relevant coboundary maps in the source convention, prove their composition vanishes, then evaluate the first map on entropy. Only after the comparison with T101 is checked can the finite equation be called an instance of that complex. A classification of all cocycles, a uniqueness theorem for entropy, or a comparison with graph H¹ needs its own exact statement and proof. A failure to construct a comparison is an audit outcome to record.

## Coordinator ledger

Start with [the source claim ledger](source-claims.tsv). Use one row per statement per edition. Create individual E cards in a separate generated task queue with the same columns as `obligations.tsv`. Use edition-qualified paths and IDs. The source queue expands as texts arrive, so its future proof count is excluded from the 359 fixed cards. Reading assignments in the fixed queue impose no mathematical premise. Local direct proofs can run while source acquisition proceeds.

At release, join each intended assertion to its local cards and any relied-on source rows. Check for missing IDs, dependency cycles, changed editions, pending reviews and unhandled proof inputs. Require source and Lean statements side by side with the exact direction of every translation. Report counts per edition with denominators, gaps and corrected statements. If the original is false as stated, preserve the exact statement, check a counterexample and prove any correction separately. Never mark the original as proved. If it is unavailable, keep its attribution blocked.

A checked mathematical library and annotated bibliography end this phase. Any proposed research manuscript waits for the audit and a separate decision.
