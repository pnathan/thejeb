# Research checkpoint · 30 December 2026

Paused at the PI's request. Resume only on instruction. Branch `work`. [Live queue](Queue.md) · [Vigneaux](Vigneaux.md) · [Analytic proof packet](AnalyticReading.md)

## State at pause

The 498-card ledger has 335 locally checked cards and 163 open. Of the 163, 21 have their recorded proof prerequisites and 142 are waiting. Independent review is pending. The ten shared-decision packets sit outside this count. SD1–3 and qualitative detection are checked. The two quantitative conjectures remain open. No manuscript.

The earlier 173-card snapshot was at `faeef8d`. Since then V.14–16, V.19–22, V.26, V.28 and V.41 passed. All ten belong to Vigneaux. V.01–22, V.26, V.28 and V.41 now account for 25 of 42. Of the 17 remaining, twelve concern classification through V.36, four concern the resolution, and one concerns naturality.

The main connection is now law-dependent. Evaluate the same Shannon entropy class at the four corners of a lattice square under one law. The resulting scalar is the defect. It vanishes precisely at finite decision sufficiency, or equivalently at full compatible support with vanishing log-mass class. The entropy class itself can stay nonzero.

## Restart in this order

1. Confirm the branch, run `python3 plans/operational-knowledge/verify.py --lean` from the repository root with the pinned Lean toolchain on PATH, then run `python3 plans/operational-knowledge/open_cards.py`.
2. Terra can resume V.23–24 with [R53](AnalyticReading.md). The 2020 article gives the precise binary equation. Its proof still uses the local boundedness lemma of Kannappan and Ng (1973). Acquire that text or prove the needed result directly. Record any revised source dependency explicitly.
3. Sol can resume V.27 from [Path.lean](../../lean/Ste/Operational/Literature/R21/Path.lean). The terminal transverse index is unavailable. Verify a boundary convention before using it in induction. Keep the repeated-witness and distinct-witness versions separate.
4. Luna can resume V.37 with Eq. (35) on p. 25. The scratch draft has a recursive list formula. The induction for the internal and last faces is unfinished. It is outside the library. V.42 needs the comparison and resolution obligations in the queue.
5. Reassess effort after the analytic and boundary questions. The single-day throughput included many small algebraic checks. V.24 alone has nine proposed substeps. Counts do not measure proof difficulty.

## Research leads saved during the pause

These are first-pass readings for later review. The following extrapolations have no new Lean proofs in this checkpoint.

- J. L. Kelly Jr., [A New Interpretation of Information Rate](https://archive.org/download/bstj35-4-917/bstj35-4-917.pdf), Bell System Technical Journal 35 (1956), 917–926. On pp. 921–923 the allocation tracks the conditional law. Under fair odds the optimal log growth equals the information rate. For a finite conditional analogue price each outcome by its probability under the common reading. The expected log ratio for the finer posterior then matches the formula in `Shannon.Law.info_pairs`. Prove optimality against every admissible allocation, handling zero cells and ruin. A shared bounded binary test is a stricter observation of the same change.
- Abraham Neyman, [The Maximal Variation of Martingales of Probabilities and Repeated Games with Incomplete Information](https://arxiv.org/abs/1208.3164v1), Theorem 1 and Eqs. (3)–(4). Expected cumulative posterior movement in L1 is at most √(2kH) for k steps and initial entropy H in nats. The paper uses this to bound the finite-horizon discrepancy in a one-sided incomplete-information game. A finite STE specialization would require an actual filtration or a justified telescoping entropy budget. Distinguish the posterior path from a single fixed binary test.

Private source store under `/workspace/scratch/operational-knowledge-sources/` (not in Git):

| File | SHA-256 |
|---|---|
| kelly1956new/original.pdf | d87509d25280d6e7456b04cb113c2b9e30ede030d777bd409e676e00486f66d4 |
| neyman2012maximal/preprint-v1.pdf | 717610a93c913eabef510250313097560ba864c7476b11631e53c1e12b3e7cd0 |

Unverified drafts were saved in scratch as `R21-Resolution-bar-draft.lean` and `ney-man-variation.lean`. Only the checked modules are imported by Lean. Repository copies of the drafts are plain text under [drafts](drafts/).
