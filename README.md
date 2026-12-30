# thejeb

Machine-checked mechanization of **set theoretic estimation** (STE), seeded by:

- P. L. Combettes, *The Foundations of Set Theoretic Estimation*,
  Proceedings of the IEEE 81(2):182–208, 1993. doi:10.1109/5.214546
- A. H. Carlson, *Set Theoretic Estimation Applied to the Information Content
  of Ciphers and Decryption*, Ph.D. dissertation, University of Idaho, May 2012.

Operating rules for this project: work is committed to `main`; every claim is
cited; results are distrusted until machine-proven (Lean 4 + Mathlib, checked
in CI on every push to `main`); papers are written in LaTeX and built.

## STE and Shannon research plan

- [Shared decision conjecture](plans/operational-knowledge/SharedDecision.md) and [open proofs by group](plans/operational-knowledge/Queue.md#remaining-cards-by-topic)
- [When does common information suffice for a decision?](plans/operational-knowledge/DecisionSufficiency.md)
- [Theorem index, interactive dependency graph and regeneration](tools/theorems/README.md)
- [Vigneaux and Shannon entropy in degree one](plans/operational-knowledge/Vigneaux.md) · [Operators, data and outcomes](plans/operational-knowledge/OperatorData.md) · [Prior work](plans/operational-knowledge/PriorArt.md)
- [Full Lean plan and work assignments](plans/operational-knowledge/README.md)
- [Shannon’s lattice theory of information](plans/operational-knowledge/R02.md)
- [Current results and next proofs](plans/operational-knowledge/Queue.md) and [merged proof queue](plans/operational-knowledge/proof-queue.tsv)
- [Original sources and acquisition status](sources/operational-knowledge/README.md)

## Layout

- `sources/` — copies of the source PDFs
- `annotated-bibliography.tex` — annotated bibliography
- `lean/` — the Lean 4 mechanization (library `Ste`, Mathlib pinned)
- `log/` — dated work logs, one file per hypothesis/session
- `papers/notes/` — working notes, including the literature review
- `papers/papers/` — summary papers

## Lean

```
cd lean && lake exe cache get && lake build
```

CI: `.github/workflows/lean.yml` builds the `Ste` library with
[lean-action](https://github.com/leanprover/lean-action) on every push to `main`.
