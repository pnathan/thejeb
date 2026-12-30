# First Lean build and source register

Based on `83af18b42e7fa00706203c4b807c75730e06a38f` plus the working tree. File hashes in [checked.tsv](checked.tsv) identify the nine Lean modules. The 86 checked cards comprise all 45 wave-one cards, 26 wave-two cards and 15 wave-three cards. The remaining 273 fixed cards and the expanding source queue are open. Compilation and axiom checks precede independent review.

## What the first computation measures

For two observations P and Q, take one edge per realized joint value, oriented from the P side to the Q side. The common label is the quotient by P ⊔ Q in Lean's refinement order. Two vertices have the same label exactly when connected by a path. This identifies functions on common labels with the kernel of the incidence differential. The quotient of rational edge statistics by its image identifies statistics differing by a sum of separate readings.

For finite worlds, write b for the number of blocks. The checked balance is

    dim H¹ + b(P) + b(Q) = b(P ⊓ Q) + b(P ⊔ Q).

Thus the first Betti number equals the submodularity slack for the merge-count rank. The detour through the joint observation in the existing rank distance adds twice this dimension. For scopes U and W, the joint block count counts genuine sections on U ∪ W. The common block count cannot be replaced by the overlap count without a hypothesis. The separate gluing criterion requires equality with the overlap partition and realization of every pair within each common component.

| Lean file in Ste/Operational | What to inspect |
|---|---|
| [ObservationSections](../../lean/Ste/Operational/ObservationSections.lean) | `observationEquiv`, `section_natural`, `section_base_change`, `unique_information` |
| [Incidence](../../lean/Ste/Operational/Incidence.lean) | `common_universal`, `glue_support` |
| [InformationCohomology](../../lean/Ste/Operational/InformationCohomology.lean) | `commonLabel_eq_iff_path`, `common_H0`, `class_eq_iff`, `H1_rankSlack`, `joint_distance_H1`, `scope_rank_formula` |
| [Augmented](../../lean/Ste/Operational/Augmented.lean) | Auxiliary rational simplicial cochains, `square_zero` and contravariance on reduced cohomology |

Sol ported the lattice seed and proved the section correspondence. Terra ported the threshold seed and proved the incidence and gluing results. Luna built the graph and mass APIs and started the simplicial construction. The coordinator generalized the differential, finished the augmented complex and proved the incidence cohomology formulas. The auxiliary complex allows arbitrary linearly ordered vertex types because each individual face is finite.

## Recheck

Use Lean and Mathlib v4.32.0 from the pinned manifest. From `lean/` run the following.

```sh
lake build Ste.Operational
lake build
lake env lean ../plans/operational-knowledge/Audit.lean
```

All three passed locally. [The resulting signatures and axiom reports](declarations.txt) cover 158 public declarations from the new modules and four baseline declarations. The only axioms observed were propext, Classical.choice and Quot.sound. Existing warnings in baseline files remain. This is a local build with a Mathlib cache. CI and independent review are pending.

## Next mathematical test

Use the [source register](../../sources/operational-knowledge/README.md) and [working bibliography](../../annotated-bibliography.pdf) for the exact editions. The key open question is what changes with probability weights on fixed support. Give the full square two laws, uniform and biased, then compare the same counting dimension with the proposed real log-mass class. The missing-cell example separately tests whether a zero class suffices. Prioritize S76–89 and T94–103, then S90–104 and L105–116. No entropy equality, comparison to a published information cohomology theory or full-paper mechanization is claimed here.
