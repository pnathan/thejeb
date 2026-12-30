# Prior work and research questions

**Assessment.** The base constructions have close predecessors. The most useful question for this project is which reductions preserve a specified outcome under a specified rule for composing local actions, and what those reductions cost in Shannon information. The [example and theorem](OperatorData.md) provide a test case. A checked proof establishes the statement in Lean. Priority requires a separate literature review.

## Follow Ryan James’s index

[James’s information measures page](https://csc.ucdavis.edu/~rgjames/pages/information-measures.html) suggests three distinct experiments. The page is a guide to terminology. The cited papers supply the comparisons.

| Quantity | What has to survive? | Project test |
|---|---|---|
| Gács–Körner common information, R19 | A variable recoverable from either reading alone | Compare the component label and its entropy with the statistics in incidence H⁰. Count components separately from weighing them. |
| [James, Mahoney and Crutchfield](https://arxiv.org/pdf/1702.01831v1#page=2), R29 | Mutual information after simultaneously replacing each variable by its minimal sufficient statistic about the other | OD.45–48. Group rows by equality of conditional distributions and compare against equality of admissible actions. |
| [Bertschinger et al.](https://arxiv.org/pdf/1311.2852v2#page=4), R30 | A source’s advantage in decisions about a target | Ask for the target and payoff before interpreting unique information or synergy. OD.61 tests perfect reward for one task. A general decomposition would be additional work. |

For independent fair inputs, each predicts nothing about the other. Both can still be essential to a specified outcome. A Shannon partition of the outcome also forgets how its symbols compose. OD.44 isolates this second issue by exchanging two symbols without changing the partition.

## Beyond communication

- **Shannon and cohomology.** [Baudot and Bennequin](https://doi.org/10.3390/e17053253) develop information cohomology. [Vigneaux](https://arxiv.org/pdf/1709.07807v4#page=10) gives a precise route from the conditioning action to a characterization of entropy. [Read the Vigneaux plan](Vigneaux.md) for the hypotheses. Calling a graph quotient “information cohomology” without its objects and coefficients would obscure this distinction.
- **Living systems.** [Kolchinsky and Wolpert, Eq. 10](https://arxiv.org/pdf/1806.08053v3#page=8), R31, ask how much correlation with the environment must be retained to preserve viability under interventions. Compare their food-location example with a robust feasible action. The former changes a law and considers future viability.
- **Control.** [Tomar, Rungger and Zamani, pp. 5–6](https://arxiv.org/pdf/1706.05242v2#page=5), R32, use finite covers where one control keeps all successors inside a required set. This supplies a direct application of the STE quantifier. Repeated control introduces a trajectory growth rate.
- **Topology of achieving an outcome.** [Farber, Theorem 7](https://arxiv.org/pdf/math/0111197v1#page=6), R33, bounds the number of domains of continuous local motion planners using cohomology. A continuous local section may vary across a domain. That extra freedom matters for our compactness analogy.
- **Cohomology of computation.** [Raussendorf, Theorems 4 and 8](https://arxiv.org/pdf/1602.04155v4#page=19), R36, relates computational output and contextuality to cohomological data in measurement-based quantum computation. The degree, symmetry action and admissible transformations differ from those in OD.43.

## What already has a name?

| Our construction | Predecessor and limit of the comparison |
|---|---|
| Task, datum, action incidence | [Wille, p. 150](https://doi.org/10.1007/BF01108624), R24, studies triadic concepts. Maximal boxes and pairs of partitions answer different questions. |
| Collapse repeated rows and columns, pass to nerves | Gratus and Porter on [nerves](https://doi.org/10.4230/DagSemProc.04351.6) and [biextensional collapse](https://doi.org/10.4230/DagSemProc.04351.7), R25a–b. Our entries are sets of actions. The menu relation and the support graph carry different information. |
| Lose correlations by taking projections | [Abramsky, p. 5](https://arxiv.org/pdf/1208.6416v2#page=5), R28. Test lossless join before replacing the support by a product. |
| Two separately valid summaries fail together | [Feizi and Médard, Example 25](https://arxiv.org/pdf/1011.5496v2#page=22), R26, already exhibit this sparse-support phenomenon. |
| Common action on each supported rectangle | [Basu, Seo and Varshney, Definition 5 and Example 7](https://arxiv.org/pdf/2204.02586v2#page=5), R27. A common reconstruction center is an instance. The tradeoff between coordinates is already present. |
| Additive realization and cycles | [Kłopotowski, Nadkarni and Bhaskara Rao, pp. 1–3](https://arxiv.org/pdf/math/0406571v1), R34, discuss supports admitting **every** additive representation and cite their earlier loop criterion. [Rosicka and Severini, Theorems 1 and 12](https://arxiv.org/pdf/1608.06661v1#page=4), R35, study consistency of permutation constraints around cycles. OD.43 combines a test of **one** prescribed rational target with a budget on partitions. |

## Where to test novelty next

1. Search additive representation, conjoint measurement, graph potentials, constraint satisfaction and distributed function computation for the precise joint-entropy optimization in OD.43. The full-support proof is short once cancellation and the kernel order are explicit. The sparse-support extension OD.52–55 is a more demanding comparison.
2. Search rectangular partitions, relational communication problems, cover refinements and compact-valued correspondences for the simultaneous compatibility criterion OD.34 and its interval of finite witnesses OD.36. The compactness step alone is classical.
3. Track the effects of action-preserving transformations. If a suggested comparison between cohomologies sends every reversible relabeling to an invariance of additive feasibility, OD.44 challenges that comparison. Specify the maps before testing naturality.

**Search scope.** Targeted OpenAlex searches and primary-source checks covered the subjects above, including information trimming, partial information decomposition, semantic information, invariance feedback entropy, triadic concepts, Chu spaces, functional compression, good sets in products, graph games and contextual computation. This was a passage-level search. A systematic citation search and independent source checks remain open. [Edition and PDF records](../../sources/operational-knowledge/README.md) · [Working bibliography](../../annotated-bibliography.pdf).
