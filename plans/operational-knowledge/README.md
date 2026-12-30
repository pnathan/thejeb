# STE, Shannon’s information lattice and cohomology

[Pause and restart notes](Checkpoint.md) · [Analytic proof packet](AnalyticReading.md)

**335 of 498 proof cards checked locally** · [Merged queue](proof-queue.tsv) · [Progress and next proofs](Queue.md) · [Lean evidence](checked.tsv) · [Shannon passages](R02.md)

[Shared decision conjecture](SharedDecision.md) · [R52 and shared thresholds](SharedReading.md) · [Lean statement](../../lean/Ste/Operational/SharedDecision.lean) · [Remaining work by topic](Queue.md#remaining-cards-by-topic)

[Decision sufficiency](DecisionSufficiency.md) · Local thresholds, entropy bounds, the exact cohomology test and a limit for general channels. [Quantitative sources](QuantitativeReading.md) · R49–51.

[Theorem graph and index](../../tools/theorems/README.md) · Compiled proof references, reverse links and shortest paths.

[Vigneaux · Shannon entropy as a class](Vigneaux.md) · [Operators, data and outcomes](OperatorData.md) · [Prior work and novelty](PriorArt.md)

[Discussion transcript](Discussion.md) · The high-water mark, local sufficiency, global mismatch and compactness.

[Ordered knowledge and rough sets](OrderedKnowledge.md) · R22–23 and the checked OD.01–08 comparisons.

[Evidence and action](Lazarev.md) · R38–42, the [52 references](Lazarev-references.tsv) and a [Lean budget reduction](../../lean/Ste/Operational/Literature/R39/Checks.lean) for tasks with a required statistic.

[Local information and extension](Reading43.md) · R43–46, the checked singleton reconstruction, policy cost bounds, triangle and [Lean audit](AuditContexts.lean).

[Conditional expectation and common information](OperatorReading.md) · R47–48, the checked finite prediction criterion and open norm questions.

This is the working plan for STE, the information lattice and cohomology. The 359 original IDs, 32 Shannon tasks, 65 operator and data tasks and 42 Vigneaux tasks share one dependency graph. The 56 literature work orders track reading and translation separately. The current evidence covers finite models, examples and selected comparisons. Independent review and the process model remain open. Manuscript drafting is blocked.

**What is the cohomology of information?** Start with a feasible set of worlds, restrict them to two observable scopes and form their information partitions. Can we recover the common information, the defect of the lattice inequality and an obstruction to conditional independence from one explicit complex? How do they change as we relax noisy evidence? A separate operational test asks when a local answer or fooling certificate remains valid even though no global choice works.

**Which distinctions do the task and data need to retain for a prescribed outcome?** Let STE restrict their joint possibilities. Compare separate Shannon readings by refinement, then require either preservation of all options, one safe action per cell, or an implementation by local actions. OD.43 gives an exact entropy budget test for a full table with additive rational actions. OD.44 exhibits a reversible recoding that preserves the information partition but destroys that implementation. V.01–42 test the separate role of entropy as a conditioning cocycle. No equivalence of the two complexes is assumed.

## From Shannon to the current Lean results

| Milestone | Cards in the same queue | Result or next decision |
|---|---|---|
| Recover information | R02.01–10, S65–75, T55–69 | Readings up to reversible recoding give partitions. STE sections realize their quotients. Both binary figures and the complement and modularity examples are checked. |
| Measure information | R02.11–14, S76–104, T94–103 | Entropy in nats, recovery, metric laws, finite completion and conditioning on realized blocks are checked. |
| Identify cohomology | L79–93, L105–119 | Common statistics, additive separation, cycle rank and the weighted equality test are checked. See [Synthesis](../../lean/Ste/Operational/Synthesis.lean). |
| Change observations or evidence | T70–93, L94–104, S105–111 | A functor to rational vector spaces, the four controls below and a noise transition are checked. |
| Test the time model | R02.15–20 | A repeated bit exposes a separation issue. Deadline histories distinguish instantaneous recovery from shift invertibility. |
| Price a structured outcome | OD.01–44 | The menu lattice, sparse-support controls, finite witnesses and additive budget criterion are checked. |
| Compare to established results | OD.45–65 | OD.52–55 and OD.64–65 checked. Next compare predictive compression and invariant control. |
| Mechanize Vigneaux | V.01–42 | V.01–22, V.26, V.28 and V.41 checked. Next resolve the analytic and path hypotheses. |
| Extend to processes | R02.21–32 | R02.21–23 checked. Specify inverse and delay conventions next. Check the model before claiming a metric on processes or its lattice operations. |

The finite answer to the organizing question has two parts. In the incidence complex, H⁰ records statistics shared by the readings. H¹ measures joint statistics up to additive contributions from the individual readings. Its dimension counts independent cycles. With probabilities, a **specific class** in real H¹ and a **separate support test** together characterize equality in the entropy inequality. Separately, in the conditioning complex, [the Shannon entropy class](Vigneaux.md) is nonzero whenever the family admits a fair binary law. Equivalence of the incidence construction to a published information-cohomology theory or a sheaf cohomology comparison still needs its own formal proof.

| Work list | Scope | Next task | Further responsibilities |
|---|---:|---|---|
| [Sol](Sol.md) | 120 original cards | R02.25 and OD.45 | Sections, entropy, policies, noise, weighted examples |
| [Terra](Terra.md) | 113 original cards | R02.24 | Incidence, observation maps, conditioning, conflicts, Dowker complexes |
| [Luna](Luna.md) | 126 original cards | V.37 and OD.62 | Cohomology, functoriality, weighted class and action sheaf |
| [Shannon comparison](R02.md) | 32 added cards | R02.24–32 | Process assumptions, independence, timing and separation |
| [Primary sources](Sources.md) | R01–53 | Acquire originals and annotate | [56 work orders](source-proofs.tsv) with independent review |
| [Source mechanization](Mechanization.md) | Expands by edition | Inventory before claiming coverage | [Per-statement ledger](source-claims.tsv) and proof packets up to full papers |

The [original dispatch table](obligations.tsv) preserves 334 proof cards, four seed checks and 21 extensions. For new work use the [merged queue](proof-queue.tsv). The two extension modules, Comparison and Persistence, are required for their stronger Dowker, reconstruction and comparison claims. Stop at an audited library and bibliography.

## Finite milestone and its hypotheses

The starting points in [the existing STE paper](../../papers/papers/ste-cohomology.tex) are the sections on feasibility, the Shannon partition rank and the effect of coefficient choice. Check their definitions in the library before dispatch. The counting rank already in `Ste.PartitionRank` counts merges. It is different from probabilistic entropy. The exact signatures are in the [audit reports](Queue.md).

**1. From feasible sets to the lattice (S65–75, T55–69).** Write X for the feasible worlds T, P and Q for equality on U and W. Each observation quotient is naturally equivalent to the set of genuine local sections. In Lean's refinement order J = P ⊓ Q is the joint observation on U ∪ W and K = P ⊔ Q is the finest common deterministic factor. Always compare K with O, equality on U ∩ W. They can differ even on a two-world table. Keep possible extension, unique extension and agreement of arbitrary sections separate.

**2. From the lattice to cohomology (L79–93).** Use the bipartite incidence graph G with vertices X/P ⊕ X/Q and one edge per inhabited joint cell X/J, irrespective of how many worlds realize it. For a field F use vertex functions → edge functions with differential right minus left. Write b for block count. The first identifications are over ℚ.

- H⁰(G) ≃ functions on X/K. A statistic computable from either observation factors through the common label.
- H¹(G) ≃ joint statistics modulo sums of two separate statistics. A specified class vanishes exactly when the statistic is additively separable on the observed support.
- For finite X, dim H¹ + b(P) + b(Q) = b(J) + b(K). Hence the counting rank slack equals dim H¹, and the extra rank distance through J equals twice that dimension. L93 expresses the count in terms of STE sections.

**3. Add a law on the very same support (S76–104, T94–103, L105–119).** Use a strictly positive law on the finite feasible carrier. Remove zero-mass worlds explicitly before applying these statements to a smaller support. Let H be Shannon entropy in nats, C(P,Q) the mean entropy of Q conditioned on P, and I the mean edge log ratio in S86–87. The chain rule from conditioning gives

`H(P) + H(Q) − H(J) − H(K) = I(P;Q given K) = C(K,Q) − C(P,Q) ≥ 0.`

Write Full when every left and right vertex pair with the same K-label forms an edge. Let λ be the specific real H¹ class of the function log pJ on occupied cells. The checked bridge separates missing cells from dependence among their weights.

| Target | Cards |
|---|---|
| PairGlues ↔ K = O ∧ Full | T69 |
| I = 0 ↔ Full ∧ λ = 0 | L115 |
| PairGlues ∧ λ = 0 ↔ K = O ∧ I = 0 | L116 |
| Assuming K = O, conditioning on P saves no more entropy of Q than conditioning on K iff PairGlues and λ = 0 | L117–119 |

One proof proceeds by factoring log mass into vertex terms, exponentiating to get the four-cell product identity, and summing inside each component. The entropy equality criterion is checked separately on **all** pairs so missing cells cannot disappear from the proof. Reserve any identification with the information cohomology of R20–21 for checked source comparisons. T101 alone gives a finite conditioning equation.

**4. Vary the observations and the evidence (T70–78, L94–104, T91–93).** A map preserving both equivalence relations induces a graph map. Pullback reverses it in cohomology. At fixed evidence, enlarging the scopes sends cohomology forward. At fixed scopes, loosening the noise budget sends cohomology backward. The commuting square gives a functor on the product order. This gives an explicit persistence question about which classes survive. No sheaf condition on this index category or general monotonicity of Betti numbers is assumed.

**Checked controls** (T79–93, S105–111). Take two disjoint singleton scopes on Boolean coordinates. For each row use the law on the indicated support.

| Feasible support | dim H¹ over ℚ | PairGlues | Real λ | I given K |
|---|---:|---|---|---|
| 00, 11 | 0 | No, K differs from O | Zero | Zero |
| 00, 01, 10 | 0 | No, 11 missing | Zero | Positive |
| Full square, uniform | 1 | Yes | Zero | Zero |
| Full square, masses 3/8, 1/8, 1/8, 3/8 | 1 | Yes | Nonzero | Positive |

A single predicate that rules out 11 at budget zero and admits it at budget one tests the whole diagram. The square’s 11-indicator class dies on restriction to the three-cell table. Reading the first scope still answers the first-coordinate query at either budget, while a constant answer fails. This is the first test of useful local information under noise. The larger action and fooling-set tests below ask which conclusions extend beyond deterministic queries.

## Mathematical contract to freeze before dispatch

Use the existing checkout, the pinned manifest and focused imports. Put new files under `lean/Ste/Operational/<Module>.lean`, namespace `STE.Operational`, with nested namespaces for the graph and simplicial APIs. The two existing scratch files retain their own namespaces. Use `X : Type u`, `A : Type v`, `R : X → A → Prop`. Keep universes separate unless an imported API requires otherwise. Here are proposed signatures for alignment, not compiled code.

```lean
def answers (R : X → A → Prop) (S : Set X) : Set A :=
  STE.partialFeasibilitySet (fun x => {a | R x a}) S
def Face (R : X → A → Prop) (S : Set X) : Prop := (answers R S).Nonempty
def Operational (R : X → A → Prop) (S : Set X) : Prop :=
  S.Nonempty ∧ Face R S
def cell (P : Setoid X) (x : X) : Set X := {y | P.r x y}
def Sufficient (R : X → A → Prop) (P : Setoid X) : Prop :=
  ∀ x, Face R (cell P x)
def Conflict (R : X → A → Prop) (B : Set X) : Prop :=
  ¬ Face R B ∧ ∀ S, S ⊂ B → Face R S
def Covers (R : X → A → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → A, ∀ x, ∃ i, R x (f i)
```

1. **Possibility and action.** Work with feasibility first. A face has a common action. Operational knowledge additionally requires a possible world. If the true world lies outside the modeled set, no truth guarantee follows. A query is the special case `R x a := q x = a`. Under this substitution the goal reduces to constancy of q on a nonempty set.
2. **Information order.** In Mathlib `P ≤ Q` means P is finer. The least informative sufficient observation is therefore the **greatest** sufficient Setoid. Distinguish it from a minimum-cardinality menu. Target the compatibility-star characterization and its finite disjoint-facets corollary. Include the three-world counterexample where every pair permits an action and no action serves all three.
3. **Fooling certificates.** Keep X as the type of scopes and A as one common ambient type of sets of worlds when studying certificate selection. `Cert T k U F := STE.ScopeFooling.Witness T U F ∧ F.encard = (k : ℕ∞)`. In the finite counting example bundle A as exactly the k-subsets of T. A certificate survives enlargement of U. Arbitrary restriction can lose a witness. Do not posit contravariant restriction without proof. This differs from the map taking an increasing family of contexts to its decreasing set of common actions.
4. **Keep auxiliary constructions separate from G.** The failure family Bₖ lives on coordinates and records insufficient scopes. The response complex lives on contexts and records subfamilies with a common witness. Its dual lives on actions. The graph sheaf lives on specified comparison edges and measures agreement of normalized choices. Never use a class or Betti number of one as a test for another without a comparison theorem. `Ste.TwistedCech` concerns a different coefficient system.
5. **Two kinds of noise.** A world survives evidence budget r if it violates at most r of a finite, indexed family of predicates. Surviving worlds increase with r. Common actions decrease. The operational predicate may be false, then true, then false because it includes nonemptiness. Separately, removing *worlds* to restore a common action is a transversal problem on minimal conflicts. Prove the finite weighted identity over nonnegative rationals first. No probabilistic calibration claim is implicit.
6. **Size assumptions.** Start with arbitrary sets. Add finiteness only to finite minimization, counting, cohomology and the concrete models. `Set.ncard` needs a finiteness hypothesis when interpreted as a size. `encard` handles infinite sets. State assumptions for empty carriers, empty families, no available actions, unused labels and infinite witness sets separately.

## Operational tests and two further cohomology constructions

**Graph agreement (L00–38 and L72–78).** Fix a nonempty vertex type I, edges E with oriented endpoints, a finite action alphabet A, and nonempty allowed sets Sᵢ. Connected means connected after ignoring orientation. Use rational-valued functions on the common basis A. The vertex stalk consists of vectors supported in Sᵢ, the edge stalk is all vectors, and incidence maps are inclusions. Augmentation is the coefficient sum. Let K⁰ and K¹ be the mass-zero vertex and edge cochains. The only differential d is head minus tail. On this graph H¹(K) is K¹ modulo the range of d on K⁰.

Given any supported lift f of constant mass one, target the class [d f] in H¹(K). Changing lifts adds a kernel coboundary. Vanishing should give a supported flat mass-one lift. Connectedness makes its coefficient vector constant. Some common coordinate is nonzero, yielding an admissible action. The reverse uses a point mass. L72–78 explicitly verify the augmentation and connecting-map interpretation. First prove the range criterion, then the quotient statement. The range criterion alone does not discharge the quotient card. The class can vanish even if the group is nonzero. This construction uses a common ambient action basis. It does not claim completeness of arbitrary linearized presheaf tests.

**Induced complexes (L39–71).** Keep ∅ in the augmented chain model. Mathlib v4.32.0 `PreAbstractSimplicialComplex` uses nonempty faces, and `AbstractSimplicialComplex` requires all vertices. Terra verifies the conversion. Luna indexes cochains by arity r, so a cochain on r-element faces has degree r−1. Use increasing vertex order, deletion sign given by the number of earlier vertices, and ℚ. Never encode degree −1 by truncated Nat subtraction. The boundary of a minimal conflict of size p ≥ 2 should have rank one in reduced degree p−2. This is an induced subcomplex assertion. A nonface alone implies no global nonvanishing.

**Finite examples to keep visible.** For n ≥ 3, 2 ≤ k < n, let T be the n binary unit vectors. Context i omits i. A common k-certificate for omitted indices J should amount to a k-subset of the complement of J. This predicts a skeleton with maximal face size n−k, reduced top degree n−k−1 and rank choose(n−1,k−1). A menu of m choices should exist exactly when n ≤ m(n−k). At n=4,k=2 check 4 vertices, 6 edges, no triangles, rank 3, minimum menu 2, and the failure of one common witness. The menu statement assumes access to the context, not the cost of discovering it. The number three belongs to the response complex and is not a prediction of the dimension of the graph obstruction group.

## Dispatch and integration

One file owner at a time. One card per request, or two consecutive elementary cards after a clean build. Dispatch one small proof packet at a time. Do not ask workers to edit the top-level import list, shared bibliography, dependencies or other lanes. The coordinator owns those files, the status ledger, and source reconciliation. Workers can use the existing checkout. Queue Lake builds through one coordinator per workspace to avoid conflicting writes to shared caches.

The table preserves the **original wave schedule**. The merged queue records revised prerequisites and actual file paths. Modules in a wave are independent after their prerequisites finish. A row can start when all prerequisite modules are released. Within each module follow its queue order, including lettered subcards. Release a module after all its cards compile and the coordinator checks its interface. The TSV gives finer dependencies, but workers must import a complete released module, not a half-written file.

| Wave | Module | Owner | Cards | Requires released modules |
|---:|---|---|---:|---|
| 1 | Basic | Sol | 10 | Baseline imports |
| 1 | ObservationLattice | Sol | 2 | Baseline imports |
| 1 | FoolingThreshold | Terra | 2 | Baseline imports |
| 1 | Graph | Luna | 7 | Baseline imports |
| 1 | Mass | Luna | 8 | Baseline imports |
| 1 | Augmented | Luna | 16 | Baseline imports |
| 2 | Policies | Sol | 9 | Basic, ObservationLattice |
| 2 | Conflict | Terra | 9 | Basic |
| 2 | Obstruction | Luna | 18 | Graph, Mass, Basic |
| 2 | Simplex | Luna | 13 | Augmented |
| 2 | ObservationSections | Sol | 11 | ObservationLattice |
| 2 | Incidence | Terra | 15 | ObservationLattice, Graph |
| 3 | LeastInformation | Sol | 10 | Policies |
| 3 | Noise | Sol | 9 | Basic, Conflict |
| 3 | Boxes | Terra | 6 | Conflict, FoolingThreshold |
| 3 | Dowker | Terra | 8 | Basic, Conflict |
| 3 | Connecting | Luna | 7 | Obstruction |
| 3 | Entropy | Sol | 14 | Incidence |
| 3 | ObservationMaps | Terra | 9 | Incidence, ObservationSections |
| 3 | InformationCohomology | Luna | 15 | Incidence, ObservationSections |
| 4 | Library | Sol | 10 | LeastInformation, Conflict |
| 4 | Repair | Sol | 8 | Noise |
| 4 | Certificates | Terra | 10 | Boxes |
| 4 | Comparison (extension) | Terra | 13 | Dowker |
| 4 | EntropyEquality | Sol | 15 | Entropy |
| 4 | InformationExamples | Terra | 12 | ObservationMaps, InformationCohomology |
| 4 | InformationPullback | Luna | 11 | InformationCohomology, ObservationMaps, Noise |
| 4 | Conditioning | Terra | 10 | Entropy |
| 5 | Persistence (extension) | Sol | 8 | Repair, Dowker |
| 5 | UnitScopes | Terra | 16 | Certificates |
| 5 | WeightedClass | Luna | 12 | InformationPullback, EntropyEquality, InformationExamples |
| 5 | NoiseExample | Terra | 3 | InformationPullback, InformationExamples |
| 6 | Applications | Sol | 7 | Library, UnitScopes, Boxes |
| 6 | GraphApplications | Luna | 9 | Obstruction, UnitScopes, Conflict |
| 6 | TopologyExamples | Luna | 7 | Simplex, Dowker, UnitScopes, Certificates |
| 6 | WeightedExamples | Sol | 7 | WeightedClass |
| 6 | Synthesis | Luna | 3 | WeightedClass, Conditioning, NoiseExample |

**Suggested sequencing.** First release ObservationLattice and Graph, with Basic and FoolingThreshold alongside. Sol then proves ObservationSections while Terra builds Incidence. Release Conflict early so Noise is available for InformationPullback. In wave three prioritize Entropy, ObservationMaps and InformationCohomology. Then work on EntropyEquality, Conditioning, InformationExamples and InformationPullback. Finish the weighted bridge, noise example, synthesis and weighted controls. Use waiting time for independent modules and the source packets. Keep a separate reviewer for every source. The remaining core modules test the operational interpretation. Complete them before closing the project.

### Work packet for a cheap model

```text
Owner / card / module / baseline SHA:
Only writable file:
Required existing imports and pinned toolchain:
Exact Lean statement supplied by coordinator:
Already compiled dependencies and #check output (max 8 names):
One proof hint / forbidden shortcut / edge case:
Return declaration name, diff, command, actual result, open issue.
Stop after the card builds. Do not amend another contract.
```

Goals in the queues are mathematical specifications. Before each card is sent, the coordinator writes a literal Lean signature from the frozen API and verifies the types of its dependencies with a scratch #check. Keep imported statements in the packet and omit unrelated proof bodies. Target one local argument, roughly 5–25 proof lines. For a definition card, check its type and simplest defining equation. For a bridge card, prove each direction separately if needed. Do not commit placeholder proofs.

After two unsuccessful attempts on the same goal, return the elaborated goal, smallest diagnostic, exact failing command and suspected missing lemma. The coordinator splits the card, e.g. into a coercion identity and a mathematical lemma. A changed hypothesis requires a new reviewed signature, a counterexample or an explicit reason, and updates to every downstream packet. If a library construction is missing, record a blocked dependency and decompose it. T48–54 in particular are a feasibility branch, not permission to assume a missing comparison theorem.

Track progress in a coordinator-owned ledger with fields `id, status, signature, owner, file, revision, tested_command, exit, axiom_report, reviewer, source_locators, blockers`. Use planned → signature checked → ready → in progress → compiled → audited. Also allow blocked and refuted. Do not delete a failed target. Preserve the counterexample and dispatch a corrected statement under a revised ID.

### Existing assets and recovery

- Baseline declarations include `STE.partialFeasibilitySet` in `Ste.Basic`, `Ste.HellyConsistency` (fixed family), `STE.gluesOn_iff_nonempty_inter` in `Ste.LocalGluing`, `Ste.RepresentationBounds`, `Ste.VariablePresheaf`, `Ste.InfoTopology` and `Ste.HyperFrame`. Inspect `STE` namespaces with #check. Prefer reuse over duplicate APIs.
- Both Lean seeds were ported and rechecked in the first wave. The companion handoff archive includes byte-for-byte copies in `seeds/`. For this workspace the originals live in `/workspace/scratch/`. If neither source exists, mark the port blocked and recover the recorded artifact. Other lanes can continue. Do not substitute empty modules.
- `ObservationLattice.lean` SHA-256 `ff8cab1f8fc86993b286626eec264ee83dc4e9287f9cc8677b22aba98701f61b`.
- `FoolingThreshold.lean` SHA-256 `88e683a35a956679dd04d90b59f84763a6e187d2c7df27485d7a170c0c6f6510`.
- `local_actions.py` SHA-256 `2be190c4b6c5a3cc40cdc1435a2962d123ab75c6100c61122219e141ff29907f`. Optional SymPy sanity check only. Its computations do not discharge Lean cards.

### Validation and hard stop

Run from `lean/`. Use the pinned version with Lake on PATH. This workspace had it in `/workspace/scratch/lean-4.32.0-linux/bin`. On a fresh machine restore the pinned toolchain and fetch the Mathlib cache with `lake exe cache get` as needed, preserving `lake-manifest.json`. Use `lake build Ste.Operational.Basic` as the first example target once the corresponding file exists. On each card run `lake env lean Ste/Operational/<Module>.lean` after its imports are built, then `lake build Ste.Operational.<Module>` for release. See [the run record](Queue.md) for the checked targets.

0. **Information gate.** Check T69, L83, L86, L90–93, S88–89, S101–104, T100–103, L104, L115–119 and all four control rows plus T91–93. Verify that the hypotheses on X, probabilities, coefficients and the overlap occur in the actual statements. Failures must be recorded and the affected target revised before release.
1. **Type and proof gate.** All core cards have complete declarations. Record the actual statement with #check and #print axioms for each public result, including both seed ports. Permit only ordinary Lean logical foundations such as propext, Classical.choice and Quot.sound. Reject sorryAx, custom axioms, admitted goals, compiler-trust shortcuts and any unrecorded assumption. No native_decide as evidence. Inspect dependencies, not just a text scan. A build exit code alone is insufficient.
2. **Negative controls.** Recheck the empty feasible family, empty action set, duplicate evidence, zero or excessive budget, conflicting answers tied in cost, pairwise but not joint sufficiency, disconnected graph, nonzero group with vanishing class, acyclic nonface example, p=2 reduced degree zero and the n=4,k=2 unit example. State the different quantifiers for an individual certificate, a common certificate, a selectable menu and a minimal conflict.
3. **Integration gate.** The coordinator prepares `Ste/Operational.lean` importing all passed core modules, adds one import in `Ste.lean`, and verifies the import closure. No module imports its own umbrella. Run `lake build Ste.Operational`, `lake build Ste` and the repository's default `lake build` from `lean/`. Check a clean rebuild or actual CI on the same revision. The GitHub workflow runs on pull requests or listed branch patterns. A local build is not a CI result. Inspect Git status for unintended changes.
4. **Claim and citation gate.** Apply [the source coverage rules](Mechanization.md) to every relied-on mathematical result. Require a checked translation for every claimed instance of an external theory. Make a ledger row per proposed mathematical claim with exact hypotheses, Lean declaration, statement, #print axioms output, tested commit, reviewer, relevant source IDs and printed page or theorem number. A finite example does not prove its generalization. Quotient/range, geometric realization, homotopy equivalence, ordinary cohomology and reduced cohomology have distinct obligations. No claim supported solely by Python, an abstract or an analogy.
5. **Stop.** Return the formal library, verified sources and bibliography, counterexamples, and audit ledger. Outstanding core failures, missing evidence, or unsupported assertions keep drafting blocked. Extensions can only enter the claim set after their own checks. Manuscript work is a separate later decision after Lean confirmation.
