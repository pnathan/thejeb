# Sol · proof queue

[Shared signatures, dispatch protocol and proof gates](README.md) · [Source register](Sources.md)

**Current work** — R02.25 stationarity and rate existence, then OD.45 conditional profiles. R02.21, V.04–05 and V.17–21 and V.26 are checked. See [Vigneaux](Vigneaux.md) and [operators and data](OperatorData.md).

These rows preserve the original assignments. Use the [merged queue](proof-queue.tsv) for active dependencies, Shannon cards and actual Lean files. See [checked cards](checked.tsv) for build evidence. See also the [source proof queue](source-proofs.tsv). Work down a released module in table order. If an external module is pending, take a ready module or source packet. Within each row the ID is stable and the declaration stem is provisional. Only the coordinator edits shared files. A source ID is a reading assignment, never a proof premise.

## Basic

`lean/Ste/Operational/Basic.lean` · Core · Wave 1 · Baseline only

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| S02 | `answers` | Define answers R S as STE.partialFeasibilitySet (fun x => {a \| R x a}) S. Define Face R S as its nonemptiness. | Import Ste.Basic. Keep all parameters explicit. | - | R01 R02 |
| S03 | `mem_answers` | a ∈ answers R S ↔ ∀ x ∈ S, R x a. | Use Set.mem_iInter₂. | S02 | R01 R02 |
| S04 | `face_iff` | Face R S ↔ ∃ a, ∀ x ∈ S, R x a. | Use S03 under Exists. | S03 | R01 R02 |
| S05 | `answers_antitone` | S ⊆ T implies answers R T ⊆ answers R S. | Reuse partialFeasibilitySet_antitone. | S04 | R01 R02 |
| S06 | `face_down` | Face R T and S ⊆ T imply Face R S. | Transport a witness. | S05 | R01 R02 |
| S07 | `answers_empty` | answers R ∅ = univ. | Ext and simp. Face R ∅ needs Nonempty A. | S06 | R01 R02 |
| S08 | `answers_singleton` | answers R {x} = {a \| R x a}. | Extensionality and S03. | S07 | R01 R02 |
| S09 | `answers_union` | answers R (S ∪ T) = answers R S ∩ answers R T. | Split the bounded forall. | S08 | R01 R02 |
| S10 | `operational_iff` | Define Operational R S and prove iff S.Nonempty ∧ ∃ a, ∀ x ∈ S, R x a. | Conjoin nonemptiness with Face. Guard empty evidence. | S09 | R01 R02 |
| S11 | `sound_at_world` | If truth x ∈ S and a ∈ answers R S, then R x a. | Apply S03. Never infer truth membership. | S10 | R01 R02 |

## ObservationLattice

`lean/Ste/Operational/ObservationLattice.lean` · Prior artifact, recheck · Wave 1 · Baseline only

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| S00 | `baseline_lattice` | Check pinned Ste.InfoTopology and Ste.VariablePresheaf plus the prior ObservationLattice file. | Record HEAD, stdout and import list. Recover snapshot using README if absent. | - | R02 R03 |
| S01 | `port_lattice` | Bring the checked lattice file into its own module with its original namespaces. | No API rewrites. Check obs_union, all_sections_unique_iff, pairGlues_iff_common_and_commute, aligned_iff_zero_slack. | S00 | R02 R03 |

## ObservationSections

`lean/Ste/Operational/ObservationSections.lean` · Core · Wave 2 · ObservationLattice

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| S65 | `sectionMap` | Send x : T to its restriction in ↥(STE.localSections T U). | Package restrict_mem_localSections. Keep dependent alphabets. | S01 | R01 R02 R16 |
| S66 | `section_surjective` | Every genuine section has a preimage in T. | Unpack mem_localSections. No nonemptiness assumption. | S65 | R01 R02 R16 |
| S67 | `section_kernel` | The kernel of sectionMap is obs T U. | Subtype.ext_iff and the definition of obs. | S66 | R01 R02 R16 |
| S68 | `observationEquiv` | Give Quotient (obs T U) ≃ ↥(localSections T U). | Descend by S67. Use S66 and Quotient.sound for bijectivity. | S67 | R01 R02 R16 |
| S69 | `observationEquiv_mk` | Evaluate S68 on a world class. | Use the computation rule for the forward map. | S68 | R01 R02 R16 |
| S70 | `obs_refines` | U ⊆ W implies obs T W ≤ obs T U. | Use obs_iff pointwise. | S69 | R01 R02 R16 |
| S71 | `section_natural` | The quotient map of S70 corresponds under S68 to restriction of sections. | Quotient induction, S69 and localSections_restrict₂. | S70 | R01 R02 R16 |
| S72 | `obs_base_change` | For i : T′ ↪ T from inclusion, obs T′ U is the pullback of obs T U along i. | Prove the relation iff before packaging Setoid equality. | S71 | R01 R02 R16 |
| S73 | `section_base_change` | Under S68 the induced map on classes is the inclusion of section images. | Use S72 and quotient induction. Record injectivity. | S72 | R01 R02 R16 |
| S74 | `joint_sections` | Show Quotient (obs T U ⊓ obs T W) ≃ ↥(localSections T (U ∪ W)). | Transport S68 by obs_union. Check the representative formula. | S73 | R01 R02 R16 |
| S75 | `unique_information` | All sections on U have unique extension iff the observer distinguishes every two different feasible worlds. | Apply all_sections_unique_iff. Spell out the empty T case. | S74 | R01 R02 R16 |

## Entropy

`lean/Ste/Operational/Entropy.lean` · Core · Wave 3 · Incidence

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| S76 | `law` | Bundle weights w : X → ℝ on finite X with w x > 0 and sum one. | Infer Nonempty X. Use natural logarithms. | T69 | R02 R03 R18 R19 |
| S77 | `pushMass` | Define distribution of a map by summing w over fibers. Use pP for the quotient projection. | Use a sum of indicators. Include empty fibers. | S76 | R02 R03 R18 R19 |
| S78 | `sum_push` | Summing a test function against pushed mass equals summing its pullback against w. | Exchange finite sums and simplify the indicator. | S77 | R02 R03 R18 R19 |
| S79 | `block_pos` | Each quotient block has strictly positive mass. | Choose a representative for a positive summand. | S78 | R02 R03 R18 R19 |
| S80 | `mass_total` | Summing all block masses gives one. | Apply S78 with constant one. | S79 | R02 R03 R18 R19 |
| S81 | `entropy_mean` | Define H(P) = −Σ pP log pP and rewrite it as a sum on worlds. | Use S78 with log. | S80 | R02 R03 R18 R19 |
| S82 | `jointMass` | Define m(a,b) from paired projections and prove m(a,b)>0 iff Hit a b. | Positive finite summands and T65. Also record nonnegativity. | S81 | R02 R03 R18 R19 |
| S83 | `joint_hit` | At endpoints of an edge e, m equals pJ(e). | Compare fibers using T56. | S82 | R02 R03 R18 R19 |
| S84 | `marginals` | Prove row sums of m are pP and column sums are pQ. | Use S78 twice with singleton indicators. Split by side if needed. | S83 | R02 R03 R18 R19 |
| S85 | `component_mass` | Summing pP over vertices with label k gives pK(k). Prove the right version too. | Use S78 with a label indicator. | S84 | R02 R03 R18 R19 |
| S86 | `logRatio` | On edges set ℓ(e)=log(pJ(e) pK(k)/(pP(a) pQ(b))). Expand into four log terms. | Use S79 before applying Real.log_mul and Real.log_div. | S85 | R02 R03 R18 R19 |
| S87 | `conditionalInfo` | Define I as Σ pJ(e) ℓ(e). Rewrite as a sum on X. | Use S78 and endpoint equations. Only occupied cells occur. | S86 | R02 R03 R18 R19 |
| S88 | `entropy_slack` | Prove H(P)+H(Q)=H(J)+H(K)+I. | Expand S87 with S86, distribute finite sums, then S81. | S87 | R02 R03 R18 R19 |
| S89 | `entropy_detour` | For D(P,Q)=2H(J)−H(P)−H(Q), prove D(P,K)+D(K,Q)=D(P,Q)+2I. | Simplify meets with K by le_sup_left and le_sup_right. Use S88. | S88 | R02 R03 R18 R19 |

## EntropyEquality

`lean/Ste/Operational/EntropyEquality.lean` · Core · Wave 4 · Entropy

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| S90 | `reference` | Define q(a,b)=pP(a)pQ(b)/pK(k) on same-label pairs, zero otherwise. | Use decidable equality classically. No division on an empty component. | S89 | R02 R03 R18 R19 |
| S91 | `reference_pos` | q is nonnegative and positive exactly at same-label pairs. | Use S79 and cases on labels. | S90 | R02 R03 R18 R19 |
| S92 | `reference_row` | The row sum of q is pP(a). | Factor out pP(a)/pK(k), then S85 and cancellation. | S91 | R02 R03 R18 R19 |
| S93 | `reference_total` | Total reference mass equals total paired mass, both one. | Use S92, S84 and S80. | S92 | R02 R03 R18 R19 |
| S94 | `loss` | Define loss(u,v) as v when u=0 and u log(u/v)+v−u otherwise. | Record both simplification lemmas. Real.log at zero is never evidence. | S93 | R02 R03 R18 R19 |
| S95 | `log_strict` | For t>0 prove log t ≤ t−1 with equality iff t=1. | Check Mathlib strict inequality for t ≠ 1 and handle t=1. | S94 | R02 R03 R18 R19 |
| S96 | `loss_nonneg` | If u,v ≥ 0 and u>0 implies v>0, then loss ≥ 0. | Split u=0. Else use S95 at v/u and multiply by u. | S95 | R02 R03 R18 R19 |
| S97 | `loss_zero` | Under S96 assumptions, loss=0 iff u=v. | Use the strict case of S95 and handle u=0 separately. | S96 | R02 R03 R18 R19 |
| S98 | `dominated` | Positive paired mass implies positive reference mass. | Use S82, T58 and S91. | S97 | R02 R03 R18 R19 |
| S99 | `info_pairs` | Rewrite I as Σ over pairs of m log(m/q), with zero contribution on missing pairs. | Use S78 on pairs and S87 on worlds. Compare pointwise via S83 and S90. | S98 | R02 R03 R18 R19 |
| S100 | `info_loss` | I is the sum of loss(m,q) over every vertex pair. | Add the zero total correction from S93. Split m=0. | S99 | R02 R03 R18 R19 |
| S101 | `info_nonneg` | Prove I ≥ 0 and the entropy lattice inequality. | Apply S96 termwise via S98, then S88. | S100 | R02 R03 R18 R19 |
| S102 | `info_zero` | I=0 iff m=q pointwise, the finite conditional independence criterion given K. | Use S100, nonnegative sum zero and S97. | S101 | R02 R03 R18 R19 |
| S103 | `zero_full` | I=0 implies Full. | S102 and S91 give positive mass on every same-label pair. Apply S82. | S102 | R02 R03 R18 R19 |
| S104 | `zero_logRatio` | I=0 implies ℓ vanishes on every edge. | Apply S102 at endpoints, then S83 and S79. | S103 | R02 R03 R18 R19 |

## WeightedExamples

`lean/Ste/Operational/WeightedExamples.lean` · Core · Wave 6 · WeightedClass

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| S105 | `square_law` | Define strictly positive square weights (a,b,b,a) with 2(a+b)=1. | Use T79. Check normalization by the four-case equivalence. | L116 | R02 R03 R18 R19 |
| S106 | `uniform_square` | At a=b=1/4 prove λ=0 and I=0 despite dimension one. | Constant log mass is additive. Use L115 and T86. | S105 | R02 R03 R18 R19 |
| S107 | `biased_square` | At a=3/8,b=1/8 prove λ ≠ 0. | L109 would give a²=b². Compute the masses from S83. | S106 | R02 R03 R18 R19 |
| S108 | `positive_gap` | For S107 prove strict entropy inequality while PairGlues holds. | Use L107, S101 and S88. Compare T86 to S106. | S107 | R02 R03 R18 R19 |
| S109 | `path_gap` | On the missing-11 table prove λ=0 for every positive law. | Give left and right potentials fitting the three log masses explicitly. Apply L105. | S108 | R02 R03 R18 R19 |
| S110 | `support_gap` | On that table prove I>0 even with λ=0. | Use T84, S101, L115 and S109. | S109 | R02 R03 R18 R19 |
| S111 | `diagonal_gap` | On the diagonal prove I=0 for any positive law but no gluing. | Use singleton components and a left-only log potential, then L115 and T82. | S110 | R02 R03 R18 R19 |

## Policies

`lean/Ste/Operational/Policies.lean` · Core · Wave 2 · Wait for Basic, ObservationLattice

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| S12 | `sufficient` | Define cell P x = {y \| P.r x y} and Sufficient R P := ∀ x, Face R (cell P x). | Use Mathlib Setoid with the refinement order. | S11 S01 | R02 R03 R06 |
| S13 | `cell_refines` | P ≤ Q implies cell P x ⊆ cell Q x. | Apply relation inclusion. | S12 | R02 R03 R06 |
| S14 | `sufficient_refine` | P ≤ Q and Sufficient R Q imply Sufficient R P. | Apply S06 to S13. | S13 | R02 R03 R06 |
| S15 | `policy_implies_sufficient` | Given f : X → A, ∀ x, R x (f x), and P ≤ Setoid.ker f, show sufficiency. | Choose f x on its class. | S14 | R02 R03 R06 |
| S16 | `sufficient_implies_policy` | A sufficient P admits a valid policy constant on each P-class. | Use Classical.choose on the common answers to a class. Prove equal cells give equal choices via a function of the class set. | S15 | R02 R03 R06 |
| S17 | `sufficient_iff_policy` | Package S15 and S16 into a policy iff. | Use ∃ f, (∀ x, R x (f x)) ∧ P ≤ Setoid.ker f. | S16 | R02 R03 R06 |
| S18 | `query_sufficient` | For R x a := q x = a, sufficiency iff P ≤ Setoid.ker q. | Reflexivity supplies the answer. | S17 | R02 R03 R06 |
| S19 | `descend_surjection` | For surjective g and Setoid.ker g ≤ Setoid.ker f prove ∃ h, f = h ∘ g. | Choose one preimage per target. Use function extensionality. | S18 | R02 R03 R06 |
| S20 | `scope_sufficient` | Apply S17 to STE.Observation.obs T U and express the policy as a function on genuine local sections. | Descend along T → ↥(localSections T U) via S19. Use Subtype.ext. | S19 | R02 R03 R06 |

## LeastInformation

`lean/Ste/Operational/LeastInformation.lean` · Core · Wave 3 · Wait for Policies

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| S21 | `compatible` | Define Compat R x y := Face R {x,y}. Prove symmetry. | Swap insert order. | S20 | R02 R06 |
| S22 | `sufficient_rel_compat` | If Sufficient R P then P.r x y → Compat R x y. | Restrict cell x to the pair. | S21 | R02 R06 |
| S23 | `pair_partition` | Define the partition joining just x and y by the kernel of a function mapping y to x and fixing all other values. | Use classical equality and Setoid.ker. Prove x and y related. | S22 | R02 R06 |
| S24 | `pair_cell` | Each cell of S23 is contained in {x,y} or is a singleton. | Split on whether the representative is x or y. | S23 | R02 R06 |
| S25 | `pair_sufficient` | If every singleton is feasible and x,y compatible, the partition from S23 is sufficient. | Apply S24, S06. | S24 | R02 R06 |
| S26 | `greatest_forces_compat` | If P is greatest among sufficient partitions, P.r x y ↔ Compat R x y. | S22 and S25. P supplies singleton feasibility. | S25 | R02 R06 |
| S27 | `star_trans` | If each compatibility star is feasible, Compat is transitive. | Both endpoints lie in the middle star by symmetry. Apply S06. | S26 | R02 R06 |
| S28 | `greatest_iff_stars` | A greatest sufficient setoid exists iff every set {y \| Compat R x y} is a face, assuming feasible singletons. | Forward S26. Reverse S27, symmetry, singleton feasibility and S22 give the greatest compatible setoid. | S27 | R02 R06 |
| S29 | `query_greatest` | The unique-answer relation has greatest sufficient partition ker q. | Apply S18 with IsGreatest. | S28 | R02 R06 |
| S30 | `triangle_counterexample` | On Fin 3, R x a := a ≠ x has pairwise feasible classes but no greatest sufficient setoid. | Check pairs by a Fin 3 case split and contradict S26 on the universal class. | S29 | R02 R06 |

## Library

`lean/Ste/Operational/Library.lean` · Core · Wave 4 · Wait for LeastInformation, Conflict

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| S31 | `covers` | Define Covers R m := ∃ choices : Fin m → A, ∀ x, ∃ i, R x (choices i). | Use actual labeled choices. Treat empty X separately. | S30 T05 | R02 R06 R07 |
| S32 | `label_policy` | Covers R m iff there exist label : X → Fin m and choices satisfying R x (choices (label x)). | Choose a label pointwise. | S31 | R02 R06 R07 |
| S33 | `policy_partition` | From labels and choices deduce Sufficient R (Setoid.ker label). | Use S15 on the composite. | S32 | R02 R06 R07 |
| S34 | `finite_menu_of_partition` | A sufficient P on finite X gives a library indexed by its quotient. | Descend S17 via S19, enumerate the quotient. State with Fintype (Quotient P). | S33 | R02 R06 R07 |
| S35 | `incompat_lower_bound` | For pairwise incompatible finite F ⊆ X and Covers R m prove F.encard ≤ m. | The label map is injective on F. Use Set.encard_le_encard_of_injOn. | S34 | R02 R06 R07 |
| S36 | `coloring_iff` | For finite X and Nonempty A, a labeling supports a valid choice function iff no minimal conflict is monochromatic. | Apply T05 to each fiber. Empty labels need a default action. | S35 | R02 R06 R07 |
| S37a | `extend_to_facet` | Every face in a finite world space lies in a maximal face. | Maximize the card of a containing face. | S36 | R02 R06 R07 |
| S37b | `greatest_cells` | With a greatest sufficient P, cells are faces containing every face they meet. | Use S26 on each pair. | S37a | R02 R06 R07 |
| S37c | `disjoint_stars` | Under disjointness of distinct maximal faces, every compatibility star lies in a single facet. | Extend each compatible pair, use the shared central point. | S37b | R02 R06 R07 |
| S37 | `greatest_iff_facets` | For finite X with feasible singletons, a greatest sufficient partition exists iff distinct maximal faces are disjoint. | Use the three preceding lemmas and S28. Include disjointness of distinct maximal faces. | S37c | R02 R06 R07 |

## Noise

`lean/Ste/Operational/Noise.lean` · Core · Wave 3 · Wait for Basic, Conflict

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| S38 | `cost` | For finite evidence I and predicates E i define cost x as the count of failed predicates, and T r by cost x ≤ r. | Use Finset.univ.filter with classical decidability. | S11 T05 | R01 R12 |
| S39 | `deletion_forward` | x ∈ T r implies some deletion set of size ≤ r leaves all remaining predicates true. | Choose exactly the violations. | S38 | R01 R12 |
| S40 | `deletion_reverse` | If deleting ≤ r predicates makes x valid then x ∈ T r. | Bound cardinality by inclusion. Combine with S39. | S39 | R01 R12 |
| S41 | `noise_mono` | r ≤ s implies T r ⊆ T s. | Transitivity of ≤. | S40 | R01 R12 |
| S42 | `robust_antitone` | answers R (T s) ⊆ answers R (T r) for r ≤ s. | Apply S05. Do not claim Operational is antitone below feasibility. | S41 | R01 R12 |
| S43 | `window` | If r ≤ s ≤ t and Operational holds at r and t, it holds at s. | Take nonemptiness from r and a common action from t. | S42 | R01 R12 |
| S44 | `query_window` | For finite X and realized answer a, unique nonvacuous answer a iff a world with q = a costs ≤ r and every contrary world costs > r. | Use S03. This handles ties and absent alternatives without infinity. | S43 | R01 R12 |
| S45 | `action_breakdown` | A fixed action belongs to answers R (T r) iff all worlds rejecting it cost > r. | Unfold T and S03. | S44 | R01 R12 |
| S46 | `example_windows` | Give a tiny finite instance with nonempty uncertainty, two distinct query answers and a common valid action. | Construct explicitly. Check unattainable, feasible and failed noise levels separately. | S45 | R01 R12 |

## Repair

`lean/Ste/Operational/Repair.lean` · Core · Wave 4 · Wait for Noise

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| S47 | `repair_iff_hit` | For finite X, deleting D from X leaves a face iff D intersects every minimal conflict. | Use T05 on the complement. | S46 | R01 R07 R12 |
| S48 | `mass_mono` | For weights X → ℚ with nonnegative values, prove finite subset weight monotonicity. | Use Finset.sum_le_sum_of_subset_of_nonneg. | S47 | R01 R07 R12 |
| S49 | `action_repair` | For action a, its invalid worlds form a repair, and every repair contains such a set for some a. | Use S04 on the complement. Empty residual is allowed here. | S48 | R01 R07 R12 |
| S50a | `cost_complement` | Weight of a rejected set is total minus weight accepted. | Use Finset.sum_add_sum_compl. | S49 | R01 R07 R12 |
| S50b | `maximize_acceptance` | Choose an action with maximal accepted weight. | Use nonempty Finset.univ and exists_max_image. | S50a | R01 R07 R12 |
| S50c | `maximize_gives_min` | The complement of a maximizing support has no greater weight than any repair. | Apply S48–49. | S50b | R01 R07 R12 |
| S50 | `optimal_weight` | For finite nonempty X,A, minimum repair weight equals total weight minus maximum weight accepted by one action. | Compare S49 and S48. Use complementary sums. Prove attained via finite extrema. | S50c | R01 R07 R12 |
| S51 | `robust_repair` | If total weight is one and some action has positive accepted weight, an optimal repair leaves nonempty operational knowledge. | Use S50 with a maximizing action. Excluding worlds differs from deleting evidence. | S50 | R01 R07 R12 |

## Applications

`lean/Ste/Operational/Applications.lean` · Core · Wave 6 · Wait for Library, UnitScopes, Boxes

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| S52 | `boxes_as_menus` | Combine S31 with T14–15 for the box-action instance. | Obtain exact equivalence Covers R m ↔ STE.HasRectCover T m. | S37 T47 T16 T15 | R04 R06 R08 |
| S53 | `two_messages` | Instantiate S32 and T47 to show a minimal menu of size two in the four-scope example. | Rule observes the omitted index. Eliminate size zero via a context. | S52 | R04 R06 R08 |
| S54 | `no_least_observer` | Use T46, S26 to show no greatest sufficient partition exists for this four-scope relation. | All pairs compatible forces top, contradict no triple. | S53 | R04 R06 R08 |
| S55 | `menu_lower` | Each response in T45 covers at most n−k omitted indices, so a menu of size m forces n ≤ m*(n−k). | Use Finset.card_biUnion_le over labels. | S54 | R04 R06 R08 |
| S56 | `partition_chunks` | For 0 < n−k and n ≤ m*(n−k) partition Fin n via division by n−k into m fibers of size ≤ n−k. | Show the remainder map injective on each fiber. | S55 | R04 R06 R08 |
| S57 | `menu_upper` | Pick a response on each fiber using T45. Conclude Covers iff n ≤ m*(n−k). | Allow unused labels using T42. | S56 | R04 R06 R08 |
| S58 | `local_global_gap` | For the unit example prove each scope individually successful, all scopes together fail, and the scope-family relation is distinct from a failure complex. | Use singleton and full sets in T45. Specify each predicate explicitly. | S57 | R04 R06 R08 |

## Persistence

`lean/Ste/Operational/Persistence.lean` · Extension · Wave 5 · Wait for Repair, Dowker

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| S59 | `relation_inclusion` | Show Face is monotone in the underlying relation both before and after flip. | Pointwise transport by S04. | S51 T32 | R08 R13 R14 |
| S60 | `noise_induced` | On fixed ambient X use faces S ⊆ T r with Face R S. Prove inclusion in the analogous complex at s ≥ r. | S41 and relation fixed. Exclude phantom vertices outside T r. | S59 | R08 R13 R14 |
| S61 | `answers_restrict` | Show the inclusion of common-action sets for S ⊆ T runs from T to S. | Use S05. Prove identity and composition for the subtype inclusions. | S60 | R08 R13 R14 |
| S62 | `weight_count` | For each S on finite X,A count actions valid simultaneously on S as the sum of multiplicities of exact column supports containing S. | Partition the action type by the subset it accepts. | S61 | R08 R13 R14 |
| S63 | `recover_support` | By descending induction recover exact-support multiplicities from all counts, including the count at ∅. | Subtract only strict supersets using S62. Verify invisible empty columns. | S62 | R08 R13 R14 |
| S64a | `equiv_fibers` | For matching finite support multiplicities construct an equivalence between each fiber. | Use Fintype.equivOfCardEq. | S63 | R08 R13 R14 |
| S64b | `equiv_actions` | Assemble the fiber equivalences into an action equivalence. | Use Equiv.sigmaCongrRight and fiber decomposition. | S64a | R08 R13 R14 |
| S64 | `relation_iso` | Equal counts on all subsets imply a column bijection respecting the fixed row labels. | Choose bijections between equal-sized fibers and glue via sigma decomposition. No category-level equivalence implied. | S64b | R08 R13 R14 |
