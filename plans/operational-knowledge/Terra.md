# Terra · proof queue

[Shared signatures, dispatch protocol and proof gates](README.md) · [Source register](Sources.md)

**Current work** — R02.24 inverse conventions and V.23 source comparison. V.06–09, V.12–13, V.22, R02.22–23 and OD.64–65 are checked. See [Vigneaux](Vigneaux.md) and [operators and data](OperatorData.md).

These rows preserve the original assignments. Use the [merged queue](proof-queue.tsv) for active dependencies, Shannon cards and actual Lean files. See [checked cards](checked.tsv) for build evidence. See also the [source proof queue](source-proofs.tsv). Work down a released module in table order. If an external module is pending, take a ready module or source packet. Within each row the ID is stable and the declaration stem is provisional. Only the coordinator edits shared files. A source ID is a reading assignment, never a proof premise.

## FoolingThreshold

`lean/Ste/Operational/FoolingThreshold.lean` · Prior artifact, recheck · Wave 1 · Baseline only

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| T00 | `baseline_threshold` | Build Ste.RepresentationBounds and Ste.VariablePresheaf and recheck the scratch threshold file. | Verify hash. Preserve the existing type of Witness. | - | R04 R05 |
| T01 | `port_threshold` | Bring the threshold file into its own module retaining STE.ScopeFooling. | Check witness_iff, Witness.mono, above_iff_layer, sharp_threshold, realize_failure_complex. | T00 | R04 R05 |

## Incidence

`lean/Ste/Operational/Incidence.lean` · Core · Wave 2 · ObservationLattice, Graph

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| T55 | `pairGraph` | For P,Q on X define J=P⊓Q, K=P⊔Q, vertices (X/P) ⊕ (X/Q), edges X/J, oriented left to right. | Use Quotient types. Endpoint maps descend by inf_le_left and inf_le_right. | S01 L06 | R02 R03 R09 R19 |
| T56 | `edge_injective` | Two edges with the same endpoint pair coincide. | Quotient induction twice and Quotient.exact on each side. | T55 | R02 R03 R09 R19 |
| T57 | `commonLabel` | Define vertex labels in X/K from both sides. | Descend by le_sup_left and le_sup_right. Prove representative equations. | T56 | R02 R03 R09 R19 |
| T58 | `label_agrees` | Endpoints of each edge have equal label. | Induct on the joint class. | T57 | R02 R03 R09 R19 |
| T59 | `label_onto` | Every K class labels a left vertex and a right vertex. | Choose the same world for both. Holds for empty X. | T58 | R02 R03 R09 R19 |
| T60 | `agree_respects_P` | If f agrees across edges, evaluation on left classes respects P. | Use Quotient.sound. | T59 | R02 R03 R09 R19 |
| T61 | `agree_respects_Q` | Under agreement the same evaluation respects Q. | Move via the two incident edges to the right classes. | T60 | R02 R03 R09 R19 |
| T62 | `agree_respects_K` | Show K ≤ kernel of the left evaluation on worlds. | Apply sup_le with T60 and T61. | T61 | R02 R03 R09 R19 |
| T63 | `common_descend` | Descend that evaluation to X/K. Prove recovery on both summands. | Use T62 and agreement on the right. | T62 | R02 R03 R09 R19 |
| T64 | `common_universal` | Agreement iff there exists a unique g on X/K with f = g ∘ commonLabel. | Uniqueness by T59. Converse by T58. | T63 | R02 R03 R09 R19 |
| T65 | `cell_inhabited` | Define Hit a b by existence of an edge at (a,b). On representatives it is Step P Q x y. | Unpack endpoints. Use symmetry of Q. | T64 | R02 R03 R09 R19 |
| T66 | `component_rectangle` | Define Full by every same-label pair being Hit. Prove Full iff K.r ≤ Step pointwise. | Induct on the two classes. Use T65 and Quotient.exact. | T65 | R02 R03 R09 R19 |
| T67 | `full_of_commute` | CommuteRel P Q implies Full. | Use sup_le_step and T66. | T66 | R02 R03 R09 R19 |
| T68 | `commute_of_full` | Full implies CommuteRel P Q. | Reverse each two-step path via symmetry of K and T66. | T67 | R02 R03 R09 R19 |
| T69 | `glue_support` | For observers, PairGlues iff K = obs T (U ∩ W) and Full. | Combine the seed gluing theorem with T67–68. Require equality on T. | T68 | R02 R03 R09 R19 |

## ObservationMaps

`lean/Ste/Operational/ObservationMaps.lean` · Core · Wave 3 · Incidence, ObservationSections

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| T70 | `observerMap` | Bundle f : X → Y preserving P to P′ and Q to Q′ on related pairs. | Allow changing worlds. State identity and composition data. | T69 S75 | R02 R09 R13 R16 |
| T71 | `mapVertices` | Descend f separately on each vertex summand. | Use Quotient.map with T70. | T70 | R02 R09 R13 R16 |
| T72 | `mapEdges` | Descend f to the joint quotient and prove both endpoint squares commute. | Use both relation implications. Induct on a representative. | T71 | R02 R09 R13 R16 |
| T73 | `mapLabels` | Descend f to common quotients and commute with vertex labels. | Use sup_le on pulled back target K′. | T72 | R02 R09 R13 R16 |
| T74 | `maps_id` | Identity data give identity vertex, edge and label maps. | Extensionality on representatives. | T73 | R02 R09 R13 R16 |
| T75 | `maps_comp` | Composition data give composites on vertices, edges and labels. | Induct on classes. Name the three projection lemmas separately. | T74 | R02 R09 R13 R16 |
| T76 | `restrict_scopes` | For U ⊆ U′ and W ⊆ W′, build an observerMap from larger scopes to smaller. | Use S70. Identify induced vertex maps via S71. | T75 | R02 R09 R13 R16 |
| T77 | `include_worlds` | For T′ ⊆ T build an observerMap at fixed scopes from T′ to T. | Use S72–73. Common components can merge. | T76 | R02 R09 R13 R16 |
| T78 | `observation_square` | Scope restriction commutes with feasible-set inclusion on vertices and edges. | Check the two world functions coincide then apply T75. | T77 | R02 R09 R13 R16 |

## InformationExamples

`lean/Ste/Operational/InformationExamples.lean` · Core · Wave 4 · ObservationMaps, InformationCohomology

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| T79 | `binary_scopes` | Fix two Boolean coordinates and disjoint singleton observations. Identify a feasible table with a subset of the square. | Name the four assignments. Use the actual scope API. | T78 L93 | R01 R02 R03 R09 |
| T80 | `binary_overlap` | For nonempty tables the empty overlap has one block. | Use obs_iff and blockCount_top. | T79 | R01 R02 R03 R09 |
| T81 | `diagonal_counts` | For {00,11}, compute b(P), b(Q), b(J), b(K) as 2,2,2,2. | Both observers separate worlds. Use blockCount_bot. | T80 | R01 R02 R03 R09 |
| T82 | `diagonal_failure` | Prove H¹ has dimension zero yet PairGlues fails. | Apply L90 and T69 with T80–81. | T81 | R01 R02 R03 R09 |
| T83 | `path_counts` | For {00,01,10}, compute counts 2,2,3,1. | Give coordinate quotient equivalences. Connect 01 to 10 via 00. | T82 | R01 R02 R03 R09 |
| T84 | `path_failure` | Prove H¹ has dimension zero and K equals overlap, yet Full fails. | Use L90, T83 and the missing pair 11. Conclude failure by T69. | T83 | R01 R02 R03 R09 |
| T85 | `square_counts` | For all four assignments compute counts 2,2,4,1. | Reuse T83 projections. Construct a two-step path for arbitrary endpoints. | T84 | R01 R02 R03 R09 |
| T86 | `square_success` | Prove H¹ has dimension one and PairGlues holds. | Apply L90 and T69. Construct the combined assignment. | T85 | R01 R02 R03 R09 |
| T87 | `square_invariant` | Define alternating evaluation on four edges and prove it annihilates every additive statistic over any field. | Order 00,01,10,11 with signs +,−,−,+. Cancel by ring laws. | T86 | R01 R02 R03 R09 |
| T88 | `square_class` | Show the 11-indicator has nonzero class over ℚ. | Use L86 and T87. Evaluate the alternating sum. | T87 | R01 R02 R03 R09 |
| T89 | `duplicate_world` | Replace X by X × Bool and pull both partitions back along fst. Prove joint quotient equivalence. | Use quotient lifts and section x ↦ (x,false). Prove both composites. | T88 | R01 R02 R03 R09 |
| T90 | `duplicate_rank` | Prove H¹ dimension is unchanged by T89. | Give P,Q equivalences likewise. For K use T73 for projection and section, then equality on each fst fiber. Apply L90. | T89 | R01 R02 R03 R09 |

## Conditioning

`lean/Ste/Operational/Conditioning.lean` · Core · Wave 4 · Entropy

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| T94 | `fiberLaw` | For a block a of P give its subtype the law w(x)/pP(a). | Use S79 and S77 to prove positivity and normalization separately. | S89 | R02 R18 R20 R21 |
| T95 | `fiberObserver` | Pull Q back to the P-fiber and inject its quotient into X/Q. | Induct on representatives. The image consists exactly of b with Hit a b. | T94 | R02 R18 R20 R21 |
| T96 | `fiberMass` | At a fiber world x, its Q-block has conditional mass pJ([x])/pP(a). | Unfold S77 and T94. Convert subtype sum to the corresponding filter. Identify the joint fiber. | T95 | R02 R18 R20 R21 |
| T97 | `conditionalMean` | Define C(P,Q) = Σ pP(a) H(Q restricted to fiber a) using T94–95. | Only evaluate on actual, hence positive, P-blocks. | T96 | R02 R18 R20 R21 |
| T98 | `fiberExpect` | For any world statistic the average of fiber expectations equals its expectation on X. | Cancel pP(a) and sum by fibers. Split subtype coercion into a helper. | T97 | R02 R18 R20 R21 |
| T99 | `conditionalLog` | Rewrite C(P,Q) as minus the world expectation of log(pJ/pP). | S81 on each fiber then T96 and T98. | T98 | R02 R18 R20 R21 |
| T100 | `chainRule` | Prove H(J)=H(P)+C(P,Q). | Expand T99 by positivity using S79. Apply S81 twice. | T99 | R02 R18 R20 R21 |
| T101 | `degreeOne` | Define the finite degree-one expression C(P,Q)−H(P⊓Q)+H(P) and prove it vanishes. | Apply T100. Reserve identification with a published complex for the source comparison. | T100 | R02 R18 R20 R21 |
| T102 | `conditioningIdentity` | Prove C(P,Q)+C(P⊓Q,R)=C(P,Q⊓R). | Apply T100 three times and inf_assoc. | T101 | R02 R18 R20 R21 |
| T103 | `informationDrop` | Prove I = C(K,Q)−C(P,Q) with K=P⊔Q. | Apply T100 twice, absorption and S88. The right side uses conditional entropies of Q. | T102 | R02 R18 R20 R21 |

## NoiseExample

`lean/Ste/Operational/NoiseExample.lean` · Core · Wave 5 · InformationPullback, InformationExamples

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| T91 | `one_predicate` | Choose the single predicate excluding 11 on the Boolean square. Identify T 0 with the path and T 1 with the square. | Unfold S38 and count failures. Use equality of sets. | L104 T90 | R01 R02 R09 R13 |
| T92 | `noise_class_dies` | The pullback H¹(T 1) → H¹(T 0) kills the nonzero class of T88. | Transport along T91. The target has finrank zero by T84. Use L101. | T91 | R01 R02 R09 R13 |
| T93 | `stable_query` | For either budget prove the first-coordinate query is answered by the first scope while a constant answer fails. | Use obs_iff and the worlds 00 and 10. State as existence of a section function and failure of a global constant. | T92 | R01 R02 R09 R13 |

## Conflict

`lean/Ste/Operational/Conflict.lean` · Core · Wave 2 · Wait for Basic

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| T02 | `minimalConflict` | Define Conflict R B as failure of Face R B with every strict subset a face. | Use Set X. Import Ste.Operational.Basic. | S09 | R01 R07 |
| T03 | `conflict_antichain` | Two comparable minimal conflicts coincide. | A strictly smaller one would be a face. | T02 | R01 R07 |
| T04 | `exists_conflict` | Every finite nonface contains a minimal conflict. | Minimize Finset.card among nonfaces in the powerset. Use strict cardinal monotonicity. | T03 | R01 R07 |
| T05 | `face_iff_no_conflict` | Finite S is a face iff S contains no minimal conflict. | T04 and S06. | T04 | R01 R07 |
| T06 | `hereditary_helly` | Define HellyAt R h. Require the implication for every finite subfamily S. | Use quantification over finite subsets of S with ncard ≤ h. | T05 | R01 R07 |
| T07 | `helly_bounds_conflicts` | HellyAt R h implies all finite minimal conflicts have size ≤ h. | If larger, every small subset is proper. | T06 | R01 R07 |
| T08 | `bounded_conflicts_helly` | The reverse of T07. | Apply T04. Package the iff. | T07 | R01 R07 |
| T09 | `helly_bridge` | On finite X, HellyAt R h implies STE.HasHelly (fun x => {a \| R x a}) h. | Use S03 on univ. Convert Finset to Set. The existing HasHelly refers to just one family. | T08 | R07 R17 |
| T10 | `boundary_faces` | For a conflict B and S ⊆ B, Face R S iff S ≠ B. | Use proper subset in T02. Include singletons and spell out the empty action type. | T09 | R07 R17 |

## Boxes

`lean/Ste/Operational/Boxes.lean` · Core · Wave 3 · Wait for Conflict, FoolingThreshold

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| T11 | `box_action` | On worlds ↥T define the action type of rectangles contained in T. Relation means membership. | Subtype of Set (∀ v, A v) with IsRectangle and subset proofs. | T10 T01 | R04 R05 |
| T12 | `box_face_iff` | A family S of worlds shares a box iff boxClosure (Subtype.val '' S) ⊆ T. | Use boxClosure_subset_of_rectangle and isRectangle_boxClosure. | T11 | R04 R05 |
| T13 | `box_fooling_iff` | For F ⊆ T, STE.IsFoolingSet T F iff distinct points of F have no common box action. | Unpack definitions. State pair criterion on the subtype. | T12 | R04 R05 |
| T14 | `rect_cover_to_policy` | An exact m-rectangle cover gives m labeled choices covering all worlds of T. | Convert union equality to ∀ x, ∃ i. Include m = 0. | T13 | R04 R05 |
| T15 | `policy_to_rect_cover` | The reverse of T14 for a Fin m-indexed tuple of box actions covering T. | Use each box subset proof. Combine into iff. | T14 | R04 R05 |
| T16 | `gluing_fiber_bridge` | Instantiate S04 with contexts as worlds and global solutions in ↥T as actions. Face R K ↔ STE.GluesOn T U s K. | Import Ste.LocalGluing. Map global witnesses through subtype construction and projection. | T15 | R10 R16 |

## Certificates

`lean/Ste/Operational/Certificates.lean` · Core · Wave 4 · Wait for Boxes

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| T17 | `cert_relation` | Define Cert T k U F by Witness T U F and F.encard = ↑k. | Use action type Set (∀ v, A v) constant across scopes. | T15 | R04 R05 R08 |
| T18 | `cert_mono` | A fixed certificate remains valid at a larger scope. | Invoke Witness.mono. This is covariant in scope. | T17 | R04 R05 R08 |
| T19 | `witness_subset` | Shrinking F preserves Witness. | Reuse the pairwise condition and subset transitivity. | T18 | R04 R05 R08 |
| T20 | `exact_size` | A witness of encard ≥ k has a subwitness of encard k. | Set.exists_subset_encard_eq and T19. | T19 | R04 R05 R08 |
| T21 | `above_iff_local` | For finite V, Above T k d iff each scope of size ≥ d admits a Cert. | Use T20 then encard monotonicity. Avoid vacuous threshold claims if d > card V. | T20 | R04 R05 R08 |
| T22 | `uniform_iff_face` | A uniform k-certificate on a family D is exactly Face (Cert T k) D. | Apply S04. Separate scope families from world families. | T21 | R04 R05 R08 |
| T23 | `failure_down` | The predicate foolingNumber (localSections T U) < k is downward closed in U. | Use profile_mono. | T22 | R04 R05 R08 |
| T24 | `failure_nested` | The failure families increase as k increases. | Use lt_of_lt_of_le. No homology claim. | T23 | R04 R05 R08 |
| T25 | `minimal_success` | In a finite ground set every successful scope contains a minimal successful scope. | Minimize cardinality on its powerset. Use existence of Cert for success. | T24 | R04 R05 R08 |
| T26 | `minimal_library` | A fixed library covers all successful scopes iff it covers every minimal one. | Use T25 and T18. | T25 | R04 R05 R08 |

## UnitScopes

`lean/Ste/Operational/UnitScopes.lean` · Core · Wave 5 · Wait for Certificates

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| T35 | `units` | For n ≥ 3 define e i : Fin n → Bool, T = range e, scope U i = complement of {i}. Prove e injective. | Evaluate at i. Use separate definitions with explicit n. | T26 | R04 R08 |
| T36 | `project_units` | On U i, sections are zero and the visible unit vectors. | Use STE.mem_localSections and split on the omitted index. | T35 | R04 R08 |
| T37 | `visible_separation` | Two distinct visible units cannot lie in one box contained in this projection. | Use IsRectangle.mix_mem to force two ones. Contradict T36. | T36 | R04 R08 |
| T38 | `hidden_pair` | The hidden unit and any single visible unit lie in some common valid projected box. | Allow both bits at the visible coordinate and zero elsewhere. | T37 | R04 R08 |
| T39 | `witness_visible` | For F ⊆ T with at least two points, Witness T (U i) F iff e i ∉ F. | Forward T38, reverse T37. Select a distinct second point. | T38 | R04 R08 |
| T40 | `index_set` | Each finite F ⊆ T corresponds to an equal-sized subset of Fin n. | Use preimage under e, image equality and encard_image. | T39 | R04 R08 |
| T41 | `simultaneous` | For a nonempty family J of omitted indices, k ≥ 2, a shared Cert exists iff k ≤ n − J.ncard. | Use T39–40 and choose a subset of the complement. Restrict to J.Nonempty. | T40 | R04 R08 |
| T42 | `empty_family` | Bundle actions as valid k-subsets of T. Show the empty family has a response for 2 ≤ k ≤ n. | Use Set.exists_subset_card_eq. Raw F outside T would distort counts. | T41 | R04 R08 |
| T43a | `cert_index_forward` | From a shared bundled certificate extract a k-subset avoiding all omissions. | Use T40 and T39. | T42 | R04 R08 |
| T43b | `cert_index_backward` | From a surviving k-subset build a bundled certificate common on J. | Use Set.image, T35, T39. | T43a | R04 R08 |
| T43c | `cert_index_inverse` | Prove the two index maps are inverse on underlying sets. | Extensionality and injectivity of e. | T43b | R04 R08 |
| T43 | `choice_equiv` | Construct an equivalence between shared bundled responses and k-subsets of the surviving indices. | Maps via e and preimage. Prove inverse laws separately if needed. | T43c | R04 R08 |
| T44 | `choice_count` | Compute the number as Nat.choose (n − J.ncard) k, including J = ∅. | Use the equivalence and Finset.powersetCard. | T43 | R04 R08 |
| T45 | `skeleton` | For 2 ≤ k < n the response complex on omitted indices consists exactly of subsets of size ≤ n−k. | Combine T41–42. Use a bundled relation R i F := Witness T (U i) F.val. | T44 | R04 R08 |
| T46 | `four_case` | For n=4,k=2 prove every pair of scopes shares one certificate and no triple does. | Use T44–45. Derive the four, six, zero face counts. | T45 | R04 R08 |
| T47 | `pair_library` | Show the choices {0,1} and {2,3} cover every omitted index; no one choice suffices. | Use disjointness and T39. No lower bound on arbitrary information models. | T46 | R04 R08 |

## Dowker

`lean/Ste/Operational/Dowker.lean` · Core · Wave 3 · Wait for Basic, Conflict

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| T27 | `dual` | Define flip R and common R S := answers R S. Show U ⊆ common R S iff S ⊆ common (flip R) U. | Use S03. The two maps reverse inclusion. | S09 T10 | R07 R08 R13 R14 |
| T28 | `double_extensive` | S is contained in its double common set. | Instantiate T27 with reflexivity. | T27 | R07 R08 R13 R14 |
| T29 | `triple_common` | Three applications of common equal one. | Antitonicity on T28 in one direction, T28 on the flipped relation in the other. | T28 | R07 R08 R13 R14 |
| T30 | `face_polar` | Common sends a nonempty face to a nonempty dual face. | Use T28 and an element of the original face. | T29 | R07 R08 R13 R14 |
| T31 | `poset_maps` | On nonempty face posets construct the two monotone maps to and from the order dual. | Use S05 and T30. | T30 | R07 R08 R13 R14 |
| T32 | `poset_inequalities` | Show id ≤ composite on the primal poset and composite ≤ id on the dualized poset. | T28 twice. Record only the two inequalities at this stage. | T31 | R07 R08 R13 R14 |
| T33 | `mathlib_faces` | For finite vertices build PreAbstractSimplicialComplex with faces the nonempty Finsets whose coercions satisfy Face. | Use S06. Promote to AbstractSimplicialComplex only with feasible singletons. | T32 | R07 R08 R13 R14 |
| T34 | `induced_boundary` | On a finite minimal conflict B, induced faces are exactly the nonempty proper subsets of B in the Mathlib convention. | Use T10, subtype image, nonempty guard. | T33 | R07 R08 R13 R14 |

## Comparison

`lean/Ste/Operational/Comparison.lean` · Extension · Wave 4 · Wait for Dowker

| ID | Proposed declaration or task | Obligation | Proof hint or check | Requires | Reading |
|---|---|---|---|---|---|
| T48 | `nerve_functor` | Choose an order-complex or nerve API for finite posets. Define the maps induced by monotone maps. | Check pinned Mathlib declarations first. Record precise target type. | T34 | R08 R13 R14 R15 |
| T49a | `order_components` | For h : ∀ x, f x ≤ g x construct the corresponding arrows in the target preorder. | Use homOfLE or the pinned equivalent. | T48 | R08 R13 R14 R15 |
| T49b | `order_naturality` | Package the arrows as a natural transformation. | Thinness proves naturality. | T49a | R08 R13 R14 R15 |
| T49 | `comparison_homotopy` | Turn comparable monotone maps into a homotopy of nerve maps. | Find natural transformation of thin categories; if unavailable split into object components, naturality and nerve homotopy. | T49b | R08 R13 R14 R15 |
| T50 | `polar_homotopies` | Apply T49 to both inequalities in T32. | Use nerve functoriality for composites. | T49 | R08 R13 R14 R15 |
| T51 | `opposite_comparison` | Identify order complexes for the dual and original face posets. | Reverse finite chains, and check the inverse. Do not assume a simplicial set equals its opposite. | T50 | R08 R13 R14 R15 |
| T52a | `chain_flag` | Define a flag as a nonempty finite chain of nonempty faces. | Use subset order. | T51 | R08 R13 R14 R15 |
| T52b | `flag_faces` | Subchains correspond to faces in the flag description of subdivision. | Keep only nonempty subchains. | T52a | R08 R13 R14 R15 |
| T52 | `subdivision_bridge` | Identify order complex of a nonempty face poset with barycentric subdivision. | Split into the chain/flag equivalence, face maps and inverse. Verify the empty-complex case separately. | T52b | R08 R13 R14 R15 |
| T53a | `subdivision_target` | Pin down the exact equivalence and coefficient system required from a subdivision theorem. | Record fully qualified library statement and imports, or mark a gap. | T52 | R08 R13 R14 R15 |
| T53b | `subdivision_check` | Check that the theorem applies to these exact complexes. | If absent, stop this branch for decomposition. No assumptions may be inserted. | T53a | R08 R13 R14 R15 |
| T53 | `subdivision_invariance` | Apply the verified invariance theorem to the finite complex. Block if it does not exist. | Use a pinned library result or open smaller proof tasks after API review. This is a dependency audit, not a one-shot proof. | T53b | R08 R13 R14 R15 |
| T54 | `dowker_comparison` | Compose T50–53 only after checking all target types. State the equivalence actually constructed. | Map order-complex claims to L48 only via a proved comparison. Do not infer cohomology from cardinalities. | T53 | R08 R13 R14 R15 |
