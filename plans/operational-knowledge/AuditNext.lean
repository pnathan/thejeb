import Ste.Operational

-- lean/Ste/Operational/Conflict.lean
#check STE.Operational.Conflict
#print axioms STE.Operational.Conflict
#check STE.Operational.conflict_antichain
#print axioms STE.Operational.conflict_antichain
#check STE.Operational.exists_conflict
#print axioms STE.Operational.exists_conflict
#check STE.Operational.face_iff_no_conflict
#print axioms STE.Operational.face_iff_no_conflict
#check STE.Operational.HellyAt
#print axioms STE.Operational.HellyAt
#check STE.Operational.helly_bounds_conflicts
#print axioms STE.Operational.helly_bounds_conflicts
#check STE.Operational.bounded_conflicts_helly
#print axioms STE.Operational.bounded_conflicts_helly
#check STE.Operational.helly_iff_bounded_conflicts
#print axioms STE.Operational.helly_iff_bounded_conflicts
#check STE.Operational.helly_bridge
#print axioms STE.Operational.helly_bridge
#check STE.Operational.boundary_faces
#print axioms STE.Operational.boundary_faces
#check STE.Operational.conflict_empty_iff
#print axioms STE.Operational.conflict_empty_iff
#check STE.Operational.singleton_face_of_conflict
#print axioms STE.Operational.singleton_face_of_conflict

-- lean/Ste/Operational/CrossRatio.lean
#check STE.Operational.Shannon.Law.log_factor
#print axioms STE.Operational.Shannon.Law.log_factor
#check STE.Operational.Shannon.Law.cross_ratio
#print axioms STE.Operational.Shannon.Law.cross_ratio
#check STE.Operational.Shannon.Law.cross_full
#print axioms STE.Operational.Shannon.Law.cross_full
#check STE.Operational.Shannon.Law.componentLeft
#print axioms STE.Operational.Shannon.Law.componentLeft
#check STE.Operational.Shannon.Law.componentRight
#print axioms STE.Operational.Shannon.Law.componentRight
#check STE.Operational.Shannon.Law.cross_sum
#print axioms STE.Operational.Shannon.Law.cross_sum
#check STE.Operational.Shannon.Law.jointMass_of_ne_label
#print axioms STE.Operational.Shannon.Law.jointMass_of_ne_label
#check STE.Operational.Shannon.Law.trim_marginal_left
#print axioms STE.Operational.Shannon.Law.trim_marginal_left
#check STE.Operational.Shannon.Law.trim_marginal_right
#print axioms STE.Operational.Shannon.Law.trim_marginal_right
#check STE.Operational.Shannon.Law.component_total
#print axioms STE.Operational.Shannon.Law.component_total
#check STE.Operational.Shannon.Law.reference_of_class
#print axioms STE.Operational.Shannon.Law.reference_of_class

-- lean/Ste/Operational/Entropy.lean
#check STE.Operational.Shannon.Law.support_nonempty
#print axioms STE.Operational.Shannon.Law.support_nonempty
#check STE.Operational.Shannon.Law.pushMass
#print axioms STE.Operational.Shannon.Law.pushMass
#check STE.Operational.Shannon.Law.sum_push
#print axioms STE.Operational.Shannon.Law.sum_push
#check STE.Operational.Shannon.Law.pushMass_comp
#print axioms STE.Operational.Shannon.Law.pushMass_comp
#check STE.Operational.Shannon.Law.pushMass_nonneg
#print axioms STE.Operational.Shannon.Law.pushMass_nonneg
#check STE.Operational.Shannon.Law.pushMass_pos_iff
#print axioms STE.Operational.Shannon.Law.pushMass_pos_iff
#check STE.Operational.Shannon.Law.blockMass
#print axioms STE.Operational.Shannon.Law.blockMass
#check STE.Operational.Shannon.Law.blockMass_mk
#print axioms STE.Operational.Shannon.Law.blockMass_mk
#check STE.Operational.Shannon.Law.block_pos
#print axioms STE.Operational.Shannon.Law.block_pos
#check STE.Operational.Shannon.Law.mass_total
#print axioms STE.Operational.Shannon.Law.mass_total
#check STE.Operational.Shannon.Law.entropy_mean
#print axioms STE.Operational.Shannon.Law.entropy_mean
#check STE.Operational.Shannon.Law.jointMass
#print axioms STE.Operational.Shannon.Law.jointMass
#check STE.Operational.Shannon.Law.jointMass_nonneg
#print axioms STE.Operational.Shannon.Law.jointMass_nonneg
#check STE.Operational.Shannon.Law.jointMass_pos_iff
#print axioms STE.Operational.Shannon.Law.jointMass_pos_iff
#check STE.Operational.Shannon.Law.leftBlock
#print axioms STE.Operational.Shannon.Law.leftBlock
#check STE.Operational.Shannon.Law.rightBlock
#print axioms STE.Operational.Shannon.Law.rightBlock
#check STE.Operational.Shannon.Law.commonBlock
#print axioms STE.Operational.Shannon.Law.commonBlock
#check STE.Operational.Shannon.Law.joint_hit
#print axioms STE.Operational.Shannon.Law.joint_hit
#check STE.Operational.Shannon.Law.marginal_left
#print axioms STE.Operational.Shannon.Law.marginal_left
#check STE.Operational.Shannon.Law.marginal_right
#print axioms STE.Operational.Shannon.Law.marginal_right
#check STE.Operational.Shannon.Law.component_mass_left
#print axioms STE.Operational.Shannon.Law.component_mass_left
#check STE.Operational.Shannon.Law.component_mass_right
#print axioms STE.Operational.Shannon.Law.component_mass_right
#check STE.Operational.Shannon.Law.logRatio
#print axioms STE.Operational.Shannon.Law.logRatio
#check STE.Operational.Shannon.Law.logRatio_expand
#print axioms STE.Operational.Shannon.Law.logRatio_expand
#check STE.Operational.Shannon.Law.logRatio_mk
#print axioms STE.Operational.Shannon.Law.logRatio_mk
#check STE.Operational.Shannon.Law.conditionalInfo
#print axioms STE.Operational.Shannon.Law.conditionalInfo
#check STE.Operational.Shannon.Law.conditionalInfo_world
#print axioms STE.Operational.Shannon.Law.conditionalInfo_world
#check STE.Operational.Shannon.Law.conditional_entropy_mean
#print axioms STE.Operational.Shannon.Law.conditional_entropy_mean
#check STE.Operational.Shannon.Law.entropy_slack
#print axioms STE.Operational.Shannon.Law.entropy_slack
#check STE.Operational.Shannon.Law.entropy_detour
#print axioms STE.Operational.Shannon.Law.entropy_detour
#check STE.Operational.Shannon.Law.reference
#print axioms STE.Operational.Shannon.Law.reference
#check STE.Operational.Shannon.Law.reference_nonneg
#print axioms STE.Operational.Shannon.Law.reference_nonneg
#check STE.Operational.Shannon.Law.reference_pos
#print axioms STE.Operational.Shannon.Law.reference_pos
#check STE.Operational.Shannon.Law.reference_row
#print axioms STE.Operational.Shannon.Law.reference_row
#check STE.Operational.Shannon.Law.reference_total
#print axioms STE.Operational.Shannon.Law.reference_total

-- lean/Ste/Operational/EntropyEquality.lean
#check STE.Operational.Shannon.Law.loss
#print axioms STE.Operational.Shannon.Law.loss
#check STE.Operational.Shannon.Law.loss_at_zero
#print axioms STE.Operational.Shannon.Law.loss_at_zero
#check STE.Operational.Shannon.Law.loss_of_ne_zero
#print axioms STE.Operational.Shannon.Law.loss_of_ne_zero
#check STE.Operational.Shannon.Law.log_strict
#print axioms STE.Operational.Shannon.Law.log_strict
#check STE.Operational.Shannon.Law.loss_nonneg
#print axioms STE.Operational.Shannon.Law.loss_nonneg
#check STE.Operational.Shannon.Law.loss_zero
#print axioms STE.Operational.Shannon.Law.loss_zero
#check STE.Operational.Shannon.Law.dominated
#print axioms STE.Operational.Shannon.Law.dominated
#check STE.Operational.Shannon.Law.reference_hit
#print axioms STE.Operational.Shannon.Law.reference_hit
#check STE.Operational.Shannon.Law.logRatio_joint
#print axioms STE.Operational.Shannon.Law.logRatio_joint
#check STE.Operational.Shannon.Law.info_pairs
#print axioms STE.Operational.Shannon.Law.info_pairs
#check STE.Operational.Shannon.Law.info_loss
#print axioms STE.Operational.Shannon.Law.info_loss
#check STE.Operational.Shannon.Law.info_nonneg
#print axioms STE.Operational.Shannon.Law.info_nonneg
#check STE.Operational.Shannon.Law.entropy_lattice_inequality
#print axioms STE.Operational.Shannon.Law.entropy_lattice_inequality
#check STE.Operational.Shannon.Law.info_zero
#print axioms STE.Operational.Shannon.Law.info_zero
#check STE.Operational.Shannon.Law.zero_full
#print axioms STE.Operational.Shannon.Law.zero_full
#check STE.Operational.Shannon.Law.zero_logRatio
#print axioms STE.Operational.Shannon.Law.zero_logRatio

-- lean/Ste/Operational/InformationExamples.lean
#check STE.Operational.InformationExamples.World
#print axioms STE.Operational.InformationExamples.World
#check STE.Operational.InformationExamples.zero
#print axioms STE.Operational.InformationExamples.zero
#check STE.Operational.InformationExamples.one
#print axioms STE.Operational.InformationExamples.one
#check STE.Operational.InformationExamples.two
#print axioms STE.Operational.InformationExamples.two
#check STE.Operational.InformationExamples.three
#print axioms STE.Operational.InformationExamples.three
#check STE.Operational.InformationExamples.diagonal
#print axioms STE.Operational.InformationExamples.diagonal
#check STE.Operational.InformationExamples.path
#print axioms STE.Operational.InformationExamples.path
#check STE.Operational.InformationExamples.square
#print axioms STE.Operational.InformationExamples.square
#check STE.Operational.InformationExamples.left
#print axioms STE.Operational.InformationExamples.left
#check STE.Operational.InformationExamples.right
#print axioms STE.Operational.InformationExamples.right
#check STE.Operational.InformationExamples.P
#print axioms STE.Operational.InformationExamples.P
#check STE.Operational.InformationExamples.Q
#print axioms STE.Operational.InformationExamples.Q
#check STE.Operational.InformationExamples.disjoint_scopes
#print axioms STE.Operational.InformationExamples.disjoint_scopes
#check STE.Operational.InformationExamples.overlap_top
#print axioms STE.Operational.InformationExamples.overlap_top
#check STE.Operational.InformationExamples.joint_bot
#print axioms STE.Operational.InformationExamples.joint_bot
#check STE.Operational.InformationExamples.projLeft
#print axioms STE.Operational.InformationExamples.projLeft
#check STE.Operational.InformationExamples.projRight
#print axioms STE.Operational.InformationExamples.projRight
#check STE.Operational.InformationExamples.P_ker
#print axioms STE.Operational.InformationExamples.P_ker
#check STE.Operational.InformationExamples.Q_ker
#print axioms STE.Operational.InformationExamples.Q_ker
#check STE.Operational.InformationExamples.count_P
#print axioms STE.Operational.InformationExamples.count_P
#check STE.Operational.InformationExamples.count_Q
#print axioms STE.Operational.InformationExamples.count_Q
#check STE.Operational.InformationExamples.zero_ne_one
#print axioms STE.Operational.InformationExamples.zero_ne_one
#check STE.Operational.InformationExamples.zero_ne_two
#print axioms STE.Operational.InformationExamples.zero_ne_two
#check STE.Operational.InformationExamples.zero_ne_three
#print axioms STE.Operational.InformationExamples.zero_ne_three
#check STE.Operational.InformationExamples.one_ne_two
#print axioms STE.Operational.InformationExamples.one_ne_two
#check STE.Operational.InformationExamples.diagonal_card
#print axioms STE.Operational.InformationExamples.diagonal_card
#check STE.Operational.InformationExamples.path_card
#print axioms STE.Operational.InformationExamples.path_card
#check STE.Operational.InformationExamples.square_card
#print axioms STE.Operational.InformationExamples.square_card
#check STE.Operational.InformationExamples.diagonal_onto
#print axioms STE.Operational.InformationExamples.diagonal_onto
#check STE.Operational.InformationExamples.path_onto
#print axioms STE.Operational.InformationExamples.path_onto
#check STE.Operational.InformationExamples.square_onto
#print axioms STE.Operational.InformationExamples.square_onto
#check STE.Operational.InformationExamples.diagonal_common
#print axioms STE.Operational.InformationExamples.diagonal_common
#check STE.Operational.InformationExamples.path_common
#print axioms STE.Operational.InformationExamples.path_common
#check STE.Operational.InformationExamples.square_common
#print axioms STE.Operational.InformationExamples.square_common
#check STE.Operational.InformationExamples.diagonal_counts
#print axioms STE.Operational.InformationExamples.diagonal_counts
#check STE.Operational.InformationExamples.path_counts
#print axioms STE.Operational.InformationExamples.path_counts
#check STE.Operational.InformationExamples.square_counts
#print axioms STE.Operational.InformationExamples.square_counts
#check STE.Operational.InformationExamples.diagonal_H1
#print axioms STE.Operational.InformationExamples.diagonal_H1
#check STE.Operational.InformationExamples.path_H1
#print axioms STE.Operational.InformationExamples.path_H1
#check STE.Operational.InformationExamples.square_H1
#print axioms STE.Operational.InformationExamples.square_H1
#check STE.Operational.InformationExamples.diagonal_failure
#print axioms STE.Operational.InformationExamples.diagonal_failure
#check STE.Operational.InformationExamples.path_failure
#print axioms STE.Operational.InformationExamples.path_failure
#check STE.Operational.InformationExamples.square_success
#print axioms STE.Operational.InformationExamples.square_success
#check STE.Operational.InformationExamples.sq0
#print axioms STE.Operational.InformationExamples.sq0
#check STE.Operational.InformationExamples.sq1
#print axioms STE.Operational.InformationExamples.sq1
#check STE.Operational.InformationExamples.sq2
#print axioms STE.Operational.InformationExamples.sq2
#check STE.Operational.InformationExamples.sq3
#print axioms STE.Operational.InformationExamples.sq3
#check STE.Operational.InformationExamples.edge
#print axioms STE.Operational.InformationExamples.edge
#check STE.Operational.InformationExamples.alternating
#print axioms STE.Operational.InformationExamples.alternating
#check STE.Operational.InformationExamples.square_invariant
#print axioms STE.Operational.InformationExamples.square_invariant
#check STE.Operational.InformationExamples.indicator
#print axioms STE.Operational.InformationExamples.indicator
#check STE.Operational.InformationExamples.edge_ne_three
#print axioms STE.Operational.InformationExamples.edge_ne_three
#check STE.Operational.InformationExamples.indicator_alternating
#print axioms STE.Operational.InformationExamples.indicator_alternating
#check STE.Operational.InformationExamples.square_class
#print axioms STE.Operational.InformationExamples.square_class
#check STE.Operational.InformationExamples.duplicated
#print axioms STE.Operational.InformationExamples.duplicated
#check STE.Operational.InformationExamples.duplicateQuotient
#print axioms STE.Operational.InformationExamples.duplicateQuotient
#check STE.Operational.InformationExamples.duplicate_inf
#print axioms STE.Operational.InformationExamples.duplicate_inf
#check STE.Operational.InformationExamples.duplicate_sup
#print axioms STE.Operational.InformationExamples.duplicate_sup
#check STE.Operational.InformationExamples.duplicate_rank
#print axioms STE.Operational.InformationExamples.duplicate_rank

-- lean/Ste/Operational/InformationFunctor.lean
#check STE.Operational.InformationPullback.Index
#print axioms STE.Operational.InformationPullback.Index
#check STE.Operational.InformationPullback.space
#print axioms STE.Operational.InformationPullback.space
#check STE.Operational.InformationPullback.transition
#print axioms STE.Operational.InformationPullback.transition
#check STE.Operational.InformationPullback.transition_id
#print axioms STE.Operational.InformationPullback.transition_id
#check STE.Operational.InformationPullback.transition_comp
#print axioms STE.Operational.InformationPullback.transition_comp
#check STE.Operational.InformationPullback.index_functor
#print axioms STE.Operational.InformationPullback.index_functor

-- lean/Ste/Operational/InformationPullback.lean
#check STE.Operational.InformationPullback.pull_vertices
#print axioms STE.Operational.InformationPullback.pull_vertices
#check STE.Operational.InformationPullback.pull_edges
#print axioms STE.Operational.InformationPullback.pull_edges
#check STE.Operational.InformationPullback.pull_d
#print axioms STE.Operational.InformationPullback.pull_d
#check STE.Operational.InformationPullback.pull_H0
#print axioms STE.Operational.InformationPullback.pull_H0
#check STE.Operational.InformationPullback.pull_H0_common
#print axioms STE.Operational.InformationPullback.pull_H0_common
#check STE.Operational.InformationPullback.pull_range
#print axioms STE.Operational.InformationPullback.pull_range
#check STE.Operational.InformationPullback.pull_H1
#print axioms STE.Operational.InformationPullback.pull_H1
#check STE.Operational.InformationPullback.pull_H1_apply
#print axioms STE.Operational.InformationPullback.pull_H1_apply
#check STE.Operational.InformationPullback.pull_id
#print axioms STE.Operational.InformationPullback.pull_id
#check STE.Operational.InformationPullback.pull_comp
#print axioms STE.Operational.InformationPullback.pull_comp
#check STE.Operational.InformationPullback.scope_pull_H1
#print axioms STE.Operational.InformationPullback.scope_pull_H1
#check STE.Operational.InformationPullback.noise_pull_H1
#print axioms STE.Operational.InformationPullback.noise_pull_H1
#check STE.Operational.InformationPullback.noise_pull_id
#print axioms STE.Operational.InformationPullback.noise_pull_id
#check STE.Operational.InformationPullback.noise_pull_comp
#print axioms STE.Operational.InformationPullback.noise_pull_comp
#check STE.Operational.InformationPullback.scope_pull_id
#print axioms STE.Operational.InformationPullback.scope_pull_id
#check STE.Operational.InformationPullback.scope_pull_comp
#print axioms STE.Operational.InformationPullback.scope_pull_comp
#check STE.Operational.InformationPullback.noise_scope_square
#print axioms STE.Operational.InformationPullback.noise_scope_square

-- lean/Ste/Operational/LeastInformation.lean
#check STE.Operational.Compat
#print axioms STE.Operational.Compat
#check STE.Operational.compatible
#print axioms STE.Operational.compatible
#check STE.Operational.sufficient_rel_compat
#print axioms STE.Operational.sufficient_rel_compat
#check STE.Operational.pair_partition
#print axioms STE.Operational.pair_partition
#check STE.Operational.pair_partition_rel
#print axioms STE.Operational.pair_partition_rel
#check STE.Operational.pair_partition_same
#print axioms STE.Operational.pair_partition_same
#check STE.Operational.pair_cell
#print axioms STE.Operational.pair_cell
#check STE.Operational.pair_sufficient
#print axioms STE.Operational.pair_sufficient
#check STE.Operational.greatest_forces_compat
#print axioms STE.Operational.greatest_forces_compat
#check STE.Operational.star_trans
#print axioms STE.Operational.star_trans
#check STE.Operational.greatest_iff_stars
#print axioms STE.Operational.greatest_iff_stars
#check STE.Operational.query_greatest
#print axioms STE.Operational.query_greatest
#check STE.Operational.triangle_counterexample
#print axioms STE.Operational.triangle_counterexample

-- lean/Ste/Operational/Literature/R02/Conditioning.lean
#check STE.Operational.Shannon.Law.Fiber
#print axioms STE.Operational.Shannon.Law.Fiber
#check STE.Operational.Shannon.Law.fiberLaw
#print axioms STE.Operational.Shannon.Law.fiberLaw
#check STE.Operational.Shannon.Law.fiberObserver
#print axioms STE.Operational.Shannon.Law.fiberObserver
#check STE.Operational.Shannon.Law.fiberClass
#print axioms STE.Operational.Shannon.Law.fiberClass
#check STE.Operational.Shannon.Law.fiberClass_injective
#print axioms STE.Operational.Shannon.Law.fiberClass_injective
#check STE.Operational.Shannon.Law.fiberClass_image
#print axioms STE.Operational.Shannon.Law.fiberClass_image
#check STE.Operational.Shannon.Law.fiberMass
#print axioms STE.Operational.Shannon.Law.fiberMass
#check STE.Operational.Shannon.Law.conditionalMean
#print axioms STE.Operational.Shannon.Law.conditionalMean
#check STE.Operational.Shannon.Law.fiberExpect
#print axioms STE.Operational.Shannon.Law.fiberExpect
#check STE.Operational.Shannon.Law.conditionalMean_eq_cond
#print axioms STE.Operational.Shannon.Law.conditionalMean_eq_cond
#check STE.Operational.Shannon.Law.conditionalLog
#print axioms STE.Operational.Shannon.Law.conditionalLog
#check STE.Operational.Shannon.Law.conditional_chain_rule
#print axioms STE.Operational.Shannon.Law.conditional_chain_rule
#check STE.Operational.Shannon.Law.degreeOne
#print axioms STE.Operational.Shannon.Law.degreeOne
#check STE.Operational.Shannon.Law.conditioningIdentity
#print axioms STE.Operational.Shannon.Law.conditioningIdentity
#check STE.Operational.Shannon.Law.mutualInformation
#print axioms STE.Operational.Shannon.Law.mutualInformation
#check STE.Operational.Shannon.Law.informationDrop
#print axioms STE.Operational.Shannon.Law.informationDrop

-- lean/Ste/Operational/Literature/R02/Cube.lean
#check STE.Operational.Shannon.Fig1.World
#print axioms STE.Operational.Shannon.Fig1.World
#check STE.Operational.Shannon.Fig1.reading
#print axioms STE.Operational.Shannon.Fig1.reading
#check STE.Operational.Shannon.Fig1.reading_iff
#print axioms STE.Operational.Shannon.Fig1.reading_iff
#check STE.Operational.Shannon.Fig1.reading_order
#print axioms STE.Operational.Shannon.Fig1.reading_order
#check STE.Operational.Shannon.Fig1.reading_injective
#print axioms STE.Operational.Shannon.Fig1.reading_injective
#check STE.Operational.Shannon.Fig1.reading_union
#print axioms STE.Operational.Shannon.Fig1.reading_union
#check STE.Operational.Shannon.Fig1.reading_inter
#print axioms STE.Operational.Shannon.Fig1.reading_inter
#check STE.Operational.Shannon.Fig1.eight_distinct
#print axioms STE.Operational.Shannon.Fig1.eight_distinct

-- lean/Ste/Operational/Literature/R02/Entropy.lean
#check STE.Operational.Shannon.Law
#print axioms STE.Operational.Shannon.Law
#check STE.Operational.Shannon.Law.block
#print axioms STE.Operational.Shannon.Law.block
#check STE.Operational.Shannon.Law.mass
#print axioms STE.Operational.Shannon.Law.mass
#check STE.Operational.Shannon.Law.mem_block
#print axioms STE.Operational.Shannon.Law.mem_block
#check STE.Operational.Shannon.Law.mass_pos
#print axioms STE.Operational.Shannon.Law.mass_pos
#check STE.Operational.Shannon.Law.mass_const
#print axioms STE.Operational.Shannon.Law.mass_const
#check STE.Operational.Shannon.Law.mass_mono
#print axioms STE.Operational.Shannon.Law.mass_mono
#check STE.Operational.Shannon.Law.mass_strict
#print axioms STE.Operational.Shannon.Law.mass_strict
#check STE.Operational.Shannon.Law.H
#print axioms STE.Operational.Shannon.Law.H
#check STE.Operational.Shannon.Law.cond
#print axioms STE.Operational.Shannon.Law.cond
#check STE.Operational.Shannon.Law.chain_rule
#print axioms STE.Operational.Shannon.Law.chain_rule
#check STE.Operational.Shannon.Law.H_top
#print axioms STE.Operational.Shannon.Law.H_top
#check STE.Operational.Shannon.Law.H_antitone
#print axioms STE.Operational.Shannon.Law.H_antitone
#check STE.Operational.Shannon.Law.H_strict
#print axioms STE.Operational.Shannon.Law.H_strict
#check STE.Operational.Shannon.Law.H_nonneg
#print axioms STE.Operational.Shannon.Law.H_nonneg
#check STE.Operational.Shannon.Law.cond_nonneg
#print axioms STE.Operational.Shannon.Law.cond_nonneg
#check STE.Operational.Shannon.Law.cond_zero_iff
#print axioms STE.Operational.Shannon.Law.cond_zero_iff
#check STE.Operational.Shannon.Law.recovery_iff
#print axioms STE.Operational.Shannon.Law.recovery_iff
#check STE.Operational.Shannon.Law.integrate_mass
#print axioms STE.Operational.Shannon.Law.integrate_mass
#check STE.Operational.Shannon.Law.joint_normalized
#print axioms STE.Operational.Shannon.Law.joint_normalized
#check STE.Operational.Shannon.Law.row_le
#print axioms STE.Operational.Shannon.Law.row_le
#check STE.Operational.Shannon.Law.ratio
#print axioms STE.Operational.Shannon.Law.ratio
#check STE.Operational.Shannon.Law.ratio_pos
#print axioms STE.Operational.Shannon.Law.ratio_pos
#check STE.Operational.Shannon.Law.ratio_mean_le
#print axioms STE.Operational.Shannon.Law.ratio_mean_le
#check STE.Operational.Shannon.Law.log_ratio_mean
#print axioms STE.Operational.Shannon.Law.log_ratio_mean
#check STE.Operational.Shannon.Law.submodular
#print axioms STE.Operational.Shannon.Law.submodular
#check STE.Operational.Shannon.Law.equality_iff
#print axioms STE.Operational.Shannon.Law.equality_iff

-- lean/Ste/Operational/Literature/R02/Lattice.lean
#check STE.Operational.Shannon.quotient_kernel
#print axioms STE.Operational.Shannon.quotient_kernel
#check STE.Operational.Shannon.relative_complement
#print axioms STE.Operational.Shannon.relative_complement
#check STE.Operational.Shannon.Fig2.complements_nonunique
#print axioms STE.Operational.Shannon.Fig2.complements_nonunique
#check STE.Operational.Shannon.nonmodular_example
#print axioms STE.Operational.Shannon.nonmodular_example

-- lean/Ste/Operational/Literature/R02/Metric.lean
#check STE.Operational.Shannon.Law.rho
#print axioms STE.Operational.Shannon.Law.rho
#check STE.Operational.Shannon.Law.rho_eq
#print axioms STE.Operational.Shannon.Law.rho_eq
#check STE.Operational.Shannon.Law.rho_nonneg
#print axioms STE.Operational.Shannon.Law.rho_nonneg
#check STE.Operational.Shannon.Law.rho_comm
#print axioms STE.Operational.Shannon.Law.rho_comm
#check STE.Operational.Shannon.Law.rho_zero
#print axioms STE.Operational.Shannon.Law.rho_zero
#check STE.Operational.Shannon.Law.rho_triangle
#print axioms STE.Operational.Shannon.Law.rho_triangle
#check STE.Operational.Shannon.Law.rho_reversible
#print axioms STE.Operational.Shannon.Law.rho_reversible
#check STE.Operational.Shannon.Law.translation_invariant
#print axioms STE.Operational.Shannon.Law.translation_invariant
#check STE.Operational.Shannon.Law.rho_common_detour
#print axioms STE.Operational.Shannon.Law.rho_common_detour
#check STE.Operational.Shannon.Law.Element
#print axioms STE.Operational.Shannon.Law.Element
#check STE.Operational.Shannon.Law.cauchy_iff
#print axioms STE.Operational.Shannon.Law.cauchy_iff
#check STE.Operational.Shannon.Law.completion_surjective
#print axioms STE.Operational.Shannon.Law.completion_surjective
#check STE.Operational.Shannon.Law.cauchy_stabilizes
#print axioms STE.Operational.Shannon.Law.cauchy_stabilizes


-- lean/Ste/Operational/Literature/R02/Time.lean
#check STE.Operational.Shannon.bounded_information
#print axioms STE.Operational.Shannon.bounded_information
#check STE.Operational.Shannon.finite_rate_zero
#print axioms STE.Operational.Shannon.finite_rate_zero
#check STE.Operational.Shannon.prefixPartition
#print axioms STE.Operational.Shannon.prefixPartition
#check STE.Operational.Shannon.prefix_rate_zero
#print axioms STE.Operational.Shannon.prefix_rate_zero
#check STE.Operational.Shannon.fairBit
#print axioms STE.Operational.Shannon.fairBit
#check STE.Operational.Shannon.repeated
#print axioms STE.Operational.Shannon.repeated
#check STE.Operational.Shannon.silent
#print axioms STE.Operational.Shannon.silent
#check STE.Operational.Shannon.rate_does_not_separate
#print axioms STE.Operational.Shannon.rate_does_not_separate
#check STE.Operational.Shannon.fair_bit_example
#print axioms STE.Operational.Shannon.fair_bit_example
#check STE.Operational.Shannon.Deadline.Stream
#print axioms STE.Operational.Shannon.Deadline.Stream
#check STE.Operational.Shannon.Deadline.past
#print axioms STE.Operational.Shannon.Deadline.past
#check STE.Operational.Shannon.Deadline.Filtration
#print axioms STE.Operational.Shannon.Deadline.Filtration
#check STE.Operational.Shannon.Deadline.history
#print axioms STE.Operational.Shannon.Deadline.history
#check STE.Operational.Shannon.Deadline.deadline_order
#print axioms STE.Operational.Shannon.Deadline.deadline_order
#check STE.Operational.Shannon.Deadline.joint_history
#print axioms STE.Operational.Shannon.Deadline.joint_history
#check STE.Operational.Shannon.Deadline.realize
#print axioms STE.Operational.Shannon.Deadline.realize
#check STE.Operational.Shannon.Deadline.history_realize
#print axioms STE.Operational.Shannon.Deadline.history_realize
#check STE.Operational.Shannon.Deadline.delayFree
#print axioms STE.Operational.Shannon.Deadline.delayFree
#check STE.Operational.Shannon.Deadline.invariant
#print axioms STE.Operational.Shannon.Deadline.invariant
#check STE.Operational.Shannon.Deadline.delay
#print axioms STE.Operational.Shannon.Deadline.delay
#check STE.Operational.Shannon.Deadline.delay_not_in_group
#print axioms STE.Operational.Shannon.Deadline.delay_not_in_group

-- lean/Ste/Operational/Literature/R02/Weighted.lean
#check STE.Operational.Shannon.Law.realD
#print axioms STE.Operational.Shannon.Law.realD
#check STE.Operational.Shannon.Law.RealH1
#print axioms STE.Operational.Shannon.Law.RealH1
#check STE.Operational.Shannon.Law.logJoint
#print axioms STE.Operational.Shannon.Law.logJoint
#check STE.Operational.Shannon.Law.logClass
#print axioms STE.Operational.Shannon.Law.logClass
#check STE.Operational.Shannon.Law.class_zero_iff
#print axioms STE.Operational.Shannon.Law.class_zero_iff
#check STE.Operational.Shannon.Law.add_log_ratio
#print axioms STE.Operational.Shannon.Law.add_log_ratio
#check STE.Operational.Shannon.Law.class_of_ratio
#print axioms STE.Operational.Shannon.Law.class_of_ratio
#check STE.Operational.Shannon.Law.row_exact
#print axioms STE.Operational.Shannon.Law.row_exact
#check STE.Operational.Shannon.Law.full_of_ratio
#print axioms STE.Operational.Shannon.Law.full_of_ratio
#check STE.Operational.Shannon.Law.tilt_left
#print axioms STE.Operational.Shannon.Law.tilt_left
#check STE.Operational.Shannon.Law.tilt_right
#print axioms STE.Operational.Shannon.Law.tilt_right
#check STE.Operational.Shannon.Law.tilt_log
#print axioms STE.Operational.Shannon.Law.tilt_log
#check STE.Operational.Shannon.Law.equality_of_full_class
#print axioms STE.Operational.Shannon.Law.equality_of_full_class
#check STE.Operational.Shannon.Law.information_bridge
#print axioms STE.Operational.Shannon.Law.information_bridge
#check STE.Operational.Shannon.Law.STE_entropy_bridge
#print axioms STE.Operational.Shannon.Law.STE_entropy_bridge

-- lean/Ste/Operational/Noise.lean
#check STE.Operational.Noise.failures
#print axioms STE.Operational.Noise.failures
#check STE.Operational.Noise.cost
#print axioms STE.Operational.Noise.cost
#check STE.Operational.Noise.feasible
#print axioms STE.Operational.Noise.feasible
#check STE.Operational.Noise.deletion_forward
#print axioms STE.Operational.Noise.deletion_forward
#check STE.Operational.Noise.deletion_reverse
#print axioms STE.Operational.Noise.deletion_reverse
#check STE.Operational.Noise.deletion_iff
#print axioms STE.Operational.Noise.deletion_iff
#check STE.Operational.Noise.noise_mono
#print axioms STE.Operational.Noise.noise_mono
#check STE.Operational.Noise.robust_antitone
#print axioms STE.Operational.Noise.robust_antitone
#check STE.Operational.Noise.window
#print axioms STE.Operational.Noise.window
#check STE.Operational.Noise.action_breakdown
#print axioms STE.Operational.Noise.action_breakdown
#check STE.Operational.Noise.query_window
#print axioms STE.Operational.Noise.query_window
#check STE.Operational.Noise.sample
#print axioms STE.Operational.Noise.sample
#check STE.Operational.Noise.example_windows
#print axioms STE.Operational.Noise.example_windows

-- lean/Ste/Operational/NoiseExample.lean
#check STE.Operational.NoiseExample.evidence
#print axioms STE.Operational.NoiseExample.evidence
#check STE.Operational.NoiseExample.cost_evidence
#print axioms STE.Operational.NoiseExample.cost_evidence
#check STE.Operational.NoiseExample.world_cases
#print axioms STE.Operational.NoiseExample.world_cases
#check STE.Operational.NoiseExample.one_ne_three
#print axioms STE.Operational.NoiseExample.one_ne_three
#check STE.Operational.NoiseExample.two_ne_three
#print axioms STE.Operational.NoiseExample.two_ne_three
#check STE.Operational.NoiseExample.one_predicate
#print axioms STE.Operational.NoiseExample.one_predicate
#check STE.Operational.NoiseExample.inclusion
#print axioms STE.Operational.NoiseExample.inclusion
#check STE.Operational.NoiseExample.noiseMap
#print axioms STE.Operational.NoiseExample.noiseMap
#check STE.Operational.NoiseExample.indicatorAt
#print axioms STE.Operational.NoiseExample.indicatorAt
#check STE.Operational.NoiseExample.indicatorAt_nonzero
#print axioms STE.Operational.NoiseExample.indicatorAt_nonzero
#check STE.Operational.NoiseExample.noiseIndicator
#print axioms STE.Operational.NoiseExample.noiseIndicator
#check STE.Operational.NoiseExample.noise_indicator_nonzero
#print axioms STE.Operational.NoiseExample.noise_indicator_nonzero
#check STE.Operational.NoiseExample.noise_indicator_dies
#print axioms STE.Operational.NoiseExample.noise_indicator_dies
#check STE.Operational.NoiseExample.noise_class_dies
#print axioms STE.Operational.NoiseExample.noise_class_dies
#check STE.Operational.NoiseExample.stable_query
#print axioms STE.Operational.NoiseExample.stable_query

-- lean/Ste/Operational/ObservationMaps.lean
#check STE.Operational.ObservationMaps.ObserverMap
#print axioms STE.Operational.ObservationMaps.ObserverMap
#check STE.Operational.ObservationMaps.ObserverMap.id
#print axioms STE.Operational.ObservationMaps.ObserverMap.id
#check STE.Operational.ObservationMaps.ObserverMap.comp
#print axioms STE.Operational.ObservationMaps.ObserverMap.comp
#check STE.Operational.ObservationMaps.ObserverMap.mapVertices
#print axioms STE.Operational.ObservationMaps.ObserverMap.mapVertices
#check STE.Operational.ObservationMaps.ObserverMap.mapEdges
#print axioms STE.Operational.ObservationMaps.ObserverMap.mapEdges
#check STE.Operational.ObservationMaps.ObserverMap.map_src
#print axioms STE.Operational.ObservationMaps.ObserverMap.map_src
#check STE.Operational.ObservationMaps.ObserverMap.map_dst
#print axioms STE.Operational.ObservationMaps.ObserverMap.map_dst
#check STE.Operational.ObservationMaps.ObserverMap.mapLabels
#print axioms STE.Operational.ObservationMaps.ObserverMap.mapLabels
#check STE.Operational.ObservationMaps.ObserverMap.map_label
#print axioms STE.Operational.ObservationMaps.ObserverMap.map_label
#check STE.Operational.ObservationMaps.ObserverMap.maps_id_vertices
#print axioms STE.Operational.ObservationMaps.ObserverMap.maps_id_vertices
#check STE.Operational.ObservationMaps.ObserverMap.maps_id_edges
#print axioms STE.Operational.ObservationMaps.ObserverMap.maps_id_edges
#check STE.Operational.ObservationMaps.ObserverMap.maps_id_labels
#print axioms STE.Operational.ObservationMaps.ObserverMap.maps_id_labels
#check STE.Operational.ObservationMaps.ObserverMap.maps_comp_vertices
#print axioms STE.Operational.ObservationMaps.ObserverMap.maps_comp_vertices
#check STE.Operational.ObservationMaps.ObserverMap.maps_comp_edges
#print axioms STE.Operational.ObservationMaps.ObserverMap.maps_comp_edges
#check STE.Operational.ObservationMaps.ObserverMap.maps_comp_labels
#print axioms STE.Operational.ObservationMaps.ObserverMap.maps_comp_labels
#check STE.Operational.ObservationMaps.ObserverMap.restrict_scopes
#print axioms STE.Operational.ObservationMaps.ObserverMap.restrict_scopes
#check STE.Operational.ObservationMaps.ObserverMap.include_worlds
#print axioms STE.Operational.ObservationMaps.ObserverMap.include_worlds
#check STE.Operational.ObservationMaps.ObserverMap.restrict_left
#print axioms STE.Operational.ObservationMaps.ObserverMap.restrict_left
#check STE.Operational.ObservationMaps.ObserverMap.restrict_right
#print axioms STE.Operational.ObservationMaps.ObserverMap.restrict_right
#check STE.Operational.ObservationMaps.ObserverMap.observation_square_vertices
#print axioms STE.Operational.ObservationMaps.ObserverMap.observation_square_vertices
#check STE.Operational.ObservationMaps.ObserverMap.observation_square_edges
#print axioms STE.Operational.ObservationMaps.ObserverMap.observation_square_edges

-- lean/Ste/Operational/Obstruction.lean
#check STE.Operational.vertex_space
#print axioms STE.Operational.vertex_space
#check STE.Operational.kernel_zero
#print axioms STE.Operational.kernel_zero
#check STE.Operational.kernel_one
#print axioms STE.Operational.kernel_one
#check STE.Operational.mass_cochains
#print axioms STE.Operational.mass_cochains
#check STE.Operational.mass_diff
#print axioms STE.Operational.mass_diff
#check STE.Operational.dK
#print axioms STE.Operational.dK
#check STE.Operational.Lift
#print axioms STE.Operational.Lift
#check STE.Operational.lift_exists
#print axioms STE.Operational.lift_exists
#check STE.Operational.representative
#print axioms STE.Operational.representative
#check STE.Operational.lift_difference
#print axioms STE.Operational.lift_difference
#check STE.Operational.independent_mod_range
#print axioms STE.Operational.independent_mod_range
#check STE.Operational.obstruction_group
#print axioms STE.Operational.obstruction_group
#check STE.Operational.obstruction
#print axioms STE.Operational.obstruction
#check STE.Operational.independent
#print axioms STE.Operational.independent
#check STE.Operational.vanishes_iff_range
#print axioms STE.Operational.vanishes_iff_range
#check STE.Operational.correct_lift
#print axioms STE.Operational.correct_lift
#check STE.Operational.correct_agrees
#print axioms STE.Operational.correct_agrees
#check STE.Operational.flat_to_common
#print axioms STE.Operational.flat_to_common
#check STE.Operational.common_lift
#print axioms STE.Operational.common_lift
#check STE.Operational.common_to_flat
#print axioms STE.Operational.common_to_flat
#check STE.Operational.obstruction_iff
#print axioms STE.Operational.obstruction_iff
#check STE.Operational.graph_independence
#print axioms STE.Operational.graph_independence

-- lean/Ste/Operational/Policies.lean
#check STE.Operational.cell
#print axioms STE.Operational.cell
#check STE.Operational.Sufficient
#print axioms STE.Operational.Sufficient
#check STE.Operational.cell_refines
#print axioms STE.Operational.cell_refines
#check STE.Operational.sufficient_refine
#print axioms STE.Operational.sufficient_refine
#check STE.Operational.policy_implies_sufficient
#print axioms STE.Operational.policy_implies_sufficient
#check STE.Operational.sufficient_implies_policy
#print axioms STE.Operational.sufficient_implies_policy
#check STE.Operational.sufficient_iff_policy
#print axioms STE.Operational.sufficient_iff_policy
#check STE.Operational.query_sufficient
#print axioms STE.Operational.query_sufficient
#check STE.Operational.descend_surjection
#print axioms STE.Operational.descend_surjection
#check STE.Operational.scope_sufficient
#print axioms STE.Operational.scope_sufficient

-- lean/Ste/Operational/Synthesis.lean
#check STE.Operational.Shannon.Law.log_class
#print axioms STE.Operational.Shannon.Law.log_class
#check STE.Operational.Shannon.Law.conditional_info_bridge
#print axioms STE.Operational.Shannon.Law.conditional_info_bridge
#check STE.Operational.Shannon.Law.scope_information_drop
#print axioms STE.Operational.Shannon.Law.scope_information_drop
#check STE.Operational.Shannon.Law.scope_conditional_glue
#print axioms STE.Operational.Shannon.Law.scope_conditional_glue
#check STE.Operational.Shannon.Law.scope_summary
#print axioms STE.Operational.Shannon.Law.scope_summary
#check STE.Operational.Shannon.Law.fiber_entropy_sum
#print axioms STE.Operational.Shannon.Law.fiber_entropy_sum
#check STE.Operational.Shannon.Law.fiber_entropy_const
#print axioms STE.Operational.Shannon.Law.fiber_entropy_const
#check STE.Operational.Shannon.Law.fiberEntropy
#print axioms STE.Operational.Shannon.Law.fiberEntropy
#check STE.Operational.Shannon.Law.conditional_by_blocks
#print axioms STE.Operational.Shannon.Law.conditional_by_blocks
#check STE.Operational.Shannon.Law.info_drop
#print axioms STE.Operational.Shannon.Law.info_drop
#check STE.Operational.Shannon.Law.scope_info_bridge
#print axioms STE.Operational.Shannon.Law.scope_info_bridge

-- lean/Ste/Operational/WeightedExamples.lean
#check STE.Operational.InformationExamples.mass_point
#print axioms STE.Operational.InformationExamples.mass_point
#check STE.Operational.InformationExamples.squareEquiv
#print axioms STE.Operational.InformationExamples.squareEquiv
#check STE.Operational.InformationExamples.square_law
#print axioms STE.Operational.InformationExamples.square_law
#check STE.Operational.InformationExamples.uniform
#print axioms STE.Operational.InformationExamples.uniform
#check STE.Operational.InformationExamples.biased
#print axioms STE.Operational.InformationExamples.biased
#check STE.Operational.InformationExamples.uniform_square
#print axioms STE.Operational.InformationExamples.uniform_square
#check STE.Operational.InformationExamples.biased_square
#print axioms STE.Operational.InformationExamples.biased_square
#check STE.Operational.InformationExamples.positive_gap
#print axioms STE.Operational.InformationExamples.positive_gap
#check STE.Operational.InformationExamples.path_gap
#print axioms STE.Operational.InformationExamples.path_gap
#check STE.Operational.InformationExamples.support_gap
#print axioms STE.Operational.InformationExamples.support_gap
#check STE.Operational.InformationExamples.diagonal_gap
#print axioms STE.Operational.InformationExamples.diagonal_gap
#check STE.Operational.InformationExamples.diagonal_class
#print axioms STE.Operational.InformationExamples.diagonal_class
#check STE.Operational.InformationExamples.biased_info
#print axioms STE.Operational.InformationExamples.biased_info
