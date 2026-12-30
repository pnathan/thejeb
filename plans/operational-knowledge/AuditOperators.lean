import Ste.Operational

-- TaskComposition
#check STE.Operational.TaskData.operatorTasks
#print axioms STE.Operational.TaskData.operatorTasks
#check STE.Operational.TaskData.operatorData
#print axioms STE.Operational.TaskData.operatorData
#check STE.Operational.TaskData.graphRelation
#print axioms STE.Operational.TaskData.graphRelation
#check STE.Operational.TaskData.operatorTasks_eq_tasksOn
#print axioms STE.Operational.TaskData.operatorTasks_eq_tasksOn
#check STE.Operational.TaskData.operatorData_eq_dataFor
#print axioms STE.Operational.TaskData.operatorData_eq_dataFor
#check STE.Operational.TaskData.compose
#print axioms STE.Operational.TaskData.compose
#check STE.Operational.TaskData.post
#print axioms STE.Operational.TaskData.post
#check STE.Operational.TaskData.JointlySeparates
#print axioms STE.Operational.TaskData.JointlySeparates
#check STE.Operational.TaskData.tasks_post_le
#print axioms STE.Operational.TaskData.tasks_post_le
#check STE.Operational.TaskData.data_post_le
#print axioms STE.Operational.TaskData.data_post_le
#check STE.Operational.TaskData.tasks_post_eq
#print axioms STE.Operational.TaskData.tasks_post_eq
#check STE.Operational.TaskData.data_post_eq
#print axioms STE.Operational.TaskData.data_post_eq
#check STE.Operational.TaskData.jointlySeparates_of_injective
#print axioms STE.Operational.TaskData.jointlySeparates_of_injective
#check STE.Operational.TaskData.tasks_scope
#print axioms STE.Operational.TaskData.tasks_scope
#check STE.Operational.TaskData.data_scope
#print axioms STE.Operational.TaskData.data_scope
#check STE.Operational.TaskData.pre
#print axioms STE.Operational.TaskData.pre
#check STE.Operational.TaskData.tasks_pre_image
#print axioms STE.Operational.TaskData.tasks_pre_image
#check STE.Operational.TaskData.data_pre
#print axioms STE.Operational.TaskData.data_pre
#check STE.Operational.TaskData.data_compose_profile
#print axioms STE.Operational.TaskData.data_compose_profile
#check STE.Operational.TaskData.data_compose_le
#print axioms STE.Operational.TaskData.data_compose_le
#check STE.Operational.TaskData.data_compose_eq
#print axioms STE.Operational.TaskData.data_compose_eq
#check STE.Operational.TaskData.tasks_compose_fixed
#print axioms STE.Operational.TaskData.tasks_compose_fixed
#check STE.Operational.TaskData.tasks_compose_le
#print axioms STE.Operational.TaskData.tasks_compose_le
#check STE.Operational.TaskData.tasks_compose_eq
#print axioms STE.Operational.TaskData.tasks_compose_eq
#check STE.Operational.TaskData.boolIdentity
#print axioms STE.Operational.TaskData.boolIdentity
#check STE.Operational.TaskData.boolConstant
#print axioms STE.Operational.TaskData.boolConstant
#check STE.Operational.TaskData.strict_postprocessing
#print axioms STE.Operational.TaskData.strict_postprocessing

-- TaskCost
#check STE.Operational.TaskData.jointMenuPartition
#print axioms STE.Operational.TaskData.jointMenuPartition
#check STE.Operational.TaskData.canonicalMenuPartition
#print axioms STE.Operational.TaskData.canonicalMenuPartition
#check STE.Operational.TaskData.canonical_preserves_menu
#print axioms STE.Operational.TaskData.canonical_preserves_menu
#check STE.Operational.TaskData.canonical_refines_joint
#print axioms STE.Operational.TaskData.canonical_refines_joint
#check STE.Operational.TaskData.canonical_entropy_le
#print axioms STE.Operational.TaskData.canonical_entropy_le
#check STE.Operational.TaskData.menu_entropy_minimum
#print axioms STE.Operational.TaskData.menu_entropy_minimum
#check STE.Operational.TaskData.joint_entropy_lower_bound
#print axioms STE.Operational.TaskData.joint_entropy_lower_bound
#check STE.Operational.TaskData.menu_entropy_gap_cond
#print axioms STE.Operational.TaskData.menu_entropy_gap_cond
#check STE.Operational.TaskData.menu_entropy_gap_rho
#print axioms STE.Operational.TaskData.menu_entropy_gap_rho
#check STE.Operational.TaskData.menu_entropy_eq_iff
#print axioms STE.Operational.TaskData.menu_entropy_eq_iff

-- TaskFrontier
#check STE.Operational.TaskData.taskPolicy
#print axioms STE.Operational.TaskData.taskPolicy
#check STE.Operational.TaskData.dataPolicy
#print axioms STE.Operational.TaskData.dataPolicy
#check STE.Operational.TaskData.Safe
#print axioms STE.Operational.TaskData.Safe
#check STE.Operational.TaskData.safe_iff_blocks
#print axioms STE.Operational.TaskData.safe_iff_blocks
#check STE.Operational.TaskData.task_alone
#print axioms STE.Operational.TaskData.task_alone
#check STE.Operational.TaskData.data_alone
#print axioms STE.Operational.TaskData.data_alone
#check STE.Operational.TaskData.safe_refine
#print axioms STE.Operational.TaskData.safe_refine
#check STE.Operational.TaskData.one_sided_greatest
#print axioms STE.Operational.TaskData.one_sided_greatest
#check STE.Operational.TaskData.StarTest
#print axioms STE.Operational.TaskData.StarTest
#check STE.Operational.TaskData.greatest_safe_iff
#print axioms STE.Operational.TaskData.greatest_safe_iff

-- TaskIncidence
#check STE.Operational.TaskIncidence.Carrier
#print axioms STE.Operational.TaskIncidence.Carrier
#check STE.Operational.TaskIncidence.taskObs
#print axioms STE.Operational.TaskIncidence.taskObs
#check STE.Operational.TaskIncidence.dataObs
#print axioms STE.Operational.TaskIncidence.dataObs
#check STE.Operational.TaskIncidence.realizedTasks
#print axioms STE.Operational.TaskIncidence.realizedTasks
#check STE.Operational.TaskIncidence.realizedData
#print axioms STE.Operational.TaskIncidence.realizedData
#check STE.Operational.TaskIncidence.joint_observation_eq_bot
#print axioms STE.Operational.TaskIncidence.joint_observation_eq_bot
#check STE.Operational.TaskIncidence.edgeCarrierEquiv
#print axioms STE.Operational.TaskIncidence.edgeCarrierEquiv
#check STE.Operational.TaskIncidence.taskClassEquiv
#print axioms STE.Operational.TaskIncidence.taskClassEquiv
#check STE.Operational.TaskIncidence.dataClassEquiv
#print axioms STE.Operational.TaskIncidence.dataClassEquiv
#check STE.Operational.TaskIncidence.taskData_H0_equiv
#print axioms STE.Operational.TaskIncidence.taskData_H0_equiv
#check STE.Operational.TaskIncidence.taskData_dimension_balance
#print axioms STE.Operational.TaskIncidence.taskData_dimension_balance
#check STE.Operational.TaskIncidence.edgeStatistic
#print axioms STE.Operational.TaskIncidence.edgeStatistic
#check STE.Operational.TaskIncidence.edgeCarrierEquiv_mk
#print axioms STE.Operational.TaskIncidence.edgeCarrierEquiv_mk
#check STE.Operational.TaskIncidence.taskClassEquiv_mk
#print axioms STE.Operational.TaskIncidence.taskClassEquiv_mk
#check STE.Operational.TaskIncidence.dataClassEquiv_mk
#print axioms STE.Operational.TaskIncidence.dataClassEquiv_mk
#check STE.Operational.TaskIncidence.rowColumnOnSupport
#print axioms STE.Operational.TaskIncidence.rowColumnOnSupport
#check STE.Operational.TaskIncidence.edge_class_zero_iff_rows_columns
#print axioms STE.Operational.TaskIncidence.edge_class_zero_iff_rows_columns

-- TaskOutcome
#check STE.Operational.TaskData.target
#print axioms STE.Operational.TaskData.target
#check STE.Operational.TaskData.LocalSum
#print axioms STE.Operational.TaskData.LocalSum
#check STE.Operational.TaskData.fullTable
#print axioms STE.Operational.TaskData.fullTable
#check STE.Operational.TaskData.ZeroTargetClass
#print axioms STE.Operational.TaskData.ZeroTargetClass
#check STE.Operational.TaskData.zero_target_iff
#print axioms STE.Operational.TaskData.zero_target_iff
#check STE.Operational.TaskData.local_sum_iff
#print axioms STE.Operational.TaskData.local_sum_iff
#check STE.Operational.TaskData.local_cost_iff
#print axioms STE.Operational.TaskData.local_cost_iff
#check STE.Operational.TaskData.countBits
#print axioms STE.Operational.TaskData.countBits
#check STE.Operational.TaskData.relabelBits
#print axioms STE.Operational.TaskData.relabelBits
#check STE.Operational.TaskData.same_information_different_outcomes
#print axioms STE.Operational.TaskData.same_information_different_outcomes

-- TaskProduct
#check STE.Operational.TaskData.taskSlice
#print axioms STE.Operational.TaskData.taskSlice
#check STE.Operational.TaskData.dataSlice
#print axioms STE.Operational.TaskData.dataSlice
#check STE.Operational.TaskData.prod_le_joint_iff
#print axioms STE.Operational.TaskData.prod_le_joint_iff
#check STE.Operational.TaskData.greatest_refining_pair
#print axioms STE.Operational.TaskData.greatest_refining_pair
#check STE.Operational.TaskData.prod_mono
#print axioms STE.Operational.TaskData.prod_mono
#check STE.Operational.TaskData.prod_le_prod_iff
#print axioms STE.Operational.TaskData.prod_le_prod_iff
#check STE.Operational.TaskData.productEmbedding
#print axioms STE.Operational.TaskData.productEmbedding
#check STE.Operational.TaskData.prod_inf
#print axioms STE.Operational.TaskData.prod_inf
#check STE.Operational.TaskData.prod_sup
#print axioms STE.Operational.TaskData.prod_sup
#check STE.Operational.TaskData.product_observation
#print axioms STE.Operational.TaskData.product_observation
#check STE.Operational.TaskData.jointProfile
#print axioms STE.Operational.TaskData.jointProfile
#check STE.Operational.TaskData.taskSlice_jointProfile
#print axioms STE.Operational.TaskData.taskSlice_jointProfile
#check STE.Operational.TaskData.dataSlice_jointProfile
#print axioms STE.Operational.TaskData.dataSlice_jointProfile
#check STE.Operational.TaskData.preserve_product_menu
#print axioms STE.Operational.TaskData.preserve_product_menu
#check STE.Operational.TaskData.coarsest_preserving_pair
#print axioms STE.Operational.TaskData.coarsest_preserving_pair

-- TaskSupport
#check STE.Operational.TaskData.menu
#print axioms STE.Operational.TaskData.menu
#check STE.Operational.TaskData.supported
#print axioms STE.Operational.TaskData.supported
#check STE.Operational.TaskData.Preserves
#print axioms STE.Operational.TaskData.Preserves
#check STE.Operational.TaskData.Separates
#print axioms STE.Operational.TaskData.Separates
#check STE.Operational.TaskData.preserves_iff_separates
#print axioms STE.Operational.TaskData.preserves_iff_separates
#check STE.Operational.TaskData.task_necessary
#print axioms STE.Operational.TaskData.task_necessary
#check STE.Operational.TaskData.data_necessary
#print axioms STE.Operational.TaskData.data_necessary
#check STE.Operational.TaskData.taskSup
#print axioms STE.Operational.TaskData.taskSup
#check STE.Operational.TaskData.dataSup
#print axioms STE.Operational.TaskData.dataSup
#check STE.Operational.TaskData.greatest_iff
#print axioms STE.Operational.TaskData.greatest_iff
#check STE.Operational.TaskData.diagonalAnswer
#print axioms STE.Operational.TaskData.diagonalAnswer
#check STE.Operational.TaskData.diagonalSupport
#print axioms STE.Operational.TaskData.diagonalSupport
#check STE.Operational.TaskData.diagonal_deterministic
#print axioms STE.Operational.TaskData.diagonal_deterministic
#check STE.Operational.TaskData.diagonal_task_forgotten
#print axioms STE.Operational.TaskData.diagonal_task_forgotten
#check STE.Operational.TaskData.diagonal_data_forgotten
#print axioms STE.Operational.TaskData.diagonal_data_forgotten
#check STE.Operational.TaskData.diagonal_both_forgotten_fails
#print axioms STE.Operational.TaskData.diagonal_both_forgotten_fails
#check STE.Operational.TaskData.diagonal_no_greatest
#print axioms STE.Operational.TaskData.diagonal_no_greatest

-- TaskWitness
#check STE.Operational.TaskData.HasCoarsest
#print axioms STE.Operational.TaskData.HasCoarsest
#check STE.Operational.TaskData.neighborhoodPairs
#print axioms STE.Operational.TaskData.neighborhoodPairs
#check STE.Operational.TaskData.star_iff_faces
#print axioms STE.Operational.TaskData.star_iff_faces
#check STE.Operational.TaskData.retain_pairs
#print axioms STE.Operational.TaskData.retain_pairs
#check STE.Operational.TaskData.finite_nonface
#print axioms STE.Operational.TaskData.finite_nonface
#check STE.Operational.TaskData.finite_obstruction
#print axioms STE.Operational.TaskData.finite_obstruction
