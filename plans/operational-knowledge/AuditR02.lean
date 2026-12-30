import Ste.Operational.Literature.R02.Observations

open STE.Operational.Shannon STE.Operational.Incidence
#check STE.Operational.Shannon.Abstracts
#print axioms STE.Operational.Shannon.Abstracts
#check STE.Operational.Shannon.abstracts_iff
#print axioms STE.Operational.Shannon.abstracts_iff
#check STE.Operational.Shannon.reversible_iff
#print axioms STE.Operational.Shannon.reversible_iff
#check STE.Operational.Shannon.pair_kernel
#print axioms STE.Operational.Shannon.pair_kernel
#check STE.Operational.Shannon.sum_universal
#print axioms STE.Operational.Shannon.sum_universal
#check STE.Operational.Shannon.product_universal
#print axioms STE.Operational.Shannon.product_universal
#check STE.Operational.Shannon.common_trivial
#print axioms STE.Operational.Shannon.common_trivial
#check STE.Operational.Shannon.Fig2.World
#print axioms STE.Operational.Shannon.Fig2.World
#check STE.Operational.Shannon.Fig2.x
#print axioms STE.Operational.Shannon.Fig2.x
#check STE.Operational.Shannon.Fig2.y
#print axioms STE.Operational.Shannon.Fig2.y
#check STE.Operational.Shannon.Fig2.z
#print axioms STE.Operational.Shannon.Fig2.z
#check STE.Operational.Shannon.Fig2.CompletePair
#print axioms STE.Operational.Shannon.Fig2.CompletePair
#check STE.Operational.Shannon.Fig2.xy
#print axioms STE.Operational.Shannon.Fig2.xy
#check STE.Operational.Shannon.Fig2.xz
#print axioms STE.Operational.Shannon.Fig2.xz
#check STE.Operational.Shannon.Fig2.zy
#print axioms STE.Operational.Shannon.Fig2.zy
#check STE.Operational.Shannon.Fig2.pair_laws
#print axioms STE.Operational.Shannon.Fig2.pair_laws
#check STE.Operational.Shannon.Fig2.nondistributive
#print axioms STE.Operational.Shannon.Fig2.nondistributive
#check STE.Operational.Shannon.Fig2.pair_H1
#print axioms STE.Operational.Shannon.Fig2.pair_H1
#check STE.Operational.Shannon.Fig2.missing_triple
#print axioms STE.Operational.Shannon.Fig2.missing_triple

example : Module.finrank ℚ (H1 (Setoid.ker Fig2.x) (Setoid.ker Fig2.y)) = 1 :=
  Fig2.pair_H1 Fig2.xy

example : Module.finrank ℚ (H1 (Setoid.ker Fig2.x) (Setoid.ker Fig2.z)) = 1 :=
  Fig2.pair_H1 Fig2.xz

example : Module.finrank ℚ (H1 (Setoid.ker Fig2.z) (Setoid.ker Fig2.y)) = 1 :=
  Fig2.pair_H1 Fig2.zy
