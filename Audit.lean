/-
Axiom audit for the headline results of the bricks.

This file is not part of the library build. CI compiles it after `lake build`
(`lake env lean Audit.lean`) and fails the job if `sorryAx` shows up in any
dependency list: every result in this repository must depend only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

import BrickI2

-- Brick 0b: the H^s packaging layer
#print axioms NSFoundations.sobolevLinearEquiv
#print axioms NSFoundations.sobolevLinearIsometryEquiv
#print axioms NSFoundations.sobolevCompleteSpace

-- Brick (i), phase 1: the assembly step
#print axioms NSFoundations.integral_fourierInv_smul_L1
#print axioms NSFoundations.fourierInv_toTemperedDistribution_of_L1
#print axioms NSFoundations.sobolev_exists_boundedContinuous_rep

-- Brick (i), phase 2: quantitative bound, norm identity, k = 1 step
#print axioms NSFoundations.MemSobolev.fourier_memL1_with_bound
#print axioms NSFoundations.sobolev_boundedContinuous_rep_with_bound
#print axioms NSFoundations.norm_sobolevSpace_eq_fourier
#print axioms NSFoundations.norm_sobolevLineDeriv_le
