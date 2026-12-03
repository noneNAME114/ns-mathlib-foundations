/-
Axiom audit for the headline results of the bricks.

This file is not part of the library build. CI compiles it after `lake build`
(`lake env lean Audit.lean`) and fails the job if `sorryAx` shows up in any
dependency list: every result in this repository must depend only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

import BrickI4
import Brick0a2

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

-- Brick (i), phase 3: Fourier-side derivative machine and the C^k_b cap
#print axioms NSFoundations.negInnerCLM
#print axioms NSFoundations.fourierIntegral_negInnerCLM_eq
#print axioms NSFoundations.norm_fourierDerivFn_le
#print axioms NSFoundations.memLp_fourierDerivFn
#print axioms NSFoundations.norm_fourierDerivLp_le
#print axioms NSFoundations.integrable_norm_fourierDerivLp
#print axioms NSFoundations.fourierSMulRight_negInnerCLM_apply
#print axioms NSFoundations.integrable_fourierSMulRight
#print axioms NSFoundations.hasFDerivAt_fourierTransformInv
#print axioms NSFoundations.fourierInvDerivCLM_apply
#print axioms NSFoundations.fourierDerivLp_fourierDerivLp
#print axioms NSFoundations.fourierInv_contDiff_iteratedFDeriv
#print axioms NSFoundations.norm_moment_le_majorant
#print axioms NSFoundations.MemSobolev.fourier_memL1_with_moments
#print axioms NSFoundations.sobolev_embedding_Ck

-- Brick 0a, part 1: the Minkowski integral inequality (p = 1, p = 2)
#print axioms NSFoundations.eLpNorm_two_eq
#print axioms NSFoundations.eLpNorm_one_eq
#print axioms NSFoundations.ennreal_rpow_two
#print axioms NSFoundations.ennreal_le_of_rpow_two_le
#print axioms NSFoundations.eLpNorm_lintegral_le_lintegral_eLpNorm_one
#print axioms NSFoundations.eLpNorm_lintegral_le_lintegral_eLpNorm_two_of_measurable
#print axioms NSFoundations.eLpNorm_lintegral_le_lintegral_eLpNorm_two
#print axioms NSFoundations.eLpNorm_integral_le_lintegral_eLpNorm_two

-- Brick 0a, part 2: convolution Young at (1,2,2) and (1,1,1)
#print axioms NSFoundations.eLpNorm_one_eq_lintegral_enorm
#print axioms NSFoundations.aestronglyMeasurable_convolution_mul
#print axioms NSFoundations.eLpNorm_mul_sub
#print axioms NSFoundations.memLp_convolution_young_one_two_two
#print axioms NSFoundations.memLp_convolution_young_one_one_one
