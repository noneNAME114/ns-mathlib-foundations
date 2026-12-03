/-
Axiom audit for the headline results of the bricks.

This file is not part of the library build. CI compiles it after `lake build`
(`lake env lean Audit.lean`) and fails the job if `sorryAx` shows up in any
dependency list: every result in this repository must depend only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

import BrickI4
import Brick0a2
import BrickII
import BrickII2
import BrickIII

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

-- Brick (ii), phase 1: heat semigroup as a Fourier multiplier
#print axioms NSFoundations.heatSymbol
#print axioms NSFoundations.heatSmoothSymbol
#print axioms NSFoundations.heatSmoothConst
#print axioms NSFoundations.delta_eq_fourierMultiplierCLM
#print axioms NSFoundations.rpow_mul_exp_neg_le
#print axioms NSFoundations.rpow_mul_exp_neg_le_of_mul
#print axioms NSFoundations.one_add_norm_sq_rpow_le
#print axioms NSFoundations.heatSmoothConst_nonneg
#print axioms NSFoundations.heatSmoothSymbol_norm_le
#print axioms NSFoundations.heatSymbol_norm_le
#print axioms NSFoundations.hasTemperateGrowth_exp_neg_mul_norm_sq
#print axioms NSFoundations.heatSymbol_hasTemperateGrowth
#print axioms NSFoundations.heatSmoothSymbol_hasTemperateGrowth
#print axioms NSFoundations.besselPotential_heatSymbol
#print axioms NSFoundations.heatSmoothSymbol_zero
#print axioms NSFoundations.heat_rep_bound
#print axioms NSFoundations.heat_rep_bound_zero
#print axioms NSFoundations.heat_memSobolev
#print axioms NSFoundations.heat_memSobolev_zero
#print axioms NSFoundations.SobolevSpace.ext
#print axioms NSFoundations.heatSobolevLinearMap
#print axioms NSFoundations.heatSobolevLinearMap_apply_val
#print axioms NSFoundations.norm_heatSobolevLinearMap_le
#print axioms NSFoundations.heatSobolevCLM
#print axioms NSFoundations.heatSobolevCLM_apply_val
#print axioms NSFoundations.norm_heatSobolevLinearMap_le_of_le_one
#print axioms NSFoundations.heatLinearMap
#print axioms NSFoundations.heatLinearMap_apply_val
#print axioms NSFoundations.norm_heatLinearMap_le
#print axioms NSFoundations.heatCLM
#print axioms NSFoundations.heatCLM_apply_val
#print axioms NSFoundations.heatSymbol_mul
#print axioms NSFoundations.heatCLM_add
#print axioms NSFoundations.heatCLM_zero

-- Brick (iii), phase 1: H^s product estimate and Leray projector
#print axioms NSFoundations.aestronglyMeasurable_lerayPointwiseFun
#print axioms NSFoundations.aestronglyMeasurable_weighted_convolution
#print axioms NSFoundations.continuous_lerayVec
#print axioms NSFoundations.convolution_congr_left
#print axioms NSFoundations.convolution_congr_right
#print axioms NSFoundations.convolution_smul_left
#print axioms NSFoundations.convolution_smul_right
#print axioms NSFoundations.convolution_sub_left_form
#print axioms NSFoundations.eLpNorm_coe_Lp
#print axioms NSFoundations.eLpNorm_const_mul_two
#print axioms NSFoundations.eLpNorm_enorm_sub
#print axioms NSFoundations.enorm_convolution_le
#print axioms NSFoundations.enorm_ofReal_of_nonneg
#print axioms NSFoundations.lerayApply
#print axioms NSFoundations.lerayApply_add
#print axioms NSFoundations.lerayApply_idem
#print axioms NSFoundations.lerayApply_of_div_zero
#print axioms NSFoundations.lerayApply_parallel
#print axioms NSFoundations.lerayApply_smul
#print axioms NSFoundations.lerayBasis
#print axioms NSFoundations.lerayCoord
#print axioms NSFoundations.lerayDiv
#print axioms NSFoundations.lerayDiv_apply
#print axioms NSFoundations.lerayDiv_self
#print axioms NSFoundations.lerayDiv_zero_left
#print axioms NSFoundations.lerayFourierData
#print axioms NSFoundations.lerayFourierData_lerayProj
#print axioms NSFoundations.lerayLM
#print axioms NSFoundations.lerayLpCLM
#print axioms NSFoundations.lerayLpCLM_apply
#print axioms NSFoundations.lerayLpLM
#print axioms NSFoundations.lerayLpLM_apply
#print axioms NSFoundations.lerayLpLM_idem
#print axioms NSFoundations.lerayPointwiseCLM
#print axioms NSFoundations.lerayPointwiseFun
#print axioms NSFoundations.lerayPointwiseLM
#print axioms NSFoundations.lerayPointwiseMap
#print axioms NSFoundations.lerayPointwiseMap_add
#print axioms NSFoundations.lerayPointwiseMap_coeFn
#print axioms NSFoundations.lerayPointwiseMap_divFree
#print axioms NSFoundations.lerayPointwiseMap_eq_zero_of_parallel
#print axioms NSFoundations.lerayPointwiseMap_idem
#print axioms NSFoundations.lerayPointwiseMap_of_divFree
#print axioms NSFoundations.lerayPointwiseMap_smul
#print axioms NSFoundations.lerayProj
#print axioms NSFoundations.lerayProj_divFree
#print axioms NSFoundations.lerayProj_eq_zero_of_parallel
#print axioms NSFoundations.lerayProj_idem
#print axioms NSFoundations.lerayProj_of_divFree
#print axioms NSFoundations.lerayVec
#print axioms NSFoundations.lerayVec_apply
#print axioms NSFoundations.lerayVec_inner_self
#print axioms NSFoundations.lerayVec_zero
#print axioms NSFoundations.lintegral_sub_left_eq_self
#print axioms NSFoundations.memLp_lerayPointwiseFun
#print axioms NSFoundations.norm_lerayApply_le
#print axioms NSFoundations.norm_lerayLpCLM_le
#print axioms NSFoundations.norm_lerayLpLM_le
#print axioms NSFoundations.norm_lerayPointwiseMap_le
#print axioms NSFoundations.norm_lerayProj_le
#print axioms NSFoundations.norm_sobolevL1Rep_le
#print axioms NSFoundations.norm_sobolevMul_le
#print axioms NSFoundations.peetre_le
#print axioms NSFoundations.sobolevL1Rep
#print axioms NSFoundations.sobolevL1Rep_add
#print axioms NSFoundations.sobolevL1Rep_coeFn
#print axioms NSFoundations.sobolevL1Rep_fourier
#print axioms NSFoundations.sobolevL1Rep_injective
#print axioms NSFoundations.sobolevL1Rep_smul
#print axioms NSFoundations.sobolevL1Rep_sobolevMul
#print axioms NSFoundations.sobolevMajorant₁
#print axioms NSFoundations.sobolevMajorant₂
#print axioms NSFoundations.sobolevMul
#print axioms NSFoundations.sobolevMulApply
#print axioms NSFoundations.sobolevMulApply_apply
#print axioms NSFoundations.sobolevMulBilinear
#print axioms NSFoundations.sobolevMulBilinear_apply
#print axioms NSFoundations.sobolevMulCLM
#print axioms NSFoundations.sobolevMulCLM_apply
#print axioms NSFoundations.sobolevMulConst
#print axioms NSFoundations.sobolevMulData
#print axioms NSFoundations.sobolevMulData_coeFn
#print axioms NSFoundations.sobolevMulData_eLpNorm_le
#print axioms NSFoundations.sobolevMulOuterLinear
#print axioms NSFoundations.sobolevMul_add_left
#print axioms NSFoundations.sobolevMul_add_right
#print axioms NSFoundations.sobolevMul_smul_left
#print axioms NSFoundations.sobolevMul_smul_right
#print axioms NSFoundations.sobolevRep_lerayProj
#print axioms NSFoundations.sobolevRep_sobolevMul
#print axioms NSFoundations.sobolevWeight_mul_inv
#print axioms NSFoundations.sobolevWeightedDensity
#print axioms NSFoundations.weight_sobolevL1Rep
#print axioms NSFoundations.heatSymbol_memLp
#print axioms NSFoundations.heatSymbolLp
#print axioms NSFoundations.heatSymbolLp_coeFn
#print axioms NSFoundations.heatSymbolLp_eq
#print axioms NSFoundations.ennreal_zero_rpow
#print axioms NSFoundations.heatSymbolLp_smul_sub_ae
#print axioms NSFoundations.sobolevRep_heatCLM
#print axioms NSFoundations.heatCLM_sub_norm
#print axioms NSFoundations.heatSymbol_enorm_rpow_le
#print axioms NSFoundations.lintegral_heatSymbol_bound_ne_top
#print axioms NSFoundations.tendsto_heatSymbol_enorm_rpow
#print axioms NSFoundations.tendsto_eLpNorm_heat_sub
#print axioms NSFoundations.tendsto_norm_heatCLM_sub
#print axioms NSFoundations.tendsto_heatCLM_zero
#print axioms NSFoundations.heatCLM_time_eq
#print axioms NSFoundations.continuous_heatCLM
