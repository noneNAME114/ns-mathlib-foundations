/-
Brick (i), phase 3: the `C^k_b` packaging — infrastructure and the Fourier-side
induction.

Contents:
* `negInnerCLM` — the continuous bilinear form `(v, w) ↦ -⟪v, w⟫`, used to write
  `𝓕⁻` as a `VectorFourier.fourierIntegral`, so that the library theorem
  `VectorFourier.hasFDerivAt_fourierIntegral` applies.
* `fourierDerivFn` — multiplication by the `j`-th derivative symbol
  `∏ i, (2πi) * ⟪ξ, m i⟫` in directions `m : Fin j → E`, with its `L¹` membership
  (from the `j`-th moment of `v`) and norm bound.
* `fourierInvDerivCLM` — the derivative of `𝓕⁻ v` at a point, with
  `hasFDerivAt_fourierTransformInv` (differentiability of the inverse Fourier
  transform of an `L¹` function with a first moment) and
  `fourierInvDerivCLM_apply` (its value in a direction `m` is `𝓕⁻` of the
  first-order derivative symbol).
* `fourierDerivLp` — the derivative symbol as an `L¹` element, with the
  composition law for iterated derivatives and the propagation of moments.
* `fourierInv_contDiff_iteratedFDeriv` — the induction on `j`: if `v ∈ L¹` has
  moments up to order `j`, then `𝓕⁻ v` is `C^j`, its `j`-th iterated derivative
  in directions `m` is `𝓕⁻` of the `j`-th derivative symbol, with the bound
  `(2π)^j * (moment j of v) * ∏ ‖m i‖`.
-/

import BrickI2
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

open FourierTransform TemperedDistribution MeasureTheory ENNReal
open scoped SchwartzMap BoundedContinuousFunction LineDeriv Real ContDiff

namespace NSFoundations

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The continuous bilinear form `(v, w) ↦ -⟪v, w⟫_ℝ`, used to write the inverse
Fourier transform as a `VectorFourier.fourierIntegral`. -/
noncomputable def negInnerCLM : E →L[ℝ] E →L[ℝ] ℝ :=
  -(InnerProductSpace.toDual ℝ E).toContinuousLinearMap

theorem negInnerCLM_apply (v w : E) : negInnerCLM v w = - inner ℝ v w := by
  simp [negInnerCLM, InnerProductSpace.toDual_apply_apply]

/-- The inverse Fourier transform as a `VectorFourier.fourierIntegral` with
respect to `negInnerCLM`. -/
theorem fourierIntegral_negInnerCLM_eq (f : E → F) (w : E) :
    VectorFourier.fourierIntegral Real.fourierChar volume negInnerCLM.toLinearMap₁₂ f w
      = 𝓕⁻ f w := by
  rw [Real.fourierInv_eq, VectorFourier.fourierIntegral]
  apply integral_congr_ae
  filter_upwards with ξ
  simp [negInnerCLM_apply]

/-- The function obtained from `v : E → F` by multiplying by the `j`-th order
derivative symbol `∏ i, (2πi) * ⟪ξ, m i⟫` in the directions `m : Fin j → E`.
On the Fourier side this is the symbol of the iterated line derivative
`∂_{m 0} ⋯ ∂_{m (j-1)}` (compare `TemperedDistribution.fourier_lineDerivOp_eq`). -/
noncomputable def fourierDerivFn (v : E → F) {j : ℕ} (m : Fin j → E) : E → F :=
  fun ξ ↦ (∏ i, ((2 * π * Complex.I) * ((inner ℝ ξ (m i) : ℂ)))) • v ξ

theorem fourierDerivFn_zero (v : E → F) (m : Fin 0 → E) : fourierDerivFn v m = v := by
  funext ξ
  simp [fourierDerivFn]

theorem fourierDerivFn_one (v : E → F) (m ξ : E) :
    fourierDerivFn v (fun _ : Fin 1 ↦ m) ξ
      = ((2 * π * Complex.I) * ((inner ℝ ξ m : ℂ))) • v ξ := by
  show (∏ i : Fin 1, ((2 * π * Complex.I)
    * ((inner ℝ ξ ((fun _ : Fin 1 ↦ m) i) : ℂ)))) • v ξ = _
  simp only [Fin.prod_univ_one]

/-- Norm of one factor of the derivative symbol, by Cauchy–Schwarz. -/
theorem norm_derivSymbol_factor_le (ξ m : E) :
    ‖(2 * π * Complex.I) * ((inner ℝ ξ m : ℂ))‖ ≤ (2 * π) * ‖ξ‖ * ‖m‖ := by
  have h : ‖(2 * π * Complex.I) * ((inner ℝ ξ m : ℂ))‖
      = (2 * π) * |inner ℝ ξ m| := by
    simp only [norm_mul, Complex.norm_I, Complex.norm_two, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
    ring
  rw [h]
  have h2 : (2 * π) * ‖ξ‖ * ‖m‖ = (2 * π) * (‖ξ‖ * ‖m‖) := by ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ m) (by positivity)

theorem norm_fourierDerivFn_le (v : E → F) {j : ℕ} (m : Fin j → E) (ξ : E) :
    ‖fourierDerivFn v m ξ‖ ≤ (2 * π) ^ j * (∏ i, ‖m i‖) * (‖ξ‖ ^ j * ‖v ξ‖) := by
  have hfac : ∀ i : Fin j, ‖(2 * π * Complex.I) * ((inner ℝ ξ (m i) : ℂ))‖
      ≤ (2 * π) * ‖ξ‖ * ‖m i‖ :=
    fun i ↦ norm_derivSymbol_factor_le ξ (m i)
  have hprod : ∏ i, ‖(2 * π * Complex.I) * ((inner ℝ ξ (m i) : ℂ))‖
      ≤ (2 * π) ^ j * ‖ξ‖ ^ j * ∏ i, ‖m i‖ := by
    refine le_trans (Finset.prod_le_prod (fun i _ ↦ by positivity) (fun i _ ↦ hfac i))
      (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_pow]
  calc ‖fourierDerivFn v m ξ‖ = ‖∏ i, ((2 * π * Complex.I) * ((inner ℝ ξ (m i) : ℂ)))‖ * ‖v ξ‖ := by
        simp only [fourierDerivFn, norm_smul]
    _ ≤ ((2 * π) ^ j * ‖ξ‖ ^ j * ∏ i, ‖m i‖) * ‖v ξ‖ :=
        mul_le_mul_of_nonneg_right ((Finset.norm_prod_le _ _).trans hprod) (norm_nonneg _)
    _ = (2 * π) ^ j * (∏ i, ‖m i‖) * (‖ξ‖ ^ j * ‖v ξ‖) := by ring

/-- The derivative symbol is in `L¹` when `v` has a finite `j`-th moment. -/
theorem memLp_fourierDerivFn {j : ℕ} (v : Lp F 1 (volume : Measure E)) (m : Fin j → E)
    (hmom : Integrable (fun ξ ↦ ‖ξ‖ ^ j * ‖(v : E → F) ξ‖) volume) :
    MemLp (fourierDerivFn (v : E → F) m) 1 volume := by
  rw [MeasureTheory.memLp_one_iff_integrable]
  refine Integrable.mono' (hmom.const_mul ((2 * π) ^ j * ∏ i, ‖m i‖)) ?_ ?_
  · have hcont : Continuous fun ξ : E ↦
        ∏ i, ((2 * π * Complex.I) * ((inner ℝ ξ (m i) : ℂ))) := by
      apply continuous_finsetProd
      intro i _
      refine Continuous.mul continuous_const ?_
      exact Complex.continuous_ofReal.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const))
    exact hcont.aestronglyMeasurable.smul (MeasureTheory.Lp.aestronglyMeasurable v)
  · filter_upwards with ξ
    exact norm_fourierDerivFn_le (v : E → F) m ξ

/-- The `L¹` element obtained from `v` by the `j`-th derivative symbol. -/
noncomputable def fourierDerivLp {j : ℕ} (v : Lp F 1 (volume : Measure E)) (m : Fin j → E)
    (hmom : Integrable (fun ξ ↦ ‖ξ‖ ^ j * ‖(v : E → F) ξ‖) volume) :
    Lp F 1 (volume : Measure E) :=
  (memLp_fourierDerivFn v m hmom).toLp

theorem fourierDerivLp_coeFn {j : ℕ} (v : Lp F 1 (volume : Measure E)) (m : Fin j → E)
    (hmom : Integrable (fun ξ ↦ ‖ξ‖ ^ j * ‖(v : E → F) ξ‖) volume) :
    (fourierDerivLp v m hmom : E → F) =ᵐ[volume] fourierDerivFn (v : E → F) m :=
  MeasureTheory.MemLp.coeFn_toLp _

theorem norm_fourierDerivLp_le {j : ℕ} (v : Lp F 1 (volume : Measure E)) (m : Fin j → E)
    (hmom : Integrable (fun ξ ↦ ‖ξ‖ ^ j * ‖(v : E → F) ξ‖) volume) :
    ‖fourierDerivLp v m hmom‖
      ≤ (2 * π) ^ j * (∏ i, ‖m i‖) * ∫ ξ, ‖ξ‖ ^ j * ‖(v : E → F) ξ‖ := by
  have hnorm : ‖fourierDerivLp v m hmom‖ = ∫ ξ, ‖fourierDerivFn (v : E → F) m ξ‖ := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [fourierDerivLp_coeFn v m hmom] with ξ hξ
    rw [hξ]
  rw [hnorm]
  refine le_trans (integral_mono_ae
    (MeasureTheory.memLp_one_iff_integrable.mp (memLp_fourierDerivFn v m hmom)).norm
    (hmom.const_mul ((2 * π) ^ j * ∏ i, ‖m i‖)) ?_) (le_of_eq (integral_const_mul _ _))
  filter_upwards with ξ
  exact norm_fourierDerivFn_le (v : E → F) m ξ

/-- Moments propagate to the first derivative symbol: if `v` has moments up to
order `j' + 1`, then `fourierDerivLp v (fun _ ↦ m')` has moments up to order `j'`. -/
theorem integrable_norm_fourierDerivLp {j' : ℕ} (v : Lp F 1 (volume : Measure E)) (m' : E)
    (h1 : Integrable (fun ξ ↦ ‖ξ‖ ^ 1 * ‖(v : E → F) ξ‖) volume)
    (hmom : Integrable (fun ξ ↦ ‖ξ‖ ^ (j' + 1) * ‖(v : E → F) ξ‖) volume) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ j' * ‖(fourierDerivLp v (fun _ : Fin 1 ↦ m') h1 : E → F) ξ‖)
      volume := by
  refine Integrable.mono' (hmom.const_mul (2 * π * ‖m'‖))
    ((continuous_norm.pow j').aestronglyMeasurable.mul
      (MeasureTheory.Lp.aestronglyMeasurable
        (fourierDerivLp v (fun _ : Fin 1 ↦ m') h1)).norm) ?_
  filter_upwards [fourierDerivLp_coeFn v (fun _ : Fin 1 ↦ m') h1] with ξ hξ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hξ, fourierDerivFn_one, norm_smul]
  have h1' : ‖(2 * π * Complex.I) * ((inner ℝ ξ m' : ℂ))‖ * ‖(v : E → F) ξ‖
      ≤ ((2 * π) * ‖ξ‖ * ‖m'‖) * ‖(v : E → F) ξ‖ :=
    mul_le_mul_of_nonneg_right (norm_derivSymbol_factor_le ξ m') (norm_nonneg _)
  calc ‖ξ‖ ^ j' * (‖(2 * π * Complex.I) * ((inner ℝ ξ m' : ℂ))‖ * ‖(v : E → F) ξ‖)
      ≤ ‖ξ‖ ^ j' * (((2 * π) * ‖ξ‖ * ‖m'‖) * ‖(v : E → F) ξ‖) :=
        mul_le_mul_of_nonneg_left h1' (pow_nonneg (norm_nonneg _) _)
    _ = (2 * π * ‖m'‖) * (‖ξ‖ ^ (j' + 1) * ‖(v : E → F) ξ‖) := by
        rw [pow_succ]; ring

/-- The pointwise identity between the library's `fourierSMulRight` for
`negInnerCLM` and the first-order derivative symbol. -/
theorem fourierSMulRight_negInnerCLM_apply (v : E → F) (ξ m : E) :
    VectorFourier.fourierSMulRight negInnerCLM v ξ m
      = fourierDerivFn v (fun _ : Fin 1 ↦ m) ξ := by
  rw [VectorFourier.fourierSMulRight_apply, negInnerCLM_apply, fourierDerivFn_one]
  have hsmul : ((- inner ℝ ξ m : ℝ)) • v ξ = (((- inner ℝ ξ m : ℝ)) : ℂ) • v ξ :=
    RCLike.real_smul_eq_coe_smul _ _
  rw [hsmul, smul_smul]
  congr 1
  push_cast
  ring

/-- The `fourierSMulRight` integrand is integrable when `v` has a first moment. -/
theorem integrable_fourierSMulRight (v : Lp F 1 (volume : Measure E))
    (hmom : Integrable (fun ξ ↦ ‖ξ‖ * ‖(v : E → F) ξ‖) volume) :
    Integrable (VectorFourier.fourierSMulRight negInnerCLM (v : E → F)) volume := by
  refine Integrable.mono' (hmom.const_mul
    (2 * π * ‖(negInnerCLM : E →L[ℝ] E →L[ℝ] ℝ)‖)) ?_ ?_
  · have hmeas : AEStronglyMeasurable
        (VectorFourier.fourierSMulRight negInnerCLM (v : E → F)) volume :=
      (MeasureTheory.Lp.aestronglyMeasurable v).fourierSMulRight
    exact hmeas
  · filter_upwards with ξ
    calc ‖VectorFourier.fourierSMulRight negInnerCLM (v : E → F) ξ‖
        ≤ 2 * π * ‖negInnerCLM‖ * ‖ξ‖ * ‖(v : E → F) ξ‖ :=
          VectorFourier.norm_fourierSMulRight_le _ _ _
      _ = (2 * π * ‖negInnerCLM‖) * (‖ξ‖ * ‖(v : E → F) ξ‖) := by ring

/-- The derivative of `𝓕⁻ v` at `x₀`, as a continuous linear map: the Fourier
integral of `fourierSMulRight`. -/
noncomputable def fourierInvDerivCLM (v : Lp F 1 (volume : Measure E)) (x₀ : E) :
    E →L[ℝ] F :=
  VectorFourier.fourierIntegral Real.fourierChar volume negInnerCLM.toLinearMap₁₂
    (VectorFourier.fourierSMulRight negInnerCLM (v : E → F)) x₀

/-- **Differentiability of the inverse Fourier transform.** If `v ∈ L¹` has a
finite first moment, then `𝓕⁻ v` is differentiable everywhere, with derivative
`fourierInvDerivCLM v`. -/
theorem hasFDerivAt_fourierTransformInv (v : Lp F 1 (volume : Measure E)) (x₀ : E)
    (hmom : Integrable (fun ξ ↦ ‖ξ‖ * ‖(v : E → F) ξ‖) volume) :
    HasFDerivAt (Real.Lp.fourierTransformInv v : E → F) (fourierInvDerivCLM v x₀) x₀ := by
  have h := VectorFourier.hasFDerivAt_fourierIntegral negInnerCLM
    (MeasureTheory.L1.integrable_coeFn v) hmom x₀
  have hfun : VectorFourier.fourierIntegral Real.fourierChar volume negInnerCLM.toLinearMap₁₂
        (v : E → F) = (Real.Lp.fourierTransformInv v : E → F) := by
    funext w
    rw [fourierIntegral_negInnerCLM_eq, Real.Lp.coe_fourierTransformInv]
  rw [hfun] at h
  exact h

/-- The value of the derivative of `𝓕⁻ v` in a direction `m` is the inverse
Fourier transform of the first-order derivative symbol. -/
theorem fourierInvDerivCLM_apply (v : Lp F 1 (volume : Measure E)) (x₀ : E)
    (hmom : Integrable (fun ξ ↦ ‖ξ‖ ^ 1 * ‖(v : E → F) ξ‖) volume) (m : E) :
    fourierInvDerivCLM v x₀ m
      = (Real.Lp.fourierTransformInv (fourierDerivLp v (fun _ : Fin 1 ↦ m) hmom) : E → F)
        x₀ := by
  have hmom' : Integrable (fun ξ ↦ ‖ξ‖ * ‖(v : E → F) ξ‖) volume := by
    simpa using hmom
  have hInt := integrable_fourierSMulRight v hmom'
  show (VectorFourier.fourierIntegral Real.fourierChar volume negInnerCLM.toLinearMap₁₂
      (VectorFourier.fourierSMulRight negInnerCLM (v : E → F)) x₀) m = _
  rw [Real.fourierIntegral_continuousLinearMap_apply' hInt,
    Real.Lp.fourierTransformInv_apply, fourierIntegral_negInnerCLM_eq,
    Real.fourierInv_eq, Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards [fourierDerivLp_coeFn v (fun _ : Fin 1 ↦ m) hmom] with ξ hξ
  rw [hξ, fourierSMulRight_negInnerCLM_apply]

/-- Composition law for the derivative symbol: applying the symbol in direction
`m (last j)` and then in the directions `init m` gives the symbol for `m`. -/
theorem fourierDerivLp_fourierDerivLp {j : ℕ} (v : Lp F 1 (volume : Measure E))
    (m : Fin (j + 1) → E)
    (h1 : Integrable (fun ξ ↦ ‖ξ‖ ^ 1 * ‖(v : E → F) ξ‖) volume)
    (hj : Integrable (fun ξ ↦ ‖ξ‖ ^ (j + 1) * ‖(v : E → F) ξ‖) volume) :
    fourierDerivLp (fourierDerivLp v (fun _ : Fin 1 ↦ m (Fin.last j)) h1) (Fin.init m)
        (integrable_norm_fourierDerivLp v (m (Fin.last j)) h1 hj)
      = fourierDerivLp v m hj := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [fourierDerivLp_coeFn
      (fourierDerivLp v (fun _ : Fin 1 ↦ m (Fin.last j)) h1) (Fin.init m)
      (integrable_norm_fourierDerivLp v (m (Fin.last j)) h1 hj),
    fourierDerivLp_coeFn v (fun _ : Fin 1 ↦ m (Fin.last j)) h1,
    fourierDerivLp_coeFn v m hj] with ξ hξ hξ₁ hξ₂
  rw [hξ, hξ₂]
  simp only [fourierDerivFn]
  rw [hξ₁, fourierDerivFn_one, smul_smul]
  congr 1
  rw [Fin.prod_univ_castSucc]
  congr 1

/-- **The Fourier-side induction.** If `v ∈ L¹` has finite moments up to order
`j`, then `𝓕⁻ v` is `C^j`; its `j`-th iterated derivative in directions
`m : Fin j → E` is `𝓕⁻` of the `j`-th derivative symbol applied to `v`, and is
bounded by `(2π)^j * (j-th moment of v) * ∏ i, ‖m i‖`. -/
theorem fourierInv_contDiff_iteratedFDeriv :
    ∀ (j : ℕ) (v : Lp F 1 (volume : Measure E))
      (hmom : ∀ j' : ℕ, j' ≤ j →
        Integrable (fun ξ ↦ ‖ξ‖ ^ j' * ‖(v : E → F) ξ‖) volume),
      ContDiff ℝ (j : ℕ∞ω) (Real.Lp.fourierTransformInv v : E → F) ∧
      (∀ (m : Fin j → E) (x₀ : E),
        iteratedFDeriv ℝ j (Real.Lp.fourierTransformInv v : E → F) x₀ m
          = (Real.Lp.fourierTransformInv (fourierDerivLp v m (hmom j le_rfl)) : E → F)
            x₀) ∧
      (∀ (m : Fin j → E) (x₀ : E),
        ‖iteratedFDeriv ℝ j (Real.Lp.fourierTransformInv v : E → F) x₀ m‖
          ≤ (2 * π) ^ j * (∫ ξ, ‖ξ‖ ^ j * ‖(v : E → F) ξ‖) * ∏ i, ‖m i‖) := by
  intro j
  induction j with
  | zero =>
    intro v hmom
    refine ⟨?_, ?_, ?_⟩
    · rw [show ((0 : ℕ) : ℕ∞ω) = 0 by simp, contDiff_zero]
      exact (Real.Lp.fourierTransformInv v).continuous
    · intro m x₀
      have hlp : fourierDerivLp v m (hmom 0 le_rfl) = v := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [fourierDerivLp_coeFn v m (hmom 0 le_rfl)] with ξ hξ
        rw [hξ, fourierDerivFn_zero]
      rw [hlp, iteratedFDeriv_zero_apply]
    · intro m x₀
      have hRHS : (2 * π) ^ 0 * (∫ ξ, ‖ξ‖ ^ 0 * ‖(v : E → F) ξ‖)
          * ∏ i : Fin 0, ‖m i‖ = ‖v‖ := by
        simp [MeasureTheory.L1.norm_eq_integral_norm]
      rw [iteratedFDeriv_zero_apply, hRHS]
      exact ((Real.Lp.fourierTransformInv v).norm_coe_le_norm x₀).trans
        (norm_fourierTransformInv_le v)
  | succ j IH =>
    intro v hmom
    have h1 : Integrable (fun ξ ↦ ‖ξ‖ ^ 1 * ‖(v : E → F) ξ‖) volume := hmom 1 (by omega)
    have h1' : Integrable (fun ξ ↦ ‖ξ‖ * ‖(v : E → F) ξ‖) volume := by
      simpa using h1
    have hmomDeriv : ∀ m' : E, ∀ j' : ℕ, j' ≤ j →
        Integrable (fun ξ ↦ ‖ξ‖ ^ j' *
          ‖(fourierDerivLp v (fun _ : Fin 1 ↦ m') h1 : E → F) ξ‖) volume :=
      fun m' j' hj' ↦ integrable_norm_fourierDerivLp v m' h1 (hmom (j' + 1) (by omega))
    -- The directional derivative functions, as functions of the point.
    have hderivfun : ∀ m' : E, (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y m')
        = (Real.Lp.fourierTransformInv (fourierDerivLp v (fun _ : Fin 1 ↦ m') h1) : E → F) := by
      intro m'
      funext y
      rw [← fourierInvDerivCLM_apply v y h1 m',
        (hasFDerivAt_fourierTransformInv v y h1').fderiv]
    have hderivfun' : ∀ m' : E, (fun y ↦ fourierInvDerivCLM v y m')
        = (Real.Lp.fourierTransformInv (fourierDerivLp v (fun _ : Fin 1 ↦ m') h1) : E → F) := by
      intro m'
      funext y
      exact fourierInvDerivCLM_apply v y h1 m'
    have hD : ContDiff ℝ (j : ℕ∞ω) (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y) := by
      rw [contDiff_clm_apply_iff]
      intro m'
      rw [hderivfun m']
      exact (IH _ (hmomDeriv m')).1
    have hD' : ContDiff ℝ (j : ℕ∞ω) (fun y ↦ fourierInvDerivCLM v y) := by
      rw [contDiff_clm_apply_iff]
      intro m'
      rw [hderivfun' m']
      exact (IH _ (hmomDeriv m')).1
    refine ⟨?_, ?_, ?_⟩
    · rw [show ((j + 1 : ℕ) : ℕ∞ω) = (j : ℕ∞ω) + 1 by norm_cast,
        contDiff_succ_iff_hasFDerivAt]
      exact ⟨fun x₀ ↦ fourierInvDerivCLM v x₀, hD',
        fun x₀ ↦ hasFDerivAt_fourierTransformInv v x₀ h1'⟩
    · intro m x₀
      have hsucc : iteratedFDeriv ℝ (j + 1) (Real.Lp.fourierTransformInv v : E → F) x₀ m
          = (iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
              x₀ (Fin.init m)) (m (Fin.last j)) := by
        have h := iteratedFDerivWithin_succ_apply_right (𝕜 := ℝ)
          (f := (Real.Lp.fourierTransformInv v : E → F)) (s := Set.univ)
          uniqueDiffOn_univ (Set.mem_univ x₀) m
        have hfun : (fun y ↦ fderivWithin ℝ (Real.Lp.fourierTransformInv v : E → F)
              Set.univ y) = (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y) := by
          funext y
          exact congrFun fderivWithin_univ y
        rw [hfun, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
        exact h
      have hcomp : iteratedFDeriv ℝ j ((ContinuousLinearMap.apply ℝ F (m (Fin.last j)))
            ∘ (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)) x₀
          = (ContinuousLinearMap.apply ℝ F (m (Fin.last j))).compContinuousMultilinearMap
            (iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
              x₀) :=
        ContinuousLinearMap.iteratedFDeriv_comp_left _ hD.contDiffAt
          (by exact_mod_cast le_rfl)
      have hfunΦ : (ContinuousLinearMap.apply ℝ F (m (Fin.last j)))
            ∘ (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
          = (Real.Lp.fourierTransformInv
              (fourierDerivLp v (fun _ : Fin 1 ↦ m (Fin.last j)) h1) : E → F) := by
        funext y
        have happly : (ContinuousLinearMap.apply ℝ F (m (Fin.last j)))
              (fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
            = fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y (m (Fin.last j)) := rfl
        rw [Function.comp_apply, happly]
        exact congrFun (hderivfun (m (Fin.last j))) y
      rw [hfunΦ] at hcomp
      have h2 := congrArg (fun T ↦ T (Fin.init m)) hcomp
      have h3 : (ContinuousLinearMap.apply ℝ F (m (Fin.last j))).compContinuousMultilinearMap
            (iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
              x₀) (Fin.init m)
          = (iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
              x₀ (Fin.init m)) (m (Fin.last j)) := by
        rw [ContinuousLinearMap.compContinuousMultilinearMap_coe]
        rfl
      have e2 : (iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
            x₀ (Fin.init m)) (m (Fin.last j))
          = iteratedFDeriv ℝ j (Real.Lp.fourierTransformInv
              (fourierDerivLp v (fun _ : Fin 1 ↦ m (Fin.last j)) h1) : E → F)
              x₀ (Fin.init m) := (h2.trans h3).symm
      calc iteratedFDeriv ℝ (j + 1) (Real.Lp.fourierTransformInv v : E → F) x₀ m
          = (iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
              x₀ (Fin.init m)) (m (Fin.last j)) := hsucc
        _ = iteratedFDeriv ℝ j (Real.Lp.fourierTransformInv
              (fourierDerivLp v (fun _ : Fin 1 ↦ m (Fin.last j)) h1) : E → F)
              x₀ (Fin.init m) := e2
        _ = (Real.Lp.fourierTransformInv
              (fourierDerivLp (fourierDerivLp v (fun _ : Fin 1 ↦ m (Fin.last j)) h1)
                (Fin.init m) (integrable_norm_fourierDerivLp v (m (Fin.last j)) h1
                  (hmom (j + 1) le_rfl))) : E → F) x₀ :=
            (IH _ (hmomDeriv (m (Fin.last j)))).2.1 (Fin.init m) x₀
        _ = (Real.Lp.fourierTransformInv (fourierDerivLp v m (hmom (j + 1) le_rfl)) : E → F)
              x₀ := by rw [fourierDerivLp_fourierDerivLp]
    · intro m x₀
      have hid := (show ∀ (m : Fin (j + 1) → E) (x₀ : E),
          iteratedFDeriv ℝ (j + 1) (Real.Lp.fourierTransformInv v : E → F) x₀ m
            = (Real.Lp.fourierTransformInv (fourierDerivLp v m (hmom (j + 1) le_rfl)) : E → F)
              x₀ from fun m x₀ ↦ by
        have hsucc : iteratedFDeriv ℝ (j + 1) (Real.Lp.fourierTransformInv v : E → F) x₀ m
            = (iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
                x₀ (Fin.init m)) (m (Fin.last j)) := by
          have h := iteratedFDerivWithin_succ_apply_right (𝕜 := ℝ)
            (f := (Real.Lp.fourierTransformInv v : E → F)) (s := Set.univ)
            uniqueDiffOn_univ (Set.mem_univ x₀) m
          have hfun : (fun y ↦ fderivWithin ℝ (Real.Lp.fourierTransformInv v : E → F)
                Set.univ y) = (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y) := by
            funext y
            exact congrFun fderivWithin_univ y
          rw [hfun, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
          exact h
        have hcomp : iteratedFDeriv ℝ j ((ContinuousLinearMap.apply ℝ F (m (Fin.last j)))
              ∘ (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)) x₀
            = (ContinuousLinearMap.apply ℝ F (m (Fin.last j))).compContinuousMultilinearMap
              (iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
                x₀) :=
          ContinuousLinearMap.iteratedFDeriv_comp_left _ hD.contDiffAt
            (by exact_mod_cast le_rfl)
        have hfunΦ : (ContinuousLinearMap.apply ℝ F (m (Fin.last j)))
              ∘ (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
            = (Real.Lp.fourierTransformInv
                (fourierDerivLp v (fun _ : Fin 1 ↦ m (Fin.last j)) h1) : E → F) := by
          funext y
          have happly : (ContinuousLinearMap.apply ℝ F (m (Fin.last j)))
                (fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
              = fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y (m (Fin.last j)) := rfl
          rw [Function.comp_apply, happly]
          exact congrFun (hderivfun (m (Fin.last j))) y
        rw [hfunΦ] at hcomp
        have h2 := congrArg (fun T ↦ T (Fin.init m)) hcomp
        have h3 : (ContinuousLinearMap.apply ℝ F (m (Fin.last j))).compContinuousMultilinearMap
              (iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
                x₀) (Fin.init m)
            = (iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
                x₀ (Fin.init m)) (m (Fin.last j)) := by
          rw [ContinuousLinearMap.compContinuousMultilinearMap_coe]
          rfl
        have e2 : (iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
              x₀ (Fin.init m)) (m (Fin.last j))
            = iteratedFDeriv ℝ j (Real.Lp.fourierTransformInv
                (fourierDerivLp v (fun _ : Fin 1 ↦ m (Fin.last j)) h1) : E → F)
                x₀ (Fin.init m) := (h2.trans h3).symm
        calc iteratedFDeriv ℝ (j + 1) (Real.Lp.fourierTransformInv v : E → F) x₀ m
            = (iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (Real.Lp.fourierTransformInv v : E → F) y)
                x₀ (Fin.init m)) (m (Fin.last j)) := hsucc
          _ = iteratedFDeriv ℝ j (Real.Lp.fourierTransformInv
                (fourierDerivLp v (fun _ : Fin 1 ↦ m (Fin.last j)) h1) : E → F)
                x₀ (Fin.init m) := e2
          _ = (Real.Lp.fourierTransformInv
                (fourierDerivLp (fourierDerivLp v (fun _ : Fin 1 ↦ m (Fin.last j)) h1)
                  (Fin.init m) (integrable_norm_fourierDerivLp v (m (Fin.last j)) h1
                    (hmom (j + 1) le_rfl))) : E → F) x₀ :=
              (IH _ (hmomDeriv (m (Fin.last j)))).2.1 (Fin.init m) x₀
          _ = (Real.Lp.fourierTransformInv (fourierDerivLp v m (hmom (j + 1) le_rfl)) : E → F)
                x₀ := by rw [fourierDerivLp_fourierDerivLp]) m x₀
      rw [hid]
      refine ((Real.Lp.fourierTransformInv
        (fourierDerivLp v m (hmom (j + 1) le_rfl))).norm_coe_le_norm x₀).trans
        ((norm_fourierTransformInv_le _).trans ?_)
      refine le_trans (norm_fourierDerivLp_le v m (hmom (j + 1) le_rfl)) (le_of_eq ?_)
      ring

end NSFoundations
