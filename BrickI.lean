/-
Brick (i), phase 1: the assembly step "𝓕f ∈ L¹ ⇒ f has a bounded continuous
representative", connecting `MemSobolev.fourier_memL1` to the Sobolev embedding.

Contents:
* `integral_fourierInv_smul_L1` — the pairing identity `∫ (𝓕⁻φ) • v = ∫ φ • (𝓕⁻v)`
  for a Schwartz test function `φ` and an `L¹` function `v` (the library has it for
  two Schwartz functions, and in `VectorFourier` generality for Fourier integrals;
  here it is specialized to the inverse Fourier transform on `E`);
* `fourierInv_toTemperedDistribution_of_L1` — on tempered distributions,
  `𝓕⁻` of an `L¹` function is the `L∞` function `Lp.fourierTransformInv v`;
* `norm_fourierTransformInv_le` — the bound `‖𝓕⁻v‖_∞ ≤ ‖v‖₁`;
* `sobolev_exists_boundedContinuous_rep` — the assembled statement: every
  `f ∈ H^s` with `s > d/2` is represented by a bounded continuous function.
-/

import Mathlib.Analysis.Distribution.Sobolev

open FourierTransform TemperedDistribution MeasureTheory ENNReal
open scoped SchwartzMap BoundedContinuousFunction RealInnerProductSpace

namespace NSFoundations

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Pairing identity for the inverse Fourier transform: a Schwartz function against
an `L¹` function. -/
theorem integral_fourierInv_smul_L1 (φ : 𝓢(E, ℂ)) (v : Lp F 1 (volume : Measure E)) :
    ∫ x, (𝓕⁻ φ) x • (v : E → F) x = ∫ x, φ x • (𝓕⁻ (v : E → F)) x := by
  have hL : Continuous fun p : E × E ↦ (-innerₗ E) p.1 p.2 := by
    have heq : (fun p : E × E ↦ (-innerₗ E) p.1 p.2) = fun p ↦ -(inner ℝ p.1 p.2) := by
      funext p
      simp only [LinearMap.neg_apply, innerₗ_apply_apply]
    rw [heq]
    exact continuous_inner.neg
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (μ := (volume : Measure E)) (ν := (volume : Measure E))
    (L := -innerₗ E) (f := (φ : E → ℂ)) (g := (v : E → F))
    Real.continuous_fourierChar hL φ.integrable
    (MeasureTheory.L1.integrable_coeFn v)
  have hpt1 : ∀ ξ : E, VectorFourier.fourierIntegral Real.fourierChar volume
        (-innerₗ E) (φ : E → ℂ) ξ = (𝓕⁻ φ) ξ := by
    intro ξ
    have hcoe : (𝓕⁻ φ) ξ = 𝓕⁻ (φ : E → ℂ) ξ := congrFun (SchwartzMap.fourierInv_coe φ) ξ
    rw [hcoe]
    rfl
  have hflip : (-innerₗ E).flip = -innerₗ E := by
    ext a b
    simp only [LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply_apply]
    rw [real_inner_comm]
  have hpt2 : ∀ x : E, VectorFourier.fourierIntegral Real.fourierChar volume
        (-innerₗ E).flip (v : E → F) x = 𝓕⁻ (v : E → F) x := by
    intro x
    rw [Real.fourierInv_eq]
    show (∫ ξ : E, Real.fourierChar (-((-innerₗ E).flip ξ x)) • (v : E → F) ξ)
        = ∫ ξ : E, Real.fourierChar (inner ℝ ξ x) • (v : E → F) ξ
    apply integral_congr_ae
    filter_upwards with ξ
    rw [hflip]
    simp only [LinearMap.neg_apply, innerₗ_apply_apply, neg_neg]
  simp only [hpt1, hpt2] at key
  exact key

/-- On tempered distributions, the inverse Fourier transform of an `L¹` function is
represented by the bounded continuous function `Lp.fourierTransformInv v`
(embedded through `L∞`). -/
theorem fourierInv_toTemperedDistribution_of_L1 (v : Lp F 1 (volume : Measure E)) :
    𝓕⁻ (v : 𝓢'(E, F))
      = ((Real.Lp.fourierTransformInv v).memLp_top.toLp _
          (μ := (volume : Measure E)) : Lp F ∞ (volume : Measure E)) := by
  ext φ
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  have hae : (∫ x, φ x • ((Real.Lp.fourierTransformInv v).memLp_top.toLp _
        (μ := (volume : Measure E)) : Lp F ∞ (volume : Measure E)) x)
      = ∫ x, φ x • (Real.Lp.fourierTransformInv v : E → F) x := by
    apply integral_congr_ae
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp
      (Real.Lp.fourierTransformInv v).memLp_top] with x hx
    rw [hx]
  rw [hae, Real.Lp.coe_fourierTransformInv]
  exact integral_fourierInv_smul_L1 φ v

/-- The sup bound for the inverse Fourier transform of an `L¹` function. -/
theorem norm_fourierTransformInv_le (v : Lp F 1 (volume : Measure E)) :
    ‖Real.Lp.fourierTransformInv v‖ ≤ ‖v‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr
  intro x
  rw [Real.Lp.fourierTransformInv_apply, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [Circle.norm_smul]
  exact le_of_eq (MeasureTheory.L1.norm_eq_integral_norm v).symm

/-- **Sobolev embedding, assembly step.** If `f ∈ H^s` with `s > d/2`, then `f` is
represented by a bounded continuous function. The representing function is
`𝓕⁻` of the `L¹` representative of `𝓕 f` provided by `MemSobolev.fourier_memL1`,
and its sup norm is bounded by the `L¹` norm of that representative. -/
theorem sobolev_exists_boundedContinuous_rep {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) :
    ∃ g : E →ᵇ F, ∃ v : Lp F 1 (volume : Measure E),
      𝓕 f = (v : 𝓢'(E, F)) ∧ ‖g‖ ≤ ‖v‖ ∧
        f = ((g.memLp_top.toLp _ (μ := (volume : Measure E)) :
          Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) := by
  obtain ⟨v, hv⟩ := hf.fourier_memL1 hs
  refine ⟨Real.Lp.fourierTransformInv v, v, hv, norm_fourierTransformInv_le v, ?_⟩
  calc f = 𝓕⁻ (𝓕 f) := (FourierTransform.fourierInv_fourier_eq f).symm
    _ = 𝓕⁻ (v : 𝓢'(E, F)) := by rw [hv]
    _ = _ := fourierInv_toTemperedDistribution_of_L1 v

end NSFoundations
