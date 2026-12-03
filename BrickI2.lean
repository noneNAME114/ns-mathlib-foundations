/-
Brick (i), phase 2: quantitative bounds, the Fourier-side norm identity, and the
first step towards higher order.

Contents:
* `memLp_weight` / `memLp_weight_complex` — the weight `(1 + ‖ξ‖²)^{-s/2}` is in
  `L²` for `2s > dim E`. This is the Cauchy–Schwarz input of
  `MemSobolev.fourier_memL1`, extracted from the library proof, where the
  estimate is used internally but not exposed.
* `sobolevEmbeddingConst` — the embedding constant: the `L²` norm of that weight.
* `smulLeftCLM_fourier_sobolevRep` — the distribution `(1 + ‖ξ‖²)^{s/2} • 𝓕 f` is
  represented by the `L²` Fourier transform of the Bessel representative of `f`.
* `norm_sobolevSpace_eq_fourier` — Plancherel form of the `H^s` norm.
* `MemSobolev.fourier_memL1_with_bound` — `fourier_memL1` with the explicit bound
  `‖v‖₁ ≤ C(s) * ‖f‖_{H^s}`.
* `sobolev_boundedContinuous_rep_with_bound` — the phase-1 assembly theorem with
  the quantitative bound `‖g‖ ≤ C(s) * ‖x‖` for `x : SobolevSpace s`.
* `sobolevLineDeriv` — the directional derivative as a linear map
  `SobolevSpace s → SobolevSpace (s - 1)` (the `k = 1` first step of brick (i)),
  with its bounded-continuous-representative corollary.
* `fourierMultiplierCLM_lp_le` — an `L²` bound for Fourier multipliers with
  bounded symbol, proved through Plancherel (the library only has the
  membership version `MemSobolev.fourierMultiplierCLM_of_bounded`).
* `norm_sobolevLineDeriv_le` — the operator bound
  `‖∂_{m} x‖_{H^{s-1}} ≤ 2π * ‖m‖ * ‖x‖_{H^s}`.
-/

import Brick0b
import BrickI

open FourierTransform TemperedDistribution MeasureTheory ENNReal
open scoped SchwartzMap BoundedContinuousFunction LineDeriv Real

namespace NSFoundations

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The weight `ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2)` belongs to `L²` when `2 * s > dim E`.
This is the Cauchy–Schwarz input of `MemSobolev.fourier_memL1`, extracted from
the library proof where it is only used internally. -/
theorem memLp_weight {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    MemLp (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-s / 2)) 2 (volume : Measure E) := by
  constructor
  · have htg : (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-s / 2)).HasTemperateGrowth := by
      fun_prop
    exact htg.1.continuous.aestronglyMeasurable
  · rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    suffices h : ∫⁻ a : E, ENNReal.ofReal ‖(1 + ‖a‖ ^ 2) ^ (-s)‖ < ⊤ from by
      norm_cast
      simp_rw [ofReal_norm] at h
      simp_rw [← enorm_pow]
      convert h
      rw [← Real.rpow_mul_natCast (by positivity)]
      simp
    apply ((integrable_rpow_neg_one_add_norm_sq hs).congr _).lintegral_lt_top
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_eq_self.mpr (by positivity)]
    congr
    ring

/-- The complex weight `ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2)` belongs to `L²`. -/
theorem memLp_weight_complex {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    MemLp (fun x : E ↦ Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ)) 2
      (volume : Measure E) :=
  (memLp_weight hs).ofReal

/-- The Sobolev embedding constant: the `L²` norm of the weight
`(1 + ‖ξ‖²)^{-s/2}`. This is the constant produced by the Cauchy–Schwarz step
inside `MemSobolev.fourier_memL1`. -/
noncomputable def sobolevEmbeddingConst {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) : ℝ :=
  ‖(memLp_weight_complex hs).toLp‖

/-- The distribution `(1 + ‖ξ‖ ^ 2) ^ (s / 2) • 𝓕 f` is represented by the `L²`
Fourier transform of the Bessel representative of `f`. -/
theorem smulLeftCLM_fourier_sobolevRep {s : ℝ} {f : 𝓢'(E, F)}
    (hf : MemSobolev s 2 f) :
    smulLeftCLM F (fun x ↦ ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ)) (𝓕 f)
      = ((𝓕 (sobolevRep hf) : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
  rw [← MeasureTheory.Lp.fourier_toTemperedDistribution_eq, ← sobolevRep_spec hf,
    fourier_besselPotential_eq_smulLeftCLM_fourier_apply]

/-- **Plancherel form of the `H^s` norm.** The `SobolevSpace` norm of `x` equals
the `L²` norm of `𝓕 (sobolevRep x.mem)`. Combined with
`smulLeftCLM_fourier_sobolevRep` (which identifies `𝓕 (sobolevRep x.mem)` as the
representative of `(1 + ‖ξ‖²)^{s/2} • 𝓕 x`), this says that the `H^s` norm is the
Fourier-side weighted `L²` norm `‖(1 + ‖ξ‖²)^{s/2} • 𝓕 x‖₂`. -/
theorem norm_sobolevSpace_eq_fourier {s : ℝ} (x : SobolevSpace (E := E) (F := F) s) :
    ‖x‖ = ‖𝓕 (sobolevRep x.mem)‖ := by
  rw [norm_sobolevSpace]
  show ‖sobolevRep x.mem‖ = ‖𝓕 (sobolevRep x.mem)‖
  exact (MeasureTheory.Lp.norm_fourier_eq _).symm

/-- `MemSobolev.fourier_memL1` with an explicit bound: the `L¹` representative
`v` of `𝓕 f` can be chosen with `‖v‖₁ ≤ sobolevEmbeddingConst hs * ‖f‖_{H^s}`,
where `‖f‖_{H^s}` is the `L²` norm of the Bessel representative (the
`SobolevSpace` norm). The proof follows the library proof of
`MemSobolev.fourier_memL1`, with the canonical choice
`u = 𝓕 (sobolevRep hf)` for the `L²` function in
`memSobolev_iff_exists_smulLeftCLM_fourier`, and tracks the norm through the
Hölder step `Lp.norm_smul_le`. -/
theorem MemSobolev.fourier_memL1_with_bound {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) :
    ∃ v : Lp F 1 (volume : Measure E), 𝓕 f = (v : 𝓢'(E, F)) ∧
      ‖v‖ ≤ sobolevEmbeddingConst hs * ‖sobolevRep hf‖ := by
  have hsmul : smulLeftCLM F (fun x ↦ ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ)) (𝓕 f)
      = ((𝓕 (sobolevRep hf) : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) :=
    smulLeftCLM_fourier_sobolevRep hf
  have hw : MemLp (fun x : E ↦ Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ)) 2
      (volume : Measure E) := memLp_weight_complex hs
  refine ⟨hw.toLp • 𝓕 (sobolevRep hf), ?_, ?_⟩
  · rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq]
    · rw [← hsmul, smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop)]
      convert! (smulLeftCLM_const 1 (𝓕 f)).symm using 1
      · simp
      · congr
        ext x
        rw [Pi.mul_apply]
        norm_cast
        rw [← Real.rpow_add (by positivity)]
        ring_nf
        simp
    · fun_prop
  · refine (MeasureTheory.Lp.norm_smul_le _ _).trans ?_
    rw [MeasureTheory.Lp.norm_fourier_eq]
    exact le_rfl

/-- **Sobolev embedding, quantitative form.** If `2 * s > dim E`, every element
`x` of `SobolevSpace s` is represented by a bounded continuous function `g` with
`‖g‖ ≤ sobolevEmbeddingConst hs * ‖x‖`. -/
theorem sobolev_boundedContinuous_rep_with_bound {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (x : SobolevSpace (E := E) (F := F) s) :
    ∃ g : E →ᵇ F, ‖g‖ ≤ sobolevEmbeddingConst hs * ‖x‖ ∧
      x.val = ((g.memLp_top.toLp _ (μ := (volume : Measure E)) :
        Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) := by
  obtain ⟨v, hv, hvbound⟩ := MemSobolev.fourier_memL1_with_bound hs x.mem
  have hnorm : ‖sobolevRep x.mem‖ = ‖x‖ := (norm_sobolevSpace s x).symm
  refine ⟨Real.Lp.fourierTransformInv v, ?_, ?_⟩
  · refine (norm_fourierTransformInv_le v).trans (hvbound.trans ?_)
    rw [hnorm]
  · calc x.val = 𝓕⁻ (𝓕 x.val) := (FourierTransform.fourierInv_fourier_eq _).symm
      _ = 𝓕⁻ (v : 𝓢'(E, F)) := by rw [hv]
      _ = _ := fourierInv_toTemperedDistribution_of_L1 v

/-- The directional derivative along `m` as a linear map
`SobolevSpace s → SobolevSpace (s - 1)`: the derivative lowers the Sobolev
order by one. Membership of the derivative is `MemSobolev.lineDerivOp` from
Mathlib. This is the first step of the `k = 1` case of brick (i). -/
noncomputable def sobolevLineDeriv (s : ℝ) (m : E) :
    SobolevSpace (E := E) (F := F) s →ₗ[ℂ] SobolevSpace (E := E) (F := F) (s - 1) :=
  LinearMap.codRestrict (sobolevSubmodule (s - 1))
    ((LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, F) m).toLinearMap.comp (sobolevSubmodule s).subtype)
    (fun x ↦ by
      show MemSobolev (s - 1) 2 (LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, F) m x.1)
      rw [LineDeriv.lineDerivOpCLM_apply]
      exact MemSobolev.lineDerivOp x.2)

theorem sobolevLineDeriv_apply_val {s : ℝ} (m : E)
    (x : SobolevSpace (E := E) (F := F) s) :
    (sobolevLineDeriv s m x).val = ∂_{m} x.val := rfl

/-- If moreover `2 * (s - 1) > dim E`, the derivative `∂_{m} x` is represented by
a bounded continuous function, with the quantitative bound of order `s - 1`
applied to `‖∂_{m} x‖_{H^{s-1}}`. -/
theorem sobolevLineDeriv_boundedContinuous_rep {s : ℝ} (m : E)
    (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - 1)) (x : SobolevSpace (E := E) (F := F) s) :
    ∃ g : E →ᵇ F, ‖g‖ ≤ sobolevEmbeddingConst hs * ‖sobolevLineDeriv s m x‖ ∧
      (∂_{m} x.val) = ((g.memLp_top.toLp _ (μ := (volume : Measure E)) :
        Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) := by
  obtain ⟨g, hg, hrep⟩ := sobolev_boundedContinuous_rep_with_bound hs
    (sobolevLineDeriv s m x)
  exact ⟨g, hg, (sobolevLineDeriv_apply_val m x).symm.trans hrep⟩

theorem sobolevRepMap_apply {s : ℝ} (x : SobolevSpace (E := E) (F := F) s) :
    sobolevRepMap s x = sobolevRep x.mem := rfl

/-- The `H^s` norm of `x` is the `L²` norm of its Bessel representative. -/
theorem norm_sobolevRep {s : ℝ} (x : SobolevSpace (E := E) (F := F) s) :
    ‖sobolevRep x.mem‖ = ‖x‖ := by
  rw [← sobolevRepMap_apply x, ← norm_sobolevSpace]

/-- An `L²` bound for a Fourier multiplier with bounded symbol, proved through
Plancherel: if `‖ψ ξ‖ ≤ C` for all `ξ`, then `fourierMultiplierCLM F ψ` sends
the `L²` function `u` to an `L²` function `u'` with `‖u'‖ ≤ C * ‖u‖`. (The
library only has the membership version
`MemSobolev.fourierMultiplierCLM_of_bounded`, with no norm bound.) -/
theorem fourierMultiplierCLM_lp_le {ψ : E → ℂ} (hψ : ψ.HasTemperateGrowth)
    {C : ℝ} (hC : ∀ ξ, ‖ψ ξ‖ ≤ C) (u : Lp F 2 (volume : Measure E)) :
    ∃ u' : Lp F 2 (volume : Measure E),
      fourierMultiplierCLM F ψ (u : 𝓢'(E, F)) = (u' : 𝓢'(E, F)) ∧
      ‖u'‖ ≤ C * ‖u‖ := by
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hψLp : MemLp ψ ∞ (volume : Measure E) :=
    (BoundedContinuousFunction.ofNormedAddCommGroup ψ hψ.1.continuous C hC).memLp_top
  have hw_norm : ‖hψLp.toLp _‖ ≤ C := by
    rw [MeasureTheory.Lp.norm_toLp]
    have hb : eLpNorm ψ ∞ volume ≤ ENNReal.ofReal C := by
      have h := eLpNorm_le_of_ae_bound (p := ∞) (μ := volume) (f := ψ) (C := C)
        (Filter.Eventually.of_forall hC)
      simpa using h
    have h2 := (ENNReal.toReal_le_toReal hψLp.2.ne ENNReal.ofReal_ne_top).mpr hb
    rwa [ENNReal.toReal_ofReal hC0] at h2
  refine ⟨𝓕⁻ (hψLp.toLp _ • 𝓕 u), ?_, ?_⟩
  · calc fourierMultiplierCLM F ψ (u : 𝓢'(E, F))
        = 𝓕⁻ (smulLeftCLM F ψ (𝓕 (u : 𝓢'(E, F)))) := by
          rw [fourierMultiplierCLM_apply]
      _ = 𝓕⁻ (smulLeftCLM F ψ ((𝓕 u : Lp F 2 (volume : Measure E)) : 𝓢'(E, F))) := by
          rw [MeasureTheory.Lp.fourier_toTemperedDistribution_eq]
      _ = 𝓕⁻ ((hψLp.toLp _ • 𝓕 u : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) :=
          congrArg 𝓕⁻ (MeasureTheory.Lp.toTemperedDistribution_smul_eq hψ hψLp (𝓕 u)).symm
      _ = ((𝓕⁻ (hψLp.toLp _ • 𝓕 u) : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) :=
          MeasureTheory.Lp.fourierInv_toTemperedDistribution_eq _
  · calc ‖𝓕⁻ (hψLp.toLp _ • 𝓕 u)‖ = ‖hψLp.toLp _ • 𝓕 u‖ :=
          (MeasureTheory.Lp.fourierTransformₗᵢ E F).symm.norm_map _
      _ ≤ ‖hψLp.toLp _‖ * ‖𝓕 u‖ := MeasureTheory.Lp.norm_smul_le _ _
      _ = ‖hψLp.toLp _‖ * ‖u‖ := by rw [MeasureTheory.Lp.norm_fourier_eq]
      _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _)

/-- The `H^{s-1}` norm of the directional derivative:
`‖∂_{m} x‖_{H^{s-1}} ≤ 2π * ‖m‖ * ‖x‖_{H^s}`. On the Fourier side,
`besselPotential (-1) (∂_{m} f)` is `(2πi)` times a Fourier multiplier with
symbol `ξ ↦ ⟨ξ, m⟩ (1 + ‖ξ‖²)^{-1/2}`, which is bounded by `‖m‖` (the estimate
is the one from the library proof of `MemSobolev.lineDerivOp`), and
`fourierMultiplierCLM_lp_le` bounds that multiplier on `L²`. -/
theorem norm_sobolevLineDeriv_le {s : ℝ} (m : E) (x : SobolevSpace (E := E) (F := F) s) :
    ‖sobolevLineDeriv s m x‖ ≤ (2 * π) * ‖m‖ * ‖x‖ := by
  have hψbound : ∀ ξ : E,
      ‖Complex.ofReal (inner ℝ ξ m * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ))‖ ≤ ‖m‖ := by
    intro ξ
    apply le_of_sq_le_sq _ (by positivity)
    simp only [Complex.ofReal_mul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow]
    have h₁ : |(1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)| ^ 2 = (1 + ‖ξ‖ ^ 2)⁻¹ := by
      field_simp
      norm_cast
      rw [Real.rpow_neg (by positivity), sq_abs, inv_pow]
      field_simp
      calc
        _ = ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; simp
        _ = _ := by simp
    have h₂ : |inner ℝ ξ m| ^ 2 ≤ ‖m‖ ^ 2 * (1 + ‖ξ‖ ^ 2) := by
      grw [abs_real_inner_le_norm]
      rw [mul_pow, mul_comm]
      gcongr
      simp
    grw [h₁, h₂]
    apply le_of_eq
    field_simp
  obtain ⟨u', hu', hu'bound⟩ := fourierMultiplierCLM_lp_le
    (ψ := fun ξ ↦ Complex.ofReal (inner ℝ ξ m * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)))
    (by fun_prop) hψbound (sobolevRep x.mem)
  have hcomm : besselPotential E F s (fourierMultiplierCLM F
        (fun ξ ↦ Complex.ofReal (inner ℝ ξ m * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ))) x.val)
      = fourierMultiplierCLM F
        (fun ξ ↦ Complex.ofReal (inner ℝ ξ m * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)))
        (besselPotential E F s x.val) := by
    rw [besselPotential,
      fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop),
      fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
    rw [mul_comm (fun ξ ↦ Complex.ofReal (inner ℝ ξ m * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)))]
  have hcalc : besselPotential E F (s - 1) (∂_{m} x.val)
      = ((2 * π * Complex.I) • u' : Lp F 2 (volume : Measure E)) := by
    have h1 : besselPotential E F (s - 1) (∂_{m} x.val)
        = besselPotential E F s (besselPotential E F (-1) (∂_{m} x.val)) := by
      rw [besselPotential_besselPotential_apply]
      congr 1
      ring
    rw [h1, besselPotential_neg_one_lineDerivOp_eq, map_smul, hcomm, sobolevRep_spec x.mem,
      hu']
    exact (map_smul (MeasureTheory.Lp.toTemperedDistributionCLM F (volume : Measure E) 2)
      (2 * π * Complex.I) u').symm
  have hrep_eq : sobolevRep (sobolevLineDeriv s m x).mem
      = (2 * π * Complex.I) • u' := by
    apply lp_toTemperedDistributionCLM_injective (F := F)
    simp only [MeasureTheory.Lp.toTemperedDistributionCLM_apply]
    rw [← sobolevRep_spec, sobolevLineDeriv_apply_val]
    exact hcalc
  calc ‖sobolevLineDeriv s m x‖ = ‖sobolevRep (sobolevLineDeriv s m x).mem‖ :=
        (norm_sobolevRep _).symm
    _ = ‖(2 * π * Complex.I) • u'‖ := by rw [hrep_eq]
    _ = (2 * π) * ‖u'‖ := by
        rw [norm_smul]
        congr 1
        simp [Complex.norm_I, abs_of_pos Real.pi_pos]
    _ ≤ (2 * π) * (‖m‖ * ‖sobolevRep x.mem‖) :=
        mul_le_mul_of_nonneg_left hu'bound (by positivity)
    _ = (2 * π) * ‖m‖ * ‖x‖ := by rw [norm_sobolevRep]; ring

end NSFoundations
