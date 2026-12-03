import Brick0a2
import BrickII
import Mathlib.Analysis.Fourier.Convolution

/-!
# Brick (iii): the `H^s` product estimate and the Leray projector

Phase 1 of the third brick of the NS Mathlib foundations project.

* **Part (a) — product estimate.** For `s > (finrank ℝ E) / 2`, the Sobolev
  space `SobolevSpace s` of scalar (`ℂ`-valued) fields is a Banach algebra:
  `sobolevMulCLM` is a continuous bilinear product with the explicit constant
  `sobolevMulConst hs = 2 ^ (s + 1) * sobolevEmbeddingConst hs`.
  The product is defined on the Fourier side (weighted convolution of the
  `L¹` representatives `sobolevL1Rep`) and is characterized by
  `sobolevL1Rep_sobolevMul`: it is the continuous extension of the pointwise
  product of the bounded-continuous representatives of brick (i).
  The analytic core is Peetre's inequality plus the endpoint Young (1,1,1)
  and Minkowski inequalities of brick 0a — no general-exponent Young is used.

* **Part (b) — Leray projector.** For vector fields, the Fourier multiplier
  with symbol `P(ξ) = I - ξ ξᵀ / ‖ξ‖²` (with `P(0) = id` forced by the
  formula, a measure-zero convention) is packaged as a continuous linear map
  `lerayProj s` on every `SobolevSpace s` of vector fields: norm `≤ 1`,
  idempotent, with range exactly the divergence-free fields.
  The symbol is not smooth at `0`, so the distribution-level multiplier
  machine does not apply; the operator is built on the `L²` side via
  Plancherel and transported through `sobolevLinearIsometryEquiv`.
-/

open FourierTransform TemperedDistribution MeasureTheory ENNReal
open scoped Convolution
open scoped SchwartzMap

namespace NSFoundations

section Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The `L¹` representative of `𝓕 x`

For `s > dim E / 2` and `x : H^s` (scalar-valued, `F = ℂ`), the Fourier
transform `𝓕 x` is represented by the `L¹` function
`(1 + ‖ξ‖²)^{-s/2} • 𝓕 (sobolevRep x)`.  This is the `V` map of the product
estimate: pointwise multiplication on the bounded-continuous side corresponds,
under `𝓕⁻`, to convolution of these `L¹` representatives. -/

/-- The `L¹` representative of `𝓕 x` for `x : SobolevSpace s`, `s > dim E / 2`:
the inverse Bessel weight times the `L²` Fourier representative. -/
noncomputable def sobolevL1Rep {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x : SobolevSpace (E := E) (F := ℂ) s) : Lp ℂ 1 (volume : Measure E) :=
  (memLp_weight_complex hs).toLp •
    𝓕 (sobolevRep x.mem)

theorem sobolevL1Rep_fourier {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x : SobolevSpace (E := E) (F := ℂ) s) :
    𝓕 x.val = ((sobolevL1Rep hs x : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  show 𝓕 x.val = ((((memLp_weight_complex hs).toLp •
      𝓕 (sobolevRep x.mem) : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)))
  rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq]
  · rw [← smulLeftCLM_fourier_sobolevRep x.mem,
      smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop)]
    convert! (smulLeftCLM_const 1 (𝓕 x.val)).symm using 1
    · simp
    · congr
      ext ξ
      rw [Pi.mul_apply]
      norm_cast
      rw [← Real.rpow_add (by positivity)]
      ring_nf
      simp
  · fun_prop

theorem norm_sobolevL1Rep_le {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x : SobolevSpace (E := E) (F := ℂ) s) :
    ‖sobolevL1Rep hs x‖ ≤ sobolevEmbeddingConst hs * ‖x‖ := by
  refine (MeasureTheory.Lp.norm_smul_le _ _).trans ?_
  rw [MeasureTheory.Lp.norm_fourier_eq]
  exact le_rfl

/-- The pointwise formula for the `L¹` representative. -/
theorem sobolevL1Rep_coeFn {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x : SobolevSpace (E := E) (F := ℂ) s) :
    ⇑(sobolevL1Rep hs x)
      =ᵐ[volume] fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
        ⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E)) ξ := by
  have h1 : ⇑(sobolevL1Rep hs x)
      =ᵐ[volume] ⇑((memLp_weight_complex hs).toLp) •
        ⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E)) :=
    MeasureTheory.Lp.coeFn_lpSMul _ _
  refine (h1.trans
    (Filter.EventuallyEq.smul (memLp_weight_complex hs).coeFn_toLp
      (Filter.EventuallyEq.refl _ _))).mono
    fun ξ hξ ↦ ?_
  simp only [hξ, Pi.smul_apply, smul_eq_mul]

/-- The Bessel weight and its inverse cancel pointwise. -/
theorem sobolevWeight_mul_inv (s : ℝ) (ξ : E) :
    (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)
      = 1 := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2),
    show s / 2 + -s / 2 = (0 : ℝ) by ring, Real.rpow_zero, Complex.ofReal_one]

/-- The enorm of a nonnegative real cast to `ℂ` is `ofReal` of the number. -/
theorem enorm_ofReal_of_nonneg {w : ℝ} (hw : 0 ≤ w) :
    ‖((w : ℂ))‖ₑ = ENNReal.ofReal w := by
  rw [← ofReal_norm]
  congr 1
  simp [abs_of_nonneg hw]

/-- Multiplying the `L¹` representative by the Bessel weight recovers the
`L²` Fourier representative, a.e. -/
theorem weight_sobolevL1Rep {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x : SobolevSpace (E := E) (F := ℂ) s) :
    (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * ⇑(sobolevL1Rep hs x) ξ)
      =ᵐ[volume] ⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E)) := by
  refine (sobolevL1Rep_coeFn hs x).mono fun ξ hξ ↦ ?_
  simp only [hξ, ← mul_assoc, sobolevWeight_mul_inv, one_mul]

theorem sobolevL1Rep_add {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x y : SobolevSpace (E := E) (F := ℂ) s) :
    sobolevL1Rep hs (x + y) = sobolevL1Rep hs x + sobolevL1Rep hs y := by
  have hrep : sobolevRep (x + y).mem = sobolevRep x.mem + sobolevRep y.mem :=
    map_add (sobolevRepMap s) x y
  have hF : 𝓕 (sobolevRep (x + y).mem)
      = 𝓕 (sobolevRep x.mem) + 𝓕 (sobolevRep y.mem) := by
    rw [hrep]
    exact map_add (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ) _ _
  apply Lp.ext_iff.2
  have step : (⇑((memLp_weight_complex hs).toLp) •
        ⇑(𝓕 (sobolevRep (x + y).mem) : Lp ℂ 2 (volume : Measure E)))
      =ᵐ[volume] (⇑((memLp_weight_complex hs).toLp) •
          ⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E)))
        + (⇑((memLp_weight_complex hs).toLp) •
          ⇑(𝓕 (sobolevRep y.mem) : Lp ℂ 2 (volume : Measure E))) := by
    rw [hF]
    refine ((Lp.coeFn_add (𝓕 (sobolevRep x.mem)) (𝓕 (sobolevRep y.mem))).mono
      fun ξ hξ ↦ ?_)
    show ⇑((memLp_weight_complex hs).toLp) ξ •
        ⇑(𝓕 (sobolevRep x.mem) + 𝓕 (sobolevRep y.mem)) ξ
        = ⇑((memLp_weight_complex hs).toLp) ξ •
            ⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E)) ξ
          + ⇑((memLp_weight_complex hs).toLp) ξ •
            ⇑(𝓕 (sobolevRep y.mem) : Lp ℂ 2 (volume : Measure E)) ξ
    rw [hξ, Pi.add_apply]
    exact smul_add _ _ _
  exact ((MeasureTheory.Lp.coeFn_lpSMul ((memLp_weight_complex hs).toLp)
      (𝓕 (sobolevRep (x + y).mem))).trans step).trans
    (((MeasureTheory.Lp.coeFn_lpSMul ((memLp_weight_complex hs).toLp)
        (𝓕 (sobolevRep x.mem))).add
      (MeasureTheory.Lp.coeFn_lpSMul ((memLp_weight_complex hs).toLp)
        (𝓕 (sobolevRep y.mem)))).symm.trans
      (Lp.coeFn_add (sobolevL1Rep hs x) (sobolevL1Rep hs y)).symm)

theorem sobolevL1Rep_smul {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (c : ℂ) (x : SobolevSpace (E := E) (F := ℂ) s) :
    sobolevL1Rep hs (c • x) = c • sobolevL1Rep hs x := by
  have hrep : sobolevRep (c • x).mem = c • sobolevRep x.mem :=
    map_smul (sobolevRepMap s) c x
  have hF : 𝓕 (sobolevRep (c • x).mem) = c • 𝓕 (sobolevRep x.mem) := by
    rw [hrep]
    exact map_smul (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ) _ _
  apply Lp.ext_iff.2
  have step : (⇑((memLp_weight_complex hs).toLp) •
        ⇑(𝓕 (sobolevRep (c • x).mem) : Lp ℂ 2 (volume : Measure E)))
      =ᵐ[volume] c • ⇑(sobolevL1Rep hs x) := by
    have e1 : (⇑((memLp_weight_complex hs).toLp) •
          ⇑(𝓕 (sobolevRep (c • x).mem) : Lp ℂ 2 (volume : Measure E)))
        =ᵐ[volume] ⇑((memLp_weight_complex hs).toLp) •
          (c • ⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E))) := by
      rw [hF]
      have hrefl : (⇑((memLp_weight_complex hs).toLp) : E → ℂ)
          =ᵐ[volume] ⇑((memLp_weight_complex hs).toLp) :=
        Filter.EventuallyEq.refl _ _
      exact Filter.EventuallyEq.smul hrefl
        (Lp.coeFn_smul c (𝓕 (sobolevRep x.mem)))
    have e2 : (⇑((memLp_weight_complex hs).toLp) •
          (c • ⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E))))
        = c • (⇑((memLp_weight_complex hs).toLp) •
          ⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E))) := by
      funext ξ
      show (⇑((memLp_weight_complex hs).toLp) ξ) •
          (c • (⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E)) ξ))
        = c • ((⇑((memLp_weight_complex hs).toLp) ξ) •
          (⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E)) ξ))
      exact smul_comm _ _ _
    have e3 : (c • ⇑(sobolevL1Rep hs x))
        =ᵐ[volume] c • (⇑((memLp_weight_complex hs).toLp) •
          ⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E))) :=
      (MeasureTheory.Lp.coeFn_lpSMul ((memLp_weight_complex hs).toLp)
        (𝓕 (sobolevRep x.mem))).const_smul c
    exact e1.trans ((Filter.EventuallyEq.of_eq e2).trans e3.symm)
  exact ((MeasureTheory.Lp.coeFn_lpSMul ((memLp_weight_complex hs).toLp)
      (𝓕 (sobolevRep (c • x).mem))).trans step).trans
    (Lp.coeFn_smul c (sobolevL1Rep hs x)).symm

theorem sobolevL1Rep_injective {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    Function.Injective (sobolevL1Rep hs) := by
  intro x y hxy
  have hdist : 𝓕 x.val = 𝓕 y.val := by
    rw [sobolevL1Rep_fourier hs x, sobolevL1Rep_fourier hs y]
    exact congrArg (fun v : Lp ℂ 1 (volume : Measure E) ↦ (v : 𝓢'(E, ℂ))) hxy
  have hval : x.val = y.val := by
    have h := congrArg (fun u : 𝓢'(E, ℂ) ↦ 𝓕⁻ u) hdist
    rwa [FourierTransform.fourierInv_fourier_eq,
      FourierTransform.fourierInv_fourier_eq] at h
  exact SobolevSpace.ext hval

/-! ### Pointwise estimates -/

/-- **Peetre's inequality**: for `0 ≤ s`,
`(1 + ‖ξ‖²)^{s/2} ≤ 2^s ((1 + ‖ξ - t‖²)^{s/2} + (1 + ‖t‖²)^{s/2})`. -/
theorem peetre_le {s : ℝ} (hs : 0 ≤ s) (ξ t : E) :
    (1 + ‖ξ‖ ^ 2) ^ (s / 2)
      ≤ 2 ^ s * ((1 + ‖ξ - t‖ ^ 2) ^ (s / 2) + (1 + ‖t‖ ^ 2) ^ (s / 2)) := by
  have hnorm : ‖ξ‖ ^ 2 ≤ 2 * ‖ξ - t‖ ^ 2 + 2 * ‖t‖ ^ 2 := by
    have h1 : ‖ξ‖ ≤ ‖ξ - t‖ + ‖t‖ := by
      conv_lhs => rw [← sub_add_cancel ξ t]
      exact norm_add_le _ _
    nlinarith [sq_nonneg (‖ξ - t‖ - ‖t‖),
      mul_le_mul h1 h1 (norm_nonneg ξ) (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      norm_nonneg (ξ - t), norm_nonneg t]
  have hbase : (1 : ℝ) + ‖ξ‖ ^ 2 ≤ 2 * ((1 + ‖ξ - t‖ ^ 2) + (1 + ‖t‖ ^ 2)) := by
    linarith
  have hmax : ((1 + ‖ξ - t‖ ^ 2) + (1 + ‖t‖ ^ 2)) ^ (s / 2)
      ≤ 2 ^ (s / 2) * ((1 + ‖ξ - t‖ ^ 2) ^ (s / 2) + (1 + ‖t‖ ^ 2) ^ (s / 2)) := by
    rcases le_total ((1 : ℝ) + ‖ξ - t‖ ^ 2) (1 + ‖t‖ ^ 2) with h | h
    · refine (Real.rpow_le_rpow (by positivity)
        (show (1 + ‖ξ - t‖ ^ 2) + (1 + ‖t‖ ^ 2) ≤ 2 * (1 + ‖t‖ ^ 2) by linarith)
        (by positivity)).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg (by norm_num) _)
    · refine (Real.rpow_le_rpow (by positivity)
        (show (1 + ‖ξ - t‖ ^ 2) + (1 + ‖t‖ ^ 2) ≤ 2 * (1 + ‖ξ - t‖ ^ 2) by linarith)
        (by positivity)).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      rw [add_comm ((1 + ‖ξ - t‖ ^ 2) ^ (s / 2)) ((1 + ‖t‖ ^ 2) ^ (s / 2))]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg (by norm_num) _)
  have hsplit : ((2 : ℝ) * ((1 + ‖ξ - t‖ ^ 2) + (1 + ‖t‖ ^ 2))) ^ (s / 2)
      ≤ 2 ^ s * ((1 + ‖ξ - t‖ ^ 2) ^ (s / 2) + (1 + ‖t‖ ^ 2) ^ (s / 2)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    refine (mul_le_mul_of_nonneg_left hmax
      (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show s / 2 + s / 2 = s by ring]
  exact (Real.rpow_le_rpow (by positivity) hbase (by positivity)).trans hsplit

/-- The convolution of two functions is pointwise bounded by the lintegral of
the product of the enorms.  Unconditional (no integrability needed). -/
theorem enorm_convolution_le (f g : E → ℂ) (x : E) :
    ‖(f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) x‖ₑ
      ≤ ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂(volume : Measure E) := by
  show ‖∫ t, (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x - t))
      ∂(volume : Measure E)‖ₑ ≤ _
  calc ‖∫ t, (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x - t))
        ∂(volume : Measure E)‖ₑ
      = ENNReal.ofReal ‖∫ t, (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x - t))
          ∂(volume : Measure E)‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (∫⁻ t, ENNReal.ofReal
          ‖(ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x - t))‖
          ∂(volume : Measure E)).toReal :=
        ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)
    _ ≤ ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂(volume : Measure E) :=
        le_trans ENNReal.ofReal_toReal_le
          (lintegral_mono_ae (Filter.Eventually.of_forall fun t => by
            rw [ContinuousLinearMap.mul_apply', norm_mul,
              ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]))

/-! ### `eLpNorm` manipulation lemmas (ℝ≥0∞-valued functions) -/

/-- Pulling a constant factor out of an `eLpNorm` at `p = 2`, for
ℝ≥0∞-valued functions. -/
theorem eLpNorm_const_mul_two (c : ℝ≥0∞) {H : E → ℝ≥0∞}
    (hH : AEMeasurable H (volume : Measure E)) :
    eLpNorm (fun ξ ↦ c * H ξ) 2 (volume : Measure E)
      = c * eLpNorm H 2 (volume : Measure E) := by
  calc eLpNorm (fun ξ ↦ c * H ξ) 2 (volume : Measure E)
      = (∫⁻ ξ, (c * H ξ) ^ (2 : ℝ) ∂(volume : Measure E)) ^ (1 / 2 : ℝ) :=
        eLpNorm_two_eq _ _
    _ = (c ^ (2 : ℝ) * ∫⁻ ξ, H ξ ^ (2 : ℝ) ∂(volume : Measure E)) ^ (1 / 2 : ℝ) := by
        congr 1
        rw [← lintegral_const_mul'' _ (hH.pow_const 2)]
        refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        show (c * H ξ) ^ (2 : ℝ) = c ^ (2 : ℝ) * (H ξ) ^ (2 : ℝ)
        exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)
    _ = c * (∫⁻ ξ, H ξ ^ (2 : ℝ) ∂(volume : Measure E)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 1
        rw [← ENNReal.rpow_mul]
        norm_num
    _ = c * eLpNorm H 2 (volume : Measure E) := by rw [eLpNorm_two_eq]

/-- Translation invariance of `eLpNorm` at `p = 2`, for ℝ≥0∞-valued
functions. -/
theorem eLpNorm_enorm_sub (G : E → ℝ≥0∞) (t : E) :
    eLpNorm (fun ξ ↦ G (ξ - t)) 2 (volume : Measure E)
      = eLpNorm G 2 (volume : Measure E) := by
  rw [eLpNorm_two_eq, eLpNorm_two_eq,
    lintegral_sub_right_eq_self (fun u ↦ G u ^ (2 : ℝ)) t]

/-- The lintegral is invariant under the involution `t ↦ ξ - t`. -/
theorem lintegral_sub_left_eq_self (K : E → ℝ≥0∞) (ξ : E) :
    (∫⁻ u, K (ξ - u) ∂(volume : Measure E)) = ∫⁻ v, K v ∂(volume : Measure E) := by
  have h1 : (∫⁻ u, K (ξ - u) ∂(volume : Measure E))
      = ∫⁻ v, K (-v) ∂(volume : Measure E) := by
    have hpt : (fun u ↦ K (ξ - u)) = (fun u ↦ (fun v ↦ K (-v)) (u - ξ)) :=
      funext fun u ↦ by
        congr 1
        exact (neg_sub u ξ).symm
    rw [hpt]
    exact lintegral_sub_right_eq_self (μ := (volume : Measure E)) (fun v ↦ K (-v)) ξ
  rw [h1]
  exact (Measure.measurePreserving_neg (volume : Measure E)).lintegral_comp_emb
    measurableEmbedding_neg K

/-- For an `Lp` element, `eLpNorm` of its coercion is `ofReal` of its norm. -/
theorem eLpNorm_coe_Lp {p : ℝ≥0∞} (U : Lp ℂ p (volume : Measure E)) :
    eLpNorm (⇑U) p (volume : Measure E) = ENNReal.ofReal ‖U‖ := by
  rw [MeasureTheory.Lp.norm_def]
  exact (ENNReal.ofReal_toReal (ne_of_lt (Lp.memLp U).2)).symm

/-! ### The majorant bound -/

/-- The weighted density of a Fourier-side function: `(1 + ‖u‖²)^{s/2} |f u|`
as an `ℝ≥0∞` value.  For `f = ⇑(sobolevL1Rep hs y)` this is a.e. `‖𝓕 (rep y)‖ₑ`. -/
noncomputable def sobolevWeightedDensity (s : ℝ) (f : E → ℂ) (u : E) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ‖u‖ ^ 2) ^ (s / 2)) * ‖f u‖ₑ

/-- First majorant: the Bessel weight lands on the second convolution factor. -/
noncomputable def sobolevMajorant₁ (s : ℝ) (f g : E → ℂ) (t ξ : E) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ s) * (‖f t‖ₑ * sobolevWeightedDensity s g (ξ - t))

/-- Second majorant: after the substitution `u = ξ - t`, the Bessel weight
lands on the first convolution factor. -/
noncomputable def sobolevMajorant₂ (s : ℝ) (f g : E → ℂ) (u ξ : E) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ s) * (sobolevWeightedDensity s f (ξ - u) * ‖g u‖ₑ)

/-- The explicit constant in the `H^s` product estimate:
`2^{s+1}` times the Sobolev embedding constant. -/
noncomputable def sobolevMulConst {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) : ℝ :=
  2 ^ (s + 1) * sobolevEmbeddingConst hs

/-- **The majorant bound.**  The weighted convolution
`ξ ↦ (1 + ‖ξ‖²)^{s/2} (V x ⋆ V y)(ξ)` lies in `L²` with
`eLpNorm ≤ sobolevMulConst hs * ‖x‖ * ‖y‖` (as an `ℝ≥0∞` bound via `ofReal`).
This is the analytic heart of the product estimate: Peetre's inequality splits
the weight onto the two convolution factors; the first piece is estimated by
Minkowski (`L¹ × L²`), the second after the substitution `u = ξ - t`. -/
theorem sobolevMulData_eLpNorm_le {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x y : SobolevSpace (E := E) (F := ℂ) s) :
    eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
      * (⇑(sobolevL1Rep hs x) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)]
          ⇑(sobolevL1Rep hs y)) ξ) 2 (volume : Measure E)
      ≤ ENNReal.ofReal (sobolevMulConst hs * ‖x‖ * ‖y‖) := by
  have hs0 : 0 ≤ s := by
    have hnn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
    linarith
  -- The weighted densities are a.e. the enorms of the `L²` Fourier representatives.
  have hY : (fun u ↦ ‖⇑(𝓕 (sobolevRep y.mem) : Lp ℂ 2 (volume : Measure E)) u‖ₑ)
      =ᵐ[volume] sobolevWeightedDensity s (⇑(sobolevL1Rep hs y)) := by
    refine ((weight_sobolevL1Rep hs y).symm.mono fun u hu ↦ ?_)
    simp only [sobolevWeightedDensity, hu, enorm_mul]
    rw [enorm_ofReal_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hX : (fun u ↦ ‖⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E)) u‖ₑ)
      =ᵐ[volume] sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) := by
    refine ((weight_sobolevL1Rep hs x).symm.mono fun u hu ↦ ?_)
    simp only [sobolevWeightedDensity, hu, enorm_mul]
    rw [enorm_ofReal_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hfxA : AEStronglyMeasurable (⇑(sobolevL1Rep hs x)) (volume : Measure E) :=
    Lp.aestronglyMeasurable _
  have hfyA : AEStronglyMeasurable (⇑(sobolevL1Rep hs y)) (volume : Measure E) :=
    Lp.aestronglyMeasurable _
  have hXA : AEStronglyMeasurable
      (⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E))) (volume : Measure E) :=
    Lp.aestronglyMeasurable _
  have hYA : AEStronglyMeasurable
      (⇑(𝓕 (sobolevRep y.mem) : Lp ℂ 2 (volume : Measure E))) (volume : Measure E) :=
    Lp.aestronglyMeasurable _
  have hwfxM : AEMeasurable (sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)))
      (volume : Measure E) := hXA.enorm.congr hX
  have hwfyM : AEMeasurable (sobolevWeightedDensity s (⇑(sobolevL1Rep hs y)))
      (volume : Measure E) := hYA.enorm.congr hY
  have hqmp₂ : Measure.QuasiMeasurePreserving (fun p : E × E ↦ p.2 - p.1)
      ((volume : Measure E).prod (volume : Measure E)) (volume : Measure E) := by
    have hfun : (fun p : E × E ↦ p.2 - p.1) = (fun p : E × E ↦ -p.1 + p.2) :=
      funext fun p ↦ by rw [sub_eq_add_neg, add_comm]
    rw [hfun]
    exact quasiMeasurePreserving_neg_add (volume : Measure E) (volume : Measure E)
  have hΨ₁ : AEMeasurable
      (Function.uncurry (fun t ξ ↦ sobolevMajorant₁ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) t ξ))
      ((volume : Measure E).prod (volume : Measure E)) := by
    have h₁ : AEMeasurable (fun p : E × E ↦ ‖⇑(sobolevL1Rep hs x) p.1‖ₑ)
        ((volume : Measure E).prod (volume : Measure E)) :=
      (hfxA.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).enorm
    have h₂ : AEMeasurable (fun p : E × E ↦
        sobolevWeightedDensity s (⇑(sobolevL1Rep hs y)) (p.2 - p.1))
        ((volume : Measure E).prod (volume : Measure E)) :=
      hwfyM.comp_quasiMeasurePreserving hqmp₂
    have h₃ : AEMeasurable (fun p : E × E ↦ ‖⇑(sobolevL1Rep hs x) p.1‖ₑ
        * sobolevWeightedDensity s (⇑(sobolevL1Rep hs y)) (p.2 - p.1))
        ((volume : Measure E).prod (volume : Measure E)) :=
      h₁.mul h₂
    exact h₃.const_mul _
  have hΨ₂ : AEMeasurable
      (Function.uncurry (fun t ξ ↦ sobolevMajorant₂ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) t ξ))
      ((volume : Measure E).prod (volume : Measure E)) := by
    have h₁ : AEMeasurable (fun p : E × E ↦
        sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) (p.2 - p.1))
        ((volume : Measure E).prod (volume : Measure E)) :=
      hwfxM.comp_quasiMeasurePreserving hqmp₂
    have h₂ : AEMeasurable (fun p : E × E ↦ ‖⇑(sobolevL1Rep hs y) p.1‖ₑ)
        ((volume : Measure E).prod (volume : Measure E)) :=
      (hfyA.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).enorm
    have h₃ : AEMeasurable (fun p : E × E ↦
        sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) (p.2 - p.1)
        * ‖⇑(sobolevL1Rep hs y) p.1‖ₑ)
        ((volume : Measure E).prod (volume : Measure E)) :=
      h₁.mul h₂
    exact h₃.const_mul _
  -- Step A: the pointwise majorant bound.
  have hpt : ∀ ξ, ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
        * (⇑(sobolevL1Rep hs x) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)]
            ⇑(sobolevL1Rep hs y)) ξ‖ₑ
      ≤ (∫⁻ t, sobolevMajorant₁ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) t ξ
          ∂(volume : Measure E))
        + (∫⁻ u, sobolevMajorant₂ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) u ξ
          ∂(volume : Measure E)) := by
    intro ξ
    have hAEMξ : AEMeasurable (fun t ↦ ‖⇑(sobolevL1Rep hs x) t‖ₑ
        * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ) (volume : Measure E) := by
      have h₂ : AEMeasurable (fun t ↦ ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ)
          (volume : Measure E) :=
        (hfyA.comp_quasiMeasurePreserving
          ((volume : Measure E).measurePreserving_sub_left ξ).quasiMeasurePreserving).enorm
      exact hfxA.enorm.mul h₂
    have hΨ₁ξ : AEMeasurable
        (fun t ↦ sobolevMajorant₁ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) t ξ)
        (volume : Measure E) := by
      have h₁ : AEMeasurable (fun t ↦ ‖⇑(sobolevL1Rep hs x) t‖ₑ)
          (volume : Measure E) := hfxA.enorm
      have h₂ : AEMeasurable
          (fun t ↦ sobolevWeightedDensity s (⇑(sobolevL1Rep hs y)) (ξ - t))
          (volume : Measure E) :=
        hwfyM.comp_quasiMeasurePreserving
          ((volume : Measure E).measurePreserving_sub_left ξ).quasiMeasurePreserving
      have h₃ : AEMeasurable (fun t ↦ ‖⇑(sobolevL1Rep hs x) t‖ₑ
          * sobolevWeightedDensity s (⇑(sobolevL1Rep hs y)) (ξ - t))
          (volume : Measure E) := h₁.mul h₂
      exact h₃.const_mul _
    have hsub : (∫⁻ t, ENNReal.ofReal (2 ^ s)
          * (sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) t
            * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ) ∂(volume : Measure E))
        = ∫⁻ u, sobolevMajorant₂ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) u ξ
          ∂(volume : Measure E) := by
      refine ((lintegral_sub_left_eq_self
        (fun t ↦ ENNReal.ofReal (2 ^ s)
          * (sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) t
            * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ)) ξ).symm).trans ?_
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      show ENNReal.ofReal (2 ^ s)
          * (sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) (ξ - u)
            * ‖⇑(sobolevL1Rep hs y) (ξ - (ξ - u))‖ₑ)
        = ENNReal.ofReal (2 ^ s)
          * (sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) (ξ - u)
            * ‖⇑(sobolevL1Rep hs y) u‖ₑ)
      rw [sub_sub_self]
    have hpoint : ∀ t, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2))
          * (‖⇑(sobolevL1Rep hs x) t‖ₑ * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ)
        ≤ sobolevMajorant₁ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) t ξ
          + ENNReal.ofReal (2 ^ s)
            * (sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) t
              * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ) := by
      intro t
      calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2))
            * (‖⇑(sobolevL1Rep hs x) t‖ₑ * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ)
          ≤ ENNReal.ofReal (2 ^ s * ((1 + ‖ξ - t‖ ^ 2) ^ (s / 2)
              + (1 + ‖t‖ ^ 2) ^ (s / 2)))
            * (‖⇑(sobolevL1Rep hs x) t‖ₑ * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ) :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (peetre_le hs0 ξ t)) _
        _ = sobolevMajorant₁ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) t ξ
            + ENNReal.ofReal (2 ^ s)
              * (sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) t
                * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
              ENNReal.ofReal_add (Real.rpow_nonneg (by positivity) _)
                (Real.rpow_nonneg (by positivity) _)]
            show ENNReal.ofReal (2 ^ s)
                * (ENNReal.ofReal ((1 + ‖ξ - t‖ ^ 2) ^ (s / 2))
                  + ENNReal.ofReal ((1 + ‖t‖ ^ 2) ^ (s / 2)))
                * (‖⇑(sobolevL1Rep hs x) t‖ₑ * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ)
              = ENNReal.ofReal (2 ^ s)
                  * (‖⇑(sobolevL1Rep hs x) t‖ₑ
                    * (ENNReal.ofReal ((1 + ‖ξ - t‖ ^ 2) ^ (s / 2))
                      * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ))
                + ENNReal.ofReal (2 ^ s)
                  * ((ENNReal.ofReal ((1 + ‖t‖ ^ 2) ^ (s / 2))
                    * ‖⇑(sobolevL1Rep hs x) t‖ₑ)
                    * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ)
            ring
    calc ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
          * (⇑(sobolevL1Rep hs x) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)]
              ⇑(sobolevL1Rep hs y)) ξ‖ₑ
        = ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2))
          * ‖(⇑(sobolevL1Rep hs x) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)]
              ⇑(sobolevL1Rep hs y)) ξ‖ₑ := by
          rw [enorm_mul, enorm_ofReal_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      _ ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2))
          * (∫⁻ t, ‖⇑(sobolevL1Rep hs x) t‖ₑ * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ
            ∂(volume : Measure E)) :=
          mul_le_mul_right (enorm_convolution_le _ _ ξ) _
      _ = ∫⁻ t, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2))
            * (‖⇑(sobolevL1Rep hs x) t‖ₑ * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ)
            ∂(volume : Measure E) :=
          (lintegral_const_mul'' _ hAEMξ).symm
      _ ≤ ∫⁻ t, (sobolevMajorant₁ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) t ξ
            + ENNReal.ofReal (2 ^ s)
              * (sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) t
                * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ)) ∂(volume : Measure E) :=
          lintegral_mono_ae (Filter.Eventually.of_forall hpoint)
      _ = (∫⁻ t, sobolevMajorant₁ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) t ξ
            ∂(volume : Measure E))
          + (∫⁻ t, ENNReal.ofReal (2 ^ s)
              * (sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) t
                * ‖⇑(sobolevL1Rep hs y) (ξ - t)‖ₑ) ∂(volume : Measure E)) :=
          lintegral_add_left' hΨ₁ξ _
      _ = (∫⁻ t, sobolevMajorant₁ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) t ξ
            ∂(volume : Measure E))
          + (∫⁻ u, sobolevMajorant₂ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) u ξ
            ∂(volume : Measure E)) := by rw [hsub]
  -- Step B: Minkowski.
  have hB : eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
        * (⇑(sobolevL1Rep hs x) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)]
            ⇑(sobolevL1Rep hs y)) ξ) 2 (volume : Measure E)
      ≤ (∫⁻ t, eLpNorm (sobolevMajorant₁ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) t) 2
          (volume : Measure E) ∂(volume : Measure E))
        + (∫⁻ u, eLpNorm (sobolevMajorant₂ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) u) 2
          (volume : Measure E) ∂(volume : Measure E)) := by
    refine (eLpNorm_mono_enorm_ae
      (f := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
        * (⇑(sobolevL1Rep hs x) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)]
            ⇑(sobolevL1Rep hs y)) ξ)
      (g := fun ξ ↦ (∫⁻ t, sobolevMajorant₁ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) t ξ
            ∂(volume : Measure E))
          + (∫⁻ u, sobolevMajorant₂ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) u ξ
            ∂(volume : Measure E)))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)).trans ?_
    · simpa only [enorm_eq_self] using hpt ξ
    · have hm₁ := eLpNorm_lintegral_le_lintegral_eLpNorm_two hΨ₁
      have hm₂ := eLpNorm_lintegral_le_lintegral_eLpNorm_two hΨ₂
      exact (eLpNorm_add_le (hΨ₁.lintegral_prod_left.aestronglyMeasurable)
        (hΨ₂.lintegral_prod_left.aestronglyMeasurable) (by norm_num)).trans
        (add_le_add hm₁ hm₂)
  -- Step C: the sections of the majorants, exactly.
  have hYnorm : eLpNorm (sobolevWeightedDensity s (⇑(sobolevL1Rep hs y))) 2
        (volume : Measure E)
      = ENNReal.ofReal ‖y‖ := by
    calc eLpNorm (sobolevWeightedDensity s (⇑(sobolevL1Rep hs y))) 2 (volume : Measure E)
        = eLpNorm (fun u ↦ ‖⇑(𝓕 (sobolevRep y.mem) : Lp ℂ 2 (volume : Measure E)) u‖ₑ) 2
          (volume : Measure E) := eLpNorm_congr_ae hY.symm
      _ = eLpNorm (⇑(𝓕 (sobolevRep y.mem) : Lp ℂ 2 (volume : Measure E))) 2
          (volume : Measure E) := eLpNorm_enorm _
      _ = ENNReal.ofReal ‖𝓕 (sobolevRep y.mem)‖ := eLpNorm_coe_Lp _
      _ = ENNReal.ofReal ‖y‖ := by
          congr 1
          rw [MeasureTheory.Lp.norm_fourier_eq]
          exact (norm_sobolevSpace s y).symm
  have hXnorm : eLpNorm (sobolevWeightedDensity s (⇑(sobolevL1Rep hs x))) 2
        (volume : Measure E)
      = ENNReal.ofReal ‖x‖ := by
    calc eLpNorm (sobolevWeightedDensity s (⇑(sobolevL1Rep hs x))) 2 (volume : Measure E)
        = eLpNorm (fun u ↦ ‖⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E)) u‖ₑ) 2
          (volume : Measure E) := eLpNorm_congr_ae hX.symm
      _ = eLpNorm (⇑(𝓕 (sobolevRep x.mem) : Lp ℂ 2 (volume : Measure E))) 2
          (volume : Measure E) := eLpNorm_enorm _
      _ = ENNReal.ofReal ‖𝓕 (sobolevRep x.mem)‖ := eLpNorm_coe_Lp _
      _ = ENNReal.ofReal ‖x‖ := by
          congr 1
          rw [MeasureTheory.Lp.norm_fourier_eq]
          exact (norm_sobolevSpace s x).symm
  have hC₁ : ∀ t, eLpNorm (sobolevMajorant₁ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) t) 2
        (volume : Measure E)
      = ENNReal.ofReal (2 ^ s) * (‖⇑(sobolevL1Rep hs x) t‖ₑ * ENNReal.ofReal ‖y‖) := by
    intro t
    have hqmp : Measure.QuasiMeasurePreserving (fun ξ' : E ↦ ξ' - t)
        (volume : Measure E) (volume : Measure E) := by
      rw [show (fun ξ' : E ↦ ξ' - t) = (fun x : E ↦ x + -t)
        from funext fun ξ' ↦ sub_eq_add_neg ξ' t]
      exact (measurePreserving_add_right (volume : Measure E) (-t)).quasiMeasurePreserving
    have hAEM₂ : AEMeasurable
        (fun ξ' ↦ sobolevWeightedDensity s (⇑(sobolevL1Rep hs y)) (ξ' - t))
        (volume : Measure E) :=
      hwfyM.comp_quasiMeasurePreserving hqmp
    have hAEM₁ : AEMeasurable (fun ξ' ↦ ‖⇑(sobolevL1Rep hs x) t‖ₑ
        * sobolevWeightedDensity s (⇑(sobolevL1Rep hs y)) (ξ' - t)) (volume : Measure E) :=
      aemeasurable_const.mul hAEM₂
    calc eLpNorm (sobolevMajorant₁ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) t) 2
          (volume : Measure E)
        = ENNReal.ofReal (2 ^ s) * eLpNorm (fun ξ' ↦ ‖⇑(sobolevL1Rep hs x) t‖ₑ
            * sobolevWeightedDensity s (⇑(sobolevL1Rep hs y)) (ξ' - t)) 2
            (volume : Measure E) :=
          eLpNorm_const_mul_two _ hAEM₁
      _ = ENNReal.ofReal (2 ^ s) * (‖⇑(sobolevL1Rep hs x) t‖ₑ
            * eLpNorm (sobolevWeightedDensity s (⇑(sobolevL1Rep hs y))) 2
              (volume : Measure E)) := by
          rw [eLpNorm_const_mul_two _ hAEM₂, eLpNorm_enorm_sub]
      _ = ENNReal.ofReal (2 ^ s) * (‖⇑(sobolevL1Rep hs x) t‖ₑ * ENNReal.ofReal ‖y‖) := by
          rw [hYnorm]
  have hC₂ : ∀ u, eLpNorm (sobolevMajorant₂ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) u) 2
        (volume : Measure E)
      = ENNReal.ofReal (2 ^ s) * (ENNReal.ofReal ‖x‖ * ‖⇑(sobolevL1Rep hs y) u‖ₑ) := by
    intro u
    have hqmp : Measure.QuasiMeasurePreserving (fun ξ' : E ↦ ξ' - u)
        (volume : Measure E) (volume : Measure E) := by
      rw [show (fun ξ' : E ↦ ξ' - u) = (fun x : E ↦ x + -u)
        from funext fun ξ' ↦ sub_eq_add_neg ξ' u]
      exact (measurePreserving_add_right (volume : Measure E) (-u)).quasiMeasurePreserving
    have hAEM₂ : AEMeasurable
        (fun ξ' ↦ sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) (ξ' - u))
        (volume : Measure E) :=
      hwfxM.comp_quasiMeasurePreserving hqmp
    have hAEM₁ : AEMeasurable (fun ξ' ↦
        sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) (ξ' - u)
        * ‖⇑(sobolevL1Rep hs y) u‖ₑ) (volume : Measure E) :=
      hAEM₂.mul aemeasurable_const
    calc eLpNorm (sobolevMajorant₂ s (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) u) 2
          (volume : Measure E)
        = ENNReal.ofReal (2 ^ s) * eLpNorm (fun ξ' ↦
            sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) (ξ' - u)
            * ‖⇑(sobolevL1Rep hs y) u‖ₑ) 2 (volume : Measure E) :=
          eLpNorm_const_mul_two _ hAEM₁
      _ = ENNReal.ofReal (2 ^ s) * (‖⇑(sobolevL1Rep hs y) u‖ₑ
            * eLpNorm (sobolevWeightedDensity s (⇑(sobolevL1Rep hs x))) 2
              (volume : Measure E)) := by
          rw [show (fun ξ' ↦ sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) (ξ' - u)
                * ‖⇑(sobolevL1Rep hs y) u‖ₑ)
              = (fun ξ' ↦ ‖⇑(sobolevL1Rep hs y) u‖ₑ
                * sobolevWeightedDensity s (⇑(sobolevL1Rep hs x)) (ξ' - u))
            from funext fun ξ' ↦ mul_comm _ _,
            eLpNorm_const_mul_two _ hAEM₂, eLpNorm_enorm_sub]
      _ = ENNReal.ofReal (2 ^ s) * (ENNReal.ofReal ‖x‖ * ‖⇑(sobolevL1Rep hs y) u‖ₑ) := by
          rw [hXnorm, mul_comm (‖⇑(sobolevL1Rep hs y) u‖ₑ) (ENNReal.ofReal ‖x‖)]
  -- Step D: integrate in the parameter and convert back to norms.
  have hInt₁ : (∫⁻ t, ENNReal.ofReal (2 ^ s) * (‖⇑(sobolevL1Rep hs x) t‖ₑ
        * ENNReal.ofReal ‖y‖) ∂(volume : Measure E))
      ≤ ENNReal.ofReal (2 ^ s)
        * (ENNReal.ofReal ‖y‖ * ENNReal.ofReal (sobolevEmbeddingConst hs * ‖x‖)) := by
    have hmul₁ : AEMeasurable (fun t ↦ ‖⇑(sobolevL1Rep hs x) t‖ₑ
        * ENNReal.ofReal ‖y‖) (volume : Measure E) :=
      hfxA.enorm.mul aemeasurable_const
    rw [lintegral_const_mul'' _ hmul₁,
      lintegral_mul_const'' _ hfxA.enorm, ← eLpNorm_one_eq_lintegral_enorm]
    refine mul_le_mul_right ?_ _
    rw [mul_comm (eLpNorm (⇑(sobolevL1Rep hs x)) 1 (volume : Measure E))
      (ENNReal.ofReal ‖y‖)]
    exact mul_le_mul_right ((eLpNorm_coe_Lp (sobolevL1Rep hs x)).trans_le
      (ENNReal.ofReal_le_ofReal (norm_sobolevL1Rep_le hs x))) _
  have hInt₂ : (∫⁻ u, ENNReal.ofReal (2 ^ s) * (ENNReal.ofReal ‖x‖
        * ‖⇑(sobolevL1Rep hs y) u‖ₑ) ∂(volume : Measure E))
      ≤ ENNReal.ofReal (2 ^ s)
        * (ENNReal.ofReal ‖x‖ * ENNReal.ofReal (sobolevEmbeddingConst hs * ‖y‖)) := by
    have hmul₂ : AEMeasurable (fun u ↦ ENNReal.ofReal ‖x‖
        * ‖⇑(sobolevL1Rep hs y) u‖ₑ) (volume : Measure E) :=
      aemeasurable_const.mul hfyA.enorm
    rw [lintegral_const_mul'' _ hmul₂,
      lintegral_const_mul'' _ hfyA.enorm, ← eLpNorm_one_eq_lintegral_enorm]
    exact mul_le_mul_right (mul_le_mul_right
      ((eLpNorm_coe_Lp (sobolevL1Rep hs y)).trans_le
        (ENNReal.ofReal_le_ofReal (norm_sobolevL1Rep_le hs y))) _) _
  refine (hB.trans (add_le_add
    (lintegral_mono_ae (Filter.Eventually.of_forall fun t ↦ le_of_eq (hC₁ t)))
    (lintegral_mono_ae (Filter.Eventually.of_forall fun u ↦ le_of_eq (hC₂ u))))).trans ?_
  refine (add_le_add hInt₁ hInt₂).trans ?_
  have hCe : (0 : ℝ) ≤ sobolevEmbeddingConst hs := norm_nonneg _
  have hreal : 2 ^ s * (‖y‖ * (sobolevEmbeddingConst hs * ‖x‖))
        + 2 ^ s * (‖x‖ * (sobolevEmbeddingConst hs * ‖y‖))
      = sobolevMulConst hs * ‖x‖ * ‖y‖ := by
    rw [show sobolevMulConst hs = 2 ^ (s + 1) * sobolevEmbeddingConst hs from rfl,
      Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hsum : ENNReal.ofReal (2 ^ s)
        * (ENNReal.ofReal ‖y‖ * ENNReal.ofReal (sobolevEmbeddingConst hs * ‖x‖))
      + ENNReal.ofReal (2 ^ s)
        * (ENNReal.ofReal ‖x‖ * ENNReal.ofReal (sobolevEmbeddingConst hs * ‖y‖))
      = ENNReal.ofReal (sobolevMulConst hs * ‖x‖ * ‖y‖) := by
    calc ENNReal.ofReal (2 ^ s)
          * (ENNReal.ofReal ‖y‖ * ENNReal.ofReal (sobolevEmbeddingConst hs * ‖x‖))
        + ENNReal.ofReal (2 ^ s)
          * (ENNReal.ofReal ‖x‖ * ENNReal.ofReal (sobolevEmbeddingConst hs * ‖y‖))
        = ENNReal.ofReal (2 ^ s * (‖y‖ * (sobolevEmbeddingConst hs * ‖x‖))
          + 2 ^ s * (‖x‖ * (sobolevEmbeddingConst hs * ‖y‖))) := by
          rw [ENNReal.ofReal_add
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (mul_nonneg (norm_nonneg _) (mul_nonneg hCe (norm_nonneg _))))
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (mul_nonneg (norm_nonneg _) (mul_nonneg hCe (norm_nonneg _)))),
            ← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
            ← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      _ = ENNReal.ofReal (sobolevMulConst hs * ‖x‖ * ‖y‖) := by rw [hreal]
  exact le_of_eq hsum

/-- The weighted convolution function is strongly measurable: the weight is
continuous and the convolution of two `L¹` functions is measurable. -/
theorem aestronglyMeasurable_weighted_convolution {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (x y : SobolevSpace (E := E) (F := ℂ) s) :
    AEStronglyMeasurable
      (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
        * (⇑(sobolevL1Rep hs x) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)]
            ⇑(sobolevL1Rep hs y)) ξ) (volume : Measure E) := by
  have hwcont : Continuous (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    apply Continuous.rpow_const
    · fun_prop
    · intro ξ
      left
      exact ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)
  exact hwcont.aestronglyMeasurable.mul
    (aestronglyMeasurable_convolution_mul (Lp.memLp _).aestronglyMeasurable
      (Lp.memLp _).aestronglyMeasurable)

/-- The Fourier-side data of the product: the weighted convolution of the two
`L¹` representatives, as an `L²` class. -/
noncomputable def sobolevMulData {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x y : SobolevSpace (E := E) (F := ℂ) s) : Lp ℂ 2 (volume : Measure E) :=
  (show MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
      * (⇑(sobolevL1Rep hs x) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)]
          ⇑(sobolevL1Rep hs y)) ξ) 2 (volume : Measure E) from
    ⟨aestronglyMeasurable_weighted_convolution hs x y,
     lt_of_le_of_lt (sobolevMulData_eLpNorm_le hs x y) ENNReal.ofReal_lt_top⟩).toLp

/-- The representative of `sobolevMulData` is the weighted convolution. -/
theorem sobolevMulData_coeFn {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x y : SobolevSpace (E := E) (F := ℂ) s) :
    ⇑(sobolevMulData hs x y) =ᵐ[volume]
      (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
        * (⇑(sobolevL1Rep hs x) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)]
            ⇑(sobolevL1Rep hs y)) ξ) :=
  MemLp.coeFn_toLp _

/-- The product of two elements of `SobolevSpace s` for `s > dim E / 2`,
defined on the Fourier side: `sobolevMul x y` is the element whose Fourier
representative is the weighted convolution of the `L¹` representatives
`V x` and `V y` — i.e. the continuous extension of the pointwise product
(the two descriptions agree by `sobolevL1Rep_sobolevMul`). -/
noncomputable def sobolevMul {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x y : SobolevSpace (E := E) (F := ℂ) s) : SobolevSpace (E := E) (F := ℂ) s :=
  (sobolevLinearIsometryEquiv s).symm
    ((Lp.fourierTransformₗᵢ E ℂ).symm (sobolevMulData hs x y))

/-- **The `H^s` product estimate** with the explicit constant
`sobolevMulConst hs = 2 ^ (s + 1) * sobolevEmbeddingConst hs`. -/
theorem norm_sobolevMul_le {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x y : SobolevSpace (E := E) (F := ℂ) s) :
    ‖sobolevMul hs x y‖ ≤ sobolevMulConst hs * ‖x‖ * ‖y‖ := by
  have hC : (0 : ℝ) ≤ sobolevMulConst hs :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _)
  have hnorm : ‖sobolevMulData hs x y‖ ≤ sobolevMulConst hs * ‖x‖ * ‖y‖ := by
    have hcoe : eLpNorm (⇑(sobolevMulData hs x y)) 2 (volume : Measure E)
        = eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
            * (⇑(sobolevL1Rep hs x) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)]
                ⇑(sobolevL1Rep hs y)) ξ) 2 (volume : Measure E) :=
      eLpNorm_congr_ae (sobolevMulData_coeFn hs x y)
    rw [Lp.norm_def, hcoe]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (sobolevMulData_eLpNorm_le hs x y)).trans_eq ?_
    rw [ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ sobolevMulConst hs * ‖x‖ * ‖y‖)]
  calc ‖sobolevMul hs x y‖
      = ‖(sobolevLinearIsometryEquiv s) (sobolevMul hs x y)‖ :=
        (LinearIsometryEquiv.norm_map _ _).symm
    _ = ‖(Lp.fourierTransformₗᵢ E ℂ).symm (sobolevMulData hs x y)‖ := by
          rw [sobolevMul, LinearIsometryEquiv.apply_symm_apply]
    _ = ‖sobolevMulData hs x y‖ := LinearIsometryEquiv.norm_map _ _
    _ ≤ sobolevMulConst hs * ‖x‖ * ‖y‖ := hnorm

/-- The Bessel representative of the product is the weighted convolution data. -/
theorem sobolevRep_sobolevMul {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x y : SobolevSpace (E := E) (F := ℂ) s) :
    𝓕 (sobolevRep (sobolevMul hs x y).mem) = sobolevMulData hs x y := by
  have h1 : sobolevRep (sobolevMul hs x y).mem
      = (Lp.fourierTransformₗᵢ E ℂ).symm (sobolevMulData hs x y) := by
    show sobolevRepMap s (sobolevMul hs x y) = _
    rw [show sobolevRepMap s (sobolevMul hs x y)
        = (sobolevLinearIsometryEquiv s) (sobolevMul hs x y) from rfl,
      sobolevMul, LinearIsometryEquiv.apply_symm_apply]
  rw [h1]
  exact LinearIsometryEquiv.apply_symm_apply _ _

/-- **The product is the pointwise product**: the `L¹` representative of
`sobolevMul x y` is the `L¹` convolution class of the representatives, i.e.
`V (x · y) = (V x * V y)` as tempered distributions (Fourier inversion plus
`𝓕 (f * g) = 𝓕 f · 𝓕 g` read backwards). -/
theorem sobolevL1Rep_sobolevMul {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x y : SobolevSpace (E := E) (F := ℂ) s) :
    sobolevL1Rep hs (sobolevMul hs x y)
      = (memLp_convolution_young_one_one_one (Lp.memLp (sobolevL1Rep hs x))
          (Lp.memLp (sobolevL1Rep hs y))).1.toLp := by
  have hA : (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
        * ⇑(sobolevL1Rep hs (sobolevMul hs x y)) ξ)
      =ᵐ[volume] (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
        * (⇑(sobolevL1Rep hs x) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)]
            ⇑(sobolevL1Rep hs y)) ξ) :=
    (weight_sobolevL1Rep hs (sobolevMul hs x y)).trans
      (by rw [sobolevRep_sobolevMul hs x y]; exact sobolevMulData_coeFn hs x y)
  have hne : ∀ ξ : E, (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) ≠ 0 := fun ξ ↦ by
    rw [ne_eq, Complex.ofReal_eq_zero]
    exact ne_of_gt (Real.rpow_pos_of_pos (by positivity : (0:ℝ) < 1 + ‖ξ‖ ^ 2) _)
  have hL : ⇑(sobolevL1Rep hs (sobolevMul hs x y)) =ᵐ[volume]
      (⇑(sobolevL1Rep hs x) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)]
        ⇑(sobolevL1Rep hs y)) :=
    hA.mono fun ξ hξ ↦ mul_left_cancel₀ (hne ξ) hξ
  rw [Lp.ext_iff]
  exact hL.trans (MemLp.coeFn_toLp _).symm

/-- Convolution is unchanged by replacing the left factor by an a.e. equal
function (the integrands are a.e. equal for every output point). -/
theorem convolution_congr_left {f f' g : E → ℂ}
    (h : f =ᵐ[(volume : Measure E)] f') :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g)
      = (f' ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) := by
  funext ξ
  show (∫ t, f t * g (ξ - t) ∂(volume : Measure E))
    = ∫ t, f' t * g (ξ - t) ∂(volume : Measure E)
  exact integral_congr_ae (h.mono fun t ht ↦ by
    show f t * g (ξ - t) = f' t * g (ξ - t); rw [ht])

/-- The convolution in the substituted form `∫ t, f (ξ - t) * g t`. -/
theorem convolution_sub_left_form (f g : E → ℂ) (ξ : E) :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) ξ
      = ∫ t, f (ξ - t) * g t ∂(volume : Measure E) := by
  show (∫ t, f t * g (ξ - t) ∂(volume : Measure E)) = _
  rw [← integral_sub_left_eq_self (fun t ↦ f (ξ - t) * g t) (volume : Measure E) ξ]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t ↦ by simp only [sub_sub_self]

/-- Convolution is unchanged by replacing the right factor by an a.e. equal
function (via the substituted form of the convolution). -/
theorem convolution_congr_right {f g g' : E → ℂ}
    (h : g =ᵐ[(volume : Measure E)] g') :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g)
      = (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g') := by
  funext ξ
  rw [convolution_sub_left_form, convolution_sub_left_form]
  exact integral_congr_ae (h.mono fun t ht ↦ by
    show f (ξ - t) * g t = f (ξ - t) * g' t; rw [ht])

/-- Scalar multiplication pulls out of the convolution on the left. -/
theorem convolution_smul_left (c : ℂ) (f g : E → ℂ) :
    ((c • f) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g)
      = c • (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) := by
  funext ξ
  show (∫ t, (c • f) t * g (ξ - t) ∂(volume : Measure E))
    = c * ∫ t, f t * g (ξ - t) ∂(volume : Measure E)
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t ↦ by
    show c * f t * g (ξ - t) = c * (f t * g (ξ - t)); ring

/-- Scalar multiplication pulls out of the convolution on the right. -/
theorem convolution_smul_right (c : ℂ) (f g : E → ℂ) :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] (c • g))
      = c • (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) := by
  funext ξ
  rw [convolution_sub_left_form]
  have hstep : (∫ t, f (ξ - t) * (c • g) t ∂(volume : Measure E))
      = c * ∫ t, f (ξ - t) * g t ∂(volume : Measure E) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t ↦ by
      show f (ξ - t) * (c * g t) = c * (f (ξ - t) * g t); ring
  rw [hstep, ← convolution_sub_left_form, Pi.smul_apply, smul_eq_mul]

/-- The product is additive in the left argument. -/
theorem sobolevMul_add_left {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x x' y : SobolevSpace (E := E) (F := ℂ) s) :
    sobolevMul hs (x + x') y = sobolevMul hs x y + sobolevMul hs x' y := by
  have hfx : Integrable (⇑(sobolevL1Rep hs x)) (volume : Measure E) :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  have hfx' : Integrable (⇑(sobolevL1Rep hs x')) (volume : Measure E) :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  have hfy : Integrable (⇑(sobolevL1Rep hs y)) (volume : Measure E) :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  have hex : ∀ᵐ ξ ∂(volume : Measure E),
      ConvolutionExistsAt (⇑(sobolevL1Rep hs x) + ⇑(sobolevL1Rep hs x'))
          (⇑(sobolevL1Rep hs y)) ξ (ContinuousLinearMap.mul ℂ ℂ) (volume : Measure E)
        ∧ ConvolutionExistsAt (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) ξ
          (ContinuousLinearMap.mul ℂ ℂ) (volume : Measure E)
        ∧ ConvolutionExistsAt (⇑(sobolevL1Rep hs x')) (⇑(sobolevL1Rep hs y)) ξ
          (ContinuousLinearMap.mul ℂ ℂ) (volume : Measure E) :=
    ((hfx.add hfx').ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hfy).and
      ((hfx.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hfy).and
        (hfx'.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hfy))
  have hdistrib : ((⇑(sobolevL1Rep hs x) + ⇑(sobolevL1Rep hs x'))
        ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] ⇑(sobolevL1Rep hs y))
      =ᵐ[volume] (⇑(sobolevL1Rep hs x)
          ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] ⇑(sobolevL1Rep hs y))
        + (⇑(sobolevL1Rep hs x')
          ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] ⇑(sobolevL1Rep hs y)) :=
    hex.mono fun ξ hξ ↦ hξ.2.1.add_distrib hξ.2.2
  apply sobolevL1Rep_injective hs
  rw [sobolevL1Rep_add, sobolevL1Rep_sobolevMul hs (x + x') y, sobolevL1Rep_sobolevMul hs x y,
    sobolevL1Rep_sobolevMul hs x' y, sobolevL1Rep_add, Lp.ext_iff]
  refine ((MemLp.coeFn_toLp _).trans
    (Filter.EventuallyEq.of_eq (convolution_congr_left (Lp.coeFn_add _ _)))).trans ?_
  exact hdistrib.trans
    (((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans (Lp.coeFn_add _ _).symm)

/-- The product is additive in the right argument. -/
theorem sobolevMul_add_right {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x y y' : SobolevSpace (E := E) (F := ℂ) s) :
    sobolevMul hs x (y + y') = sobolevMul hs x y + sobolevMul hs x y' := by
  have hfx : Integrable (⇑(sobolevL1Rep hs x)) (volume : Measure E) :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  have hfy : Integrable (⇑(sobolevL1Rep hs y)) (volume : Measure E) :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  have hfy' : Integrable (⇑(sobolevL1Rep hs y')) (volume : Measure E) :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  have hex : ∀ᵐ ξ ∂(volume : Measure E),
      ConvolutionExistsAt (⇑(sobolevL1Rep hs x))
          (⇑(sobolevL1Rep hs y) + ⇑(sobolevL1Rep hs y')) ξ
          (ContinuousLinearMap.mul ℂ ℂ) (volume : Measure E)
        ∧ ConvolutionExistsAt (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y)) ξ
          (ContinuousLinearMap.mul ℂ ℂ) (volume : Measure E)
        ∧ ConvolutionExistsAt (⇑(sobolevL1Rep hs x)) (⇑(sobolevL1Rep hs y')) ξ
          (ContinuousLinearMap.mul ℂ ℂ) (volume : Measure E) :=
    (hfx.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) (hfy.add hfy')).and
      ((hfx.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hfy).and
        (hfx.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hfy'))
  have hdistrib : (⇑(sobolevL1Rep hs x)
        ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)]
          (⇑(sobolevL1Rep hs y) + ⇑(sobolevL1Rep hs y')))
      =ᵐ[volume] (⇑(sobolevL1Rep hs x)
          ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] ⇑(sobolevL1Rep hs y))
        + (⇑(sobolevL1Rep hs x)
          ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] ⇑(sobolevL1Rep hs y')) :=
    hex.mono fun ξ hξ ↦ hξ.2.1.distrib_add hξ.2.2
  apply sobolevL1Rep_injective hs
  rw [sobolevL1Rep_add, sobolevL1Rep_sobolevMul hs x (y + y'), sobolevL1Rep_sobolevMul hs x y,
    sobolevL1Rep_sobolevMul hs x y', sobolevL1Rep_add, Lp.ext_iff]
  refine ((MemLp.coeFn_toLp _).trans
    (Filter.EventuallyEq.of_eq (convolution_congr_right (Lp.coeFn_add _ _)))).trans ?_
  exact hdistrib.trans
    (((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans (Lp.coeFn_add _ _).symm)

/-- The product is homogeneous in the left argument. -/
theorem sobolevMul_smul_left {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (c : ℂ) (x y : SobolevSpace (E := E) (F := ℂ) s) :
    sobolevMul hs (c • x) y = c • sobolevMul hs x y := by
  have hstep : ⇑(c • (memLp_convolution_young_one_one_one (Lp.memLp (sobolevL1Rep hs x))
          (Lp.memLp (sobolevL1Rep hs y))).1.toLp)
      =ᵐ[volume] (c • (⇑(sobolevL1Rep hs x)
        ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] ⇑(sobolevL1Rep hs y))) :=
    (Lp.coeFn_smul c ((memLp_convolution_young_one_one_one (Lp.memLp (sobolevL1Rep hs x))
        (Lp.memLp (sobolevL1Rep hs y))).1.toLp)).trans
      ((MemLp.coeFn_toLp
        ((memLp_convolution_young_one_one_one (Lp.memLp (sobolevL1Rep hs x))
          (Lp.memLp (sobolevL1Rep hs y))).1)).mono fun ξ hξ ↦ by
        rw [Pi.smul_apply, Pi.smul_apply, hξ])
  apply sobolevL1Rep_injective hs
  rw [sobolevL1Rep_smul, sobolevL1Rep_sobolevMul hs (c • x) y, sobolevL1Rep_sobolevMul hs x y,
    sobolevL1Rep_smul, Lp.ext_iff]
  refine ((MemLp.coeFn_toLp _).trans
    (Filter.EventuallyEq.of_eq (convolution_congr_left (Lp.coeFn_smul c (sobolevL1Rep hs x))))).trans ?_
  exact (Filter.EventuallyEq.of_eq (convolution_smul_left c _ _)).trans hstep.symm

/-- The product is homogeneous in the right argument. -/
theorem sobolevMul_smul_right {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (c : ℂ) (x y : SobolevSpace (E := E) (F := ℂ) s) :
    sobolevMul hs x (c • y) = c • sobolevMul hs x y := by
  have hstep : ⇑(c • (memLp_convolution_young_one_one_one (Lp.memLp (sobolevL1Rep hs x))
          (Lp.memLp (sobolevL1Rep hs y))).1.toLp)
      =ᵐ[volume] (c • (⇑(sobolevL1Rep hs x)
        ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] ⇑(sobolevL1Rep hs y))) :=
    (Lp.coeFn_smul c ((memLp_convolution_young_one_one_one (Lp.memLp (sobolevL1Rep hs x))
        (Lp.memLp (sobolevL1Rep hs y))).1.toLp)).trans
      ((MemLp.coeFn_toLp
        ((memLp_convolution_young_one_one_one (Lp.memLp (sobolevL1Rep hs x))
          (Lp.memLp (sobolevL1Rep hs y))).1)).mono fun ξ hξ ↦ by
        rw [Pi.smul_apply, Pi.smul_apply, hξ])
  apply sobolevL1Rep_injective hs
  rw [sobolevL1Rep_smul, sobolevL1Rep_sobolevMul hs x (c • y), sobolevL1Rep_sobolevMul hs x y,
    sobolevL1Rep_smul, Lp.ext_iff]
  refine ((MemLp.coeFn_toLp _).trans
    (Filter.EventuallyEq.of_eq (convolution_congr_right (Lp.coeFn_smul c (sobolevL1Rep hs y))))).trans ?_
  exact (Filter.EventuallyEq.of_eq (convolution_smul_right c _ _)).trans hstep.symm

/-- The product as a bilinear map on `SobolevSpace s`. -/
noncomputable def sobolevMulBilinear {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    SobolevSpace (E := E) (F := ℂ) s →ₗ[ℂ] SobolevSpace (E := E) (F := ℂ) s →ₗ[ℂ]
      SobolevSpace (E := E) (F := ℂ) s :=
  LinearMap.mk₂ ℂ (sobolevMul hs) (sobolevMul_add_left hs) (sobolevMul_smul_left hs)
    (sobolevMul_add_right hs) (sobolevMul_smul_right hs)

theorem sobolevMulBilinear_apply {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x y : SobolevSpace (E := E) (F := ℂ) s) :
    sobolevMulBilinear hs x y = sobolevMul hs x y :=
  LinearMap.mk₂_apply ℂ _ _ _

/-- The product with the left argument frozen, as a continuous linear map. -/
noncomputable def sobolevMulApply {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x : SobolevSpace (E := E) (F := ℂ) s) :
    SobolevSpace (E := E) (F := ℂ) s →L[ℂ] SobolevSpace (E := E) (F := ℂ) s :=
  (sobolevMulBilinear hs x).mkContinuous (sobolevMulConst hs * ‖x‖)
    (fun y ↦ by rw [sobolevMulBilinear_apply]; exact norm_sobolevMul_le hs x y)

theorem sobolevMulApply_apply {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x y : SobolevSpace (E := E) (F := ℂ) s) :
    sobolevMulApply hs x y = sobolevMul hs x y := by
  unfold sobolevMulApply
  rw [LinearMap.mkContinuous_apply, sobolevMulBilinear_apply]

/-- The curried product as a plain linear map into continuous linear maps. -/
noncomputable def sobolevMulOuterLinear {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    SobolevSpace (E := E) (F := ℂ) s →ₗ[ℂ]
      (SobolevSpace (E := E) (F := ℂ) s →L[ℂ] SobolevSpace (E := E) (F := ℂ) s) where
  toFun := sobolevMulApply hs
  map_add' := fun x x' ↦ by
    ext y
    rw [ContinuousLinearMap.add_apply, sobolevMulApply_apply, sobolevMulApply_apply,
      sobolevMulApply_apply]
    exact sobolevMul_add_left hs x x' y
  map_smul' := fun c x ↦ by
    ext y
    rw [ContinuousLinearMap.smul_apply, sobolevMulApply_apply, sobolevMulApply_apply]
    exact sobolevMul_smul_left hs c x y

/-- **The product as a continuous bilinear map** on `SobolevSpace s`
(`s > dim E / 2`), with operator bound `sobolevMulConst hs`. -/
noncomputable def sobolevMulCLM {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    SobolevSpace (E := E) (F := ℂ) s →L[ℂ]
      (SobolevSpace (E := E) (F := ℂ) s →L[ℂ] SobolevSpace (E := E) (F := ℂ) s) :=
  (sobolevMulOuterLinear hs).mkContinuous (sobolevMulConst hs)
    (fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _)) (norm_nonneg _))
      (fun y ↦ norm_sobolevMul_le hs x y))

theorem sobolevMulCLM_apply {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (x y : SobolevSpace (E := E) (F := ℂ) s) :
    sobolevMulCLM hs x y = sobolevMul hs x y := by
  unfold sobolevMulCLM
  rw [LinearMap.mkContinuous_apply]
  show sobolevMulApply hs x y = sobolevMul hs x y
  exact sobolevMulApply_apply hs x y

end Product

section Leray

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The standard orthonormal basis of `E`, used to write the Leray symbol in coordinates.
The operator built from it is basis-independent: it is characterized by being the identity
on the hyperplane `ξ·v = 0` and zero on the line spanned by `ξ`. -/
noncomputable def lerayBasis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E :=
  stdOrthonormalBasis ℝ E

/-- The `i`-th coordinate of the frequency vector `ξ`, complexified. -/
noncomputable def lerayCoord (ξ : E) (i : Fin (Module.finrank ℝ E)) : ℂ :=
  ((inner ℝ ξ (lerayBasis i) : ℝ) : ℂ)

/-- The frequency vector `ξ` itself, viewed as an element of the complex Euclidean
space of Fourier coefficients. -/
noncomputable def lerayVec (ξ : E) : EuclideanSpace ℂ (Fin (Module.finrank ℝ E)) :=
  ∑ i, (lerayCoord ξ i) • EuclideanSpace.single i 1

theorem lerayVec_apply (ξ : E) (i : Fin (Module.finrank ℝ E)) :
    (lerayVec ξ) i = lerayCoord ξ i := by
  simp [lerayVec, WithLp.ofLp_sum, PiLp.ofLp_single, Pi.single_apply,
    Finset.sum_ite_eq, Finset.mem_univ]

theorem lerayVec_zero : lerayVec (0 : E) = 0 := by
  simp [lerayVec, lerayCoord]

theorem lerayVec_inner_self (ξ : E) :
    inner ℂ (lerayVec ξ) (lerayVec ξ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.inner_apply]
  simp only [lerayVec_apply]
  have h : ∀ i : Fin (Module.finrank ℝ E),
      inner ℂ (lerayCoord ξ i) (lerayCoord ξ i) = (((inner ℝ ξ (lerayBasis i)) ^ 2 : ℝ) : ℂ) := by
    intro i
    have h1 : inner ℂ (lerayCoord ξ i) (lerayCoord ξ i)
        = ((‖lerayCoord ξ i‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [h1]
    congr 1
    simp [lerayCoord, RCLike.norm_ofReal, sq_abs]
  rw [Finset.sum_congr rfl (fun i _ ↦ h i), ← Complex.ofReal_sum,
    OrthonormalBasis.sum_sq_inner_left]

/-- The (complexified) divergence of a Fourier coefficient vector `v` at frequency `ξ`:
`ξ · v`, written as an inner product against `lerayVec ξ`. -/
noncomputable def lerayDiv (ξ : E) (v : EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) : ℂ :=
  inner ℂ (lerayVec ξ) v

theorem lerayDiv_zero_left (v : EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) :
    lerayDiv (0 : E) v = 0 := by
  simp [lerayDiv, lerayVec_zero]

theorem lerayDiv_self (ξ : E) : lerayDiv ξ (lerayVec ξ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) :=
  lerayVec_inner_self ξ

/-- The Leray symbol at frequency `ξ`: `P(ξ) v = v - (ξ·v / |ξ|²) ξ`.
At `ξ = 0` the formula returns `v` itself: `lerayVec 0 = 0`, so the correction term
vanishes whatever the junk value of `(0 : ℂ)⁻¹` is. Thus the convention at the origin
forced by the formula is `P(0) = id`, and every property proved below holds at
`ξ = 0` as well. -/
noncomputable def lerayApply (ξ : E) (v : EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℂ (Fin (Module.finrank ℝ E)) :=
  v - (lerayDiv ξ v * (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) • lerayVec ξ

theorem lerayDiv_apply (ξ : E) (v : EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) :
    lerayDiv ξ (lerayApply ξ v) = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ; exact lerayDiv_zero_left _
  · have hr : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    simp only [lerayApply, lerayDiv, inner_sub_right, inner_smul_right,
      lerayVec_inner_self]
    rw [inv_mul_cancel_right₀ hr, sub_self]

theorem lerayApply_idem (ξ : E) (v : EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) :
    lerayApply ξ (lerayApply ξ v) = lerayApply ξ v := by
  show lerayApply ξ v
      - (lerayDiv ξ (lerayApply ξ v) * (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) • lerayVec ξ
    = lerayApply ξ v
  rw [lerayDiv_apply, zero_mul, zero_smul, sub_zero]

theorem lerayApply_of_div_zero (ξ : E) (v : EuclideanSpace ℂ (Fin (Module.finrank ℝ E)))
    (h : lerayDiv ξ v = 0) : lerayApply ξ v = v := by
  show v - (lerayDiv ξ v * (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) • lerayVec ξ = v
  rw [h, zero_mul, zero_smul, sub_zero]

theorem lerayApply_parallel (ξ : E) (a : ℂ) :
    lerayApply ξ (a • lerayVec ξ) = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [lerayVec_zero, smul_zero]
    exact lerayApply_of_div_zero 0 0 (lerayDiv_zero_left 0)
  · have hr : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    simp only [lerayApply, lerayDiv, inner_smul_right, lerayVec_inner_self]
    rw [mul_inv_cancel_right₀ hr, sub_self]

theorem norm_lerayApply_le (ξ : E) (v : EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) :
    ‖lerayApply ξ v‖ ≤ ‖v‖ := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [lerayApply_of_div_zero 0 v (lerayDiv_zero_left v)]
  · -- Orthogonal decomposition: `v = P v + (correction)`, and the two parts are
    -- orthogonal since `ξ · (P v) = 0`. Pythagoras then gives the bound directly.
    have hPv : inner ℂ (lerayApply ξ v) (lerayVec ξ) = 0 := by
      rw [← inner_conj_symm]
      rw [show inner ℂ (lerayVec ξ) (lerayApply ξ v) = 0 from lerayDiv_apply ξ v,
        map_zero]
    have horth : inner ℂ (lerayApply ξ v)
        ((lerayDiv ξ v * (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) • lerayVec ξ) = 0 := by
      rw [inner_smul_right, hPv, mul_zero]
    have hsum : lerayApply ξ v
        + (lerayDiv ξ v * (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) • lerayVec ξ = v :=
      sub_add_cancel v _
    have hdec : ‖v‖ * ‖v‖ = ‖lerayApply ξ v‖ * ‖lerayApply ξ v‖
        + ‖(lerayDiv ξ v * (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) • lerayVec ξ‖
          * ‖(lerayDiv ξ v * (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) • lerayVec ξ‖ := by
      conv_lhs => rw [← hsum]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have hle : ‖lerayApply ξ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      simp only [pow_two]
      rw [hdec]
      exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have habs := abs_le_of_sq_le_sq hle (norm_nonneg v)
    rwa [abs_of_nonneg (norm_nonneg _)] at habs

/-- The Leray symbol at a fixed frequency, as a linear map. -/
noncomputable def lerayLM (ξ : E) :
    EuclideanSpace ℂ (Fin (Module.finrank ℝ E)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℝ E)) where
  toFun := lerayApply ξ
  map_add' := by
    intro v w
    simp only [lerayApply, lerayDiv, inner_add_right, add_mul]
    module
  map_smul' := by
    intro a v
    simp only [lerayApply, lerayDiv, inner_smul_right, RingHom.id_apply, mul_assoc]
    module

theorem lerayApply_add (ξ : E) (v w : EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) :
    lerayApply ξ (v + w) = lerayApply ξ v + lerayApply ξ w :=
  map_add (lerayLM ξ) v w

theorem lerayApply_smul (ξ : E) (a : ℂ) (v : EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) :
    lerayApply ξ (a • v) = a • lerayApply ξ v :=
  map_smul (lerayLM ξ) a v

theorem continuous_lerayVec : Continuous (fun ξ : E ↦ lerayVec ξ) := by
  have hdef : lerayVec
      = fun ξ ↦ ∑ i : Fin (Module.finrank ℝ E), lerayCoord ξ i
        • EuclideanSpace.single i (1 : ℂ) := rfl
  rw [hdef]
  refine continuous_finsetSum Finset.univ (fun i _ ↦ ?_)
  exact (Complex.continuous_ofReal.comp
    (continuous_id.inner continuous_const)).smul continuous_const

/-- The pointwise action of the Leray symbol on Fourier-side `L²` data. -/
noncomputable def lerayPointwiseFun
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    E → EuclideanSpace ℂ (Fin (Module.finrank ℝ E)) :=
  fun ξ ↦ lerayApply ξ (⇑X ξ)

theorem aestronglyMeasurable_lerayPointwiseFun
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    AEStronglyMeasurable (lerayPointwiseFun X) volume := by
  have hinv : AEStronglyMeasurable (fun ξ : E ↦ (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) volume := by
    have h1 : Measurable (fun ξ : E ↦ (‖ξ‖ ^ 2 : ℝ)⁻¹) :=
      measurable_inv.comp (measurable_norm.pow_const 2)
    have h2 : Measurable (fun ξ : E ↦ (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) := by
      have heq : (fun ξ : E ↦ (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹)
          = fun ξ ↦ (((‖ξ‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
        funext ξ; simp [Complex.ofReal_inv]
      rw [heq]; exact Complex.measurable_ofReal.comp h1
    exact h2.aestronglyMeasurable
  have hcoef : AEStronglyMeasurable
      (fun ξ : E ↦ inner ℂ (lerayVec ξ) (⇑X ξ) * (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) volume :=
    (AEStronglyMeasurable.inner (Continuous.aestronglyMeasurable continuous_lerayVec)
      (MeasureTheory.Lp.aestronglyMeasurable X)).mul hinv
  exact (MeasureTheory.Lp.aestronglyMeasurable X).sub
    (hcoef.smul (Continuous.aestronglyMeasurable continuous_lerayVec))

theorem memLp_lerayPointwiseFun
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    MemLp (lerayPointwiseFun X) 2 volume :=
  ⟨aestronglyMeasurable_lerayPointwiseFun X,
    lt_of_le_of_lt (eLpNorm_mono_ae (Filter.Eventually.of_forall
      (fun ξ ↦ norm_lerayApply_le ξ (⇑X ξ)))) (Lp.memLp X).2⟩

/-- The Leray symbol acting pointwise on Fourier-side `L²` data, as an `L²` class. -/
noncomputable def lerayPointwiseMap
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E) :=
  (memLp_lerayPointwiseFun X).toLp

theorem lerayPointwiseMap_coeFn
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    ⇑(lerayPointwiseMap X) =ᵐ[volume] lerayPointwiseFun X :=
  MemLp.coeFn_toLp _

theorem lerayPointwiseMap_add
    (X Y : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    lerayPointwiseMap (X + Y) = lerayPointwiseMap X + lerayPointwiseMap Y := by
  have step1 : lerayPointwiseFun (X + Y)
      =ᵐ[volume] lerayPointwiseFun X + lerayPointwiseFun Y := by
    refine (Lp.coeFn_add X Y).mono fun ξ hξ ↦ ?_
    simp only [lerayPointwiseFun, hξ, Pi.add_apply, lerayApply_add]
  apply Lp.ext_iff.2
  exact (lerayPointwiseMap_coeFn (X + Y)).trans
    (step1.trans
      (((lerayPointwiseMap_coeFn X).add (lerayPointwiseMap_coeFn Y)).symm.trans
        (Lp.coeFn_add (lerayPointwiseMap X) (lerayPointwiseMap Y)).symm))

theorem lerayPointwiseMap_smul (a : ℂ)
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    lerayPointwiseMap (a • X) = a • lerayPointwiseMap X := by
  have step1 : lerayPointwiseFun (a • X) =ᵐ[volume] a • lerayPointwiseFun X := by
    refine (Lp.coeFn_smul a X).mono fun ξ hξ ↦ ?_
    simp only [lerayPointwiseFun, hξ, Pi.smul_apply, lerayApply_smul]
  apply Lp.ext_iff.2
  exact (lerayPointwiseMap_coeFn (a • X)).trans
    (step1.trans
      (((lerayPointwiseMap_coeFn X).const_smul a).symm.trans
        (Lp.coeFn_smul a (lerayPointwiseMap X)).symm))

/-- The pointwise Leray symbol action on Fourier-side `L²`, as a linear map. -/
noncomputable def lerayPointwiseLM :
    Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E) →ₗ[ℂ]
      Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E) where
  toFun := lerayPointwiseMap
  map_add' := lerayPointwiseMap_add
  map_smul' := lerayPointwiseMap_smul

theorem norm_lerayPointwiseMap_le
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    ‖lerayPointwiseMap X‖ ≤ ‖X‖ := by
  have h1 : eLpNorm (lerayPointwiseFun X) 2 volume ≤ eLpNorm (⇑X) 2 volume :=
    eLpNorm_mono_ae (Filter.Eventually.of_forall
      (fun ξ ↦ norm_lerayApply_le ξ (⇑X ξ)))
  have h2 : (eLpNorm (lerayPointwiseFun X) 2 volume).toReal
      ≤ (eLpNorm (⇑X) 2 volume).toReal :=
    (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top (Lp.memLp X).eLpNorm_lt_top.ne h1)
      (Lp.memLp X).eLpNorm_lt_top.ne).mpr h1
  rwa [lerayPointwiseMap, MeasureTheory.Lp.norm_toLp, MeasureTheory.Lp.norm_def]

/-- The pointwise Leray symbol action on Fourier-side `L²`, as a continuous linear map
with operator norm at most `1`. -/
noncomputable def lerayPointwiseCLM :
    Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E) →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E) :=
  lerayPointwiseLM.mkContinuous 1 (fun X ↦ by
    show ‖lerayPointwiseMap X‖ ≤ 1 * ‖X‖
    rw [one_mul]
    exact norm_lerayPointwiseMap_le X)

theorem lerayPointwiseMap_idem
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    lerayPointwiseMap (lerayPointwiseMap X) = lerayPointwiseMap X := by
  apply Lp.ext_iff.2
  refine (lerayPointwiseMap_coeFn _).trans ?_
  exact (lerayPointwiseMap_coeFn X).mono fun ξ hξ ↦ by
    show lerayApply ξ (⇑(lerayPointwiseMap X) ξ) = ⇑(lerayPointwiseMap X) ξ
    rw [hξ]; exact lerayApply_idem ξ _

theorem lerayPointwiseMap_divFree
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    ∀ᵐ ξ ∂(volume : Measure E), lerayDiv ξ (⇑(lerayPointwiseMap X) ξ) = 0 :=
  (lerayPointwiseMap_coeFn X).mono fun ξ hξ ↦ by
    rw [hξ]; exact lerayDiv_apply ξ _

theorem lerayPointwiseMap_of_divFree
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E))
    (h : ∀ᵐ ξ ∂(volume : Measure E), lerayDiv ξ (⇑X ξ) = 0) :
    lerayPointwiseMap X = X := by
  apply Lp.ext_iff.2
  refine (lerayPointwiseMap_coeFn X).trans ?_
  exact h.mono fun ξ hξ ↦ lerayApply_of_div_zero ξ _ hξ

theorem lerayPointwiseMap_eq_zero_of_parallel
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E))
    (h : ∀ᵐ ξ ∂(volume : Measure E), ∃ a : ℂ, ⇑X ξ = a • lerayVec ξ) :
    lerayPointwiseMap X = 0 := by
  have step1 : lerayPointwiseFun X
      =ᵐ[volume] (0 : E → EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) := by
    refine h.mono fun ξ ha ↦ ?_
    obtain ⟨a, ha'⟩ := ha
    show lerayApply ξ (⇑X ξ) = 0
    rw [ha']; exact lerayApply_parallel ξ a
  apply Lp.ext_iff.2
  exact (lerayPointwiseMap_coeFn X).trans
    (step1.trans (MeasureTheory.Lp.coeFn_zero
      (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 volume).symm)

/-- The Leray projector on physical-space `L²` vector fields: the Fourier multiplier
with symbol `lerayApply`, conjugated by the Fourier transform. -/
noncomputable def lerayLpLM :
    Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E) →ₗ[ℂ]
      Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E) :=
  (MeasureTheory.Lp.fourierTransformₗᵢ E
    (EuclideanSpace ℂ (Fin (Module.finrank ℝ E)))).symm.toLinearMap.comp
    (lerayPointwiseLM.comp
      (MeasureTheory.Lp.fourierTransformₗᵢ E
        (EuclideanSpace ℂ (Fin (Module.finrank ℝ E)))).toLinearMap)

theorem lerayLpLM_apply
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    lerayLpLM X = (MeasureTheory.Lp.fourierTransformₗᵢ E
      (EuclideanSpace ℂ (Fin (Module.finrank ℝ E)))).symm
        (lerayPointwiseMap ((MeasureTheory.Lp.fourierTransformₗᵢ E
          (EuclideanSpace ℂ (Fin (Module.finrank ℝ E)))) X)) :=
  rfl

theorem norm_lerayLpLM_le
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    ‖lerayLpLM X‖ ≤ ‖X‖ := by
  rw [lerayLpLM_apply]
  calc ‖(MeasureTheory.Lp.fourierTransformₗᵢ E
          (EuclideanSpace ℂ (Fin (Module.finrank ℝ E)))).symm
          (lerayPointwiseMap ((MeasureTheory.Lp.fourierTransformₗᵢ E
            (EuclideanSpace ℂ (Fin (Module.finrank ℝ E)))) X))‖
      = ‖lerayPointwiseMap ((MeasureTheory.Lp.fourierTransformₗᵢ E
          (EuclideanSpace ℂ (Fin (Module.finrank ℝ E)))) X)‖ :=
        LinearIsometryEquiv.norm_map _ _
    _ ≤ ‖(MeasureTheory.Lp.fourierTransformₗᵢ E
          (EuclideanSpace ℂ (Fin (Module.finrank ℝ E)))) X‖ :=
        norm_lerayPointwiseMap_le _
    _ = ‖X‖ := LinearIsometryEquiv.norm_map _ _

/-- The Leray projector on physical-space `L²`, as a continuous linear map. -/
noncomputable def lerayLpCLM :
    Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E) →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E) :=
  lerayLpLM.mkContinuous 1 (fun X ↦ by
    rw [one_mul]; exact norm_lerayLpLM_le X)

theorem lerayLpCLM_apply
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    lerayLpCLM X = lerayLpLM X :=
  rfl

theorem norm_lerayLpCLM_le
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    ‖lerayLpCLM X‖ ≤ ‖X‖ :=
  norm_lerayLpLM_le X

theorem lerayLpLM_idem
    (X : Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E)) :
    lerayLpLM (lerayLpLM X) = lerayLpLM X := by
  simp only [lerayLpLM_apply]
  rw [LinearIsometryEquiv.apply_symm_apply, lerayPointwiseMap_idem]

/-- The Leray projector on `H^s`, for every `s`: transport of the `L²` Leray projector
along the Bessel-potential isometry `sobolevLinearIsometryEquiv`. The symbol is a
scalar-weight-free Fourier multiplier, so it commutes with the Bessel weights and
descends to every Sobolev level with the same bound. -/
noncomputable def lerayProj (s : ℝ) :
    SobolevSpace (E := E) (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) s →L[ℂ]
      SobolevSpace (E := E) (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) s :=
  (sobolevLinearIsometryEquiv s).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (lerayLpCLM.comp
      (sobolevLinearIsometryEquiv s).toContinuousLinearEquiv.toContinuousLinearMap)

theorem sobolevRep_lerayProj (s : ℝ)
    (x : SobolevSpace (E := E) (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) s) :
    sobolevRep (lerayProj s x).mem = lerayLpCLM (sobolevRep x.mem) := by
  have h1 : ∀ z : SobolevSpace (E := E)
      (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) s,
      sobolevRep z.mem = (sobolevLinearIsometryEquiv s) z := fun z ↦ rfl
  rw [h1, h1]
  show (sobolevLinearIsometryEquiv s)
      ((sobolevLinearIsometryEquiv s).symm
        (lerayLpCLM ((sobolevLinearIsometryEquiv s) x)))
    = lerayLpCLM ((sobolevLinearIsometryEquiv s) x)
  exact LinearIsometryEquiv.apply_symm_apply _ _

theorem norm_lerayProj_le (s : ℝ)
    (x : SobolevSpace (E := E) (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) s) :
    ‖lerayProj s x‖ ≤ ‖x‖ := by
  calc ‖lerayProj s x‖ = ‖sobolevRepMap s (lerayProj s x)‖ :=
        (norm_sobolevSpace s _).symm
    _ = ‖sobolevRep (lerayProj s x).mem‖ := by rw [sobolevRepMap_apply]
    _ = ‖lerayLpCLM (sobolevRep x.mem)‖ := by rw [sobolevRep_lerayProj]
    _ ≤ ‖sobolevRep x.mem‖ := norm_lerayLpCLM_le _
    _ = ‖sobolevRepMap s x‖ := by rw [sobolevRepMap_apply]
    _ = ‖x‖ := norm_sobolevSpace s _

theorem lerayProj_idem (s : ℝ)
    (x : SobolevSpace (E := E) (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) s) :
    lerayProj s (lerayProj s x) = lerayProj s x := by
  apply (sobolevEquiv s).injective
  show sobolevRep (lerayProj s (lerayProj s x)).mem
    = sobolevRep (lerayProj s x).mem
  rw [sobolevRep_lerayProj, sobolevRep_lerayProj, lerayLpCLM_apply, lerayLpCLM_apply,
    lerayLpLM_idem]

/-- The Fourier-side data of `x : H^s`: the `L²` Fourier transform of its Bessel
representative. Up to the positive scalar Bessel weight `(1 + |ξ|²)^{s/2}`, this is
the Fourier transform of `x` itself, so vanishing conditions against `lerayVec ξ`
are the same for both. -/
noncomputable def lerayFourierData (s : ℝ)
    (x : SobolevSpace (E := E) (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) s) :
    Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (volume : Measure E) :=
  (MeasureTheory.Lp.fourierTransformₗᵢ E
    (EuclideanSpace ℂ (Fin (Module.finrank ℝ E)))) (sobolevRep x.mem)

theorem lerayFourierData_lerayProj (s : ℝ)
    (x : SobolevSpace (E := E) (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) s) :
    lerayFourierData s (lerayProj s x) = lerayPointwiseMap (lerayFourierData s x) := by
  simp only [lerayFourierData]
  rw [sobolevRep_lerayProj, lerayLpCLM_apply, lerayLpLM_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- The range of the Leray projector is divergence-free: at almost every frequency,
the Fourier data is orthogonal to the frequency vector. -/
theorem lerayProj_divFree (s : ℝ)
    (x : SobolevSpace (E := E) (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) s) :
    ∀ᵐ ξ ∂(volume : Measure E),
      lerayDiv ξ (⇑(lerayFourierData s (lerayProj s x)) ξ) = 0 := by
  rw [lerayFourierData_lerayProj]
  exact lerayPointwiseMap_divFree _

/-- Conversely, `H^s` fields whose Fourier data is a.e. divergence-free are fixed
by the Leray projector. Together with `lerayProj_divFree` and `lerayProj_idem`,
this characterizes the range of `lerayProj s` as exactly the divergence-free fields. -/
theorem lerayProj_of_divFree (s : ℝ)
    (x : SobolevSpace (E := E) (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) s)
    (h : ∀ᵐ ξ ∂(volume : Measure E), lerayDiv ξ (⇑(lerayFourierData s x) ξ) = 0) :
    lerayProj s x = x := by
  apply (sobolevEquiv s).injective
  show sobolevRep (lerayProj s x).mem = sobolevRep x.mem
  apply (MeasureTheory.Lp.fourierTransformₗᵢ E
    (EuclideanSpace ℂ (Fin (Module.finrank ℝ E)))).injective
  show lerayFourierData s (lerayProj s x) = lerayFourierData s x
  rw [lerayFourierData_lerayProj]
  exact lerayPointwiseMap_of_divFree _ h

/-- The Leray projector annihilates gradient fields: if the Fourier data of `x` is
a.e. parallel to the frequency vector (the Fourier-side form of being a gradient),
then `lerayProj s x = 0`. -/
theorem lerayProj_eq_zero_of_parallel (s : ℝ)
    (x : SobolevSpace (E := E) (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) s)
    (h : ∀ᵐ ξ ∂(volume : Measure E), ∃ a : ℂ,
      ⇑(lerayFourierData s x) ξ = a • lerayVec ξ) :
    lerayProj s x = 0 := by
  have hdata : lerayFourierData s (lerayProj s x) = 0 := by
    rw [lerayFourierData_lerayProj]
    exact lerayPointwiseMap_eq_zero_of_parallel _ h
  have hrep : sobolevRep (lerayProj s x).mem = 0 := by
    apply (MeasureTheory.Lp.fourierTransformₗᵢ E
      (EuclideanSpace ℂ (Fin (Module.finrank ℝ E)))).injective
    rw [map_zero]
    exact hdata
  apply (sobolevEquiv s).injective
  rw [map_zero]
  show sobolevRep (lerayProj s x).mem = 0
  exact hrep

end Leray

end NSFoundations
