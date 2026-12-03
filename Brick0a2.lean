/-
Brick 0a, part 2 — convolution Young inequality: the (1,2,2) and (1,1,1)
specializations, built on the Minkowski integral inequality of Brick0a1.

⚠️ STATEMENT AUDIT (found this shift, probe-verified in Lean): the general
statement drafted in `Brick0a_statement.lean`, phrased with
`ENNReal.HolderTriple p q r`, is FALSE as written. `HolderTriple` encodes
`1/p + 1/q = 1/r` (the Hölder *product* condition, the hypothesis of
`MemLp.smul`), not Young's condition `1/p + 1/q = 1 + 1/r`. Concretely,
`HolderTriple 2 2 1` holds, yet on `E = ℝ` the function
`f = g = fun x => (1 + |x|) ^ (-3/4 : ℝ)` lies in `L²` while
`f ⋆ f ∉ L¹` (near `x = 0` the convolution behaves like `x ^ (-1/2 : ℝ)`),
so the drafted implication fails at `(p, q, r) = (2, 2, 1)`; and
`HolderTriple 1 2 2` is false (provably, by `ENNReal.holderTriple_iff` +
`norm_num`), so the (1,2,2) case needed downstream cannot be obtained by
specializing the drafted statement either. The theorems below are therefore
stated standalone, with concrete exponents and no `HolderTriple` hypothesis;
their content is the true Young inequality at (1,2,2) and (1,1,1). A correct
general form would use the plain equation `p⁻¹ + q⁻¹ = 1 + r⁻¹` as its
hypothesis; see the shift report.
-/

import Brick0a1
import Mathlib.Analysis.Convolution

open MeasureTheory
open scoped Convolution ENNReal

namespace NSFoundations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For ℂ-valued functions, `eLpNorm` at `p = 1` is the lintegral of the
enorm. -/
theorem eLpNorm_one_eq_lintegral_enorm {γ : Type*} [MeasurableSpace γ]
    (f : γ → ℂ) (μ : Measure γ) :
    eLpNorm f 1 μ = ∫⁻ x, ‖f x‖ₑ ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]

/-- The convolution of two a.e. strongly measurable functions, with
`L = ContinuousLinearMap.mul ℂ ℂ`, is a.e. strongly measurable. -/
theorem aestronglyMeasurable_convolution_mul {f g : E → ℂ}
    (hf : AEStronglyMeasurable f (volume : Measure E))
    (hg : AEStronglyMeasurable g (volume : Measure E)) :
    AEStronglyMeasurable (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g)
      (volume : Measure E) := by
  have h := (hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hg).integral_prod_right'
  have hfun : (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g)
      = fun x => ∫ t, (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x - t))
        ∂(volume : Measure E) :=
    funext fun _ => rfl
  rw [hfun]
  exact h

/-- For fixed `t`, the L²-norm of `x ↦ f t * g (x - t)` equals
`‖f t‖ₑ * ‖g‖₂`: pull the constant out and use translation invariance of
Lebesgue measure (the substitution is performed *before* splitting off the
constant, so no measurability of the translated function is needed). -/
theorem eLpNorm_mul_sub (f g : E → ℂ)
    (hg : AEStronglyMeasurable g (volume : Measure E)) (t : E) :
    eLpNorm (fun x => (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x - t))) 2
        (volume : Measure E)
      = ‖f t‖ₑ * eLpNorm g 2 (volume : Measure E) := by
  have hH : ∀ x, ‖(ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x - t))‖ₑ ^ (2 : ℝ)
      = (‖f t‖ₑ * ‖g (x - t)‖ₑ) ^ (2 : ℝ) := fun x => by
    rw [ContinuousLinearMap.mul_apply', enorm_mul]
  calc eLpNorm (fun x => (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x - t))) 2
        (volume : Measure E)
      = (∫⁻ x, ‖(ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x - t))‖ₑ ^ (2 : ℝ)
          ∂(volume : Measure E)) ^ (1 / 2 : ℝ) := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
          simp only [ENNReal.toReal_ofNat]
    _ = (∫⁻ x, (‖f t‖ₑ * ‖g (x - t)‖ₑ) ^ (2 : ℝ) ∂(volume : Measure E)) ^ (1 / 2 : ℝ) := by
          refine congrArg (fun z => z ^ (1 / 2 : ℝ)) ?_
          exact lintegral_congr_ae (Filter.Eventually.of_forall hH)
    _ = (∫⁻ u, (‖f t‖ₑ * ‖g u‖ₑ) ^ (2 : ℝ) ∂(volume : Measure E)) ^ (1 / 2 : ℝ) := by
          refine congrArg (fun z => z ^ (1 / 2 : ℝ)) ?_
          exact lintegral_sub_right_eq_self (fun u => (‖f t‖ₑ * ‖g u‖ₑ) ^ (2 : ℝ)) t
    _ = (‖f t‖ₑ ^ (2 : ℝ) * ∫⁻ u, ‖g u‖ₑ ^ (2 : ℝ) ∂(volume : Measure E)) ^ (1 / 2 : ℝ) := by
          refine congrArg (fun z => z ^ (1 / 2 : ℝ)) ?_
          calc ∫⁻ u, (‖f t‖ₑ * ‖g u‖ₑ) ^ (2 : ℝ) ∂(volume : Measure E)
              = ∫⁻ u, ‖f t‖ₑ ^ (2 : ℝ) * ‖g u‖ₑ ^ (2 : ℝ) ∂(volume : Measure E) :=
                lintegral_congr_ae (Filter.Eventually.of_forall fun u =>
                  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num))
            _ = ‖f t‖ₑ ^ (2 : ℝ) * ∫⁻ u, ‖g u‖ₑ ^ (2 : ℝ) ∂(volume : Measure E) :=
                lintegral_const_mul'' _ (hg.enorm.pow_const (2 : ℝ))
    _ = ‖f t‖ₑ * eLpNorm g 2 (volume : Measure E) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          refine congrArg₂ (· * ·) ?_ ?_
          · rw [← ENNReal.rpow_mul]; norm_num
          · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
            simp only [ENNReal.toReal_ofNat]

/-- **Convolution Young inequality, (1,2,2) case** — the must-hit line of this
brick: for `f ∈ L¹` and `g ∈ L²` on a finite-dimensional real inner product
space `E` with Lebesgue measure, the convolution `f ⋆ g` (with
`L = ContinuousLinearMap.mul ℂ ℂ`) lies in `L²`, and
`‖f ⋆ g‖₂ ≤ ‖f‖₁ ‖g‖₂`. Proved by applying the Bochner-form Minkowski
integral inequality of Brick0a1 to the convolution integrand. -/
theorem memLp_convolution_young_one_two_two {f g : E → ℂ}
    (hf : MemLp f 1 (volume : Measure E)) (hg : MemLp g 2 (volume : Measure E)) :
    MemLp (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) 2
        (volume : Measure E) ∧
    eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) 2
        (volume : Measure E)
      ≤ eLpNorm f 1 (volume : Measure E) * eLpNorm g 2 (volume : Measure E) := by
  have hF : AEStronglyMeasurable
      (Function.uncurry fun t x => (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x - t)))
      ((volume : Measure E).prod (volume : Measure E)) :=
    (hf.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
      hg.aestronglyMeasurable).prod_swap
  have hbound := eLpNorm_integral_le_lintegral_eLpNorm_two hF
  have hfun : (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g)
      = fun x => ∫ t, (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x - t))
        ∂(volume : Measure E) :=
    funext fun _ => rfl
  have hnorm : eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) 2
        (volume : Measure E)
      ≤ eLpNorm f 1 (volume : Measure E) * eLpNorm g 2 (volume : Measure E) := by
    calc eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) 2
          (volume : Measure E)
        = eLpNorm (fun x => ∫ t, (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x - t))
            ∂(volume : Measure E)) 2 (volume : Measure E) := by rw [hfun]
      _ ≤ ∫⁻ t, eLpNorm (fun x => (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x - t))) 2
            (volume : Measure E) ∂(volume : Measure E) := hbound
      _ = ∫⁻ t, ‖f t‖ₑ * eLpNorm g 2 (volume : Measure E) ∂(volume : Measure E) :=
          lintegral_congr_ae (Filter.Eventually.of_forall fun t =>
            eLpNorm_mul_sub f g hg.aestronglyMeasurable t)
      _ = (∫⁻ t, ‖f t‖ₑ ∂(volume : Measure E)) * eLpNorm g 2 (volume : Measure E) :=
          lintegral_mul_const'' _ hf.aestronglyMeasurable.enorm
      _ = eLpNorm f 1 (volume : Measure E) * eLpNorm g 2 (volume : Measure E) := by
          rw [eLpNorm_one_eq_lintegral_enorm]
  exact ⟨⟨aestronglyMeasurable_convolution_mul hf.aestronglyMeasurable
      hg.aestronglyMeasurable,
    lt_of_le_of_lt hnorm (ENNReal.mul_lt_top hf.2 hg.2)⟩, hnorm⟩

/-- **Convolution Young inequality, (1,1,1) case**: `‖f ⋆ g‖₁ ≤ ‖f‖₁ ‖g‖₁`.
Proved directly by Tonelli's theorem and translation invariance. -/
theorem memLp_convolution_young_one_one_one {f g : E → ℂ}
    (hf : MemLp f 1 (volume : Measure E)) (hg : MemLp g 1 (volume : Measure E)) :
    MemLp (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) 1
        (volume : Measure E) ∧
    eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) 1
        (volume : Measure E)
      ≤ eLpNorm f 1 (volume : Measure E) * eLpNorm g 1 (volume : Measure E) := by
  -- Pointwise bound of the convolution by the lintegral of the product.
  have hpt : ∀ x, ‖(f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) x‖ₑ
      ≤ ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂(volume : Measure E) := by
    intro x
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
  -- Joint a.e. measurability of the product integrand, for Tonelli.
  have hΨ : AEMeasurable (Function.uncurry fun x t => ‖f t‖ₑ * ‖g (x - t)‖ₑ)
      ((volume : Measure E).prod (volume : Measure E)) := by
    have h := (hf.aestronglyMeasurable.convolution_integrand
      (ContinuousLinearMap.mul ℂ ℂ) hg.aestronglyMeasurable).enorm
    have hEq : (fun p : E × E => ‖(ContinuousLinearMap.mul ℂ ℂ) (f p.2)
        (g (p.1 - p.2))‖ₑ)
        =ᵐ[(volume : Measure E).prod (volume : Measure E)]
        (fun p : E × E => ‖f p.2‖ₑ * ‖g (p.1 - p.2)‖ₑ) :=
      Filter.Eventually.of_forall fun p => by
        show ‖(ContinuousLinearMap.mul ℂ ℂ) (f p.2) (g (p.1 - p.2))‖ₑ
          = ‖f p.2‖ₑ * ‖g (p.1 - p.2)‖ₑ
        rw [ContinuousLinearMap.mul_apply', enorm_mul]
    exact AEMeasurable.congr h hEq
  -- The inner integral at fixed `t`, by substitution then splitting.
  have hinner : ∀ t, ∫⁻ x, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂(volume : Measure E)
      = ‖f t‖ₑ * eLpNorm g 1 (volume : Measure E) := fun t => by
    calc ∫⁻ x, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂(volume : Measure E)
        = ∫⁻ u, ‖f t‖ₑ * ‖g u‖ₑ ∂(volume : Measure E) :=
          lintegral_sub_right_eq_self (fun u => ‖f t‖ₑ * ‖g u‖ₑ) t
      _ = ‖f t‖ₑ * ∫⁻ u, ‖g u‖ₑ ∂(volume : Measure E) :=
          lintegral_const_mul'' _ hg.aestronglyMeasurable.enorm
      _ = ‖f t‖ₑ * eLpNorm g 1 (volume : Measure E) := by
          rw [eLpNorm_one_eq_lintegral_enorm]
  have hnorm : eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) 1
        (volume : Measure E)
      ≤ eLpNorm f 1 (volume : Measure E) * eLpNorm g 1 (volume : Measure E) := by
    calc eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) 1
          (volume : Measure E)
        = ∫⁻ x, ‖(f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure E)] g) x‖ₑ
            ∂(volume : Measure E) := eLpNorm_one_eq_lintegral_enorm _ _
      _ ≤ ∫⁻ x, ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂(volume : Measure E)
            ∂(volume : Measure E) :=
          lintegral_mono_ae (Filter.Eventually.of_forall hpt)
      _ = ∫⁻ t, ∫⁻ x, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂(volume : Measure E)
            ∂(volume : Measure E) :=
          lintegral_lintegral_swap hΨ
      _ = ∫⁻ t, ‖f t‖ₑ * eLpNorm g 1 (volume : Measure E) ∂(volume : Measure E) :=
          lintegral_congr_ae (Filter.Eventually.of_forall hinner)
      _ = (∫⁻ t, ‖f t‖ₑ ∂(volume : Measure E)) * eLpNorm g 1 (volume : Measure E) :=
          lintegral_mul_const'' _ hf.aestronglyMeasurable.enorm
      _ = eLpNorm f 1 (volume : Measure E) * eLpNorm g 1 (volume : Measure E) := by
          simp only [eLpNorm_one_eq_lintegral_enorm]
  exact ⟨⟨aestronglyMeasurable_convolution_mul hf.aestronglyMeasurable
      hg.aestronglyMeasurable,
    lt_of_le_of_lt hnorm (ENNReal.mul_lt_top hf.2 hg.2)⟩, hnorm⟩

end NSFoundations
