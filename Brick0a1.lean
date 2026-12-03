/-
Brick 0a, part 1 — the Minkowski integral inequality (prerequisite mini-brick).

The pinned Mathlib tree contains no Minkowski integral inequality and no
convolution Young inequality (route memo §1, grep-verified). This file builds
the ℝ≥0∞ (lintegral) form of Minkowski at exponent p = 1 (where it is
Tonelli's theorem) and at p = 2 (via Cauchy–Schwarz, i.e.
`ENNReal.lintegral_mul_le_Lp_mul_Lq` at the real conjugate pair (2, 2)),
plus the Bochner-valued corollary at p = 2 that the convolution Young proof
in Brick0a2 consumes.

Conventions follow BrickI3/BrickI4: top-level module, `NSFoundations`
namespace, compiled inside the formal-conjectures lake environment.
-/

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
open scoped ENNReal

namespace NSFoundations

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- For ℝ≥0∞-valued functions, `eLpNorm` at `p = 2` is the square root of the
lintegral of the square. -/
theorem eLpNorm_two_eq (G : β → ℝ≥0∞) (μ : Measure β) :
    eLpNorm G 2 μ = (∫⁻ x, G x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, enorm_eq_self]

/-- For ℝ≥0∞-valued functions, `eLpNorm` at `p = 1` is the lintegral itself. -/
theorem eLpNorm_one_eq (G : β → ℝ≥0∞) (μ : Measure β) :
    eLpNorm G 1 μ = ∫⁻ x, G x ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_one, enorm_eq_self, ENNReal.rpow_one, div_one]

/-- In ℝ≥0∞, rpow with exponent `2` is squaring. -/
theorem ennreal_rpow_two (a : ℝ≥0∞) : a ^ (2 : ℝ) = a * a := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, pow_two]

/-- From `a ^ (2 : ℝ) ≤ b ^ (2 : ℝ)` conclude `a ≤ b` in ℝ≥0∞, by applying the
monotone `(1/2 : ℝ)`-power and the rpow round trip. -/
theorem ennreal_le_of_rpow_two_le {a b : ℝ≥0∞} (h : a ^ (2 : ℝ) ≤ b ^ (2 : ℝ)) :
    a ≤ b := by
  have e1 : (a ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = a := by
    rw [← ENNReal.rpow_mul]; norm_num
  have e2 : (b ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = b := by
    rw [← ENNReal.rpow_mul]; norm_num
  have h1 := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [e1, e2] at h1

/-- **Minkowski integral inequality, p = 1** (this case is Tonelli's theorem):
the L¹-norm of a parameter integral is at most the integral of the L¹-norms. -/
theorem eLpNorm_lintegral_le_lintegral_eLpNorm_one [SFinite μ] [SFinite ν]
    {Φ : α → β → ℝ≥0∞} (hΦ : AEMeasurable (Function.uncurry Φ) (μ.prod ν)) :
    eLpNorm (fun x => ∫⁻ t, Φ t x ∂μ) 1 ν ≤ ∫⁻ t, eLpNorm (Φ t) 1 ν ∂μ := by
  calc eLpNorm (fun x => ∫⁻ t, Φ t x ∂μ) 1 ν
      = ∫⁻ x, ∫⁻ t, Φ t x ∂μ ∂ν := eLpNorm_one_eq _ _
    _ = ∫⁻ t, ∫⁻ x, Φ t x ∂ν ∂μ := (lintegral_lintegral_swap hΦ).symm
    _ ≤ ∫⁻ t, eLpNorm (Φ t) 1 ν ∂μ :=
        le_of_eq (lintegral_congr_ae (Filter.Eventually.of_forall fun t =>
          (eLpNorm_one_eq (Φ t) ν).symm))

/-- **Minkowski integral inequality, p = 2, measurable case**: the L²-norm of a
parameter integral is at most the integral of the L²-norms. Proved by squaring
both sides and applying Cauchy–Schwarz pointwise in the two parameters. -/
theorem eLpNorm_lintegral_le_lintegral_eLpNorm_two_of_measurable [SFinite μ] [SFinite ν]
    {Φ : α → β → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) :
    eLpNorm (fun x => ∫⁻ t, Φ t x ∂μ) 2 ν ≤ ∫⁻ t, eLpNorm (Φ t) 2 ν ∂μ := by
  have hΦt : ∀ t, Measurable (Φ t) := fun t => hΦ.comp measurable_prodMk_left
  have hΦx : ∀ x, Measurable (fun t => Φ t x) := fun x => hΦ.comp measurable_prodMk_right
  -- The function `t ↦ eLpNorm (Φ t) 2 ν` is measurable.
  have hB : Measurable fun t => eLpNorm (Φ t) 2 ν := by
    have hrpow : Measurable fun a : ℝ≥0∞ => a ^ (1 / 2 : ℝ) := by fun_prop
    have h2 : Measurable fun t => ∫⁻ x, Φ t x ^ (2 : ℝ) ∂ν :=
      (hΦ.pow_const (2 : ℝ)).lintegral_prod_right
    have hfun : (fun t => eLpNorm (Φ t) 2 ν)
        = fun t => (∫⁻ x, Φ t x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
      funext fun t => eLpNorm_two_eq _ _
    rw [hfun]
    exact hrpow.comp h2
  -- Cauchy–Schwarz, pointwise in the two parameters.
  have hCS : ∀ t s, ∫⁻ x, Φ t x * Φ s x ∂ν ≤ eLpNorm (Φ t) 2 ν * eLpNorm (Φ s) 2 ν := by
    intro t s
    calc ∫⁻ x, Φ t x * Φ s x ∂ν
        ≤ (∫⁻ x, Φ t x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
            * (∫⁻ x, Φ s x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq ν (by constructor <;> norm_num)
            (hΦt t).aemeasurable (hΦt s).aemeasurable
      _ = eLpNorm (Φ t) 2 ν * eLpNorm (Φ s) 2 ν := by
          rw [eLpNorm_two_eq, eLpNorm_two_eq]
  -- The squared comparison.
  have key : (∫⁻ x, (∫⁻ t, Φ t x ∂μ) ^ (2 : ℝ) ∂ν)
      ≤ (∫⁻ t, eLpNorm (Φ t) 2 ν ∂μ) * (∫⁻ t, eLpNorm (Φ t) 2 ν ∂μ) := by
    calc ∫⁻ x, (∫⁻ t, Φ t x ∂μ) ^ (2 : ℝ) ∂ν
        = ∫⁻ x, (∫⁻ t, Φ t x ∂μ) * (∫⁻ s, Φ s x ∂μ) ∂ν :=
          lintegral_congr_ae (Filter.Eventually.of_forall fun x => ennreal_rpow_two _)
      _ = ∫⁻ x, ∫⁻ t, ∫⁻ s, Φ t x * Φ s x ∂μ ∂μ ∂ν :=
          lintegral_congr_ae (Filter.Eventually.of_forall fun x => by
            exact (lintegral_lintegral_mul (hΦx x).aemeasurable
              (hΦx x).aemeasurable).symm)
      _ = ∫⁻ t, ∫⁻ s, ∫⁻ x, Φ t x * Φ s x ∂ν ∂μ ∂μ := by
          have hK : AEMeasurable
              (fun p : (β × α) × α => Φ p.1.2 p.1.1 * Φ p.2 p.1.1) ((ν.prod μ).prod μ) :=
            ((hΦ.comp (by fun_prop : Measurable
                fun p : (β × α) × α => (p.1.2, p.1.1))).mul
              (hΦ.comp (by fun_prop : Measurable
                fun p : (β × α) × α => (p.2, p.1.1)))).aemeasurable
          have h1 : AEMeasurable
              (Function.uncurry fun x t => ∫⁻ s, Φ t x * Φ s x ∂μ) (ν.prod μ) :=
            hK.lintegral_prod_right'
          rw [lintegral_lintegral_swap h1]
          refine lintegral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          have h2 : AEMeasurable
              (Function.uncurry fun x s => Φ t x * Φ s x) (ν.prod μ) :=
            ((hΦ.comp (measurable_const.prodMk measurable_fst)).mul
              (hΦ.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
          exact lintegral_lintegral_swap h2
      _ ≤ ∫⁻ t, ∫⁻ s, eLpNorm (Φ t) 2 ν * eLpNorm (Φ s) 2 ν ∂μ ∂μ :=
          lintegral_mono_ae (Filter.Eventually.of_forall fun t =>
            lintegral_mono_ae (Filter.Eventually.of_forall fun s => hCS t s))
      _ = (∫⁻ t, eLpNorm (Φ t) 2 ν ∂μ) * (∫⁻ t, eLpNorm (Φ t) 2 ν ∂μ) :=
          lintegral_lintegral_mul hB.aemeasurable hB.aemeasurable
  -- Take square roots.
  apply ennreal_le_of_rpow_two_le
  calc (eLpNorm (fun x => ∫⁻ t, Φ t x ∂μ) 2 ν) ^ (2 : ℝ)
      = ∫⁻ x, (∫⁻ t, Φ t x ∂μ) ^ (2 : ℝ) ∂ν := by
          rw [eLpNorm_two_eq, ← ENNReal.rpow_mul]
          norm_num
    _ ≤ (∫⁻ t, eLpNorm (Φ t) 2 ν ∂μ) * (∫⁻ t, eLpNorm (Φ t) 2 ν ∂μ) := key
    _ = (∫⁻ t, eLpNorm (Φ t) 2 ν ∂μ) ^ (2 : ℝ) := (ennreal_rpow_two _).symm

/-- **Minkowski integral inequality, p = 2**: the L²-norm of a parameter
integral is at most the integral of the L²-norms. Reduced to the measurable
case by replacing `Φ` with a measurable representative and transporting along
the a.e. equality of all sections. -/
theorem eLpNorm_lintegral_le_lintegral_eLpNorm_two [SFinite μ] [SFinite ν]
    {Φ : α → β → ℝ≥0∞} (hΦ : AEMeasurable (Function.uncurry Φ) (μ.prod ν)) :
    eLpNorm (fun x => ∫⁻ t, Φ t x ∂μ) 2 ν ≤ ∫⁻ t, eLpNorm (Φ t) 2 ν ∂μ := by
  obtain ⟨Φ', hΦ'meas, hΦeq⟩ : ∃ Φ' : α → β → ℝ≥0∞,
      Measurable (Function.uncurry Φ') ∧
        Function.uncurry Φ =ᵐ[μ.prod ν] Function.uncurry Φ' :=
    ⟨Function.curry (hΦ.mk (Function.uncurry Φ)), hΦ.measurable_mk, hΦ.ae_eq_mk⟩
  -- Sections of the a.e. equality, in each variable separately.
  have hsec_t : ∀ᵐ t ∂μ, Φ t =ᵐ[ν] Φ' t :=
    MeasureTheory.Measure.ae_ae_eq_of_ae_eq_uncurry hΦeq
  have hsec_x : ∀ᵐ x ∂ν, (fun t => Φ t x) =ᵐ[μ] (fun t => Φ' t x) := by
    have hswap : ∀ᵐ w ∂(ν.prod μ), Φ w.2 w.1 = Φ' w.2 w.1 := by
      have h := hΦeq
      rw [← Measure.prod_swap] at h
      exact ae_of_ae_map (μ := ν.prod μ) (f := Prod.swap)
        measurable_swap.aemeasurable h
    exact MeasureTheory.Measure.ae_ae_of_ae_prod hswap
  -- Both sides of the conclusion agree with their `Φ'` counterparts.
  have hG : (fun x => ∫⁻ t, Φ t x ∂μ) =ᵐ[ν] (fun x => ∫⁻ t, Φ' t x ∂μ) :=
    hsec_x.mono fun x hx => lintegral_congr_ae hx
  have hB : (∫⁻ t, eLpNorm (Φ t) 2 ν ∂μ) = ∫⁻ t, eLpNorm (Φ' t) 2 ν ∂μ :=
    lintegral_congr_ae (hsec_t.mono fun t ht => eLpNorm_congr_ae ht)
  rw [hB, eLpNorm_congr_ae hG]
  exact eLpNorm_lintegral_le_lintegral_eLpNorm_two_of_measurable hΦ'meas

/-- **Minkowski integral inequality, p = 2, Bochner form**: for a jointly a.e.
strongly measurable `F : α → β → ℂ`, the L²-norm of the Bochner integral
`x ↦ ∫ t, F t x ∂μ` is at most the integral of the L²-norms. -/
theorem eLpNorm_integral_le_lintegral_eLpNorm_two [SFinite μ] [SFinite ν]
    {F : α → β → ℂ} (hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν)) :
    eLpNorm (fun x => ∫ t, F t x ∂μ) 2 ν ≤ ∫⁻ t, eLpNorm (F t) 2 ν ∂μ := by
  -- Pointwise, the Bochner integral is bounded by the lintegral of the enorms.
  have hpt : ∀ x, ‖∫ t, F t x ∂μ‖ₑ ≤ ‖∫⁻ t, ‖F t x‖ₑ ∂μ‖ₑ := by
    intro x
    calc ‖∫ t, F t x ∂μ‖ₑ
        = ENNReal.ofReal ‖∫ t, F t x ∂μ‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (∫⁻ t, ENNReal.ofReal ‖F t x‖ ∂μ).toReal :=
          ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)
      _ ≤ ∫⁻ t, ‖F t x‖ₑ ∂μ :=
          le_trans ENNReal.ofReal_toReal_le
            (lintegral_mono_ae (Filter.Eventually.of_forall fun t =>
              le_of_eq (ofReal_norm _)))
      _ = ‖∫⁻ t, ‖F t x‖ₑ ∂μ‖ₑ := (enorm_eq_self _).symm
  -- The identity `eLpNorm (fun x => ‖F t x‖ₑ) 2 ν = eLpNorm (F t) 2 ν`.
  have hident : ∀ t, eLpNorm (fun x => ‖F t x‖ₑ) 2 ν = eLpNorm (F t) 2 ν := by
    intro t
    rw [eLpNorm_two_eq,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
    simp only [ENNReal.toReal_ofNat]
  refine le_trans (eLpNorm_mono_enorm_ae (Filter.Eventually.of_forall hpt)) ?_
  refine le_trans (eLpNorm_lintegral_le_lintegral_eLpNorm_two hF.enorm) ?_
  exact lintegral_mono_ae (Filter.Eventually.of_forall fun t => le_of_eq (hident t))

end NSFoundations
