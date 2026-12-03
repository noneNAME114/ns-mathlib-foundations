/-
Brick (ii), phase 1: the heat semigroup as a Fourier multiplier, with the
smoothing estimate.

Contents:
* `delta_eq_fourierMultiplierCLM` — the convention record: under Mathlib's
  Fourier transform, `Δ` on Schwartz functions is the multiplier with symbol
  `-(2π)²‖ξ‖²` (library lemma), so `e^{tΔ}` has symbol
  `exp (-(2π)²·t·‖ξ‖²)`, which is `heatSymbol t`.
* Scalar core: `rpow_mul_exp_neg_le` (the exact maximum of `u^{σ/2} e^{-u}`),
  its rescaled form `rpow_mul_exp_neg_le_of_mul`, the weight split
  `one_add_norm_sq_rpow_le`, and the pointwise symbol bounds
  `heatSmoothSymbol_norm_le` / `heatSymbol_norm_le`.
  NOTE (statement audit): the naive bound `≤ C·t^{−σ/2}` for all `t > 0` is
  false (see `BrickII_statement.lean`, where a counterexample is proved); the
  correct form proved here is `≤ heatSmoothConst σ · (1 + t^{−σ/2})`, with the
  pure form on `0 < t ≤ 1` as `norm_heatSobolevLinearMap_le_of_le_one`.
* Temperate growth of the Gaussian: `hasTemperateGrowth_exp_neg_mul_norm_sq`
  (via `HasTemperateGrowth.comp'` on `Set.Iic 0`, where every derivative of
  `exp` is `exp` itself), hence of `heatSymbol` and `heatSmoothSymbol`.
* The key identity `besselPotential_heatSymbol`:
  `besselPotential (s+σ) ∘ e^{tΔ} = (smoothing multiplier) ∘ besselPotential s`,
  the representative bounds `heat_rep_bound` / `heat_rep_bound_zero`, and the
  membership corollaries.
* Packaging: `heatSobolevCLM (t > 0) : SobolevSpace s →L[ℂ] SobolevSpace (s+σ)`
  with the smoothing bound, and the contraction family
  `heatCLM (t ≥ 0) : SobolevSpace s →L[ℂ] SobolevSpace s` with
  `‖heatCLM t x‖ ≤ ‖x‖`, the semigroup law `heatCLM_add` and `heatCLM_zero`.
-/

import BrickI2

open FourierTransform TemperedDistribution MeasureTheory ENNReal
open scoped SchwartzMap Real Laplacian

namespace NSFoundations

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ## The symbol and the convention -/

/-- The heat symbol: the Fourier multiplier of `e^{tΔ}` under Mathlib's Fourier
convention, where `Δ` has symbol `-(2π)²‖ξ‖²` (see
`delta_eq_fourierMultiplierCLM`). As a real Gaussian cast to `ℂ`:
`heatSymbol t ξ = exp (-(2π)²·t·‖ξ‖²)`. -/
noncomputable def heatSymbol (t : ℝ) : E → ℂ :=
  fun ξ ↦ Complex.ofReal (Real.exp (-((2 * π) ^ 2 * t * ‖ξ‖ ^ 2)))

/-- The smoothing symbol: `(1 + ‖ξ‖²)^{σ/2}` times the heat symbol. This is the
symbol of the multiplier that appears when the `H^{s+σ}` Bessel weight is
pushed through the heat flow (see `besselPotential_heatSymbol`). -/
noncomputable def heatSmoothSymbol (t σ : ℝ) : E → ℂ :=
  fun ξ ↦ Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ (σ / 2) *
    Real.exp (-((2 * π) ^ 2 * t * ‖ξ‖ ^ 2)))

/-- The explicit smoothing constant:
`C(σ) = 2^{σ/2} · (1 + (σ / (8π²e))^{σ/2})`. -/
noncomputable def heatSmoothConst (σ : ℝ) : ℝ :=
  (2 : ℝ) ^ (σ / 2) * (1 + (σ / (8 * π ^ 2 * Real.exp 1)) ^ (σ / 2))

/-- Convention record (library lemma): on Schwartz functions, `Δ` is the
Fourier multiplier with symbol `ξ ↦ -(2π)²‖ξ‖²`. Hence `e^{tΔ}` has symbol
`exp (t · (-(2π)²‖ξ‖²)) = heatSymbol t`. -/
theorem delta_eq_fourierMultiplierCLM (f : 𝓢(E, F)) :
    Δ f = -(2 * π) ^ 2 • SchwartzMap.fourierMultiplierCLM F (‖·‖ ^ 2) f :=
  SchwartzMap.laplacian_eq_fourierMultiplierCLM f

/-! ## Scalar core -/

/-- The exact maximum bound for `u^{σ/2} e^{-u}`: the maximum is attained at
`u = σ/2`, giving `(σ/(2e))^{σ/2}`. Proved through `log w ≤ w - 1`. -/
theorem rpow_mul_exp_neg_le {σ : ℝ} (hσ : 0 < σ) {u : ℝ} (hu : 0 < u) :
    u ^ (σ / 2) * Real.exp (-u) ≤ (σ / (2 * Real.exp 1)) ^ (σ / 2) := by
  have hσ2 : (0:ℝ) < σ / 2 := by linarith
  have hbase : (0:ℝ) < σ / (2 * Real.exp 1) := div_pos hσ (by positivity)
  have hlog : Real.log u * (σ / 2) - u
      ≤ Real.log (σ / (2 * Real.exp 1)) * (σ / 2) := by
    have hw : (0:ℝ) < u / (σ / 2) := div_pos hu hσ2
    have h1 : Real.log (u / (σ / 2)) ≤ u / (σ / 2) - 1 :=
      Real.log_le_sub_one_of_pos hw
    have h2 : Real.log (u / (σ / 2)) = Real.log u - Real.log (σ / 2) :=
      Real.log_div (ne_of_gt hu) (ne_of_gt hσ2)
    have h3 : Real.log (σ / (2 * Real.exp 1)) = Real.log (σ / 2) - 1 := by
      have e1 : σ / (2 * Real.exp 1) = (σ / 2) / Real.exp 1 := by ring
      rw [e1, Real.log_div (ne_of_gt hσ2) (Real.exp_ne_zero 1), Real.log_exp]
    rw [h3]
    have h4 : (σ / 2) * Real.log (u / (σ / 2)) ≤ u - σ / 2 := by
      have h5 : (σ / 2) * (u / (σ / 2) - 1) = u - σ / 2 := by field_simp
      rw [← h5]
      exact mul_le_mul_of_nonneg_left h1 hσ2.le
    rw [h2] at h4
    linarith [h4]
  have hLHS : u ^ (σ / 2) * Real.exp (-u)
      = Real.exp (Real.log u * (σ / 2) - u) := by
    rw [Real.rpow_def_of_pos hu, ← Real.exp_add]
    congr 1
  have hRHS : (σ / (2 * Real.exp 1)) ^ (σ / 2)
      = Real.exp (Real.log (σ / (2 * Real.exp 1)) * (σ / 2)) :=
    Real.rpow_def_of_pos hbase _
  rw [hLHS, hRHS]
  exact Real.exp_le_exp.mpr hlog

/-- Rescaled form: `r^{σ/2} e^{-a r} ≤ (σ / (2ae))^{σ/2}` for `a > 0`,
`r ≥ 0`, `σ ≥ 0` (at `σ = 0` both sides reduce to `e^{-a r} ≤ 1`). -/
theorem rpow_mul_exp_neg_le_of_mul {σ : ℝ} (hσ : 0 ≤ σ) {a r : ℝ} (ha : 0 < a)
    (hr : 0 ≤ r) :
    r ^ (σ / 2) * Real.exp (-(a * r)) ≤ (σ / (2 * a * Real.exp 1)) ^ (σ / 2) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ0
  · simp only [zero_div, Real.rpow_zero, one_mul]
    exact (Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg ha.le hr))).trans_eq
      Real.exp_zero
  rcases eq_or_lt_of_le hr with rfl | hr0
  · have hz : (0:ℝ) ^ (σ / 2) = 0 := Real.zero_rpow (by linarith : σ / 2 ≠ 0)
    simp only [hz, mul_zero, neg_zero, Real.exp_zero, zero_mul]
    exact Real.rpow_nonneg (by positivity) _
  · have hu : 0 < a * r := mul_pos ha hr0
    have key := rpow_mul_exp_neg_le hσ0 hu
    have hsplit : (a * r) ^ (σ / 2) = a ^ (σ / 2) * r ^ (σ / 2) :=
      Real.mul_rpow ha.le hr
    have hapos : (0:ℝ) < a ^ (σ / 2) := Real.rpow_pos_of_pos ha _
    have htarget : (σ / (2 * a * Real.exp 1)) ^ (σ / 2)
        = (σ / (2 * Real.exp 1)) ^ (σ / 2) / a ^ (σ / 2) := by
      rw [← Real.div_rpow (by positivity : (0:ℝ) ≤ σ / (2 * Real.exp 1)) ha.le,
        div_div]
      congr 1
      ring
    rw [htarget]
    rw [le_div_iff₀ hapos]
    calc (r ^ (σ / 2) * Real.exp (-(a * r))) * a ^ (σ / 2)
        = (a * r) ^ (σ / 2) * Real.exp (-(a * r)) := by rw [hsplit]; ring
      _ ≤ (σ / (2 * Real.exp 1)) ^ (σ / 2) := key

/-- The weight split `(1 + r)^{σ/2} ≤ 2^{σ/2} (1 + r^{σ/2})`, by distinguishing
`r ≤ 1` and `r ≥ 1`. -/
theorem one_add_norm_sq_rpow_le {σ : ℝ} (hσ : 0 ≤ σ) (ξ : E) :
    (1 + ‖ξ‖ ^ 2) ^ (σ / 2)
      ≤ (2:ℝ) ^ (σ / 2) * (1 + (‖ξ‖ ^ 2) ^ (σ / 2)) := by
  have hr : (0:ℝ) ≤ ‖ξ‖ ^ 2 := by positivity
  have h2 : (0:ℝ) < (2:ℝ) ^ (σ / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hσ2 : (0:ℝ) ≤ σ / 2 := div_nonneg hσ (by norm_num)
  have hrp : (0:ℝ) ≤ (‖ξ‖ ^ 2) ^ (σ / 2) := Real.rpow_nonneg hr _
  rcases le_total (‖ξ‖ ^ 2) 1 with h | h
  · calc (1 + ‖ξ‖ ^ 2) ^ (σ / 2) ≤ (2:ℝ) ^ (σ / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) hσ2
      _ ≤ (2:ℝ) ^ (σ / 2) * (1 + (‖ξ‖ ^ 2) ^ (σ / 2)) := by
        nlinarith [mul_nonneg h2.le hrp, h2]
  · calc (1 + ‖ξ‖ ^ 2) ^ (σ / 2) ≤ (2 * ‖ξ‖ ^ 2) ^ (σ / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) hσ2
      _ = (2:ℝ) ^ (σ / 2) * (‖ξ‖ ^ 2) ^ (σ / 2) :=
        Real.mul_rpow (by norm_num) hr
      _ ≤ (2:ℝ) ^ (σ / 2) * (1 + (‖ξ‖ ^ 2) ^ (σ / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) h2.le

theorem heatSmoothConst_nonneg {σ : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ heatSmoothConst σ :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (add_nonneg zero_le_one
      (Real.rpow_nonneg (div_nonneg hσ (by positivity)) _))

/-- **Pointwise smoothing bound (corrected form).** For `σ ≥ 0`, `t > 0`:
`‖heatSmoothSymbol t σ ξ‖ ≤ heatSmoothConst σ · (1 + t^{−σ/2})`. (The pure
`t^{−σ/2}` form for all `t > 0` is false; see the statement audit file.) -/
theorem heatSmoothSymbol_norm_le {σ : ℝ} (hσ : 0 ≤ σ) {t : ℝ} (ht : 0 < t)
    (ξ : E) :
    ‖heatSmoothSymbol t σ ξ‖ ≤ heatSmoothConst σ * (1 + t ^ (-σ / 2)) := by
  have hr : (0:ℝ) ≤ ‖ξ‖ ^ 2 := by positivity
  have ha : (0:ℝ) < (2 * π) ^ 2 * t := by positivity
  have hexp1 : Real.exp (-((2 * π) ^ 2 * t * ‖ξ‖ ^ 2)) ≤ 1 :=
    (Real.exp_le_exp.mpr (neg_nonpos.mpr
      (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2 * π) ^ 2 by positivity) ht.le)
        hr))).trans_eq Real.exp_zero
  have hnorm : ‖heatSmoothSymbol t σ ξ‖
      = (1 + ‖ξ‖ ^ 2) ^ (σ / 2) * Real.exp (-((2 * π) ^ 2 * t * ‖ξ‖ ^ 2)) := by
    simp only [heatSmoothSymbol, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show (0:ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (σ / 2) *
        Real.exp (-((2 * π) ^ 2 * t * ‖ξ‖ ^ 2)) by positivity)]
  rw [hnorm]
  have hsplit := one_add_norm_sq_rpow_le hσ ξ
  have hterm : (‖ξ‖ ^ 2) ^ (σ / 2) * Real.exp (-((2 * π) ^ 2 * t * ‖ξ‖ ^ 2))
      ≤ (σ / (8 * π ^ 2 * Real.exp 1)) ^ (σ / 2) * t ^ (-σ / 2) := by
    have h := rpow_mul_exp_neg_le_of_mul hσ ha hr
    have hconv : (σ / (2 * ((2 * π) ^ 2 * t) * Real.exp 1)) ^ (σ / 2)
        = (σ / (8 * π ^ 2 * Real.exp 1)) ^ (σ / 2) * t ^ (-σ / 2) := by
      have h1 : (2 : ℝ) * ((2 * π) ^ 2 * t) * Real.exp 1
          = (8 * π ^ 2 * Real.exp 1) * t := by ring
      have h3 : t ^ (-σ / 2) = (t ^ (σ / 2))⁻¹ := by
        rw [show (-σ / 2) = -(σ / 2) by ring, Real.rpow_neg ht.le]
      rw [h1, div_mul_eq_div_div, Real.div_rpow (by positivity) ht.le, h3,
        div_eq_mul_inv]
    rwa [hconv] at h
  have hK : (0:ℝ) ≤ (σ / (8 * π ^ 2 * Real.exp 1)) ^ (σ / 2) :=
    Real.rpow_nonneg (by positivity) _
  have hu : (0:ℝ) ≤ t ^ (-σ / 2) := Real.rpow_nonneg ht.le _
  have h2 : (0:ℝ) < (2:ℝ) ^ (σ / 2) := Real.rpow_pos_of_pos (by norm_num) _
  calc (1 + ‖ξ‖ ^ 2) ^ (σ / 2) * Real.exp (-((2 * π) ^ 2 * t * ‖ξ‖ ^ 2))
      ≤ ((2:ℝ) ^ (σ / 2) * (1 + (‖ξ‖ ^ 2) ^ (σ / 2))) *
          Real.exp (-((2 * π) ^ 2 * t * ‖ξ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right hsplit (Real.exp_pos _).le
    _ = (2:ℝ) ^ (σ / 2) * (Real.exp (-((2 * π) ^ 2 * t * ‖ξ‖ ^ 2)) +
          (‖ξ‖ ^ 2) ^ (σ / 2) * Real.exp (-((2 * π) ^ 2 * t * ‖ξ‖ ^ 2))) := by
        ring
    _ ≤ (2:ℝ) ^ (σ / 2) *
          (1 + (σ / (8 * π ^ 2 * Real.exp 1)) ^ (σ / 2) * t ^ (-σ / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hexp1 hterm) h2.le
    _ ≤ heatSmoothConst σ * (1 + t ^ (-σ / 2)) := by
        rw [heatSmoothConst]
        nlinarith [h2.le, hK, hu, mul_nonneg h2.le hK, mul_nonneg h2.le hu]

/-- Pointwise contraction bound: the heat symbol has norm `≤ 1` for `t ≥ 0`. -/
theorem heatSymbol_norm_le {t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    ‖heatSymbol t ξ‖ ≤ 1 := by
  have h : ‖heatSymbol t ξ‖
      = Real.exp (-((2 * π) ^ 2 * t * ‖ξ‖ ^ 2)) := by
    simp only [heatSymbol, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  rw [h]
  exact (Real.exp_le_exp.mpr (neg_nonpos.mpr
    (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2 * π) ^ 2 by positivity) ht)
      (show (0:ℝ) ≤ ‖ξ‖ ^ 2 by positivity)))).trans_eq Real.exp_zero

/-! ## Temperate growth of the Gaussian -/

/-- The real Gaussian `ξ ↦ exp (-(c‖ξ‖²))` (`c ≥ 0`) has temperate growth.
Proof via `HasTemperateGrowth.comp'` with `t = Set.Iic 0`: on the negative
half-line, every iterated derivative of `exp` is `exp` itself, hence `≤ 1`. -/
theorem hasTemperateGrowth_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 ≤ c) :
    (fun ξ : E ↦ Real.exp (-(c * ‖ξ‖ ^ 2))).HasTemperateGrowth := by
  refine Function.HasTemperateGrowth.comp' (g := Real.exp)
    (f := fun ξ : E ↦ -(c * ‖ξ‖ ^ 2)) (t := Set.Iic 0) ?_ (uniqueDiffOn_Iic 0)
    Real.contDiff_exp.contDiffOn ?_ ?_
  · rintro - ⟨ξ, rfl⟩
    exact Set.mem_Iic.mpr (neg_nonpos.mpr (mul_nonneg hc (by positivity)))
  · intro N
    refine ⟨0, 1, zero_le_one, fun n _ x hx ↦ ?_⟩
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
        (Real.contDiff_exp.contDiffAt.of_le (by exact_mod_cast le_top)) hx]
    have hderiv : iteratedDeriv n Real.exp x = Real.exp x := by
      have h := congrFun (iteratedDeriv_exp_const_mul n (1 : ℝ)) x
      simpa using h
    rw [hderiv]
    have hx0 : x ≤ 0 := hx
    simp only [Real.norm_eq_abs, Real.abs_exp]
    refine (Real.exp_le_exp.mpr hx0).trans_eq ?_
    simp
  · fun_prop

/-- Auxiliary, stated in lambda form (the `HasTemperateGrowth.comp` application
only elaborates when the goal is syntactically the lambda; transporting
through the definition `heatSymbol` afterwards is a plain defeq check). -/
private theorem heatSymbolTG_aux {t : ℝ} (ht : 0 ≤ t) :
    (fun ξ : E ↦ Complex.ofReal
      (Real.exp (-((2 * π) ^ 2 * t * ‖ξ‖ ^ 2)))).HasTemperateGrowth :=
  Function.Complex.hasTemperateGrowth_ofReal.comp
    (hasTemperateGrowth_exp_neg_mul_norm_sq (E := E) (c := (2 * π) ^ 2 * t)
      (mul_nonneg (show (0:ℝ) ≤ (2 * π) ^ 2 by positivity) ht))

theorem heatSymbol_hasTemperateGrowth {t : ℝ} (ht : 0 ≤ t) :
    (heatSymbol (E := E) t).HasTemperateGrowth :=
  heatSymbolTG_aux (E := E) ht

/-- Auxiliary, lambda form (see `heatSymbolTG_aux`). -/
private theorem heatSmoothSymbolTG_aux {t : ℝ} (ht : 0 ≤ t) (σ : ℝ) :
    (fun ξ : E ↦ Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ (σ / 2) *
      Real.exp (-((2 * π) ^ 2 * t * ‖ξ‖ ^ 2)))).HasTemperateGrowth :=
  Function.Complex.hasTemperateGrowth_ofReal.comp
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow E (σ / 2)).mul
      (hasTemperateGrowth_exp_neg_mul_norm_sq (E := E) (c := (2 * π) ^ 2 * t)
        (mul_nonneg (show (0:ℝ) ≤ (2 * π) ^ 2 by positivity) ht)))

theorem heatSmoothSymbol_hasTemperateGrowth {t : ℝ} (ht : 0 ≤ t) (σ : ℝ) :
    (heatSmoothSymbol (E := E) t σ).HasTemperateGrowth :=
  heatSmoothSymbolTG_aux (E := E) ht σ

/-! ## The key identity and representative bounds -/

/-- **Key identity.** Pushing the `H^{s+σ}` Bessel weight through the heat
flow produces the smoothing multiplier:
`besselPotential (s+σ) ∘ e^{tΔ} = mult ((1+‖ξ‖²)^{σ/2} e^{-(2π)²t‖ξ‖²}) ∘ besselPotential s`. -/
theorem besselPotential_heatSymbol {t : ℝ} (ht : 0 ≤ t) (s σ : ℝ)
    (f : 𝓢'(E, F)) :
    besselPotential E F (s + σ) (fourierMultiplierCLM F (heatSymbol t) f)
      = fourierMultiplierCLM F (heatSmoothSymbol t σ)
        (besselPotential E F s f) := by
  simp only [besselPotential]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply
      (heatSymbol_hasTemperateGrowth ht) (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop)
      (heatSmoothSymbol_hasTemperateGrowth ht σ)]
  have hsym : heatSymbol (E := E) t *
        (fun x : E ↦ Complex.ofReal ((1 + ‖x‖ ^ 2) ^ ((s + σ) / 2)))
      = (fun x : E ↦ Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2))) *
        heatSmoothSymbol (E := E) t σ := by
    funext ξ
    simp only [Pi.mul_apply, heatSymbol, heatSmoothSymbol, ← Complex.ofReal_mul]
    congr 1
    have hrw : (1 + ‖ξ‖ ^ 2) ^ ((s + σ) / 2)
        = (1 + ‖ξ‖ ^ 2) ^ (σ / 2) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
      rw [← Real.rpow_add (by positivity : (0:ℝ) < 1 + ‖ξ‖ ^ 2)]
      congr 1
      ring
    rw [hrw]
    ring
  rw [hsym]

theorem heatSmoothSymbol_zero (t : ℝ) :
    heatSmoothSymbol (E := E) t 0 = heatSymbol (E := E) t := by
  funext ξ
  simp [heatSmoothSymbol, heatSymbol]

/-- The Bessel representative of `e^{tΔ} f` in `H^{s+σ}`, with the smoothing
bound. -/
theorem heat_rep_bound {t : ℝ} (ht : 0 < t) {σ : ℝ} (hσ : 0 ≤ σ) {s : ℝ}
    {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) :
    ∃ w : Lp F 2 (volume : Measure E),
      besselPotential E F (s + σ) (fourierMultiplierCLM F (heatSymbol t) f)
        = (w : 𝓢'(E, F)) ∧
      ‖w‖ ≤ heatSmoothConst σ * (1 + t ^ (-σ / 2)) * ‖sobolevRep hf‖ := by
  obtain ⟨w, hw, hwbound⟩ := fourierMultiplierCLM_lp_le
    (heatSmoothSymbol_hasTemperateGrowth ht.le σ)
    (fun ξ ↦ heatSmoothSymbol_norm_le hσ ht ξ) (sobolevRep hf)
  refine ⟨w, ?_, hwbound⟩
  rw [besselPotential_heatSymbol ht.le s σ f, sobolevRep_spec hf]
  exact hw

/-- The Bessel representative of `e^{tΔ} f` in `H^s` itself, with the
contraction bound (valid for all `t ≥ 0`). -/
theorem heat_rep_bound_zero {t : ℝ} (ht : 0 ≤ t) {s : ℝ}
    {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) :
    ∃ w : Lp F 2 (volume : Measure E),
      besselPotential E F s (fourierMultiplierCLM F (heatSymbol t) f)
        = (w : 𝓢'(E, F)) ∧
      ‖w‖ ≤ ‖sobolevRep hf‖ := by
  obtain ⟨w, hw, hwbound⟩ := fourierMultiplierCLM_lp_le
    (heatSymbol_hasTemperateGrowth ht)
    (fun ξ ↦ heatSymbol_norm_le ht ξ) (sobolevRep hf)
  refine ⟨w, ?_, by simpa using hwbound⟩
  have h0 := besselPotential_heatSymbol ht s 0 f
  rw [add_zero, heatSmoothSymbol_zero, sobolevRep_spec hf] at h0
  exact h0.trans hw

/-- `e^{tΔ}` maps `H^s` into `H^{s+σ}` (for `t > 0`, `σ ≥ 0`). -/
theorem heat_memSobolev {t : ℝ} (ht : 0 < t) {σ : ℝ} (hσ : 0 ≤ σ) {s : ℝ}
    {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) :
    MemSobolev (s + σ) 2 (fourierMultiplierCLM F (heatSymbol t) f) := by
  obtain ⟨w, hw, -⟩ := heat_rep_bound ht hσ hf
  exact ⟨w, hw⟩

/-- `e^{tΔ}` preserves `H^s` (for `t ≥ 0`). -/
theorem heat_memSobolev_zero {t : ℝ} (ht : 0 ≤ t) {s : ℝ}
    {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) :
    MemSobolev s 2 (fourierMultiplierCLM F (heatSymbol t) f) := by
  obtain ⟨w, hw, -⟩ := heat_rep_bound_zero ht hf
  exact ⟨w, hw⟩

/-! ## Packaging on `SobolevSpace` -/

theorem SobolevSpace.ext {s : ℝ} {x y : SobolevSpace (E := E) (F := F) s}
    (h : x.val = y.val) : x = y :=
  Subtype.ext h

/-- The heat flow as a linear map `SobolevSpace s → SobolevSpace (s + σ)`
(for `t > 0`, `σ ≥ 0`): on underlying distributions it is the Fourier
multiplier with symbol `heatSymbol t`. -/
noncomputable def heatSobolevLinearMap (t : ℝ) (ht : 0 < t) (s σ : ℝ)
    (hσ : 0 ≤ σ) :
    SobolevSpace (E := E) (F := F) s →ₗ[ℂ]
      SobolevSpace (E := E) (F := F) (s + σ) :=
  LinearMap.codRestrict (sobolevSubmodule (s + σ))
    ((fourierMultiplierCLM F (heatSymbol t)).toLinearMap.comp
      (sobolevSubmodule s).subtype)
    (fun x ↦ by
      show MemSobolev (s + σ) 2 (fourierMultiplierCLM F (heatSymbol t) x.1)
      exact heat_memSobolev ht hσ x.2)

theorem heatSobolevLinearMap_apply_val (t : ℝ) (ht : 0 < t) (s σ : ℝ)
    (hσ : 0 ≤ σ) (x : SobolevSpace (E := E) (F := F) s) :
    (heatSobolevLinearMap t ht s σ hσ x).val
      = fourierMultiplierCLM F (heatSymbol t) x.val :=
  rfl

/-- **Smoothing estimate.** For `t > 0`, `σ ≥ 0`:
`‖e^{tΔ} x‖_{H^{s+σ}} ≤ heatSmoothConst σ · (1 + t^{−σ/2}) · ‖x‖_{H^s}`. -/
theorem norm_heatSobolevLinearMap_le (t : ℝ) (ht : 0 < t) (s σ : ℝ)
    (hσ : 0 ≤ σ) (x : SobolevSpace (E := E) (F := F) s) :
    ‖heatSobolevLinearMap t ht s σ hσ x‖
      ≤ heatSmoothConst σ * (1 + t ^ (-σ / 2)) * ‖x‖ := by
  obtain ⟨w, hw, hwbound⟩ := heat_rep_bound ht hσ x.mem
  have hrep : sobolevRep (heatSobolevLinearMap t ht s σ hσ x).mem = w := by
    apply lp_toTemperedDistributionCLM_injective (F := F)
    simp only [MeasureTheory.Lp.toTemperedDistributionCLM_apply]
    rw [← sobolevRep_spec, heatSobolevLinearMap_apply_val]
    exact hw
  calc ‖heatSobolevLinearMap t ht s σ hσ x‖
      = ‖sobolevRep (heatSobolevLinearMap t ht s σ hσ x).mem‖ :=
        (norm_sobolevRep _).symm
    _ = ‖w‖ := by rw [hrep]
    _ ≤ heatSmoothConst σ * (1 + t ^ (-σ / 2)) * ‖sobolevRep x.mem‖ := hwbound
    _ = heatSmoothConst σ * (1 + t ^ (-σ / 2)) * ‖x‖ := by
        rw [norm_sobolevRep]

/-- The heat flow as a continuous linear map `SobolevSpace s →L[ℂ]
SobolevSpace (s + σ)`, with the smoothing bound as its continuity constant. -/
noncomputable def heatSobolevCLM (t : ℝ) (ht : 0 < t) (s σ : ℝ) (hσ : 0 ≤ σ) :
    SobolevSpace (E := E) (F := F) s →L[ℂ]
      SobolevSpace (E := E) (F := F) (s + σ) :=
  (heatSobolevLinearMap t ht s σ hσ).mkContinuous
    (heatSmoothConst σ * (1 + t ^ (-σ / 2)))
    (fun x ↦ norm_heatSobolevLinearMap_le t ht s σ hσ x)

theorem heatSobolevCLM_apply_val (t : ℝ) (ht : 0 < t) (s σ : ℝ) (hσ : 0 ≤ σ)
    (x : SobolevSpace (E := E) (F := F) s) :
    (heatSobolevCLM t ht s σ hσ x).val
      = fourierMultiplierCLM F (heatSymbol t) x.val :=
  rfl

/-- **Smoothing estimate, pure form on `0 < t ≤ 1`.**
`‖e^{tΔ} x‖_{H^{s+σ}} ≤ 2·heatSmoothConst σ · t^{−σ/2} · ‖x‖_{H^s}`. -/
theorem norm_heatSobolevLinearMap_le_of_le_one (t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1) (s σ : ℝ) (hσ : 0 ≤ σ)
    (x : SobolevSpace (E := E) (F := F) s) :
    ‖heatSobolevLinearMap t ht s σ hσ x‖
      ≤ (2 * heatSmoothConst σ) * t ^ (-σ / 2) * ‖x‖ := by
  have hu : (1:ℝ) ≤ t ^ (-σ / 2) := by
    have h1 : (1:ℝ) ≤ t⁻¹ := by
      rw [inv_eq_one_div]
      exact (one_le_div ht).mpr ht1
    have h2 : t ^ (-σ / 2) = (t⁻¹) ^ (σ / 2) := by
      rw [show (-σ / 2) = -(σ / 2) by ring, Real.rpow_neg ht.le,
        Real.inv_rpow ht.le]
    rw [h2]
    calc (1:ℝ) = (1:ℝ) ^ (σ / 2) := (Real.one_rpow _).symm
      _ ≤ (t⁻¹) ^ (σ / 2) :=
        Real.rpow_le_rpow zero_le_one h1 (div_nonneg hσ (by norm_num))
  have hC : 0 ≤ heatSmoothConst σ := heatSmoothConst_nonneg hσ
  have hbound := norm_heatSobolevLinearMap_le t ht s σ hσ x
  have hx : (0:ℝ) ≤ ‖x‖ := norm_nonneg _
  refine hbound.trans ?_
  have h1 : heatSmoothConst σ * (1 + t ^ (-σ / 2))
      ≤ (2 * heatSmoothConst σ) * t ^ (-σ / 2) := by
    have hCu : heatSmoothConst σ * 1
        ≤ heatSmoothConst σ * (t ^ (-σ / 2)) :=
      mul_le_mul_of_nonneg_left hu hC
    linarith [hCu]
  exact mul_le_mul_of_nonneg_right h1 hx

/-- The heat flow as a linear endomorphism of `SobolevSpace s` (for `t ≥ 0`). -/
noncomputable def heatLinearMap (t : ℝ) (ht : 0 ≤ t) (s : ℝ) :
    SobolevSpace (E := E) (F := F) s →ₗ[ℂ]
      SobolevSpace (E := E) (F := F) s :=
  LinearMap.codRestrict (sobolevSubmodule s)
    ((fourierMultiplierCLM F (heatSymbol t)).toLinearMap.comp
      (sobolevSubmodule s).subtype)
    (fun x ↦ by
      show MemSobolev s 2 (fourierMultiplierCLM F (heatSymbol t) x.1)
      exact heat_memSobolev_zero ht x.2)

theorem heatLinearMap_apply_val (t : ℝ) (ht : 0 ≤ t) (s : ℝ)
    (x : SobolevSpace (E := E) (F := F) s) :
    (heatLinearMap t ht s x).val
      = fourierMultiplierCLM F (heatSymbol t) x.val :=
  rfl

/-- **Contraction.** `‖e^{tΔ} x‖_{H^s} ≤ ‖x‖_{H^s}` for `t ≥ 0`. -/
theorem norm_heatLinearMap_le (t : ℝ) (ht : 0 ≤ t) (s : ℝ)
    (x : SobolevSpace (E := E) (F := F) s) :
    ‖heatLinearMap t ht s x‖ ≤ ‖x‖ := by
  obtain ⟨w, hw, hwbound⟩ := heat_rep_bound_zero ht x.mem
  have hrep : sobolevRep (heatLinearMap t ht s x).mem = w := by
    apply lp_toTemperedDistributionCLM_injective (F := F)
    simp only [MeasureTheory.Lp.toTemperedDistributionCLM_apply]
    rw [← sobolevRep_spec, heatLinearMap_apply_val]
    exact hw
  calc ‖heatLinearMap t ht s x‖
      = ‖sobolevRep (heatLinearMap t ht s x).mem‖ := (norm_sobolevRep _).symm
    _ = ‖w‖ := by rw [hrep]
    _ ≤ ‖sobolevRep x.mem‖ := hwbound
    _ = ‖x‖ := norm_sobolevRep _

/-- The heat semigroup as a family of continuous linear endomorphisms of
`SobolevSpace s`, for `t ≥ 0`. -/
noncomputable def heatCLM (t : ℝ) (ht : 0 ≤ t) (s : ℝ) :
    SobolevSpace (E := E) (F := F) s →L[ℂ]
      SobolevSpace (E := E) (F := F) s :=
  (heatLinearMap t ht s).mkContinuous 1 (fun x ↦ by
    simpa using norm_heatLinearMap_le t ht s x)

theorem heatCLM_apply_val (t : ℝ) (ht : 0 ≤ t) (s : ℝ)
    (x : SobolevSpace (E := E) (F := F) s) :
    (heatCLM t ht s x).val = fourierMultiplierCLM F (heatSymbol t) x.val :=
  rfl

/-! ## Semigroup law -/

theorem heatSymbol_mul (t₁ t₂ : ℝ) :
    heatSymbol (E := E) t₁ * heatSymbol (E := E) t₂
      = heatSymbol (E := E) (t₁ + t₂) := by
  funext ξ
  simp only [Pi.mul_apply, heatSymbol, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 1
  congr 1
  ring

/-- **Semigroup law.** `e^{(t₁+t₂)Δ} = e^{t₁Δ} ∘ e^{t₂Δ}` on `SobolevSpace s`. -/
theorem heatCLM_add (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (s : ℝ) :
    heatCLM (E := E) (F := F) (t₁ + t₂) (add_nonneg ht₁ ht₂) s
      = (heatCLM (E := E) (F := F) t₁ ht₁ s).comp
        (heatCLM (E := E) (F := F) t₂ ht₂ s) := by
  ext x
  apply SobolevSpace.ext
  simp only [heatCLM_apply_val, ContinuousLinearMap.comp_apply]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply
      (heatSymbol_hasTemperateGrowth ht₂) (heatSymbol_hasTemperateGrowth ht₁),
    heatSymbol_mul, add_comm t₂ t₁]

/-- `e^{0·Δ} = id` on `SobolevSpace s`. -/
theorem heatCLM_zero (s : ℝ) :
    heatCLM 0 le_rfl s
      = ContinuousLinearMap.id ℂ (SobolevSpace (E := E) (F := F) s) := by
  ext x
  apply SobolevSpace.ext
  rw [heatCLM_apply_val, ContinuousLinearMap.id_apply]
  have hsymm : heatSymbol (0 : ℝ) = fun _ : E ↦ (1 : ℂ) := by
    funext ξ
    simp [heatSymbol]
  rw [hsymm, fourierMultiplierCLM_apply, smulLeftCLM_const, one_smul,
    FourierTransform.fourierInv_fourier_eq]

end NSFoundations

/-! ## Not this shift: strong continuity at `t = 0` (statement + route only)

Statement (to prove in a later shift): for every `s` and every
`x : SobolevSpace s`,
`Filter.Tendsto (fun t : ℝ ↦ heatCLM t (le_of_lt ht) s x) (𝓝[>] 0) (𝓝 x)`,
i.e. `e^{tΔ} x → x` in `H^s` as `t → 0⁺`.

Route evaluation: on the Fourier side, `‖e^{tΔ} x − x‖_{H^s}` is the `L²`
norm of `(e^{-(2π)²t‖ξ‖²} − 1) · (1+‖ξ‖²)^{s/2} · 𝓕(representative)`;
the integrand tends to `0` pointwise and is dominated by
`2 · |(1+‖ξ‖²)^{s/2} 𝓕(representative)| ∈ L²`, so this is a dominated
convergence argument on the `Lp` side (via `sobolevLinearIsometryEquiv`),
using the uniform contraction bound `norm_heatLinearMap_le` plus density
of Schwartz functions if a two-step approximation is preferred.
Estimated size: one focused shift (the `Lp` dominated-convergence
plumbing is the bulk of it). -/
