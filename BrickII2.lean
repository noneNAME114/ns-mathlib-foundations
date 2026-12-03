/-
Brick (ii), phase 2: strong continuity of the heat semigroup at `t = 0`
(and, as a stretch, continuity at every `t₀ ≥ 0`).

Statement audit (done before proving, per house discipline):

* The task-book form `Tendsto (fun t : ℝ ↦ heatCLM t (le_of_lt ht) s x) (𝓝[>] 0)
  (𝓝 x)` is not literally well-formed: `heatCLM`'s hypothesis argument
  `ht : 0 ≤ t` depends on `t`, so there is no total function `ℝ → SobolevSpace s`
  without a choice of proofs. The headline statement is therefore the subtype
  form over `↥(Set.Ici (0 : ℝ))`:
  `Tendsto (fun t : ↥(Set.Ici (0:ℝ)) ↦ heatCLM t.1 t.2 s x)
     (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 x)`.
  The subtype `↥(Set.Ici (0:ℝ))` has no `OfNat`/`Zero` instance, so the base
  point is written `⟨0, Set.mem_Ici.mpr le_rfl⟩` throughout.
* `heatCLM_zero` (BrickII) is stated with the specific proof `le_rfl`; the proof
  below goes through `tendsto_iff_norm_sub_tendsto_zero` and never evaluates
  the family at `0`, so no proof-term friction arises.
* Strong continuity is pointwise in `x`. Operator-norm continuity at `0` is
  false for the heat semigroup and is NOT claimed anywhere here.

Route (the Fourier-side dominated-convergence route assessed in the phase-1
report; the density two-step is not needed because the dominated convergence
is applied directly on the Fourier side, where `x`'s representative is a
single fixed `L²` function):

1. `sobolevRep_heatCLM`: on Bessel representatives, `heatCLM t` is the `L²`
   Fourier multiplier by the heat symbol (packaged as the `Lp ℂ ∞` element
   `heatSymbolLp ht`).
2. Hence `‖heatCLM t x − x‖_{H^s} = ‖heatSymbolLp • 𝓕(repr x) − 𝓕(repr x)‖₂`,
   whose `eLpNorm` integrand is `ξ ↦ ‖(heatSymbol t ξ − 1) • 𝓕(repr x) ξ‖ₑ²`,
   dominated by `4·‖𝓕(repr x) ξ‖ₑ²` (since `‖heatSymbol t ξ‖ ≤ 1`), pointwise
   tending to `0`. `tendsto_lintegral_filter_of_dominated_convergence'` plus
   the `eLpNorm` lintegral formula and `ENNReal.toReal` give the norm limit.
3. Continuity at `t₀ > 0` (stretch, `continuous_heatCLM`) is the standard
   squeeze: `‖Φ t − Φ t₀‖ ≤ ‖Φ |t − t₀| x − x‖` by the semigroup law and the
   contraction bound, composed with step 2.
-/

import BrickII

open FourierTransform TemperedDistribution MeasureTheory ENNReal NNReal Filter Topology
open scoped SchwartzMap Real Laplacian

namespace NSFoundations

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ## The heat symbol as an `L∞` element -/

/-- The heat symbol is bounded by `1`, hence lies in `L∞`. -/
theorem heatSymbol_memLp {t : ℝ} (ht : 0 ≤ t) :
    MemLp (heatSymbol (E := E) t) ∞ (volume : Measure E) :=
  (BoundedContinuousFunction.ofNormedAddCommGroup (heatSymbol (E := E) t)
    (heatSymbol_hasTemperateGrowth ht).1.continuous 1
    (heatSymbol_norm_le ht)).memLp_top

/-- The heat symbol packaged as an element of `Lp ℂ ∞`. -/
noncomputable def heatSymbolLp {t : ℝ} (ht : 0 ≤ t) : Lp ℂ ∞ (volume : Measure E) :=
  (heatSymbol_memLp ht).toLp _

theorem heatSymbolLp_coeFn {t : ℝ} (ht : 0 ≤ t) :
    (heatSymbolLp (E := E) ht : E → ℂ) =ᵐ[volume] heatSymbol (E := E) t :=
  MemLp.coeFn_toLp _

theorem heatSymbolLp_eq {t : ℝ} (ht : 0 ≤ t) :
    heatSymbolLp (E := E) ht = (heatSymbol_memLp ht).toLp _ :=
  rfl

/-- `(0 : ℝ≥0∞) ^ r = 0` for `0 < r` (this Mathlib has no `ENNReal.zero_rpow`). -/
theorem ennreal_zero_rpow {r : ℝ} (hr : 0 < r) : (0 : ℝ≥0∞) ^ r = 0 := by
  rw [← ENNReal.coe_zero, ← ENNReal.coe_rpow_of_nonneg _ hr.le,
    NNReal.zero_rpow hr.ne', ENNReal.coe_zero]

/-! ## Fourier-side formula for `heatCLM` -/

/-- A.e. representative of `heatSymbolLp • G − G`: pointwise it is
`(heatSymbol t ξ − 1) • G ξ`. -/
theorem heatSymbolLp_smul_sub_ae {t : ℝ} (ht : 0 ≤ t)
    (G : Lp F 2 (volume : Measure E)) :
    ((heatSymbolLp (E := E) ht) • G - G : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (heatSymbol (E := E) t ξ - 1) • (G : E → F) ξ := by
  filter_upwards [(MeasureTheory.Lp.coeFn_sub ((heatSymbolLp (E := E) ht) • G) G :
      (((heatSymbolLp (E := E) ht) • G - G : Lp F 2 (volume : Measure E))) =ᵐ[volume]
        ⇑((heatSymbolLp (E := E) ht) • G) - ⇑G),
    (MeasureTheory.Lp.coeFn_lpSMul (heatSymbolLp (E := E) ht) G :
      ((heatSymbolLp (E := E) ht) • G : Lp F 2 (volume : Measure E)) =ᵐ[volume]
        ⇑(heatSymbolLp (E := E) ht) • ⇑G),
    heatSymbolLp_coeFn ht] with ξ hsub hsmul hcoe
  rw [hsub, Pi.sub_apply, hsmul]
  show ⇑(heatSymbolLp (E := E) ht) ξ • (G : E → F) ξ - (G : E → F) ξ
      = (heatSymbol (E := E) t ξ - 1) • (G : E → F) ξ
  rw [hcoe, sub_smul, one_smul]

/-- On Bessel representatives, `heatCLM t` acts as the `L²` Fourier multiplier
by the heat symbol: `repr (heatCLM t x) = 𝓕⁻ (heatSymbolLp • 𝓕 (repr x))`. -/
theorem sobolevRep_heatCLM {t : ℝ} (ht : 0 ≤ t) (s : ℝ)
    (x : SobolevSpace (E := E) (F := F) s) :
    sobolevRep (heatCLM t ht s x).mem
      = 𝓕⁻ (heatSymbolLp (E := E) ht • 𝓕 (sobolevRep x.mem)) := by
  apply lp_toTemperedDistributionCLM_injective (F := F)
  simp only [MeasureTheory.Lp.toTemperedDistributionCLM_apply]
  rw [← sobolevRep_spec, heatCLM_apply_val,
    ← MeasureTheory.Lp.fourierInv_toTemperedDistribution_eq, heatSymbolLp_eq,
    MeasureTheory.Lp.toTemperedDistribution_smul_eq
      (heatSymbol_hasTemperateGrowth ht) (heatSymbol_memLp ht),
    ← MeasureTheory.Lp.fourier_toTemperedDistribution_eq,
    ← fourierMultiplierCLM_apply]
  have h0 := besselPotential_heatSymbol ht s 0 x.val
  rwa [add_zero, heatSmoothSymbol_zero, sobolevRep_spec x.mem] at h0

/-- The `H^s` norm of the difference is the `L²` norm of the multiplied
difference on the Fourier side. -/
theorem heatCLM_sub_norm {t : ℝ} (ht : 0 ≤ t) (s : ℝ)
    (x : SobolevSpace (E := E) (F := F) s) :
    ‖heatCLM t ht s x - x‖
      = ‖(heatSymbolLp (E := E) ht) • (𝓕 (sobolevRep x.mem))
          - 𝓕 (sobolevRep x.mem)‖ := by
  have h1 : sobolevRep (heatCLM t ht s x - x).mem
      = sobolevRep (heatCLM t ht s x).mem - sobolevRep x.mem := by
    simpa only [sobolevRepMap_apply] using
      map_sub (sobolevRepMap (E := E) (F := F) s) (heatCLM t ht s x) x
  rw [norm_sobolevSpace_eq_fourier, h1, sobolevRep_heatCLM ht s x]
  simp only [sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
    fourier_fourierInv_eq]

/-! ## Dominated convergence on the Fourier side -/

/-- The dominating bound: `‖heatSymbol t ξ − 1‖ ≤ 2`, since
`‖heatSymbol t ξ‖ ≤ 1`. -/
theorem heatSymbol_enorm_rpow_le {t : ℝ} (ht : 0 ≤ t) (ξ : E) (v : F) :
    ‖(heatSymbol (E := E) t ξ - 1) • v‖ₑ ^ (2 : ℝ) ≤ 4 * ‖v‖ₑ ^ (2 : ℝ) := by
  have hc : ‖heatSymbol (E := E) t ξ - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [heatSymbol_norm_le ht ξ]
  have hce : ‖heatSymbol (E := E) t ξ - 1‖ₑ ≤ 2 := by
    rw [enorm_eq_nnnorm, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.coe_le_coe]
    exact_mod_cast hc
  have h24 : (2 : ℝ≥0∞) ^ (2 : ℝ) = 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    norm_num
  calc ‖(heatSymbol (E := E) t ξ - 1) • v‖ₑ ^ (2 : ℝ)
      = (‖heatSymbol (E := E) t ξ - 1‖ₑ * ‖v‖ₑ) ^ (2 : ℝ) := by rw [enorm_smul]
    _ ≤ (2 * ‖v‖ₑ) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_right hce (by simp)) (by norm_num)
    _ = 4 * ‖v‖ₑ ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_ne_top (by norm_num) (enorm_ne_top (x := v)), h24]

/-- The dominating function is integrable (its integral is `4 · ‖G‖₂² < ∞`). -/
theorem lintegral_heatSymbol_bound_ne_top (G : Lp F 2 (volume : Measure E)) :
    ∫⁻ ξ, 4 * ‖(G : E → F) ξ‖ₑ ^ (2 : ℝ) ∂(volume : Measure E) ≠ ∞ := by
  have hmeas : AEMeasurable (fun ξ ↦ ‖(G : E → F) ξ‖ₑ ^ (2 : ℝ)) (volume : Measure E) :=
    ((ENNReal.continuous_rpow_const.comp continuous_enorm).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable G)).aemeasurable
  rw [lintegral_const_mul'' 4 hmeas]
  refine mul_ne_top (by norm_num) ?_
  have htop := Lp.eLpNorm_ne_top (μ := (volume : Measure E)) G
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num),
    show (2 : ℝ≥0∞).toReal = 2 by norm_num] at htop
  intro hcon
  rw [hcon, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htop
  exact htop rfl

/-- Pointwise limit of the integrand: for each fixed `ξ`, the Gaussian factor
`heatSymbol t ξ → 1` as `t → 0⁺`, so the integrand tends to `0`. -/
theorem tendsto_heatSymbol_enorm_rpow (ξ : E) (v : F) :
    Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦
        ‖(heatSymbol (E := E) t.1 ξ - 1) • v‖ₑ ^ (2 : ℝ))
      (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 0) := by
  have hval : Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦ t.1)
      (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 (0 : ℝ)) :=
    continuous_subtype_val.tendsto _
  have harg : Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦
        -((2 * π) ^ 2 * t.1 * ‖ξ‖ ^ 2)) (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 0) := by
    have h1 : Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦
        (2 * π) ^ 2 * t.1 * ‖ξ‖ ^ 2) (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 0) := by
      simpa using (hval.const_mul ((2 * π) ^ 2)).mul_const (‖ξ‖ ^ 2)
    simpa using h1.neg
  have hexp : Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦
        Real.exp (-((2 * π) ^ 2 * t.1 * ‖ξ‖ ^ 2)))
      (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg
  have hsym : Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦ heatSymbol (E := E) t.1 ξ)
      (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 1) := by
    simpa only [Function.comp_def, heatSymbol, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp hexp
  have hsub : Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦
        (heatSymbol (E := E) t.1 ξ - 1) • v) (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 0) := by
    have h := (hsym.sub_const 1).smul (tendsto_const_nhds (x := v))
    simpa using h
  have hnorm : Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦
        ‖(heatSymbol (E := E) t.1 ξ - 1) • v‖) (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero] using (continuous_norm.tendsto 0).comp hsub
  have henorm : Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦
        ‖(heatSymbol (E := E) t.1 ξ - 1) • v‖ₑ) (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 0) := by
    have h1 : Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦
          ‖(heatSymbol (E := E) t.1 ξ - 1) • v‖₊) (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 0) := by
      simpa only [Function.comp_def, nnnorm_zero] using
        (continuous_nnnorm.tendsto (0 : F)).comp hsub
    have h2 := (ENNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp h1
    simpa only [Function.comp_def, ENNReal.coe_zero, enorm_eq_nnnorm] using h2
  have h := henorm.ennrpow_const (2 : ℝ)
  rwa [ennreal_zero_rpow (by norm_num : (0 : ℝ) < 2)] at h

/-- The `eLpNorm` of the Fourier-side difference tends to `0`: dominated
convergence applied to the integrand of `heatSymbol_enorm_rpow_le`. -/
theorem tendsto_eLpNorm_heat_sub (s : ℝ) (x : SobolevSpace (E := E) (F := F) s) :
    Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦
        eLpNorm (fun ξ ↦ (heatSymbol (E := E) t.1 ξ - 1)
            • ((𝓕 (sobolevRep x.mem) : Lp F 2 (volume : Measure E)) : E → F) ξ) 2 (volume : Measure E))
      (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 0) := by
  have hlim : Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦
        ∫⁻ ξ, ‖(heatSymbol (E := E) t.1 ξ - 1)
            • ((𝓕 (sobolevRep x.mem) : Lp F 2 (volume : Measure E)) : E → F) ξ‖ₑ ^ (2 : ℝ) ∂(volume : Measure E))
      (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 0) := by
    have h0 : (∫⁻ _ξ : E, (0 : ℝ≥0∞) ∂(volume : Measure E)) = 0 := by simp
    rw [← h0]
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (bound := fun ξ ↦ 4 * ‖((𝓕 (sobolevRep x.mem) : Lp F 2 (volume : Measure E)) : E → F) ξ‖ₑ ^ (2 : ℝ)) ?_ ?_ ?_ ?_
    · filter_upwards with t
      exact ((ENNReal.continuous_rpow_const.comp continuous_enorm).comp_aestronglyMeasurable
        (AEStronglyMeasurable.congr (Lp.aestronglyMeasurable _)
          (heatSymbolLp_smul_sub_ae t.2 (𝓕 (sobolevRep x.mem))))).aemeasurable
    · filter_upwards with t
      exact Eventually.of_forall fun ξ ↦ heatSymbol_enorm_rpow_le t.2 ξ _
    · exact lintegral_heatSymbol_bound_ne_top (𝓕 (sobolevRep x.mem))
    · exact Eventually.of_forall fun ξ ↦ tendsto_heatSymbol_enorm_rpow ξ _
  have hnorm := hlim.ennrpow_const (1 / (2 : ℝ))
  rw [ennreal_zero_rpow (by norm_num : (0 : ℝ) < 1 / 2)] at hnorm
  refine hnorm.congr (fun t ↦ ?_)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num),
    show (2 : ℝ≥0∞).toReal = 2 by norm_num]

/-- Norm form of strong continuity at `0`, before the final
`tendsto_iff_norm_sub_tendsto_zero` step. -/
theorem tendsto_norm_heatCLM_sub (s : ℝ) (x : SobolevSpace (E := E) (F := F) s) :
    Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦ ‖heatCLM t.1 t.2 s x - x‖)
      (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 0) := by
  have hElp : Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦
        eLpNorm ((heatSymbolLp (E := E) t.2) • (𝓕 (sobolevRep x.mem))
            - 𝓕 (sobolevRep x.mem) : Lp F 2 (volume : Measure E)) 2 (volume : Measure E))
      (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 0) :=
    (tendsto_eLpNorm_heat_sub s x).congr (fun t ↦
      (eLpNorm_congr_ae (heatSymbolLp_smul_sub_ae t.2 (𝓕 (sobolevRep x.mem)))).symm)
  have hne : ∀ t : ↥(Set.Ici (0 : ℝ)),
      eLpNorm ((heatSymbolLp (E := E) t.2) • (𝓕 (sobolevRep x.mem))
          - 𝓕 (sobolevRep x.mem) : Lp F 2 (volume : Measure E)) 2 (volume : Measure E) ≠ ∞ :=
    fun t ↦ Lp.eLpNorm_ne_top _
  have hReal := (ENNReal.tendsto_toReal_zero_iff hne).mpr hElp
  refine hReal.congr (fun t ↦ ?_)
  rw [heatCLM_sub_norm t.2 s x, Lp.norm_def]

/-- **Strong continuity of the heat semigroup at `0`** (headline): for every
`x : SobolevSpace s`, `heatCLM t x → x` in `H^s` as `t → 0⁺`. Stated over the
subtype `↥(Set.Ici (0:ℝ))` — see the statement audit in the file header. -/
theorem tendsto_heatCLM_zero (s : ℝ) (x : SobolevSpace (E := E) (F := F) s) :
    Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦ heatCLM t.1 t.2 s x)
      (𝓝 ⟨0, Set.mem_Ici.mpr le_rfl⟩) (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_norm_heatCLM_sub s x)

/-! ## Stretch: continuity at every `t₀ ≥ 0` -/

/-- `heatCLM` depends only on the time value, not on the chosen proof of
`0 ≤ t` (proof irrelevance, packaged for rewriting under binders). -/
theorem heatCLM_time_eq {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (h : t = u) (s : ℝ)
    (x : SobolevSpace (E := E) (F := F) s) :
    heatCLM t ht s x = heatCLM u hu s x := by
  subst h
  rfl

/-- **Continuity of the heat flow at every time `t₀ ≥ 0`** (stretch): by the
semigroup law and the contraction bound,
`‖Φ t − Φ t₀‖ ≤ ‖Φ |t − t₀| x − x‖`, and the right side tends to `0` as
`t → t₀` by strong continuity at `0`. -/
theorem continuous_heatCLM (s : ℝ) (x : SobolevSpace (E := E) (F := F) s) :
    Continuous (fun t : ↥(Set.Ici (0 : ℝ)) ↦ heatCLM t.1 t.2 s x) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hbound : ∀ t : ↥(Set.Ici (0 : ℝ)),
      ‖heatCLM t.1 t.2 s x - heatCLM t₀.1 t₀.2 s x‖
        ≤ ‖heatCLM |t.1 - t₀.1| (abs_nonneg _) s x - x‖ := by
    intro t
    rcases le_total t.1 t₀.1 with h | h
    · rw [norm_sub_rev]
      have key : heatCLM t₀.1 t₀.2 s x - heatCLM t.1 t.2 s x
          = heatCLM t.1 t.2 s (heatCLM (t₀.1 - t.1) (sub_nonneg.mpr h) s x - x) := by
        have e1 : heatCLM t₀.1 t₀.2 s x
            = heatCLM t.1 t.2 s (heatCLM (t₀.1 - t.1) (sub_nonneg.mpr h) s x) := by
          have hsum : t.1 + (t₀.1 - t.1) = t₀.1 := by ring
          have hadd := heatCLM_add (E := E) (F := F) t.1 (t₀.1 - t.1) t.2
            (sub_nonneg.mpr h) s
          have h2 : heatCLM (t.1 + (t₀.1 - t.1)) (add_nonneg t.2 (sub_nonneg.mpr h)) s x
              = heatCLM t.1 t.2 s (heatCLM (t₀.1 - t.1) (sub_nonneg.mpr h) s x) := by
            rw [hadd, ContinuousLinearMap.comp_apply]
          rwa [heatCLM_time_eq (add_nonneg t.2 (sub_nonneg.mpr h)) t₀.2 hsum s x] at h2
        rw [e1, ← map_sub]
      rw [key]
      have hle : ‖heatCLM t.1 t.2 s (heatCLM (t₀.1 - t.1) (sub_nonneg.mpr h) s x - x)‖
          ≤ ‖heatCLM (t₀.1 - t.1) (sub_nonneg.mpr h) s x - x‖ :=
        norm_heatLinearMap_le t.1 t.2 _ _
      have hEq : heatCLM (t₀.1 - t.1) (sub_nonneg.mpr h) s x
          = heatCLM |t.1 - t₀.1| (abs_nonneg _) s x :=
        heatCLM_time_eq (sub_nonneg.mpr h) (abs_nonneg _)
          ((abs_sub_comm t.1 t₀.1).trans (abs_of_nonneg (sub_nonneg.mpr h))).symm s x
      rw [← hEq]
      exact hle
    · have key : heatCLM t.1 t.2 s x - heatCLM t₀.1 t₀.2 s x
          = heatCLM t₀.1 t₀.2 s (heatCLM (t.1 - t₀.1) (sub_nonneg.mpr h) s x - x) := by
        have e1 : heatCLM t.1 t.2 s x
            = heatCLM t₀.1 t₀.2 s (heatCLM (t.1 - t₀.1) (sub_nonneg.mpr h) s x) := by
          have hsum : t₀.1 + (t.1 - t₀.1) = t.1 := by ring
          have hadd := heatCLM_add (E := E) (F := F) t₀.1 (t.1 - t₀.1) t₀.2
            (sub_nonneg.mpr h) s
          have h2 : heatCLM (t₀.1 + (t.1 - t₀.1)) (add_nonneg t₀.2 (sub_nonneg.mpr h)) s x
              = heatCLM t₀.1 t₀.2 s (heatCLM (t.1 - t₀.1) (sub_nonneg.mpr h) s x) := by
            rw [hadd, ContinuousLinearMap.comp_apply]
          rwa [heatCLM_time_eq (add_nonneg t₀.2 (sub_nonneg.mpr h)) t.2 hsum s x] at h2
        rw [e1, ← map_sub]
      rw [key]
      have hle : ‖heatCLM t₀.1 t₀.2 s (heatCLM (t.1 - t₀.1) (sub_nonneg.mpr h) s x - x)‖
          ≤ ‖heatCLM (t.1 - t₀.1) (sub_nonneg.mpr h) s x - x‖ :=
        norm_heatLinearMap_le t₀.1 t₀.2 _ _
      have hEq : heatCLM (t.1 - t₀.1) (sub_nonneg.mpr h) s x
          = heatCLM |t.1 - t₀.1| (abs_nonneg _) s x :=
        heatCLM_time_eq (sub_nonneg.mpr h) (abs_nonneg _)
          (abs_of_nonneg (sub_nonneg.mpr h)).symm s x
      rw [← hEq]
      exact hle
  have hg : Continuous (fun t : ↥(Set.Ici (0 : ℝ)) ↦
      (⟨|t.1 - t₀.1|, Set.mem_Ici.mpr (abs_nonneg _)⟩ : ↥(Set.Ici (0 : ℝ)))) :=
    ((continuous_subtype_val.sub continuous_const).abs).subtype_mk
      (fun t ↦ Set.mem_Ici.mpr (abs_nonneg _))
  have hg0 : (⟨|t₀.1 - t₀.1|, Set.mem_Ici.mpr (abs_nonneg _)⟩ : ↥(Set.Ici (0 : ℝ)))
      = ⟨0, Set.mem_Ici.mpr le_rfl⟩ := by
    apply Subtype.ext
    simp
  have hΦcont : Tendsto (fun u : ↥(Set.Ici (0 : ℝ)) ↦ heatCLM u.1 u.2 s x)
      (𝓝 (⟨|t₀.1 - t₀.1|, Set.mem_Ici.mpr (abs_nonneg _)⟩ : ↥(Set.Ici (0 : ℝ)))) (𝓝 x) := by
    have h := tendsto_heatCLM_zero s x
    rwa [← hg0] at h
  have hlim : Tendsto ((fun u : ↥(Set.Ici (0 : ℝ)) ↦ heatCLM u.1 u.2 s x) ∘
      (fun t : ↥(Set.Ici (0 : ℝ)) ↦
        (⟨|t.1 - t₀.1|, Set.mem_Ici.mpr (abs_nonneg _)⟩ : ↥(Set.Ici (0 : ℝ)))))
      (𝓝 t₀) (𝓝 x) :=
    hΦcont.comp hg.continuousAt.tendsto
  have hfun : (fun t : ↥(Set.Ici (0 : ℝ)) ↦
        ‖heatCLM |t.1 - t₀.1| (abs_nonneg _) s x - x‖)
      = (fun t : ↥(Set.Ici (0 : ℝ)) ↦
        ‖((fun u : ↥(Set.Ici (0 : ℝ)) ↦ heatCLM u.1 u.2 s x) ∘
          (fun t : ↥(Set.Ici (0 : ℝ)) ↦
            (⟨|t.1 - t₀.1|, Set.mem_Ici.mpr (abs_nonneg _)⟩ : ↥(Set.Ici (0 : ℝ))))) t
          - x‖) := by
    funext t
    show ‖heatCLM |t.1 - t₀.1| (abs_nonneg _) s x - x‖
        = ‖heatCLM (⟨|t.1 - t₀.1|, Set.mem_Ici.mpr (abs_nonneg _)⟩ : ↥(Set.Ici (0 : ℝ))).1
            (⟨|t.1 - t₀.1|, Set.mem_Ici.mpr (abs_nonneg _)⟩ : ↥(Set.Ici (0 : ℝ))).2 s x - x‖
    rw [heatCLM_time_eq (abs_nonneg _)
      (⟨|t.1 - t₀.1|, Set.mem_Ici.mpr (abs_nonneg _)⟩ : ↥(Set.Ici (0 : ℝ))).2 rfl s x]
  have hlim0 : Tendsto (fun t : ↥(Set.Ici (0 : ℝ)) ↦
      ‖heatCLM |t.1 - t₀.1| (abs_nonneg _) s x - x‖) (𝓝 t₀) (𝓝 0) := by
    have h := tendsto_iff_norm_sub_tendsto_zero.mp hlim
    rwa [← hfun] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_zero_iff_norm_tendsto_zero.mp (squeeze_zero_norm hbound hlim0))

end NSFoundations
