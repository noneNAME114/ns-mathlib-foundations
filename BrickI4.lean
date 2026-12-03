/-
Brick (i), phase 3 (continued): the moments of the canonical `L¹` representative
and the assembled Sobolev embedding theorem `sobolev_embedding_Ck`.

* `MemSobolev.fourier_memL1_with_moments` — the `L¹` element `v` representing
  `𝓕 f` for `f ∈ H^s` (the same element as in `fourier_memL1_with_bound`)
  has finite moments of all orders `j' ≤ k` when `s > k + (dim E)/2`, with
  `∫ ‖ξ‖^{j'} ‖v ξ‖ ≤ C(s - j') * ‖sobolevRep hf‖`.
* `sobolev_embedding_Ck` — **the Sobolev embedding theorem**: for
  `s > k + (dim E)/2`, every `x : SobolevSpace s` is represented by a bounded
  continuous function `g` which is `C^k`, and every iterated derivative of
  order `j ≤ k` is bounded by `(2π)^j * C(s - j) * ‖x‖`.
-/

import BrickI3

open FourierTransform TemperedDistribution MeasureTheory ENNReal
open scoped SchwartzMap BoundedContinuousFunction LineDeriv Real ContDiff

namespace NSFoundations

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Pointwise domination of the `j'`-th moment of the canonical representative
by the `L¹` majorant of order `s - j'`: for a.e. `ξ`,
`‖ξ‖^{j'} * ‖v ξ‖ ≤ ‖w_{s - j'} • 𝓕 (sobolevRep hf)‖ ξ`, since
`‖ξ‖^{j'} * (1 + ‖ξ‖²)^{-s/2} ≤ (1 + ‖ξ‖²)^{-(s - j')/2}`. -/
theorem norm_moment_le_majorant {s : ℝ} {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f)
    (hw : MemLp (fun x : E ↦ Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ)) 2
      (volume : Measure E))
    {j' : ℕ} (hσ : (Module.finrank ℝ E : ℝ) < 2 * (s - j')) :
    (fun ξ ↦ ‖ξ‖ ^ j' * ‖((hw.toLp • 𝓕 (sobolevRep hf) :
        Lp F 1 (volume : Measure E)) : E → F) ξ‖)
      ≤ᵐ[volume]
    (fun ξ ↦ ‖(((memLp_weight_complex hσ).toLp • 𝓕 (sobolevRep hf) :
        Lp F 1 (volume : Measure E)) : E → F) ξ‖) := by
  have hsmul_v : ((hw.toLp • 𝓕 (sobolevRep hf) : Lp F 1 (volume : Measure E)) : E → F)
      =ᵐ[volume] (hw.toLp : E → ℂ)
        • ((𝓕 (sobolevRep hf) : Lp F 2 (volume : Measure E)) : E → F) :=
    MeasureTheory.Lp.coeFn_lpSMul _ _
  have hsmul_w : (((memLp_weight_complex hσ).toLp • 𝓕 (sobolevRep hf) :
        Lp F 1 (volume : Measure E)) : E → F)
      =ᵐ[volume] ((memLp_weight_complex hσ).toLp : E → ℂ)
        • ((𝓕 (sobolevRep hf) : Lp F 2 (volume : Measure E)) : E → F) :=
    MeasureTheory.Lp.coeFn_lpSMul _ _
  filter_upwards [hsmul_v, hsmul_w, MeasureTheory.MemLp.coeFn_toLp hw,
    MeasureTheory.MemLp.coeFn_toLp (memLp_weight_complex hσ)] with ξ hξv hξw hξs hξσ
  rw [hξv, hξw]
  show ‖ξ‖ ^ j' * ‖(hw.toLp : E → ℂ) ξ
        • ((𝓕 (sobolevRep hf) : Lp F 2 (volume : Measure E)) : E → F) ξ‖
      ≤ ‖((memLp_weight_complex hσ).toLp : E → ℂ) ξ
        • ((𝓕 (sobolevRep hf) : Lp F 2 (volume : Measure E)) : E → F) ξ‖
  rw [hξs, hξσ]
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hA : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hsplit : (1 + ‖ξ‖ ^ 2) ^ (-(s - j') / 2)
      = (1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ‖ ^ 2) ^ ((j' : ℝ) / 2) := by
    rw [← Real.rpow_add hA]
    congr 1
    ring
  have hpow : ‖ξ‖ ^ j' ≤ (1 + ‖ξ‖ ^ 2) ^ ((j' : ℝ) / 2) := by
    have h1 : (1 + ‖ξ‖ ^ 2) ^ ((j' : ℝ) / 2) = (Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ j' := by
      rw [show ((j' : ℝ) / 2) = (1 / 2) * (j' : ℝ) by ring,
        Real.rpow_mul (by positivity), Real.rpow_natCast,
        ← Real.sqrt_eq_rpow (1 + ‖ξ‖ ^ 2)]
    rw [h1]
    apply pow_le_pow_left₀ (norm_nonneg ξ) _ j'
    have hle : ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := le_add_of_nonneg_left (by norm_num)
    have h := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (norm_nonneg ξ)] at h
  calc ‖ξ‖ ^ j' * ((1 + ‖ξ‖ ^ 2) ^ (-s / 2) * ‖𝓕 (sobolevRep hf) ξ‖)
      = (‖ξ‖ ^ j' * (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) * ‖𝓕 (sobolevRep hf) ξ‖ := by ring
    _ ≤ ((1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ‖ ^ 2) ^ ((j' : ℝ) / 2))
          * ‖𝓕 (sobolevRep hf) ξ‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [mul_comm (‖ξ‖ ^ j') _]
        exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by positivity) _)
    _ = (1 + ‖ξ‖ ^ 2) ^ (-(s - j') / 2) * ‖𝓕 (sobolevRep hf) ξ‖ := by rw [hsplit]

/-- The canonical `L¹` representative of `𝓕 f` (the element of
`MemSobolev.fourier_memL1_with_bound`) has finite moments of all orders
`j' ≤ k` when `s > k + (dim E)/2`, with quantitative bounds by the embedding
constant of order `s - j'`. -/
theorem MemSobolev.fourier_memL1_with_moments {k : ℕ} {s : ℝ}
    (hk : ∀ j' : ℕ, j' ≤ k → (Module.finrank ℝ E : ℝ) < 2 * (s - j'))
    {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) :
    ∃ v : Lp F 1 (volume : Measure E), 𝓕 f = (v : 𝓢'(E, F)) ∧
      ∀ j' : ℕ, ∀ hj' : j' ≤ k,
        Integrable (fun ξ ↦ ‖ξ‖ ^ j' * ‖(v : E → F) ξ‖) volume ∧
        ∫ ξ, ‖ξ‖ ^ j' * ‖(v : E → F) ξ‖
          ≤ sobolevEmbeddingConst (hk j' hj') * ‖sobolevRep hf‖ := by
  have hs0 : (Module.finrank ℝ E : ℝ) < 2 * s := by
    have h := hk 0 (Nat.zero_le k)
    simpa using h
  have hsmul : smulLeftCLM F (fun x ↦ ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ)) (𝓕 f)
      = ((𝓕 (sobolevRep hf) : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) :=
    smulLeftCLM_fourier_sobolevRep hf
  have hw : MemLp (fun x : E ↦ Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ)) 2
      (volume : Measure E) := memLp_weight_complex hs0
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
  · intro j' hj'
    have hσ := hk j' hj'
    have hbound := norm_moment_le_majorant hf hw hσ
    have hint : Integrable
        (fun ξ ↦ ‖ξ‖ ^ j' * ‖((hw.toLp • 𝓕 (sobolevRep hf) :
          Lp F 1 (volume : Measure E)) : E → F) ξ‖) volume :=
      Integrable.mono'
        (MeasureTheory.L1.integrable_coeFn
          ((memLp_weight_complex hσ).toLp • 𝓕 (sobolevRep hf))).norm
        ((continuous_norm.pow j').aestronglyMeasurable.mul
          (MeasureTheory.Lp.aestronglyMeasurable
            (hw.toLp • 𝓕 (sobolevRep hf))).norm)
        (hbound.mono fun ξ hξ ↦ by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ξ‖ ^ j' *
              ‖((hw.toLp • 𝓕 (sobolevRep hf) : Lp F 1 (volume : Measure E)) : E → F) ξ‖)]
          exact hξ)
    refine ⟨hint, ?_⟩
    refine (integral_mono_ae hint
      (MeasureTheory.L1.integrable_coeFn
        ((memLp_weight_complex hσ).toLp • 𝓕 (sobolevRep hf))).norm hbound).trans ?_
    calc ∫ ξ, ‖(((memLp_weight_complex hσ).toLp • 𝓕 (sobolevRep hf) :
            Lp F 1 (volume : Measure E)) : E → F) ξ‖
        = ‖(memLp_weight_complex hσ).toLp • 𝓕 (sobolevRep hf)‖ :=
          (MeasureTheory.L1.norm_eq_integral_norm _).symm
      _ ≤ ‖(memLp_weight_complex hσ).toLp‖ * ‖𝓕 (sobolevRep hf)‖ :=
          MeasureTheory.Lp.norm_smul_le _ _
      _ = sobolevEmbeddingConst hσ * ‖sobolevRep hf‖ := by
          simp only [MeasureTheory.Lp.norm_fourier_eq, sobolevEmbeddingConst]

/-- **Sobolev embedding into `C^k_b`.** If `s > k + (dim E)/2`, every element
`x` of `SobolevSpace s` is represented by a bounded continuous function `g`
(the `L∞` class in the representation clause is `g` itself) such that
`g` is `C^k`, and for every `j ≤ k` and every point `x₀`, the operator norm of
the `j`-th iterated derivative is bounded by
`(2π)^j * sobolevEmbeddingConst (s - j) * ‖x‖` — in particular every iterated
derivative of order `≤ k` is bounded, i.e. the representative lies in the
space usually denoted `C^k_b`. -/
theorem sobolev_embedding_Ck {k : ℕ} {s : ℝ}
    (hk : (Module.finrank ℝ E : ℝ) < 2 * (s - k))
    (x : SobolevSpace (E := E) (F := F) s) :
    ∃ g : E →ᵇ F,
      x.val = ((g.memLp_top.toLp _ (μ := (volume : Measure E)) :
        Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) ∧
      ContDiff ℝ (k : ℕ∞ω) (g : E → F) ∧
      ∀ j : ℕ, j ≤ k → ∃ C : ℝ, ∀ x₀ : E,
        ‖iteratedFDeriv ℝ j (g : E → F) x₀‖ ≤ C * ‖x‖ := by
  have hkfun : ∀ j' : ℕ, j' ≤ k → (Module.finrank ℝ E : ℝ) < 2 * (s - j') :=
    fun j' hj' ↦ hk.trans_le (by
      have hjk : (j' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj'
      linarith)
  obtain ⟨v, hv, hmom⟩ := MemSobolev.fourier_memL1_with_moments hkfun x.mem
  refine ⟨Real.Lp.fourierTransformInv v, ?_, ?_, ?_⟩
  · calc x.val = 𝓕⁻ (𝓕 x.val) := (FourierTransform.fourierInv_fourier_eq _).symm
      _ = 𝓕⁻ (v : 𝓢'(E, F)) := by rw [hv]
      _ = _ := fourierInv_toTemperedDistribution_of_L1 v
  · exact (fourierInv_contDiff_iteratedFDeriv k v (fun j' hj' ↦ (hmom j' hj').1)).1
  · intro j hj
    have hCσ : 0 ≤ sobolevEmbeddingConst (hkfun j hj) := norm_nonneg _
    have hMj : ∫ ξ, ‖ξ‖ ^ j * ‖(v : E → F) ξ‖
        ≤ sobolevEmbeddingConst (hkfun j hj) * ‖x‖ :=
      (hmom j hj).2.trans (le_of_eq (by rw [norm_sobolevRep]))
    refine ⟨(2 * π) ^ j * sobolevEmbeddingConst (hkfun j hj), fun x₀ ↦ ?_⟩
    apply ContinuousMultilinearMap.opNorm_le_bound
    · exact mul_nonneg (mul_nonneg (by positivity) hCσ) (norm_nonneg _)
    · intro m
      refine ((fourierInv_contDiff_iteratedFDeriv j v
        (fun j' hj' ↦ (hmom j' (hj'.trans hj)).1)).2.2 m x₀).trans ?_
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMj (by positivity))
        (Finset.prod_nonneg (fun i _ ↦ norm_nonneg _))) (le_of_eq (by ring))

end NSFoundations
