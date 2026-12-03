/-
Brick 0b: the `H^s` packaging layer.

`TemperedDistribution.MemSobolev s 2 f` is only a predicate on tempered distributions.
Here we package the set of such distributions as a normed, complete space:

* `sobolevSubmodule s` — `H^s` as a submodule of `𝓢'(E, F)` (the algebraic engine room);
* `sobolevRepLinearMap s` / `sobolevInvLinearMap s` / `sobolevLinearEquiv s` — the
  identification `H^s ≃ L²` sending `f` to the `L²` representative of
  `besselPotential E F s f`, and its inverse;
* `SobolevSpace s` — `H^s` as a type in its own right (a synonym for the submodule's
  coercion sort), carrying the normed space structure: the norm is the `L²` norm of
  the Bessel-potential representative, induced along the identification, and
  completeness is transported from `Lp`.

Why the synonym: the coercion sort `↥(sobolevSubmodule s)` inherits a uniform
structure from `𝓢'` (subtype uniformity) which differs from the `H^s` norm
uniformity; typeclass resolution picks the subtype one, so a `CompleteSpace`
instance for the norm uniformity cannot be registered on `↥(sobolevSubmodule s)`
without a diamond. The synonym has no inherited instances, so the normed
structure installed here is the canonical one.
-/

import Mathlib.Analysis.Distribution.Sobolev

open FourierTransform TemperedDistribution MeasureTheory ENNReal
open scoped SchwartzMap

namespace NSFoundations

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The Sobolev space `H^s` (with `p = 2`), as a submodule of the tempered
distributions: the distributions `f` satisfying `MemSobolev s 2 f`. -/
def sobolevSubmodule (s : ℝ) : Submodule ℂ 𝓢'(E, F) where
  carrier := {f | MemSobolev s 2 f}
  add_mem' := fun hf hg ↦ MemSobolev.add hf hg
  zero_mem' := memSobolev_fun_zero E F s 2
  smul_mem' := fun c _ hf ↦ MemSobolev.smul c hf

/-- The coercion of `Lp` functions into tempered distributions is injective. -/
theorem lp_toTemperedDistributionCLM_injective :
    Function.Injective (MeasureTheory.Lp.toTemperedDistributionCLM F
      (volume : Measure E) 2) :=
  LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot

/-- The `L²` representative of `besselPotential E F s f`, for `f ∈ H^s`. -/
noncomputable def sobolevRep {s : ℝ} {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) :
    Lp F 2 (volume : Measure E) :=
  Classical.choose hf

theorem sobolevRep_spec {s : ℝ} {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) :
    besselPotential E F s f = (sobolevRep hf : 𝓢'(E, F)) :=
  Classical.choose_spec hf

/-- The identification `H^s → L²`, `f ↦ (L² representative of besselPotential s f)`,
as a linear map. -/
noncomputable def sobolevRepLinearMap (s : ℝ) :
    (sobolevSubmodule (E := E) (F := F) s) →ₗ[ℂ] Lp F 2 (volume : Measure E) where
  toFun := fun f ↦ sobolevRep f.2
  map_add' := by
    intro x y
    apply lp_toTemperedDistributionCLM_injective
    have h1 : ∀ z : sobolevSubmodule (E := E) (F := F) s,
        (MeasureTheory.Lp.toTemperedDistributionCLM F (volume : Measure E) 2)
            (sobolevRep z.2)
          = besselPotential E F s z.1 := fun z ↦ (sobolevRep_spec z.2).symm
    show (MeasureTheory.Lp.toTemperedDistributionCLM F (volume : Measure E) 2)
          (sobolevRep (x + y).2)
        = (MeasureTheory.Lp.toTemperedDistributionCLM F (volume : Measure E) 2)
          (sobolevRep x.2 + sobolevRep y.2)
    rw [map_add, h1, h1, h1, ← map_add]
    exact congrArg _ (map_add (sobolevSubmodule s).subtype x y)
  map_smul' := by
    intro c x
    apply lp_toTemperedDistributionCLM_injective
    have h1 : ∀ z : sobolevSubmodule (E := E) (F := F) s,
        (MeasureTheory.Lp.toTemperedDistributionCLM F (volume : Measure E) 2)
            (sobolevRep z.2)
          = besselPotential E F s z.1 := fun z ↦ (sobolevRep_spec z.2).symm
    show (MeasureTheory.Lp.toTemperedDistributionCLM F (volume : Measure E) 2)
          (sobolevRep (c • x).2)
        = (MeasureTheory.Lp.toTemperedDistributionCLM F (volume : Measure E) 2)
          ((RingHom.id ℂ) c • sobolevRep x.2)
    rw [map_smul, h1, h1, ← map_smul]
    exact congrArg _ (map_smul (sobolevSubmodule s).subtype c x)

theorem sobolevRepLinearMap_apply (s : ℝ) (x : sobolevSubmodule (E := E) (F := F) s) :
    (sobolevRepLinearMap s x : 𝓢'(E, F)) = besselPotential E F s x.1 :=
  (sobolevRep_spec x.2).symm

/-- The inverse identification `L² → H^s`, `u ↦ besselPotential (-s) u`. -/
noncomputable def sobolevInvLinearMap (s : ℝ) :
    Lp F 2 (volume : Measure E) →ₗ[ℂ] (sobolevSubmodule (E := E) (F := F) s) :=
  LinearMap.codRestrict (sobolevSubmodule s)
    ((besselPotential E F (-s)).comp
      (MeasureTheory.Lp.toTemperedDistributionCLM F (volume : Measure E) 2)).toLinearMap
    (fun u ↦ by
      show MemSobolev s 2 (besselPotential E F (-s) (u : 𝓢'(E, F)))
      rw [memSobolev_besselPotential_iff, neg_add_cancel]
      exact memSobolev_zero_iff.mpr ⟨u, rfl⟩)

theorem sobolevInvLinearMap_apply_val (s : ℝ) (u : Lp F 2 (volume : Measure E)) :
    ((sobolevInvLinearMap (E := E) (F := F) s) u : 𝓢'(E, F)) =
      besselPotential E F (-s) (u : 𝓢'(E, F)) :=
  rfl

/-- `H^s` is linearly equivalent to `L²` via the Bessel potential. -/
noncomputable def sobolevLinearEquiv (s : ℝ) :
    (sobolevSubmodule (E := E) (F := F) s) ≃ₗ[ℂ] Lp F 2 (volume : Measure E) :=
  LinearEquiv.ofLinearMap (sobolevRepLinearMap s) (sobolevInvLinearMap s)
    (by
      apply LinearMap.ext
      intro u
      apply lp_toTemperedDistributionCLM_injective
      simp only [LinearMap.comp_apply, LinearMap.id_apply,
        Lp.toTemperedDistributionCLM_apply, sobolevRepLinearMap_apply,
        sobolevInvLinearMap_apply_val, besselPotential_besselPotential_apply,
        neg_add_cancel, besselPotential_zero, ContinuousLinearMap.id_apply])
    (by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      simp only [LinearMap.comp_apply, LinearMap.id_apply,
        sobolevInvLinearMap_apply_val, sobolevRepLinearMap_apply,
        besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
        ContinuousLinearMap.id_apply])

theorem sobolevRepLinearMap_injective (s : ℝ) :
    Function.Injective (sobolevRepLinearMap (E := E) (F := F) s) :=
  (sobolevLinearEquiv s).injective

/-- The Sobolev space `H^s` as a type in its own right: a synonym for
`↥(sobolevSubmodule s)`, so that the normed structure below is the canonical
instance seen by typeclass resolution (see the module docstring). -/
def SobolevSpace (s : ℝ) : Type _ :=
  ↥(sobolevSubmodule (E := E) (F := F) s)

/-- The underlying tempered distribution of an element of `H^s`. -/
def SobolevSpace.val {s : ℝ} (x : SobolevSpace (E := E) (F := F) s) : 𝓢'(E, F) :=
  (x : ↥(sobolevSubmodule (E := E) (F := F) s)).1

theorem SobolevSpace.mem {s : ℝ} (x : SobolevSpace (E := E) (F := F) s) :
    MemSobolev s 2 x.val :=
  (x : ↥(sobolevSubmodule (E := E) (F := F) s)).2

noncomputable instance sobolevAddCommGroup (s : ℝ) :
    AddCommGroup (SobolevSpace (E := E) (F := F) s) :=
  inferInstanceAs (AddCommGroup ↥(sobolevSubmodule (E := E) (F := F) s))

noncomputable instance sobolevModule (s : ℝ) :
    Module ℂ (SobolevSpace (E := E) (F := F) s) :=
  inferInstanceAs (Module ℂ ↥(sobolevSubmodule (E := E) (F := F) s))

/-- The identification `H^s ≃ L²` on the synonym type. -/
noncomputable def sobolevRepMap (s : ℝ) :
    SobolevSpace (E := E) (F := F) s →ₗ[ℂ] Lp F 2 (volume : Measure E) :=
  sobolevRepLinearMap s

/-- The linear equivalence `H^s ≃ L²` on the synonym type. -/
noncomputable def sobolevEquiv (s : ℝ) :
    SobolevSpace (E := E) (F := F) s ≃ₗ[ℂ] Lp F 2 (volume : Measure E) :=
  sobolevLinearEquiv s

/-- The norm on `H^s`: the `L²` norm of the Bessel-potential representative,
induced along the identification with `L²`. -/
noncomputable instance sobolevNormedAddCommGroup (s : ℝ) :
    NormedAddCommGroup (SobolevSpace (E := E) (F := F) s) :=
  NormedAddCommGroup.induced _ _ (sobolevRepMap s).toAddMonoidHom
    (sobolevEquiv s).injective

theorem norm_sobolevSpace (s : ℝ) (x : SobolevSpace (E := E) (F := F) s) :
    ‖x‖ = ‖sobolevRepMap s x‖ :=
  rfl

noncomputable instance sobolevNormedSpace (s : ℝ) :
    NormedSpace ℂ (SobolevSpace (E := E) (F := F) s) where
  norm_smul_le c x := by
    rw [norm_sobolevSpace, norm_sobolevSpace, map_smul]
    exact le_of_eq (norm_smul c (sobolevRepMap s x))

/-- The identification `H^s ≃ L²` is a linear isometry. -/
noncomputable def sobolevLinearIsometryEquiv (s : ℝ) :
    SobolevSpace (E := E) (F := F) s ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure E) :=
  { sobolevEquiv s with
    norm_map' := fun x ↦ (norm_sobolevSpace s x).symm }

/-- `H^s` is complete, transported from `L²` along the linear isometry. -/
instance sobolevCompleteSpace (s : ℝ) :
    CompleteSpace (SobolevSpace (E := E) (F := F) s) :=
  (completeSpace_congr (e := (sobolevEquiv s).toEquiv)
    (sobolevLinearIsometryEquiv s).isometry.isUniformEmbedding).mpr inferInstance

end NSFoundations
