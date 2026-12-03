# NS Mathlib Foundations

Foundations in [Mathlib](https://github.com/leanprover-community/mathlib4) for the
analytic machinery behind Kato's local well-posedness theory for the
Navier–Stokes equations — the pieces that Mathlib does not currently have and
that any formal attack on the PDE side needs first:

1. **Sobolev embedding** `H^s ↪ C^k_b` for `s > k + d/2`,
2. **heat-semigroup smoothing estimates**,
3. the **Leray projector as a Fourier multiplier**, with the `H^s` product estimate.

This repository builds those bricks one at a time, in dependency order. Nothing
here depends on the truth of any Navier–Stokes existence statement; each brick
is an independent, kernel-verified piece of library infrastructure.

## Status

| Brick | Contents | Status |
| --- | --- | --- |
| 0b — `H^s` packaging (`Brick0b.lean`) | `SobolevSpace s`: `H^s` as a normed, complete space in its own right, linearly isometric to `L²` via the Bessel-potential representative (`sobolevLinearIsometryEquiv`, `sobolevCompleteSpace`) | **done** |
| (i) phase 1 (`BrickI.lean`) | Assembly step: `𝓕f ∈ L¹ ⇒ f` has a bounded continuous representative; headline result `sobolev_exists_boundedContinuous_rep` (the `k = 0` Sobolev embedding) | **done** |
| (i) phase 2 (`BrickI2.lean`) | Quantitative bound `‖g‖ ≤ C(s)·‖x‖` (`sobolev_boundedContinuous_rep_with_bound`, with `MemSobolev.fourier_memL1_with_bound`); Fourier-side norm identity `norm_sobolevSpace_eq_fourier`; the `k = 1` step: line derivative `SobolevSpace s → SobolevSpace (s − 1)` with operator bound `norm_sobolevLineDeriv_le` | **done** |
| (i) phase 3 (`BrickI3.lean`, `BrickI4.lean`) | Full `C^k_b` packaging for general `k`: headline theorem `sobolev_embedding_Ck` — for `s > k + (dim E)/2` every `x : SobolevSpace s` has a bounded continuous representative whose iterated derivatives up to order `k` are bounded by explicit constants `(2π)^j · C(s − j) · ‖x‖` | **done** |
| 0a — Minkowski + Young (`Brick0a1.lean`, `Brick0a2.lean`) | The Minkowski integral inequality at `p = 1` (Tonelli) and `p = 2` (Cauchy–Schwarz), with its Bochner-valued corollary; convolution Young at the endpoint pairs the later bricks consume: `memLp_convolution_young_one_two_two` (`‖f ⋆ g‖₂ ≤ ‖f‖₁‖g‖₂`) and `memLp_convolution_young_one_one_one`. Neither result exists in Mathlib. The general-exponent Young inequality (which needs a three-function Hölder argument or real interpolation, also absent) remains open here | **done** (endpoint cases) |
| (ii) (`BrickII.lean`, `BrickII2.lean`) | Heat flow as a Fourier multiplier (symbol `exp(−(2π)²t‖ξ‖²)`, matching Mathlib's `Δ` symbol): the contraction family `heatCLM (t ≥ 0)` with `‖e^{tΔ}x‖_{H^s} ≤ ‖x‖_{H^s}` (`norm_heatLinearMap_le`); the smoothing bound `‖e^{tΔ}x‖_{H^{s+σ}} ≤ heatSmoothConst σ · (1 + t^{−σ/2}) · ‖x‖_{H^s}` for `t > 0` with an explicit constant. Note the `1 +` factor is necessary: the naive pure form `≤ C·t^{−σ/2}` for all `t > 0` is **false** — at `ξ = 0` the symbol equals `1` while `t^{−σ/2} → 0` as `t → ∞` — and a counterexample is proved in the statement file; the pure form does hold on `0 < t ≤ 1` (`norm_heatSobolevLinearMap_le_of_le_one`). The semigroup law `heatCLM_add` (`e^{(t₁+t₂)Δ} = e^{t₁Δ} ∘ e^{t₂Δ}`) and `heatCLM_zero` are proved. Strong continuity is proved in `BrickII2.lean`: `tendsto_heatCLM_zero` — for every `s` and every `x : SobolevSpace s`, `heatCLM t x → x` as `t → 0` through `t ≥ 0` (stated over the subtype `↥(Set.Ici (0:ℝ))`, since `heatCLM`'s defining data depends on the time parameter), by Fourier-side dominated convergence; `continuous_heatCLM` extends this to continuity at every `t₀ ≥ 0` via the semigroup law and contraction | **done** |
| (iii) phase 1 (`BrickIII.lean`) | `H^s` product estimate: for `s > (dim E)/2`, `SobolevSpace s` of scalar (`ℂ`-valued) fields is a Banach algebra — `sobolevMulCLM` is a continuous bilinear product with `‖x · y‖ ≤ sobolevMulConst · ‖x‖ · ‖y‖` (`norm_sobolevMul_le`), the constant `2^(s+1)` times brick (i)'s embedding constant; the product is defined on the Fourier side (weighted convolution of the `L¹` representatives) via Peetre's inequality plus brick 0a's endpoint Young (1,1,1) and Minkowski inequalities, and is characterized as the continuous extension of the pointwise product of brick (i)'s bounded-continuous representatives. **Scalar-valued only**: the product estimate is formalized for `F = ℂ`; the `F = ℝ` case (recoverable by complexification) is not separately formalized. Leray projector: the Fourier multiplier with symbol `P(ξ) = I − ξξᵀ/‖ξ‖²` (`P(0) = id`, forced by the formula) is packaged as `lerayProj s : SobolevSpace s →L[ℂ] SobolevSpace s` on every `s`, with `‖P‖ ≤ 1` (`norm_lerayProj_le`) and `P² = P` (`lerayProj_idem`). The symbol is not smooth at `0`, so the distribution-level multiplier machine does not apply; the operator is built on the `L²` side via Plancherel and transported through `sobolevLinearIsometryEquiv` (an `L²` route that avoids Mihlin theory). The stretch goals are met: the range is exactly the divergence-free fields, in both directions (`lerayProj_divFree`: the range satisfies `ξ · û(ξ) = 0` a.e.; `lerayProj_of_divFree`: divergence-free fields are fixed by `P`), and `P` kills fields parallel to `ξ`, i.e. gradient fields on the Fourier side (`lerayProj_eq_zero_of_parallel`). One honest limitation: `lerayProj` is written via a fixed standard orthonormal basis (`stdOrthonormalBasis`); basis-independence of the operator and its invariance on real vector fields are remarks in the file's comments, not formalized theorems | **done** (phase 1) |

Every completed result is verified by the Lean kernel and audited: CI runs
`#print axioms` on the headline declarations (see `Audit.lean`) and fails if
anything depends on more than the standard axioms `propext`,
`Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`, no custom axioms.

## Credit where it is due

This project stands on Mathlib's distribution theory
(`Mathlib/Analysis/Distribution/Sobolev.lean` and the surrounding
`TemperedDistribution` / Fourier machinery). In particular:

- the Bessel-potential definition `TemperedDistribution.MemSobolev` is **Mathlib's**;
- the embedding's main computation, `MemSobolev.fourier_memL1`
  (`s > d/2 ⇒ 𝓕f ∈ L¹`), is **Mathlib's** — its author even notes in the
  docstring that it is the main computation of the embedding theorem.

What this repository adds is what Mathlib does not have: the packaged
normed/complete space `SobolevSpace s`, the assembly of the embedding theorem
from that main computation, its quantitative form, the Fourier-side norm
identity, and the higher-order steps — each proved here, with the borrowed
pieces named as borrowed.

## Building locally

Toolchain: Lean `v4.33.1` (see `lean-toolchain`); Mathlib is pinned to an
exact commit in `lakefile.toml` / `lake-manifest.json`
(`0df444a360eaa60ab8c11dca51a86af692955474`, the commit tagged `v4.33.1`).

```sh
# with elan installed:
lake exe cache get   # download Mathlib's precompiled artefacts — do not build Mathlib from source
lake build
lake env lean Audit.lean   # optional: axiom audit of the headline results
```

The brick files are top-level modules (`Brick0b`, `BrickI`, `BrickI2`) that
import each other by those names; they live at the repository root and are
gathered into one Lake library by globs in `lakefile.toml`.

## CI

`.github/workflows/lean.yml` runs on every push (and manually): it frees disk
space on the runner, installs elan, restores a `.lake` cache, fetches Mathlib's
precompiled cache with `lake exe cache get`, runs `lake build`, then runs the
axiom audit from `Audit.lean` and fails the job if `sorryAx` appears. Per-step
timings and the audit output are written to the job summary.

## Layout

- `Brick0b.lean`, `BrickI.lean`, `BrickI2.lean`, `BrickI3.lean`, `BrickI4.lean`, `Brick0a1.lean`, `Brick0a2.lean`, `BrickII.lean`, `BrickII2.lean`, `BrickIII.lean` — the bricks (namespace `NSFoundations`)
- `Audit.lean` — `#print axioms` audit list; not part of the library build
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — the pinned build
