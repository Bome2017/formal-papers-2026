/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.HJBAndVerification
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Process.Predictable.Basic
public import TauCeti.Probability.Process.TimeMeasure

/-!
# Admissible Controlled Diffusions (`Section 2.1`, `Theorem \ref{main_value}`)

Shared definitions for finite-horizon admissible controlled diffusions
`X_s = x + ∫_t^s u_r dr + √(2β) (B_s - B_t)` with finite quadratic control energy
`𝔼 ∫_t^T ‖u_s‖² ds < ∞` on arbitrary filtered probability spaces carrying an independent
`d`-dimensional continuous Brownian motion (`LLTT_optimal_optimizer.tex`, lines 234–245).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:
* `IsIndepFilteredBrownian`: independent continuous `d`-dimensional `ℱ`-Brownian motion on an
  arbitrary filtered probability space, built on `TauCeti.Probability.IsFilteredPreBrownianReal`.
* `IsAdmissibleControlledDiffusion`: predicate asserting that `(X, u)` satisfies the controlled
  diffusion SDE driven by `B` on `[t₀, T₀]` with `L²`-integrable predictable control `u` (zero
  assumed Itô formula on the value function).
* `AdmissibleControlData`: bundled admissible controlled diffusion over a probability space in
  `Type` with integrable terminal cost `f (X T₀)`, indexing `V_λ(t₀, x) = inf_u J^λ_{t₀,x}(u)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {d : ℕ}

/-- An independent continuous `d`-dimensional Brownian motion `B : Fin d → ℝ≥0 → Ω → ℝ` relative
to a filtration `ℱ` on a probability space `(Ω, P)`. Each coordinate is a continuous filtered
pre-Brownian motion, increments across coordinates are mutually independent, and vector increments
`B_t - B_s` are independent of `ℱ s`. -/
structure IsIndepFilteredBrownian {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- `P` is a probability measure. -/
  isProbability : IsProbabilityMeasure P
  /-- Each coordinate `B i` is a filtered pre-Brownian motion. -/
  coord : ∀ i : Fin d, TauCeti.Probability.IsFilteredPreBrownianReal ℱ (B i) P
  /-- Each coordinate has continuous sample paths `P`-a.s. -/
  ae_continuous : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun r ↦ B i r ω)
  /-- Coordinate increments `B i t - B i s` are mutually independent for `s ≤ t`. -/
  iIndep_sub : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → iIndepFun (fun i ω ↦ B i t ω - B i s ω) P
  /-- The vector increment `i ↦ B i t - B i s` is independent of `ℱ s` for `s ≤ t`. -/
  indep_sub_past : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω (i : Fin d) ↦ B i t ω - B i s ω) inferInstance) (ℱ s) P

/-- An admissible controlled `d`-dimensional diffusion on `[t₀, T₀]` starting from `X_{t₀} = x`
with diffusivity `β`, driven by an independent filtered continuous `d`-dimensional Brownian motion
`B` (`LLTT_optimal_optimizer.tex`, lines 234–245):
* `u` is strongly predictable with finite running energy `𝔼 ∫_{t₀}^{T₀} ‖u_s‖² ds < ∞`;
* `X` is continuous, strongly predictable, and solves
  `X_{t₀ + r} = x + ∫_0^r u_{t₀ + s} ds + √(2β) B_r` for `r ∈ [0, T₀ - t₀]`. -/
structure IsAdmissibleControlledDiffusion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsIndepFilteredBrownian ℱ B P) (β : ℝ) (t₀ T₀ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (X u : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Horizon ordering `t₀ ≤ T₀`. -/
  htT : t₀ ≤ T₀
  /-- Each coordinate of the shifted control `r ↦ u (t₀ + r)` is strongly predictable. -/
  hu_pred : ∀ i : Fin d, IsStronglyPredictable ℱ (fun r ω ↦ u ((t₀ : ℝ) + (r : ℝ)) ω i)
  /-- Finite quadratic control energy `𝔼 ∫_0^{T₀ - t₀} (u_{t₀ + r}^i)² dr < ∞`. -/
  hu_L2 : ∀ i : Fin d,
    Integrable (fun p : ℝ≥0 × Ω ↦ (u ((t₀ : ℝ) + (p.1 : ℝ)) p.2 i) ^ 2)
      ((TauCeti.Probability.timeMeasure (T₀ - t₀)).prod P)
  /-- The shifted state process `r ↦ X (t₀ + r)` is strongly predictable. -/
  hX_pred : IsStronglyPredictable ℱ (fun r ω ↦ X ((t₀ : ℝ) + (r : ℝ)) ω)
  /-- The shifted state process has continuous sample paths `P`-a.s. -/
  hX_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ X ((t₀ : ℝ) + (r : ℝ)) ω)
  /-- Controlled SDE `X_{t₀ + r} = x + ∫_0^r u_{t₀ + s} ds + √(2β) B_r` on `[0, T₀ - t₀]`. -/
  hX_sde : ∀ᵐ ω ∂P, ∀ r ≤ T₀ - t₀, ∀ i : Fin d,
    X ((t₀ : ℝ) + (r : ℝ)) ω i =
      x i + (∫ s in Set.Ioc (0 : ℝ≥0) r, u ((t₀ : ℝ) + (s : ℝ)) ω i ∂TauCeti.nnvolume) +
        Real.sqrt (2 * β) * B i r ω

/-- Bundled admissible controlled diffusion on a probability space `Ω : Type` with integrable
terminal cost `f (X T₀)`, indexing the infimum `inf_u J^λ_{t₀,
  x}(u)` in `Theorem \ref{main_value}`. -/
structure AdmissibleControlData (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (t₀ T₀ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) where
  /-- Underlying sample space. -/
  Ω : Type
  /-- Measurable structure on `Ω`. -/
  mΩ : MeasurableSpace Ω
  /-- Filtration indexed by elapsed time `ℝ≥0`. -/
  ℱ : Filtration ℝ≥0 mΩ
  /-- Driving `d`-dimensional Brownian motion. -/
  B : Fin d → ℝ≥0 → Ω → ℝ
  /-- Probability measure on `(Ω, mΩ)`. -/
  P : @Measure Ω mΩ
  /-- Proof that `B` is an independent filtered continuous Brownian motion under `(ℱ, P)`. -/
  hB : @IsIndepFilteredBrownian d Ω mΩ ℱ B P
  /-- State trajectory `X_s`. -/
  X : ℝ → Ω → EuclideanSpace ℝ (Fin d)
  /-- Control process `u_s`. -/
  u : ℝ → Ω → EuclideanSpace ℝ (Fin d)
  /-- Admissibility and controlled SDE relation. -/
  admissible : @IsAdmissibleControlledDiffusion d Ω mΩ ℱ B P hB β t₀ T₀ x X u
  /-- Integrability of the terminal cost `f (X T₀)`. -/
  hfX : let _ := mΩ; Integrable (fun ω ↦ f (X (T₀ : ℝ) ω)) P

end Papers.arxiv_2605_24485

end
