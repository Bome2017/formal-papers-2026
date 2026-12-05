module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. G. Solodky, Y. A. Volynets, "Numerical
   differentiation of functions on the half-line in a weighted uniform metric",
   arXiv:2609.23833, https://arxiv.org/abs/2609.23833. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23833/README.md.
-/

public import Papers.arxiv_2609_23833.ErrorEstimates

/-!
# Optimal Recovery and Minimal Radius of Galerkin Information

Formalizes the minimax problem setting for numerical differentiation from noisy Fourier–Laguerre
coefficients, the minimal radius of Galerkin information `R_{N, δ}^r`, the uniform Wiener-ball
derivative bound `B`, and the isometric equivalence between Galerkin-coefficient recovery and
arbitrary direct mappings `phi : L_{2,w} → C` at `p = 2` (Proposition 3.1) from Sections 3–4 of
Solodky and Volynets, *Numerical differentiation of functions on the half-line in a weighted
uniform metric* (`arXiv:2609.23833`).

## Main declarations

* **Information operator and data spaces**: `galerkinInfo`, `perturbedData`, `coordProj`, and
  `summationRecoveryOp`.
* **Worst-case error, optimal recovery error, and Galerkin radius**: `recoveryError`,
  `optRecoveryError`, `galerkinRadius`, monotonicity in `N` and `δ`, and
  `optRecoveryError_le_galerkinRadius`.
* **Uniform Wiener-ball derivative bound `B`**: `wienerBallDerivSup`,
  `wienerBallDerivSup_lt_top`, and `galerkinRadius_le_wienerBallDerivSup`.
* **Isometric equivalence at `p = 2` (Proposition 3.1, )**:
  `directRecoveryError`, `directOptRecoveryError`, `galerkinRecoveryMap`, and `prop_MPsi`.

## Source correspondence

* Section 3 (, lines 624–749), `DifLag_20260920_en.tex`:
  - `G`, `\ell_{\max\{p, 2\}}`, `P_\Omega`, `e_\delta`, `\mathcal{E}^r_\delta`, `R^r_{N,\delta}`:
    `galerkinInfo`, `perturbedData`, `coordProj`, `recoveryError`, `optRecoveryError`,
    `galerkinRadius`, `optRecoveryError_le_galerkinRadius`.
  - `\mathcal{M}`, `E^r_\delta` `(\ref{Edelta})`, Proposition 3.1 (,
    `(\ref{ME})`): `directRecoveryError`, `directOptRecoveryError`, `galerkinRecoveryMap`,
    `prop_MPsi`.
* Section 4 (lines 965–981), `DifLag_20260920_en.tex`:
  - Monotonicity of `R^r_{N,\delta}` in `N` and `δ`: `galerkinRadius_antitone_N`,
    `galerkinRadius_monotone_delta`.
  - `(\ref{Bsup})` and `(\ref{RleB})`: `wienerBallDerivSup`, `wienerBallDerivSup_lt_top`,
    `galerkinRadius_le_wienerBallDerivSup`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped BigOperators ENNReal lp Real Topology

namespace Papers.arxiv_2609_23833

/-! ### 1. Galerkin Information Operator, Data Space, and Coordinate Projections -/

/-- The Galerkin information operator `G : L_{2,w} → ℓ^2(ℕ, ℝ)` assigning to `f` its sequence of
Fourier–Laguerre coefficients, realized as the Hilbert-basis isometric isomorphism. -/
@[expose] def galerkinInfo (α : ℝ) (hα : -1 < α) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (Polynomial.unitLaguerreHilbertBasis α hα).repr

/-- Definitional unfolding of `galerkinInfo`. -/
theorem galerkinInfo_def (α : ℝ) (hα : -1 < α) :
    galerkinInfo α hα = (Polynomial.unitLaguerreHilbertBasis α hα).repr := rfl

/-- Coordinate evaluation of `galerkinInfo`. -/
@[simp, grind =]
theorem galerkinInfo_apply (α : ℝ) (hα : -1 < α)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) (k : ℕ) :
    galerkinInfo α hα f k = laguerreCoeff α hα f k := rfl

/-- Isometry property `‖galerkinInfo α hα f‖ = ‖f‖`. -/
theorem galerkinInfo_norm (α : ℝ) (hα : -1 < α)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    ‖galerkinInfo α hα f‖ = ‖f‖ :=
  (galerkinInfo α hα).norm_map f

/-- Distance preservation `‖galerkinInfo α hα f - galerkinInfo α hα h‖ = ‖f - h‖`. -/
theorem galerkinInfo_dist (α : ℝ) (hα : -1 < α)
    (f h : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    ‖galerkinInfo α hα f - galerkinInfo α hα h‖ = ‖f - h‖ := by
  rw [← map_sub, galerkinInfo_norm]

/-- Perturbed Galerkin data `y₂ + ξ ∈ ℓ^2 + ℓ^p = ℓ^{\max\{p, 2\}}`. -/
@[expose] def perturbedData (p : ℝ≥0∞) (y₂ : lp (fun _ : ℕ ↦ ℝ) 2)
    (ξ : lp (fun _ : ℕ ↦ ℝ) p) : lp (fun _ : ℕ ↦ ℝ) (max p 2) :=
  ⟨(⇑y₂ : ℕ → ℝ) + (⇑ξ : ℕ → ℝ),
    ((lp.memℓp y₂).of_exponent_ge (le_max_right p 2)).add
      ((lp.memℓp ξ).of_exponent_ge (le_max_left p 2))⟩

/-- Definitional unfolding of `perturbedData`. -/
theorem perturbedData_def (p : ℝ≥0∞) (y₂ : lp (fun _ : ℕ ↦ ℝ) 2)
    (ξ : lp (fun _ : ℕ ↦ ℝ) p) :
    perturbedData p y₂ ξ =
      ⟨(⇑y₂ : ℕ → ℝ) + (⇑ξ : ℕ → ℝ),
        ((lp.memℓp y₂).of_exponent_ge (le_max_right p 2)).add
          ((lp.memℓp ξ).of_exponent_ge (le_max_left p 2))⟩ := rfl

/-- Coordinatewise evaluation `(perturbedData p y₂ ξ) k = y₂ k + ξ k`. -/
@[simp, grind =]
theorem perturbedData_apply (p : ℝ≥0∞) (y₂ : lp (fun _ : ℕ ↦ ℝ) 2)
    (ξ : lp (fun _ : ℕ ↦ ℝ) p) (k : ℕ) :
    perturbedData p y₂ ξ k = y₂ k + ξ k := rfl

/-- Finite coordinate projection `P_Ω : ℓ^q(ℕ, ℝ) → ℓ^q(ℕ, ℝ)` retaining indices in `Ω`. -/
@[expose] def coordProj (q : ℝ≥0∞) (Ω : Finset ℕ) (y : lp (fun _ : ℕ ↦ ℝ) q) :
    lp (fun _ : ℕ ↦ ℝ) q :=
  ⟨fun k ↦ if k ∈ Ω then y k else 0,
    (memℓp_zero (Ω.finite_toSet.subset fun k hk ↦ by
      by_contra h
      exact hk (ite_eq_right h))).of_exponent_ge bot_le⟩

/-- Definitional unfolding of `coordProj`. -/
theorem coordProj_def (q : ℝ≥0∞) (Ω : Finset ℕ) (y : lp (fun _ : ℕ ↦ ℝ) q) :
    coordProj q Ω y =
      ⟨fun k ↦ if k ∈ Ω then y k else 0,
        (memℓp_zero (Ω.finite_toSet.subset fun k hk ↦ by
          by_contra h
          exact hk (ite_eq_right h))).of_exponent_ge bot_le⟩ := rfl

/-- Coordinatewise evaluation of `coordProj`. -/
@[simp, grind =]
theorem coordProj_apply (q : ℝ≥0∞) (Ω : Finset ℕ) (y : lp (fun _ : ℕ ↦ ℝ) q) (k : ℕ) :
    coordProj q Ω y k = if k ∈ Ω then y k else 0 := rfl

/-- `coordProj q ∅ y = 0`. -/
@[simp, grind =]
theorem coordProj_empty (q : ℝ≥0∞) (y : lp (fun _ : ℕ ↦ ℝ) q) :
    coordProj q ∅ y = 0 := by
  ext k
  simp

/-- `coordProj q Ω y = 0` whenever `y` vanishes identically on `Ω`. -/
theorem coordProj_eq_zero_of_forall {q : ℝ≥0∞} {Ω : Finset ℕ} {y : lp (fun _ : ℕ ↦ ℝ) q}
    (hy : ∀ k ∈ Ω, y k = 0) :
    coordProj q Ω y = 0 := by
  ext k
  rw [coordProj_apply, lp.coeFn_zero, Pi.zero_apply]
  split_ifs with hk
  · exact hy k hk
  · rfl

/-- Recovery operator `ψ^N : y ↦ (S_N^ν y)^{(r)} |_{(0, ∞)}` associated with a summation array `ν`.
-/
@[expose] def summationRecoveryOp (α : ℝ) (r : ℕ) (ν : ℕ → ℕ → ℝ) (N : ℕ) (p : ℝ≥0∞)
    (y : lp (fun _ : ℕ ↦ ℝ) (max p 2)) : C(Set.Ioi (0 : ℝ), ℝ) :=
  restrictIoiCont (continuousOn_iteratedDeriv_summationApprox α ν N (⇑y) r)

/-- Definitional unfolding of `summationRecoveryOp`. -/
theorem summationRecoveryOp_def (α : ℝ) (r : ℕ) (ν : ℕ → ℕ → ℝ) (N : ℕ) (p : ℝ≥0∞)
    (y : lp (fun _ : ℕ ↦ ℝ) (max p 2)) :
    summationRecoveryOp α r ν N p y =
      restrictIoiCont (continuousOn_iteratedDeriv_summationApprox α ν N (⇑y) r) := rfl

/-- Pointwise evaluation of `summationRecoveryOp`. -/
@[simp, grind =]
theorem summationRecoveryOp_apply (α : ℝ) (r : ℕ) (ν : ℕ → ℕ → ℝ) (N : ℕ) (p : ℝ≥0∞)
    (y : lp (fun _ : ℕ ↦ ℝ) (max p 2)) (t : Set.Ioi (0 : ℝ)) :
    summationRecoveryOp α r ν N p y t = iteratedDeriv r (summationApprox α ν N (⇑y)) t.1 := rfl

/-- Because `(ℓ_k^{(α)})^{(r)} = 0` for `k < r`, `summationRecoveryOp` depends only on the
coordinates in `Finset.Icc r N`. -/
theorem summationRecoveryOp_comp_coordProj_Icc (α : ℝ) (r : ℕ) (ν : ℕ → ℕ → ℝ) (N : ℕ)
    (p : ℝ≥0∞) (y : lp (fun _ : ℕ ↦ ℝ) (max p 2)) :
    summationRecoveryOp α r ν N p (coordProj (max p 2) (Finset.Icc r N) y) =
      summationRecoveryOp α r ν N p y := by
  ext t
  rw [summationRecoveryOp_apply, summationRecoveryOp_apply,
    iteratedDeriv_summationApprox_eq_Icc, iteratedDeriv_summationApprox_eq_Icc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [coordProj_apply, ite_eq_left hk]

/-! ### 2. Worst-Case Error `e_δ`, Optimal Error `\mathcal{E}^r_δ`, and Galerkin Radius -/

/-- Worst-case error `e_δ(W_s^μ, ψ G, C, ℓ_p)` of a recovery operator
`ψ : ℓ^{\max\{p, 2\}} → C((0, ∞), ℝ)` over `f ∈ W_s^μ` and `‖ξ‖_{ℓ_p} ≤ δ`. -/
@[expose] def recoveryError (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ δ : ℝ)
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(Set.Ioi (0 : ℝ), ℝ)) : ℝ≥0∞ :=
  ⨆ (f : wienerBall α hα s μ) (ξ : {ξ : lp (fun _ : ℕ ↦ ℝ) p // ‖ξ‖ ≤ δ}),
    weightedSupNorm α
      (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1 -
        ψ (perturbedData p (galerkinInfo α hα f.1) ξ.1) t)

/-- Definitional unfolding of `recoveryError`. -/
theorem recoveryError_def (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ δ : ℝ)
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(Set.Ioi (0 : ℝ), ℝ)) :
    recoveryError α hα r s p μ δ ψ =
      ⨆ (f : wienerBall α hα s μ) (ξ : {ξ : lp (fun _ : ℕ ↦ ℝ) p // ‖ξ‖ ≤ δ}),
        weightedSupNorm α
          (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1 -
            ψ (perturbedData p (galerkinInfo α hα f.1) ξ.1) t) := rfl

/-- Pointwise lower bound `weightedSupNorm α ... ≤ recoveryError α hα r s p μ δ ψ`. -/
theorem le_recoveryError {α : ℝ} {hα : -1 < α} {r : ℕ} {s p : ℝ≥0∞} {μ δ : ℝ}
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(Set.Ioi (0 : ℝ), ℝ))
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : f ∈ wienerBall α hα s μ) {ξ : lp (fun _ : ℕ ↦ ℝ) p} (hξ : ‖ξ‖ ≤ δ) :
    weightedSupNorm α
        (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1 -
          ψ (perturbedData p (galerkinInfo α hα f) ξ) t) ≤
      recoveryError α hα r s p μ δ ψ := by
  rw [recoveryError_def]
  exact le_iSup_of_le ⟨f, hf⟩ (le_iSup (fun ξ' : {ξ : lp (fun _ : ℕ ↦ ℝ) p // ‖ξ‖ ≤ δ} ↦
    weightedSupNorm α (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1 -
      ψ (perturbedData p (galerkinInfo α hα f) ξ'.1) t)) ⟨ξ, hξ⟩)

/-- Upper-bound characterization for `recoveryError`. -/
theorem recoveryError_le_iff {α : ℝ} {hα : -1 < α} {r : ℕ} {s p : ℝ≥0∞} {μ δ : ℝ}
    {ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(Set.Ioi (0 : ℝ), ℝ)} {B : ℝ≥0∞} :
    recoveryError α hα r s p μ δ ψ ≤ B ↔
      ∀ f ∈ wienerBall α hα s μ, ∀ ξ : lp (fun _ : ℕ ↦ ℝ) p, ‖ξ‖ ≤ δ →
        weightedSupNorm α
          (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1 -
            ψ (perturbedData p (galerkinInfo α hα f) ξ) t) ≤ B := by
  rw [recoveryError_def, iSup_le_iff]
  constructor
  · intro h f hf ξ hξ
    exact iSup_le_iff.mp (h ⟨f, hf⟩) ⟨ξ, hξ⟩
  · intro h f
    rw [iSup_le_iff]
    intro ξ
    exact h f.1 f.2 ξ.1 ξ.2

/-- Monotonicity of `recoveryError` in the noise level `δ`. -/
theorem recoveryError_monotone_delta (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ : ℝ)
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(Set.Ioi (0 : ℝ), ℝ))
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    recoveryError α hα r s p μ δ₁ ψ ≤ recoveryError α hα r s p μ δ₂ ψ := by
  rw [recoveryError_le_iff]
  exact fun f hf ξ hξ ↦ le_recoveryError ψ hf (hξ.trans hδ)

/-- Optimal recovery error `\mathcal{E}^r_δ(W_s^μ, Ψ, C, ℓ_p)` over all arbitrary recovery
operators `ψ : ℓ^{\max\{p, 2\}} → C((0, ∞), ℝ)`. -/
@[expose] def optRecoveryError (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ δ : ℝ) : ℝ≥0∞ :=
  ⨅ ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(Set.Ioi (0 : ℝ), ℝ), recoveryError α hα r s p μ δ ψ

/-- Definitional unfolding of `optRecoveryError`. -/
theorem optRecoveryError_def (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ δ : ℝ) :
    optRecoveryError α hα r s p μ δ =
      ⨅ ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(Set.Ioi (0 : ℝ), ℝ),
        recoveryError α hα r s p μ δ ψ := rfl

/-- Upper bound `optRecoveryError α hα r s p μ δ ≤ recoveryError α hα r s p μ δ ψ`. -/
theorem optRecoveryError_le_recoveryError (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ δ : ℝ)
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(Set.Ioi (0 : ℝ), ℝ)) :
    optRecoveryError α hα r s p μ δ ≤ recoveryError α hα r s p μ δ ψ :=
  iInf_le _ ψ

/-- Monotonicity of `optRecoveryError` in the noise level `δ`. -/
theorem optRecoveryError_monotone_delta (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ : ℝ)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    optRecoveryError α hα r s p μ δ₁ ≤ optRecoveryError α hα r s p μ δ₂ := by
  rw [optRecoveryError_def, optRecoveryError_def]
  exact iInf_mono fun ψ ↦ recoveryError_monotone_delta α hα r s p μ ψ hδ

/-- Minimal radius of Galerkin information `R^r_{N,δ}(W_s^μ, Ψ_N, C, ℓ_p)` over all algorithms
`ψ ∘ P_Ω` with `Ω.card ≤ N`. -/
@[expose] def galerkinRadius (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ : ℝ) (N : ℕ)
    (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (Ω : {Ω : Finset ℕ // Ω.card ≤ N})
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(Set.Ioi (0 : ℝ), ℝ)),
    recoveryError α hα r s p μ δ (fun y ↦ ψ (coordProj (max p 2) Ω.1 y))

/-- Definitional unfolding of `galerkinRadius`. -/
theorem galerkinRadius_def (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ : ℝ) (N : ℕ) (δ : ℝ) :
    galerkinRadius α hα r s p μ N δ =
      ⨅ (Ω : {Ω : Finset ℕ // Ω.card ≤ N})
        (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(Set.Ioi (0 : ℝ), ℝ)),
        recoveryError α hα r s p μ δ (fun y ↦ ψ (coordProj (max p 2) Ω.1 y)) := rfl

/-- Upper bound `galerkinRadius ≤ recoveryError (ψ ∘ P_Ω)` for any `Ω` with `Ω.card ≤ N`. -/
theorem galerkinRadius_le_recoveryError {α : ℝ} {hα : -1 < α} {r : ℕ} {s p : ℝ≥0∞} {μ : ℝ}
    {N : ℕ} {δ : ℝ} {Ω : Finset ℕ} (hΩ : Ω.card ≤ N)
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(Set.Ioi (0 : ℝ), ℝ)) :
    galerkinRadius α hα r s p μ N δ ≤
      recoveryError α hα r s p μ δ (fun y ↦ ψ (coordProj (max p 2) Ω y)) := by
  rw [galerkinRadius_def]
  exact iInf_le_of_le ⟨Ω, hΩ⟩
    (iInf_le (fun ψ' : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(Set.Ioi (0 : ℝ), ℝ) ↦
      recoveryError α hα r s p μ δ (fun y ↦ ψ' (coordProj (max p 2) Ω y))) ψ)

/-- Inclusion `\mathcal{E}^r_δ ≤ R^r_{N,δ}` from Section 3 (valid for all `N` and `δ`). -/
theorem optRecoveryError_le_galerkinRadius (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ : ℝ)
    (N : ℕ) (δ : ℝ) :
    optRecoveryError α hα r s p μ δ ≤ galerkinRadius α hα r s p μ N δ := by
  rw [galerkinRadius_def]
  refine le_iInf fun Ω ↦ le_iInf fun ψ ↦ ?_
  exact optRecoveryError_le_recoveryError α hα r s p μ δ (fun y ↦ ψ (coordProj (max p 2) Ω.1 y))

/-- Antitonicity of `galerkinRadius` in the information budget `N` (`\Psi_{N₁} ⊆ \Psi_{N₂}`). -/
theorem galerkinRadius_antitone_N (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ : ℝ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (δ : ℝ) :
    galerkinRadius α hα r s p μ N₂ δ ≤ galerkinRadius α hα r s p μ N₁ δ := by
  rw [galerkinRadius_def]
  refine le_iInf fun Ω ↦ le_iInf fun ψ ↦ ?_
  exact galerkinRadius_le_recoveryError (Ω.2.trans hN) ψ

/-- Monotonicity of `galerkinRadius` in the noise level `δ`. -/
theorem galerkinRadius_monotone_delta (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ : ℝ) (N : ℕ)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    galerkinRadius α hα r s p μ N δ₁ ≤ galerkinRadius α hα r s p μ N δ₂ := by
  rw [galerkinRadius_def, galerkinRadius_def]
  exact iInf_mono fun Ω ↦ iInf_mono fun ψ ↦
    recoveryError_monotone_delta α hα r s p μ _ hδ

/-! ### 3. Uniform Wiener-Ball Derivative Bound `B` (`(\ref{Bsup})` and `(\ref{RleB})`) -/

/-- The supremum `B := \sup \{‖f^{(r)} \sqrt{w}‖_C : f \in W_s^\mu\}` from `(\ref{Bsup})`. -/
@[expose] def wienerBallDerivSup (α : ℝ) (hα : -1 < α) (r : ℕ) (s : ℝ≥0∞) (μ : ℝ) : ℝ≥0∞ :=
  ⨆ f : wienerBall α hα s μ,
    weightedSupNorm α (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1)

/-- Definitional unfolding of `wienerBallDerivSup`. -/
theorem wienerBallDerivSup_def (α : ℝ) (hα : -1 < α) (r : ℕ) (s : ℝ≥0∞) (μ : ℝ) :
    wienerBallDerivSup α hα r s μ =
      ⨆ f : wienerBall α hα s μ,
        weightedSupNorm α (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1) := rfl

/-- Finiteness of `B` (`(\ref{Bsup})`): for `0 ≤ α`, `1 ≤ r`, `1 ≤ s`, and `μ > r + 1 - 1 / s`,
there is `B₀ > 0` with `wienerBallDerivSup α hα r s μ ≤ ENNReal.ofReal B₀` (`< ⊤`). -/
theorem wienerBallDerivSup_le_ofReal {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ} (hμ : (r : ℝ) + 1 - invExp s < μ) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ wienerBallDerivSup α hα r s μ ≤ ENNReal.ofReal B₀ := by
  obtain ⟨c₁, hc₁, hT1⟩ := lemma_BoundT1 (hα := hα) hα0 hr hs hμ
  obtain ⟨c₂, hc₂, hscale⟩ := lemma_scale hα0 hr
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ_nn : 0 ≤ μ := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith [invExp_le_one hs]
  let B₀ : ℝ := c₁ * (r : ℝ) ^ (-accExp r s μ) + c₂ * (r : ℝ) ^ r
  refine ⟨B₀, by positivity, ?_⟩
  rw [wienerBallDerivSup_def, iSup_le_iff]
  rintro ⟨f, hf1, hf2⟩
  have hsplit : (fun t : Set.Ioi (0 : ℝ) ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1) =
      (fun t : Set.Ioi (0 : ℝ) ↦
        iteratedDeriv r (wienerSmoothRep α hα f) t.1 -
          iteratedDeriv r (summationApprox α fourierArray r (laguerreCoeff α hα f)) t.1) +
      (fun t : Set.Ioi (0 : ℝ) ↦
        iteratedDeriv r (summationApprox α fourierArray r (laguerreCoeff α hα f)) t.1) := by
    ext t; simp
  have hterm_r : (fun t : Set.Ioi (0 : ℝ) ↦
      iteratedDeriv r (summationApprox α fourierArray r (laguerreCoeff α hα f)) t.1) =
      laguerreCoeff α hα f r •
        fun t : Set.Ioi (0 : ℝ) ↦
          iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α r).eval x) t.1 := by
    ext t
    rw [iteratedDeriv_summationApprox_eq_Icc, Finset.Icc_self, Finset.sum_singleton,
      fourierArray_apply, one_mul, Pi.smul_apply, smul_eq_mul]
  have hb1 : weightedSupNorm α
      (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1 -
        iteratedDeriv r (summationApprox α fourierArray r (laguerreCoeff α hα f)) t.1) ≤
      ENNReal.ofReal (c₁ * (r : ℝ) ^ (-accExp r s μ)) := by
    refine (hT1 f hf1 r le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    calc c₁ * wienerNorm α hα s μ f * (r : ℝ) ^ (-accExp r s μ)
        ≤ c₁ * 1 * (r : ℝ) ^ (-accExp r s μ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf2 hc₁.le) (by positivity)
      _ = c₁ * (r : ℝ) ^ (-accExp r s μ) := by ring
  have hcoeff_le : |laguerreCoeff α hα f r| ≤ 1 := by
    have hw1 : 1 ≤ wienerWeight μ r := one_le_wienerWeight hμ_nn r
    calc |laguerreCoeff α hα f r| = 1 * |laguerreCoeff α hα f r| := (one_mul _).symm
      _ ≤ wienerWeight μ r * |laguerreCoeff α hα f r| :=
          mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
      _ ≤ wienerNorm α hα s μ f := wienerWeight_mul_abs_laguerreCoeff_le_wienerNorm hs hf1 r
      _ ≤ 1 := hf2
  have hb2 : weightedSupNorm α
      (fun t ↦ iteratedDeriv r (summationApprox α fourierArray r (laguerreCoeff α hα f)) t.1) ≤
      ENNReal.ofReal (c₂ * (r : ℝ) ^ r) := by
    rw [hterm_r, weightedSupNorm_smul]
    calc ENNReal.ofReal |laguerreCoeff α hα f r| *
          weightedSupNorm α (fun t ↦
            iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α r).eval x) t.1)
        ≤ ENNReal.ofReal 1 * ENNReal.ofReal (c₂ * (r : ℝ) ^ r) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hcoeff_le) (hscale r hr le_rfl r le_rfl)
            bot_le bot_le
      _ = ENNReal.ofReal (c₂ * (r : ℝ) ^ r) := by
          rw [ENNReal.ofReal_one, one_mul]
  rw [hsplit]
  refine (weightedSupNorm_add_le α _ _).trans ((add_le_add hb1 hb2).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Finiteness `wienerBallDerivSup α hα r s μ < ⊤` (`(\ref{Bsup})`). -/
theorem wienerBallDerivSup_lt_top {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ} (hμ : (r : ℝ) + 1 - invExp s < μ) :
    wienerBallDerivSup α hα r s μ < ⊤ := by
  obtain ⟨B₀, _, hB₀⟩ := wienerBallDerivSup_le_ofReal (hα := hα) hα0 hr hs hμ
  exact lt_of_le_of_lt hB₀ ENNReal.ofReal_lt_top

/-- Uniform upper bound `R^r_{N,δ} ≤ B` (`(\ref{RleB})`) obtained from the zero algorithm
`Ω = ∅`, `ψ ≡ 0`. -/
theorem galerkinRadius_le_wienerBallDerivSup (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞)
    (μ : ℝ) (N : ℕ) (δ : ℝ) :
    galerkinRadius α hα r s p μ N δ ≤ wienerBallDerivSup α hα r s μ := by
  refine (galerkinRadius_le_recoveryError (Ω := ∅) (Nat.zero_le N) (fun _ ↦ 0)).trans ?_
  rw [recoveryError_le_iff]
  intro f hf _ _
  have hsub : (fun t : Set.Ioi (0 : ℝ) ↦
      iteratedDeriv r (wienerSmoothRep α hα f) t.1 - (0 : C(Set.Ioi (0 : ℝ), ℝ)) t) =
      fun t : Set.Ioi (0 : ℝ) ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1 := by
    ext t; simp
  rw [hsub, wienerBallDerivSup_def]
  exact le_iSup (fun g : wienerBall α hα s μ ↦
    weightedSupNorm α (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα g.1) t.1)) ⟨f, hf⟩

/-! ### 4. Direct Recovery on `L_{2,w}` and Proposition 3.1 (, `(\ref{ME})`) -/

/-- Worst-case error of an arbitrary direct mapping `phi : L_{2,w} → C((0, ∞), ℝ)`
from `\mathcal{M}` over `f ∈ W_s^μ` and `‖f - h‖_{L_{2,w}} ≤ δ`. -/
@[expose] def directRecoveryError (α : ℝ) (hα : -1 < α) (r : ℕ) (s : ℝ≥0∞) (μ δ : ℝ)
    (phi : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) → C(Set.Ioi (0 : ℝ), ℝ)) :
    ℝ≥0∞ :=
  ⨆ (f : wienerBall α hα s μ)
    (h : {h : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) // ‖f.1 - h‖ ≤ δ}),
    weightedSupNorm α (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1 - phi h.1 t)

/-- Definitional unfolding of `directRecoveryError`. -/
theorem directRecoveryError_def (α : ℝ) (hα : -1 < α) (r : ℕ) (s : ℝ≥0∞) (μ δ : ℝ)
    (phi : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) → C(Set.Ioi (0 : ℝ), ℝ)) :
    directRecoveryError α hα r s μ δ phi =
      ⨆ (f : wienerBall α hα s μ)
        (h : {h : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) // ‖f.1 - h‖ ≤ δ}),
        weightedSupNorm α
          (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1 - phi h.1 t) := rfl

/-- Optimal recovery error `E^r_δ(W_s^μ, \mathcal{M}, C)` from `(\ref{Edelta})` over all arbitrary
mappings `phi : L_{2,w} → C((0, ∞), ℝ)`. -/
@[expose] def directOptRecoveryError (α : ℝ) (hα : -1 < α) (r : ℕ) (s : ℝ≥0∞) (μ δ : ℝ) :
    ℝ≥0∞ :=
  ⨅ phi : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) → C(Set.Ioi (0 : ℝ), ℝ),
    directRecoveryError α hα r s μ δ phi

/-- Definitional unfolding of `directOptRecoveryError`. -/
theorem directOptRecoveryError_def (α : ℝ) (hα : -1 < α) (r : ℕ) (s : ℝ≥0∞) (μ δ : ℝ) :
    directOptRecoveryError α hα r s μ δ =
      ⨅ phi : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) → C(Set.Ioi (0 : ℝ), ℝ),
        directRecoveryError α hα r s μ δ phi := rfl

/-- The correspondence `J : ψ ↦ ψ ∘ G` between recovery operators `ψ : ℓ^2(ℕ, ℝ) → C((0, ∞), ℝ)`
and direct mappings `phi : L_{2,w} → C((0, ∞), ℝ)` from Proposition 3.1. -/
@[expose] def galerkinRecoveryMap (α : ℝ) (hα : -1 < α)
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max (2 : ℝ≥0∞) 2) → C(Set.Ioi (0 : ℝ), ℝ))
    (h : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) : C(Set.Ioi (0 : ℝ), ℝ) :=
  ψ (perturbedData 2 (galerkinInfo α hα h) 0)

/-- Definitional unfolding of `galerkinRecoveryMap`. -/
theorem galerkinRecoveryMap_def (α : ℝ) (hα : -1 < α)
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max (2 : ℝ≥0∞) 2) → C(Set.Ioi (0 : ℝ), ℝ))
    (h : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    galerkinRecoveryMap α hα ψ h = ψ (perturbedData 2 (galerkinInfo α hα h) 0) := rfl

/-- **Proposition 3.1 (, `(\ref{ME})`)**: at `p = 2`, the mapping
`J : ψ ↦ ψ ∘ G` is a bijection from recovery operators `ℓ^2(ℕ, ℝ) → C((0, ∞), ℝ)` onto all
mappings `L_{2,w} → C((0, ∞), ℝ)` that preserves worst-case error for every `ψ` and every `δ`,
and hence `E^r_δ(W_s^μ, \mathcal{M}, C) = \mathcal{E}^r_δ(W_s^μ, Ψ, C, ℓ_2)`. -/
theorem prop_MPsi (α : ℝ) (hα : -1 < α) (r : ℕ) (s : ℝ≥0∞) (μ δ : ℝ) :
    Function.Bijective (galerkinRecoveryMap α hα) ∧
      (∀ ψ : lp (fun _ : ℕ ↦ ℝ) (max (2 : ℝ≥0∞) 2) → C(Set.Ioi (0 : ℝ), ℝ),
        recoveryError α hα r s 2 μ δ ψ =
          directRecoveryError α hα r s μ δ (galerkinRecoveryMap α hα ψ)) ∧
      directOptRecoveryError α hα r s μ δ = optRecoveryError α hα r s 2 μ δ := by
  let toL2 : lp (fun _ : ℕ ↦ ℝ) (max (2 : ℝ≥0∞) 2) → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun y ↦ ⟨(⇑y : ℕ → ℝ), (lp.memℓp y).of_exponent_ge (max_self (2 : ℝ≥0∞)).le⟩
  have hbij : Function.Bijective (galerkinRecoveryMap α hα) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun phi y ↦ phi ((galerkinInfo α hα).symm (toL2 y)), fun ψ ↦ ?_, fun phi ↦ ?_⟩
    · ext y t
      dsimp only
      rw [galerkinRecoveryMap_def]
      congr 1
      have harg : perturbedData 2
          (galerkinInfo α hα ((galerkinInfo α hα).symm (toL2 y))) 0 = y := by
        ext k
        rw [(galerkinInfo α hα).apply_symm_apply]
        simp [toL2]
      rw [harg]
    · ext h t
      dsimp only
      rw [galerkinRecoveryMap_def]
      congr 1
      have hto : toL2 (perturbedData 2 (galerkinInfo α hα h) 0) = galerkinInfo α hα h := by
        ext k; simp [toL2]
      rw [hto, (galerkinInfo α hα).symm_apply_apply]
  have herr : ∀ ψ : lp (fun _ : ℕ ↦ ℝ) (max (2 : ℝ≥0∞) 2) → C(Set.Ioi (0 : ℝ), ℝ),
      recoveryError α hα r s 2 μ δ ψ =
        directRecoveryError α hα r s μ δ (galerkinRecoveryMap α hα ψ) := by
    intro ψ
    rw [recoveryError_def, directRecoveryError_def]
    refine iSup_congr fun f ↦ ?_
    refine le_antisymm (iSup_le fun ξ ↦ ?_) (iSup_le fun h ↦ ?_)
    · let h : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) :=
        f.1 + (galerkinInfo α hα).symm ξ.1
      have hh_norm : ‖f.1 - h‖ ≤ δ := by
        have hsub : f.1 - h = -(galerkinInfo α hα).symm ξ.1 := by
          dsimp [h]; abel
        rw [hsub, norm_neg, (galerkinInfo α hα).symm.norm_map]
        exact ξ.2
      have harg : perturbedData 2 (galerkinInfo α hα f.1) ξ.1 =
          perturbedData 2 (galerkinInfo α hα h) 0 := by
        ext k
        simp [h]
      calc weightedSupNorm α
            (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1 -
              ψ (perturbedData 2 (galerkinInfo α hα f.1) ξ.1) t)
          = weightedSupNorm α
              (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1 -
                galerkinRecoveryMap α hα ψ h t) := by
            rw [harg, galerkinRecoveryMap_def]
        _ ≤ ⨆ h' : {h : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) // ‖f.1 - h‖ ≤ δ},
              weightedSupNorm α
                (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1 -
                  galerkinRecoveryMap α hα ψ h'.1 t) :=
            le_iSup (fun h' : {h : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) //
              ‖f.1 - h‖ ≤ δ} ↦ weightedSupNorm α
                (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1 -
                  galerkinRecoveryMap α hα ψ h'.1 t)) ⟨h, hh_norm⟩
    · let ξ : lp (fun _ : ℕ ↦ ℝ) 2 := galerkinInfo α hα (h.1 - f.1)
      have hξ_norm : ‖ξ‖ ≤ δ := by
        dsimp [ξ]
        rw [galerkinInfo_norm, norm_sub_rev]
        exact h.2
      have harg : perturbedData 2 (galerkinInfo α hα h.1) 0 =
          perturbedData 2 (galerkinInfo α hα f.1) ξ := by
        ext k
        simp [ξ]
      calc weightedSupNorm α
            (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1 -
              galerkinRecoveryMap α hα ψ h.1 t)
          = weightedSupNorm α
              (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1 -
                ψ (perturbedData 2 (galerkinInfo α hα f.1) ξ) t) := by
            rw [galerkinRecoveryMap_def, harg]
        _ ≤ ⨆ ξ' : {ξ : lp (fun _ : ℕ ↦ ℝ) 2 // ‖ξ‖ ≤ δ},
              weightedSupNorm α
                (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1 -
                  ψ (perturbedData 2 (galerkinInfo α hα f.1) ξ'.1) t) :=
            le_iSup (fun ξ' : {ξ : lp (fun _ : ℕ ↦ ℝ) 2 // ‖ξ‖ ≤ δ} ↦
              weightedSupNorm α
                (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1 -
                  ψ (perturbedData 2 (galerkinInfo α hα f.1) ξ'.1) t)) ⟨ξ, hξ_norm⟩
  refine ⟨hbij, herr, ?_⟩
  rw [directOptRecoveryError_def, optRecoveryError_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ψ ↦ ?_
    exact (iInf_le (fun phi ↦ directRecoveryError α hα r s μ δ phi)
      (galerkinRecoveryMap α hα ψ)).trans_eq (herr ψ).symm
  · refine le_iInf fun phi ↦ ?_
    obtain ⟨ψ, rfl⟩ := hbij.2 phi
    exact (iInf_le (fun ψ' ↦ recoveryError α hα r s 2 μ δ ψ') ψ).trans_eq (herr ψ)

end Papers.arxiv_2609_23833
