module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Epidemic
   Control using Stackelberg Mean Field Game with Budget Constraint", arXiv:2609.19641,
   https://arxiv.org/abs/2609.19641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19641.SMFENecessary

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Necessary Pontryagin Conditions for Stackelberg Mean-Field Equilibrium (`Theorem 3.1`)

Rigorous Gateaux / adjoint-duality proof of the Stackelberg mean-field equilibrium (SMFE)
necessary Pontryagin Maximum Principle (Theorem 3.1 / `eq:smfe_control` and `eq:smfe_fbode` in
Section `Main Theoretical Results` of *Epidemic Control using Stackelberg Mean Field Game with
Budget Constraint*, `arXiv:2609.19641`) under standard Lean axioms.

## Main declarations

- `smfe_integral_variational_ineq`: first-order Gateaux optimality inequality eliminating
  `(δp, δu, δB)` via `(φ, ψ, χ)` into `0 ≤ ∫_0^T ⟨∇_{(λ, v)} H(t), θ_t - θ*_t⟩ dt` under
  `IsShortMinorHorizon`, `IsShortAdjointHorizon`, and `IsInteriorMinorResp`.
- `smfe_ae_kkt`, `theorem_smfe_necessary_kkt`: **repaired Theorem 3.1** under
  `IsShortMinorHorizon`, `IsShortAdjointHorizon`, `IsShortConvexHorizon`, and
  `IsInteriorMinorResp` — any SMFE `θ*` satisfies the coupled FBODE system `eq:smfe_fbode`, the
  box KKT variational inequality `∀ y ∈ [0, 1]^3 × [0, V], ⟨∇_{(λ, v)} H, y - θ*_t⟩ ≥ 0` a.e.
  on `[0, T]`, and a.e. characterization `θ*_t = hamiltonianBoxOpt prm p_t u_t φ_t ψ_t χ`.
- `theorem_smfe_necessary_interior`: **interior Theorem 3.1 (`eq:smfe_control`)** — whenever
  `θ*_t ∈ (0, 1)^3 × (0, V)` a.e., `θ*` satisfies the unconstrained equations `eq:smfe_control`
  a.e. on `[0, T]`.

## Source correspondence

- `main.tex`:
  - Section `Main Theoretical Results` (Theorem 3.1, `eq:smfe_control`, `eq:smfe_fbode`):
    `theorem_smfe_necessary_kkt` and `theorem_smfe_necessary_interior` (with the boundary
    counterexample in `SMFEBoundaryCounterexample`).

## Formalization Notes

- Theorem 3.1 (`eq:smfe_control`) writes unconstrained stationarity equalities for
  `(λ^{S*}, λ^{I*}, λ^{R*}, v*)` despite the compact box constraint `[0, 1]^3 × [0, V]`.
  When optimal controls saturate boundary constraints (proved in `SMFEBoundaryCounterexample`),
  the true necessary condition is the constrained box KKT inequality
  (`theorem_smfe_necessary_kkt`), while `eq:smfe_control` holds when `θ*_t` is interior
  (`theorem_smfe_necessary_interior`). See `README.md#formalization-notes`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_19641

section IntegralAndPointwiseKKT

/-! ### 1. Integral Variational Inequality via Adjoint Integration by Parts -/

private lemma ac_stateDist_inner_diff_sum {f g₁ g₂ : ℝ → StateDist} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg₁ : AbsolutelyContinuousOnInterval g₁ a b)
    (hg₂ : AbsolutelyContinuousOnInterval g₂ a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ e : HealthState, f t e * (g₁ t e - g₂ t e)) a b := by
  have hcoord {h : ℝ → StateDist} (e : HealthState) (hh : AbsolutelyContinuousOnInterval h a b) :
      AbsolutelyContinuousOnInterval (fun t => h t e) a b :=
    (EuclideanSpace.proj (𝕜 := ℝ) e).lipschitzWith.comp_absolutelyContinuousOnInterval hh
  have heq : (fun t => ∑ e : HealthState, f t e * (g₁ t e - g₂ t e)) = fun t =>
      f t .S * (g₁ t .S - g₂ t .S) + f t .I * (g₁ t .I - g₂ t .I) +
        f t .R * (g₁ t .R - g₂ t .R) := by
    ext t; simp only [sum_healthState]
  rw [heq]
  exact (((hcoord .S hf).mul ((hcoord .S hg₁).sub (hcoord .S hg₂))).add
    ((hcoord .I hf).mul ((hcoord .I hg₁).sub (hcoord .I hg₂)))).add
    ((hcoord .R hf).mul ((hcoord .R hg₁).sub (hcoord .R hg₂)))

private lemma abs_stateDist_coord_le_one {p : StateDist} (hp : p ∈ simplexSet) (e : HealthState) :
    |p e| ≤ 1 := by
  have hm := simplexSet_mem_Icc hp e
  rw [abs_of_nonneg hm.1]; exact hm.2

/-- Interval integrability of the principal running cost along an admissible policy and simplex
state trajectory. -/
theorem intervalIntegrable_principalRunningCost {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) {p : ℝ → StateDist}
    (hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 prm.T)))
    (hp_mem : ∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet) :
    IntervalIntegrable (fun t =>
      principalRunningCost prm (p t) (θ.lS t) (θ.lI t) (θ.lR t) (θ.v t)) volume 0 prm.T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le prm.hT.le]
  have hpI : AEStronglyMeasurable (fun t => p t .I) (volume.restrict (Icc 0 prm.T)) := by
    change AEStronglyMeasurable (fun t => (EuclideanSpace.proj (𝕜 := ℝ) .I) (p t))
      (volume.restrict (Icc 0 prm.T))
    exact (EuclideanSpace.proj (𝕜 := ℝ) .I).continuous.comp_aestronglyMeasurable hp_meas
  have hmeas : AEStronglyMeasurable (fun t =>
      principalRunningCost prm (p t) (θ.lS t) (θ.lI t) (θ.lR t) (θ.v t))
      (volume.restrict (Icc 0 prm.T)) := by
    simp only [principalRunningCost_def]
    have mlS : AEStronglyMeasurable θ.lS (volume.restrict (Icc 0 prm.T)) :=
      hθ.1.aestronglyMeasurable.restrict
    have mlI : AEStronglyMeasurable θ.lI (volume.restrict (Icc 0 prm.T)) :=
      hθ.2.1.aestronglyMeasurable.restrict
    have mlR : AEStronglyMeasurable θ.lR (volume.restrict (Icc 0 prm.T)) :=
      hθ.2.2.1.aestronglyMeasurable.restrict
    have mv : AEStronglyMeasurable θ.v (volume.restrict (Icc 0 prm.T)) :=
      hθ.2.2.2.1.aestronglyMeasurable.restrict
    fun_prop
  let B := prm.Kp + prm.KS * (1 + prm.barLS) ^ 2 + prm.KI * (1 + prm.barLI) ^ 2 +
    prm.KR * (1 + prm.barLR) ^ 2 + prm.Kv * (prm.V + prm.barV) ^ 2
  refine MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top hmeas B ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hb := hθ.2.2.2.2 t ht
  have hpI_mem := simplexSet_mem_Icc (hp_mem t ht) .I
  have hnn := principalRunningCost_nonneg prm (p t) (θ.lS t) (θ.lI t) (θ.lR t) (θ.v t)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, principalRunningCost_def]
  have hp2 : (p t .I) ^ 2 ≤ 1 := by nlinarith [hpI_mem.1, hpI_mem.2]
  have hs2 : (θ.lS t - prm.barLS) ^ 2 ≤ (1 + prm.barLS) ^ 2 := by
    have h0 : |θ.lS t - prm.barLS| ≤ 1 + prm.barLS := (abs_sub _ _).trans (by
      rw [abs_of_nonneg hb.1.1, abs_of_pos prm.hbarLS]; linarith [hb.1.2])
    nlinarith [sq_abs (θ.lS t - prm.barLS), abs_nonneg (θ.lS t - prm.barLS), prm.hbarLS]
  have hi2 : (θ.lI t - prm.barLI) ^ 2 ≤ (1 + prm.barLI) ^ 2 := by
    have h0 : |θ.lI t - prm.barLI| ≤ 1 + prm.barLI := (abs_sub _ _).trans (by
      rw [abs_of_nonneg hb.2.1.1, abs_of_pos prm.hbarLI]; linarith [hb.2.1.2])
    nlinarith [sq_abs (θ.lI t - prm.barLI), abs_nonneg (θ.lI t - prm.barLI), prm.hbarLI]
  have hr2 : (θ.lR t - prm.barLR) ^ 2 ≤ (1 + prm.barLR) ^ 2 := by
    have h0 : |θ.lR t - prm.barLR| ≤ 1 + prm.barLR := (abs_sub _ _).trans (by
      rw [abs_of_nonneg hb.2.2.1.1, abs_of_pos prm.hbarLR]; linarith [hb.2.2.1.2])
    nlinarith [sq_abs (θ.lR t - prm.barLR), abs_nonneg (θ.lR t - prm.barLR), prm.hbarLR]
  have hv2 : (θ.v t - prm.barV) ^ 2 ≤ (prm.V + prm.barV) ^ 2 := by
    have h0 : |θ.v t - prm.barV| ≤ prm.V + prm.barV := (abs_sub _ _).trans (by
      rw [abs_of_nonneg hb.2.2.2.1, abs_of_pos prm.hbarV]; linarith [hb.2.2.2.2])
    nlinarith [sq_abs (θ.v t - prm.barV), abs_nonneg (θ.v t - prm.barV), prm.hbarV]
  dsimp only [B]
  nlinarith [prm.hKp, prm.hKS, prm.hKI, prm.hKR, prm.hKv]

private lemma principalTerminalCost_sub_le (prm : ModelParams) (x₁ x₂ : ℝ) :
    principalTerminalCost prm x₂ - principalTerminalCost prm x₁ ≤
      2 * prm.Kb * min 0 x₁ * (x₂ - x₁) + prm.Kb * (x₂ - x₁) ^ 2 := by
  rw [principalTerminalCost_def, principalTerminalCost_def]
  have hKb := prm.hKb.le
  have hsq : (min 0 x₂) ^ 2 - (min 0 x₁) ^ 2 ≤ 2 * min 0 x₁ * (x₂ - x₁) + (x₂ - x₁) ^ 2 := by
    rcases le_total x₁ 0 with h1 | h1 <;> rcases le_total x₂ 0 with h2 | h2
    · rw [min_eq_right h1, min_eq_right h2]
      linarith [show x₂ ^ 2 - x₁ ^ 2 = 2 * x₁ * (x₂ - x₁) + (x₂ - x₁) ^ 2 by ring]
    · rw [min_eq_right h1, min_eq_left h2]; nlinarith
    · rw [min_eq_left h1, min_eq_right h2]; nlinarith
    · rw [min_eq_left h1, min_eq_left h2]; nlinarith [sq_nonneg (x₂ - x₁)]
  have hmul := mul_le_mul_of_nonneg_left hsq hKb
  linarith

private lemma smfe_hamiltonian_gateaux_identity (prm : ModelParams)
    (θ₁ θ₂ : PrincipalPolicy) (p₁ p₂ u₁ u₂ φ ψ : StateDist) (χ t : ℝ)
    (hb₁ : θ₁.lS t ∈ Icc 0 1 ∧ θ₁.lI t ∈ Icc 0 1 ∧ θ₁.lR t ∈ Icc 0 1 ∧ θ₁.v t ∈ Icc 0 prm.V)
    (hb₂ : θ₂.lS t ∈ Icc 0 1 ∧ θ₂.lI t ∈ Icc 0 1 ∧ θ₂.lR t ∈ Icc 0 1 ∧ θ₂.v t ∈ Icc 0 prm.V)
    (hp₁ : p₁ ∈ simplexSet) (hp₂ : p₂ ∈ simplexSet)
    (hZp₁ : minorEquilP prm θ₁ t .I = p₁ .I) (hZp₂ : minorEquilP prm θ₂ t .I = p₂ .I)
    (hα₁ : minorEquilAlpha prm θ₁ t .S =
      minorAlphaHatS prm.beta (θ₁.lS t) (θ₁.lI t) (p₁ .I) (u₁ .S) (u₁ .I))
    (hα₂ : minorEquilAlpha prm θ₂ t .S =
      minorAlphaHatS prm.beta (θ₂.lS t) (θ₂.lI t) (p₂ .I) (u₂ .S) (u₂ .I))
    (ha₁ : minorAlphaHatS prm.beta (θ₁.lS t) (θ₁.lI t) (p₁ .I) (u₁ .S) (u₁ .I) ∈ Icc 0 1)
    (ha₂ : minorAlphaHatS prm.beta (θ₂.lS t) (θ₂.lI t) (p₂ .I) (u₂ .S) (u₂ .I) ∈ Icc 0 1) :
    principalRunningCost prm p₁ (θ₁.lS t) (θ₁.lI t) (θ₁.lR t) (θ₁.v t) -
      principalRunningCost prm p₂ (θ₂.lS t) (θ₂.lI t) (θ₂.lR t) (θ₂.v t) +
      χ * (budgetDrift prm θ₁ p₁ t - budgetDrift prm θ₂ p₂ t) +
      ∑ e : HealthState,
        (phiAdjointDrift prm p₂ u₂ φ ψ χ (θ₂.lS t) (θ₂.lI t) (θ₂.lR t) (θ₂.v t) e *
          (p₁ e - p₂ e) +
        φ e * (minorKfpRhs prm.beta prm.gamma prm.eta (θ₁.v t) (minorEquilZ prm θ₁ t)
            (minorEquilAlpha prm θ₁ t .S) p₁ e -
          minorKfpRhs prm.beta prm.gamma prm.eta (θ₂.v t) (minorEquilZ prm θ₂ t)
            (minorEquilAlpha prm θ₂ t .S) p₂ e)) +
      ∑ e : HealthState,
        (psiAdjointDrift prm p₂ u₂ φ ψ (θ₂.lS t) (θ₂.lI t) (θ₂.v t) e * (u₁ e - u₂ e) +
        ψ e * (minorHjbRhs prm θ₁ (minorEquilZ prm θ₁) t u₁ e -
          minorHjbRhs prm θ₂ (minorEquilZ prm θ₂) t u₂ e)) =
    principalHamiltonian prm p₁ u₁ φ ψ χ (θ₁.lS t) (θ₁.lI t) (θ₁.lR t) (θ₁.v t) -
      principalHamiltonian prm p₂ u₂ φ ψ χ (θ₂.lS t) (θ₂.lI t) (θ₂.lR t) (θ₂.v t) +
      (∑ e : HealthState, phiAdjointDrift prm p₂ u₂ φ ψ χ
          (θ₂.lS t) (θ₂.lI t) (θ₂.lR t) (θ₂.v t) e * (p₁ e - p₂ e)) +
      (∑ e : HealthState, psiAdjointDrift prm p₂ u₂ φ ψ
          (θ₂.lS t) (θ₂.lI t) (θ₂.v t) e * (u₁ e - u₂ e)) := by
  have hZ₁_prod : θ₁.lI t * p₁ .I ∈ Icc 0 1 :=
    ⟨mul_nonneg hb₁.2.1.1 (simplexSet_mem_Icc hp₁ .I).1, by
      nlinarith [hb₁.2.1.1, hb₁.2.1.2, (simplexSet_mem_Icc hp₁ .I).1,
        (simplexSet_mem_Icc hp₁ .I).2]⟩
  have hZ₂_prod : θ₂.lI t * p₂ .I ∈ Icc 0 1 :=
    ⟨mul_nonneg hb₂.2.1.1 (simplexSet_mem_Icc hp₂ .I).1, by
      nlinarith [hb₂.2.1.1, hb₂.2.1.2, (simplexSet_mem_Icc hp₂ .I).1,
        (simplexSet_mem_Icc hp₂ .I).2]⟩
  have ha₁' := ha₁; have ha₂' := ha₂
  simp only [minorAlphaHatS_def] at ha₁' ha₂'
  simp only [principalHamiltonian_def, sum_healthState, budgetDrift_def,
    minorKfpRhs_apply_S, minorKfpRhs_apply_I, minorKfpRhs_apply_R,
    kfpDriftVec_apply_S, kfpDriftVec_apply_I, kfpDriftVec_apply_R,
    minorHjbRhs_apply_S, minorHjbRhs_apply_I, minorHjbRhs_apply_R,
    hjbDriftVec_apply_S, hjbDriftVec_apply_I, hjbDriftVec_apply_R,
    minorBestRespS_apply, hα₁, hα₂, minorEquilZ_def, hZp₁, hZp₂,
    clamp01_eq_self hZ₁_prod, clamp01_eq_self hZ₂_prod,
    clamp01_eq_self hb₁.1, clampBox_eq_self prm.hV.le hb₁.2.2.2,
    clamp01_eq_self hb₂.1, clampBox_eq_self prm.hV.le hb₂.2.2.2,
    minorAlphaHatS_def, one_mul,
    clamp01_eq_self ha₁', clamp01_eq_self ha₂']
  ring

private lemma hasDerivAt_stateDist_inner_diff {a b c : ℝ → StateDist} {a' b' c' : StateDist}
    {t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => ∑ e : HealthState, a s e * (b s e - c s e))
      (∑ e : HealthState, (a' e * (b t e - c t e) + a t e * (b' e - c' e))) t :=
  HasDerivAt.fun_sum fun e _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) e).hasFDerivAt.comp_hasDerivAt t ha).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) e).hasFDerivAt.comp_hasDerivAt t hb).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) e).hasFDerivAt.comp_hasDerivAt t hc))

private lemma smfe_integral_variational_step {prm : ModelParams}
    (hshort : IsShortMinorHorizon prm) (hAdj : IsShortAdjointHorizon prm)
    {θStar : PrincipalPolicy} (hStar : IsSMFE prm θStar (minorEquilP prm))
    {θ : PrincipalPolicy} (hθ : IsAdmissiblePolicy prm θ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hUnclamp : ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ → ∀ s ∈ Icc 0 prm.T,
      minorAlphaHatS prm.beta ((convexBlendPolicy θStar θ ε).lS s)
        ((convexBlendPolicy θStar θ ε).lI s)
        (minorEquilP prm (convexBlendPolicy θStar θ ε) s .I)
        (minorEquilU prm (convexBlendPolicy θStar θ ε) s .S)
        (minorEquilU prm (convexBlendPolicy θStar θ ε) s .I) ∈ Icc 0 1)
    {C_H : ℝ}
    (hTaylor : ∀ p₀ p₁ u₀ u₁ phi psi : StateDist, ∀ chi lS₀ lS₁ lI₀ lI₁ lR₀ lR₁ v₀ v₁ M : ℝ,
      0 ≤ M → p₀ ∈ simplexSet → p₁ ∈ simplexSet →
      (∀ e, u₀ e ∈ Icc 0 (barU prm)) → (∀ e, u₁ e ∈ Icc 0 (barU prm)) →
      ‖phi‖ ≤ barPhi prm → ‖psi‖ ≤ barPsi prm → |chi| ≤ barChi prm →
      lS₀ ∈ Icc 0 1 → lS₁ ∈ Icc 0 1 → lI₀ ∈ Icc 0 1 → lI₁ ∈ Icc 0 1 →
      lR₀ ∈ Icc 0 1 → lR₁ ∈ Icc 0 1 → v₀ ∈ Icc 0 prm.V → v₁ ∈ Icc 0 prm.V →
      ‖p₁ - p₀‖ + ‖u₁ - u₀‖ + |lS₁ - lS₀| + |lI₁ - lI₀| + |lR₁ - lR₀| + |v₁ - v₀| ≤ M →
      |principalHamiltonian prm p₁ u₁ phi psi chi lS₁ lI₁ lR₁ v₁ -
        principalHamiltonian prm p₀ u₀ phi psi chi lS₀ lI₀ lR₀ v₀ +
        ∑ e : HealthState, phiAdjointDrift prm p₀ u₀ phi psi chi lS₀ lI₀ lR₀ v₀ e *
          (p₁ e - p₀ e) +
        ∑ e : HealthState, psiAdjointDrift prm p₀ u₀ phi psi lS₀ lI₀ v₀ e *
          (u₁ e - u₀ e) -
        ⟪hamiltonianCtrlGrad prm p₀ u₀ phi psi chi lS₀ lI₀ lR₀ v₀,
          WithLp.toLp 2 ![lS₁ - lS₀, lI₁ - lI₀, lR₁ - lR₀, v₁ - v₀]⟫_ℝ| ≤
        C_H * M ^ 2)
    (hgDot_int : IntervalIntegrable (fun t =>
      ⟪hamiltonianCtrlGrad prm (minorEquilP prm θStar t) (minorEquilU prm θStar t)
          (smfePhi prm θStar (minorEquilP prm θStar) (minorEquilU prm θStar)
            (budgetAdjoint prm θStar (minorEquilP prm θStar)) t)
          (smfePsi prm θStar (minorEquilP prm θStar) (minorEquilU prm θStar)
            (budgetAdjoint prm θStar (minorEquilP prm θStar)) t)
          (budgetAdjoint prm θStar (minorEquilP prm θStar))
          (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
        policyDiffVec θStar θ t⟫_ℝ) volume 0 prm.T)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ min ε₀ 1) :
    0 ≤ ε * (∫ t in (0 : ℝ)..prm.T,
      ⟪hamiltonianCtrlGrad prm (minorEquilP prm θStar t) (minorEquilU prm θStar t)
          (smfePhi prm θStar (minorEquilP prm θStar) (minorEquilU prm θStar)
            (budgetAdjoint prm θStar (minorEquilP prm θStar)) t)
          (smfePsi prm θStar (minorEquilP prm θStar) (minorEquilU prm θStar)
            (budgetAdjoint prm θStar (minorEquilP prm θStar)) t)
          (budgetAdjoint prm θStar (minorEquilP prm θStar))
          (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
        policyDiffVec θStar θ t⟫_ℝ) +
      (prm.T * (C_H * ((minorLipPConst prm + minorLipUConst prm + 4) * max (1 : ℝ) prm.V) ^ 2) +
        prm.Kb * (prm.T *
          ((prm.mS + prm.mI + prm.mR + prm.mv * prm.V) *
              (minorLipPConst prm * max (1 : ℝ) prm.V) +
            (prm.mS + prm.mI + prm.mR + prm.mv) * max (1 : ℝ) prm.V)) ^ 2) * ε ^ 2 := by
  let pStar := minorEquilP prm θStar
  let uStar := minorEquilU prm θStar
  let χ := budgetAdjoint prm θStar pStar
  let φ := smfePhi prm θStar pStar uStar χ
  let ψ := smfePsi prm θStar pStar uStar χ
  have hInStar := isAdjointInput_minorEquil hStar.1
  have hpStar_mem : ∀ t ∈ Icc 0 prm.T, pStar t ∈ simplexSet :=
    fun _ ht => minorEquilP_mem_simplex prm θStar ht
  have huStar_mem : ∀ t ∈ Icc 0 prm.T, ∀ e, uStar t e ∈ Icc 0 (barU prm) :=
    fun _ ht e => minorEquilU_mem_barU hStar.1 ht e
  have hφ_b : ∀ t ∈ Icc 0 prm.T, ‖φ t‖ ≤ barPhi prm :=
    fun _ ht => norm_smfePhi_minorEquil_le hStar.1 hAdj ht
  have hψ_b : ∀ t ∈ Icc 0 prm.T, ‖ψ t‖ ≤ barPsi prm :=
    fun _ ht => norm_smfePsi_minorEquil_le hStar.1 hAdj ht
  have hχ_b : |χ| ≤ barChi prm := abs_budgetAdjoint_minorEquil_le hStar.1
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 prm.T :=
    absolutelyContinuousOnInterval_smfePhi hInStar χ
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 prm.T :=
    absolutelyContinuousOnInterval_smfePsi hInStar hAdj χ
  have hφ_deriv := ae_hasDerivAt_smfePhi_of_admissible hInStar hStar.1 hpStar_mem huStar_mem χ
  have hψ_deriv := ae_hasDerivAt_smfePsi_of_admissible hInStar hAdj hStar.1 hpStar_mem huStar_mem χ
  have hmfStar := isMFNE_minorEquil hshort hStar.1
  have hZmStar := measurable_indicator_minorEquilZ hStar.1
  have hZbStar : ∀ s ∈ Icc 0 prm.T, minorEquilZ prm θStar s ∈ Icc 0 1 :=
    fun _ hs => minorEquilZ_mem_Icc hStar.1 hs
  have haStar := isLocallyIntegrableGenerator_clampedMinorGenerator prm θStar
    (minorEquilZ prm θStar) (minorEquilAlpha prm θStar)
    (hStar.1.2.2.2.1.indicator measurableSet_Icc) hZmStar
    (((measurable_minorControl_iff (minorEquilAlpha prm θStar)).mp hmfStar.1.1.1 .S).indicator
      measurableSet_Icc)
  have huStar_ac : AbsolutelyContinuousOnInterval uStar 0 prm.T :=
    absolutelyContinuousOnInterval_minorHjbSol (hStar.1.1.indicator measurableSet_Icc)
      (hStar.1.2.2.2.1.indicator measurableSet_Icc) hZmStar
  have huStar_deriv := ae_hasDerivAt_minorHjbSol (hStar.1.1.indicator measurableSet_Icc)
    (hStar.1.2.2.2.1.indicator measurableSet_Icc) hZmStar
  let pFlowStar := minorStateFlow prm θStar (minorEquilZ prm θStar) (minorEquilAlpha prm θStar)
  have hpFlowStar_ac : AbsolutelyContinuousOnInterval pFlowStar 0 prm.T :=
    Matrix.absolutelyContinuousOnInterval_markovFlow haStar prm.pi0 prm.hT.le
  have hpFlowStar_deriv := ae_hasDerivAt_minorStateFlow hStar.1 hZmStar hZbStar hmfStar.1.1
  let D := max (1 : ℝ) prm.V
  let K_M : ℝ := (minorLipPConst prm + minorLipUConst prm + 4) * D
  let C_rem : ℝ := C_H * K_M ^ 2
  have hKM0 : 0 ≤ K_M := by
    have h1 := minorLipPConst_nonneg hshort; have h2 := minorLipUConst_nonneg hshort
    dsimp only [K_M]; positivity
  let C_B : ℝ := prm.T *
    ((prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * (minorLipPConst prm * D) +
      (prm.mS + prm.mI + prm.mR + prm.mv) * D)
  let C_tot : ℝ := prm.T * C_rem + prm.Kb * C_B ^ 2
  let gDot : ℝ → ℝ := fun t =>
    ⟪hamiltonianCtrlGrad prm (pStar t) (uStar t) (φ t) (ψ t) χ
        (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
      policyDiffVec θStar θ t⟫_ℝ
  have hε0 : 0 ≤ ε := hε_pos.le
  have hε0' : ε ≤ ε₀ := hε_le.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hε_le.trans (min_le_right _ _)
  let θε := convexBlendPolicy θStar θ ε
  have hθε := isAdmissiblePolicy_convexBlendPolicy hStar.1 hθ hε0 hε1
  let pε := minorEquilP prm θε
  let uε := minorEquilU prm θε
  have hpε_mem : ∀ t ∈ Icc 0 prm.T, pε t ∈ simplexSet :=
    fun _ ht => minorEquilP_mem_simplex prm θε ht
  have huε_mem : ∀ t ∈ Icc 0 prm.T, ∀ e, uε t e ∈ Icc 0 (barU prm) :=
    fun _ ht e => minorEquilU_mem_barU hθε ht e
  have hmfε := isMFNE_minorEquil hshort hθε
  have hZmε := measurable_indicator_minorEquilZ hθε
  have hZbε : ∀ s ∈ Icc 0 prm.T, minorEquilZ prm θε s ∈ Icc 0 1 :=
    fun _ hs => minorEquilZ_mem_Icc hθε hs
  have haε := isLocallyIntegrableGenerator_clampedMinorGenerator prm θε
    (minorEquilZ prm θε) (minorEquilAlpha prm θε)
    (hθε.2.2.2.1.indicator measurableSet_Icc) hZmε
    (((measurable_minorControl_iff (minorEquilAlpha prm θε)).mp hmfε.1.1.1 .S).indicator
      measurableSet_Icc)
  have huε_ac : AbsolutelyContinuousOnInterval uε 0 prm.T :=
    absolutelyContinuousOnInterval_minorHjbSol (hθε.1.indicator measurableSet_Icc)
      (hθε.2.2.2.1.indicator measurableSet_Icc) hZmε
  have huε_deriv := ae_hasDerivAt_minorHjbSol (hθε.1.indicator measurableSet_Icc)
    (hθε.2.2.2.1.indicator measurableSet_Icc) hZmε
  let pFlowε := minorStateFlow prm θε (minorEquilZ prm θε) (minorEquilAlpha prm θε)
  have hpFlowε_ac : AbsolutelyContinuousOnInterval pFlowε 0 prm.T :=
    Matrix.absolutelyContinuousOnInterval_markovFlow haε prm.pi0 prm.hT.le
  have hpFlowε_deriv := ae_hasDerivAt_minorStateFlow hθε hZmε hZbε hmfε.1.1
  let Φ : ℝ → ℝ := fun t => ∑ e : HealthState, φ t e * (pFlowε t e - pFlowStar t e)
  let Ψfn : ℝ → ℝ := fun t => ∑ e : HealthState, ψ t e * (uε t e - uStar t e)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 prm.T :=
    ac_stateDist_inner_diff_sum hφ_ac hpFlowε_ac hpFlowStar_ac
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψfn 0 prm.T :=
    ac_stateDist_inner_diff_sum hψ_ac huε_ac huStar_ac
  have hΦ_0 : Φ 0 = 0 := by
    simp only [Φ, pFlowε, pFlowStar, minorStateFlow_zero, sub_self, mul_zero,
      Finset.sum_const_zero]
  have hΦ_T : Φ prm.T = 0 := by
    dsimp only [Φ, φ]
    rw [smfePhi_terminal hInStar χ]
    simp
  have hΨ_0 : Ψfn 0 = 0 := by
    dsimp only [Ψfn, ψ]
    rw [smfePsi_initial hInStar hAdj χ]
    simp
  have hΨ_T : Ψfn prm.T = 0 := by
    simp only [Ψfn, uε, uStar, minorEquilU_terminal, sub_self, mul_zero,
      Finset.sum_const_zero]
  have hΦ_int := hΦ_ac.integral_deriv_eq_sub
  rw [hΦ_T, hΦ_0, sub_zero] at hΦ_int
  have hΨ_int := hΨ_ac.integral_deriv_eq_sub
  rw [hΨ_T, hΨ_0, sub_zero] at hΨ_int
  have hCost_ge : 0 ≤ principalCost prm θε pε - principalCost prm θStar pStar :=
    sub_nonneg.mpr (hStar.2 θε hθε)
  rw [principalCost_def, principalCost_def] at hCost_ge
  have hTerm_le := principalTerminalCost_sub_le prm
    (budgetTraj prm θStar pStar prm.T) (budgetTraj prm θε pε prm.T)
  have hχ_eq : χ = 2 * prm.Kb * min 0 (budgetTraj prm θStar pStar prm.T) := rfl
  rw [← hχ_eq] at hTerm_le
  obtain ⟨hp_b0, _⟩ := minorEquil_convexBlend_sub_le hshort hStar.1 hθ hε0 hε1
  have hdθ_b : ∀ s ∈ Icc 0 prm.T,
      |θε.lS s - θStar.lS s| ≤ ε * D ∧ |θε.lI s - θStar.lI s| ≤ ε * D ∧
      |θε.lR s - θStar.lR s| ≤ ε * D ∧ |θε.v s - θStar.v s| ≤ ε * D := by
    intro s hs
    have hbS := hStar.1.2.2.2.2 s hs
    have hbθ := hθ.2.2.2.2 s hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact abs_coord_sub_blend_le hε0 (abs_le.mpr ⟨by
        linarith [hbθ.1.1, hbS.1.2, le_max_left (1 : ℝ) prm.V], by
        linarith [hbθ.1.2, hbS.1.1, le_max_left (1 : ℝ) prm.V]⟩ : |θ.lS s - θStar.lS s| ≤ D)
    · exact abs_coord_sub_blend_le hε0 (abs_le.mpr ⟨by
        linarith [hbθ.2.1.1, hbS.2.1.2, le_max_left (1 : ℝ) prm.V], by
        linarith [hbθ.2.1.2, hbS.2.1.1, le_max_left (1 : ℝ) prm.V]⟩ : |θ.lI s - θStar.lI s| ≤ D)
    · exact abs_coord_sub_blend_le hε0 (abs_le.mpr ⟨by
        linarith [hbθ.2.2.1.1, hbS.2.2.1.2, le_max_left (1 : ℝ) prm.V], by
        linarith [hbθ.2.2.1.2, hbS.2.2.1.1, le_max_left (1 : ℝ) prm.V]⟩ : |θ.lR s - θStar.lR s| ≤ D)
    · exact abs_coord_sub_blend_le hε0 (abs_le.mpr ⟨by
        linarith [hbθ.2.2.2.1, hbS.2.2.2.2, le_max_right (1 : ℝ) prm.V], by
        linarith [hbθ.2.2.2.2, hbS.2.2.2.1, le_max_right (1 : ℝ) prm.V]⟩ : |θ.v s - θStar.v s| ≤ D)
  have hb_sub := abs_budgetTraj_sub_le ⟨prm.hT.le, le_rfl⟩ hθε hStar.1
    (continuousOn_minorEquilP prm θε) (continuousOn_minorEquilP prm θStar)
    hpε_mem hpStar_mem (fun s hs => hp_b0 s hs) hdθ_b
  have hb_sub' : |budgetTraj prm θε pε prm.T - budgetTraj prm θStar pStar prm.T| ≤ ε * C_B :=
    hb_sub.trans_eq (by dsimp only [C_B]; ring)
  have hCB0 : 0 ≤ C_B := by
    have h0 := (abs_nonneg _).trans hb_sub'
    exact nonneg_of_mul_nonneg_right h0 hε_pos
  have hb_sq : (budgetTraj prm θε pε prm.T - budgetTraj prm θStar pStar prm.T) ^ 2 ≤
      (ε * C_B) ^ 2 := by
    nlinarith [sq_abs (budgetTraj prm θε pε prm.T - budgetTraj prm θStar pStar prm.T),
      abs_nonneg (budgetTraj prm θε pε prm.T - budgetTraj prm θStar pStar prm.T),
      mul_nonneg hε0 hCB0]
  have hRun_int_ε := intervalIntegrable_principalRunningCost hθε
    ((continuousOn_minorEquilP prm θε).aestronglyMeasurable measurableSet_Icc) hpε_mem
  have hRun_int_S := intervalIntegrable_principalRunningCost hStar.1
    ((continuousOn_minorEquilP prm θStar).aestronglyMeasurable measurableSet_Icc) hpStar_mem
  have hBud_int_ε := intervalIntegrable_budgetDrift hθε
    ((continuousOn_minorEquilP prm θε).aestronglyMeasurable measurableSet_Icc) hpε_mem
  have hBud_int_S := intervalIntegrable_budgetDrift hStar.1
    ((continuousOn_minorEquilP prm θStar).aestronglyMeasurable measurableSet_Icc) hpStar_mem
  have hBud_diff : χ * (budgetTraj prm θε pε prm.T - budgetTraj prm θStar pStar prm.T) =
      ∫ t in (0 : ℝ)..prm.T, χ * (budgetDrift prm θε (pε t) t -
        budgetDrift prm θStar (pStar t) t) := by
    rw [budgetTraj_def, budgetTraj_def, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hBud_int_ε hBud_int_S,
      ← intervalIntegral.integral_const_mul]
  have hLHS_int : IntervalIntegrable (fun t =>
      principalRunningCost prm (pε t) (θε.lS t) (θε.lI t) (θε.lR t) (θε.v t) -
        principalRunningCost prm (pStar t) (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t) +
        χ * (budgetDrift prm θε (pε t) t - budgetDrift prm θStar (pStar t) t) +
        deriv Φ t + deriv Ψfn t) volume 0 prm.T :=
    (((hRun_int_ε.sub hRun_int_S).add ((hBud_int_ε.sub hBud_int_S).const_mul χ)).add
      hΦ_ac.intervalIntegrable_deriv).add hΨ_ac.intervalIntegrable_deriv
  have hTotal_ge : -(prm.Kb * C_B ^ 2 * ε ^ 2) ≤ ∫ t in (0 : ℝ)..prm.T,
      (principalRunningCost prm (pε t) (θε.lS t) (θε.lI t) (θε.lR t) (θε.v t) -
        principalRunningCost prm (pStar t) (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t) +
        χ * (budgetDrift prm θε (pε t) t - budgetDrift prm θStar (pStar t) t) +
        deriv Φ t + deriv Ψfn t) := by
    have hCost_split : -(prm.Kb * C_B ^ 2 * ε ^ 2) ≤
        ((∫ t in (0 : ℝ)..prm.T,
            principalRunningCost prm (pε t) (θε.lS t) (θε.lI t) (θε.lR t) (θε.v t)) -
          ∫ t in (0 : ℝ)..prm.T,
            principalRunningCost prm (pStar t) (θStar.lS t) (θStar.lI t) (θStar.lR t)
              (θStar.v t)) +
        χ * (budgetTraj prm θε pε prm.T - budgetTraj prm θStar pStar prm.T) := by
      have h1 :
          (∫ t in (0 : ℝ)..prm.T,
              principalRunningCost prm (pε t) (θε.lS t) (θε.lI t) (θε.lR t) (θε.v t)) +
            principalTerminalCost prm (budgetTraj prm θε pε prm.T) -
            ((∫ t in (0 : ℝ)..prm.T,
              principalRunningCost prm (pStar t) (θStar.lS t) (θStar.lI t) (θStar.lR t)
                (θStar.v t)) +
            principalTerminalCost prm (budgetTraj prm θStar pStar prm.T)) =
          ((∫ t in (0 : ℝ)..prm.T,
              principalRunningCost prm (pε t) (θε.lS t) (θε.lI t) (θε.lR t) (θε.v t)) -
            ∫ t in (0 : ℝ)..prm.T,
              principalRunningCost prm (pStar t) (θStar.lS t) (θStar.lI t) (θStar.lR t)
                (θStar.v t)) +
          (principalTerminalCost prm (budgetTraj prm θε pε prm.T) -
            principalTerminalCost prm (budgetTraj prm θStar pStar prm.T)) := by ring
      rw [h1] at hCost_ge
      have hTerm' :
          principalTerminalCost prm (budgetTraj prm θε pε prm.T) -
            principalTerminalCost prm (budgetTraj prm θStar pStar prm.T) ≤
          χ * (budgetTraj prm θε pε prm.T - budgetTraj prm θStar pStar prm.T) +
            prm.Kb * C_B ^ 2 * ε ^ 2 := by
        have hKb_sq := mul_le_mul_of_nonneg_left hb_sq prm.hKb.le
        linarith [hTerm_le, show prm.Kb * (ε * C_B) ^ 2 = prm.Kb * C_B ^ 2 * ε ^ 2 by ring]
      linarith [hCost_ge, hTerm']
    rw [intervalIntegral.integral_add
        (((hRun_int_ε.sub hRun_int_S).add ((hBud_int_ε.sub hBud_int_S).const_mul χ)).add
          hΦ_ac.intervalIntegrable_deriv) hΨ_ac.intervalIntegrable_deriv,
      intervalIntegral.integral_add
        ((hRun_int_ε.sub hRun_int_S).add ((hBud_int_ε.sub hBud_int_S).const_mul χ))
        hΦ_ac.intervalIntegrable_deriv,
      intervalIntegral.integral_add (hRun_int_ε.sub hRun_int_S)
        ((hBud_int_ε.sub hBud_int_S).const_mul χ),
      intervalIntegral.integral_sub hRun_int_ε hRun_int_S,
      ← hBud_diff, hΦ_int, hΨ_int, add_zero, add_zero]
    exact hCost_split
  have hae_H : ∀ᵐ t ∂volume.restrict (Icc 0 prm.T),
      (principalRunningCost prm (pε t) (θε.lS t) (θε.lI t) (θε.lR t) (θε.v t) -
          principalRunningCost prm (pStar t) (θStar.lS t) (θStar.lI t) (θStar.lR t)
            (θStar.v t) +
          χ * (budgetDrift prm θε (pε t) t - budgetDrift prm θStar (pStar t) t) +
          deriv Φ t + deriv Ψfn t) ≤
        ε * gDot t + C_rem * ε ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hφ_deriv, hψ_deriv,
      hpFlowε_deriv, hpFlowStar_deriv, huε_deriv, huStar_deriv] with
      t ht hdφ hdψ hdpε hdpS hduε hduS
    have hdΦ : deriv Φ t = ∑ e : HealthState,
        (phiAdjointDrift prm (pStar t) (uStar t) (φ t) (ψ t) χ
            (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t) e *
          (pFlowε t e - pFlowStar t e) +
        φ t e * (minorKfpRhs prm.beta prm.gamma prm.eta (θε.v t) (minorEquilZ prm θε t)
            (minorEquilAlpha prm θε t .S) (pFlowε t) e -
          minorKfpRhs prm.beta prm.gamma prm.eta (θStar.v t) (minorEquilZ prm θStar t)
            (minorEquilAlpha prm θStar t .S) (pFlowStar t) e)) :=
      (hasDerivAt_stateDist_inner_diff hdφ hdpε hdpS).deriv
    have hdΨ : deriv Ψfn t = ∑ e : HealthState,
        (psiAdjointDrift prm (pStar t) (uStar t) (φ t) (ψ t)
            (θStar.lS t) (θStar.lI t) (θStar.v t) e * (uε t e - uStar t e) +
        ψ t e * (minorHjbRhs prm θε (minorEquilZ prm θε) t (uε t) e -
          minorHjbRhs prm θStar (minorEquilZ prm θStar) t (uStar t) e)) :=
      (hasDerivAt_stateDist_inner_diff hdψ hduε hduS).deriv
    rw [hdΦ, hdΨ]
    dsimp only [pFlowε, pFlowStar]
    rw [hmfε.2.1 ht, hmfStar.2.1 ht]
    have haε_mem := hUnclamp hε0 hε0' t ht
    have haS_mem := hUnclamp le_rfl hε₀.le t ht
    have haS_eq : convexBlendPolicy θStar θ 0 = θStar := by
      ext <;> simp
    simp only [haS_eq] at haS_mem
    have hbStar := hStar.1.2.2.2.2 t ht
    have hbθ := hθ.2.2.2.2 t ht
    have hbθε : θε.lS t ∈ Icc 0 1 ∧ θε.lI t ∈ Icc 0 1 ∧ θε.lR t ∈ Icc 0 1 ∧
        θε.v t ∈ Icc 0 prm.V := hθε.2.2.2.2 t ht
    have hZε_prod : θε.lI t * (minorEquilP prm θε t .I) ∈ Icc 0 1 :=
      ⟨mul_nonneg hbθε.2.1.1 (simplexSet_mem_Icc (hpε_mem t ht) .I).1,
        (mul_le_mul hbθε.2.1.2 (simplexSet_mem_Icc (hpε_mem t ht) .I).2
          (simplexSet_mem_Icc (hpε_mem t ht) .I).1 zero_le_one).trans_eq (one_mul 1)⟩
    have hZS_prod : θStar.lI t * (minorEquilP prm θStar t .I) ∈ Icc 0 1 :=
      ⟨mul_nonneg hbStar.2.1.1 (simplexSet_mem_Icc (hpStar_mem t ht) .I).1,
        (mul_le_mul hbStar.2.1.2 (simplexSet_mem_Icc (hpStar_mem t ht) .I).2
          (simplexSet_mem_Icc (hpStar_mem t ht) .I).1 zero_le_one).trans_eq (one_mul 1)⟩
    have hαε_eq : minorEquilAlpha prm θε t .S = minorAlphaHatS prm.beta (θε.lS t) (θε.lI t)
        (pε t .I) (uε t .S) (uε t .I) := by
      change (Icc 0 prm.T).indicator
        (minorBestRespControl prm θε (minorEquilZ prm θε) uε) t .S = _
      simp only [Set.indicator_of_mem ht, minorBestRespControl_apply_S, minorBestRespS_apply,
        clamp01_eq_self hbθε.1, minorEquilZ_def, clamp01_eq_self hZε_prod,
        minorAlphaHatS_def, one_mul]
      simp only [minorAlphaHatS_def] at haε_mem
      exact clamp01_eq_self haε_mem
    have hαS_eq : minorEquilAlpha prm θStar t .S = minorAlphaHatS prm.beta
        (θStar.lS t) (θStar.lI t) (pStar t .I) (uStar t .S) (uStar t .I) := by
      change (Icc 0 prm.T).indicator
        (minorBestRespControl prm θStar (minorEquilZ prm θStar) uStar) t .S = _
      simp only [Set.indicator_of_mem ht, minorBestRespControl_apply_S, minorBestRespS_apply,
        clamp01_eq_self hbStar.1, minorEquilZ_def, clamp01_eq_self hZS_prod,
        minorAlphaHatS_def, one_mul]
      simp only [minorAlphaHatS_def] at haS_mem
      exact clamp01_eq_self haS_mem
    rw [smfe_hamiltonian_gateaux_identity prm θε θStar (pε t) (pStar t) (uε t) (uStar t)
      (φ t) (ψ t) χ t hbθε hbStar (hpε_mem t ht) (hpStar_mem t ht) rfl rfl
      hαε_eq hαS_eq haε_mem haS_mem]
    obtain ⟨hp_b, hu_b⟩ := minorEquil_convexBlend_sub_le hshort hStar.1 hθ hε0 hε1
    have hM_le : ‖pε t - pStar t‖ + ‖uε t - uStar t‖ + |θε.lS t - θStar.lS t| +
        |θε.lI t - θStar.lI t| + |θε.lR t - θStar.lR t| + |θε.v t - θStar.v t| ≤ ε * K_M := by
      have hlS := abs_coord_sub_blend_le hε0 (abs_le.mpr ⟨by
        linarith [hbθ.1.1, hbStar.1.2, le_max_left (1 : ℝ) prm.V], by
        linarith [hbθ.1.2, hbStar.1.1, le_max_left (1 : ℝ) prm.V]⟩ :
          |θ.lS t - θStar.lS t| ≤ D)
      have hlI := abs_coord_sub_blend_le hε0 (abs_le.mpr ⟨by
        linarith [hbθ.2.1.1, hbStar.2.1.2, le_max_left (1 : ℝ) prm.V], by
        linarith [hbθ.2.1.2, hbStar.2.1.1, le_max_left (1 : ℝ) prm.V]⟩ :
          |θ.lI t - θStar.lI t| ≤ D)
      have hlR := abs_coord_sub_blend_le hε0 (abs_le.mpr ⟨by
        linarith [hbθ.2.2.1.1, hbStar.2.2.1.2, le_max_left (1 : ℝ) prm.V], by
        linarith [hbθ.2.2.1.2, hbStar.2.2.1.1, le_max_left (1 : ℝ) prm.V]⟩ :
          |θ.lR t - θStar.lR t| ≤ D)
      have hv := abs_coord_sub_blend_le hε0 (abs_le.mpr ⟨by
        linarith [hbθ.2.2.2.1, hbStar.2.2.2.2, le_max_right (1 : ℝ) prm.V], by
        linarith [hbθ.2.2.2.2, hbStar.2.2.2.1, le_max_right (1 : ℝ) prm.V]⟩ :
          |θ.v t - θStar.v t| ≤ D)
      have hp_le := hp_b t ht; have hu_le := hu_b t ht
      simp only [pε, uε, θε, convexBlendPolicy_lS, convexBlendPolicy_lI,
        convexBlendPolicy_lR, convexBlendPolicy_v]
      dsimp only [K_M]; linarith
    have hTay := hTaylor (pStar t) (pε t) (uStar t) (uε t) (φ t) (ψ t) χ
      (θStar.lS t) (θε.lS t) (θStar.lI t) (θε.lI t) (θStar.lR t) (θε.lR t)
      (θStar.v t) (θε.v t) (ε * K_M) (mul_nonneg hε0 hKM0)
      (hpStar_mem t ht) (hpε_mem t ht) (huStar_mem t ht) (huε_mem t ht)
      (hφ_b t ht) (hψ_b t ht) hχ_b
      hbStar.1 hbθε.1 hbStar.2.1 hbθε.2.1 hbStar.2.2.1 hbθε.2.2.1 hbStar.2.2.2 hbθε.2.2.2
      hM_le
    have hDot_eq :
        ⟪hamiltonianCtrlGrad prm (pStar t) (uStar t) (φ t) (ψ t) χ
            (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
          WithLp.toLp 2 ![θε.lS t - θStar.lS t, θε.lI t - θStar.lI t,
            θε.lR t - θStar.lR t, θε.v t - θStar.v t]⟫_ℝ = ε * gDot t := by
      simp only [gDot, inner_hamiltonianCtrlGrad, policyDiffVec_zero, policyDiffVec_one,
        policyDiffVec_two, policyDiffVec_three, θε, convexBlendPolicy_lS,
        convexBlendPolicy_lI, convexBlendPolicy_lR, convexBlendPolicy_v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hDot_eq] at hTay
    have hhi := (abs_le.mp hTay).2
    have hCeq : C_H * (ε * K_M) ^ 2 = C_rem * ε ^ 2 := by dsimp only [C_rem]; ring
    linarith
  have hInt_mono := intervalIntegral.integral_mono_ae_restrict prm.hT.le hLHS_int
    ((hgDot_int.const_mul ε).add intervalIntegrable_const) hae_H
  have hRHS_eq : (∫ t in (0 : ℝ)..prm.T, (ε * gDot t + C_rem * ε ^ 2)) =
      ε * (∫ t in (0 : ℝ)..prm.T, gDot t) + (C_rem * ε ^ 2) * prm.T := by
    rw [intervalIntegral.integral_add (hgDot_int.const_mul ε) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    dsimp only [gDot]; ring
  rw [hRHS_eq] at hInt_mono
  linarith [hTotal_ge, hInt_mono,
    show (C_rem * ε ^ 2) * prm.T + prm.Kb * C_B ^ 2 * ε ^ 2 = C_tot * ε ^ 2 by
      dsimp only [C_tot]; ring]

/-- First-order Gateaux / adjoint-duality variational inequality for an SMFE policy `θ*` under
`IsShortMinorHorizon`, `IsShortAdjointHorizon`, and `IsInteriorMinorResp`: for every admissible
policy `θ`, `0 ≤ ∫_0^T ⟨∇_{(λ, v)} H(t), θ_t - θ*_t⟩ dt`. -/
theorem smfe_integral_variational_ineq {prm : ModelParams}
    (hshort : IsShortMinorHorizon prm) (hAdj : IsShortAdjointHorizon prm)
    {θStar : PrincipalPolicy} (hStar : IsSMFE prm θStar (minorEquilP prm))
    (hInt : IsInteriorMinorResp prm θStar) :
    ∀ θ, IsAdmissiblePolicy prm θ →
      0 ≤ ∫ t in (0 : ℝ)..prm.T,
        ⟪hamiltonianCtrlGrad prm (minorEquilP prm θStar t) (minorEquilU prm θStar t)
            (smfePhi prm θStar (minorEquilP prm θStar) (minorEquilU prm θStar)
              (budgetAdjoint prm θStar (minorEquilP prm θStar)) t)
            (smfePsi prm θStar (minorEquilP prm θStar) (minorEquilU prm θStar)
              (budgetAdjoint prm θStar (minorEquilP prm θStar)) t)
            (budgetAdjoint prm θStar (minorEquilP prm θStar))
            (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
          policyDiffVec θStar θ t⟫_ℝ := by
  intro θ hθ
  obtain ⟨ε₀, hε₀, hUnclamp⟩ := alphaHatS_convexBlend_mem_Icc hshort hStar.1 hθ hInt
  obtain ⟨C_H, hCH0, hTaylor⟩ := exists_hamiltonian_taylor_bound prm
  obtain ⟨B_g, hBg0, hGrad_b⟩ := abs_hamiltonianCtrlGrad_le prm
  let pStar := minorEquilP prm θStar
  let uStar := minorEquilU prm θStar
  let χ := budgetAdjoint prm θStar pStar
  let φ := smfePhi prm θStar pStar uStar χ
  let ψ := smfePsi prm θStar pStar uStar χ
  have hInStar := isAdjointInput_minorEquil hStar.1
  have hpStar_mem : ∀ t ∈ Icc 0 prm.T, pStar t ∈ simplexSet :=
    fun _ ht => minorEquilP_mem_simplex prm θStar ht
  have huStar_mem : ∀ t ∈ Icc 0 prm.T, ∀ e, uStar t e ∈ Icc 0 (barU prm) :=
    fun _ ht e => minorEquilU_mem_barU hStar.1 ht e
  have hφ_b : ∀ t ∈ Icc 0 prm.T, ‖φ t‖ ≤ barPhi prm :=
    fun _ ht => norm_smfePhi_minorEquil_le hStar.1 hAdj ht
  have hψ_b : ∀ t ∈ Icc 0 prm.T, ‖ψ t‖ ≤ barPsi prm :=
    fun _ ht => norm_smfePsi_minorEquil_le hStar.1 hAdj ht
  have hχ_b : |χ| ≤ barChi prm := abs_budgetAdjoint_minorEquil_le hStar.1
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 prm.T :=
    absolutelyContinuousOnInterval_smfePhi hInStar χ
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 prm.T :=
    absolutelyContinuousOnInterval_smfePsi hInStar hAdj χ
  have hφ_deriv := ae_hasDerivAt_smfePhi_of_admissible hInStar hStar.1 hpStar_mem huStar_mem χ
  have hψ_deriv := ae_hasDerivAt_smfePsi_of_admissible hInStar hAdj hStar.1 hpStar_mem huStar_mem χ
  have hmfStar := isMFNE_minorEquil hshort hStar.1
  have hZmStar := measurable_indicator_minorEquilZ hStar.1
  have hZbStar : ∀ s ∈ Icc 0 prm.T, minorEquilZ prm θStar s ∈ Icc 0 1 :=
    fun _ hs => minorEquilZ_mem_Icc hStar.1 hs
  have haStar := isLocallyIntegrableGenerator_clampedMinorGenerator prm θStar
    (minorEquilZ prm θStar) (minorEquilAlpha prm θStar)
    (hStar.1.2.2.2.1.indicator measurableSet_Icc) hZmStar
    (((measurable_minorControl_iff (minorEquilAlpha prm θStar)).mp hmfStar.1.1.1 .S).indicator
      measurableSet_Icc)
  have huStar_ac : AbsolutelyContinuousOnInterval uStar 0 prm.T :=
    absolutelyContinuousOnInterval_minorHjbSol (hStar.1.1.indicator measurableSet_Icc)
      (hStar.1.2.2.2.1.indicator measurableSet_Icc) hZmStar
  have huStar_deriv := ae_hasDerivAt_minorHjbSol (hStar.1.1.indicator measurableSet_Icc)
    (hStar.1.2.2.2.1.indicator measurableSet_Icc) hZmStar
  let pFlowStar := minorStateFlow prm θStar (minorEquilZ prm θStar) (minorEquilAlpha prm θStar)
  have hpFlowStar_ac : AbsolutelyContinuousOnInterval pFlowStar 0 prm.T :=
    Matrix.absolutelyContinuousOnInterval_markovFlow haStar prm.pi0 prm.hT.le
  have hpFlowStar_deriv := ae_hasDerivAt_minorStateFlow hStar.1 hZmStar hZbStar hmfStar.1.1
  let D := max (1 : ℝ) prm.V
  let K_M : ℝ := (minorLipPConst prm + minorLipUConst prm + 4) * D
  let C_rem : ℝ := C_H * K_M ^ 2
  have hKM0 : 0 ≤ K_M := by
    have h1 := minorLipPConst_nonneg hshort; have h2 := minorLipUConst_nonneg hshort
    dsimp only [K_M]; positivity
  have hCrem0 : 0 ≤ C_rem := mul_nonneg hCH0 (sq_nonneg _)
  let C_B : ℝ := prm.T *
    ((prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * (minorLipPConst prm * D) +
      (prm.mS + prm.mI + prm.mR + prm.mv) * D)
  let C_tot : ℝ := prm.T * C_rem + prm.Kb * C_B ^ 2
  have hCtot0 : 0 ≤ C_tot := by
    have h1 := prm.hT.le; have h2 := prm.hKb.le
    dsimp only [C_tot]; positivity
  let gDot : ℝ → ℝ := fun t =>
    ⟪hamiltonianCtrlGrad prm (pStar t) (uStar t) (φ t) (ψ t) χ
        (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
      policyDiffVec θStar θ t⟫_ℝ
  have hgDot_int : IntervalIntegrable gDot volume 0 prm.T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le prm.hT.le]
    have hp_aesm : AEStronglyMeasurable pStar (volume.restrict (Icc 0 prm.T)) :=
      (continuousOn_minorEquilP prm θStar).aestronglyMeasurable measurableSet_Icc
    have hu_aesm : AEStronglyMeasurable uStar (volume.restrict (Icc 0 prm.T)) :=
      (continuousOn_minorEquilU prm θStar).aestronglyMeasurable measurableSet_Icc
    have hφ_aesm : AEStronglyMeasurable φ (volume.restrict (Icc 0 prm.T)) :=
      (continuousOn_smfePhi prm θStar pStar uStar χ).aestronglyMeasurable measurableSet_Icc
    have hψ_aesm : AEStronglyMeasurable ψ (volume.restrict (Icc 0 prm.T)) :=
      (continuousOn_smfePsi prm θStar pStar uStar χ).aestronglyMeasurable measurableSet_Icc
    have hg_aesm : AEStronglyMeasurable gDot (volume.restrict (Icc 0 prm.T)) := by
      simp only [gDot, inner_hamiltonianCtrlGrad, policyDiffVec_zero, policyDiffVec_one,
        policyDiffVec_two, policyDiffVec_three, hamiltonianQ_def, hamiltonianN_def,
        hamiltonianRHS_def]
      have mp (e : HealthState) : AEStronglyMeasurable (fun t => pStar t e)
          (volume.restrict (Icc 0 prm.T)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_aestronglyMeasurable hp_aesm
      have mu (e : HealthState) : AEStronglyMeasurable (fun t => uStar t e)
          (volume.restrict (Icc 0 prm.T)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_aestronglyMeasurable hu_aesm
      have mφ (e : HealthState) : AEStronglyMeasurable (fun t => φ t e)
          (volume.restrict (Icc 0 prm.T)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_aestronglyMeasurable hφ_aesm
      have mψ (e : HealthState) : AEStronglyMeasurable (fun t => ψ t e)
          (volume.restrict (Icc 0 prm.T)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_aestronglyMeasurable hψ_aesm
      have mlS : AEStronglyMeasurable θStar.lS (volume.restrict (Icc 0 prm.T)) :=
        hStar.1.1.aestronglyMeasurable.restrict
      have mlI : AEStronglyMeasurable θStar.lI (volume.restrict (Icc 0 prm.T)) :=
        hStar.1.2.1.aestronglyMeasurable.restrict
      have mlR : AEStronglyMeasurable θStar.lR (volume.restrict (Icc 0 prm.T)) :=
        hStar.1.2.2.1.aestronglyMeasurable.restrict
      have mv : AEStronglyMeasurable θStar.v (volume.restrict (Icc 0 prm.T)) :=
        hStar.1.2.2.2.1.aestronglyMeasurable.restrict
      have nS : AEStronglyMeasurable θ.lS (volume.restrict (Icc 0 prm.T)) :=
        hθ.1.aestronglyMeasurable.restrict
      have nI : AEStronglyMeasurable θ.lI (volume.restrict (Icc 0 prm.T)) :=
        hθ.2.1.aestronglyMeasurable.restrict
      have nR : AEStronglyMeasurable θ.lR (volume.restrict (Icc 0 prm.T)) :=
        hθ.2.2.1.aestronglyMeasurable.restrict
      have nv : AEStronglyMeasurable θ.v (volume.restrict (Icc 0 prm.T)) :=
        hθ.2.2.2.1.aestronglyMeasurable.restrict
      fun_prop
    refine ⟨hg_aesm, ?_⟩
    have hle : ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), ‖gDot t‖ ≤ 4 * (B_g * (2 * D)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hbS := hStar.1.2.2.2.2 t ht; have hbθ := hθ.2.2.2.2 t ht
      have hg := hGrad_b (hpStar_mem t ht) (huStar_mem t ht) (hφ_b t ht) (hψ_b t ht) hχ_b
        hbS.1 hbS.2.1 hbS.2.2.1 hbS.2.2.2
      have hterm {y₁ y₂ : ℝ} {i : Fin 4} (hy : |y₁ - y₂| ≤ 2 * D) :
          |hamiltonianCtrlGrad prm (pStar t) (uStar t) (φ t) (ψ t) χ
              (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t) i * (y₁ - y₂)| ≤
            B_g * (2 * D) := by
        rw [abs_mul]; exact mul_le_mul (hg i) hy (abs_nonneg _) hBg0
      have hd0 : |θ.lS t - θStar.lS t| ≤ 2 * D := abs_le.mpr ⟨by
        linarith [hbS.1.2, hbθ.1.1, le_max_left (1 : ℝ) prm.V], by
        linarith [hbS.1.1, hbθ.1.2, le_max_left (1 : ℝ) prm.V]⟩
      have hd1 : |θ.lI t - θStar.lI t| ≤ 2 * D := abs_le.mpr ⟨by
        linarith [hbS.2.1.2, hbθ.2.1.1, le_max_left (1 : ℝ) prm.V], by
        linarith [hbS.2.1.1, hbθ.2.1.2, le_max_left (1 : ℝ) prm.V]⟩
      have hd2 : |θ.lR t - θStar.lR t| ≤ 2 * D := abs_le.mpr ⟨by
        linarith [hbS.2.2.1.2, hbθ.2.2.1.1, le_max_left (1 : ℝ) prm.V], by
        linarith [hbS.2.2.1.1, hbθ.2.2.1.2, le_max_left (1 : ℝ) prm.V]⟩
      have hd3 : |θ.v t - θStar.v t| ≤ 2 * D := abs_le.mpr ⟨by
        linarith [hbS.2.2.2.2, hbθ.2.2.2.1, le_max_right (1 : ℝ) prm.V, prm.hV.le], by
        linarith [hbS.2.2.2.1, hbθ.2.2.2.2, le_max_right (1 : ℝ) prm.V, prm.hV.le]⟩
      dsimp only [gDot]
      rw [Real.norm_eq_abs, PiLp.inner_apply, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, conj_trivial, policyDiffVec_zero, policyDiffVec_one,
        policyDiffVec_two, policyDiffVec_three]
      have h0 := hterm (i := 0) hd0
      have h1 := hterm (i := 1) hd1
      have h2 := hterm (i := 2) hd2
      have h3 := hterm (i := 3) hd3
      have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add h0 h1)) h2)) h3)
      simp only [mul_comm] at htri
      linarith [show B_g * (2 * D) + B_g * (2 * D) + B_g * (2 * D) + B_g * (2 * D) =
        4 * (B_g * (2 * D)) by ring]
    exact (MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top hg_aesm
      (4 * (B_g * (2 * D))) hle).2
  by_contra hlt
  push Not at hlt
  set I := ∫ t in (0 : ℝ)..prm.T, gDot t
  let ε := min (min ε₀ 1) ((-I) / (2 * (C_tot + 1)))
  have hden : 0 < 2 * (C_tot + 1) := by positivity
  have hε_pos : 0 < ε := lt_min (lt_min hε₀ zero_lt_one) (div_pos (neg_pos.mpr hlt) hden)
  have hε_le : ε ≤ min ε₀ 1 := min_le_left _ _
  have hineq := smfe_integral_variational_step hshort hAdj hStar hθ hε₀ hUnclamp hTaylor
    hgDot_int hε_pos hε_le
  have hε_b : ε ≤ (-I) / (2 * (C_tot + 1)) := min_le_right _ _
  have h1 : ε * C_tot ≤ (-I) / 2 := by
    have h2 : ε * (C_tot + 1) ≤ (-I) / 2 := by
      have := (mul_le_mul_of_nonneg_right hε_b hden.le).trans_eq (div_mul_cancel₀ _ hden.ne')
      linarith
    nlinarith [hε_pos.le, mul_nonneg hε_pos.le hCtot0]
  nlinarith [hε_pos]

/-! ### 2. Pointwise a.e. Box KKT, Repaired `Theorem 3.1`, and Interior `eq:smfe_control` -/

private lemma abs_projIcc_sub_le {a b x y : ℝ} (hab : a ≤ b) (hy : y ∈ Icc a b) :
    |(projIcc a b hab x : ℝ) - y| ≤ |x - y| := by
  rw [coe_projIcc]
  rcases le_total x b with hxb | hxb
  · rw [min_eq_right hxb]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_left hxa, abs_of_nonpos (sub_nonpos.mpr hy.1),
        abs_of_nonpos (sub_nonpos.mpr (hxa.trans hy.1))]
      linarith
    · rw [max_eq_right hxa]
  · rw [min_eq_left hxb, max_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hy.2),
      abs_of_nonneg (sub_nonneg.mpr (hy.2.trans hxb))]
    linarith

/-- Pointwise a.e. box KKT variational inequality on `[0, 1]^3 × [0, V]` for an SMFE policy
`θ*` under `IsShortMinorHorizon`, `IsShortAdjointHorizon`, and `IsInteriorMinorResp`. -/
theorem smfe_ae_kkt {prm : ModelParams}
    (hshort : IsShortMinorHorizon prm) (hAdj : IsShortAdjointHorizon prm)
    {θStar : PrincipalPolicy} (hStar : IsSMFE prm θStar (minorEquilP prm))
    (hInt : IsInteriorMinorResp prm θStar) :
    ∀ᵐ t ∂volume.restrict (Icc 0 prm.T),
      ∀ lS ∈ Icc 0 1, ∀ lI ∈ Icc 0 1, ∀ lR ∈ Icc 0 1, ∀ v ∈ Icc 0 prm.V,
        0 ≤ ⟪hamiltonianCtrlGrad prm (minorEquilP prm θStar t) (minorEquilU prm θStar t)
            (smfePhi prm θStar (minorEquilP prm θStar) (minorEquilU prm θStar)
              (budgetAdjoint prm θStar (minorEquilP prm θStar)) t)
            (smfePsi prm θStar (minorEquilP prm θStar) (minorEquilU prm θStar)
              (budgetAdjoint prm θStar (minorEquilP prm θStar)) t)
            (budgetAdjoint prm θStar (minorEquilP prm θStar))
            (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
          WithLp.toLp 2 ![lS - θStar.lS t, lI - θStar.lI t,
            lR - θStar.lR t, v - θStar.v t]⟫_ℝ := by
  obtain ⟨B_g, hBg0, hGrad_b⟩ := abs_hamiltonianCtrlGrad_le prm
  set pStar := minorEquilP prm θStar
  set uStar := minorEquilU prm θStar
  set χ := budgetAdjoint prm θStar pStar
  set φ := smfePhi prm θStar pStar uStar χ
  set ψ := smfePsi prm θStar pStar uStar χ
  let pExt (e : HealthState) : ℝ → ℝ :=
    IccExtend prm.hT.le ((Icc 0 prm.T).domRestrict fun t => pStar t e)
  let uExt (e : HealthState) : ℝ → ℝ :=
    IccExtend prm.hT.le ((Icc 0 prm.T).domRestrict fun t => uStar t e)
  let φExt (e : HealthState) : ℝ → ℝ :=
    IccExtend prm.hT.le ((Icc 0 prm.T).domRestrict fun t => φ t e)
  let ψExt (e : HealthState) : ℝ → ℝ :=
    IccExtend prm.hT.le ((Icc 0 prm.T).domRestrict fun t => ψ t e)
  have hm_p (e : HealthState) : Measurable (pExt e) :=
    (continuousOn_iff_continuous_domRestrict.mp
      ((EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_continuousOn
        (continuousOn_minorEquilP prm θStar))).Icc_extend'.measurable
  have hm_u (e : HealthState) : Measurable (uExt e) :=
    (continuousOn_iff_continuous_domRestrict.mp
      ((EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_continuousOn
        (continuousOn_minorEquilU prm θStar))).Icc_extend'.measurable
  have hm_φ (e : HealthState) : Measurable (φExt e) :=
    (continuousOn_iff_continuous_domRestrict.mp
      ((EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_continuousOn
        (continuousOn_smfePhi prm θStar pStar uStar χ))).Icc_extend'.measurable
  have hm_ψ (e : HealthState) : Measurable (ψExt e) :=
    (continuousOn_iff_continuous_domRestrict.mp
      ((EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_continuousOn
        (continuousOn_smfePsi prm θStar pStar uStar χ))).Icc_extend'.measurable
  have hp_ext (e : HealthState) {t : ℝ} (ht : t ∈ Icc 0 prm.T) : pExt e t = pStar t e :=
    IccExtend_of_mem prm.hT.le ((Icc 0 prm.T).domRestrict fun s => pStar s e) ht
  have hu_ext (e : HealthState) {t : ℝ} (ht : t ∈ Icc 0 prm.T) : uExt e t = uStar t e :=
    IccExtend_of_mem prm.hT.le ((Icc 0 prm.T).domRestrict fun s => uStar s e) ht
  have hφ_ext (e : HealthState) {t : ℝ} (ht : t ∈ Icc 0 prm.T) : φExt e t = φ t e :=
    IccExtend_of_mem prm.hT.le ((Icc 0 prm.T).domRestrict fun s => φ s e) ht
  have hψ_ext (e : HealthState) {t : ℝ} (ht : t ∈ Icc 0 prm.T) : ψExt e t = ψ t e :=
    IccExtend_of_mem prm.hT.le ((Icc 0 prm.T).domRestrict fun s => ψ s e) ht
  have hpt : ∀ (y₀ y₁ y₂ y₃ : ℝ),
      y₀ ∈ Icc 0 1 → y₁ ∈ Icc 0 1 → y₂ ∈ Icc 0 1 → y₃ ∈ Icc 0 prm.V →
      ∀ᵐ t ∂volume.restrict (Icc 0 prm.T),
        0 ≤ ⟪hamiltonianCtrlGrad prm (pStar t) (uStar t) (φ t) (ψ t) χ
            (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
          WithLp.toLp 2
            ![y₀ - θStar.lS t, y₁ - θStar.lI t, y₂ - θStar.lR t, y₃ - θStar.v t]⟫_ℝ := by
    intro y₀ y₁ y₂ y₃ hy₀ hy₁ hy₂ hy₃
    let hExt : ℝ → ℝ := fun t =>
      ⟪hamiltonianCtrlGrad prm
          (stateDistMk (pExt .S t) (pExt .I t) (pExt .R t))
          (stateDistMk (uExt .S t) (uExt .I t) (uExt .R t))
          (stateDistMk (φExt .S t) (φExt .I t) (φExt .R t))
          (stateDistMk (ψExt .S t) (ψExt .I t) (ψExt .R t)) χ
          (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
        WithLp.toLp 2 ![y₀ - θStar.lS t, y₁ - θStar.lI t, y₂ - θStar.lR t, y₃ - θStar.v t]⟫_ℝ
    have hm_h : Measurable hExt := by
      simp only [hExt, inner_hamiltonianCtrlGrad, hamiltonianQ_def, hamiltonianN_def,
        hamiltonianRHS_def, stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have mpS := hm_p .S; have mpI := hm_p .I; have mpR := hm_p .R
      have muS := hm_u .S; have muI := hm_u .I; have muR := hm_u .R
      have mφS := hm_φ .S; have mφI := hm_φ .I; have mφR := hm_φ .R
      have mψS := hm_ψ .S
      have mlS := hStar.1.1; have mlI := hStar.1.2.1; have mlR := hStar.1.2.2.1
      have mv := hStar.1.2.2.2.1
      measurability
    let E : Set ℝ := Icc 0 prm.T ∩ {t : ℝ | hExt t < 0}
    have hE_meas : MeasurableSet E := measurableSet_Icc.inter (hm_h measurableSet_Iio)
    let θt : PrincipalPolicy :=
      { lS := fun t => if t ∈ E then y₀ else θStar.lS t
        lI := fun t => if t ∈ E then y₁ else θStar.lI t
        lR := fun t => if t ∈ E then y₂ else θStar.lR t
        v := fun t => if t ∈ E then y₃ else θStar.v t }
    have hθt : IsAdmissiblePolicy prm θt := by
      refine ⟨Measurable.ite hE_meas measurable_const hStar.1.1,
        Measurable.ite hE_meas measurable_const hStar.1.2.1,
        Measurable.ite hE_meas measurable_const hStar.1.2.2.1,
        Measurable.ite hE_meas measurable_const hStar.1.2.2.2.1, fun t ht => ?_⟩
      have hb := hStar.1.2.2.2.2 t ht
      dsimp only [θt]; split_ifs
      · exact ⟨hy₀, hy₁, hy₂, hy₃⟩
      · exact hb
    have hineq := smfe_integral_variational_ineq hshort hAdj hStar hInt θt hθt
    rw [intervalIntegral.integral_of_le prm.hT.le,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hineq
    have heq_neg : EqOn (fun t =>
        ⟪hamiltonianCtrlGrad prm (pStar t) (uStar t) (φ t) (ψ t) χ
            (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
          policyDiffVec θStar θt t⟫_ℝ) (fun t => -max 0 (-hExt t)) (Icc 0 prm.T) := by
      intro t ht
      dsimp only
      have hp_t : stateDistMk (pExt .S t) (pExt .I t) (pExt .R t) = pStar t := by
        ext e; cases e <;> simp [hp_ext _ ht]
      have hu_t : stateDistMk (uExt .S t) (uExt .I t) (uExt .R t) = uStar t := by
        ext e; cases e <;> simp [hu_ext _ ht]
      have hφ_t : stateDistMk (φExt .S t) (φExt .I t) (φExt .R t) = φ t := by
        ext e; cases e <;> simp [hφ_ext _ ht]
      have hψ_t : stateDistMk (ψExt .S t) (ψExt .I t) (ψExt .R t) = ψ t := by
        ext e; cases e <;> simp [hψ_ext _ ht]
      have h_eq : ⟪hamiltonianCtrlGrad prm (pStar t) (uStar t) (φ t) (ψ t) χ
            (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
          WithLp.toLp 2 ![y₀ - θStar.lS t, y₁ - θStar.lI t, y₂ - θStar.lR t, y₃ - θStar.v t]⟫_ℝ =
          hExt t := by
        simp only [hExt, hp_t, hu_t, hφ_t, hψ_t]
      by_cases htE : t ∈ E
      · have hlt : hExt t < 0 := htE.2
        have hp_eq : policyDiffVec θStar θt t = WithLp.toLp 2
            ![y₀ - θStar.lS t, y₁ - θStar.lI t, y₂ - θStar.lR t, y₃ - θStar.v t] := by
          refine PiLp.ext fun i => ?_
          fin_cases i <;> simp [θt, htE]
        rw [hp_eq, h_eq, max_eq_right (neg_nonneg.mpr hlt.le), neg_neg]
      · have hge : 0 ≤ hExt t := by
          by_contra hlt; push Not at hlt; exact htE ⟨ht, hlt⟩
        have hp_eq : policyDiffVec θStar θt t = 0 := by
          refine PiLp.ext fun i => ?_
          fin_cases i <;> simp [θt, htE]
        rw [hp_eq, inner_zero_right, max_eq_left (neg_nonpos.mpr hge), neg_zero]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc heq_neg,
      MeasureTheory.integral_neg] at hineq
    have hpos_int : IntegrableOn (fun t => max 0 (-hExt t)) (Icc 0 prm.T) := by
      have hm_pos : Measurable (fun t => max 0 (-hExt t)) := measurable_const.max hm_h.neg
      have hbd : ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), ‖max 0 (-hExt t)‖ ≤
          4 * (B_g * (2 * max (1 : ℝ) prm.V)) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hbS := hStar.1.2.2.2.2 t ht
        have hg := hGrad_b (minorEquilP_mem_simplex prm θStar ht)
          (fun e => minorEquilU_mem_barU hStar.1 ht e)
          (norm_smfePhi_minorEquil_le hStar.1 hAdj ht)
          (norm_smfePsi_minorEquil_le hStar.1 hAdj ht)
          (abs_budgetAdjoint_minorEquil_le hStar.1) hbS.1 hbS.2.1 hbS.2.2.1 hbS.2.2.2
        let hD := max (1 : ℝ) prm.V
        have hD0 : 0 ≤ hD := le_trans zero_le_one (le_max_left _ _)
        have hht : |hExt t| ≤ 4 * (B_g * (2 * hD)) := by
          have hp_t : stateDistMk (pExt .S t) (pExt .I t) (pExt .R t) = pStar t := by
            ext e; cases e <;> simp [hp_ext _ ht]
          have hu_t : stateDistMk (uExt .S t) (uExt .I t) (uExt .R t) = uStar t := by
            ext e; cases e <;> simp [hu_ext _ ht]
          have hφ_t : stateDistMk (φExt .S t) (φExt .I t) (φExt .R t) = φ t := by
            ext e; cases e <;> simp [hφ_ext _ ht]
          have hψ_t : stateDistMk (ψExt .S t) (ψExt .I t) (ψExt .R t) = ψ t := by
            ext e; cases e <;> simp [hψ_ext _ ht]
          simp only [hExt, hp_t, hu_t, hφ_t, hψ_t,
            inner_hamiltonianCtrlGrad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have h0 : |y₀ - θStar.lS t| ≤ 2 * hD :=
            (abs_sub _ _).trans (by
              rw [abs_of_nonneg hy₀.1, abs_of_nonneg hbS.1.1]
              linarith [hy₀.2, hbS.1.2, le_max_left (1 : ℝ) prm.V])
          have h1 : |y₁ - θStar.lI t| ≤ 2 * hD :=
            (abs_sub _ _).trans (by
              rw [abs_of_nonneg hy₁.1, abs_of_nonneg hbS.2.1.1]
              linarith [hy₁.2, hbS.2.1.2, le_max_left (1 : ℝ) prm.V])
          have h2 : |y₂ - θStar.lR t| ≤ 2 * hD :=
            (abs_sub _ _).trans (by
              rw [abs_of_nonneg hy₂.1, abs_of_nonneg hbS.2.2.1.1]
              linarith [hy₂.2, hbS.2.2.1.2, le_max_left (1 : ℝ) prm.V])
          have h3 : |y₃ - θStar.v t| ≤ 2 * hD :=
            (abs_sub _ _).trans (by
              rw [abs_of_nonneg hy₃.1, abs_of_nonneg hbS.2.2.2.1]
              linarith [hy₃.2, hbS.2.2.2.2, le_max_right (1 : ℝ) prm.V])
          have hmul (c d : ℝ) {i : Fin 4} (hc : c = hamiltonianCtrlGrad prm (pStar t) (uStar t)
              (φ t) (ψ t) χ (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t) i)
              (hd : |d| ≤ 2 * hD) : |c * d| ≤ B_g * (2 * hD) := by
            rw [hc, abs_mul]; exact mul_le_mul (hg i) hd (abs_nonneg _) hBg0
          have e0 := hmul _ (y₀ - θStar.lS t) (hamiltonianCtrlGrad_zero prm (pStar t) (uStar t)
            (φ t) (ψ t) χ (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t)).symm h0
          have e1 := hmul _ (y₁ - θStar.lI t) (hamiltonianCtrlGrad_one prm (pStar t) (uStar t)
            (φ t) (ψ t) χ (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t)).symm h1
          have e2 := hmul _ (y₂ - θStar.lR t) (hamiltonianCtrlGrad_two prm (pStar t) (uStar t)
            (φ t) (ψ t) χ (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t)).symm h2
          have e3 := hmul _ (y₃ - θStar.v t) (hamiltonianCtrlGrad_three prm (pStar t) (uStar t)
            (φ t) (ψ t) χ (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t)).symm h3
          exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add e0 e1)) e2)) e3)).trans_eq (by ring)
        dsimp only [hD] at hht
        rw [Real.norm_eq_abs]
        rcases le_total 0 (-hExt t) with hn | hn
        · rw [max_eq_right hn, abs_neg]; exact hht
        · rw [max_eq_left hn, abs_zero]; positivity
      exact MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top hm_pos.aestronglyMeasurable
        (4 * (B_g * (2 * max (1 : ℝ) prm.V))) hbd
    have hint0 : ∫ t in Icc 0 prm.T, max 0 (-hExt t) = 0 :=
      le_antisymm (by linarith) (MeasureTheory.setIntegral_nonneg measurableSet_Icc
        fun _ _ => le_max_left _ _)
    have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => le_max_left _ _) hpos_int).mp hint0
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae0] with t ht hzero
    have hmax : max 0 (-hExt t) = 0 := hzero
    have hle : -hExt t ≤ 0 := (le_max_right 0 (-hExt t)).trans_eq hmax
    have hge : 0 ≤ hExt t := by linarith
    have hp_t : stateDistMk (pExt .S t) (pExt .I t) (pExt .R t) = pStar t := by
      ext e; cases e <;> simp [hp_ext _ ht]
    have hu_t : stateDistMk (uExt .S t) (uExt .I t) (uExt .R t) = uStar t := by
      ext e; cases e <;> simp [hu_ext _ ht]
    have hφ_t : stateDistMk (φExt .S t) (φExt .I t) (φExt .R t) = φ t := by
      ext e; cases e <;> simp [hφ_ext _ ht]
    have hψ_t : stateDistMk (ψExt .S t) (ψExt .I t) (ψExt .R t) = ψ t := by
      ext e; cases e <;> simp [hψ_ext _ ht]
    simpa only [hExt, hp_t, hu_t, hφ_t, hψ_t] using hge
  have hae_rat : ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), ∀ q : ℚ × ℚ × ℚ × ℚ,
      0 ≤ ⟪hamiltonianCtrlGrad prm (pStar t) (uStar t) (φ t) (ψ t) χ
          (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
        WithLp.toLp 2 ![(projIcc 0 1 zero_le_one (q.1 : ℝ) : ℝ) - θStar.lS t,
          (projIcc 0 1 zero_le_one (q.2.1 : ℝ) : ℝ) - θStar.lI t,
          (projIcc 0 1 zero_le_one (q.2.2.1 : ℝ) : ℝ) - θStar.lR t,
          (projIcc 0 prm.V prm.hV.le (q.2.2.2 : ℝ) : ℝ) - θStar.v t]⟫_ℝ :=
    ae_all_iff.mpr fun q => hpt _ _ _ _ (projIcc 0 1 zero_le_one (q.1 : ℝ)).2
      (projIcc 0 1 zero_le_one (q.2.1 : ℝ)).2 (projIcc 0 1 zero_le_one (q.2.2.1 : ℝ)).2
      (projIcc 0 prm.V prm.hV.le (q.2.2.2 : ℝ)).2
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_rat] with t ht hq
  intro lS hlS lI hlI lR hlR v hv
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hr (x : ℝ) : ∃ r : ℚ, |(r : ℝ) - x| < δ / (4 * (B_g + 1)) := by
    have hpos : 0 < δ / (4 * (B_g + 1)) := by positivity
    simpa only [Real.dist_eq, abs_sub_comm] using Rat.denseRange_cast.exists_dist_lt x hpos
  obtain ⟨q₀, hq₀⟩ := hr lS; obtain ⟨q₁, hq₁⟩ := hr lI
  obtain ⟨q₂, hq₂⟩ := hr lR; obtain ⟨q₃, hq₃⟩ := hr v
  have hq' := hq (q₀, q₁, q₂, q₃)
  have hbS := hStar.1.2.2.2.2 t ht
  have hg := hGrad_b (minorEquilP_mem_simplex prm θStar ht)
    (fun e => minorEquilU_mem_barU hStar.1 ht e) (norm_smfePhi_minorEquil_le hStar.1 hAdj ht)
    (norm_smfePsi_minorEquil_le hStar.1 hAdj ht) (abs_budgetAdjoint_minorEquil_le hStar.1)
    hbS.1 hbS.2.1 hbS.2.2.1 hbS.2.2.2
  let δ₁ := δ / (4 * (B_g + 1))
  have hd₀ : |(projIcc 0 1 zero_le_one (q₀ : ℝ) : ℝ) - lS| ≤ δ₁ :=
    (abs_projIcc_sub_le zero_le_one hlS).trans hq₀.le
  have hd₁ : |(projIcc 0 1 zero_le_one (q₁ : ℝ) : ℝ) - lI| ≤ δ₁ :=
    (abs_projIcc_sub_le zero_le_one hlI).trans hq₁.le
  have hd₂ : |(projIcc 0 1 zero_le_one (q₂ : ℝ) : ℝ) - lR| ≤ δ₁ :=
    (abs_projIcc_sub_le zero_le_one hlR).trans hq₂.le
  have hd₃ : |(projIcc 0 prm.V prm.hV.le (q₃ : ℝ) : ℝ) - v| ≤ δ₁ :=
    (abs_projIcc_sub_le prm.hV.le hv).trans hq₃.le
  have hdiff :
      ⟪hamiltonianCtrlGrad prm (pStar t) (uStar t) (φ t) (ψ t) χ
          (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
        WithLp.toLp 2 ![(projIcc 0 1 zero_le_one (q₀ : ℝ) : ℝ) - θStar.lS t,
          (projIcc 0 1 zero_le_one (q₁ : ℝ) : ℝ) - θStar.lI t,
          (projIcc 0 1 zero_le_one (q₂ : ℝ) : ℝ) - θStar.lR t,
          (projIcc 0 prm.V prm.hV.le (q₃ : ℝ) : ℝ) - θStar.v t]⟫_ℝ -
      ⟪hamiltonianCtrlGrad prm (pStar t) (uStar t) (φ t) (ψ t) χ
          (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t),
        WithLp.toLp 2 ![lS - θStar.lS t, lI - θStar.lI t, lR - θStar.lR t, v - θStar.v t]⟫_ℝ ≤
      4 * (B_g * δ₁) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    set g := hamiltonianCtrlGrad prm (pStar t) (uStar t) (φ t) (ψ t) χ
      (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t)
    have ht0 : ((projIcc 0 1 zero_le_one (q₀ : ℝ) : ℝ) - θStar.lS t) * g 0 -
        (lS - θStar.lS t) * g 0 ≤ B_g * δ₁ := by
      rw [show ((projIcc 0 1 zero_le_one (q₀ : ℝ) : ℝ) - θStar.lS t) * g 0 -
          (lS - θStar.lS t) * g 0 = g 0 * ((projIcc 0 1 zero_le_one (q₀ : ℝ) : ℝ) - lS) by ring]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hg 0) hd₀ (abs_nonneg _) hBg0)
    have ht1 : ((projIcc 0 1 zero_le_one (q₁ : ℝ) : ℝ) - θStar.lI t) * g 1 -
        (lI - θStar.lI t) * g 1 ≤ B_g * δ₁ := by
      rw [show ((projIcc 0 1 zero_le_one (q₁ : ℝ) : ℝ) - θStar.lI t) * g 1 -
          (lI - θStar.lI t) * g 1 = g 1 * ((projIcc 0 1 zero_le_one (q₁ : ℝ) : ℝ) - lI) by ring]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hg 1) hd₁ (abs_nonneg _) hBg0)
    have ht2 : ((projIcc 0 1 zero_le_one (q₂ : ℝ) : ℝ) - θStar.lR t) * g 2 -
        (lR - θStar.lR t) * g 2 ≤ B_g * δ₁ := by
      rw [show ((projIcc 0 1 zero_le_one (q₂ : ℝ) : ℝ) - θStar.lR t) * g 2 -
          (lR - θStar.lR t) * g 2 = g 2 * ((projIcc 0 1 zero_le_one (q₂ : ℝ) : ℝ) - lR) by ring]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hg 2) hd₂ (abs_nonneg _) hBg0)
    have ht3 : ((projIcc 0 prm.V prm.hV.le (q₃ : ℝ) : ℝ) - θStar.v t) * g 3 -
        (v - θStar.v t) * g 3 ≤ B_g * δ₁ := by
      rw [show ((projIcc 0 prm.V prm.hV.le (q₃ : ℝ) : ℝ) - θStar.v t) * g 3 -
          (v - θStar.v t) * g 3 = g 3 * ((projIcc 0 prm.V prm.hV.le (q₃ : ℝ) : ℝ) - v) by ring]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hg 3) hd₃ (abs_nonneg _) hBg0)
    linarith
  have hδ₁ : 4 * (B_g * δ₁) ≤ δ := by
    have hB1 : 0 < B_g + 1 := by linarith
    have h1 : 4 * (B_g * δ₁) ≤ 4 * ((B_g + 1) * δ₁) := by
      have : 0 ≤ δ₁ := by dsimp only [δ₁]; positivity
      nlinarith
    have h2 : 4 * ((B_g + 1) * δ₁) = δ := by dsimp only [δ₁]; field_simp [hB1.ne']
    linarith
  linarith

private lemma kkt_box_eq_hamiltonianBoxOpt {prm : ModelParams} (hConv : IsShortConvexHorizon prm)
    {p u phi psi : StateDist} (hp : p ∈ simplexSet) (hu : ∀ e, u e ∈ Icc 0 (barU prm))
    (hφ : ‖phi‖ ≤ barPhi prm) (hψ : ‖psi‖ ≤ barPsi prm) (chi lS lI lR v : ℝ)
    (hlS : lS ∈ Icc 0 1) (hlI : lI ∈ Icc 0 1) (hlR : lR ∈ Icc 0 1) (hv : v ∈ Icc 0 prm.V)
    (hkkt : ∀ y₀ ∈ Icc 0 1, ∀ y₁ ∈ Icc 0 1, ∀ y₂ ∈ Icc 0 1, ∀ y₃ ∈ Icc 0 prm.V,
      0 ≤ ⟪hamiltonianCtrlGrad prm p u phi psi chi lS lI lR v,
        WithLp.toLp 2 ![y₀ - lS, y₁ - lI, y₂ - lR, y₃ - v]⟫_ℝ) :
    (lS, lI, lR, v) = hamiltonianBoxOpt prm p u phi psi chi := by
  set opt := hamiltonianBoxOpt prm p u phi psi chi
  set o0 := opt.1
  set o1 := opt.2.1
  set o2 := opt.2.2.1
  set o3 := opt.2.2.2
  have hmem := hamiltonianBoxOpt_mem prm p u phi psi chi
  have hgap := hamiltonianBoxOpt_strongConvex_gap hConv hp hu hφ hψ chi hlS hlI hlR hv
  have hkkt_opt := hkkt o0 hmem.1 o1 hmem.2.1 o2 hmem.2.2.1 o3 hmem.2.2.2
  rw [inner_hamiltonianCtrlGrad] at hkkt_opt
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hkkt_opt
  have hquad_id :
      principalHamiltonian prm p u phi psi chi o0 o1 o2 o3 -
        principalHamiltonian prm p u phi psi chi lS lI lR v =
      ((prm.KS * lS + hamiltonianQ prm.beta p u phi psi * lI -
            (hamiltonianRHS prm p chi).1) * (o0 - lS) +
          (hamiltonianQ prm.beta p u phi psi * lS + hamiltonianN prm p u phi psi * lI -
            (hamiltonianRHS prm p chi).2) * (o1 - lI) +
          (prm.KR * lR - (prm.KR * prm.barLR - prm.mR * p .R * chi)) * (o2 - lR) +
          (prm.Kv * (v - prm.barV) - p .S * (phi .S - phi .R) +
            (u .S - u .R) * psi .S - prm.mv * p .S * chi) * (o3 - v)) +
        (1 / 2) * (prm.KS * (o0 - lS) ^ 2 +
          2 * hamiltonianQ prm.beta p u phi psi * (o0 - lS) * (o1 - lI) +
          hamiltonianN prm p u phi psi * (o1 - lI) ^ 2 +
          prm.KR * (o2 - lR) ^ 2 + prm.Kv * (o3 - v) ^ 2) := by
    rw [principalHamiltonian_quadratic_controls prm p u phi psi chi o0 o1 o2 o3,
      principalHamiltonian_quadratic_controls prm p u phi psi chi lS lI lR v]
    ring
  have hstrong := fullQuad_form_ge_strongConvex hConv hp hu hφ hψ
    (o0 - lS) (o1 - lI) (o2 - lR) (o3 - v)
  have hc_pos : 0 < fullHessianStrongConvexConst prm := fullHessianStrongConvexConst_pos prm
  have hsq_le : fullHessianStrongConvexConst prm *
      ((lS - o0) ^ 2 + (lI - o1) ^ 2 + (lR - o2) ^ 2 + (v - o3) ^ 2) ≤ 0 := by
    have heq_sq : (o0 - lS) ^ 2 + (o1 - lI) ^ 2 + (o2 - lR) ^ 2 + (o3 - v) ^ 2 =
        (lS - o0) ^ 2 + (lI - o1) ^ 2 + (lR - o2) ^ 2 + (v - o3) ^ 2 := by ring
    have hassoc : 1 / 2 * fullHessianStrongConvexConst prm *
        ((lS - o0) ^ 2 + (lI - o1) ^ 2 + (lR - o2) ^ 2 + (v - o3) ^ 2) =
        (1 / 2) * (fullHessianStrongConvexConst prm *
          ((lS - o0) ^ 2 + (lI - o1) ^ 2 + (lR - o2) ^ 2 + (v - o3) ^ 2)) := mul_assoc _ _ _
    linarith [hkkt_opt, hquad_id, hstrong, hgap, heq_sq, hassoc]
  have hsum_le : (lS - o0) ^ 2 + (lI - o1) ^ 2 + (lR - o2) ^ 2 + (v - o3) ^ 2 ≤ 0 := by
    by_contra hgt; push Not at hgt
    have := mul_pos hc_pos hgt; linarith
  have h01 : lS = o0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg (lI - o1), sq_nonneg (lR - o2), sq_nonneg (v - o3)]) (sq_nonneg _)))
  have h02 : lI = o1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg (lS - o0), sq_nonneg (lR - o2), sq_nonneg (v - o3)]) (sq_nonneg _)))
  have h03 : lR = o2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg (lS - o0), sq_nonneg (lI - o1), sq_nonneg (v - o3)]) (sq_nonneg _)))
  have h04 : v = o3 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg (lS - o0), sq_nonneg (lI - o1), sq_nonneg (lR - o2)]) (sq_nonneg _)))
  exact Prod.ext h01 (Prod.ext h02 (Prod.ext h03 h04))

/-- **Repaired Theorem 3.1 (`eq:smfe_fbode` + box KKT characterization)** in `arXiv:2609.19641`:
under `IsShortMinorHorizon`, `IsShortAdjointHorizon`, `IsShortConvexHorizon`, and
`IsInteriorMinorResp`, any SMFE `θ*` together with its minor and principal adjoint states
`(p*, u*, B*, φ*, ψ*, χ*)` satisfies the forward-backward ODE system `eq:smfe_fbode` a.e. on
`[0, T]`, the box KKT inequality on `[0, 1]^3 × [0, V]`, and a.e. equality
`(θStar.lS t, θStar.lI t, θStar.lR t, θStar.v t) =`
`hamiltonianBoxOpt prm (p* t) (u* t) (φ* t) (ψ* t) χ*`. -/
theorem theorem_smfe_necessary_kkt {prm : ModelParams}
    (hshort : IsShortMinorHorizon prm) (hAdj : IsShortAdjointHorizon prm)
    (hConv : IsShortConvexHorizon prm)
    {θStar : PrincipalPolicy} (hStar : IsSMFE prm θStar (minorEquilP prm))
    (hInt : IsInteriorMinorResp prm θStar) :
    let p := minorEquilP prm θStar
    let u := minorEquilU prm θStar
    let B := budgetTraj prm θStar p
    let χ := budgetAdjoint prm θStar p
    let φ := smfePhi prm θStar p u χ
    let ψ := smfePsi prm θStar p u χ
    (p 0 = prm.pi0 ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt p (kfpDriftVec prm.beta prm.gamma prm.eta
        (p t) (u t) (θStar.lS t) (θStar.lI t) (θStar.v t)) t) ∧
    (u prm.T = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt u (hjbDriftVec prm.beta prm.gamma prm.eta
        prm.cI (u t) (p t .I) (θStar.lS t) (θStar.lI t) (θStar.v t)) t) ∧
    (B 0 = prm.b0 ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt B (budgetDrift prm θStar (p t) t) t) ∧
    (φ prm.T = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt φ (phiAdjointDrift prm (p t) (u t) (φ t)
        (ψ t) χ (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t)) t) ∧
    (ψ 0 = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt ψ (psiAdjointDrift prm (p t) (u t) (φ t)
        (ψ t) (θStar.lS t) (θStar.lI t) (θStar.v t)) t) ∧
    χ = 2 * prm.Kb * min 0 (B prm.T) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 prm.T),
      (θStar.lS t, θStar.lI t, θStar.lR t, θStar.v t) =
        hamiltonianBoxOpt prm (p t) (u t) (φ t) (ψ t) χ) := by
  dsimp only
  let p := minorEquilP prm θStar
  let u := minorEquilU prm θStar
  let B := budgetTraj prm θStar p
  let χ := budgetAdjoint prm θStar p
  let φ := smfePhi prm θStar p u χ
  let ψ := smfePsi prm θStar p u χ
  have hInStar := isAdjointInput_minorEquil hStar.1
  have hp_mem : ∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet :=
    fun _ ht => minorEquilP_mem_simplex prm θStar ht
  have hu_mem : ∀ t ∈ Icc 0 prm.T, ∀ e, u t e ∈ Icc 0 (barU prm) :=
    fun _ ht e => minorEquilU_mem_barU hStar.1 ht e
  have hmf := isMFNE_minorEquil hshort hStar.1
  have hZm := measurable_indicator_minorEquilZ hStar.1
  have hZb : ∀ s ∈ Icc 0 prm.T, minorEquilZ prm θStar s ∈ Icc 0 1 :=
    fun _ hs => minorEquilZ_mem_Icc hStar.1 hs
  have hUnclamp : ∀ t ∈ Icc 0 prm.T, minorAlphaHatS prm.beta (θStar.lS t) (θStar.lI t)
      (p t .I) (u t .S) (u t .I) ∈ Icc 0 1 := by
    intro t ht
    obtain ⟨δ, hδ, hmem⟩ := hInt
    have h1 := hmem t ht; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hae_Ioo : ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), t ∈ Ioo 0 prm.T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : volume ({0} : Set ℝ) = 0 := volume_singleton
    have hT : volume ({prm.T} : Set ℝ) = 0 := volume_singleton
    have hnull : volume ({0, prm.T} : Set ℝ) = 0 := by
      simpa only [Set.union_singleton] using measure_union_null hT h0
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht hmem
    refine ⟨lt_of_le_of_ne hmem.1 (fun h => ht (by simp [h])),
      lt_of_le_of_ne hmem.2 (fun h => ht (by simp [h]))⟩
  have hp_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt p
      (kfpDriftVec prm.beta prm.gamma prm.eta (p t) (u t) (θStar.lS t) (θStar.lI t) (θStar.v t))
      t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_Ioo,
      ae_hasDerivAt_minorStateFlow hStar.1 hZm hZb hmf.1.1] with t ht ht_ioo hd
    have hEv : p =ᶠ[nhds t]
        minorStateFlow prm θStar (minorEquilZ prm θStar) (minorEquilAlpha prm θStar) := by
      filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs
      exact (hmf.2.1 (Ioo_subset_Icc_self hs)).symm
    have hα : minorEquilAlpha prm θStar t .S = minorAlphaHatS prm.beta (θStar.lS t) (θStar.lI t)
        (p t .I) (u t .S) (u t .I) := by
      change (Icc 0 prm.T).indicator
        (minorBestRespControl prm θStar (minorEquilZ prm θStar) u) t .S = _
      have h1 : minorAlphaHatS prm.beta (θStar.lS t) (θStar.lI t)
          (minorEquilP prm θStar t .I) (minorEquilU prm θStar t .S)
          (minorEquilU prm θStar t .I) ∈ Icc 0 1 := hUnclamp t ht
      rw [Set.indicator_of_mem ht, minorBestRespControl_apply_S, minorBestRespS_apply,
        clamp01_eq_self (hStar.1.2.2.2.2 t ht).1, clamp01_eq_self (hZb t ht),
        minorEquilZ_def, show minorAlphaHatS prm.beta (θStar.lS t) 1
          (θStar.lI t * minorEquilP prm θStar t .I) (u t .S) (u t .I) =
          minorAlphaHatS prm.beta (θStar.lS t) (θStar.lI t) (p t .I) (u t .S) (u t .I) by
          simp only [minorAlphaHatS_def, one_mul, mul_assoc]; rfl,
        clamp01_eq_self h1]
    have hdrift : minorKfpRhs prm.beta prm.gamma prm.eta (θStar.v t) (minorEquilZ prm θStar t)
        (minorEquilAlpha prm θStar t .S)
        (minorStateFlow prm θStar (minorEquilZ prm θStar) (minorEquilAlpha prm θStar) t) =
        kfpDriftVec prm.beta prm.gamma prm.eta (p t) (u t) (θStar.lS t) (θStar.lI t)
          (θStar.v t) := by
      rw [hmf.2.1 ht]
      ext e; cases e <;>
        simp [minorKfpRhs_apply_S, minorKfpRhs_apply_I, minorKfpRhs_apply_R,
          kfpDriftVec_apply_S, kfpDriftVec_apply_I, kfpDriftVec_apply_R, hα,
          minorEquilZ_def, minorAlphaHatS_def, mul_assoc] <;> rfl
    have hd_p := hd.congr_of_eventuallyEq hEv
    rw [hdrift] at hd_p
    exact hd_p
  have hu_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt u
      (hjbDriftVec prm.beta prm.gamma prm.eta prm.cI (u t) (p t .I)
        (θStar.lS t) (θStar.lI t) (θStar.v t)) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_hasDerivAt_minorHjbSol (hStar.1.1.indicator measurableSet_Icc)
        (hStar.1.2.2.2.1.indicator measurableSet_Icc) hZm] with t ht hd
    have hdrift : minorHjbRhs prm θStar (minorEquilZ prm θStar) t (u t) =
        hjbDriftVec prm.beta prm.gamma prm.eta prm.cI (u t) (p t .I)
          (θStar.lS t) (θStar.lI t) (θStar.v t) := by
      have h1 : minorAlphaHatS prm.beta (θStar.lS t) (θStar.lI t)
          (minorEquilP prm θStar t .I) (minorEquilU prm θStar t .S)
          (minorEquilU prm θStar t .I) ∈ Icc 0 1 := hUnclamp t ht
      have hα_s : minorBestRespS prm θStar (minorEquilZ prm θStar) (u t) t =
          minorAlphaHatS prm.beta (θStar.lS t) (θStar.lI t) (p t .I) (u t .S) (u t .I) := by
        rw [minorBestRespS_apply, clamp01_eq_self (hStar.1.2.2.2.2 t ht).1,
          clamp01_eq_self (hZb t ht), minorEquilZ_def, show minorAlphaHatS prm.beta (θStar.lS t) 1
            (θStar.lI t * minorEquilP prm θStar t .I) (u t .S) (u t .I) =
            minorAlphaHatS prm.beta (θStar.lS t) (θStar.lI t) (p t .I) (u t .S) (u t .I) by
            simp only [minorAlphaHatS_def, one_mul, mul_assoc]; rfl,
          clamp01_eq_self h1]
      ext e; cases e
      · rw [minorHjbRhs_apply_S, hjbDriftVec_apply_S, hα_s,
          clamp01_eq_self (hStar.1.2.2.2.2 t ht).1, clamp01_eq_self (hZb t ht),
          clampBox_eq_self prm.hV.le (hStar.1.2.2.2.2 t ht).2.2.2, minorEquilZ_def,
          minorAlphaHatS_def]
        dsimp only [p, u]; ring
      · simp only [minorHjbRhs_apply_I, hjbDriftVec_apply_I]
      · simp only [minorHjbRhs_apply_R, hjbDriftVec_apply_R]
    have hd_u : HasDerivAt u (minorHjbRhs prm θStar (minorEquilZ prm θStar) t (u t)) t := hd
    rw [hdrift] at hd_u
    exact hd_u
  have hB_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 prm.T),
      HasDerivAt B (budgetDrift prm θStar (p t) t) t := by
    have hIntB := (intervalIntegrable_iff_integrableOn_Icc_of_le prm.hT.le).mp
      (intervalIntegrable_budgetDrift hStar.1
        ((continuousOn_minorEquilP prm θStar).aestronglyMeasurable measurableSet_Icc) hp_mem)
    exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      prm.hT.le hIntB).mpr fun t _ => by dsimp only [B, p]; rw [budgetTraj_def, budgetTraj_zero]).2
  refine ⟨⟨minorEquilP_zero prm θStar, hp_deriv⟩,
    ⟨minorEquilU_terminal prm θStar, hu_deriv⟩,
    ⟨budgetTraj_zero prm θStar p, hB_deriv⟩,
    ⟨smfePhi_terminal hInStar χ,
      ae_hasDerivAt_smfePhi_of_admissible hInStar hStar.1 hp_mem hu_mem χ⟩,
    ⟨smfePsi_initial hInStar hAdj χ,
      ae_hasDerivAt_smfePsi_of_admissible hInStar hAdj hStar.1 hp_mem hu_mem χ⟩,
    rfl, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    smfe_ae_kkt hshort hAdj hStar hInt] with t ht hkkt
  have hbStar := hStar.1.2.2.2.2 t ht
  exact kkt_box_eq_hamiltonianBoxOpt hConv (hp_mem t ht) (hu_mem t ht)
    (norm_smfePhi_minorEquil_le hStar.1 hAdj ht) (norm_smfePsi_minorEquil_le hStar.1 hAdj ht)
    χ (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t)
    hbStar.1 hbStar.2.1 hbStar.2.2.1 hbStar.2.2.2 hkkt

/-- **Interior Theorem 3.1 (`eq:smfe_control`)** in `arXiv:2609.19641`: whenever an SMFE `θ*`
under `IsShortMinorHorizon`, `IsShortAdjointHorizon`, and `IsInteriorMinorResp` takes values in
the open interior `(0, 1)^3 × (0, V)` almost everywhere on `[0, T]`, it satisfies the four
unconstrained stationarity equations `eq:smfe_control` almost everywhere on `[0, T]`. -/
theorem theorem_smfe_necessary_interior {prm : ModelParams}
    (hshort : IsShortMinorHorizon prm) (hAdj : IsShortAdjointHorizon prm)
    {θStar : PrincipalPolicy} (hStar : IsSMFE prm θStar (minorEquilP prm))
    (hInt : IsInteriorMinorResp prm θStar)
    (hInterior : ∀ᵐ t ∂volume.restrict (Icc 0 prm.T),
      θStar.lS t ∈ Ioo 0 1 ∧ θStar.lI t ∈ Ioo 0 1 ∧ θStar.lR t ∈ Ioo 0 1 ∧
        θStar.v t ∈ Ioo 0 prm.V) :
    let p := minorEquilP prm θStar
    let u := minorEquilU prm θStar
    let χ := budgetAdjoint prm θStar p
    let φ := smfePhi prm θStar p u χ
    let ψ := smfePsi prm θStar p u χ
    ∀ᵐ t ∂volume.restrict (Icc 0 prm.T),
      prm.KS * θStar.lS t + hamiltonianQ prm.beta (p t) (u t) (φ t) (ψ t) * θStar.lI t =
          (hamiltonianRHS prm (p t) χ).1 ∧
      hamiltonianQ prm.beta (p t) (u t) (φ t) (ψ t) * θStar.lS t +
          hamiltonianN prm (p t) (u t) (φ t) (ψ t) * θStar.lI t =
          (hamiltonianRHS prm (p t) χ).2 ∧
      θStar.lR t = prm.barLR - prm.mR * p t .R * χ / prm.KR ∧
      θStar.v t = prm.barV + p t .S * (φ t .S - φ t .R) / prm.Kv -
          (u t .S - u t .R) * ψ t .S / prm.Kv + prm.mv * p t .S * χ / prm.Kv := by
  filter_upwards [smfe_ae_kkt hshort hAdj hStar hInt, hInterior] with t hkkt hioo
  let p := minorEquilP prm θStar
  let u := minorEquilU prm θStar
  let χ := budgetAdjoint prm θStar p
  let φ := smfePhi prm θStar p u χ
  let ψ := smfePsi prm θStar p u χ
  let g := hamiltonianCtrlGrad prm (p t) (u t) (φ t) (ψ t) χ
    (θStar.lS t) (θStar.lI t) (θStar.lR t) (θStar.v t)
  have hzero_of_ioo {a b x gᵢ : ℝ} (hx : x ∈ Ioo a b) (hTest : ∀ y ∈ Icc a b, 0 ≤ gᵢ * (y - x)) :
      gᵢ = 0 := by
    let δ := min (x - a) (b - x)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have h1 := hTest (x + δ) ⟨by linarith [min_le_left (x - a) (b - x)],
      by linarith [min_le_right (x - a) (b - x)]⟩
    have h2 := hTest (x - δ) ⟨by linarith [min_le_left (x - a) (b - x)],
      by linarith [min_le_right (x - a) (b - x)]⟩
    have hp : 0 ≤ gᵢ * δ := by simpa only [add_sub_cancel_left] using h1
    have hn : gᵢ * δ ≤ 0 := by
      have : gᵢ * (x - δ - x) = -(gᵢ * δ) := by ring
      linarith [this ▸ h2]
    exact (mul_eq_zero.mp (le_antisymm hn hp)).resolve_right hδ.ne'
  have hlS_mem : θStar.lS t ∈ Icc 0 1 := Ioo_subset_Icc_self hioo.1
  have hlI_mem : θStar.lI t ∈ Icc 0 1 := Ioo_subset_Icc_self hioo.2.1
  have hlR_mem : θStar.lR t ∈ Icc 0 1 := Ioo_subset_Icc_self hioo.2.2.1
  have hv_mem : θStar.v t ∈ Icc 0 prm.V := Ioo_subset_Icc_self hioo.2.2.2
  have hg0 : g 0 = 0 := hzero_of_ioo hioo.1 fun y hy => by
    have h := hkkt y hy (θStar.lI t) hlI_mem (θStar.lR t) hlR_mem (θStar.v t) hv_mem
    rw [inner_hamiltonianCtrlGrad] at h
    simpa only [g, hamiltonianCtrlGrad_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_self, mul_zero, add_zero] using h
  have hg1 : g 1 = 0 := hzero_of_ioo hioo.2.1 fun y hy => by
    have h := hkkt (θStar.lS t) hlS_mem y hy (θStar.lR t) hlR_mem (θStar.v t) hv_mem
    rw [inner_hamiltonianCtrlGrad] at h
    simpa only [g, hamiltonianCtrlGrad_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_self, mul_zero, zero_add, add_zero] using h
  have hg2 : g 2 = 0 := hzero_of_ioo hioo.2.2.1 fun y hy => by
    have h := hkkt (θStar.lS t) hlS_mem (θStar.lI t) hlI_mem y hy (θStar.v t) hv_mem
    rw [inner_hamiltonianCtrlGrad] at h
    simpa only [g, hamiltonianCtrlGrad_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_self, mul_zero, zero_add, add_zero] using h
  have hg3 : g 3 = 0 := hzero_of_ioo hioo.2.2.2 fun y hy => by
    have h := hkkt (θStar.lS t) hlS_mem (θStar.lI t) hlI_mem (θStar.lR t) hlR_mem y hy
    rw [inner_hamiltonianCtrlGrad] at h
    simpa only [g, hamiltonianCtrlGrad_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_self, mul_zero, zero_add] using h
  dsimp only [g] at hg0 hg1 hg2 hg3
  rw [hamiltonianCtrlGrad_zero] at hg0
  rw [hamiltonianCtrlGrad_one] at hg1
  rw [hamiltonianCtrlGrad_two] at hg2
  rw [hamiltonianCtrlGrad_three] at hg3
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have hKR := prm.hKR.ne'; field_simp; linarith
  · have hKv := prm.hKv.ne'; field_simp; linarith

end IntegralAndPointwiseKKT

end Papers.arxiv_2609_19641
