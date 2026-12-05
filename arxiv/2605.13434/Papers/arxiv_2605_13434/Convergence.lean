module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Mahran, Artavazd Maranjyan, Peter
   Richtárik, "Rescaled Asynchronous SGD: Optimal Distributed Optimization under Data and System
   Heterogeneity", arXiv:2605.13434 (v1), https://arxiv.org/abs/2605.13434. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13434.DescentLemma
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Convergence Guarantees and Wall-Clock Time Complexities (Theorems 1–3, Corollaries 1–2)

General weighted convergence theorem (`thm:convergence-bound-general`), convergence and wall-clock
time complexity guarantees for Rescaled ASGD (`thm:r-asgd-bound`,
`corollary:r-asgd-time-complexity`) and Vanilla ASGD (`thm:v-asgd-bound`,
`corollary:v-asgd-time-complexity`) in Mahran–Maranjyan–Richtárik (`arXiv:2605.13434v1`).

## Main declarations

* `weighted_convergence_bound_mul_of_le`, `weighted_convergence_bound_mul`,
  `weighted_convergence_bound_explicit`, `weighted_convergence_bound`:
  Theorem 3 (`thm:convergence-bound-general`).
* `rasgd_convergence_bound_mul`, `rasgd_convergence_bound_explicit`, `rasgd_convergence_bound`:
  Theorem 1 (`thm:r-asgd-bound`).
* `rasgd_time_complexity_explicit`, `rasgd_time_complexity`:
  Corollary 1 (`corollary:r-asgd-time-complexity`).
* `vasgd_convergence_bound_mul`, `vasgd_convergence_bound_explicit`, `vasgd_convergence_bound`:
  Theorem 2 (`thm:v-asgd-bound`).
* `vasgd_time_complexity_explicit`, `vasgd_time_complexity`:
  Corollary 2 (`corollary:v-asgd-time-complexity`).

## Source correspondence

Compiled source `arxiv_asgd.tex` (`arXiv:2605.13434v1`):

* `\label{thm:convergence-bound-general}` (L1334–1378): `weighted_convergence_bound_explicit`,
  `weighted_convergence_bound`.
* `\label{thm:r-asgd-bound}` (L550–560, L1385–1425): `rasgd_convergence_bound_explicit`,
  `rasgd_convergence_bound`.
* `\label{corollary:r-asgd-time-complexity}` (L570–576, L1427–1463):
  `rasgd_time_complexity_explicit`, `rasgd_time_complexity`.
* `\label{thm:v-asgd-bound}` (L601–612, L1470–1503): `vasgd_convergence_bound_explicit`,
  `vasgd_convergence_bound`.
* `\label{corollary:v-asgd-time-complexity}` (L617–623, L1505–1535):
  `vasgd_time_complexity_explicit`, `vasgd_time_complexity`.

## Formalization Notes

None in the definitions and statements formalized in this module.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2605_13434

/-! ### General Weighted Convergence Theorem (Theorem 3) -/

section Theorem3

variable {n : ℕ} {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma linear_grad_bound_of_smooth {F_loc : Fin n → E → ℝ} {L_loc : Fin n → ℝ}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i))) :
    ∀ i : Fin n, ∃ C M' : ℝ, ∀ x : E, ‖gradient (F_loc i) x‖ ≤ C + M' * ‖x‖ :=
  fun i ↦ ⟨‖gradient (F_loc i) 0‖, L_loc i, fun x ↦ by
    calc ‖gradient (F_loc i) x‖
        = ‖(gradient (F_loc i) x - gradient (F_loc i) 0) + gradient (F_loc i) 0‖ := by
          rw [sub_add_cancel]
      _ ≤ L_loc i * ‖x‖ + ‖gradient (F_loc i) 0‖ := by
          simpa only [sub_zero] using
            (norm_add_le _ _).trans (add_le_add ((hsmooth i).lipschitz x 0) le_rfl)
      _ = ‖gradient (F_loc i) 0‖ + L_loc i * ‖x‖ := add_comm _ _⟩

private lemma workerStepsize_nonneg_of_cycleStepsize_pos [NeZero n] {τ w : Fin n → ℝ}
    (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    {γ_w : Fin n → ℝ} {c : ℝ} (hγ : ∀ i, γ_w i = c * w i * τ i)
    (hα_pos : 0 < cycleStepsize γ_w sched) :
    ∀ i, 0 ≤ γ_w i := by
  have hα_eq : cycleStepsize γ_w sched = c * maxTime τ := by
    have hprop := cycleStepsize_prop_weights hτ hsched hw_sum c
    rwa [show (fun i ↦ c * w i * τ i) = γ_w from funext fun i ↦ (hγ i).symm] at hprop
  have hpos := (isHarmonicPeriods_iff.mp hτ).1
  have hmax_pos : 0 < maxTime τ := maxTime_pos hpos
  have hc_pos : 0 < c := by
    rw [hα_eq] at hα_pos
    exact pos_of_mul_pos_left hα_pos hmax_pos.le
  intro i
  rw [hγ i]
  exact mul_nonneg (mul_nonneg hc_pos.le (hw_nn i)) (hpos i).le

/-- Core multiplicative form of Theorem 3 (`thm:convergence-bound-general`) under explicit
`L ≤ maxSmooth L_loc`. Valid even when `L = 0`, `L_max = 0`, or `ρ = 0`. -/
theorem weighted_convergence_bound_mul_of_le [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ w : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    {γ_w : Fin n → ℝ} {c : ℝ} (hγ : ∀ i, γ_w i = c * w i * τ i) (F_loc : Fin n → E → ℝ)
    (L_loc : Fin n → ℝ) (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ)
    {σ L ζ ρ : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t))
    (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : TauCeti.HasLipschitzGrad L (weightedObj w F_loc) (gradient (weightedObj w F_loc)))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hL_le : L ≤ maxSmooth L_loc)
    (hbdd : BddBelow (Set.range (weightedObj w F_loc)))
    (hHet : BoundedHeterogeneity F_loc (weightedObj w F_loc) ζ ρ)
    (hα_pos : 0 < cycleStepsize γ_w sched) (hα_mul : 6 * L * cycleStepsize γ_w sched ≤ 1)
    (hγ_max_mul : 5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ * maxStepsize γ_w ≤ 1)
    {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        ∫ ω, ‖gradient (weightedObj w F_loc) (cycleIterate (cycleLen_pos hτ) sched γ_w
          (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2 ∂μ ≤
      4 * optimalityGap (weightedObj w F_loc) x₀ / (cycleStepsize γ_w sched * (M : ℝ)) +
        6 * (sumSqStepsize γ_w sched / cycleStepsize γ_w sched) * L * σ ^ 2 +
        10 * (sumSqStepsize γ_w sched / cycleStepsize γ_w sched) ^ 2 *
          (cycleLen τ : ℝ) ^ 2 * maxSmooth L_loc ^ 2 * (σ ^ 2 + ζ ^ 2) := by
  let hK := cycleLen_pos hτ
  let K := cycleLen τ
  let F := weightedObj w F_loc
  let α := cycleStepsize γ_w sched
  let A := sumSqStepsize γ_w sched
  let L_max := maxSmooth L_loc
  let G : ℝ := (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, ∫ ω, ‖gradient F
    (cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m)‖ ^ 2 ∂μ
  have hdiff : ∀ i, Differentiable ℝ (F_loc i) := fun i x ↦
    ((hsmooth i).hasFDerivAt x).differentiableAt
  have hγ_nn : ∀ i, 0 ≤ γ_w i :=
    workerStepsize_nonneg_of_cycleStepsize_pos hτ hsched hw_nn hw_sum hγ hα_pos
  have hL8 := near_stationarity_abstract_bias_mul hτ hsched hw_sum hγ F_loc hdiff
    (linear_grad_bound_of_smooth hsmooth) g D x₀ ξ hξ hξ_indep hξ_law hg_meas hUnb hVar
    hF hbdd hα_pos hα_mul hM
  have hHet' := boundedHeterogeneity_iff.mp hHet
  have hρ_nn : 0 ≤ ρ := hHet'.2.1
  have hL_max_nn : 0 ≤ L_max := maxSmooth_nonneg fun i ↦ (hsmooth i).nonneg
  have hmax_nn : 0 ≤ maxStepsize γ_w := (hγ_nn 0).trans (le_maxStepsize γ_w 0)
  have hγ_max_2 : 2 * (K : ℝ) * L * ρ * maxStepsize γ_w ≤ 1 := by
    have h2 : 2 * (K : ℝ) * L * ρ * maxStepsize γ_w ≤
        5 * (K : ℝ) * L_max * ρ * maxStepsize γ_w := by
      have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have hKL : 2 * (K : ℝ) * L ≤ 5 * (K : ℝ) * L_max := by
        nlinarith [hF.nonneg]
      calc 2 * (K : ℝ) * L * ρ * maxStepsize γ_w
          = (2 * (K : ℝ) * L) * (ρ * maxStepsize γ_w) := by ring
        _ ≤ (5 * (K : ℝ) * L_max) * (ρ * maxStepsize γ_w) :=
            mul_le_mul_of_nonneg_right hKL (mul_nonneg hρ_nn hmax_nn)
        _ = 5 * (K : ℝ) * L_max * ρ * maxStepsize γ_w := by ring
    exact h2.trans hγ_max_mul
  have hL6 := sum_integral_norm_cycleBias_sq_le hK sched hγ_nn F_loc L_loc F g D x₀ ξ hξ
    hξ_indep hξ_law hg_meas hUnb hVar hF hsmooth hHet hγ_max_2 M
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hsum_G : ∑ m ∈ Finset.range M, ∫ ω, ‖gradient F
      (cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m)‖ ^ 2 ∂μ = (M : ℝ) * G := by
    dsimp [G]
    rw [← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
  have hB_avg : (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, ∫ ω, ‖cycleBias hK sched γ_w F_loc
      (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ ≤
      2 * A ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2) +
        4 * A ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * ρ ^ 2 * G := by
    have hmul := mul_le_mul_of_nonneg_left hL6 (inv_nonneg.mpr hM_pos.le)
    rw [hsum_G] at hmul
    refine hmul.trans_eq ?_
    field_simp [hM_ne]
    ring
  have hcoeff_bd : 2 / α ^ 2 + 3 * L / α ≤ 5 / (2 * α ^ 2) := by
    have hnum : 4 + 6 * L * α ≤ 5 := by linarith
    have hden : 0 < 2 * α ^ 2 := by positivity
    calc 2 / α ^ 2 + 3 * L / α
        = (4 + 6 * L * α) / (2 * α ^ 2) := by field_simp [hα_ne]; ring
      _ ≤ 5 / (2 * α ^ 2) := div_le_div_of_nonneg_right hnum hden.le
  have hB_nn : 0 ≤ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, ∫ ω, ‖cycleBias hK sched γ_w F_loc
      (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ :=
    mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _)
  have hcomb1 : (2 / α ^ 2 + 3 * L / α) * ((M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, ∫ ω,
      ‖cycleBias hK sched γ_w F_loc (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ) ≤
      (5 / (2 * α ^ 2)) * (2 * A ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2) +
        4 * A ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * ρ ^ 2 * G) := by
    calc (2 / α ^ 2 + 3 * L / α) * ((M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, _)
        ≤ (5 / (2 * α ^ 2)) * ((M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, _) :=
          mul_le_mul_of_nonneg_right hcoeff_bd hB_nn
      _ ≤ (5 / (2 * α ^ 2)) * _ :=
          mul_le_mul_of_nonneg_left hB_avg (by positivity)
  have hA_nn : 0 ≤ A := by
    rw [show A = sumSqStepsize γ_w sched from rfl, sumSqStepsize_def]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hA_div_le : A / α ≤ maxStepsize γ_w := by
    have hA_le := sumSqStepsize_le_maxStepsize_mul_cycleStepsize hγ_nn sched
    exact (div_le_iff₀ hα_pos).mpr hA_le
  have hG_nn : 0 ≤ G := mul_nonneg (inv_nonneg.mpr hM_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hcontr : (5 / (2 * α ^ 2)) * (4 * A ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * ρ ^ 2 * G) ≤
      1 / 2 * G := by
    have hprod_le : 0 ≤ (K : ℝ) * L_max * ρ * (A / α) ∧
        (K : ℝ) * L_max * ρ * (A / α) ≤ 1 / 5 := by
      refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg K) hL_max_nn) hρ_nn)
        (div_nonneg hA_nn hα_pos.le), ?_⟩
      calc (K : ℝ) * L_max * ρ * (A / α)
          ≤ (K : ℝ) * L_max * ρ * maxStepsize γ_w :=
            mul_le_mul_of_nonneg_left hA_div_le (by positivity)
        _ ≤ 1 / 5 := by linarith
    have hsq_le : ((K : ℝ) * L_max * ρ * (A / α)) ^ 2 ≤ 1 / 25 := by nlinarith
    have heq : (5 / (2 * α ^ 2)) * (4 * A ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * ρ ^ 2 * G) =
        10 * ((K : ℝ) * L_max * ρ * (A / α)) ^ 2 * G := by
      field_simp [hα_ne]; ring
    rw [heq]
    nlinarith
  have hexp_bias : (5 / (2 * α ^ 2)) *
      (2 * A ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2)) =
      5 * (A / α) ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2) := by
    field_simp [hα_ne]
  have hmid : G ≤ 2 * (optimalityGap F x₀ / (α * (M : ℝ))) + 3 * ((A / α) * L * σ ^ 2) +
      5 * ((A / α) ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2)) + 1 / 2 * G := by
    have hL8' : G ≤ 2 * (optimalityGap F x₀ / (α * (M : ℝ))) + 3 * ((A / α) * L * σ ^ 2) +
        (2 / α ^ 2 + 3 * L / α) * ((M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, ∫ ω,
          ‖cycleBias hK sched γ_w F_loc (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ) := by
      have heq0 : 2 * optimalityGap F x₀ / (α * (M : ℝ)) =
          2 * (optimalityGap F x₀ / (α * (M : ℝ))) := by ring
      have heq1 : 3 * A * L * σ ^ 2 / α = 3 * ((A / α) * L * σ ^ 2) := by ring
      have heq2 : (2 / α ^ 2 + 3 * L / α) * (M : ℝ)⁻¹ *
          ∑ m ∈ Finset.range M, ∫ ω, ‖cycleBias hK sched γ_w F_loc
            (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ =
          (2 / α ^ 2 + 3 * L / α) * ((M : ℝ)⁻¹ *
            ∑ m ∈ Finset.range M, ∫ ω, ‖cycleBias hK sched γ_w F_loc
              (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ) := by ring
      dsimp only [G]
      linarith
    have hrw : (5 / (2 * α ^ 2)) *
        (2 * A ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2) +
          4 * A ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * ρ ^ 2 * G) =
        5 * ((A / α) ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2)) +
          (5 / (2 * α ^ 2)) * (4 * A ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * ρ ^ 2 * G) := by
      rw [mul_add, hexp_bias]; ring
    rw [hrw] at hcomb1
    linarith
  have hfin : G ≤ 4 * (optimalityGap F x₀ / (α * (M : ℝ))) + 6 * ((A / α) * L * σ ^ 2) +
      10 * ((A / α) ^ 2 * (K : ℝ) ^ 2 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2)) := by
    linarith
  exact hfin.trans_eq (by ring)

/-- Core multiplicative form of Theorem 3 (`thm:convergence-bound-general`) using
`IsMinimalSmoothness L (weightedObj w F_loc)`. -/
theorem weighted_convergence_bound_mul [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ w : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    {γ_w : Fin n → ℝ} {c : ℝ} (hγ : ∀ i, γ_w i = c * w i * τ i) (F_loc : Fin n → E → ℝ)
    (L_loc : Fin n → ℝ) (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ)
    {σ L ζ ρ : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t))
    (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : IsMinimalSmoothness L (weightedObj w F_loc))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hbdd : BddBelow (Set.range (weightedObj w F_loc)))
    (hHet : BoundedHeterogeneity F_loc (weightedObj w F_loc) ζ ρ)
    (hα_pos : 0 < cycleStepsize γ_w sched) (hα_mul : 6 * L * cycleStepsize γ_w sched ≤ 1)
    (hγ_max_mul : 5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ * maxStepsize γ_w ≤ 1)
    {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        ∫ ω, ‖gradient (weightedObj w F_loc) (cycleIterate (cycleLen_pos hτ) sched γ_w
          (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2 ∂μ ≤
      4 * optimalityGap (weightedObj w F_loc) x₀ / (cycleStepsize γ_w sched * (M : ℝ)) +
        6 * (sumSqStepsize γ_w sched / cycleStepsize γ_w sched) * L * σ ^ 2 +
        10 * (sumSqStepsize γ_w sched / cycleStepsize γ_w sched) ^ 2 *
          (cycleLen τ : ℝ) ^ 2 * maxSmooth L_loc ^ 2 * (σ ^ 2 + ζ ^ 2) :=
  weighted_convergence_bound_mul_of_le hτ hsched hw_nn hw_sum hγ F_loc L_loc g D x₀ ξ hξ
    hξ_indep hξ_law hg_meas hUnb hVar hF.hasLipschitzGrad hsmooth
    (hF.le_maxSmooth_of_weightedObj hw_nn hw_sum hsmooth) hbdd hHet hα_pos hα_mul hγ_max_mul hM

/-- Explicit-constants `(4, 6, 10)` division form of Theorem 3 (`thm:convergence-bound-general`). -/
theorem weighted_convergence_bound_explicit [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ w : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    {γ_w : Fin n → ℝ} {c : ℝ} (hγ : ∀ i, γ_w i = c * w i * τ i) (F_loc : Fin n → E → ℝ)
    (L_loc : Fin n → ℝ) (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ)
    {σ L ζ ρ : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t))
    (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : IsMinimalSmoothness L (weightedObj w F_loc))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hbdd : BddBelow (Set.range (weightedObj w F_loc)))
    (hHet : BoundedHeterogeneity F_loc (weightedObj w F_loc) ζ ρ)
    (hγ_max_pos : 0 < maxStepsize γ_w)
    (hγ_max_le : maxStepsize γ_w ≤ 1 / (5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ))
    (hα_pos : 0 < cycleStepsize γ_w sched) (hα_le : cycleStepsize γ_w sched ≤ 1 / (6 * L))
    {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        ∫ ω, ‖gradient (weightedObj w F_loc) (cycleIterate (cycleLen_pos hτ) sched γ_w
          (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2 ∂μ ≤
      4 * optimalityGap (weightedObj w F_loc) x₀ / (cycleStepsize γ_w sched * (M : ℝ)) +
        6 * (sumSqStepsize γ_w sched / cycleStepsize γ_w sched) * L * σ ^ 2 +
        10 * (sumSqStepsize γ_w sched / cycleStepsize γ_w sched) ^ 2 *
          (cycleLen τ : ℝ) ^ 2 * maxSmooth L_loc ^ 2 * (σ ^ 2 + ζ ^ 2) := by
  have h6L : 0 < 6 * L := by
    by_contra hle
    have := div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.mp hle)
    linarith
  have hα_mul : 6 * L * cycleStepsize γ_w sched ≤ 1 := by
    calc 6 * L * cycleStepsize γ_w sched
        ≤ 6 * L * (1 / (6 * L)) := mul_le_mul_of_nonneg_left hα_le h6L.le
      _ = 1 := mul_one_div_cancel h6L.ne'
  have h5K : 0 < 5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ := by
    by_contra hle
    have := div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.mp hle)
    linarith
  have hγ_max_mul : 5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ * maxStepsize γ_w ≤ 1 := by
    calc 5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ * maxStepsize γ_w
        ≤ 5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ *
            (1 / (5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ)) :=
          mul_le_mul_of_nonneg_left hγ_max_le h5K.le
      _ = 1 := mul_one_div_cancel h5K.ne'
  exact weighted_convergence_bound_mul hτ hsched hw_nn hw_sum hγ F_loc L_loc g D x₀ ξ hξ
    hξ_indep hξ_law hg_meas hUnb hVar hF hsmooth hbdd hHet hα_pos hα_mul hγ_max_mul hM

/-- Theorem 3 (`thm:convergence-bound-general`): convergence to an arbitrary convex combination
`F = ∑ i, w_i F_i` under proportional stepsizes `γ_i = c w_i τ_i`. -/
theorem weighted_convergence_bound [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ w : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    {γ_w : Fin n → ℝ} {c : ℝ} (hγ : ∀ i, γ_w i = c * w i * τ i) (F_loc : Fin n → E → ℝ)
    (L_loc : Fin n → ℝ) (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ)
    {σ L ζ ρ : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t))
    (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : IsMinimalSmoothness L (weightedObj w F_loc))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hbdd : BddBelow (Set.range (weightedObj w F_loc)))
    (hHet : BoundedHeterogeneity F_loc (weightedObj w F_loc) ζ ρ)
    (hγ_max_pos : 0 < maxStepsize γ_w)
    (hγ_max_le : maxStepsize γ_w ≤ 1 / (5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ))
    (hα_pos : 0 < cycleStepsize γ_w sched) (hα_le : cycleStepsize γ_w sched ≤ 1 / (6 * L))
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
          ∫ ω, ‖gradient (weightedObj w F_loc) (cycleIterate (cycleLen_pos hτ) sched γ_w
            (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2 ∂μ ≤
        c₀ * (optimalityGap (weightedObj w F_loc) x₀ / (cycleStepsize γ_w sched * (M : ℝ))) +
          c₁ * (sumSqStepsize γ_w sched / cycleStepsize γ_w sched) * L * σ ^ 2 +
          c₂ * (sumSqStepsize γ_w sched / cycleStepsize γ_w sched) ^ 2 *
            (cycleLen τ : ℝ) ^ 2 * maxSmooth L_loc ^ 2 * (σ ^ 2 + ζ ^ 2) := by
  refine ⟨4, 6, 10, by norm_num, by norm_num, by norm_num, ?_⟩
  have h := weighted_convergence_bound_explicit hτ hsched hw_nn hw_sum hγ F_loc L_loc g D x₀ ξ
    hξ hξ_indep hξ_law hg_meas hUnb hVar hF hsmooth hbdd hHet hγ_max_pos hγ_max_le hα_pos
    hα_le hM
  refine h.trans_eq (by ring)

end Theorem3

/-! ### Convergence and Time Complexity for Rescaled ASGD (Theorem 1 & Corollary 1) -/

section Theorem1AndCorollary1

variable {n : ℕ} {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

private lemma pos_of_optimalityGap_pos {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [CompleteSpace E'] {F : E' → ℝ} {L : ℝ} {x₀ : E'}
    (hF : TauCeti.HasLipschitzGrad L F (gradient F)) (hbdd : BddBelow (Set.range F))
    (hΔ : 0 < optimalityGap F x₀) :
    0 < L := by
  by_contra hle
  have hL0 : L = 0 := le_antisymm (not_lt.mp hle) hF.nonneg
  have hzero : ∀ x : E', gradient F x = 0 := fun x ↦ by
    by_contra hne
    obtain ⟨lb, hlb⟩ := hbdd
    have hn_pos : 0 < ‖gradient F x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    let t : ℝ := (F x - lb + 1) / ‖gradient F x‖ ^ 2
    have hlb_x : lb ≤ F x := hlb ⟨x, rfl⟩
    have ht_pos : 0 < t := by positivity
    let y : E' := x - t • gradient F x
    have hlip := hF.apply_le_add_inner_add_div_norm_sq x y
    rw [hL0, zero_div, zero_mul, add_zero] at hlip
    have hyx : y - x = (-t) • gradient F x := by dsimp [y]; rw [sub_sub_cancel_left, neg_smul]
    rw [hyx, inner_smul_right, real_inner_self_eq_norm_sq] at hlip
    have hmul_eq : (-t) * ‖gradient F x‖ ^ 2 = -(F x - lb + 1) := by
      dsimp [t]; field_simp [hn_pos.ne']
    have hFy_lt : F y < lb := by linarith
    exact absurd (hlb ⟨y, rfl⟩) (not_le.mpr hFy_lt)
  have hconst : ∀ x : E', F x = F x₀ := fun x ↦ by
    have h1 := hF.apply_le_add_inner_add_div_norm_sq x₀ x
    have h2 := hF.apply_le_add_inner_add_div_norm_sq x x₀
    rw [hzero x₀, inner_zero_left, hL0, zero_div, zero_mul, add_zero, add_zero] at h1
    rw [hzero x, inner_zero_left, hL0, zero_div, zero_mul, add_zero, add_zero] at h2
    linarith
  have hsInf : sInf (Set.range F) = F x₀ := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨x₀, rfl⟩
    · refine le_csInf ⟨F x₀, x₀, rfl⟩ fun y ⟨x, hx⟩ ↦ ?_
      rw [← hx, hconst x]
  rw [optimalityGap_def, hsInf, sub_self] at hΔ
  exact lt_irrefl 0 hΔ

/-- Multiplicative stepsize form of Theorem 1 (`thm:r-asgd-bound`) with explicit constants
`(4, 6, 10)`, valid even when `L = 0`, `L_max = 0`, or `ρ = 0`. -/
theorem rasgd_convergence_bound_mul [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ L ζ ρ γ : ℝ} (x₀ : E)
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : IsMinimalSmoothness L (uniformObj n F_loc))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hbdd : BddBelow (Set.range (uniformObj n F_loc)))
    (hHet : BoundedHeterogeneity F_loc (uniformObj n F_loc) ζ ρ)
    (hγ_pos : 0 < γ) (hγ_L : 6 * L * harmonicMeanTime τ * γ ≤ 1)
    (hγ_max : 5 * maxSmooth L_loc * ρ * maxTime τ * γ ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        ∫ ω, ‖gradient (uniformObj n F_loc) (cycleIterate (cycleLen_pos hτ) sched
          (rescaledStepsize τ γ) (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2 ∂μ ≤
      4 * optimalityGap (uniformObj n F_loc) x₀ / (γ * harmonicMeanTime τ * (M : ℝ)) +
        6 * γ * arithMeanTime τ * L * σ ^ 2 / (cycleLen τ : ℝ) +
        10 * γ ^ 2 * arithMeanTime τ ^ 2 * maxSmooth L_loc ^ 2 * (σ ^ 2 + ζ ^ 2) := by
  let w : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  let c : ℝ := γ * harmonicMeanTime τ / maxTime τ
  have hpos := (isHarmonicPeriods_iff.mp hτ).1
  have hmax_pos : 0 < maxTime τ := maxTime_pos hpos
  have hH_pos : 0 < harmonicMeanTime τ := harmonicMeanTime_pos hpos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hK_pos : (0 : ℝ) < (cycleLen τ : ℝ) := Nat.cast_pos.mpr (cycleLen_pos hτ)
  have hw_nn : ∀ i : Fin n, 0 ≤ w i := fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)
  have hw_sum : ∑ i : Fin n, w i = 1 := by simp [w, hn_ne]
  have hγ_rep : ∀ i, rescaledStepsize τ γ i = c * w i * τ i := fun i ↦ by
    rw [rescaledStepsize_apply]
    dsimp [c, w]
    field_simp [hn_ne, hmax_pos.ne']
  have hα_eq : cycleStepsize (rescaledStepsize τ γ) sched = γ * harmonicMeanTime τ :=
    cycleStepsize_rescaled hτ hsched γ
  have hA_eq : sumSqStepsize (rescaledStepsize τ γ) sched =
      γ ^ 2 * harmonicMeanTime τ * arithMeanTime τ / (cycleLen τ : ℝ) :=
    sumSqStepsize_rescaled hτ hsched γ
  have hmax_eq : maxStepsize (rescaledStepsize τ γ) = γ * maxTime τ / (cycleLen τ : ℝ) :=
    maxStepsize_rescaled hτ hγ_pos.le
  have hα_pos : 0 < cycleStepsize (rescaledStepsize τ γ) sched := by
    rw [hα_eq]; exact mul_pos hγ_pos hH_pos
  have hα_mul : 6 * L * cycleStepsize (rescaledStepsize τ γ) sched ≤ 1 := by
    rw [hα_eq]; linarith
  have hγ_max_mul : 5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ *
      maxStepsize (rescaledStepsize τ γ) ≤ 1 := by
    rw [hmax_eq]
    have heq : 5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ *
        (γ * maxTime τ / (cycleLen τ : ℝ)) =
        5 * maxSmooth L_loc * ρ * maxTime τ * γ := by
      field_simp [hK_pos.ne']
    rw [heq]
    exact hγ_max
  rw [uniformObj_def n F_loc] at hF hbdd hHet
  have hthm3 := weighted_convergence_bound_mul hτ hsched hw_nn hw_sum hγ_rep F_loc L_loc g D
    x₀ ξ hξ hξ_indep hξ_law hg_meas hUnb hVar hF hsmooth hbdd hHet hα_pos hα_mul
    hγ_max_mul hM
  rw [← uniformObj_def n F_loc, hα_eq, hA_eq] at hthm3
  have hdiv_eq : (γ ^ 2 * harmonicMeanTime τ * arithMeanTime τ / (cycleLen τ : ℝ)) /
      (γ * harmonicMeanTime τ) = γ * arithMeanTime τ / (cycleLen τ : ℝ) := by
    field_simp [hγ_pos.ne', hH_pos.ne', hK_pos.ne']
  rw [hdiv_eq] at hthm3
  refine hthm3.trans_eq ?_
  field_simp [hK_pos.ne']

/-- Explicit-constants `(4, 6, 10)` division form of Theorem 1 (`thm:r-asgd-bound`). -/
theorem rasgd_convergence_bound_explicit [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ L ζ ρ γ : ℝ} (x₀ : E)
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : IsMinimalSmoothness L (uniformObj n F_loc))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hbdd : BddBelow (Set.range (uniformObj n F_loc)))
    (hHet : BoundedHeterogeneity F_loc (uniformObj n F_loc) ζ ρ)
    (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (6 * L * harmonicMeanTime τ))
      (1 / (5 * maxSmooth L_loc * ρ * maxTime τ)))
    {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        ∫ ω, ‖gradient (uniformObj n F_loc) (cycleIterate (cycleLen_pos hτ) sched
          (rescaledStepsize τ γ) (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2 ∂μ ≤
      4 * optimalityGap (uniformObj n F_loc) x₀ / (γ * harmonicMeanTime τ * (M : ℝ)) +
        6 * γ * arithMeanTime τ * L * σ ^ 2 / (cycleLen τ : ℝ) +
        10 * γ ^ 2 * arithMeanTime τ ^ 2 * maxSmooth L_loc ^ 2 * (σ ^ 2 + ζ ^ 2) := by
  have h1 : γ ≤ 1 / (6 * L * harmonicMeanTime τ) := hγ_le.trans (min_le_left _ _)
  have h2 : γ ≤ 1 / (5 * maxSmooth L_loc * ρ * maxTime τ) := hγ_le.trans (min_le_right _ _)
  have h6L : 0 < 6 * L * harmonicMeanTime τ := by
    by_contra hle
    have := div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.mp hle)
    linarith
  have h5L : 0 < 5 * maxSmooth L_loc * ρ * maxTime τ := by
    by_contra hle
    have := div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.mp hle)
    linarith
  have hγ_L : 6 * L * harmonicMeanTime τ * γ ≤ 1 := by
    calc 6 * L * harmonicMeanTime τ * γ
        ≤ 6 * L * harmonicMeanTime τ * (1 / (6 * L * harmonicMeanTime τ)) :=
          mul_le_mul_of_nonneg_left h1 h6L.le
      _ = 1 := mul_one_div_cancel h6L.ne'
  have hγ_max : 5 * maxSmooth L_loc * ρ * maxTime τ * γ ≤ 1 := by
    calc 5 * maxSmooth L_loc * ρ * maxTime τ * γ
        ≤ 5 * maxSmooth L_loc * ρ * maxTime τ * (1 / (5 * maxSmooth L_loc * ρ * maxTime τ)) :=
          mul_le_mul_of_nonneg_left h2 h5L.le
      _ = 1 := mul_one_div_cancel h5L.ne'
  exact rasgd_convergence_bound_mul hτ hsched F_loc L_loc g D x₀ ξ hξ hξ_indep hξ_law
    hg_meas hUnb hVar hF hsmooth hbdd hHet hγ_pos hγ_L hγ_max hM

/-- Theorem 1 (`thm:r-asgd-bound`): convergence of Rescaled ASGD to stationary points of the
equal-weighted global objective `F = uniformObj n F_loc`. -/
theorem rasgd_convergence_bound [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ L ζ ρ γ : ℝ} (x₀ : E)
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : IsMinimalSmoothness L (uniformObj n F_loc))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hbdd : BddBelow (Set.range (uniformObj n F_loc)))
    (hHet : BoundedHeterogeneity F_loc (uniformObj n F_loc) ζ ρ)
    (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (6 * L * harmonicMeanTime τ))
      (1 / (5 * maxSmooth L_loc * ρ * maxTime τ)))
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
          ∫ ω, ‖gradient (uniformObj n F_loc) (cycleIterate (cycleLen_pos hτ) sched
            (rescaledStepsize τ γ) (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2 ∂μ ≤
        c₀ * (optimalityGap (uniformObj n F_loc) x₀ / (γ * harmonicMeanTime τ * (M : ℝ))) +
          c₁ * (γ * arithMeanTime τ * L * σ ^ 2 / (cycleLen τ : ℝ)) +
          c₂ * γ ^ 2 * arithMeanTime τ ^ 2 * maxSmooth L_loc ^ 2 * (σ ^ 2 + ζ ^ 2) := by
  refine ⟨4, 6, 10, by norm_num, by norm_num, by norm_num, ?_⟩
  have h := rasgd_convergence_bound_explicit hτ hsched F_loc L_loc g D x₀ ξ hξ hξ_indep hξ_law
    hg_meas hUnb hVar hF hsmooth hbdd hHet hγ_pos hγ_le hM
  refine h.trans_eq (by ring)

private def rasgdOptGamma [NeZero n] (τ : Fin n → ℝ) (σ L L_max ζ ρ ε : ℝ) : ℝ :=
  let K := (cycleLen τ : ℝ)
  let R := max (24 * L * σ ^ 2 * arithMeanTime τ / (ε * K))
    (max (Real.sqrt 40 * L_max * arithMeanTime τ * Real.sqrt (σ ^ 2 + ζ ^ 2) / Real.sqrt ε)
      (max (5 * L_max * ρ * maxTime τ) (6 * L * harmonicMeanTime τ)))
  R⁻¹

private def rasgdOptCycles [NeZero n] (τ : Fin n → ℝ) (Δ σ L L_max ζ ρ ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (8 * Δ / (ε * rasgdOptGamma τ σ L L_max ζ ρ ε * harmonicMeanTime τ)))

private lemma rasgdOpt_bounds [NeZero n] {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    {Δ σ L L_max ζ ρ ε : ℝ} (hΔ : 0 ≤ Δ) (hL : 0 < L)
    (hL_le : L ≤ L_max) (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    let γ := rasgdOptGamma τ σ L L_max ζ ρ ε
    let M := rasgdOptCycles τ Δ σ L L_max ζ ρ ε
    let T1 := (Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * arithMeanTime τ
    let T2 := (Δ * L_max * Real.sqrt (σ ^ 2 + ζ ^ 2) / (ε ^ (3 / 2 : ℝ))) *
      (maxTime τ / harmonicMeanTime τ) * arithMeanTime τ
    let T3 := (Δ * L_max * ρ / ε) * (maxTime τ / harmonicMeanTime τ) * maxTime τ
    let T4 := (Δ * L / ε) * maxTime τ
    0 < γ ∧ 6 * L * harmonicMeanTime τ * γ ≤ 1 ∧ 5 * L_max * ρ * maxTime τ * γ ≤ 1 ∧
      (0 < ρ → γ ≤ min (1 / (6 * L * harmonicMeanTime τ)) (1 / (5 * L_max * ρ * maxTime τ))) ∧
      1 ≤ M ∧
      4 * Δ / (γ * harmonicMeanTime τ * (M : ℝ)) +
        6 * γ * arithMeanTime τ * L * σ ^ 2 / (cycleLen τ : ℝ) +
        10 * γ ^ 2 * arithMeanTime τ ^ 2 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2) ≤ ε ∧
      (M : ℝ) * maxTime τ ≤
        maxTime τ + 192 * T1 + 8 * Real.sqrt 40 * T2 + 40 * T3 + 48 * T4 := by
  intro γ M T1 T2 T3 T4
  have hpos := (isHarmonicPeriods_iff.mp hτ).1
  have hH_pos : 0 < harmonicMeanTime τ := harmonicMeanTime_pos hpos
  have hA_pos : 0 < arithMeanTime τ := arithMeanTime_pos hpos
  have hmax_pos : 0 < maxTime τ := maxTime_pos hpos
  have hK_pos : (0 : ℝ) < (cycleLen τ : ℝ) := Nat.cast_pos.mpr (cycleLen_pos hτ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hLmax_pos : 0 < L_max := hL.trans_le hL_le
  let A1 := 24 * L * σ ^ 2 * arithMeanTime τ / (ε * (cycleLen τ : ℝ))
  let A2 := Real.sqrt 40 * L_max * arithMeanTime τ * Real.sqrt (σ ^ 2 + ζ ^ 2) / Real.sqrt ε
  let A3 := 5 * L_max * ρ * maxTime τ
  let A4 := 6 * L * harmonicMeanTime τ
  let R := max A1 (max A2 (max A3 A4))
  have hA1_nn : 0 ≤ A1 := by dsimp [A1]; positivity
  have hA2_nn : 0 ≤ A2 := by dsimp [A2]; positivity
  have hA3_nn : 0 ≤ A3 := by dsimp [A3]; positivity
  have hA4_pos : 0 < A4 := by dsimp [A4]; positivity
  have hR_pos : 0 < R := lt_of_lt_of_le hA4_pos ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hγ_eq : γ = R⁻¹ := rfl
  have hγ_pos : 0 < γ := inv_pos.mpr hR_pos
  have hA1_le : A1 ≤ R := le_max_left _ _
  have hA2_le : A2 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hA3_le : A3 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA4_le : A4 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hγ_L : 6 * L * harmonicMeanTime τ * γ ≤ 1 := by
    rw [hγ_eq, ← div_eq_mul_inv]
    exact (div_le_one hR_pos).mpr hA4_le
  have hγ_max : 5 * L_max * ρ * maxTime τ * γ ≤ 1 := by
    rw [hγ_eq, ← div_eq_mul_inv]
    exact (div_le_one hR_pos).mpr hA3_le
  have hdiv_min : 0 < ρ →
      γ ≤ min (1 / (6 * L * harmonicMeanTime τ)) (1 / (5 * L_max * ρ * maxTime τ)) := by
    intro hρ_pos
    have hA3_pos : 0 < A3 := by dsimp [A3]; positivity
    exact le_min (by rw [one_div, hγ_eq]; exact inv_anti₀ hA4_pos hA4_le)
      (by rw [one_div, hγ_eq]; exact inv_anti₀ hA3_pos hA3_le)
  let x := 8 * Δ / (ε * γ * harmonicMeanTime τ)
  have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hx_le_M : x ≤ (M : ℝ) :=
    (Nat.le_ceil x).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hM_le : (M : ℝ) ≤ 1 + x := by
    by_cases hx0 : x = 0
    · have hceil0 : Nat.ceil x = 0 := Nat.ceil_eq_zero.mpr (le_of_eq hx0)
      have hM1 : M = 1 := by
        dsimp [M, rasgdOptCycles]
        change max 1 (Nat.ceil x) = 1
        rw [hceil0]
        decide
      rw [hM1, Nat.cast_one, hx0, add_zero]
    · have hx_pos : 0 < x := lt_of_le_of_ne hx_nn (Ne.symm hx0)
      have hceil_pos : 1 ≤ Nat.ceil x := Nat.ceil_pos.mpr hx_pos
      have hM_eq : M = Nat.ceil x := max_eq_right hceil_pos
      have hlt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nn
      rw [hM_eq]
      linarith
  have hT0 : 4 * Δ / (γ * harmonicMeanTime τ * (M : ℝ)) ≤ ε / 2 := by
    have hmul : 8 * Δ ≤ ε * (γ * harmonicMeanTime τ * (M : ℝ)) := by
      have hden_pos : 0 < ε * γ * harmonicMeanTime τ := by positivity
      have hx' := (div_le_iff₀ hden_pos).mp hx_le_M
      linarith
    have hden2 : 0 < 2 * (γ * harmonicMeanTime τ * (M : ℝ)) := by positivity
    calc 4 * Δ / (γ * harmonicMeanTime τ * (M : ℝ))
        = (8 * Δ) / (2 * (γ * harmonicMeanTime τ * (M : ℝ))) := by
          field_simp [hγ_pos.ne', hH_pos.ne', hM_pos.ne']; ring
      _ ≤ (ε * (γ * harmonicMeanTime τ * (M : ℝ))) / (2 * (γ * harmonicMeanTime τ * (M : ℝ))) :=
          div_le_div_of_nonneg_right hmul hden2.le
      _ = ε / 2 := by field_simp [hγ_pos.ne', hH_pos.ne', hM_pos.ne']
  have hT1 : 6 * γ * arithMeanTime τ * L * σ ^ 2 / (cycleLen τ : ℝ) ≤ ε / 4 := by
    have hmul : A1 * γ ≤ 1 := by
      rw [hγ_eq, ← div_eq_mul_inv]
      exact (div_le_one hR_pos).mpr hA1_le
    have hεK : 0 < ε * (cycleLen τ : ℝ) := by positivity
    have hmul' : 24 * L * σ ^ 2 * arithMeanTime τ * γ ≤ ε * (cycleLen τ : ℝ) := by
      calc 24 * L * σ ^ 2 * arithMeanTime τ * γ
          = (A1 * (ε * (cycleLen τ : ℝ))) * γ := by
            dsimp [A1]; field_simp [hε.ne', hK_pos.ne']
        _ = (A1 * γ) * (ε * (cycleLen τ : ℝ)) := by ring
        _ ≤ 1 * (ε * (cycleLen τ : ℝ)) := mul_le_mul_of_nonneg_right hmul hεK.le
        _ = ε * (cycleLen τ : ℝ) := one_mul _
    calc 6 * γ * arithMeanTime τ * L * σ ^ 2 / (cycleLen τ : ℝ)
        = (24 * L * σ ^ 2 * arithMeanTime τ * γ) / (4 * (cycleLen τ : ℝ)) := by
          field_simp [hK_pos.ne']; ring
      _ ≤ (ε * (cycleLen τ : ℝ)) / (4 * (cycleLen τ : ℝ)) :=
          div_le_div_of_nonneg_right hmul' (by positivity)
      _ = ε / 4 := by field_simp [hK_pos.ne']
  have hT2 : 10 * γ ^ 2 * arithMeanTime τ ^ 2 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2) ≤ ε / 4 := by
    have hmul : A2 * γ ≤ 1 := by
      rw [hγ_eq, ← div_eq_mul_inv]
      exact (div_le_one hR_pos).mpr hA2_le
    have hsq : (A2 * γ) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hA2_nn hγ_pos.le]
    have hA2_sq : A2 ^ 2 = 40 * L_max ^ 2 * arithMeanTime τ ^ 2 * (σ ^ 2 + ζ ^ 2) / ε := by
      dsimp [A2]
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity), Real.sq_sqrt hε.le]
    have hmul' : 40 * L_max ^ 2 * arithMeanTime τ ^ 2 * (σ ^ 2 + ζ ^ 2) * γ ^ 2 ≤ ε := by
      calc 40 * L_max ^ 2 * arithMeanTime τ ^ 2 * (σ ^ 2 + ζ ^ 2) * γ ^ 2
          = ((A2 ^ 2 * ε) * γ ^ 2) := by
            rw [hA2_sq]; field_simp [hε.ne']
        _ = (A2 * γ) ^ 2 * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hsq hε.le
        _ = ε := one_mul ε
    linarith
  have htime : (M : ℝ) * maxTime τ ≤
      maxTime τ + 192 * T1 + 8 * Real.sqrt 40 * T2 + 40 * T3 + 48 * T4 := by
    have hR_le_sum : R ≤ A1 + A2 + A3 + A4 := by
      dsimp [R]
      refine max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
    let C := 8 * Δ * maxTime τ / (ε * harmonicMeanTime τ)
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hx_max : x * maxTime τ = C * R := by
      dsimp [x, C]
      rw [hγ_eq, div_eq_mul_inv, mul_inv_rev, mul_inv_rev, inv_inv, div_eq_mul_inv]
      ring
    have hmax_tau : maxTime τ = (cycleLen τ : ℝ) * (harmonicMeanTime τ / (n : ℝ)) := by
      have hm := maxTime_div_cycleLen_eq hτ
      field_simp [hK_pos.ne', hn_pos.ne'] at hm ⊢
      linarith
    have hCA1 : C * A1 = 192 * T1 := by
      dsimp [C, A1, T1]
      calc (8 * Δ * maxTime τ / (ε * harmonicMeanTime τ)) *
            (24 * L * σ ^ 2 * arithMeanTime τ / (ε * (cycleLen τ : ℝ)))
          = (8 * Δ * ((cycleLen τ : ℝ) * (harmonicMeanTime τ / (n : ℝ))) /
              (ε * harmonicMeanTime τ)) *
            (24 * L * σ ^ 2 * arithMeanTime τ / (ε * (cycleLen τ : ℝ))) := by
            rw [← hmax_tau]
        _ = 192 * ((Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * arithMeanTime τ) := by
            field_simp [hε.ne', hH_pos.ne', hK_pos.ne', hn_pos.ne']
            ring
    have hε32 : ε ^ (3 / 2 : ℝ) = ε * Real.sqrt ε := by
      calc ε ^ (3 / 2 : ℝ) = ε ^ (1 + 1 / 2 : ℝ) := by norm_num
        _ = ε ^ (1 : ℝ) * ε ^ (1 / 2 : ℝ) := Real.rpow_add hε 1 (1 / 2)
        _ = ε * Real.sqrt ε := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    have hCA2 : C * A2 = 8 * Real.sqrt 40 * T2 := by
      dsimp [C, A2, T2]
      rw [hε32]
      field_simp [hε.ne', hH_pos.ne', (Real.sqrt_pos.mpr hε).ne']
    have hCA3 : C * A3 = 40 * T3 := by
      dsimp [C, A3, T3]
      field_simp [hε.ne', hH_pos.ne']
      ring
    have hCA4 : C * A4 = 48 * T4 := by
      dsimp [C, A4, T4]
      field_simp [hε.ne', hH_pos.ne']
      ring
    calc (M : ℝ) * maxTime τ
        ≤ (1 + x) * maxTime τ := mul_le_mul_of_nonneg_right hM_le hmax_pos.le
      _ = maxTime τ + C * R := by rw [add_mul, one_mul, hx_max]
      _ ≤ maxTime τ + C * (A1 + A2 + A3 + A4) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hR_le_sum hC_nn)
      _ = maxTime τ + C * A1 + C * A2 + C * A3 + C * A4 := by ring
      _ = maxTime τ + 192 * T1 + 8 * Real.sqrt 40 * T2 + 40 * T3 + 48 * T4 := by
          rw [hCA1, hCA2, hCA3, hCA4]
  exact ⟨hγ_pos, hγ_L, hγ_max, hdiv_min, hM_ge1, by linarith, htime⟩

/-- Explicit non-asymptotic version of Corollary 1 (`corollary:r-asgd-time-complexity`): for every
target accuracy `ε > 0` (whenever `0 < L`), `rasgd` achieves `ε`-stationarity within explicit
wall-clock time bounded by `τ_max` plus the four complexity terms. -/
theorem rasgd_time_complexity_explicit [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ L ζ ρ : ℝ} (hL : 0 < L)
    (x₀ : E) (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : IsMinimalSmoothness L (uniformObj n F_loc))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hbdd : BddBelow (Set.range (uniformObj n F_loc)))
    (hHet : BoundedHeterogeneity F_loc (uniformObj n F_loc) ζ ρ)
    {ε : ℝ} (hε : 0 < ε) :
    let Δ := optimalityGap (uniformObj n F_loc) x₀
    ∃ (γ : ℝ) (M : ℕ), 0 < γ ∧ 6 * L * harmonicMeanTime τ * γ ≤ 1 ∧
      5 * maxSmooth L_loc * ρ * maxTime τ * γ ≤ 1 ∧
      (0 < ρ → γ ≤ min (1 / (6 * L * harmonicMeanTime τ))
        (1 / (5 * maxSmooth L_loc * ρ * maxTime τ))) ∧
      1 ≤ M ∧
      (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
          ∫ ω, ‖gradient (uniformObj n F_loc) (cycleIterate (cycleLen_pos hτ) sched
            (rescaledStepsize τ γ) (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2 ∂μ ≤
        ε ∧
      (M : ℝ) * maxTime τ ≤
        maxTime τ +
          192 * ((Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * arithMeanTime τ) +
          8 * Real.sqrt 40 * ((Δ * maxSmooth L_loc * Real.sqrt (σ ^ 2 + ζ ^ 2) /
            (ε ^ (3 / 2 : ℝ))) * (maxTime τ / harmonicMeanTime τ) * arithMeanTime τ) +
          40 * ((Δ * maxSmooth L_loc * ρ / ε) * (maxTime τ / harmonicMeanTime τ) * maxTime τ) +
          48 * ((Δ * L / ε) * maxTime τ) := by
  intro Δ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hw_nn : ∀ _ : Fin n, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)
  have hw_sum : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by simp [hn_ne]
  have hF' := hF
  rw [uniformObj_def n F_loc] at hF'
  have hL_le : L ≤ maxSmooth L_loc := hF'.le_maxSmooth_of_weightedObj hw_nn hw_sum hsmooth
  have hLmax_nn : 0 ≤ maxSmooth L_loc := maxSmooth_nonneg fun i ↦ (hsmooth i).nonneg
  have hHet' := boundedHeterogeneity_iff.mp hHet
  have hΔ_nn : 0 ≤ Δ := optimalityGap_nonneg hbdd x₀
  obtain ⟨hγ_pos, hγ_L, hγ_max, hdiv, hM_ge1, hbd, htime⟩ :=
    rasgdOpt_bounds hτ hΔ_nn hL hL_le hHet'.2.1 hε
  refine ⟨rasgdOptGamma τ σ L (maxSmooth L_loc) ζ ρ ε,
    rasgdOptCycles τ Δ σ L (maxSmooth L_loc) ζ ρ ε, hγ_pos, hγ_L, hγ_max, hdiv, hM_ge1, ?_,
    htime⟩
  have hconv := rasgd_convergence_bound_mul hτ hsched F_loc L_loc g D x₀ ξ hξ hξ_indep hξ_law
    hg_meas hUnb hVar hF hsmooth hbdd hHet hγ_pos hγ_L hγ_max hM_ge1
  exact hconv.trans hbd

/-- Corollary 1 (`corollary:r-asgd-time-complexity`): asymptotic wall-clock time complexity as
`ε → 0⁺` (`𝓝[>] 0`) for Rescaled ASGD to reach an `ε`-stationary point of `F`. -/
theorem rasgd_time_complexity [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ L ζ ρ : ℝ}
    (x₀ : E) (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : IsMinimalSmoothness L (uniformObj n F_loc))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hbdd : BddBelow (Set.range (uniformObj n F_loc)))
    (hHet : BoundedHeterogeneity F_loc (uniformObj n F_loc) ζ ρ)
    (hΔ_pos : 0 < optimalityGap (uniformObj n F_loc) x₀) :
    let Δ := optimalityGap (uniformObj n F_loc) x₀
    ∃ (γ : ℝ → ℝ) (M : ℝ → ℕ),
      (∀ ε > 0, 0 < γ ε ∧ 6 * L * harmonicMeanTime τ * γ ε ≤ 1 ∧
        5 * maxSmooth L_loc * ρ * maxTime τ * γ ε ≤ 1 ∧
        (0 < ρ → γ ε ≤ min (1 / (6 * L * harmonicMeanTime τ))
          (1 / (5 * maxSmooth L_loc * ρ * maxTime τ))) ∧
        1 ≤ M ε ∧
        (M ε : ℝ)⁻¹ * ∑ m ∈ Finset.range (M ε),
            ∫ ω, ‖gradient (uniformObj n F_loc) (cycleIterate (cycleLen_pos hτ) sched
              (rescaledStepsize τ (γ ε)) (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2
              ∂μ ≤ ε) ∧
      ((fun ε ↦ (M ε : ℝ) * maxTime τ) =O[𝓝[>] (0 : ℝ)] fun ε ↦
        (Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * arithMeanTime τ +
        (Δ * maxSmooth L_loc * Real.sqrt (σ ^ 2 + ζ ^ 2) / (ε ^ (3 / 2 : ℝ))) *
          (maxTime τ / harmonicMeanTime τ) * arithMeanTime τ +
        (Δ * maxSmooth L_loc * ρ / ε) * (maxTime τ / harmonicMeanTime τ) * maxTime τ +
        (Δ * L / ε) * maxTime τ) := by
  intro Δ
  have hL : 0 < L := pos_of_optimalityGap_pos hF.hasLipschitzGrad hbdd hΔ_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hw_nn : ∀ _ : Fin n, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)
  have hw_sum : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by simp [hn_ne]
  have hF' := hF
  rw [uniformObj_def n F_loc] at hF'
  have hL_le : L ≤ maxSmooth L_loc := hF'.le_maxSmooth_of_weightedObj hw_nn hw_sum hsmooth
  have hHet' := boundedHeterogeneity_iff.mp hHet
  have hpos := (isHarmonicPeriods_iff.mp hτ).1
  have hH_pos : 0 < harmonicMeanTime τ := harmonicMeanTime_pos hpos
  have hA_pos : 0 < arithMeanTime τ := arithMeanTime_pos hpos
  have hmax_pos : 0 < maxTime τ := maxTime_pos hpos
  have hLmax_nn : 0 ≤ maxSmooth L_loc := maxSmooth_nonneg fun i ↦ (hsmooth i).nonneg
  have hρ_nn : 0 ≤ ρ := hHet'.2.1
  let γ : ℝ → ℝ := rasgdOptGamma τ σ L (maxSmooth L_loc) ζ ρ
  let M : ℝ → ℕ := rasgdOptCycles τ Δ σ L (maxSmooth L_loc) ζ ρ
  refine ⟨γ, M, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨hγ_pos, hγ_L, hγ_max, hdiv, hM_ge1, hbd, _⟩ :=
      rasgdOpt_bounds hτ hΔ_pos.le hL hL_le hHet'.2.1 hε
    have hconv := rasgd_convergence_bound_mul hτ hsched F_loc L_loc g D x₀ ξ hξ hξ_indep hξ_law
      hg_meas hUnb hVar hF hsmooth hbdd hHet hγ_pos hγ_L hγ_max hM_ge1
    exact ⟨hγ_pos, hγ_L, hγ_max, hdiv, hM_ge1, hconv.trans hbd⟩
  · let C : ℝ := max 192 (max (8 * Real.sqrt 40) (max 40 49))
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < Δ * L ∧ 0 < ε :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (mul_pos hΔ_pos hL)))
        self_mem_nhdsWithin
    refine hev.mono fun ε ⟨hlt, hε⟩ ↦ ?_
    obtain ⟨_, _, _, _, _, _, htime⟩ :=
      rasgdOpt_bounds hτ hΔ_pos.le hL hL_le hHet'.2.1 hε
    let T1 := (Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * arithMeanTime τ
    let T2 := (Δ * maxSmooth L_loc * Real.sqrt (σ ^ 2 + ζ ^ 2) / (ε ^ (3 / 2 : ℝ))) *
      (maxTime τ / harmonicMeanTime τ) * arithMeanTime τ
    let T3 := (Δ * maxSmooth L_loc * ρ / ε) * (maxTime τ / harmonicMeanTime τ) * maxTime τ
    let T4 := (Δ * L / ε) * maxTime τ
    have hT1_nn : 0 ≤ T1 := by dsimp [T1]; positivity
    have hT2_nn : 0 ≤ T2 := by dsimp [T2]; positivity
    have hT3_nn : 0 ≤ T3 := by dsimp [T3]; positivity
    have hT4_nn : 0 ≤ T4 := by dsimp [T4]; positivity
    have hmax_le_T4 : maxTime τ ≤ T4 := by
      have h1 : 1 ≤ Δ * L / ε := (one_le_div hε).mpr hlt.le
      calc maxTime τ = 1 * maxTime τ := (one_mul _).symm
        _ ≤ (Δ * L / ε) * maxTime τ := mul_le_mul_of_nonneg_right h1 hmax_pos.le
    have hC1 : 192 ≤ C := le_max_left _ _
    have hC2 : 8 * Real.sqrt 40 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC3 : 40 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hC4 : 49 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hnorm_l : ‖(M ε : ℝ) * maxTime τ‖ = (M ε : ℝ) * maxTime τ :=
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hmax_pos.le)
    have hnorm_r : ‖T1 + T2 + T3 + T4‖ = T1 + T2 + T3 + T4 :=
      Real.norm_of_nonneg (by linarith)
    rw [hnorm_l, hnorm_r]
    calc (M ε : ℝ) * maxTime τ
        ≤ maxTime τ + 192 * T1 + 8 * Real.sqrt 40 * T2 + 40 * T3 + 48 * T4 := htime
      _ ≤ 192 * T1 + 8 * Real.sqrt 40 * T2 + 40 * T3 + 49 * T4 := by linarith
      _ ≤ C * T1 + C * T2 + C * T3 + C * T4 := by
          exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC1 hT1_nn)
            (mul_le_mul_of_nonneg_right hC2 hT2_nn)) (mul_le_mul_of_nonneg_right hC3 hT3_nn))
            (mul_le_mul_of_nonneg_right hC4 hT4_nn)
      _ = C * (T1 + T2 + T3 + T4) := by ring

end Theorem1AndCorollary1

/-! ### Convergence and Time Complexity for Vanilla ASGD (Theorem 2 & Corollary 2) -/

section Theorem2AndCorollary2

variable {n : ℕ} {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

/-- Multiplicative stepsize form of Theorem 2 (`thm:v-asgd-bound`) with explicit constants
`(4, 6, 10)`, valid even when `L = 0`, `L_max = 0`, or `ρ = 0`. -/
theorem vasgd_convergence_bound_mul [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ L ζ ρ γ : ℝ} (x₀ : E)
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : IsMinimalSmoothness L (freqWeightedObj τ F_loc))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hbdd : BddBelow (Set.range (freqWeightedObj τ F_loc)))
    (hHet : BoundedHeterogeneity F_loc (freqWeightedObj τ F_loc) ζ ρ)
    (hγ_pos : 0 < γ) (hγ_L : 6 * L * γ ≤ 1)
    (hγ_max : 5 * maxSmooth L_loc * ρ * γ ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        ∫ ω, ‖gradient (freqWeightedObj τ F_loc) (cycleIterate (cycleLen_pos hτ) sched
          (vanillaStepsize (cycleLen τ) γ) (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2
          ∂μ ≤
      4 * optimalityGap (freqWeightedObj τ F_loc) x₀ / (γ * (M : ℝ)) +
        6 * γ * L * σ ^ 2 / (cycleLen τ : ℝ) +
        10 * γ ^ 2 * maxSmooth L_loc ^ 2 * (σ ^ 2 + ζ ^ 2) := by
  let w := freqWeights τ
  let c := γ / maxTime τ
  have hpos := (isHarmonicPeriods_iff.mp hτ).1
  have hK_pos : (0 : ℝ) < (cycleLen τ : ℝ) := Nat.cast_pos.mpr (cycleLen_pos hτ)
  have hw_nn : ∀ i, 0 ≤ w i := freqWeights_nonneg hpos
  have hw_sum : ∑ i : Fin n, w i = 1 := sum_freqWeights_eq_one hpos
  have hγ_rep : ∀ i, vanillaStepsize (cycleLen τ) γ i = c * w i * τ i :=
    fun i ↦ vanillaStepsize_eq_prop_freqWeights hτ γ i
  have hα_eq : cycleStepsize (vanillaStepsize (cycleLen τ) γ) sched = γ :=
    cycleStepsize_vanilla hτ sched γ
  have hA_eq : sumSqStepsize (vanillaStepsize (cycleLen τ) γ) sched =
      γ ^ 2 / (cycleLen τ : ℝ) :=
    sumSqStepsize_vanilla hτ sched γ
  have hmax_eq : maxStepsize (vanillaStepsize (n := n) (cycleLen τ) γ) = γ / (cycleLen τ : ℝ) :=
    maxStepsize_vanilla (cycleLen τ) γ
  have hα_pos : 0 < cycleStepsize (vanillaStepsize (cycleLen τ) γ) sched := by
    rw [hα_eq]; exact hγ_pos
  have hα_mul : 6 * L * cycleStepsize (vanillaStepsize (cycleLen τ) γ) sched ≤ 1 := by
    rw [hα_eq]; exact hγ_L
  have hγ_max_mul : 5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ *
      maxStepsize (vanillaStepsize (n := n) (cycleLen τ) γ) ≤ 1 := by
    rw [hmax_eq]
    have heq : 5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ * (γ / (cycleLen τ : ℝ)) =
        5 * maxSmooth L_loc * ρ * γ := by
      field_simp [hK_pos.ne']
    rw [heq]
    exact hγ_max
  rw [freqWeightedObj_def τ F_loc] at hF hbdd hHet
  have hthm3 := weighted_convergence_bound_mul hτ hsched hw_nn hw_sum hγ_rep F_loc L_loc g D
    x₀ ξ hξ hξ_indep hξ_law hg_meas hUnb hVar hF hsmooth hbdd hHet hα_pos hα_mul
    hγ_max_mul hM
  rw [← freqWeightedObj_def τ F_loc, hα_eq, hA_eq] at hthm3
  have hdiv_eq : (γ ^ 2 / (cycleLen τ : ℝ)) / γ = γ / (cycleLen τ : ℝ) := by
    field_simp [hγ_pos.ne', hK_pos.ne']
  rw [hdiv_eq] at hthm3
  refine hthm3.trans_eq ?_
  field_simp [hK_pos.ne']

/-- Explicit-constants `(4, 6, 10)` division form of Theorem 2 (`thm:v-asgd-bound`). -/
theorem vasgd_convergence_bound_explicit [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ L ζ ρ γ : ℝ} (x₀ : E)
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : IsMinimalSmoothness L (freqWeightedObj τ F_loc))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hbdd : BddBelow (Set.range (freqWeightedObj τ F_loc)))
    (hHet : BoundedHeterogeneity F_loc (freqWeightedObj τ F_loc) ζ ρ)
    (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (6 * L)) (1 / (5 * maxSmooth L_loc * ρ)))
    {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        ∫ ω, ‖gradient (freqWeightedObj τ F_loc) (cycleIterate (cycleLen_pos hτ) sched
          (vanillaStepsize (cycleLen τ) γ) (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2
          ∂μ ≤
      4 * optimalityGap (freqWeightedObj τ F_loc) x₀ / (γ * (M : ℝ)) +
        6 * γ * L * σ ^ 2 / (cycleLen τ : ℝ) +
        10 * γ ^ 2 * maxSmooth L_loc ^ 2 * (σ ^ 2 + ζ ^ 2) := by
  have h1 : γ ≤ 1 / (6 * L) := hγ_le.trans (min_le_left _ _)
  have h2 : γ ≤ 1 / (5 * maxSmooth L_loc * ρ) := hγ_le.trans (min_le_right _ _)
  have h6L : 0 < 6 * L := by
    by_contra hle
    have := div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.mp hle)
    linarith
  have h5L : 0 < 5 * maxSmooth L_loc * ρ := by
    by_contra hle
    have := div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.mp hle)
    linarith
  have hγ_L : 6 * L * γ ≤ 1 := by
    calc 6 * L * γ ≤ 6 * L * (1 / (6 * L)) := mul_le_mul_of_nonneg_left h1 h6L.le
      _ = 1 := mul_one_div_cancel h6L.ne'
  have hγ_max : 5 * maxSmooth L_loc * ρ * γ ≤ 1 := by
    calc 5 * maxSmooth L_loc * ρ * γ
        ≤ 5 * maxSmooth L_loc * ρ * (1 / (5 * maxSmooth L_loc * ρ)) :=
          mul_le_mul_of_nonneg_left h2 h5L.le
      _ = 1 := mul_one_div_cancel h5L.ne'
  exact vasgd_convergence_bound_mul hτ hsched F_loc L_loc g D x₀ ξ hξ hξ_indep hξ_law
    hg_meas hUnb hVar hF hsmooth hbdd hHet hγ_pos hγ_L hγ_max hM

/-- Theorem 2 (`thm:v-asgd-bound`): convergence of Vanilla ASGD with equal stepsizes `γ_i = γ / K`
to stationary points of the frequency-weighted average `F̃ = freqWeightedObj τ F_loc`. -/
theorem vasgd_convergence_bound [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ L ζ ρ γ : ℝ} (x₀ : E)
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : IsMinimalSmoothness L (freqWeightedObj τ F_loc))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hbdd : BddBelow (Set.range (freqWeightedObj τ F_loc)))
    (hHet : BoundedHeterogeneity F_loc (freqWeightedObj τ F_loc) ζ ρ)
    (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (6 * L)) (1 / (5 * maxSmooth L_loc * ρ)))
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
          ∫ ω, ‖gradient (freqWeightedObj τ F_loc) (cycleIterate (cycleLen_pos hτ) sched
            (vanillaStepsize (cycleLen τ) γ) (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2
            ∂μ ≤
        c₀ * (optimalityGap (freqWeightedObj τ F_loc) x₀ / (γ * (M : ℝ))) +
          c₁ * (γ * L * σ ^ 2 / (cycleLen τ : ℝ)) +
          c₂ * γ ^ 2 * maxSmooth L_loc ^ 2 * (σ ^ 2 + ζ ^ 2) := by
  refine ⟨4, 6, 10, by norm_num, by norm_num, by norm_num, ?_⟩
  have h := vasgd_convergence_bound_explicit hτ hsched F_loc L_loc g D x₀ ξ hξ hξ_indep hξ_law
    hg_meas hUnb hVar hF hsmooth hbdd hHet hγ_pos hγ_le hM
  refine h.trans_eq (by ring)

private def vasgdOptGamma [NeZero n] (τ : Fin n → ℝ) (σ L L_max ζ ρ ε : ℝ) : ℝ :=
  let K := (cycleLen τ : ℝ)
  let R := max (24 * L * σ ^ 2 / (ε * K))
    (max (Real.sqrt 40 * L_max * Real.sqrt (σ ^ 2 + ζ ^ 2) / Real.sqrt ε)
      (max (5 * L_max * ρ) (6 * L)))
  R⁻¹

private def vasgdOptCycles [NeZero n] (τ : Fin n → ℝ) (Δ σ L L_max ζ ρ ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (8 * Δ / (ε * vasgdOptGamma τ σ L L_max ζ ρ ε)))

private lemma vasgdOpt_bounds [NeZero n] {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    {Δ σ L L_max ζ ρ ε : ℝ} (hΔ : 0 ≤ Δ) (hL : 0 < L)
    (hL_le : L ≤ L_max) (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    let γ := vasgdOptGamma τ σ L L_max ζ ρ ε
    let M := vasgdOptCycles τ Δ σ L L_max ζ ρ ε
    let T1 := (Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * harmonicMeanTime τ
    let T2 := (Δ * L_max * Real.sqrt (σ ^ 2 + ζ ^ 2) / (ε ^ (3 / 2 : ℝ))) * maxTime τ
    let T3 := (Δ * L_max * ρ / ε) * maxTime τ
    let T4 := (Δ * L / ε) * maxTime τ
    0 < γ ∧ 6 * L * γ ≤ 1 ∧ 5 * L_max * ρ * γ ≤ 1 ∧
      (0 < ρ → γ ≤ min (1 / (6 * L)) (1 / (5 * L_max * ρ))) ∧
      1 ≤ M ∧
      4 * Δ / (γ * (M : ℝ)) + 6 * γ * L * σ ^ 2 / (cycleLen τ : ℝ) +
        10 * γ ^ 2 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2) ≤ ε ∧
      (M : ℝ) * maxTime τ ≤
        maxTime τ + 192 * T1 + 8 * Real.sqrt 40 * T2 + 40 * T3 + 48 * T4 := by
  intro γ M T1 T2 T3 T4
  have hpos := (isHarmonicPeriods_iff.mp hτ).1
  have hH_pos : 0 < harmonicMeanTime τ := harmonicMeanTime_pos hpos
  have hmax_pos : 0 < maxTime τ := maxTime_pos hpos
  have hK_pos : (0 : ℝ) < (cycleLen τ : ℝ) := Nat.cast_pos.mpr (cycleLen_pos hτ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hLmax_pos : 0 < L_max := hL.trans_le hL_le
  let A1 := 24 * L * σ ^ 2 / (ε * (cycleLen τ : ℝ))
  let A2 := Real.sqrt 40 * L_max * Real.sqrt (σ ^ 2 + ζ ^ 2) / Real.sqrt ε
  let A3 := 5 * L_max * ρ
  let A4 := 6 * L
  let R := max A1 (max A2 (max A3 A4))
  have hA1_nn : 0 ≤ A1 := by dsimp [A1]; positivity
  have hA2_nn : 0 ≤ A2 := by dsimp [A2]; positivity
  have hA3_nn : 0 ≤ A3 := by dsimp [A3]; positivity
  have hA4_pos : 0 < A4 := by dsimp [A4]; positivity
  have hR_pos : 0 < R := lt_of_lt_of_le hA4_pos ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hγ_eq : γ = R⁻¹ := rfl
  have hγ_pos : 0 < γ := inv_pos.mpr hR_pos
  have hA1_le : A1 ≤ R := le_max_left _ _
  have hA2_le : A2 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hA3_le : A3 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA4_le : A4 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hγ_L : 6 * L * γ ≤ 1 := by
    rw [hγ_eq, ← div_eq_mul_inv]
    exact (div_le_one hR_pos).mpr hA4_le
  have hγ_max : 5 * L_max * ρ * γ ≤ 1 := by
    rw [hγ_eq, ← div_eq_mul_inv]
    exact (div_le_one hR_pos).mpr hA3_le
  have hdiv_min : 0 < ρ → γ ≤ min (1 / (6 * L)) (1 / (5 * L_max * ρ)) := by
    intro hρ_pos
    have hA3_pos : 0 < A3 := by dsimp [A3]; positivity
    exact le_min (by rw [one_div, hγ_eq]; exact inv_anti₀ hA4_pos hA4_le)
      (by rw [one_div, hγ_eq]; exact inv_anti₀ hA3_pos hA3_le)
  let x := 8 * Δ / (ε * γ)
  have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hx_le_M : x ≤ (M : ℝ) :=
    (Nat.le_ceil x).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hM_le : (M : ℝ) ≤ 1 + x := by
    by_cases hx0 : x = 0
    · have hceil0 : Nat.ceil x = 0 := Nat.ceil_eq_zero.mpr (le_of_eq hx0)
      have hM1 : M = 1 := by
        dsimp [M, vasgdOptCycles]
        change max 1 (Nat.ceil x) = 1
        rw [hceil0]
        decide
      rw [hM1, Nat.cast_one, hx0, add_zero]
    · have hx_pos : 0 < x := lt_of_le_of_ne hx_nn (Ne.symm hx0)
      have hceil_pos : 1 ≤ Nat.ceil x := Nat.ceil_pos.mpr hx_pos
      have hM_eq : M = Nat.ceil x := max_eq_right hceil_pos
      have hlt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nn
      rw [hM_eq]
      linarith
  have hT0 : 4 * Δ / (γ * (M : ℝ)) ≤ ε / 2 := by
    have hmul : 8 * Δ ≤ ε * (γ * (M : ℝ)) := by
      have hden_pos : 0 < ε * γ := by positivity
      have hx' := (div_le_iff₀ hden_pos).mp hx_le_M
      linarith
    have hden2 : 0 < 2 * (γ * (M : ℝ)) := by positivity
    calc 4 * Δ / (γ * (M : ℝ))
        = (8 * Δ) / (2 * (γ * (M : ℝ))) := by field_simp [hγ_pos.ne', hM_pos.ne']; ring
      _ ≤ (ε * (γ * (M : ℝ))) / (2 * (γ * (M : ℝ))) :=
          div_le_div_of_nonneg_right hmul hden2.le
      _ = ε / 2 := by field_simp [hγ_pos.ne', hM_pos.ne']
  have hT1 : 6 * γ * L * σ ^ 2 / (cycleLen τ : ℝ) ≤ ε / 4 := by
    have hmul : A1 * γ ≤ 1 := by
      rw [hγ_eq, ← div_eq_mul_inv]
      exact (div_le_one hR_pos).mpr hA1_le
    have hεK : 0 < ε * (cycleLen τ : ℝ) := by positivity
    have hmul' : 24 * L * σ ^ 2 * γ ≤ ε * (cycleLen τ : ℝ) := by
      calc 24 * L * σ ^ 2 * γ
          = (A1 * (ε * (cycleLen τ : ℝ))) * γ := by
            dsimp [A1]; field_simp [hε.ne', hK_pos.ne']
        _ = (A1 * γ) * (ε * (cycleLen τ : ℝ)) := by ring
        _ ≤ 1 * (ε * (cycleLen τ : ℝ)) := mul_le_mul_of_nonneg_right hmul hεK.le
        _ = ε * (cycleLen τ : ℝ) := one_mul _
    calc 6 * γ * L * σ ^ 2 / (cycleLen τ : ℝ)
        = (24 * L * σ ^ 2 * γ) / (4 * (cycleLen τ : ℝ)) := by
          field_simp [hK_pos.ne']; ring
      _ ≤ (ε * (cycleLen τ : ℝ)) / (4 * (cycleLen τ : ℝ)) :=
          div_le_div_of_nonneg_right hmul' (by positivity)
      _ = ε / 4 := by field_simp [hK_pos.ne']
  have hT2 : 10 * γ ^ 2 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2) ≤ ε / 4 := by
    have hmul : A2 * γ ≤ 1 := by
      rw [hγ_eq, ← div_eq_mul_inv]
      exact (div_le_one hR_pos).mpr hA2_le
    have hsq : (A2 * γ) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hA2_nn hγ_pos.le]
    have hA2_sq : A2 ^ 2 = 40 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2) / ε := by
      dsimp [A2]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity), Real.sq_sqrt hε.le]
    have hmul' : 40 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2) * γ ^ 2 ≤ ε := by
      calc 40 * L_max ^ 2 * (σ ^ 2 + ζ ^ 2) * γ ^ 2
          = ((A2 ^ 2 * ε) * γ ^ 2) := by rw [hA2_sq]; field_simp [hε.ne']
        _ = (A2 * γ) ^ 2 * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hsq hε.le
        _ = ε := one_mul ε
    linarith
  have htime : (M : ℝ) * maxTime τ ≤
      maxTime τ + 192 * T1 + 8 * Real.sqrt 40 * T2 + 40 * T3 + 48 * T4 := by
    have hR_le_sum : R ≤ A1 + A2 + A3 + A4 := by
      dsimp [R]
      refine max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
    let C := 8 * Δ * maxTime τ / ε
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hx_max : x * maxTime τ = C * R := by
      dsimp [x, C]
      rw [hγ_eq, div_eq_mul_inv, mul_inv_rev, inv_inv, div_eq_mul_inv]
      ring
    have hmax_tau : maxTime τ = (cycleLen τ : ℝ) * (harmonicMeanTime τ / (n : ℝ)) := by
      have hm := maxTime_div_cycleLen_eq hτ
      field_simp [hK_pos.ne', hn_pos.ne'] at hm ⊢
      linarith
    have hCA1 : C * A1 = 192 * T1 := by
      dsimp [C, A1, T1]
      calc (8 * Δ * maxTime τ / ε) * (24 * L * σ ^ 2 / (ε * (cycleLen τ : ℝ)))
          = (8 * Δ * ((cycleLen τ : ℝ) * (harmonicMeanTime τ / (n : ℝ))) / ε) *
            (24 * L * σ ^ 2 / (ε * (cycleLen τ : ℝ))) := by rw [← hmax_tau]
        _ = 192 * ((Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * harmonicMeanTime τ) := by
            field_simp [hε.ne', hK_pos.ne', hn_pos.ne']
            ring
    have hε32 : ε ^ (3 / 2 : ℝ) = ε * Real.sqrt ε := by
      calc ε ^ (3 / 2 : ℝ) = ε ^ (1 + 1 / 2 : ℝ) := by norm_num
        _ = ε ^ (1 : ℝ) * ε ^ (1 / 2 : ℝ) := Real.rpow_add hε 1 (1 / 2)
        _ = ε * Real.sqrt ε := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    have hCA2 : C * A2 = 8 * Real.sqrt 40 * T2 := by
      dsimp [C, A2, T2]
      rw [hε32]
      field_simp [hε.ne', (Real.sqrt_pos.mpr hε).ne']
    have hCA3 : C * A3 = 40 * T3 := by
      dsimp [C, A3, T3]; ring
    have hCA4 : C * A4 = 48 * T4 := by
      dsimp [C, A4, T4]; ring
    calc (M : ℝ) * maxTime τ
        ≤ (1 + x) * maxTime τ := mul_le_mul_of_nonneg_right hM_le hmax_pos.le
      _ = maxTime τ + C * R := by rw [add_mul, one_mul, hx_max]
      _ ≤ maxTime τ + C * (A1 + A2 + A3 + A4) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hR_le_sum hC_nn)
      _ = maxTime τ + C * A1 + C * A2 + C * A3 + C * A4 := by ring
      _ = maxTime τ + 192 * T1 + 8 * Real.sqrt 40 * T2 + 40 * T3 + 48 * T4 := by
          rw [hCA1, hCA2, hCA3, hCA4]
  exact ⟨hγ_pos, hγ_L, hγ_max, hdiv_min, hM_ge1, by linarith, htime⟩

/-- Explicit non-asymptotic version of Corollary 2 (`corollary:v-asgd-time-complexity`): for every
`ε > 0` (whenever `0 < L`), Vanilla ASGD achieves `ε`-stationarity of `freqWeightedObj τ F_loc`
within explicit wall-clock time bounded by `τ_max` plus the four complexity terms. -/
theorem vasgd_time_complexity_explicit [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ L ζ ρ : ℝ} (hL : 0 < L)
    (x₀ : E) (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : IsMinimalSmoothness L (freqWeightedObj τ F_loc))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hbdd : BddBelow (Set.range (freqWeightedObj τ F_loc)))
    (hHet : BoundedHeterogeneity F_loc (freqWeightedObj τ F_loc) ζ ρ)
    {ε : ℝ} (hε : 0 < ε) :
    let Δ := optimalityGap (freqWeightedObj τ F_loc) x₀
    ∃ (γ : ℝ) (M : ℕ), 0 < γ ∧ 6 * L * γ ≤ 1 ∧ 5 * maxSmooth L_loc * ρ * γ ≤ 1 ∧
      (0 < ρ → γ ≤ min (1 / (6 * L)) (1 / (5 * maxSmooth L_loc * ρ))) ∧
      1 ≤ M ∧
      (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
          ∫ ω, ‖gradient (freqWeightedObj τ F_loc) (cycleIterate (cycleLen_pos hτ) sched
            (vanillaStepsize (cycleLen τ) γ) (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2
            ∂μ ≤ ε ∧
      (M : ℝ) * maxTime τ ≤
        maxTime τ +
          192 * ((Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * harmonicMeanTime τ) +
          8 * Real.sqrt 40 * ((Δ * maxSmooth L_loc * Real.sqrt (σ ^ 2 + ζ ^ 2) /
            (ε ^ (3 / 2 : ℝ))) * maxTime τ) +
          40 * ((Δ * maxSmooth L_loc * ρ / ε) * maxTime τ) +
          48 * ((Δ * L / ε) * maxTime τ) := by
  intro Δ
  have hpos := (isHarmonicPeriods_iff.mp hτ).1
  have hw_nn : ∀ i, 0 ≤ freqWeights τ i := freqWeights_nonneg hpos
  have hw_sum : ∑ i : Fin n, freqWeights τ i = 1 := sum_freqWeights_eq_one hpos
  have hF' := hF
  rw [freqWeightedObj_def τ F_loc] at hF'
  have hL_le : L ≤ maxSmooth L_loc := hF'.le_maxSmooth_of_weightedObj hw_nn hw_sum hsmooth
  have hHet' := boundedHeterogeneity_iff.mp hHet
  have hΔ_nn : 0 ≤ Δ := optimalityGap_nonneg hbdd x₀
  obtain ⟨hγ_pos, hγ_L, hγ_max, hdiv, hM_ge1, hbd, htime⟩ :=
    vasgdOpt_bounds hτ hΔ_nn hL hL_le hHet'.2.1 hε
  refine ⟨vasgdOptGamma τ σ L (maxSmooth L_loc) ζ ρ ε,
    vasgdOptCycles τ Δ σ L (maxSmooth L_loc) ζ ρ ε, hγ_pos, hγ_L, hγ_max, hdiv, hM_ge1, ?_,
    htime⟩
  have hconv := vasgd_convergence_bound_mul hτ hsched F_loc L_loc g D x₀ ξ hξ hξ_indep hξ_law
    hg_meas hUnb hVar hF hsmooth hbdd hHet hγ_pos hγ_L hγ_max hM_ge1
  exact hconv.trans hbd

/-- Corollary 2 (`corollary:v-asgd-time-complexity`): asymptotic wall-clock time complexity as
`ε → 0⁺` (`𝓝[>] 0`) for Vanilla ASGD to reach an `ε`-stationary point of `F̃`. -/
theorem vasgd_time_complexity [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ L ζ ρ : ℝ}
    (x₀ : E) (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : IsMinimalSmoothness L (freqWeightedObj τ F_loc))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hbdd : BddBelow (Set.range (freqWeightedObj τ F_loc)))
    (hHet : BoundedHeterogeneity F_loc (freqWeightedObj τ F_loc) ζ ρ)
    (hΔ_pos : 0 < optimalityGap (freqWeightedObj τ F_loc) x₀) :
    let Δ := optimalityGap (freqWeightedObj τ F_loc) x₀
    ∃ (γ : ℝ → ℝ) (M : ℝ → ℕ),
      (∀ ε > 0, 0 < γ ε ∧ 6 * L * γ ε ≤ 1 ∧ 5 * maxSmooth L_loc * ρ * γ ε ≤ 1 ∧
        (0 < ρ → γ ε ≤ min (1 / (6 * L)) (1 / (5 * maxSmooth L_loc * ρ))) ∧
        1 ≤ M ε ∧
        (M ε : ℝ)⁻¹ * ∑ m ∈ Finset.range (M ε),
            ∫ ω, ‖gradient (freqWeightedObj τ F_loc) (cycleIterate (cycleLen_pos hτ) sched
              (vanillaStepsize (cycleLen τ) (γ ε)) (stochGradSeq (cycleLen_pos hτ) sched g ξ ω)
              x₀ m)‖ ^ 2 ∂μ ≤ ε) ∧
      ((fun ε ↦ (M ε : ℝ) * maxTime τ) =O[𝓝[>] (0 : ℝ)] fun ε ↦
        (Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * harmonicMeanTime τ +
        (Δ * maxSmooth L_loc * Real.sqrt (σ ^ 2 + ζ ^ 2) / (ε ^ (3 / 2 : ℝ))) * maxTime τ +
        (Δ * maxSmooth L_loc * ρ / ε) * maxTime τ +
        (Δ * L / ε) * maxTime τ) := by
  intro Δ
  have hL : 0 < L := pos_of_optimalityGap_pos hF.hasLipschitzGrad hbdd hΔ_pos
  have hpos := (isHarmonicPeriods_iff.mp hτ).1
  have hw_nn : ∀ i, 0 ≤ freqWeights τ i := freqWeights_nonneg hpos
  have hw_sum : ∑ i : Fin n, freqWeights τ i = 1 := sum_freqWeights_eq_one hpos
  have hF' := hF
  rw [freqWeightedObj_def τ F_loc] at hF'
  have hL_le : L ≤ maxSmooth L_loc := hF'.le_maxSmooth_of_weightedObj hw_nn hw_sum hsmooth
  have hHet' := boundedHeterogeneity_iff.mp hHet
  have hH_pos : 0 < harmonicMeanTime τ := harmonicMeanTime_pos hpos
  have hmax_pos : 0 < maxTime τ := maxTime_pos hpos
  have hLmax_nn : 0 ≤ maxSmooth L_loc := maxSmooth_nonneg fun i ↦ (hsmooth i).nonneg
  have hρ_nn : 0 ≤ ρ := hHet'.2.1
  let γ : ℝ → ℝ := vasgdOptGamma τ σ L (maxSmooth L_loc) ζ ρ
  let M : ℝ → ℕ := vasgdOptCycles τ Δ σ L (maxSmooth L_loc) ζ ρ
  refine ⟨γ, M, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨hγ_pos, hγ_L, hγ_max, hdiv, hM_ge1, hbd, _⟩ :=
      vasgdOpt_bounds hτ hΔ_pos.le hL hL_le hHet'.2.1 hε
    have hconv := vasgd_convergence_bound_mul hτ hsched F_loc L_loc g D x₀ ξ hξ hξ_indep hξ_law
      hg_meas hUnb hVar hF hsmooth hbdd hHet hγ_pos hγ_L hγ_max hM_ge1
    exact ⟨hγ_pos, hγ_L, hγ_max, hdiv, hM_ge1, hconv.trans hbd⟩
  · let C : ℝ := max 192 (max (8 * Real.sqrt 40) (max 40 49))
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < Δ * L ∧ 0 < ε :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (mul_pos hΔ_pos hL)))
        self_mem_nhdsWithin
    refine hev.mono fun ε ⟨hlt, hε⟩ ↦ ?_
    obtain ⟨_, _, _, _, _, _, htime⟩ :=
      vasgdOpt_bounds hτ hΔ_pos.le hL hL_le hHet'.2.1 hε
    let T1 := (Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * harmonicMeanTime τ
    let T2 := (Δ * maxSmooth L_loc * Real.sqrt (σ ^ 2 + ζ ^ 2) / (ε ^ (3 / 2 : ℝ))) * maxTime τ
    let T3 := (Δ * maxSmooth L_loc * ρ / ε) * maxTime τ
    let T4 := (Δ * L / ε) * maxTime τ
    have hT1_nn : 0 ≤ T1 := by dsimp [T1]; positivity
    have hT2_nn : 0 ≤ T2 := by dsimp [T2]; positivity
    have hT3_nn : 0 ≤ T3 := by dsimp [T3]; positivity
    have hT4_nn : 0 ≤ T4 := by dsimp [T4]; positivity
    have hmax_le_T4 : maxTime τ ≤ T4 := by
      have h1 : 1 ≤ Δ * L / ε := (one_le_div hε).mpr hlt.le
      calc maxTime τ = 1 * maxTime τ := (one_mul _).symm
        _ ≤ (Δ * L / ε) * maxTime τ := mul_le_mul_of_nonneg_right h1 hmax_pos.le
    have hC1 : 192 ≤ C := le_max_left _ _
    have hC2 : 8 * Real.sqrt 40 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC3 : 40 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hC4 : 49 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hnorm_l : ‖(M ε : ℝ) * maxTime τ‖ = (M ε : ℝ) * maxTime τ :=
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hmax_pos.le)
    have hnorm_r : ‖T1 + T2 + T3 + T4‖ = T1 + T2 + T3 + T4 :=
      Real.norm_of_nonneg (by linarith)
    rw [hnorm_l, hnorm_r]
    calc (M ε : ℝ) * maxTime τ
        ≤ maxTime τ + 192 * T1 + 8 * Real.sqrt 40 * T2 + 40 * T3 + 48 * T4 := htime
      _ ≤ 192 * T1 + 8 * Real.sqrt 40 * T2 + 40 * T3 + 49 * T4 := by linarith
      _ ≤ C * T1 + C * T2 + C * T3 + C * T4 := by
          exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC1 hT1_nn)
            (mul_le_mul_of_nonneg_right hC2 hT2_nn)) (mul_le_mul_of_nonneg_right hC3 hT3_nn))
            (mul_le_mul_of_nonneg_right hC4 hT4_nn)
      _ = C * (T1 + T2 + T3 + T4) := by ring

end Theorem2AndCorollary2

end Papers.arxiv_2605_13434

end
