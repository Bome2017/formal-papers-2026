module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchen Zhu, Zhengyang Huang, Yuqi Xu,
   Peijin Li, "Subspace Optimization for Efficient Federated Learning under Heterogeneous Data",
   arXiv:2604.25467 (v1), https://arxiv.org/abs/2604.25467v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25467.ProbAPI

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Subspace Client Drift Bounds for SSF

Formalization of per-client subspace drift `clientDrift` ($\mathcal{E}_{i,t}$) and average
projected drift `avgProjectedDrift` ($\mathcal{E}_{\mathrm{drift}}^t$), together with the
step-by-step proof of Lemma `\label{lemma:client_drift_subspace}` and its control-variate
consequence in the convergence analysis.

## Main declarations

* Definitions & API: `clientDrift`, `clientDrift_def`, `clientDrift_eq`,
  `clientDrift_eq_localFull`, `clientDrift_nonneg`, `avgProjectedDrift`,
  `avgProjectedDrift_def`, `avgProjectedDrift_eq`, `avgProjectedDrift_nonneg`.
* $L^2$ propagation without A3: `round_memLp_iterates_of_orthonormal`.
* Drift decomposition & bounds: `localProjIterates_sub_xProj_eq_drift_add_noise`,
  `integral_norm_localProjIterates_sub_le_split`, `integral_drift_sum_norm_sq_le`,
  `integral_inner_xProj_localNoise_eq_zero`, `integral_norm_xProj_localNoise_sq_le`,
  `integral_sum_xProj_localNoise_sq_le`, `drift_recurrence_le`.
* Main theorems: `clientDrift_bound`, `clientDrift_bound_of_projector`,
  `clientDrift_bound_of_inv`, `avgProjectedDrift_bound`, `avgProjectedDrift_bound_ctrl`.

## Source correspondence

* `theory.tex` (`sec:theory`): Lemma `\label{lemma:client_drift_subspace}` (Steps 1--6),
  Lemma `\label{lemma:one_round_progress}` definition of `\mathcal{E}_{\mathrm{drift}}^t`, and
  equations `\label{eq:Edrift_bound_Gt_tightened}`, `\label{eq:Edrift_bound_final_tightened}`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_25467

section Definitions

/-- Per-client subspace drift `ℰ_{i,t} = ∑_{k < K} E[‖y_{i,proj}^{t,k} - x_proj^t‖ ^ 2]`. -/
def clientDrift {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ω → Ωs) (prob : Measure Ω) (i : Fin N) : ℝ :=
  ∑ k : Fin K, ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob
    (fun a b ↦ ξ a b ω) i k.1 - xProj (P ω) x‖ ^ 2 ∂prob

/-- Definitional expansion of `clientDrift`. -/
theorem clientDrift_def {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ω → Ωs) (prob : Measure Ω) (i : Fin N) :
    clientDrift g ηl P x cClient cGlob ξ prob i =
      ∑ k : Fin K, ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k.1 - xProj (P ω) x‖ ^ 2 ∂prob := by rfl

/-- Range-sum characterization of `clientDrift`. -/
theorem clientDrift_eq {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ω → Ωs) (prob : Measure Ω) (i : Fin N) :
    clientDrift g ηl P x cClient cGlob ξ prob i =
      ∑ k ∈ Finset.range K, ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k - xProj (P ω) x‖ ^ 2 ∂prob := by
  rw [clientDrift_def]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob
    (fun a b ↦ ξ a b ω) i k - xProj (P ω) x‖ ^ 2 ∂prob) K

/-- Full-space expression for `clientDrift` when `P` has orthonormal rows everywhere. -/
theorem clientDrift_eq_localFull {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ω → Ωs)
    (prob : Measure Ω) (i : Fin N) :
    clientDrift g ηl P x cClient cGlob ξ prob i =
      ∑ k : Fin K, ∫ ω, ‖localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k.1 - x‖ ^ 2 ∂prob := by
  rw [clientDrift_def]
  refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [norm_localFullIterates_sub g ηl (hP_orth ω)]

/-- Nonnegativity of `clientDrift`. -/
theorem clientDrift_nonneg {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ω → Ωs) (prob : Measure Ω) (i : Fin N) :
    0 ≤ clientDrift g ηl P x cClient cGlob ξ prob i := by
  rw [clientDrift_def]
  exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Average projected drift `ℰ_drift^t = (N K)⁻¹ ∑_i ℰ_{i,t}`. -/
def avgProjectedDrift {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ω → Ωs) (prob : Measure Ω) : ℝ :=
  ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, clientDrift g ηl P x cClient cGlob ξ prob i

/-- Definitional expansion of `avgProjectedDrift`. -/
theorem avgProjectedDrift_def {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ω → Ωs) (prob : Measure Ω) :
    avgProjectedDrift g ηl P x cClient cGlob ξ prob =
      ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, clientDrift g ηl P x cClient cGlob ξ prob i := by rfl

/-- Expanded double-sum form of `avgProjectedDrift`. -/
theorem avgProjectedDrift_eq {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ω → Ωs) (prob : Measure Ω) :
    avgProjectedDrift g ηl P x cClient cGlob ξ prob =
      ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K, ∫ ω, ‖localProjIterates g ηl (P ω) x
        cClient cGlob (fun a b ↦ ξ a b ω) i k.1 - xProj (P ω) x‖ ^ 2 ∂prob := by
  rw [avgProjectedDrift_def]; simp_rw [clientDrift_def]

/-- Nonnegativity of `avgProjectedDrift`. -/
theorem avgProjectedDrift_nonneg {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ω → Ωs) (prob : Measure Ω) :
    0 ≤ avgProjectedDrift g ηl P x cClient cGlob ξ prob := by
  rw [avgProjectedDrift_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ clientDrift_nonneg _ _ _ _ _ _ _ _ _)

end Definitions

section HelpersAndMemLp

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b; have h2 := norm_sub_sq_real a b
  linarith [sq_nonneg ‖a - b‖]

private lemma norm_sum_fin_sq_le {E : Type*} [NormedAddCommGroup E] (m : ℕ) (a : Fin m → E) :
    ‖∑ j : Fin m, a j‖ ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, ‖a j‖ ^ 2 := by
  have hsq : ‖∑ j : Fin m, a j‖ ^ 2 ≤ (∑ j : Fin m, ‖a j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ a) 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖a j‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  exact hsq.trans hcs

private lemma integrable_inner_of_memLp {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {prob : Measure Ω}
    {u v : Ω → E} (hu : MemLp u 2 prob) (hv : MemLp v 2 prob) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫) prob := by
  have hsm := (continuous_fst.inner (𝕜 := ℝ) continuous_snd).comp_aestronglyMeasurable
    (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  exact (hu.norm.integrable_mul hv.norm).mono' hsm (Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u ω) (v ω))

private lemma memLp_localFullIterates_of_proj {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    {prob : Measure Ω} [IsFiniteMeasure prob]
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ω → Ωs) (i : Fin N) (k : ℕ)
    (hProj : MemLp (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i k) 2 prob) :
    MemLp (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i k) 2 prob := by
  have hfun : (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) =
      fun ω ↦ (P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) + xRes (P ω) x :=
    funext fun ω ↦ localFullIterates_def _ _ _ _ _ _ _ _ _
  rw [hfun]
  refine (memLp_transpose_apply hP_m hP_orth hProj).add ?_
  have hres : (fun ω ↦ xRes (P ω) x) = fun ω ↦ x - (projMat (P ω)).toEuclideanLin x :=
    funext fun ω ↦ by rw [xRes_eq_one_sub_projMat, map_sub, LinearMap.sub_apply, one_toEuclideanLin]
  rw [hres]
  exact (memLp_const x).sub (memLp_projMat_apply hP_m hP_orth (memLp_const x))

private lemma oracle_facts_at_step {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob] {μ : Measure Ωs}
    [IsProbabilityMeasure μ] {L σ : ℝ} {Fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gi : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ a : Fin N, StronglyMeasurable (Function.uncurry (g a)))
    (hFi : TauCeti.HasLipschitzGrad L Fi gradFi)
    (hgi : IsStochasticGradOracle gradFi σ gi μ)
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P) (ηl : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ a b, Measurable (ξ a b)) (hIndep : iIndepFun (roundFamily P ξ) prob)
    (i : Fin N) (k : Fin K) (hξk_map : prob.map (ξ i k) = μ)
    (hFull_m : Measurable (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i k.1))
    (hFull_L2 : MemLp (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i k.1) 2 prob) :
    MemLp (fun ω ↦ gi (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k.1) (ξ i k ω)) 2 prob ∧
      MemLp (fun ω ↦ gi (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k.1) (ξ i k ω) - gradFi (localFullIterates g ηl (P ω) x
        cClient cGlob (fun a b ↦ ξ a b ω) i k.1)) 2 prob ∧
      ∫ ω, ‖gi (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1)
        (ξ i k ω) - gradFi (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k.1)‖ ^ 2 ∂prob ≤ σ ^ 2 := by
  have hmap : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin r) (Fin d) ℝ ↦
      ((0 : EuclideanSpace ℝ (Fin d)), p.1)) := measurable_const.prodMk measurable_fst
  have hInd := (indepFun_localFullIterates_prod_P_noise hg ηl x cClient cGlob hP_m hξ_m hIndep
    i i k.1 k (Or.inr le_rfl)).comp hmap measurable_id
  have hO := oracle_indep_facts hgi ⟨L, hFi.lipschitz⟩ measurable_const
    (memLp_const (μ := prob) (0 : EuclideanSpace ℝ (Fin d))) hFull_m hFull_L2 (hξ_m i k)
    hξk_map hInd
  exact ⟨hO.1, hO.2.1, hO.2.2.1⟩

/-- Inductive `MemLp _ 2` propagation across local steps requiring only measurability and row
orthonormality of `P` (without Assumption A3's expectation identity). -/
theorem round_memLp_iterates_of_orthonormal {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)] {L σ : ℝ}
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    (∀ i k, MemLp (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) 2 prob) ∧
      (∀ i k, MemLp (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) 2 prob) ∧
      (∀ i k, MemLp (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) 2 prob) ∧
      (∀ i k, MemLp (fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) 2 prob) := by
  have hg_sm : ∀ i, StronglyMeasurable (Function.uncurry (g i)) :=
    fun i ↦ (hA2 i).stronglyMeasurable
  have hA1' := hasClientLipschitzGrad_iff.1 hA1
  have hm := measurable_round_quantities hg_sm ηl x cClient cGlob hP_m hξ_m
  have hProj_L2 : ∀ i k, MemLp (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i k) 2 prob := fun i k ↦ by
    induction k with
    | zero =>
      have h0 : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i 0) =
          fun ω ↦ xProj (P ω) x := funext fun ω ↦ localProjIterates_zero _ _ _ _ _ _ _ _
      rw [h0]; exact memLp_xProj_apply hP_m hP_orth (memLp_const x)
    | succ k ih =>
      by_cases hk : k < K
      · have hcongr : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) i (k + 1)) =
            fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k -
              ηl • (xProj (P ω) (localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)
                i ⟨k, hk⟩) - xProj (P ω) (cClient i) + xProj (P ω) cGlob) :=
          funext fun ω ↦ by simpa [localGrad_def, localFullIterates_def] using
            localProjIterates_succ_of_lt g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i hk
        have hFullk := memLp_localFullIterates_of_proj g ηl hP_m hP_orth x cClient cGlob ξ i k ih
        have hO := oracle_facts_at_step hg_sm (hA1' i) (hA2 i) hP_m ηl x cClient cGlob hξ_m
          hIndep i ⟨k, hk⟩ (hξ_map i ⟨k, hk⟩) (hm.2.1 i k) hFullk
        have hg_L2 : MemLp (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)
            i ⟨k, hk⟩) 2 prob := by
          have hfun : (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)
              i ⟨k, hk⟩) = fun ω ↦ g i (localFullIterates g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω) i k) (ξ i ⟨k, hk⟩ ω) :=
            funext fun ω ↦ localGrad_def _ _ _ _ _ _ _ _ _
          rw [hfun]; exact hO.1
        rw [hcongr]
        exact ih.sub (((memLp_xProj_apply hP_m hP_orth hg_L2 |>.sub
          (memLp_xProj_apply hP_m hP_orth (memLp_const (cClient i)))).add
            (memLp_xProj_apply hP_m hP_orth (memLp_const cGlob))).const_smul ηl)
      · have hcongr : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) i (k + 1)) =
            fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k :=
          funext fun ω ↦ localProjIterates_succ_of_not_lt _ _ _ _ _ _ _ _ hk
        rw [hcongr]; exact ih
  have hFull_L2 : ∀ i k, MemLp (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i k) 2 prob := fun i k ↦
    memLp_localFullIterates_of_proj g ηl hP_m hP_orth x cClient cGlob ξ i k (hProj_L2 i k)
  have hGN : ∀ i (k : Fin K),
      MemLp (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) 2 prob ∧
      MemLp (fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) 2 prob := fun i k ↦ by
    have hO := oracle_facts_at_step hg_sm (hA1' i) (hA2 i) hP_m ηl x cClient cGlob hξ_m hIndep
      i k (hξ_map i k) (hm.2.1 i k.1) (hFull_L2 i k.1)
    have hg_fun : (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) =
        fun ω ↦ g i (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k.1) (ξ i k ω) :=
      funext fun ω ↦ localGrad_def _ _ _ _ _ _ _ _ _
    have hn_fun : (fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) =
        fun ω ↦ g i (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1)
          (ξ i k ω) - gradF i (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k.1) := funext fun ω ↦ by rw [localNoise_def, localGrad_def]
    rw [hg_fun, hn_fun]; exact ⟨hO.1, hO.2.1⟩
  exact ⟨hProj_L2, hFull_L2, fun i k ↦ (hGN i k).1, fun i k ↦ (hGN i k).2⟩

private lemma memLp_xProj_correctedDir_sum {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    {prob : Measure Ω} [IsFiniteMeasure prob] {L : ℝ}
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ω → Ωs) (i : Fin N) (m : ℕ)
    (hFull : ∀ j : ℕ, MemLp (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i j) 2 prob) :
    MemLp (fun ω ↦ ∑ j : Fin m, xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x
      cClient cGlob (fun a b ↦ ξ a b ω) i j.1) - cClient i + cGlob)) 2 prob := by
  have hAi := (hasClientLipschitzGrad_iff.1 hA1) i
  have hsum : (fun ω ↦ ∑ j : Fin m, xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x
      cClient cGlob (fun a b ↦ ξ a b ω) i j.1) - cClient i + cGlob)) =
      ∑ j ∈ (Finset.univ : Finset (Fin m)), fun ω ↦ xProj (P ω) (gradF i (localFullIterates g ηl
        (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j.1) - cClient i + cGlob) :=
    funext fun ω ↦ by simp
  rw [hsum]
  refine memLp_finsetSum' Finset.univ fun j _ ↦ memLp_xProj_apply hP_m hP_orth ?_
  have hgrad : MemLp (fun ω ↦ gradF i (localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i j.1)) 2 prob := by
    have hbd : MemLp (fun ω ↦ ‖gradF i 0‖ + L * ‖localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i j.1‖) 2 prob :=
      (memLp_const ‖gradF i 0‖).add ((hFull j.1).norm.const_mul L)
    refine hbd.mono' (hAi.continuous_grad.comp_aestronglyMeasurable
      (hFull j.1).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    have hlip := hAi.lipschitz (localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i j.1) 0
    rw [sub_zero] at hlip
    linarith [norm_le_insert' (gradF i (localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i j.1)) (gradF i 0)]
  exact (hgrad.sub (memLp_const (cClient i))).add (memLp_const cGlob)

end HelpersAndMemLp

/-- Unrolling `y_{i,proj}^{t,m} - x_proj^t` into deterministic corrected gradient drift and
stochastic gradient noise. -/
theorem localProjIterates_sub_xProj_eq_drift_add_noise {d r N K : ℕ} {Ωs : Type*}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) {m : ℕ} (hm : m ≤ K) :
    localProjIterates g ηl P x cClient cGlob ξ i m - xProj P x =
      (-ηl) • ∑ j : Fin m, xProj P (gradF i
          (localFullIterates g ηl P x cClient cGlob ξ i j.1) - cClient i + cGlob) +
        (-ηl) • ∑ j : Fin m, xProj P (localNoise gradF g ηl P x cClient cGlob ξ i
          ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) := by
  rw [localProjIterates_sub_xProj_eq g ηl P x cClient cGlob ξ i m hm, ← smul_add,
    ← Finset.sum_add_distrib]
  refine congrArg ((-ηl) • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hg_split : localGrad g ηl P x cClient cGlob ξ i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ =
      gradF i (localFullIterates g ηl P x cClient cGlob ξ i j.1) +
        localNoise gradF g ηl P x cClient cGlob ξ i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ := by
    rw [localNoise_def]; abel
  simp only [xProj_def, hg_split, map_add, map_sub]; abel

section Steps1To4

variable {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
  {prob : Measure Ω} [IsProbabilityMeasure prob]
  {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
  {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}

/-- Deterministic quadratic split in expectation for `‖y_{i,proj}^{t,m} - x_proj^t‖ ^ 2`. -/
theorem integral_norm_localProjIterates_sub_le_split
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) (i : Fin N) {m : ℕ} (hm : m ≤ K) :
    ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i m -
        xProj (P ω) x‖ ^ 2 ∂prob ≤
      2 * ηl ^ 2 * ∫ ω, ‖∑ j : Fin m, xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x
          cClient cGlob (fun a b ↦ ξ a b ω) i j.1) - cClient i + cGlob)‖ ^ 2 ∂prob +
      2 * ηl ^ 2 * ∫ ω, ‖∑ j : Fin m, xProj (P ω) (localNoise gradF g ηl (P ω) x
          cClient cGlob (fun a b ↦ ξ a b ω) i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)‖ ^ 2 ∂prob := by
  have hL2 := round_memLp_iterates_of_orthonormal hA1 hA2 hP_m hP_orth ηl x cClient cGlob
    hξ_m hξ_map hIndep
  have hΔ_L2 := (hL2.1 i m).sub (memLp_xProj_apply hP_m hP_orth (memLp_const x))
  have hD_L2 := memLp_xProj_correctedDir_sum hA1 g ηl hP_m hP_orth x cClient cGlob ξ i m
    (hL2.2.1 i)
  have hN_L2 : MemLp (fun ω ↦ ∑ j : Fin m, xProj (P ω) (localNoise gradF g ηl (P ω) x
      cClient cGlob (fun a b ↦ ξ a b ω) i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)) 2 prob := by
    have hsum : (fun ω ↦ ∑ j : Fin m, xProj (P ω) (localNoise gradF g ηl (P ω) x
        cClient cGlob (fun a b ↦ ξ a b ω) i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)) =
        ∑ j ∈ (Finset.univ : Finset (Fin m)), fun ω ↦ xProj (P ω) (localNoise gradF g ηl (P ω) x
          cClient cGlob (fun a b ↦ ξ a b ω) i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) :=
      funext fun ω ↦ by simp
    rw [hsum]
    exact memLp_finsetSum' Finset.univ fun j _ ↦
      memLp_xProj_apply hP_m hP_orth (hL2.2.2.2 i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)
  have hpt : ∀ ω : Ω, ‖localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i m -
        xProj (P ω) x‖ ^ 2 ≤
      2 * ηl ^ 2 * ‖∑ j : Fin m, xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x
          cClient cGlob (fun a b ↦ ξ a b ω) i j.1) - cClient i + cGlob)‖ ^ 2 +
      2 * ηl ^ 2 * ‖∑ j : Fin m, xProj (P ω) (localNoise gradF g ηl (P ω) x
          cClient cGlob (fun a b ↦ ξ a b ω) i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)‖ ^ 2 := fun ω ↦ by
    rw [localProjIterates_sub_xProj_eq_drift_add_noise gradF g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i hm]
    have hsplit := norm_add_sq_le_two_mul
      ((-ηl) • ∑ j : Fin m, xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i j.1) - cClient i + cGlob))
      ((-ηl) • ∑ j : Fin m, xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩))
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, mul_assoc] using hsplit
  have h2 := (hD_L2.integrable_norm_pow (by norm_num)).const_mul (2 * ηl ^ 2)
  have h3 := (hN_L2.integrable_norm_pow (by norm_num)).const_mul (2 * ηl ^ 2)
  have hmono := integral_mono (hΔ_L2.integrable_norm_pow (by norm_num)) (h2.add h3) hpt
  have hi := integral_add h2 h3
  dsimp only [Pi.add_apply] at hmono hi
  rw [hi, integral_const_mul, integral_const_mul] at hmono
  exact hmono

/-- `L`-smoothness bound on the expected squared norm of the deterministic projected drift sum. -/
theorem integral_drift_sum_norm_sq_le
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) (i : Fin N) (m : ℕ) :
    ∫ ω, ‖∑ j : Fin m, xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x
        cClient cGlob (fun a b ↦ ξ a b ω) i j.1) - cClient i + cGlob)‖ ^ 2 ∂prob ≤
      2 * L ^ 2 * (m : ℝ) * ∑ j : Fin m, ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i j.1 - xProj (P ω) x‖ ^ 2 ∂prob +
      2 * (m : ℝ) ^ 2 * ‖gradF i x - cClient i + cGlob‖ ^ 2 := by
  have hL2 := round_memLp_iterates_of_orthonormal hA1 hA2 hP_m hP_orth ηl x cClient cGlob
    hξ_m hξ_map hIndep
  have hAi := (hasClientLipschitzGrad_iff.1 hA1) i
  have hL0 : 0 ≤ L := hAi.nonneg
  have hD_L2 := memLp_xProj_correctedDir_sum hA1 g ηl hP_m hP_orth x cClient cGlob ξ i m
    (hL2.2.1 i)
  have hΔ_int : ∀ j : Fin m, Integrable (fun ω ↦ ‖localProjIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i j.1 - xProj (P ω) x‖ ^ 2) prob := fun j ↦
    ((hL2.1 i j.1).sub (memLp_xProj_apply hP_m hP_orth (memLp_const x))).integrable_norm_pow
      (by norm_num)
  have hpt : ∀ ω : Ω, ‖∑ j : Fin m, xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x
        cClient cGlob (fun a b ↦ ξ a b ω) i j.1) - cClient i + cGlob)‖ ^ 2 ≤
      2 * L ^ 2 * (m : ℝ) * ∑ j : Fin m, ‖localProjIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i j.1 - xProj (P ω) x‖ ^ 2 +
      2 * (m : ℝ) ^ 2 * ‖gradF i x - cClient i + cGlob‖ ^ 2 := fun ω ↦ by
    have hcs := norm_sum_fin_sq_le m (fun j : Fin m ↦ xProj (P ω) (gradF i (localFullIterates g ηl
      (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j.1) - cClient i + cGlob))
    have hterm : ∀ j : Fin m, ‖xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i j.1) - cClient i + cGlob)‖ ^ 2 ≤
        2 * L ^ 2 * ‖localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j.1 -
          xProj (P ω) x‖ ^ 2 + 2 * ‖gradF i x - cClient i + cGlob‖ ^ 2 := fun j ↦ by
      let dj := gradF i (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i j.1) - cClient i + cGlob
      have hp := pow_le_pow_left₀ (norm_nonneg _) (norm_xProj_le (hP_orth ω) dj) 2
      have hdecomp : dj = (gradF i (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i j.1) - gradF i x) + (gradF i x - cClient i + cGlob) := by
        dsimp only [dj]; abel
      have hsplit := norm_add_sq_le_two_mul (gradF i (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i j.1) - gradF i x) (gradF i x - cClient i + cGlob)
      rw [← hdecomp] at hsplit
      have hlip := pow_le_pow_left₀ (norm_nonneg _) (hAi.lipschitz (localFullIterates g ηl (P ω) x
        cClient cGlob (fun a b ↦ ξ a b ω) i j.1) x) 2
      rw [mul_pow, norm_localFullIterates_sub g ηl (hP_orth ω)] at hlip
      dsimp only [dj] at hp; nlinarith
    have hsum_le : ∑ j : Fin m, ‖xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x cClient
          cGlob (fun a b ↦ ξ a b ω) i j.1) - cClient i + cGlob)‖ ^ 2 ≤
        2 * L ^ 2 * ∑ j : Fin m, ‖localProjIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i j.1 - xProj (P ω) x‖ ^ 2 +
        2 * (m : ℝ) * ‖gradF i x - cClient i + cGlob‖ ^ 2 := by
      calc ∑ j : Fin m, ‖xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω) i j.1) - cClient i + cGlob)‖ ^ 2
          ≤ ∑ j : Fin m, (2 * L ^ 2 * ‖localProjIterates g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω) i j.1 - xProj (P ω) x‖ ^ 2 +
              2 * ‖gradF i x - cClient i + cGlob‖ ^ 2) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = 2 * L ^ 2 * ∑ j : Fin m, ‖localProjIterates g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω) i j.1 - xProj (P ω) x‖ ^ 2 +
            2 * (m : ℝ) * ‖gradF i x - cClient i + cGlob‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hrhs_int := ((integrable_finsetSum Finset.univ fun j _ ↦ hΔ_int j).const_mul
    (2 * L ^ 2 * (m : ℝ))).add (integrable_const (2 * (m : ℝ) ^ 2 *
    ‖gradF i x - cClient i + cGlob‖ ^ 2))
  have hmono := integral_mono (hD_L2.integrable_norm_pow (by norm_num)) hrhs_int hpt
  have hi := integral_add
    ((integrable_finsetSum Finset.univ fun j _ ↦ hΔ_int j).const_mul (2 * L ^ 2 * (m : ℝ)))
    (integrable_const (2 * (m : ℝ) ^ 2 * ‖gradF i x - cClient i + cGlob‖ ^ 2))
  dsimp only [Pi.add_apply] at hmono hi
  rw [hi, integral_const_mul, integral_finsetSum _ fun j _ ↦ hΔ_int j, integral_const,
    probReal_univ, one_smul] at hmono
  exact hmono

private lemma measurable_toEuclideanLin_apply {m n : ℕ} {Ω' : Type*} [mS : MeasurableSpace Ω']
    {A : Ω' → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable[mS] A)
    {f : Ω' → EuclideanSpace ℝ (Fin n)} (hf : Measurable[mS] f) :
    Measurable[mS] (fun ω ↦ (A ω).toEuclideanLin (f ω)) := by
  have hfun : (fun ω ↦ (A ω).toEuclideanLin (f ω)) =
      WithLp.toLp 2 ∘ (fun ω i ↦ ∑ j : Fin n, A ω i j * (f ω).ofLp j) := by ext ω i; rfl
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  have hM : Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) := by
    change Measurable (fun M : Fin m → Fin n → ℝ ↦ M i j)
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact (hM.comp hA).mul (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hf)

private lemma measurable_transpose_apply_fun {d' r' : ℕ} {Ω' : Type*} [mS : MeasurableSpace Ω']
    {P : Ω' → Matrix (Fin r') (Fin d') ℝ} (hP : Measurable[mS] P)
    {f : Ω' → EuclideanSpace ℝ (Fin r')} (hf : Measurable[mS] f) :
    Measurable[mS] (fun ω ↦ (P ω)ᵀ.toEuclideanLin (f ω)) := by
  refine measurable_toEuclideanLin_apply ?_ hf
  change Measurable[mS] (fun ω (j : Fin d') (i : Fin r') ↦ P ω i j)
  refine measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun i ↦ ?_
  have hM : Measurable (fun M : Matrix (Fin r') (Fin d') ℝ ↦ M i j) := by
    change Measurable (fun M : Fin r' → Fin d' → ℝ ↦ M i j)
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact hM.comp hP

private lemma measurable_xProj_const {d' r' : ℕ} {Ω' : Type*} {mS : MeasurableSpace Ω'}
    {P : Ω' → Matrix (Fin r') (Fin d') ℝ} (hP : Measurable[mS] P) (v : EuclideanSpace ℝ (Fin d')) :
    Measurable[mS] (fun ω ↦ xProj (P ω) v) := by
  have hf : (fun M : Matrix (Fin r') (Fin d') ℝ ↦ xProj M v) = fun M ↦ M.toEuclideanLin v :=
    funext fun M ↦ xProj_def M v
  have hm : Measurable (fun M : Matrix (Fin r') (Fin d') ℝ ↦ xProj M v) := by
    rw [hf]; exact (continuous_matrix_toEuclideanLin_apply v).measurable
  exact hm.comp hP

private lemma measurable_blockSigma_localProjIterates_le {d' r' N' K' : ℕ} {Ω' Ωs' : Type*}
    [MeasurableSpace Ωs'] {g : Fin N' → EuclideanSpace ℝ (Fin d') → Ωs' → EuclideanSpace ℝ (Fin d')}
    (hg : ∀ i, StronglyMeasurable (Function.uncurry (g i))) (ηl : ℝ)
    (P : Ω' → Matrix (Fin r') (Fin d') ℝ) (x : EuclideanSpace ℝ (Fin d'))
    (cClient : Fin N' → EuclideanSpace ℝ (Fin d')) (cGlob : EuclideanSpace ℝ (Fin d'))
    (ξ : Fin N' → Fin K' → Ω' → Ωs') (i : Fin N') (l : Fin K') :
    ∀ m ≤ l.1, Measurable[blockSigma (roundFamily P ξ) ({some (i, l)}ᶜ)]
      (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i m) := by
  let S : Set (Option (Fin N' × Fin K')) := {some (i, l)}ᶜ
  have hP_m : Measurable[blockSigma (roundFamily P ξ) S] P :=
    measurable_P_blockSigma P ξ (by simp [S])
  intro m hm
  induction m with
  | zero =>
    have h0 : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i 0) =
        fun ω ↦ xProj (P ω) x := funext fun ω ↦ localProjIterates_zero _ _ _ _ _ _ _ _
    rw [h0]; exact measurable_xProj_const hP_m x
  | succ m ih =>
    have hm_lt_l : m < l.1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
    have hm_lt_K : m < K' := hm_lt_l.trans l.2
    have hcongr : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i (m + 1)) =
        fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i m -
          ηl • (xProj (P ω) (g i ((P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x
            cClient cGlob (fun a b ↦ ξ a b ω) i m) + xRes (P ω) x)
            (ξ i ⟨m, hm_lt_K⟩ ω)) - xProj (P ω) (cClient i) + xProj (P ω) cGlob) :=
      funext fun ω ↦ localProjIterates_succ_of_lt _ _ _ _ _ _ _ _ hm_lt_K
    rw [hcongr]
    have ih' := ih hm_lt_l.le
    have hT := measurable_transpose_apply_fun (mS := blockSigma (roundFamily P ξ) S) hP_m ih'
    have hxRes_m : Measurable[blockSigma (roundFamily P ξ) S] (fun ω ↦ xRes (P ω) x) :=
      (continuous_xRes_apply x).measurable.comp hP_m
    have hξm_in : some (i, ⟨m, hm_lt_K⟩) ∈ S := by
      simp only [S, Set.mem_compl_iff, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq]
      exact fun h ↦ hm_lt_l.ne (congrArg Fin.val h.2)
    have hg_m := (hg i).measurable.comp
      ((hT.add hxRes_m).prodMk (measurable_xi_blockSigma P ξ hξm_in))
    have hproj_g : Measurable[blockSigma (roundFamily P ξ) S] (fun ω ↦ xProj (P ω) (g i
        ((P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i m) + xRes (P ω) x) (ξ i ⟨m, hm_lt_K⟩ ω))) := by
      simp only [xProj_def]
      exact measurable_toEuclideanLin_apply (mS := blockSigma (roundFamily P ξ) S) hP_m hg_m
    exact ih'.sub (((hproj_g.sub (measurable_xProj_const hP_m (cClient i))).add
      (measurable_xProj_const hP_m cGlob)).const_smul ηl)

private lemma measurable_blockSigma_localFullIterates_le {d' r' N' K' : ℕ} {Ω' Ωs' : Type*}
    [MeasurableSpace Ωs'] {g : Fin N' → EuclideanSpace ℝ (Fin d') → Ωs' → EuclideanSpace ℝ (Fin d')}
    (hg : ∀ i, StronglyMeasurable (Function.uncurry (g i))) (ηl : ℝ)
    (P : Ω' → Matrix (Fin r') (Fin d') ℝ) (x : EuclideanSpace ℝ (Fin d'))
    (cClient : Fin N' → EuclideanSpace ℝ (Fin d')) (cGlob : EuclideanSpace ℝ (Fin d'))
    (ξ : Fin N' → Fin K' → Ω' → Ωs') (i : Fin N') (l : Fin K') {m : ℕ} (hm : m ≤ l.1) :
    Measurable[blockSigma (roundFamily P ξ) ({some (i, l)}ᶜ)]
      (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i m) := by
  let S : Set (Option (Fin N' × Fin K')) := {some (i, l)}ᶜ
  have hP_m : Measurable[blockSigma (roundFamily P ξ) S] P :=
    measurable_P_blockSigma P ξ (by simp [S])
  have hProj := measurable_blockSigma_localProjIterates_le hg ηl P x cClient cGlob ξ i l m hm
  have hfun : (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i m) =
      fun ω ↦ (P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i m) + xRes (P ω) x :=
    funext fun ω ↦ localFullIterates_def _ _ _ _ _ _ _ _ _
  rw [hfun]
  exact (measurable_transpose_apply_fun (mS := blockSigma (roundFamily P ξ) S) hP_m hProj).add
    ((continuous_xRes_apply x).measurable.comp hP_m)

/-- Cross-step orthogonality of projected gradient noise `E[⟪P ξ_{i,j}, P ξ_{i,l}⟫] = 0` for
`j < l < K`. -/
theorem integral_inner_xProj_localNoise_eq_zero
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) (i : Fin N) {j l : Fin K} (hjl : j.1 < l.1) :
    ∫ ω, ⟪xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j),
      xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i l)⟫
      ∂prob = 0 := by
  have hg_sm : ∀ a, StronglyMeasurable (Function.uncurry (g a)) :=
    fun a ↦ (hA2 a).stronglyMeasurable
  have hAi := (hasClientLipschitzGrad_iff.1 hA1) i
  have hL2 := round_memLp_iterates_of_orthonormal hA1 hA2 hP_m hP_orth ηl x cClient cGlob
    hξ_m hξ_map hIndep
  have hm := measurable_round_quantities hg_sm ηl x cClient cGlob hP_m hξ_m
  let W : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (projMat (P ω)).toEuclideanLin
    (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j)
  let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob
    (fun a b ↦ ξ a b ω) i l.1
  let S : Set (Option (Fin N × Fin K)) := {some (i, l)}ᶜ
  have hP_b : Measurable[blockSigma (roundFamily P ξ) S] P :=
    measurable_P_blockSigma P ξ (by simp [S])
  have hYj_b := measurable_blockSigma_localFullIterates_le hg_sm ηl P x cClient cGlob ξ i l hjl.le
  have hξj_in : some (i, j) ∈ S := by
    simp only [S, Set.mem_compl_iff, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq]
    exact fun h ↦ hjl.ne (congrArg Fin.val h.2)
  have hgj_b : Measurable[blockSigma (roundFamily P ξ) S]
      (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j) := by
    have hfun : (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j) =
        fun ω ↦ g i (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j.1)
          (ξ i j ω) :=
      funext fun ω ↦ localGrad_def g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j
    rw [hfun]; exact (hg_sm i).measurable.comp (hYj_b.prodMk (measurable_xi_blockSigma P ξ hξj_in))
  have hnj_b : Measurable[blockSigma (roundFamily P ξ) S]
      (fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j) := by
    have hfun : (fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j) =
        fun ω ↦ localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j - gradF i
          (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j.1) :=
      funext fun ω ↦ localNoise_def gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j
    rw [hfun]; exact hgj_b.sub (hAi.continuous_grad.measurable.comp hYj_b)
  have hW_b : Measurable[blockSigma (roundFamily P ξ) S] W := by
    have hfun : W = fun ω ↦ (P ω)ᵀ.toEuclideanLin ((P ω).toEuclideanLin (localNoise gradF g ηl
        (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j)) := funext fun ω ↦ by
      dsimp only [W]; rw [← transpose_toEuclideanLin_xProj, xProj_def]
    rw [hfun]
    exact measurable_transpose_apply_fun (mS := blockSigma (roundFamily P ξ) S) hP_b
      (measurable_toEuclideanLin_apply (mS := blockSigma (roundFamily P ξ) S) hP_b hnj_b)
  have hY_b := measurable_blockSigma_localFullIterates_le hg_sm ηl P x cClient cGlob ξ i l le_rfl
  have hnot : some (i, l) ∉ S := by simp [S]
  have hIndep_WY := indepFun_of_blockSigma_not_mem hP_m hξ_m hIndep hnot (hW_b.prodMk hY_b)
  have hle : blockSigma (roundFamily P ξ) S ≤ (inferInstance : MeasurableSpace Ω) :=
    blockSigma_le _ fun o _ ↦ measurable_roundFamily hP_m hξ_m o
  have hOrac := oracle_indep_facts (hA2 i) ⟨L, hAi.lipschitz⟩ (hW_b.mono hle le_rfl)
    (memLp_projMat_apply hP_m hP_orth (hL2.2.2.2 i j)) (hm.2.1 i l.1) (hL2.2.1 i l.1)
    (hξ_m i l) (hξ_map i l) hIndep_WY
  have hcongr : (fun ω ↦ ⟪xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i j),
      xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i l)⟫) =
      fun ω ↦ ⟪W ω, g i (Y ω) (ξ i l ω) - gradF i (Y ω)⟫ := by
    ext ω
    have hnl : localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i l =
        g i (Y ω) (ξ i l ω) - gradF i (Y ω) := by rw [localNoise_def, localGrad_def]
    rw [hnl, real_inner_comm, xProj_def, inner_toEuclideanLin_left_transpose, real_inner_comm]
    dsimp only [W]; rw [transpose_toEuclideanLin_xProj]
  rw [hcongr]; exact hOrac.2.2.2

/-- Projected single-step noise variance bound `E[‖P ξ_{i,j}‖ ^ 2] ≤ σ ^ 2`. -/
theorem integral_norm_xProj_localNoise_sq_le
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) (i : Fin N) (j : Fin K) :
    ∫ ω, ‖xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i j)‖ ^ 2 ∂prob ≤ σ ^ 2 := by
  have hg_sm : ∀ a, StronglyMeasurable (Function.uncurry (g a)) :=
    fun a ↦ (hA2 a).stronglyMeasurable
  have hAi := (hasClientLipschitzGrad_iff.1 hA1) i
  have hL2 := round_memLp_iterates_of_orthonormal hA1 hA2 hP_m hP_orth ηl x cClient cGlob
    hξ_m hξ_map hIndep
  have hm := measurable_round_quantities hg_sm ηl x cClient cGlob hP_m hξ_m
  have hO := oracle_facts_at_step hg_sm hAi (hA2 i) hP_m ηl x cClient cGlob hξ_m hIndep i j
    (hξ_map i j) (hm.2.1 i j.1) (hL2.2.1 i j.1)
  have hmono : ∫ ω, ‖xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i j)‖ ^ 2 ∂prob ≤
      ∫ ω, ‖localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j‖ ^ 2 ∂prob :=
    integral_mono ((memLp_xProj_apply hP_m hP_orth (hL2.2.2.2 i j)).integrable_norm_pow
      (by norm_num)) ((hL2.2.2.2 i j).integrable_norm_pow (by norm_num))
      (fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_xProj_le (hP_orth ω) _) 2)
  have hcongr : (fun ω ↦ ‖localNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i j‖ ^ 2) =
      fun ω ↦ ‖g i (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i j.1)
        (ξ i j ω) - gradF i (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i j.1)‖ ^ 2 := by ext ω; rw [localNoise_def, localGrad_def]
  rw [hcongr] at hmono; exact hmono.trans hO.2.2

/-- Variance additivity bound for the projected noise sum
`E[‖∑_{j < m} P ξ_{i,j}‖ ^ 2] ≤ m * σ ^ 2` for `m ≤ K`. -/
theorem integral_sum_xProj_localNoise_sq_le
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) (i : Fin N) {m : ℕ} (hm : m ≤ K) :
    ∫ ω, ‖∑ j : Fin m, xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)‖ ^ 2 ∂prob ≤ (m : ℝ) * σ ^ 2 := by
  have hL2 := round_memLp_iterates_of_orthonormal hA1 hA2 hP_m hP_orth ηl x cClient cGlob
    hξ_m hξ_map hIndep
  let Z : Fin m → Ω → EuclideanSpace ℝ (Fin r) := fun j ω ↦ xProj (P ω) (localNoise gradF g ηl
    (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)
  have hZ_L2 : ∀ j : Fin m, MemLp (Z j) 2 prob := fun j ↦
    memLp_xProj_apply hP_m hP_orth (hL2.2.2.2 i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)
  have hZ_int : ∀ j l : Fin m, Integrable (fun ω ↦ ⟪Z j ω, Z l ω⟫) prob := fun j l ↦
    integrable_inner_of_memLp (hZ_L2 j) (hZ_L2 l)
  have hexpand : (fun ω ↦ ‖∑ j : Fin m, Z j ω‖ ^ 2) =
      fun ω ↦ ∑ j : Fin m, ∑ l : Fin m, ⟪Z j ω, Z l ω⟫ := by
    ext ω; rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _
  have hcross : ∀ j l : Fin m, j ≠ l → ∫ ω, ⟪Z j ω, Z l ω⟫ ∂prob = 0 := fun j l hne ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact integral_inner_xProj_localNoise_eq_zero hA1 hA2 hP_m hP_orth ηl x cClient cGlob
        hξ_m hξ_map hIndep i hlt
    · have hcomm : (fun ω ↦ ⟪Z j ω, Z l ω⟫) = fun ω ↦ ⟪Z l ω, Z j ω⟫ :=
        funext fun ω ↦ real_inner_comm (Z l ω) (Z j ω)
      rw [hcomm]
      exact integral_inner_xProj_localNoise_eq_zero hA1 hA2 hP_m hP_orth ηl x cClient cGlob
        hξ_m hξ_map hIndep i hgt
  rw [hexpand, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hZ_int j l]
  calc ∑ j : Fin m, ∫ ω, ∑ l : Fin m, ⟪Z j ω, Z l ω⟫ ∂prob
      = ∑ j : Fin m, ∑ l : Fin m, ∫ ω, ⟪Z j ω, Z l ω⟫ ∂prob :=
        Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun l _ ↦ hZ_int j l
    _ = ∑ j : Fin m, ∫ ω, ‖Z j ω‖ ^ 2 ∂prob := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ hcross j l hlj.symm) (by simp)]
        simp_rw [real_inner_self_eq_norm_sq]
    _ ≤ ∑ _j : Fin m, σ ^ 2 := Finset.sum_le_sum fun j _ ↦
        integral_norm_xProj_localNoise_sq_le hA1 hA2 hP_m hP_orth ηl x cClient cGlob
          hξ_m hξ_map hIndep i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩
    _ = (m : ℝ) * σ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Steps1To4

section Step5AndStep6

private lemma scalar_geom_step {α C s s' : ℝ} {k : ℕ} (hα0 : 0 ≤ α)
    (hs' : s' ≤ (1 + α) * s + C) (hih : α * s + C ≤ C * (1 + α) ^ k) :
    α * s' + C ≤ C * (1 + α) ^ (k + 1) := by
  have h1 : α * s' + C ≤ α * ((1 + α) * s + C) + C := by nlinarith
  have h2 : α * ((1 + α) * s + C) + C = (1 + α) * (α * s + C) := by ring
  have h3 : (1 + α) * (α * s + C) ≤ (1 + α) * (C * (1 + α) ^ k) :=
    mul_le_mul_of_nonneg_left hih (by linarith)
  have h4 : (1 + α) * (C * (1 + α) ^ k) = C * (1 + α) ^ (k + 1) := by rw [pow_succ']; ring
  linarith

/-- Scalar drift recurrence bound avoiding division by `α`. -/
theorem drift_recurrence_le {e : ℕ → ℝ} {α C : ℝ} {K : ℕ}
    (hα0 : 0 ≤ α) (hC0 : 0 ≤ C) (he0 : e 0 = 0)
    (hstep : ∀ k ≤ K, e k ≤ α * (∑ j ∈ Finset.range k, e j) + C) :
    (∀ k ≤ K, ∑ j ∈ Finset.range (k + 1), e j ≤ (1 + α) * (∑ j ∈ Finset.range k, e j) + C) ∧
      (∀ k ≤ K, α * (∑ j ∈ Finset.range k, e j) + C ≤ C * (1 + α) ^ k) ∧
      (∀ k < K, e (k + 1) ≤ C * (1 + α) ^ k) ∧
      ((K : ℝ) * α ≤ 1 → ∀ k ≤ K, e k ≤ 3 * C) := by
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, e j
  have hS_step : ∀ k ≤ K, S (k + 1) ≤ (1 + α) * S k + C := fun k hk ↦ by
    dsimp only [S]; rw [Finset.sum_range_succ]; linarith [hstep k hk]
  have hS_pow : ∀ k ≤ K, α * S k + C ≤ C * (1 + α) ^ k := by
    intro k hk
    induction k with
    | zero => simp [S]
    | succ k ih =>
      exact scalar_geom_step hα0 (hS_step k (Nat.le_of_succ_le hk)) (ih (Nat.le_of_succ_le hk))
  have hS1_pow : ∀ k < K, α * S (k + 1) + C ≤ C * (1 + α) ^ k := by
    intro k hk
    induction k with
    | zero =>
      have hS1 : S 1 = 0 := by simp [S, he0]
      rw [hS1, mul_zero, zero_add, pow_zero, mul_one]
    | succ k ih => exact scalar_geom_step hα0 (hS_step (k + 1) hk.le) (ih (Nat.lt_of_succ_lt hk))
  have he_succ : ∀ k < K, e (k + 1) ≤ C * (1 + α) ^ k := fun k hk ↦
    (hstep (k + 1) hk).trans (hS1_pow k hk)
  have he_three : (K : ℝ) * α ≤ 1 → ∀ k ≤ K, e k ≤ 3 * C := fun hKα k hk ↦ by
    cases k with
    | zero => rw [he0]; linarith
    | succ m =>
      have hexp : (1 + α) ^ m ≤ 3 := by
        have h1 : 1 + α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
        have h2 : (1 + α) ^ m ≤ (Real.exp α) ^ m := pow_le_pow_left₀ (by linarith) h1 m
        have h3 : (Real.exp α) ^ m = Real.exp ((m : ℝ) * α) := (Real.exp_nat_mul α m).symm
        have hmα : (m : ℝ) * α ≤ 1 :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_of_lt hk)) hα0).trans hKα
        have h4 : Real.exp ((m : ℝ) * α) ≤ Real.exp 1 := Real.exp_le_exp.2 hmα
        have h5 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        linarith
      calc e (m + 1) ≤ C * (1 + α) ^ m := he_succ m hk
        _ ≤ C * 3 := mul_le_mul_of_nonneg_left hexp hC0
        _ = 3 * C := by ring
  exact ⟨hS_step, hS_pow, he_succ, he_three⟩

variable {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
  {prob : Measure Ω} [IsProbabilityMeasure prob]
  {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
  {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}

/-- Per-client subspace drift bound under `L`-smoothness, bounded-variance independent
stochastic gradients, measurable orthonormal-row projector `P`, and `2 * K * L * ηl ≤ 1`. -/
theorem clientDrift_bound (hK : 0 < K) (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    {ηl : ℝ} (hηl0 : 0 ≤ ηl) (hηl : 2 * (K : ℝ) * L * ηl ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) (i : Fin N) :
    clientDrift g ηl P x cClient cGlob ξ prob i ≤ 6 * (K : ℝ) ^ 2 * ηl ^ 2 * σ ^ 2 +
      12 * (K : ℝ) ^ 3 * ηl ^ 2 * ‖gradF i x - cClient i + cGlob‖ ^ 2 := by
  have hL0 : 0 ≤ L := ((hasClientLipschitzGrad_iff.1 hA1) i).nonneg
  let e : ℕ → ℝ := fun k ↦ ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob
    (fun a b ↦ ξ a b ω) i k - xProj (P ω) x‖ ^ 2 ∂prob
  let G : ℝ := ‖gradF i x - cClient i + cGlob‖ ^ 2
  let α : ℝ := 4 * ηl ^ 2 * L ^ 2 * K
  let C : ℝ := 4 * ηl ^ 2 * (K : ℝ) ^ 2 * G + 2 * ηl ^ 2 * K * σ ^ 2
  have hstep : ∀ k ≤ K, e k ≤ α * (∑ j ∈ Finset.range k, e j) + C := fun k hk ↦ by
    have hsplit := integral_norm_localProjIterates_sub_le_split hA1 hA2 hP_m hP_orth ηl x
      cClient cGlob hξ_m hξ_map hIndep i hk
    have hdrift := integral_drift_sum_norm_sq_le hA1 hA2 hP_m hP_orth ηl x cClient cGlob
      hξ_m hξ_map hIndep i k
    have hnoise := integral_sum_xProj_localNoise_sq_le hA1 hA2 hP_m hP_orth ηl x cClient cGlob
      hξ_m hξ_map hIndep i hk
    have hk_le : (k : ℝ) ≤ K := Nat.cast_le.2 hk
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, e j :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hcomb : e k ≤ 4 * ηl ^ 2 * L ^ 2 * (k : ℝ) * (∑ j ∈ Finset.range k, e j) +
        4 * ηl ^ 2 * (k : ℝ) ^ 2 * G + 2 * ηl ^ 2 * (k : ℝ) * σ ^ 2 := by
      dsimp only [e, G] at hsplit hdrift hnoise ⊢
      rw [← Fin.sum_univ_eq_sum_range e k]
      nlinarith [sq_nonneg ηl]
    have ht1 : 4 * ηl ^ 2 * L ^ 2 * (k : ℝ) * (∑ j ∈ Finset.range k, e j) ≤
        α * (∑ j ∈ Finset.range k, e j) := by dsimp only [α]; gcongr
    have ht2 : 4 * ηl ^ 2 * (k : ℝ) ^ 2 * G ≤ 4 * ηl ^ 2 * (K : ℝ) ^ 2 * G := by
      have hk_sq := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2; gcongr
    have ht3 : 2 * ηl ^ 2 * (k : ℝ) * σ ^ 2 ≤ 2 * ηl ^ 2 * (K : ℝ) * σ ^ 2 := by gcongr
    dsimp only [C]; linarith
  have hKα : (K : ℝ) * α ≤ 1 := by
    have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hsq : (2 * (K : ℝ) * L * ηl) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hηl 2
    have hα_inv : α ≤ 1 / (K : ℝ) := by rw [le_div_iff₀ hK0]; dsimp only [α]; linarith
    exact (mul_le_mul_of_nonneg_left hα_inv hK0.le).trans (by rw [one_div, mul_inv_cancel₀ hK0.ne'])
  have hrec := (drift_recurrence_le (by positivity) (by positivity)
    (by simp [e, localProjIterates_zero]) hstep).2.2.2 hKα
  rw [clientDrift_eq]
  calc ∑ k ∈ Finset.range K, e k ≤ ∑ _k ∈ Finset.range K, (3 * C) :=
        Finset.sum_le_sum fun k hk ↦ hrec k (Finset.mem_range.1 hk).le
    _ = (K : ℝ) * (3 * C) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 6 * (K : ℝ) ^ 2 * ηl ^ 2 * σ ^ 2 + 12 * (K : ℝ) ^ 3 * ηl ^ 2 * G := by
        dsimp only [C]; ring

/-- Client drift bound formulated directly with `IsRandomSubspaceProjector`. -/
theorem clientDrift_bound_of_projector (hK : 0 < K) (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    {ηl : ℝ} (hηl0 : 0 ≤ ηl) (hηl : 2 * (K : ℝ) * L * ηl ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) (i : Fin N) :
    clientDrift g ηl P x cClient cGlob ξ prob i ≤ 6 * (K : ℝ) ^ 2 * ηl ^ 2 * σ ^ 2 +
      12 * (K : ℝ) ^ 3 * ηl ^ 2 * ‖gradF i x - cClient i + cGlob‖ ^ 2 :=
  clientDrift_bound hK hA1 hA2 hP.measurable hP.isOrthonormalCols hηl0 hηl x cClient cGlob
    hξ_m hξ_map hIndep i

/-- Client drift bound with inverse stepsize condition `0 < L` and `ηl ≤ (2 * K * L)⁻¹`. -/
theorem clientDrift_bound_of_inv (hK : 0 < K) (hL : 0 < L)
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    {ηl : ℝ} (hηl0 : 0 ≤ ηl) (hηl : ηl ≤ (2 * (K : ℝ) * L)⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) (i : Fin N) :
    clientDrift g ηl P x cClient cGlob ξ prob i ≤ 6 * (K : ℝ) ^ 2 * ηl ^ 2 * σ ^ 2 +
      12 * (K : ℝ) ^ 3 * ηl ^ 2 * ‖gradF i x - cClient i + cGlob‖ ^ 2 := by
  have h2KL_pos : 0 < 2 * (K : ℝ) * L := by positivity
  exact clientDrift_bound hK hA1 hA2 hP_m hP_orth hηl0
    ((mul_le_mul_of_nonneg_left hηl h2KL_pos.le).trans (mul_inv_cancel₀ h2KL_pos.ne').le)
    x cClient cGlob hξ_m hξ_map hIndep i

/-- Average projected drift bound in terms of `σ ^ 2` and averaged corrected client gradients. -/
theorem avgProjectedDrift_bound (hN : 0 < N) (hK : 0 < K)
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    {ηl : ℝ} (hηl0 : 0 ≤ ηl) (hηl : 2 * (K : ℝ) * L * ηl ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    avgProjectedDrift g ηl P x cClient cGlob ξ prob ≤ 6 * (K : ℝ) * ηl ^ 2 * σ ^ 2 +
      12 * (K : ℝ) ^ 2 * ηl ^ 2 *
        ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradF i x - cClient i + cGlob‖ ^ 2) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hsum : ∑ i : Fin N, clientDrift g ηl P x cClient cGlob ξ prob i ≤
      (N : ℝ) * (6 * (K : ℝ) ^ 2 * ηl ^ 2 * σ ^ 2) +
        12 * (K : ℝ) ^ 3 * ηl ^ 2 * ∑ i : Fin N, ‖gradF i x - cClient i + cGlob‖ ^ 2 := by
    calc ∑ i : Fin N, clientDrift g ηl P x cClient cGlob ξ prob i
        ≤ ∑ i : Fin N, (6 * (K : ℝ) ^ 2 * ηl ^ 2 * σ ^ 2 +
            12 * (K : ℝ) ^ 3 * ηl ^ 2 * ‖gradF i x - cClient i + cGlob‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ clientDrift_bound hK hA1 hA2 hP_m hP_orth hηl0 hηl
            x cClient cGlob hξ_m hξ_map hIndep i
      _ = (N : ℝ) * (6 * (K : ℝ) ^ 2 * ηl ^ 2 * σ ^ 2) +
          12 * (K : ℝ) ^ 3 * ηl ^ 2 * ∑ i : Fin N, ‖gradF i x - cClient i + cGlob‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
  rw [avgProjectedDrift_def]
  calc ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, clientDrift g ηl P x cClient cGlob ξ prob i
      ≤ ((N : ℝ) * K)⁻¹ * ((N : ℝ) * (6 * (K : ℝ) ^ 2 * ηl ^ 2 * σ ^ 2) +
          12 * (K : ℝ) ^ 3 * ηl ^ 2 * ∑ i : Fin N, ‖gradF i x - cClient i + cGlob‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 6 * (K : ℝ) * ηl ^ 2 * σ ^ 2 + 12 * (K : ℝ) ^ 2 * ηl ^ 2 *
          ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradF i x - cClient i + cGlob‖ ^ 2) := by
        field_simp [hN_ne, hK_ne]

private lemma sum_norm_sub_avg_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N' : ℕ} (hN : 0 < N') (u : Fin N' → E) :
    ∑ i : Fin N', ‖u i - (N' : ℝ)⁻¹ • ∑ j : Fin N', u j‖ ^ 2 ≤ ∑ i : Fin N', ‖u i‖ ^ 2 := by
  let uBar : E := (N' : ℝ)⁻¹ • ∑ j : Fin N', u j
  have hN_ne : (N' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hsum_u : ∑ i : Fin N', u i = (N' : ℝ) • uBar := by
    dsimp only [uBar]; rw [smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
  have hidentity : ∑ i : Fin N', ‖u i - uBar‖ ^ 2 =
      (∑ i : Fin N', ‖u i‖ ^ 2) - (N' : ℝ) * ‖uBar‖ ^ 2 := by
    have hpt : ∀ i : Fin N', ‖u i - uBar‖ ^ 2 = ‖u i‖ ^ 2 - 2 * ⟪u i, uBar⟫ + ‖uBar‖ ^ 2 :=
      fun i ↦ norm_sub_sq_real (u i) uBar
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
      hsum_u, real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  dsimp only [uBar] at hidentity
  linarith [mul_nonneg (Nat.cast_nonneg N') (sq_nonneg ‖(N' : ℝ)⁻¹ • ∑ j : Fin N', u j‖)]

/-- Average projected drift bound in terms of control-variate error and global gradient when
`cGlob = (N : ℝ)⁻¹ • ∑ i, cClient i`. -/
theorem avgProjectedDrift_bound_ctrl (hN : 0 < N) (hK : 0 < K)
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    {ηl : ℝ} (hηl0 : 0 ≤ ηl) (hηl : 2 * (K : ℝ) * L * ηl ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    {cGlob : EuclideanSpace ℝ (Fin d)} (hc : cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, cClient i)
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    avgProjectedDrift g ηl P x cClient cGlob ξ prob ≤ 6 * (K : ℝ) * ηl ^ 2 * σ ^ 2 +
      24 * (K : ℝ) ^ 2 * ηl ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖cClient i - gradF i x‖ ^ 2) +
      24 * (K : ℝ) ^ 2 * ηl ^ 2 * ‖globalGrad gradF x‖ ^ 2 := by
  let u : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ cClient i - gradF i x
  let uBar : EuclideanSpace ℝ (Fin d) := (N : ℝ)⁻¹ • ∑ j : Fin N, u j
  have huBar : uBar = cGlob - globalGrad gradF x := by
    dsimp only [uBar, u]; rw [Finset.sum_sub_distrib, smul_sub, ← hc, ← globalGrad_def]
  have hterm : ∀ i : Fin N, ‖gradF i x - cClient i + cGlob‖ ^ 2 ≤
      2 * ‖u i - uBar‖ ^ 2 + 2 * ‖globalGrad gradF x‖ ^ 2 := fun i ↦ by
    have heq : gradF i x - cClient i + cGlob = (-(u i - uBar)) + globalGrad gradF x := by
      rw [huBar]; dsimp only [u]; abel
    rw [heq]
    simpa only [norm_neg] using norm_add_sq_le_two_mul (-(u i - uBar)) (globalGrad gradF x)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hsum_le : ∑ i : Fin N, ‖gradF i x - cClient i + cGlob‖ ^ 2 ≤
      2 * ∑ i : Fin N, ‖u i‖ ^ 2 + 2 * (N : ℝ) * ‖globalGrad gradF x‖ ^ 2 := by
    calc ∑ i : Fin N, ‖gradF i x - cClient i + cGlob‖ ^ 2
        ≤ ∑ i : Fin N, (2 * ‖u i - uBar‖ ^ 2 + 2 * ‖globalGrad gradF x‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 2 * ∑ i : Fin N, ‖u i - uBar‖ ^ 2 + 2 * (N : ℝ) * ‖globalGrad gradF x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * ∑ i : Fin N, ‖u i‖ ^ 2 + 2 * (N : ℝ) * ‖globalGrad gradF x‖ ^ 2 := by
          have hvar := sum_norm_sub_avg_sq_le hN u
          dsimp only [uBar] at hvar ⊢; linarith
  have hG : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradF i x - cClient i + cGlob‖ ^ 2 ≤
      2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖cClient i - gradF i x‖ ^ 2) +
        2 * ‖globalGrad gradF x‖ ^ 2 := by
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradF i x - cClient i + cGlob‖ ^ 2
        ≤ (N : ℝ)⁻¹ * (2 * ∑ i : Fin N, ‖u i‖ ^ 2 + 2 * (N : ℝ) * ‖globalGrad gradF x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖cClient i - gradF i x‖ ^ 2) +
            2 * ‖globalGrad gradF x‖ ^ 2 := by dsimp only [u]; field_simp [hN_ne]
  have hbase := avgProjectedDrift_bound hN hK hA1 hA2 hP_m hP_orth hηl0 hηl x cClient cGlob
    hξ_m hξ_map hIndep
  have hcoeff : 0 ≤ 12 * (K : ℝ) ^ 2 * ηl ^ 2 := by positivity
  nlinarith

end Step5AndStep6

end Papers.arxiv_2604_25467

end
