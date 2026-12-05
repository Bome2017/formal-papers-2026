module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu and Xian Yu, "Residuals-based Offline Reinforcement Learning", arXiv:2604.01378 (v1),
https://arxiv.org/abs/2604.01378. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2604.01378/README.md. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2604_01378.PolicyEvaluation

/-!
# Asymptotic Consistency of the Residuals-Based Bellman Fixed Point

This module formalizes the deterministic Bellman perturbation analysis and asymptotic consistency
guarantees from Section 3.2 (`sec:consistency`) of Qing Zhu and Xian Yu, "Residuals-based Offline
Reinforcement Learning" (`arXiv:2604.01378v1`):

1. **Deterministic Bellman perturbation bounds** (`\label{eq: Q and T}`, `\label{thm:consistency}`):
   `Papers.«arxiv-2604.01378».norm_residualsQ_sub_trueQ_le`,
   `Papers.«arxiv-2604.01378».abs_residualsBellmanOp_trueQ_sub_trueQ_le`, and
   `Papers.«arxiv-2604.01378».enorm_residualsQ_sub_trueQ_le`.
2. **Consistency and uniform LLN conditions** (`\label{ass:regression estimate consistency}`,
   `\label{ass:LLN}`): `Papers.«arxiv-2604.01378».IsUnifConsistentRegression`,
   `Papers.«arxiv-2604.01378».IsEmpConsistentRegression`, and
   `Papers.«arxiv-2604.01378».IsUnifLLNValue`.
3. **Asymptotic optimality of $\hat{Q}_N$, $\hat{V}_N$, and greedy policies**
   (`\label{thm:consistency}`, `\label{coro:vn consistency}`):
   `Papers.«arxiv-2604.01378».tendstoInMeasure_residualsQ`,
   `Papers.«arxiv-2604.01378».tendsto_prob_norm_residualsQ_sub_trueQ_gt`,
   `Papers.«arxiv-2604.01378».tendstoInMeasure_residualsV`,
   `Papers.«arxiv-2604.01378».tendsto_prob_norm_residualsV_sub_trueV_gt`, and
   `Papers.«arxiv-2604.01378».tendsto_prob_greedyPolicy_suboptimality_gt`.

## Main declarations

* `Papers.«arxiv-2604.01378».norm_residualsQ_sub_trueQ_le`,
  `Papers.«arxiv-2604.01378».abs_residualsBellmanOp_trueQ_sub_trueQ_le`,
  `Papers.«arxiv-2604.01378».enorm_residualsQ_sub_trueQ_le`.
* `Papers.«arxiv-2604.01378».IsUnifConsistentRegression`,
  `Papers.«arxiv-2604.01378».IsEmpConsistentRegression`,
  `Papers.«arxiv-2604.01378».IsUnifLLNValue`.
* `Papers.«arxiv-2604.01378».tendstoInMeasure_residualsQ`,
  `Papers.«arxiv-2604.01378».tendsto_prob_norm_residualsQ_sub_trueQ_gt`,
  `Papers.«arxiv-2604.01378».tendstoInMeasure_residualsV`,
  `Papers.«arxiv-2604.01378».tendsto_prob_norm_residualsV_sub_trueV_gt`,
  `Papers.«arxiv-2604.01378».tendsto_prob_greedyPolicy_suboptimality_gt`.

## Source correspondence

* `main.tex` (`arXiv:2604.01378v1`):
  * `\label{eq: Q and T}`: `Papers.«arxiv-2604.01378».norm_residualsQ_sub_trueQ_le`.
  * `\label{ass:regression estimate consistency}`:
    `Papers.«arxiv-2604.01378».IsUnifConsistentRegression`,
    `Papers.«arxiv-2604.01378».IsEmpConsistentRegression`.
  * `\label{ass:LLN}`: `Papers.«arxiv-2604.01378».IsUnifLLNValue`.
  * `\label{thm:consistency}`: `Papers.«arxiv-2604.01378».tendstoInMeasure_residualsQ`,
    `Papers.«arxiv-2604.01378».tendsto_prob_norm_residualsQ_sub_trueQ_gt`.
  * `\label{coro:vn consistency}`: `Papers.«arxiv-2604.01378».tendstoInMeasure_residualsV`,
    `Papers.«arxiv-2604.01378».tendsto_prob_norm_residualsV_sub_trueV_gt`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2604_01378

/-! ### 1. Deterministic Bellman perturbation bounds -/

section DeterministicHelpers

private lemma abs_inv_nat_sum_sub_le {N : ℕ} (f g : Fin N → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hfg : ∀ i : Fin N, |f i - g i| ≤ M) :
    |(N : ℝ)⁻¹ * ∑ i : Fin N, f i - (N : ℝ)⁻¹ * ∑ i : Fin N, g i| ≤ M := by
  have hsub : (N : ℝ)⁻¹ * ∑ i : Fin N, f i - (N : ℝ)⁻¹ * ∑ i : Fin N, g i =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (f i - g i) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hM
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    calc
      (N : ℝ)⁻¹ * |∑ i : Fin N, (f i - g i)|
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |f i - g i| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ Finset.univ)
              (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hfg i)
              (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hNne]

/-- General contraction fixed-point perturbation bound: if `T₁` is `γ`-Lipschitz with fixed point
`x₁` and `T₂ x₂ = x₂`, then `‖x₁ - x₂‖ ≤ (1 - γ)⁻¹ * ‖T₁ x₂ - x₂‖`. -/
theorem norm_fixedPoint_sub_fixedPoint_le {X : Type*} [NormedAddCommGroup X]
    {T₁ T₂ : X → X} {γ : ℝ} (hγ1 : γ < 1)
    (hT₁ : ∀ x y, ‖T₁ x - T₁ y‖ ≤ γ * ‖x - y‖) {x₁ x₂ : X}
    (hx₁ : T₁ x₁ = x₁) (hx₂ : T₂ x₂ = x₂) :
    ‖x₁ - x₂‖ ≤ (1 - γ)⁻¹ * ‖T₁ x₂ - x₂‖ := by
  have htri : ‖x₁ - x₂‖ ≤ γ * ‖x₁ - x₂‖ + ‖T₁ x₂ - x₂‖ := by
    calc
      ‖x₁ - x₂‖ = ‖T₁ x₁ - T₂ x₂‖ := by rw [hx₁, hx₂]
      _ = ‖(T₁ x₁ - T₁ x₂) + (T₁ x₂ - x₂)‖ := by rw [hx₂]; abel_nf
      _ ≤ ‖T₁ x₁ - T₁ x₂‖ + ‖T₁ x₂ - x₂‖ := norm_add_le _ _
      _ ≤ γ * ‖x₁ - x₂‖ + ‖T₁ x₂ - x₂‖ := add_le_add (hT₁ x₁ x₂) le_rfl
  have hden_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [← div_eq_inv_mul, le_div_iff₀ hden_pos]
  linarith

end DeterministicHelpers

section TrueOperatorPerturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
  {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- Contraction perturbation bound (`\label{eq: Q and T}`):
`‖Q̂_N - Q^\star‖ ≤ (1 - γ)⁻¹ * ‖T̂_N Q^\star - Q^\star‖`. -/
theorem norm_residualsQ_sub_trueQ_le (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (fHat : S × A → E) (hfHat : Continuous fHat) {N : ℕ} (epsHat : Fin N → E) :
    let QHat := residualsQ S hSne hScomp hSconv c hγ0 hγ1 fHat hfHat epsHat
    let QStar := trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont
    ‖QHat - QStar‖ ≤
      (1 - γ)⁻¹ *
        ‖residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat QStar - QStar‖ := by
  intro QHat QStar
  dsimp only [QHat, QStar]
  exact norm_fixedPoint_sub_fixedPoint_le
    (T₂ := trueBellmanOp S hSne hScomp hSconv c γ P hPcont) hγ1
    (norm_residualsBellmanOp_sub_le S hSne hScomp hSconv c hγ0 fHat hfHat epsHat)
    (residualsBellmanOp_residualsQ S hSne hScomp hSconv c hγ0 hγ1 fHat hfHat epsHat)
    (trueBellmanOp_trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont)

/-- Pointwise operator gap bound `(T̂_N Q^\star)(s, a) - Q^\star(s, a)` in the consistency proof
(`\label{thm:consistency}`), decomposed into model error, empirical residual error, and uniform LLN
error. -/
theorem abs_residualsBellmanOp_trueQ_sub_trueQ_le (c : (S × A) →ᵇ ℝ)
    {γ Lc Lp : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (hCost : IsUnifStateLipCost S c Lc) (hKer : IsUnifWassersteinLipKernel S P Lp)
    (hγLp : γ * Lp < 1)
    (fStar : S × A → E) (P_eps : Measure E)
    (hP_push : ∀ s a, P (s, a) = P_eps.map (fun eps : E ↦ fStar (s, a) + eps))
    (fHat : S × A → E) (hfHat : Continuous fHat) {N : ℕ}
    (sData : Fin N → S) (aData : Fin N → A) (sNext : Fin N → E)
    (s : S) (a : A) :
    let QStar := trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont
    let VStarExt := extendValue S hSne hScomp hSconv
      (trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont)
    let LQ := max (Lc / (1 - γ * Lp)) 0
    let epsHat : Fin N → E := fun i ↦ empiricalResidual fHat (sData i) (aData i) (sNext i)
    let eps : Fin N → E := fun i ↦ trueResidual fStar (sData i) (aData i) (sNext i)
    |residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat QStar (s, a) -
      QStar (s, a)| ≤
      γ * (LQ * ‖fHat (s, a) - fStar (s, a)‖ +
        LQ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖fHat (sData i, aData i) - fStar (sData i, aData i)‖) +
        |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + eps i) -
          ∫ e, VStarExt (fStar (s, a) + e) ∂P_eps|) := by
  intro QStar VStarExt LQ epsHat eps
  have hQStar_fp : QStar (s, a) = trueBellmanOp S hSne hScomp hSconv c γ P hPcont QStar (s, a) :=
    congrArg (fun f : (S × A) →ᵇ ℝ ↦ f (s, a))
      (trueBellmanOp_trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont).symm
  rw [hQStar_fp,
    trueBellmanOp_eq_additiveNoise S hSne hScomp hSconv c γ P hPcont fStar P_eps hP_push,
    residualsBellmanOp_apply]
  have hsub :
      (c (s, a) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        actionInfValue QStar (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i)))) -
      (c (s, a) + γ * ∫ eps_1, extendValue S hSne hScomp hSconv (actionInfValue QStar)
        (fStar (s, a) + eps_1) ∂P_eps) =
      γ * ((N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fHat (s, a) + epsHat i) -
        ∫ e, VStarExt (fStar (s, a) + e) ∂P_eps) := by
    have hVStarExt : ∀ z, actionInfValue QStar (stateProj S hSne hScomp hSconv z) =
        VStarExt z := fun _ ↦ rfl
    have hVStarExt' : extendValue S hSne hScomp hSconv (actionInfValue QStar) = VStarExt := rfl
    simp only [hVStarExt, hVStarExt']
    ring
  rw [hsub, abs_mul, abs_of_nonneg hγ0]
  refine mul_le_mul_of_nonneg_left ?_ hγ0
  have hLQ0 : 0 ≤ LQ := le_max_right _ _
  have hVStar_lip : LipschitzWith LQ.toNNReal VStarExt :=
    lipschitzWith_extendValue S hSne hScomp hSconv hLQ0 fun s₁ s₂ ↦
      (abs_trueV_sub_le S hSne hScomp hSconv c hγ0 hγ1 P hPcont hCost hKer hγLp s₁ s₂).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hterm1 :
      |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fHat (s, a) + epsHat i) -
       (N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + epsHat i)| ≤
        LQ * ‖fHat (s, a) - fStar (s, a)‖ := by
    refine abs_inv_nat_sum_sub_le _ _ (mul_nonneg hLQ0 (norm_nonneg _)) fun i ↦ ?_
    have hdist := hVStar_lip.dist_le_mul (fHat (s, a) + epsHat i) (fStar (s, a) + epsHat i)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal LQ hLQ0] at hdist
    have hadd : (fHat (s, a) + epsHat i) - (fStar (s, a) + epsHat i) =
        fHat (s, a) - fStar (s, a) := by abel
    rwa [hadd] at hdist
  have hterm2 :
      |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + epsHat i) -
       (N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + eps i)| ≤
        LQ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖fHat (sData i, aData i) - fStar (sData i, aData i)‖) := by
    have hsub2 :
        (N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + epsHat i) -
        (N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + eps i) =
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          (VStarExt (fStar (s, a) + epsHat i) - VStarExt (fStar (s, a) + eps i)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hsub2]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hN0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
      rw [abs_mul, abs_of_nonneg hN0]
      calc
        (N : ℝ)⁻¹ * |∑ i : Fin N,
            (VStarExt (fStar (s, a) + epsHat i) - VStarExt (fStar (s, a) + eps i))|
            ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
                |VStarExt (fStar (s, a) + epsHat i) - VStarExt (fStar (s, a) + eps i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ Finset.univ) hN0
        _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
                (LQ * ‖fHat (sData i, aData i) - fStar (sData i, aData i)‖) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hN0
              have hdist := hVStar_lip.dist_le_mul (fStar (s, a) + epsHat i) (fStar (s, a) + eps i)
              rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal LQ hLQ0] at hdist
              have heq : (fStar (s, a) + epsHat i) - (fStar (s, a) + eps i) =
                  -(fHat (sData i, aData i) - fStar (sData i, aData i)) := by
                simp only [epsHat, eps, empiricalResidual_apply, trueResidual_apply]
                abel
              rwa [heq, norm_neg] at hdist
        _ = LQ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
                ‖fHat (sData i, aData i) - fStar (sData i, aData i)‖) := by
              rw [← Finset.mul_sum]
              ring
  have htri :
      (N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fHat (s, a) + epsHat i) -
        ∫ e, VStarExt (fStar (s, a) + e) ∂P_eps =
      ((N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fHat (s, a) + epsHat i) -
        (N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + epsHat i)) +
      ((N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + epsHat i) -
        (N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + eps i)) +
      ((N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + eps i) -
        ∫ e, VStarExt (fStar (s, a) + e) ∂P_eps) := by
    ring
  rw [htri]
  calc
    |((N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fHat (s, a) + epsHat i) -
        (N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + epsHat i)) +
      ((N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + epsHat i) -
        (N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + eps i)) +
      ((N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + eps i) -
        ∫ e, VStarExt (fStar (s, a) + e) ∂P_eps)|
        ≤ |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fHat (s, a) + epsHat i) -
            (N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + epsHat i)| +
          |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + epsHat i) -
            (N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + eps i)| +
          |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + eps i) -
            ∫ e, VStarExt (fStar (s, a) + e) ∂P_eps| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ LQ * ‖fHat (s, a) - fStar (s, a)‖ +
          LQ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖fHat (sData i, aData i) - fStar (sData i, aData i)‖) +
          |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar (s, a) + eps i) -
            ∫ e, VStarExt (fStar (s, a) + e) ∂P_eps| :=
          add_le_add (add_le_add hterm1 hterm2) le_rfl

/-- Extended-nonnegative uniform supremum bound on `‖Q̂_N - Q^\star‖` (`\label{thm:consistency}`),
avoiding `Real.sSup` truncation when `S` is unbounded. -/
theorem enorm_residualsQ_sub_trueQ_le (c : (S × A) →ᵇ ℝ)
    {γ Lc Lp : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (hCost : IsUnifStateLipCost S c Lc) (hKer : IsUnifWassersteinLipKernel S P Lp)
    (hγLp : γ * Lp < 1)
    (fStar : S × A → E) (P_eps : Measure E)
    (hP_push : ∀ s a, P (s, a) = P_eps.map (fun eps : E ↦ fStar (s, a) + eps))
    (fHat : S × A → E) (hfHat : Continuous fHat) {N : ℕ}
    (sData : Fin N → S) (aData : Fin N → A) (sNext : Fin N → E) :
    let QHat := residualsQ S hSne hScomp hSconv c hγ0 hγ1 fHat hfHat
      (fun i ↦ empiricalResidual fHat (sData i) (aData i) (sNext i))
    let QStar := trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont
    let VStarExt := extendValue S hSne hScomp hSconv
      (trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont)
    let LQ := max (Lc / (1 - γ * Lp)) 0
    let eps : Fin N → E := fun i ↦ trueResidual fStar (sData i) (aData i) (sNext i)
    ENNReal.ofReal ‖QHat - QStar‖ ≤
      ENNReal.ofReal ((1 - γ)⁻¹ * γ) *
        (ENNReal.ofReal LQ * (⨆ p : S × A, ‖fHat p - fStar p‖ₑ) +
         ENNReal.ofReal (LQ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
           ‖fHat (sData i, aData i) - fStar (sData i, aData i)‖)) +
         ⨆ p : S × A, ENNReal.ofReal
           |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar p + eps i) -
             ∫ e, VStarExt (fStar p + e) ∂P_eps|) := by
  intro QHat QStar VStarExt LQ eps
  let epsHat : Fin N → E := fun i ↦ empiricalResidual fHat (sData i) (aData i) (sNext i)
  let M : ℝ≥0∞ :=
    ENNReal.ofReal LQ * (⨆ p : S × A, ‖fHat p - fStar p‖ₑ) +
    ENNReal.ofReal (LQ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖fHat (sData i, aData i) - fStar (sData i, aData i)‖)) +
    ⨆ p : S × A, ENNReal.ofReal
      |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar p + eps i) -
        ∫ e, VStarExt (fStar p + e) ∂P_eps|
  have hQ_le := norm_residualsQ_sub_trueQ_le S hSne hScomp hSconv c hγ0 hγ1 P hPcont
    fHat hfHat epsHat
  have h1 : ENNReal.ofReal ‖QHat - QStar‖ ≤
      ENNReal.ofReal ((1 - γ)⁻¹ *
        ‖residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat QStar - QStar‖) :=
    ENNReal.ofReal_le_ofReal hQ_le
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hγ1.le))] at h1
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hγ1.le)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  by_cases hMtop : M = ⊤
  · rcases eq_or_lt_of_le hγ0 with rfl | hγpos
    · have hzero :
          ‖residualsBellmanOp S hSne hScomp hSconv c 0 fHat hfHat epsHat QStar - QStar‖ = 0 := by
        rw [norm_eq_zero]
        ext ⟨s, a⟩
        have hfp := congrArg (fun f : (S × A) →ᵇ ℝ ↦ f (s, a))
          (trueBellmanOp_trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont)
        simp only [trueBellmanOp_apply, zero_mul, add_zero] at hfp
        simp only [FunLike.coe_sub, FunLike.coe_zero, Pi.sub_apply, Pi.zero_apply,
          residualsBellmanOp_apply, zero_mul, add_zero]
        rw [hfp, sub_self]
      rw [hzero, ENNReal.ofReal_zero]
      exact bot_le
    · have hM_top' : (ENNReal.ofReal LQ * (⨆ p : S × A, ‖fHat p - fStar p‖ₑ) +
          ENNReal.ofReal (LQ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖fHat (sData i, aData i) - fStar (sData i, aData i)‖)) +
          ⨆ p : S × A, ENNReal.ofReal
            |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar p + eps i) -
              ∫ e, VStarExt (fStar p + e) ∂P_eps|) = ⊤ := hMtop
      rw [hM_top', ENNReal.mul_top (ENNReal.ofReal_pos.mpr hγpos).ne']
      exact le_top
  · have hM_nonneg_real : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    have hnorm_real :
        ‖residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat QStar - QStar‖ ≤
          γ * M.toReal := by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg hγ0 hM_nonneg_real)]
      intro ⟨s, a⟩
      rw [FunLike.coe_sub, Pi.sub_apply]
      have hpt := abs_residualsBellmanOp_trueQ_sub_trueQ_le S hSne hScomp hSconv c hγ0 hγ1 P hPcont
        hCost hKer hγLp fStar P_eps hP_push fHat hfHat sData aData sNext s a
      refine hpt.trans (mul_le_mul_of_nonneg_left ?_ hγ0)
      have hM_eq : ENNReal.ofReal M.toReal = M := ENNReal.ofReal_toReal hMtop
      rw [← ENNReal.ofReal_le_ofReal_iff hM_nonneg_real, hM_eq]
      have hLQ0 : 0 ≤ LQ := le_max_right _ _
      have h_emp_nonneg : 0 ≤ LQ *
          ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖fHat (sData i, aData i) - fStar (sData i, aData i)‖) :=
        mul_nonneg hLQ0 (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hLQ0 (norm_nonneg _)) h_emp_nonneg)
        (abs_nonneg _),
        ENNReal.ofReal_add (mul_nonneg hLQ0 (norm_nonneg _)) h_emp_nonneg,
        ENNReal.ofReal_mul hLQ0, ofReal_norm]
      refine add_le_add (add_le_add ?_ le_rfl) ?_
      · exact mul_le_mul_of_nonneg_left
          (le_iSup (fun p : S × A ↦ ‖fHat p - fStar p‖ₑ) (s, a)) bot_le
      · exact le_iSup (fun p : S × A ↦ ENNReal.ofReal
          |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar p + eps i) -
            ∫ e, VStarExt (fStar p + e) ∂P_eps|) (s, a)
    calc
      ENNReal.ofReal ‖residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat QStar - QStar‖
          ≤ ENNReal.ofReal (γ * M.toReal) := ENNReal.ofReal_le_ofReal hnorm_real
      _ = ENNReal.ofReal γ * ENNReal.ofReal M.toReal := ENNReal.ofReal_mul hγ0
      _ = ENNReal.ofReal γ * M := by rw [ENNReal.ofReal_toReal hMtop]

end TrueOperatorPerturbation

/-! ### 2. Asymptotic consistency of $\hat{Q}_N$, $\hat{V}_N$, and greedy policies -/

section AsymptoticConsistency

private lemma tendsto_prob_enorm_of_bound {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (X Y₁ Y₂ Y₃ : ℕ → Ω → ℝ≥0∞) (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hbound : ∀ N ω, X N ω ≤ ENNReal.ofReal C * (ENNReal.ofReal K * Y₁ N ω + Y₂ N ω + Y₃ N ω))
    (hY₁ : ∀ η : ℝ, 0 < η → Tendsto (fun N : ℕ ↦ ℙ {ω | ENNReal.ofReal η < Y₁ N ω}) atTop (𝓝 0))
    (hY₂ : ∀ η : ℝ, 0 < η → Tendsto (fun N : ℕ ↦ ℙ {ω | ENNReal.ofReal η < Y₂ N ω}) atTop (𝓝 0))
    (hY₃ : ∀ η : ℝ, 0 < η → Tendsto (fun N : ℕ ↦ ℙ {ω | ENNReal.ofReal η < Y₃ N ω}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦ ℙ {ω | ENNReal.ofReal η < X N ω}) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have hzero : ∀ N ω, X N ω = 0 := fun N ω ↦ by
      have hle := hbound N ω
      simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at hle
      exact hle
    have hset : ∀ N, {ω | ENNReal.ofReal η < X N ω} = ∅ := fun N ↦ by
      ext ω
      simp [hzero N ω]
    simp [hset]
  · have hden1 : 0 < 3 * C * (K + 1) := by positivity
    have hden2 : 0 < 3 * C := by positivity
    let η₁ : ℝ := η / (3 * C * (K + 1))
    let η₂ : ℝ := η / (3 * C)
    have hη₁ : 0 < η₁ := div_pos hη hden1
    have hη₂ : 0 < η₂ := div_pos hη hden2
    have hsub : ∀ N, {ω | ENNReal.ofReal η < X N ω} ⊆
        {ω | ENNReal.ofReal η₁ < Y₁ N ω} ∪
        ({ω | ENNReal.ofReal η₂ < Y₂ N ω} ∪ {ω | ENNReal.ofReal η₂ < Y₃ N ω}) := by
      intro N ω hω
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
      rcases hnot with ⟨h1, h2, h3⟩
      have h1' : ENNReal.ofReal K * Y₁ N ω ≤ ENNReal.ofReal η₂ := by
        calc
          ENNReal.ofReal K * Y₁ N ω ≤ ENNReal.ofReal K * ENNReal.ofReal η₁ :=
            mul_le_mul_of_nonneg_left h1 bot_le
          _ = ENNReal.ofReal (K * η₁) := (ENNReal.ofReal_mul hK).symm
          _ ≤ ENNReal.ofReal η₂ := by
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp [η₁, η₂]
            rw [mul_div_assoc', div_le_div_iff₀ hden1 hden2]
            nlinarith
      have hsum : ENNReal.ofReal K * Y₁ N ω + Y₂ N ω + Y₃ N ω ≤
          ENNReal.ofReal η₂ + ENNReal.ofReal η₂ + ENNReal.ofReal η₂ :=
        add_le_add (add_le_add h1' h2) h3
      have hmul : X N ω ≤ ENNReal.ofReal η := by
        calc
          X N ω ≤ ENNReal.ofReal C * (ENNReal.ofReal K * Y₁ N ω + Y₂ N ω + Y₃ N ω) := hbound N ω
          _ ≤ ENNReal.ofReal C * (ENNReal.ofReal η₂ + ENNReal.ofReal η₂ + ENNReal.ofReal η₂) :=
                mul_le_mul_of_nonneg_left hsum bot_le
          _ = ENNReal.ofReal (C * (η₂ + η₂ + η₂)) := by
                rw [← ENNReal.ofReal_add hη₂.le hη₂.le,
                  ← ENNReal.ofReal_add (add_nonneg hη₂.le hη₂.le) hη₂.le,
                  ← ENNReal.ofReal_mul hC]
          _ = ENNReal.ofReal η := by
                congr 1
                dsimp [η₂]
                field_simp [hCpos.ne']
                ring
      exact not_le.mpr hω hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (hY₁ η₁ hη₁).add ((hY₂ η₂ hη₂).add (hY₃ η₂ hη₂)))
      (fun _ ↦ bot_le) fun N ↦ ?_
    simpa only [Pi.zero_apply, Pi.add_apply, zero_add] using
      (measure_mono (hsub N)).trans
        ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))

/-- Uniform convergence in probability of the regression estimator `f̂_N` to `f^\star` over
`S × A` (`\label{ass:regression estimate consistency}`, eq.
`\label{eq: part 1 in regression ass}`). -/
def IsUnifConsistentRegression {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (ℙ : Measure Ω) (S : Set E) {A : Type*}
    (fHat : (N : ℕ) → Ω → S × A → E) (fStar : S × A → E) : Prop :=
  ∀ η : ℝ, 0 < η →
    Tendsto (fun N : ℕ ↦ ℙ {ω | ENNReal.ofReal η < ⨆ p : S × A, ‖fHat N ω p - fStar p‖ₑ})
      atTop (𝓝 0)

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».IsUnifConsistentRegression`. -/
theorem isUnifConsistentRegression_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (ℙ : Measure Ω) (S : Set E) {A : Type*}
    (fHat : (N : ℕ) → Ω → S × A → E) (fStar : S × A → E) :
    IsUnifConsistentRegression ℙ S fHat fStar =
      (∀ η : ℝ, 0 < η →
        Tendsto (fun N : ℕ ↦ ℙ {ω | ENNReal.ofReal η < ⨆ p : S × A, ‖fHat N ω p - fStar p‖ₑ})
          atTop (𝓝 0)) := rfl

/-- Characterization of `Papers.«arxiv-2604.01378».IsUnifConsistentRegression`. -/
@[simp, grind =]
theorem isUnifConsistentRegression_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {ℙ : Measure Ω} {S : Set E} {A : Type*}
    {fHat : (N : ℕ) → Ω → S × A → E} {fStar : S × A → E} :
    IsUnifConsistentRegression ℙ S fHat fStar ↔
      (∀ η : ℝ, 0 < η →
        Tendsto (fun N : ℕ ↦ ℙ {ω | ENNReal.ofReal η < ⨆ p : S × A, ‖fHat N ω p - fStar p‖ₑ})
          atTop (𝓝 0)) := Iff.rfl

/-- Empirical `L^1` convergence in probability of the regression estimator `f̂_N` to `f^\star`
on the offline dataset (`\label{ass:regression estimate consistency}`, eq.
`\label{eq: part 2 in regression ass}`). -/
def IsEmpConsistentRegression {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (ℙ : Measure Ω) {S : Set E} {A : Type*}
    (fHat : (N : ℕ) → Ω → S × A → E) (fStar : S × A → E)
    (sData : (N : ℕ) → Ω → Fin N → S) (aData : (N : ℕ) → Ω → Fin N → A) : Prop :=
  TendstoInMeasure ℙ
    (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖fHat N ω (sData N ω i, aData N ω i) -
      fStar (sData N ω i, aData N ω i)‖)
    atTop (fun _ ↦ 0)

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».IsEmpConsistentRegression`. -/
theorem isEmpConsistentRegression_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (ℙ : Measure Ω) {S : Set E} {A : Type*}
    (fHat : (N : ℕ) → Ω → S × A → E) (fStar : S × A → E)
    (sData : (N : ℕ) → Ω → Fin N → S) (aData : (N : ℕ) → Ω → Fin N → A) :
    IsEmpConsistentRegression ℙ fHat fStar sData aData =
      TendstoInMeasure ℙ
        (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖fHat N ω (sData N ω i, aData N ω i) -
          fStar (sData N ω i, aData N ω i)‖)
        atTop (fun _ ↦ 0) := rfl

/-- Characterization of `Papers.«arxiv-2604.01378».IsEmpConsistentRegression`. -/
@[simp, grind =]
theorem isEmpConsistentRegression_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {ℙ : Measure Ω} {S : Set E} {A : Type*}
    {fHat : (N : ℕ) → Ω → S × A → E} {fStar : S × A → E}
    {sData : (N : ℕ) → Ω → Fin N → S} {aData : (N : ℕ) → Ω → Fin N → A} :
    IsEmpConsistentRegression ℙ fHat fStar sData aData ↔
      TendstoInMeasure ℙ
        (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖fHat N ω (sData N ω i, aData N ω i) -
          fStar (sData N ω i, aData N ω i)‖)
        atTop (fun _ ↦ 0) := Iff.rfl

/-- Uniform weak law of large numbers for the optimal value function `V^\star` along the true noise
residuals (`\label{ass:LLN}`). -/
def IsUnifLLNValue {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
    (ℙ : Measure Ω) (S : Set E) {A : Type*}
    (VStarExt : E →ᵇ ℝ) (fStar : S × A → E)
    (eps : (N : ℕ) → Ω → Fin N → E) (P_eps : Measure E) : Prop :=
  ∀ η : ℝ, 0 < η →
    Tendsto (fun N : ℕ ↦ ℙ {ω | ENNReal.ofReal η < ⨆ p : S × A, ENNReal.ofReal
      |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar p + eps N ω i) -
        ∫ e, VStarExt (fStar p + e) ∂P_eps|})
      atTop (𝓝 0)

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».IsUnifLLNValue`. -/
theorem isUnifLLNValue_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] (ℙ : Measure Ω) (S : Set E) {A : Type*}
    (VStarExt : E →ᵇ ℝ) (fStar : S × A → E)
    (eps : (N : ℕ) → Ω → Fin N → E) (P_eps : Measure E) :
    IsUnifLLNValue ℙ S VStarExt fStar eps P_eps =
      (∀ η : ℝ, 0 < η →
        Tendsto (fun N : ℕ ↦ ℙ {ω | ENNReal.ofReal η < ⨆ p : S × A, ENNReal.ofReal
          |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar p + eps N ω i) -
            ∫ e, VStarExt (fStar p + e) ∂P_eps|})
          atTop (𝓝 0)) := rfl

/-- Characterization of `Papers.«arxiv-2604.01378».IsUnifLLNValue`. -/
@[simp, grind =]
theorem isUnifLLNValue_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] {ℙ : Measure Ω} {S : Set E} {A : Type*}
    {VStarExt : E →ᵇ ℝ} {fStar : S × A → E}
    {eps : (N : ℕ) → Ω → Fin N → E} {P_eps : Measure E} :
    IsUnifLLNValue ℙ S VStarExt fStar eps P_eps ↔
      (∀ η : ℝ, 0 < η →
        Tendsto (fun N : ℕ ↦ ℙ {ω | ENNReal.ofReal η < ⨆ p : S × A, ENNReal.ofReal
          |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (fStar p + eps N ω i) -
            ∫ e, VStarExt (fStar p + e) ∂P_eps|})
          atTop (𝓝 0)) := Iff.rfl

/-- Asymptotic consistency of the residuals-based fixed point `Q̂_N` (`\label{thm:consistency}`):
under Assumptions 1–5, `‖Q̂_N - Q^\star‖_\infty → 0` in probability as `N → ∞`. -/
theorem tendstoInMeasure_residualsQ {Ω E : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (c : (S × A) →ᵇ ℝ) {γ Lc Lf : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc)
    (fStar : S × A → E) (hLf0 : 0 ≤ Lf) (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1)
    (P_eps : Measure E) [IsProbabilityMeasure P_eps]
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (hP_push : ∀ s a, P (s, a) = P_eps.map (fun eps : E ↦ fStar (s, a) + eps))
    (fHat : (N : ℕ) → Ω → S × A → E) (hfHat : ∀ N ω, Continuous (fHat N ω))
    (sData : (N : ℕ) → Ω → Fin N → S) (aData : (N : ℕ) → Ω → Fin N → A)
    (sNext : (N : ℕ) → Ω → Fin N → E)
    (hUnif : IsUnifConsistentRegression ℙ S fHat fStar)
    (hEmp : IsEmpConsistentRegression ℙ fHat fStar sData aData)
    (hLLN : IsUnifLLNValue ℙ S
      (extendValue S hSne hScomp hSconv (trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont))
      fStar (fun N ω i ↦ trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i)) P_eps) :
    TendstoInMeasure ℙ
      (fun N ω ↦ residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
        (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)))
      atTop (fun _ ↦ trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont) := by
  let QStar := trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont
  let VStarExt := extendValue S hSne hScomp hSconv
    (trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont)
  let QHat : ℕ → Ω → (S × A) →ᵇ ℝ := fun N ω ↦
    residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
      (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i))
  have hKer : IsUnifWassersteinLipKernel S P Lf := by
    have hPeq : P = fun p : S × A ↦ P_eps.map (fun eps : E ↦ fStar p + eps) := by
      ext ⟨s, a⟩ B _
      rw [hP_push s a]
    rw [hPeq]
    exact isUnifWassersteinLipKernel_additiveNoise S fStar P_eps hLf0 hMap
  let LQ := max (Lc / (1 - γ * Lf)) 0
  have hLQ0 : 0 ≤ LQ := le_max_right _ _
  have hC0 : 0 ≤ (1 - γ)⁻¹ * γ := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hγ1.le)) hγ0
  have hbound : ∀ N ω,
      ENNReal.ofReal ‖QHat N ω - QStar‖ ≤ ENNReal.ofReal ((1 - γ)⁻¹ * γ) *
        (ENNReal.ofReal LQ * (⨆ p : S × A, ‖fHat N ω p - fStar p‖ₑ) +
         ENNReal.ofReal (LQ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
           ‖fHat N ω (sData N ω i, aData N ω i) - fStar (sData N ω i, aData N ω i)‖)) +
         ⨆ p : S × A, ENNReal.ofReal
           |(N : ℝ)⁻¹ * ∑ i : Fin N,
              VStarExt (fStar p + trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i)) -
            ∫ e, VStarExt (fStar p + e) ∂P_eps|) := fun N ω ↦
    enorm_residualsQ_sub_trueQ_le S hSne hScomp hSconv c hγ0 hγ1 P hPcont
      hCost hKer hγLf fStar P_eps hP_push (fHat N ω) (hfHat N ω) (sData N ω) (aData N ω) (sNext N ω)
  have hY₂ : ∀ η : ℝ, 0 < η → Tendsto (fun N : ℕ ↦ ℙ {ω | ENNReal.ofReal η <
      ENNReal.ofReal (LQ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖fHat N ω (sData N ω i, aData N ω i) - fStar (sData N ω i, aData N ω i)‖))})
      atTop (𝓝 0) := by
    intro η hη
    rcases eq_or_lt_of_le hLQ0 with hLQ_zero | hLQ_pos
    · have hset : ∀ N : ℕ, {ω | ENNReal.ofReal η < ENNReal.ofReal (LQ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖fHat N ω (sData N ω i, aData N ω i) - fStar (sData N ω i, aData N ω i)‖))} = ∅ :=
        fun N ↦ by
          ext ω
          simp [← hLQ_zero]
      simp [hset]
    · have hδ_pos : 0 < η / LQ := div_pos hη hLQ_pos
      have ht := (tendstoInMeasure_iff_norm.mp hEmp) (η / LQ) hδ_pos
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ ↦ bot_le) fun N ↦ measure_mono fun ω hω ↦ ?_
      simp only [mem_ofPred_eq, sub_zero] at hω ⊢
      have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖fHat N ω (sData N ω i, aData N ω i) - fStar (sData N ω i, aData N ω i)‖ :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hpos_avg : 0 < (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖fHat N ω (sData N ω i, aData N ω i) - fStar (sData N ω i, aData N ω i)‖ := by
        by_contra hle
        push Not at hle
        have hzero : (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖fHat N ω (sData N ω i, aData N ω i) - fStar (sData N ω i, aData N ω i)‖ = 0 :=
          le_antisymm hle hnn
        rw [hzero, mul_zero, ENNReal.ofReal_zero] at hω
        exact not_lt_bot hω
      rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hLQ_pos hpos_avg),
        mul_comm, ← div_lt_iff₀ hLQ_pos] at hω
      rw [Real.norm_of_nonneg hnn]
      exact hω.le
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have ht := tendsto_prob_enorm_of_bound ℙ (fun N ω ↦ ENNReal.ofReal ‖QHat N ω - QStar‖)
    (fun N ω ↦ ⨆ p : S × A, ‖fHat N ω p - fStar p‖ₑ)
    (fun N ω ↦ ENNReal.ofReal (LQ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖fHat N ω (sData N ω i, aData N ω i) - fStar (sData N ω i, aData N ω i)‖)))
    (fun N ω ↦ ⨆ p : S × A, ENNReal.ofReal
      |(N : ℝ)⁻¹ * ∑ i : Fin N,
        VStarExt (fStar p + trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i)) -
        ∫ e, VStarExt (fStar p + e) ∂P_eps|)
    ((1 - γ)⁻¹ * γ) LQ hC0 hLQ0 hbound hUnif hY₂ hLLN (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ bot_le) fun N ↦ measure_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq] at hω ⊢
  have hlt : ε / 2 < ‖QHat N ω - QStar‖ := (half_lt_self hε).trans_le hω
  exact (ENNReal.ofReal_lt_ofReal_iff ((half_pos hε).trans hlt)).mpr hlt

/-- Tail-probability formulation of `Papers.«arxiv-2604.01378».tendstoInMeasure_residualsQ`
(`\label{thm:consistency}`): for every `η > 0`, `ℙ {ω | η < ‖Q̂_N(ω) - Q^\star‖} → 0`. -/
theorem tendsto_prob_norm_residualsQ_sub_trueQ_gt {Ω E : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (c : (S × A) →ᵇ ℝ) {γ Lc Lf : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc)
    (fStar : S × A → E) (hLf0 : 0 ≤ Lf) (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1)
    (P_eps : Measure E) [IsProbabilityMeasure P_eps]
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (hP_push : ∀ s a, P (s, a) = P_eps.map (fun eps : E ↦ fStar (s, a) + eps))
    (fHat : (N : ℕ) → Ω → S × A → E) (hfHat : ∀ N ω, Continuous (fHat N ω))
    (sData : (N : ℕ) → Ω → Fin N → S) (aData : (N : ℕ) → Ω → Fin N → A)
    (sNext : (N : ℕ) → Ω → Fin N → E)
    (hUnif : IsUnifConsistentRegression ℙ S fHat fStar)
    (hEmp : IsEmpConsistentRegression ℙ fHat fStar sData aData)
    (hLLN : IsUnifLLNValue ℙ S
      (extendValue S hSne hScomp hSconv (trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont))
      fStar (fun N ω i ↦ trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i)) P_eps)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦
      ℙ {ω | η < ‖residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
        (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)) -
        trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont‖}) atTop (𝓝 0) := by
  have ht := (tendstoInMeasure_iff_norm.mp
    (tendstoInMeasure_residualsQ ℙ S hSne hScomp hSconv c hγ0 hγ1 hCost fStar hLf0 hMap hγLf
      P_eps P hPcont hP_push fHat hfHat sData aData sNext hUnif hEmp hLLN)) η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ bot_le) fun N ↦ measure_mono fun ω (hω : η < _) ↦ hω.le

/-- Asymptotic consistency of the residuals-based value function `V̂_N`
(`\label{coro:vn consistency}`): `‖V̂_N - V^\star‖_\infty → 0` in probability as `N → ∞`. -/
theorem tendstoInMeasure_residualsV {Ω E : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (c : (S × A) →ᵇ ℝ) {γ Lc Lf : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc)
    (fStar : S × A → E) (hLf0 : 0 ≤ Lf) (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1)
    (P_eps : Measure E) [IsProbabilityMeasure P_eps]
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (hP_push : ∀ s a, P (s, a) = P_eps.map (fun eps : E ↦ fStar (s, a) + eps))
    (fHat : (N : ℕ) → Ω → S × A → E) (hfHat : ∀ N ω, Continuous (fHat N ω))
    (sData : (N : ℕ) → Ω → Fin N → S) (aData : (N : ℕ) → Ω → Fin N → A)
    (sNext : (N : ℕ) → Ω → Fin N → E)
    (hUnif : IsUnifConsistentRegression ℙ S fHat fStar)
    (hEmp : IsEmpConsistentRegression ℙ fHat fStar sData aData)
    (hLLN : IsUnifLLNValue ℙ S
      (extendValue S hSne hScomp hSconv (trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont))
      fStar (fun N ω i ↦ trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i)) P_eps) :
    TendstoInMeasure ℙ
      (fun N ω ↦ residualsV S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
        (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)))
      atTop (fun _ ↦ trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont) := by
  have htQ := tendstoInMeasure_residualsQ ℙ S hSne hScomp hSconv c hγ0 hγ1 hCost fStar hLf0 hMap
    hγLf P_eps P hPcont hP_push fHat hfHat sData aData sNext hUnif hEmp hLLN
  rw [tendstoInMeasure_iff_norm] at htQ ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htQ ε hε)
    (fun _ ↦ bot_le) fun N ↦ measure_mono fun ω (hω : ε ≤ _) ↦ ?_
  exact hω.trans (norm_actionInfValue_sub_le _ _)

/-- Tail-probability formulation of `Papers.«arxiv-2604.01378».tendstoInMeasure_residualsV`
(`\label{coro:vn consistency}`): for every `η > 0`, `ℙ {ω | η < ‖V̂_N(ω) - V^\star‖} → 0`. -/
theorem tendsto_prob_norm_residualsV_sub_trueV_gt {Ω E : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (c : (S × A) →ᵇ ℝ) {γ Lc Lf : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc)
    (fStar : S × A → E) (hLf0 : 0 ≤ Lf) (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1)
    (P_eps : Measure E) [IsProbabilityMeasure P_eps]
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (hP_push : ∀ s a, P (s, a) = P_eps.map (fun eps : E ↦ fStar (s, a) + eps))
    (fHat : (N : ℕ) → Ω → S × A → E) (hfHat : ∀ N ω, Continuous (fHat N ω))
    (sData : (N : ℕ) → Ω → Fin N → S) (aData : (N : ℕ) → Ω → Fin N → A)
    (sNext : (N : ℕ) → Ω → Fin N → E)
    (hUnif : IsUnifConsistentRegression ℙ S fHat fStar)
    (hEmp : IsEmpConsistentRegression ℙ fHat fStar sData aData)
    (hLLN : IsUnifLLNValue ℙ S
      (extendValue S hSne hScomp hSconv (trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont))
      fStar (fun N ω i ↦ trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i)) P_eps)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦
      ℙ {ω | η < ‖residualsV S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
        (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)) -
        trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont‖}) atTop (𝓝 0) := by
  have ht := (tendstoInMeasure_iff_norm.mp
    (tendstoInMeasure_residualsV ℙ S hSne hScomp hSconv c hγ0 hγ1 hCost fStar hLf0 hMap hγLf
      P_eps P hPcont hP_push fHat hfHat sData aData sNext hUnif hEmp hLLN)) η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ bot_le) fun N ↦ measure_mono fun ω (hω : η < _) ↦ hω.le

/-- Asymptotic suboptimality convergence in probability (`\label{sec:pre}`,
`\label{thm:consistency}`) for any measurable `Q̂_N`-greedy policy `π̂_N` and test distribution
`ρ : Measure S`: `ℙ {ω | η < ∫ s, V^{π̂_N(ω)}(s) ∂ρ - ∫ s, V^\star(s) ∂ρ} → 0`. -/
theorem tendsto_prob_greedyPolicy_suboptimality_gt {Ω E : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A]
    (c : (S × A) →ᵇ ℝ) {γ Lc Lf : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc)
    (fStar : S × A → E) (hLf0 : 0 ≤ Lf) (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1)
    (P_eps : Measure E) [IsProbabilityMeasure P_eps]
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (hP_push : ∀ s a, P (s, a) = P_eps.map (fun eps : E ↦ fStar (s, a) + eps))
    (fHat : (N : ℕ) → Ω → S × A → E) (hfHat : ∀ N ω, Continuous (fHat N ω))
    (sData : (N : ℕ) → Ω → Fin N → S) (aData : (N : ℕ) → Ω → Fin N → A)
    (sNext : (N : ℕ) → Ω → Fin N → E)
    (hUnif : IsUnifConsistentRegression ℙ S fHat fStar)
    (hEmp : IsEmpConsistentRegression ℙ fHat fStar sData aData)
    (hLLN : IsUnifLLNValue ℙ S
      (extendValue S hSne hScomp hSconv (trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont))
      fStar (fun N ω i ↦ trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i)) P_eps)
    (piHat : (N : ℕ) → Ω → S → A) (hpiHat : ∀ N ω, Measurable (piHat N ω))
    (hgreedy : ∀ N ω s,
      residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
        (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i))
        (s, piHat N ω s) =
      residualsV S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
        (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)) s)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦
      ℙ {ω | η <
        ∫ s, policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas (piHat N ω) (hpiHat N ω) s ∂ρ -
        ∫ s, trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont s ∂ρ}) atTop (𝓝 0) := by
  have hscale : 0 < (1 - γ) / 2 * η := mul_pos (half_pos (sub_pos.mpr hγ1)) hη
  have ht := tendsto_prob_norm_residualsQ_sub_trueQ_gt ℙ S hSne hScomp hSconv c hγ0 hγ1 hCost
    fStar hLf0 hMap hγLf P_eps P hPcont hP_push fHat hfHat sData aData sNext hUnif hEmp hLLN hscale
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ bot_le) fun N ↦ measure_mono fun ω hω ↦ ?_
  have hsub_bd := integral_policyValue_sub_integral_trueV_le S hSne hScomp hSconv c hγ0 hγ1
    P hPcont hPmeas
    (residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
      (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)))
    (piHat N ω) (hpiHat N ω) (hgreedy N ω) ρ
  have hden_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hlt : η < (2 / (1 - γ)) * ‖residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
      (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)) -
      trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont‖ := hω.trans_le hsub_bd
  rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos] at hlt
  change (1 - γ) / 2 * η < _
  rw [div_mul_eq_mul_div, div_lt_iff₀ zero_lt_two]
  linarith

end AsymptoticConsistency

end Papers.arxiv_2604_01378
