module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu and Xian Yu, "Residuals-based Offline Reinforcement Learning", arXiv:2604.01378 (v1),
https://arxiv.org/abs/2604.01378. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2604.01378/README.md. -/

public import Papers.arxiv_2604_01378.Consistency

/-!
# Finite-Sample Exponential Concentration Guarantees

This module formalizes the scenario-discrepancy perturbation bounds and finite-sample exponential
tail guarantees from Section 3.2 (`sec:consistency`) of Qing Zhu and Xian Yu, "Residuals-based
Offline Reinforcement Learning" (`arXiv:2604.01378v1`):

1. **Scenario discrepancy and full-information Bellman bound** (`\label{lemma: hatQ_N - Q_N^*}`):
   `Papers.«arxiv-2604.01378».scenarioDiscrepancy`,
   `Papers.«arxiv-2604.01378».scenarioDiscrepancy_avg_norm_le`,
   `Papers.«arxiv-2604.01378».enorm_residualsQ_sub_fullInfoQ_le`, and
   `Papers.«arxiv-2604.01378».norm_residualsQ_sub_fullInfoQ_le`.
2. **Finite-sample exponential tail conditions** (`\label{ass:Q* - Q constant}`,
   `\label{ass:regression constant}`): `Papers.«arxiv-2604.01378».HasUnifExpBoundFullInfoQ` and
   `Papers.«arxiv-2604.01378».HasFiniteSampleRegressionBound`.
3. **Exponential tail bounds for $\hat{Q}_N - Q_N^\star$, $\hat{Q}_N - Q^\star$,
   $\hat{V}_N - V^\star$, and greedy policies** (`\label{lemma:finite sample lemma}`,
   `\label{thm:finite sample}`, `\label{coro:fsg for vn}`):
   `Papers.«arxiv-2604.01378».prob_norm_residualsQ_sub_fullInfoQ_gt_le`,
   `Papers.«arxiv-2604.01378».prob_norm_residualsQ_sub_trueQ_gt_le`,
   `Papers.«arxiv-2604.01378».prob_norm_residualsV_sub_trueV_gt_le`, and
   `Papers.«arxiv-2604.01378».prob_greedyPolicy_suboptimality_gt_le`.

## Main declarations

* `Papers.«arxiv-2604.01378».scenarioDiscrepancy`,
  `Papers.«arxiv-2604.01378».scenarioDiscrepancy_avg_norm_le`,
  `Papers.«arxiv-2604.01378».enorm_residualsQ_sub_fullInfoQ_le`,
  `Papers.«arxiv-2604.01378».norm_residualsQ_sub_fullInfoQ_le`.
* `Papers.«arxiv-2604.01378».HasUnifExpBoundFullInfoQ`,
  `Papers.«arxiv-2604.01378».HasFiniteSampleRegressionBound`.
* `Papers.«arxiv-2604.01378».prob_norm_residualsQ_sub_fullInfoQ_gt_le`,
  `Papers.«arxiv-2604.01378».prob_norm_residualsQ_sub_trueQ_gt_le`,
  `Papers.«arxiv-2604.01378».prob_norm_residualsV_sub_trueV_gt_le`,
  `Papers.«arxiv-2604.01378».prob_greedyPolicy_suboptimality_gt_le`.

## Source correspondence

* `main.tex` (`arXiv:2604.01378v1`):
  * `\label{ass:Q* - Q constant}`: `Papers.«arxiv-2604.01378».HasUnifExpBoundFullInfoQ`.
  * `\label{ass:regression constant}`: `Papers.«arxiv-2604.01378».HasFiniteSampleRegressionBound`.
  * `\label{lemma: hatQ_N - Q_N^*}`: `Papers.«arxiv-2604.01378».scenarioDiscrepancy`,
    `Papers.«arxiv-2604.01378».enorm_residualsQ_sub_fullInfoQ_le`,
    `Papers.«arxiv-2604.01378».norm_residualsQ_sub_fullInfoQ_le`.
  * `\label{lemma:finite sample lemma}`:
    `Papers.«arxiv-2604.01378».prob_norm_residualsQ_sub_fullInfoQ_gt_le`.
  * `\label{thm:finite sample}`: `Papers.«arxiv-2604.01378».prob_norm_residualsQ_sub_trueQ_gt_le`.
  * `\label{coro:fsg for vn}`: `Papers.«arxiv-2604.01378».prob_norm_residualsV_sub_trueV_gt_le`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2604_01378

/-! ### 1. Scenario discrepancy and full-information Bellman bound -/

section ScenarioDiscrepancySection

/-- Scenario prediction discrepancy (`\label{lemma: hatQ_N - Q_N^*}`):
`\widetilde{\epsilon}_N^{(i)}(s, a) = (f̂_N(s, a) + ε̂_N^{(i)}) - (f^\star(s, a) + ε^{(i)})`. -/
def scenarioDiscrepancy {S A E : Type*} [Add E] [Sub E]
    (fHat fStar : S × A → E) {N : ℕ} (epsHat eps : Fin N → E)
    (s : S) (a : A) (i : Fin N) : E :=
  (fHat (s, a) + epsHat i) - (fStar (s, a) + eps i)

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».scenarioDiscrepancy`. -/
theorem scenarioDiscrepancy_def {S A E : Type*} [Add E] [Sub E]
    (fHat fStar : S × A → E) {N : ℕ} (epsHat eps : Fin N → E)
    (s : S) (a : A) (i : Fin N) :
    scenarioDiscrepancy fHat fStar epsHat eps s a i =
      (fHat (s, a) + epsHat i) - (fStar (s, a) + eps i) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2604.01378».scenarioDiscrepancy`. -/
@[simp, grind =]
theorem scenarioDiscrepancy_apply {S A E : Type*} [Add E] [Sub E]
    (fHat fStar : S × A → E) {N : ℕ} (epsHat eps : Fin N → E)
    (s : S) (a : A) (i : Fin N) :
    scenarioDiscrepancy fHat fStar epsHat eps s a i =
      (fHat (s, a) + epsHat i) - (fStar (s, a) + eps i) := rfl

/-- Triangle-inequality decomposition of the empirical average norm of
`Papers.«arxiv-2604.01378».scenarioDiscrepancy` (`\label{lemma:finite sample lemma}`). -/
theorem scenarioDiscrepancy_avg_norm_le {S A E : Type*} [NormedAddCommGroup E]
    (fHat fStar : S × A → E) {N : ℕ} (sData : Fin N → S) (aData : Fin N → A)
    (sNext : Fin N → E) (s : S) (a : A) :
    (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖scenarioDiscrepancy fHat fStar
        (fun j ↦ empiricalResidual fHat (sData j) (aData j) (sNext j))
        (fun j ↦ trueResidual fStar (sData j) (aData j) (sNext j)) s a i‖ ≤
      ‖fHat (s, a) - fStar (s, a)‖ +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ‖fStar (sData i, aData i) - fHat (sData i, aData i)‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [norm_nonneg]
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hN0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    have hterm : ∀ i : Fin N,
        ‖scenarioDiscrepancy fHat fStar
          (fun j ↦ empiricalResidual fHat (sData j) (aData j) (sNext j))
          (fun j ↦ trueResidual fStar (sData j) (aData j) (sNext j)) s a i‖ ≤
          ‖fHat (s, a) - fStar (s, a)‖ +
            ‖fStar (sData i, aData i) - fHat (sData i, aData i)‖ := fun i ↦ by
      have heq :
          scenarioDiscrepancy fHat fStar
            (fun j ↦ empiricalResidual fHat (sData j) (aData j) (sNext j))
            (fun j ↦ trueResidual fStar (sData j) (aData j) (sNext j)) s a i =
          (fHat (s, a) - fStar (s, a)) +
            (empiricalResidual fHat (sData i) (aData i) (sNext i) -
              trueResidual fStar (sData i) (aData i) (sNext i)) := by
        simp only [scenarioDiscrepancy_apply]
        abel
      rw [heq, empiricalResidual_sub_trueResidual]
      exact norm_add_le _ _
    calc
      (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖scenarioDiscrepancy fHat fStar
            (fun j ↦ empiricalResidual fHat (sData j) (aData j) (sNext j))
            (fun j ↦ trueResidual fStar (sData j) (aData j) (sNext j)) s a i‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
              (‖fHat (s, a) - fStar (s, a)‖ +
                ‖fStar (sData i, aData i) - fHat (sData i, aData i)‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) hN0
      _ = (N : ℝ)⁻¹ * (∑ _ : Fin N, ‖fHat (s, a) - fStar (s, a)‖ +
            ∑ i : Fin N, ‖fStar (sData i, aData i) - fHat (sData i, aData i)‖) := by
            rw [Finset.sum_add_distrib]
      _ = ‖fHat (s, a) - fStar (s, a)‖ +
            (N : ℝ)⁻¹ * ∑ i : Fin N, ‖fStar (sData i, aData i) - fHat (sData i, aData i)‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add,
              inv_mul_cancel_left₀ hNne]

private lemma norm_residualsBellmanOp_fullInfoQ_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S)
    (hSconv : Convex ℝ S) {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (c : (S × A) →ᵇ ℝ) {γ Lc Lf : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc) {fStar : S × A → E} (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    (fHat : S × A → E) (hfHat : Continuous fHat) (epsHat : Fin N → E)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s a, (N : ℝ)⁻¹ * ∑ i : Fin N, ‖scenarioDiscrepancy fHat fStar epsHat eps s a i‖ ≤ M) :
    ‖residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat
        (fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem) -
      fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem‖ ≤
      (γ * max (Lc / (1 - γ * Lf)) 0) * M := by
  let QNStar := fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem
  let LQN := max (Lc / (1 - γ * Lf)) 0
  have hLQN0 : 0 ≤ LQN := le_max_right _ _
  rw [BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg hγ0 hLQN0) hM0)]
  intro ⟨s, a⟩
  have hfp := congrArg (fun f : (S × A) →ᵇ ℝ ↦ f (s, a))
    (fullInfoBellmanOp_fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem)
  rw [FunLike.coe_sub, Pi.sub_apply, ← hfp, residualsBellmanOp_apply, fullInfoBellmanOp_apply]
  have hsub :
      (c (s, a) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        actionInfValue QNStar (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i)))) -
      (c (s, a) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        actionInfValue QNStar ⟨fStar (s, a) + eps i, hmem s a i⟩)) =
      γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        (actionInfValue QNStar (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i)) -
         actionInfValue QNStar ⟨fStar (s, a) + eps i, hmem s a i⟩)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hγ0
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [mul_nonneg hLQN0 hM0]
  · have hN0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    rw [abs_mul, abs_of_nonneg hN0]
    calc
      (N : ℝ)⁻¹ * |∑ i : Fin N,
          (actionInfValue QNStar (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i)) -
           actionInfValue QNStar ⟨fStar (s, a) + eps i, hmem s a i⟩)|
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
              |actionInfValue QNStar (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i)) -
               actionInfValue QNStar ⟨fStar (s, a) + eps i, hmem s a i⟩| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ Finset.univ) hN0
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (LQN * ‖scenarioDiscrepancy fHat fStar epsHat eps s a i‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hN0
            have hlip := abs_fullInfoV_sub_le S c hγ0 hγ1 hCost hMap hγLf hfStar eps hmem
              (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i))
              ⟨fStar (s, a) + eps i, hmem s a i⟩
            have hproj := norm_stateProj_sub_mem_le S hSne hScomp hSconv
              (fHat (s, a) + epsHat i) ⟨fStar (s, a) + eps i, hmem s a i⟩
            exact hlip.trans (mul_le_mul (le_max_left _ _) hproj (norm_nonneg _) hLQN0)
      _ = LQN * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖scenarioDiscrepancy fHat fStar epsHat eps s a i‖) := by
            rw [← Finset.mul_sum]
            ring
      _ ≤ LQN * M := mul_le_mul_of_nonneg_left (hM s a) hLQN0

private lemma enorm_residualsBellmanOp_fullInfoQ_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S)
    (hSconv : Convex ℝ S) {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (c : (S × A) →ᵇ ℝ) {γ Lc Lf : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc) {fStar : S × A → E} (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    (fHat : S × A → E) (hfHat : Continuous fHat) (epsHat : Fin N → E)
    (hDtop : (⨆ p : S × A, ENNReal.ofReal
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖scenarioDiscrepancy fHat fStar epsHat eps p.1 p.2 i‖)) = ⊤) :
    ENNReal.ofReal
      ‖residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat
          (fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem) -
        fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem‖ ≤
      ENNReal.ofReal (γ * max (Lc / (1 - γ * Lf)) 0) *
        ⨆ p : S × A, ENNReal.ofReal
          ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖scenarioDiscrepancy fHat fStar epsHat eps p.1 p.2 i‖) := by
  let LQN := max (Lc / (1 - γ * Lf)) 0
  have hLQN0 : 0 ≤ LQN := le_max_right _ _
  rcases eq_or_lt_of_le hγ0 with rfl | hγpos
  · have hzero : ‖residualsBellmanOp S hSne hScomp hSconv c 0 fHat hfHat epsHat
        (fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem) -
        fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem‖ = 0 := by
      rw [norm_eq_zero]
      ext ⟨s, a⟩
      have hfp := congrArg (fun f : (S × A) →ᵇ ℝ ↦ f (s, a))
        (fullInfoBellmanOp_fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem)
      simp only [fullInfoBellmanOp_apply, zero_mul, add_zero] at hfp
      simp only [FunLike.coe_sub, FunLike.coe_zero, Pi.sub_apply, Pi.zero_apply,
        residualsBellmanOp_apply, zero_mul, add_zero]
      rw [hfp, sub_self]
    rw [hzero, ENNReal.ofReal_zero]
    exact bot_le
  · by_cases hLQN_pos : 0 < LQN
    · rw [hDtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hγpos hLQN_pos)).ne']
      exact le_top
    · have hLQN_zero : LQN = 0 := le_antisymm (not_lt.mp hLQN_pos) hLQN0
      have hzero : ‖residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat
          (fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem) -
          fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem‖ = 0 := by
        rw [norm_eq_zero]
        ext ⟨s, a⟩
        have hfp := congrArg (fun f : (S × A) →ᵇ ℝ ↦ f (s, a))
          (fullInfoBellmanOp_fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem)
        simp only [FunLike.coe_sub, FunLike.coe_zero, Pi.sub_apply, Pi.zero_apply]
        rw [← hfp, residualsBellmanOp_apply, fullInfoBellmanOp_apply]
        have hV_eq : ∀ i : Fin N,
            actionInfValue (fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem)
              (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i)) =
            actionInfValue (fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem)
              ⟨fStar (s, a) + eps i, hmem s a i⟩ := fun i ↦ by
          have hlip := abs_fullInfoV_sub_le S c hγ0 hγ1 hCost hMap hγLf hfStar eps hmem
            (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i))
            ⟨fStar (s, a) + eps i, hmem s a i⟩
          have hle0 : Lc / (1 - γ * Lf) ≤ 0 := by
            rw [← hLQN_zero]
            exact le_max_left _ _
          have habs0 :
              |fullInfoV S c hγ0 hγ1 fStar hfStar eps hmem
                (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i)) -
               fullInfoV S c hγ0 hγ1 fStar hfStar eps hmem
                ⟨fStar (s, a) + eps i, hmem s a i⟩| ≤ 0 :=
            hlip.trans (mul_nonpos_of_nonpos_of_nonneg hle0 (norm_nonneg _))
          exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)
        simp only [hV_eq, sub_self]
      rw [hzero, ENNReal.ofReal_zero]
      exact bot_le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
  {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- Extended-nonnegative upper bound on `‖Q̂_N - Q_N^\star‖` in terms of `scenarioDiscrepancy`
(`\label{lemma: hatQ_N - Q_N^*}`). -/
theorem enorm_residualsQ_sub_fullInfoQ_le (c : (S × A) →ᵇ ℝ)
    {γ Lc Lf : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc) {fStar : S × A → E} (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    (fHat : S × A → E) (hfHat : Continuous fHat) (epsHat : Fin N → E) :
    let QHat := residualsQ S hSne hScomp hSconv c hγ0 hγ1 fHat hfHat epsHat
    let QNStar := fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem
    let LQN := max (Lc / (1 - γ * Lf)) 0
    ENNReal.ofReal ‖QHat - QNStar‖ ≤
      ENNReal.ofReal ((γ * LQN) / (1 - γ)) *
        ⨆ p : S × A, ENNReal.ofReal
          ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖scenarioDiscrepancy fHat fStar epsHat eps p.1 p.2 i‖) := by
  intro QHat QNStar LQN
  let D : ℝ≥0∞ := ⨆ p : S × A, ENNReal.ofReal
    ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖scenarioDiscrepancy fHat fStar epsHat eps p.1 p.2 i‖)
  have hLQN0 : 0 ≤ LQN := le_max_right _ _
  have hden0 : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1.le
  have hq_le : ‖QHat - QNStar‖ ≤
      (1 - γ)⁻¹ *
        ‖residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat QNStar - QNStar‖ := by
    dsimp only [QHat, QNStar]
    exact norm_fixedPoint_sub_fixedPoint_le
      (T₂ := fullInfoBellmanOp S c γ fStar hfStar eps hmem) hγ1
      (norm_residualsBellmanOp_sub_le S hSne hScomp hSconv c hγ0 fHat hfHat epsHat)
      (residualsBellmanOp_residualsQ S hSne hScomp hSconv c hγ0 hγ1 fHat hfHat epsHat)
      (fullInfoBellmanOp_fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem)
  have h1 : ENNReal.ofReal ‖QHat - QNStar‖ ≤
      ENNReal.ofReal (1 - γ)⁻¹ *
        ENNReal.ofReal ‖residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat QNStar -
          QNStar‖ := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hden0)]
    exact ENNReal.ofReal_le_ofReal hq_le
  have hmid :
      ENNReal.ofReal ‖residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat QNStar -
        QNStar‖ ≤ ENNReal.ofReal (γ * LQN) * D := by
    by_cases hDtop : D = ⊤
    · exact enorm_residualsBellmanOp_fullInfoQ_top S hSne hScomp hSconv c hγ0 hγ1 hCost hMap hγLf
        hfStar eps hmem fHat hfHat epsHat hDtop
    · have hD0 : 0 ≤ D.toReal := ENNReal.toReal_nonneg
      have hM_bound : ∀ s a,
          (N : ℝ)⁻¹ * ∑ i : Fin N, ‖scenarioDiscrepancy fHat fStar epsHat eps s a i‖ ≤
            D.toReal := fun s a ↦ by
        have hle_D : ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖scenarioDiscrepancy fHat fStar epsHat eps s a i‖) ≤ ENNReal.ofReal D.toReal := by
          rw [ENNReal.ofReal_toReal hDtop]
          exact le_iSup (fun p : S × A ↦ ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖scenarioDiscrepancy fHat fStar epsHat eps p.1 p.2 i‖)) (s, a)
        exact (ENNReal.ofReal_le_ofReal_iff hD0).mp hle_D
      have hnorm_real := norm_residualsBellmanOp_fullInfoQ_sub_le S hSne hScomp hSconv c
        hγ0 hγ1 hCost hMap hγLf hfStar eps hmem fHat hfHat epsHat hD0 hM_bound
      calc
        ENNReal.ofReal ‖residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat QNStar -
            QNStar‖
            ≤ ENNReal.ofReal ((γ * LQN) * D.toReal) := ENNReal.ofReal_le_ofReal hnorm_real
        _ = ENNReal.ofReal (γ * LQN) * ENNReal.ofReal D.toReal :=
              ENNReal.ofReal_mul (mul_nonneg hγ0 hLQN0)
        _ = ENNReal.ofReal (γ * LQN) * D := by rw [ENNReal.ofReal_toReal hDtop]
  have hcoeff : ENNReal.ofReal ((γ * LQN) / (1 - γ)) =
      ENNReal.ofReal (1 - γ)⁻¹ * ENNReal.ofReal (γ * LQN) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hden0)]
  rw [hcoeff, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left hmid bot_le)

/-- Real-valued supremum bound on `‖Q̂_N - Q_N^\star‖` (`\label{lemma: hatQ_N - Q_N^*}`) when
`0 ≤ L_c` and the scenario discrepancy averages are bounded above over `(s, a) ∈ S × A`. -/
theorem norm_residualsQ_sub_fullInfoQ_le (c : (S × A) →ᵇ ℝ)
    {γ Lc Lf : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc) (hLc0 : 0 ≤ Lc)
    {fStar : S × A → E} (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    (fHat : S × A → E) (hfHat : Continuous fHat) (epsHat : Fin N → E)
    (hbdd : BddAbove (Set.range fun p : S × A ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖scenarioDiscrepancy fHat fStar epsHat eps p.1 p.2 i‖)) :
    ‖residualsQ S hSne hScomp hSconv c hγ0 hγ1 fHat hfHat epsHat -
      fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem‖ ≤
      ((γ * (Lc / (1 - γ * Lf))) / (1 - γ)) *
        ⨆ p : S × A, (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖scenarioDiscrepancy fHat fStar epsHat eps p.1 p.2 i‖ := by
  have hen := enorm_residualsQ_sub_fullInfoQ_le S hSne hScomp hSconv c hγ0 hγ1 hCost hMap hγLf
    hfStar eps hmem fHat hfHat epsHat
  have hLQN_nonneg : 0 ≤ Lc / (1 - γ * Lf) := div_nonneg hLc0 (sub_pos.mpr hγLf).le
  have hLQN_eq : max (Lc / (1 - γ * Lf)) 0 = Lc / (1 - γ * Lf) := max_eq_left hLQN_nonneg
  dsimp only at hen
  rw [hLQN_eq] at hen
  obtain ⟨M, hM⟩ := hbdd
  let s₀ : S := ⟨hSne.some, hSne.some_mem⟩
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hpt0 : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖scenarioDiscrepancy fHat fStar epsHat eps s₀ a₀ i‖ :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hsup_nonneg : 0 ≤ ⨆ p : S × A, (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖scenarioDiscrepancy fHat fStar epsHat eps p.1 p.2 i‖ :=
    hpt0.trans (le_ciSup ⟨M, hM⟩ (s₀, a₀))
  have hiSup_le : (⨆ p : S × A, ENNReal.ofReal
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖scenarioDiscrepancy fHat fStar epsHat eps p.1 p.2 i‖)) ≤
      ENNReal.ofReal (⨆ p : S × A, (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖scenarioDiscrepancy fHat fStar epsHat eps p.1 p.2 i‖) :=
    iSup_le fun p ↦ ENNReal.ofReal_le_ofReal (le_ciSup ⟨M, hM⟩ p)
  have hcoeff0 : 0 ≤ (γ * (Lc / (1 - γ * Lf))) / (1 - γ) :=
    div_nonneg (mul_nonneg hγ0 hLQN_nonneg) (sub_pos.mpr hγ1).le
  have hcomb : ENNReal.ofReal
      ‖residualsQ S hSne hScomp hSconv c hγ0 hγ1 fHat hfHat epsHat -
        fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem‖ ≤
      ENNReal.ofReal (((γ * (Lc / (1 - γ * Lf))) / (1 - γ)) *
        ⨆ p : S × A, (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖scenarioDiscrepancy fHat fStar epsHat eps p.1 p.2 i‖) := by
    rw [ENNReal.ofReal_mul hcoeff0]
    exact hen.trans (mul_le_mul_of_nonneg_left hiSup_le bot_le)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hcoeff0 hsup_nonneg)).mp hcomb

end ScenarioDiscrepancySection

/-! ### 2. Finite-sample exponential tail bounds -/

section FiniteSampleGuarantees

private lemma tendsto_min_atTop {f g : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (hg : Tendsto g atTop atTop) : Tendsto (fun N ↦ min (f N) (g N)) atTop atTop := by
  rw [tendsto_atTop] at hf hg ⊢
  intro b
  filter_upwards [hf b, hg b] with N hfN hgN
  exact le_min hfN hgN

/-- Uniform exponential concentration assumption on the full-information fixed point `Q_N^\star`
(`\label{ass:Q* - Q constant}`): for every `η > 0`, there exist `A(η) > 0` and `α(η) > 0` such
that `ℙ {ω | η < ‖Q_N^\star(ω) - Q^\star‖} ≤ A(η) * exp (- N * α(η))` for all `N > 0`. -/
def HasUnifExpBoundFullInfoQ {Ω E : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (fStar : S × A → E) (hfStar : Continuous fStar)
    (eps : (N : ℕ) → Ω → Fin N → E)
    (hmem : ∀ (N : ℕ) (ω : Ω) (s : S) (a : A) (i : Fin N), fStar (s, a) + eps N ω i ∈ S)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p))) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 < α ∧ ∀ N : ℕ, 0 < N →
    ℙ.real {ω | η < ‖fullInfoQ S c hγ0 hγ1 fStar hfStar (eps N ω) (hmem N ω) -
      trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont‖} ≤ C * Real.exp (- (N : ℝ) * α)

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».HasUnifExpBoundFullInfoQ`. -/
theorem hasUnifExpBoundFullInfoQ_def {Ω E : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (fStar : S × A → E) (hfStar : Continuous fStar)
    (eps : (N : ℕ) → Ω → Fin N → E)
    (hmem : ∀ (N : ℕ) (ω : Ω) (s : S) (a : A) (i : Fin N), fStar (s, a) + eps N ω i ∈ S)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p))) :
    HasUnifExpBoundFullInfoQ ℙ S hSne hScomp hSconv c hγ0 hγ1 fStar hfStar eps hmem P hPcont =
      (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 < α ∧ ∀ N : ℕ, 0 < N →
        ℙ.real {ω | η < ‖fullInfoQ S c hγ0 hγ1 fStar hfStar (eps N ω) (hmem N ω) -
          trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont‖} ≤ C * Real.exp (- (N : ℝ) * α)) :=
  rfl

/-- Characterization of `Papers.«arxiv-2604.01378».HasUnifExpBoundFullInfoQ`. -/
@[simp, grind =]
theorem hasUnifExpBoundFullInfoQ_iff {Ω E : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} {hSne : S.Nonempty} {hScomp : IsComplete S} {hSconv : Convex ℝ S}
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {c : (S × A) →ᵇ ℝ} {γ : ℝ} {hγ0 : 0 ≤ γ} {hγ1 : γ < 1}
    {fStar : S × A → E} {hfStar : Continuous fStar}
    {eps : (N : ℕ) → Ω → Fin N → E}
    {hmem : ∀ (N : ℕ) (ω : Ω) (s : S) (a : A) (i : Fin N), fStar (s, a) + eps N ω i ∈ S}
    {P : S × A → Measure E} [∀ p, IsProbabilityMeasure (P p)]
    {hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p))} :
    HasUnifExpBoundFullInfoQ ℙ S hSne hScomp hSconv c hγ0 hγ1 fStar hfStar eps hmem P hPcont ↔
      (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 < α ∧ ∀ N : ℕ, 0 < N →
        ℙ.real {ω | η < ‖fullInfoQ S c hγ0 hγ1 fStar hfStar (eps N ω) (hmem N ω) -
          trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont‖} ≤ C * Real.exp (- (N : ℝ) * α)) :=
  Iff.rfl

/-- Finite-sample exponential tail assumption on both uniform and empirical regression errors
(`\label{ass:regression constant}`). -/
def HasFiniteSampleRegressionBound {Ω E : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [NormedAddCommGroup E] (S : Set E) {A : Type*}
    (fHat : (N : ℕ) → Ω → S × A → E) (fStar : S × A → E)
    (sData : (N : ℕ) → Ω → Fin N → S) (aData : (N : ℕ) → Ω → Fin N → A) : Prop :=
  ∀ η : ℝ, 0 < η →
    (∃ Af : ℝ, 0 < Af ∧ ∃ αf : ℕ → ℝ, (∀ N, 0 < N → 0 < αf N) ∧
      Tendsto αf atTop atTop ∧ ∀ N : ℕ, 0 < N →
        ℙ.real {ω | ENNReal.ofReal η < ⨆ p : S × A, ‖fHat N ω p - fStar p‖ₑ} ≤
          Af * Real.exp (- αf N)) ∧
    (∃ AfBar : ℝ, 0 < AfBar ∧ ∃ αfBar : ℕ → ℝ, (∀ N, 0 < N → 0 < αfBar N) ∧
      Tendsto αfBar atTop atTop ∧ ∀ N : ℕ, 0 < N →
        ℙ.real {ω | η < (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖fStar (sData N ω i, aData N ω i) - fHat N ω (sData N ω i, aData N ω i)‖} ≤
          AfBar * Real.exp (- αfBar N))

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».HasFiniteSampleRegressionBound`. -/
theorem hasFiniteSampleRegressionBound_def {Ω E : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [NormedAddCommGroup E] (S : Set E) {A : Type*}
    (fHat : (N : ℕ) → Ω → S × A → E) (fStar : S × A → E)
    (sData : (N : ℕ) → Ω → Fin N → S) (aData : (N : ℕ) → Ω → Fin N → A) :
    HasFiniteSampleRegressionBound ℙ S fHat fStar sData aData =
      (∀ η : ℝ, 0 < η →
        (∃ Af : ℝ, 0 < Af ∧ ∃ αf : ℕ → ℝ, (∀ N, 0 < N → 0 < αf N) ∧
          Tendsto αf atTop atTop ∧ ∀ N : ℕ, 0 < N →
            ℙ.real {ω | ENNReal.ofReal η < ⨆ p : S × A, ‖fHat N ω p - fStar p‖ₑ} ≤
              Af * Real.exp (- αf N)) ∧
        (∃ AfBar : ℝ, 0 < AfBar ∧ ∃ αfBar : ℕ → ℝ, (∀ N, 0 < N → 0 < αfBar N) ∧
          Tendsto αfBar atTop atTop ∧ ∀ N : ℕ, 0 < N →
            ℙ.real {ω | η < (N : ℝ)⁻¹ * ∑ i : Fin N,
              ‖fStar (sData N ω i, aData N ω i) - fHat N ω (sData N ω i, aData N ω i)‖} ≤
              AfBar * Real.exp (- αfBar N))) :=
  rfl

/-- Characterization of `Papers.«arxiv-2604.01378».HasFiniteSampleRegressionBound`. -/
@[simp, grind =]
theorem hasFiniteSampleRegressionBound_iff {Ω E : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [NormedAddCommGroup E] {S : Set E} {A : Type*}
    {fHat : (N : ℕ) → Ω → S × A → E} {fStar : S × A → E}
    {sData : (N : ℕ) → Ω → Fin N → S} {aData : (N : ℕ) → Ω → Fin N → A} :
    HasFiniteSampleRegressionBound ℙ S fHat fStar sData aData ↔
      (∀ η : ℝ, 0 < η →
        (∃ Af : ℝ, 0 < Af ∧ ∃ αf : ℕ → ℝ, (∀ N, 0 < N → 0 < αf N) ∧
          Tendsto αf atTop atTop ∧ ∀ N : ℕ, 0 < N →
            ℙ.real {ω | ENNReal.ofReal η < ⨆ p : S × A, ‖fHat N ω p - fStar p‖ₑ} ≤
              Af * Real.exp (- αf N)) ∧
        (∃ AfBar : ℝ, 0 < AfBar ∧ ∃ αfBar : ℕ → ℝ, (∀ N, 0 < N → 0 < αfBar N) ∧
          Tendsto αfBar atTop atTop ∧ ∀ N : ℕ, 0 < N →
            ℙ.real {ω | η < (N : ℝ)⁻¹ * ∑ i : Fin N,
              ‖fStar (sData N ω i, aData N ω i) - fHat N ω (sData N ω i, aData N ω i)‖} ≤
              AfBar * Real.exp (- αfBar N))) :=
  Iff.rfl

/-- Finite-sample exponential concentration bound for `‖Q̂_N - Q_N^\star‖_\infty`
(`\label{lemma:finite sample lemma}`): under Assumptions 1, 2, and 7, for every `η > 0`, there
exist `Ā(η) > 0` and `ᾱ(N, η) > 0` with `lim_{N → ∞} ᾱ(N, η) = ∞` such that
`ℙ {ω | η < ‖Q̂_N(ω) - Q_N^\star(ω)‖} ≤ Ā(η) * exp (- ᾱ(N, η))`. -/
theorem prob_norm_residualsQ_sub_fullInfoQ_gt_le {Ω E : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (c : (S × A) →ᵇ ℝ) {γ Lc Lf : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc) {fStar : S × A → E} (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1) (hfStar : Continuous fStar)
    (fHat : (N : ℕ) → Ω → S × A → E) (hfHat : ∀ N ω, Continuous (fHat N ω))
    (sData : (N : ℕ) → Ω → Fin N → S) (aData : (N : ℕ) → Ω → Fin N → A)
    (sNext : (N : ℕ) → Ω → Fin N → E)
    (hmem : ∀ (N : ℕ) (ω : Ω) (s : S) (a : A) (i : Fin N),
      fStar (s, a) + trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i) ∈ S)
    (hReg : HasFiniteSampleRegressionBound ℙ S fHat fStar sData aData)
    {η : ℝ} (hη : 0 < η) :
    ∃ Abar : ℝ, 0 < Abar ∧ ∃ αbar : ℕ → ℝ, (∀ N, 0 < N → 0 < αbar N) ∧
      Tendsto αbar atTop atTop ∧ ∀ N : ℕ, 0 < N →
        ℙ.real {ω | η < ‖residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
          (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)) -
          fullInfoQ S c hγ0 hγ1 fStar hfStar
            (fun i ↦ trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i))
            (hmem N ω)‖} ≤
          Abar * Real.exp (- αbar N) := by
  let LQN : ℝ := max (Lc / (1 - γ * Lf)) 0
  let K : ℝ := (γ * LQN) / (1 - γ)
  have hLQN0 : 0 ≤ LQN := le_max_right _ _
  have hK0 : 0 ≤ K := div_nonneg (mul_nonneg hγ0 hLQN0) (sub_pos.mpr hγ1).le
  rcases eq_or_lt_of_le hK0 with hK_zero | hK_pos
  · refine ⟨1, zero_lt_one, fun N ↦ (N : ℝ), fun N hN ↦ Nat.cast_pos.mpr hN,
      tendsto_natCast_atTop_atTop, fun N _ ↦ ?_⟩
    have hset : {ω | η < ‖residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
        (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)) -
        fullInfoQ S c hγ0 hγ1 fStar hfStar
          (fun i ↦ trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i))
          (hmem N ω)‖} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have hen := enorm_residualsQ_sub_fullInfoQ_le S hSne hScomp hSconv c hγ0 hγ1 hCost hMap
        hγLf hfStar (fun i ↦ trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i))
        (hmem N ω) (fHat N ω) (hfHat N ω)
        (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i))
      dsimp only at hen
      change ENNReal.ofReal ‖_‖ ≤ ENNReal.ofReal K * _ at hen
      rw [← hK_zero, ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at hen
      exact hen.trans hη.le
    rw [hset, measureReal_empty]
    positivity
  · have hη_half : 0 < (η / K) / 2 := half_pos (div_pos hη hK_pos)
    obtain ⟨⟨Af, hAf_pos, αf, hαf_pos, hαf_lim, hAf_bd⟩,
      ⟨AfBar, hAfBar_pos, αfBar, hαfBar_pos, hαfBar_lim, hAfBar_bd⟩⟩ := hReg ((η / K) / 2) hη_half
    refine ⟨Af + AfBar, add_pos hAf_pos hAfBar_pos,
      fun N ↦ min (αf N) (αfBar N),
      fun N hN ↦ lt_min (hαf_pos N hN) (hαfBar_pos N hN),
      tendsto_min_atTop hαf_lim hαfBar_lim, fun N hN ↦ ?_⟩
    let epsHat : Ω → Fin N → E := fun ω i ↦
      empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)
    let eps : Ω → Fin N → E := fun ω i ↦
      trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i)
    let E0 : Set Ω := {ω | η < ‖residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
      (epsHat ω) - fullInfoQ S c hγ0 hγ1 fStar hfStar (eps ω) (hmem N ω)‖}
    let E1 : Set Ω := {ω | ENNReal.ofReal ((η / K) / 2) < ⨆ p : S × A, ‖fHat N ω p - fStar p‖ₑ}
    let E2 : Set Ω := {ω | (η / K) / 2 < (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖fStar (sData N ω i, aData N ω i) - fHat N ω (sData N ω i, aData N ω i)‖}
    have hsub : E0 ⊆ E1 ∪ E2 := by
      intro ω hω
      by_contra hnot
      simp only [E1, E2, mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
      rcases hnot with ⟨h1, h2⟩
      have hsup_le :
          (⨆ p : S × A, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖scenarioDiscrepancy (fHat N ω) fStar (epsHat ω) (eps ω) p.1 p.2 i‖)) ≤
            ENNReal.ofReal (η / K) := by
        refine iSup_le fun ⟨s, a⟩ ↦ ?_
        have htri := scenarioDiscrepancy_avg_norm_le (fHat N ω) fStar (sData N ω) (aData N ω)
          (sNext N ω) s a
        have hpt1 : ‖fHat N ω (s, a) - fStar (s, a)‖ ≤ (η / K) / 2 := by
          have h1' : ‖fHat N ω (s, a) - fStar (s, a)‖ₑ ≤ ENNReal.ofReal ((η / K) / 2) :=
            (le_iSup (fun p : S × A ↦ ‖fHat N ω p - fStar p‖ₑ) (s, a)).trans h1
          rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hη_half.le] at h1'
          exact h1'
        have hsum_le : (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖scenarioDiscrepancy (fHat N ω) fStar (epsHat ω) (eps ω) s a i‖ ≤ η / K := by
          linarith
        exact ENNReal.ofReal_le_ofReal hsum_le
      have hen := enorm_residualsQ_sub_fullInfoQ_le S hSne hScomp hSconv c hγ0 hγ1 hCost hMap
        hγLf hfStar (eps ω) (hmem N ω) (fHat N ω) (hfHat N ω) (epsHat ω)
      dsimp only at hen
      change ENNReal.ofReal ‖residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
        (epsHat ω) - fullInfoQ S c hγ0 hγ1 fStar hfStar (eps ω) (hmem N ω)‖ ≤
        ENNReal.ofReal K * _ at hen
      have hen2 : ENNReal.ofReal ‖residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
          (epsHat ω) - fullInfoQ S c hγ0 hγ1 fStar hfStar (eps ω) (hmem N ω)‖ ≤
          ENNReal.ofReal η := by
        calc
          ENNReal.ofReal ‖_‖ ≤ ENNReal.ofReal K * ENNReal.ofReal (η / K) :=
            hen.trans (mul_le_mul_of_nonneg_left hsup_le bot_le)
          _ = ENNReal.ofReal (K * (η / K)) := (ENNReal.ofReal_mul hK0).symm
          _ = ENNReal.ofReal η := by rw [mul_div_cancel₀ _ hK_pos.ne']
      rw [ENNReal.ofReal_le_ofReal_iff hη.le] at hen2
      exact not_le.mpr hω hen2
    have hunion := (measureReal_mono hsub (measure_ne_top ℙ _)).trans
      (measureReal_union_le E1 E2)
    have hE1 : ℙ.real E1 ≤ Af * Real.exp (- min (αf N) (αfBar N)) :=
      (hAf_bd N hN).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))) hAf_pos.le)
    have hE2 : ℙ.real E2 ≤ AfBar * Real.exp (- min (αf N) (αfBar N)) :=
      (hAfBar_bd N hN).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))) hAfBar_pos.le)
    calc
      ℙ.real E0 ≤ ℙ.real E1 + ℙ.real E2 := hunion
      _ ≤ Af * Real.exp (- min (αf N) (αfBar N)) +
            AfBar * Real.exp (- min (αf N) (αfBar N)) := add_le_add hE1 hE2
      _ = (Af + AfBar) * Real.exp (- min (αf N) (αfBar N)) := by ring

/-- Finite-sample exponential concentration bound for `‖Q̂_N - Q^\star‖_\infty`
(`\label{thm:finite sample}`): under Assumptions 1, 2, 6, and 7, for every `η > 0`, there exist
`Γ(η) > 0` and `γ(N, η) > 0` with `lim_{N → ∞} γ(N, η) = ∞` such that
`ℙ {ω | η < ‖Q̂_N(ω) - Q^\star‖} ≤ Γ(η) * exp (- γ(N, η))`. -/
theorem prob_norm_residualsQ_sub_trueQ_gt_le {Ω E : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (c : (S × A) →ᵇ ℝ) {γ Lc Lf : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc) {fStar : S × A → E} (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1) (hfStar : Continuous fStar)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (fHat : (N : ℕ) → Ω → S × A → E) (hfHat : ∀ N ω, Continuous (fHat N ω))
    (sData : (N : ℕ) → Ω → Fin N → S) (aData : (N : ℕ) → Ω → Fin N → A)
    (sNext : (N : ℕ) → Ω → Fin N → E)
    (hmem : ∀ (N : ℕ) (ω : Ω) (s : S) (a : A) (i : Fin N),
      fStar (s, a) + trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i) ∈ S)
    (hFull : HasUnifExpBoundFullInfoQ ℙ S hSne hScomp hSconv c hγ0 hγ1 fStar hfStar
      (fun N ω i ↦ trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i)) hmem P hPcont)
    (hReg : HasFiniteSampleRegressionBound ℙ S fHat fStar sData aData)
    {η : ℝ} (hη : 0 < η) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∃ γRate : ℕ → ℝ, (∀ N, 0 < N → 0 < γRate N) ∧
      Tendsto γRate atTop atTop ∧ ∀ N : ℕ, 0 < N →
        ℙ.real {ω | η < ‖residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
          (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)) -
          trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont‖} ≤
          Γ * Real.exp (- γRate N) := by
  obtain ⟨Abar, hAbar_pos, αbar, hαbar_pos, hαbar_lim, hAbar_bd⟩ :=
    prob_norm_residualsQ_sub_fullInfoQ_gt_le ℙ S hSne hScomp hSconv c hγ0 hγ1 hCost hMap hγLf
      hfStar fHat hfHat sData aData sNext hmem hReg (half_pos hη)
  obtain ⟨Aconst, hAconst_pos, αconst, hαconst_pos, hAconst_bd⟩ := hFull (η / 2) (half_pos hη)
  have hlin_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) * αconst) atTop atTop :=
    Tendsto.atTop_mul_const hαconst_pos tendsto_natCast_atTop_atTop
  refine ⟨Abar + Aconst, add_pos hAbar_pos hAconst_pos,
    fun N ↦ min (αbar N) ((N : ℝ) * αconst),
    fun N hN ↦ lt_min (hαbar_pos N hN) (mul_pos (Nat.cast_pos.mpr hN) hαconst_pos),
    tendsto_min_atTop hαbar_lim hlin_lim, fun N hN ↦ ?_⟩
  let epsHat : Ω → Fin N → E := fun ω i ↦
    empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)
  let eps : Ω → Fin N → E := fun ω i ↦
    trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i)
  let QHat : Ω → (S × A) →ᵇ ℝ := fun ω ↦
    residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω) (epsHat ω)
  let QNStar : Ω → (S × A) →ᵇ ℝ := fun ω ↦
    fullInfoQ S c hγ0 hγ1 fStar hfStar (eps ω) (hmem N ω)
  let QStar : (S × A) →ᵇ ℝ := trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont
  have hsub : {ω | η < ‖QHat ω - QStar‖} ⊆
      {ω | η / 2 < ‖QHat ω - QNStar ω‖} ∪ {ω | η / 2 < ‖QNStar ω - QStar‖} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    rcases hnot with ⟨h1, h2⟩
    have htri : ‖QHat ω - QStar‖ ≤ ‖QHat ω - QNStar ω‖ + ‖QNStar ω - QStar‖ := by
      have heq : QHat ω - QStar = (QHat ω - QNStar ω) + (QNStar ω - QStar) := by abel
      rw [heq]
      exact norm_add_le _ _
    simp only [mem_ofPred_eq] at hω
    dsimp only [QHat, QNStar, QStar, epsHat, eps] at hω h1 h2 htri
    linarith
  have hunion := (measureReal_mono hsub (measure_ne_top ℙ _)).trans
    (measureReal_union_le {ω | η / 2 < ‖QHat ω - QNStar ω‖} {ω | η / 2 < ‖QNStar ω - QStar‖})
  have hE1 : ℙ.real {ω | η / 2 < ‖QHat ω - QNStar ω‖} ≤
      Abar * Real.exp (- min (αbar N) ((N : ℝ) * αconst)) :=
    (hAbar_bd N hN).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))) hAbar_pos.le)
  have hE2 : ℙ.real {ω | η / 2 < ‖QNStar ω - QStar‖} ≤
      Aconst * Real.exp (- min (αbar N) ((N : ℝ) * αconst)) := by
    dsimp only [QNStar, QStar, eps]
    have hbd2 := hAconst_bd N hN
    rw [neg_mul] at hbd2
    exact hbd2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (min_le_right (αbar N) ((N : ℝ) * αconst))))
      hAconst_pos.le)
  calc
    ℙ.real {ω | η < ‖QHat ω - QStar‖}
        ≤ ℙ.real {ω | η / 2 < ‖QHat ω - QNStar ω‖} +
            ℙ.real {ω | η / 2 < ‖QNStar ω - QStar‖} := hunion
    _ ≤ Abar * Real.exp (- min (αbar N) ((N : ℝ) * αconst)) +
          Aconst * Real.exp (- min (αbar N) ((N : ℝ) * αconst)) := add_le_add hE1 hE2
    _ = (Abar + Aconst) * Real.exp (- min (αbar N) ((N : ℝ) * αconst)) := by ring

/-- Finite-sample exponential concentration bound for `‖V̂_N - V^\star‖_\infty`
(`\label{coro:fsg for vn}`): under Assumptions 1, 2, 6, and 7, for every `η > 0`, there exist
`Γ(η) > 0` and `γ(N, η) > 0` with `lim_{N → ∞} γ(N, η) = ∞` such that
`ℙ {ω | η < ‖V̂_N(ω) - V^\star‖} ≤ Γ(η) * exp (- γ(N, η))`. -/
theorem prob_norm_residualsV_sub_trueV_gt_le {Ω E : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (c : (S × A) →ᵇ ℝ) {γ Lc Lf : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc) {fStar : S × A → E} (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1) (hfStar : Continuous fStar)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (fHat : (N : ℕ) → Ω → S × A → E) (hfHat : ∀ N ω, Continuous (fHat N ω))
    (sData : (N : ℕ) → Ω → Fin N → S) (aData : (N : ℕ) → Ω → Fin N → A)
    (sNext : (N : ℕ) → Ω → Fin N → E)
    (hmem : ∀ (N : ℕ) (ω : Ω) (s : S) (a : A) (i : Fin N),
      fStar (s, a) + trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i) ∈ S)
    (hFull : HasUnifExpBoundFullInfoQ ℙ S hSne hScomp hSconv c hγ0 hγ1 fStar hfStar
      (fun N ω i ↦ trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i)) hmem P hPcont)
    (hReg : HasFiniteSampleRegressionBound ℙ S fHat fStar sData aData)
    {η : ℝ} (hη : 0 < η) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∃ γRate : ℕ → ℝ, (∀ N, 0 < N → 0 < γRate N) ∧
      Tendsto γRate atTop atTop ∧ ∀ N : ℕ, 0 < N →
        ℙ.real {ω | η < ‖residualsV S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
          (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)) -
          trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont‖} ≤
          Γ * Real.exp (- γRate N) := by
  obtain ⟨Γ, hΓ_pos, γRate, hγ_pos, hγ_lim, hbd⟩ :=
    prob_norm_residualsQ_sub_trueQ_gt_le ℙ S hSne hScomp hSconv c hγ0 hγ1 hCost hMap hγLf
      hfStar P hPcont fHat hfHat sData aData sNext hmem hFull hReg hη
  refine ⟨Γ, hΓ_pos, γRate, hγ_pos, hγ_lim, fun N hN ↦ ?_⟩
  refine le_trans ?_ (hbd N hN)
  refine measureReal_mono fun ω hω ↦ ?_
  exact hω.trans_le (norm_actionInfValue_sub_le _ _)

/-- High-probability finite-sample suboptimality bound (`\label{sec:pre}`,
`\label{thm:finite sample}`) for any measurable `Q̂_N`-greedy policy `π̂_N`: for every `η > 0`
and test state distribution `ρ : Measure S`,
`ℙ {ω | η < ∫ s, V^{π̂_N(ω)}(s) ∂ρ - ∫ s, V^\star(s) ∂ρ} ≤ Γ(η) * exp (- γ(N, η))`. -/
theorem prob_greedyPolicy_suboptimality_gt_le {Ω E : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A]
    (c : (S × A) →ᵇ ℝ) {γ Lc Lf : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc) {fStar : S × A → E} (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1) (hfStar : Continuous fStar)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (fHat : (N : ℕ) → Ω → S × A → E) (hfHat : ∀ N ω, Continuous (fHat N ω))
    (sData : (N : ℕ) → Ω → Fin N → S) (aData : (N : ℕ) → Ω → Fin N → A)
    (sNext : (N : ℕ) → Ω → Fin N → E)
    (hmem : ∀ (N : ℕ) (ω : Ω) (s : S) (a : A) (i : Fin N),
      fStar (s, a) + trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i) ∈ S)
    (hFull : HasUnifExpBoundFullInfoQ ℙ S hSne hScomp hSconv c hγ0 hγ1 fStar hfStar
      (fun N ω i ↦ trueResidual fStar (sData N ω i) (aData N ω i) (sNext N ω i)) hmem P hPcont)
    (hReg : HasFiniteSampleRegressionBound ℙ S fHat fStar sData aData)
    (piHat : (N : ℕ) → Ω → S → A) (hpiHat : ∀ N ω, Measurable (piHat N ω))
    (hgreedy : ∀ N ω s,
      residualsQ S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
        (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i))
        (s, piHat N ω s) =
      residualsV S hSne hScomp hSconv c hγ0 hγ1 (fHat N ω) (hfHat N ω)
        (fun i ↦ empiricalResidual (fHat N ω) (sData N ω i) (aData N ω i) (sNext N ω i)) s)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {η : ℝ} (hη : 0 < η) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∃ γRate : ℕ → ℝ, (∀ N, 0 < N → 0 < γRate N) ∧
      Tendsto γRate atTop atTop ∧ ∀ N : ℕ, 0 < N →
        ℙ.real {ω | η <
          ∫ s, policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas (piHat N ω) (hpiHat N ω) s ∂ρ -
          ∫ s, trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont s ∂ρ} ≤
          Γ * Real.exp (- γRate N) := by
  have hscale : 0 < (1 - γ) / 2 * η := mul_pos (half_pos (sub_pos.mpr hγ1)) hη
  obtain ⟨Γ, hΓ_pos, γRate, hγ_pos, hγ_lim, hbd⟩ :=
    prob_norm_residualsQ_sub_trueQ_gt_le ℙ S hSne hScomp hSconv c hγ0 hγ1 hCost hMap hγLf
      hfStar P hPcont fHat hfHat sData aData sNext hmem hFull hReg hscale
  refine ⟨Γ, hΓ_pos, γRate, hγ_pos, hγ_lim, fun N hN ↦ ?_⟩
  refine le_trans ?_ (hbd N hN)
  refine measureReal_mono fun ω hω ↦ ?_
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

end FiniteSampleGuarantees

end Papers.arxiv_2604_01378
