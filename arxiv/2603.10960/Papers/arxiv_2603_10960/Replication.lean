module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Hariri, Michael Hinczewski, Jing Ma,
   Vipin Chaudhary, "Ranking Reasoning LLMs under Test-Time Scaling", arXiv:2603.10960 (v1),
   https://arxiv.org/abs/2603.10960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.PairedComparison.BradleyTerry
public import PaperLib.Statistics.Dependence.Concordance.KendallTauB
public import Papers.arxiv_2603_10960.Counterexample
public import Papers.arxiv_2603_10960.Defs
public import Papers.arxiv_2603_10960.Identities

import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Replication Invariance and Binary Bayes Smoothing Discrepancy

Formalization of deterministic question and trial replication invariance and large-budget
disagreement (`arXiv:2603.10960v1`, `appendix/gold_standard.tex`), together with the
deterministic Case-1 source erratum
analysis comparing `bayesUniformBinary` (`Bayes_U@N`) against `meanAccuracy` (`avg@N`) under
standard Lean axioms.

## Main declarations

- Deterministic replication: `replicateQuestions`, `replicateTrials`,
  `solveCount_replicateQuestions`, `totalSolveCount_replicateQuestions`,
  `solveCount_replicateTrials`, `totalSolveCount_replicateTrials`,
  `meanAccuracy_replicateQuestions`, `meanAccuracy_replicateTrials`,
  `winCount_replicateQuestions`, `winCountReal_replicateQuestions`, `winCount_replicateTrials`,
  `winCountReal_replicateTrials`, `bradleyTerryLogLik_replicateQuestions`,
  `bradleyTerryLogLik_replicateTrials`, `bradleyTerryFOC_replicateQuestions_iff`,
  `bradleyTerryFOC_replicateTrials_iff`, `replicateQuestions_counterexample_disagreement`,
  `replicateTrials_counterexample_disagreement`.
- Case-1 source erratum (deterministic): `bayesUniformBinary_sub_meanAccuracy`,
  `abs_bayesUniformBinary_sub_meanAccuracy_le`, `tendsto_bayesUniformBinary_gap_bound`,
  `allTrueTensor`, `meanAccuracy_allTrueTensor`, `bayesUniformBinary_allTrueTensor`,
  `abs_bayesUniformBinary_sub_meanAccuracy_allTrueTensor_one`, `not_exists_inv_MN_gap_bound`,
  `not_tendsto_bayesUniformBinary_allTrueTensor`.
-/

public section

open Filter PaperLib.ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2603_10960

/-! ### Deterministic question and trial replication -/

/-- Question-replicated tensor `R^{(k,M)}` repeating the `M` questions `k` times. -/
def replicateQuestions {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N) :
    ResponseTensor L (k * M) N :=
  fun l m' n ↦ R l (finProdFinEquiv.symm m').2 n

/-- Definitional expansion of `replicateQuestions`. -/
theorem replicateQuestions_def {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N) :
    replicateQuestions k R = fun l m' n ↦ R l (finProdFinEquiv.symm m').2 n := by rfl

/-- Pointwise evaluation of `replicateQuestions`. -/
@[simp]
theorem replicateQuestions_apply {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N)
    (l : Fin L) (m' : Fin (k * M)) (n : Fin N) :
    replicateQuestions k R l m' n = R l (finProdFinEquiv.symm m').2 n := by rfl

/-- Trial-replicated tensor `R^{(k,N)}` repeating the `N` trials `k` times. -/
def replicateTrials {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N) :
    ResponseTensor L M (k * N) :=
  fun l m n' ↦ R l m (finProdFinEquiv.symm n').2

/-- Definitional expansion of `replicateTrials`. -/
theorem replicateTrials_def {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N) :
    replicateTrials k R = fun l m n' ↦ R l m (finProdFinEquiv.symm n').2 := by rfl

/-- Pointwise evaluation of `replicateTrials`. -/
@[simp]
theorem replicateTrials_apply {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N)
    (l : Fin L) (m : Fin M) (n' : Fin (k * N)) :
    replicateTrials k R l m n' = R l m (finProdFinEquiv.symm n').2 := by rfl

/-- Per-question solve count under `replicateQuestions`. -/
theorem solveCount_replicateQuestions {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N)
    (l : Fin L) (m' : Fin (k * M)) :
    solveCount (replicateQuestions k R) l m' = solveCount R l (finProdFinEquiv.symm m').2 := by
  simp [solveCount_apply]

/-- Total solve count scales by `k` under `replicateQuestions`. -/
theorem totalSolveCount_replicateQuestions {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N)
    (l : Fin L) : totalSolveCount (replicateQuestions k R) l = k * totalSolveCount R l := by
  rw [totalSolveCount_apply, totalSolveCount_apply]; simp_rw [solveCount_replicateQuestions]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin k × Fin M ↦ solveCount R l p.2),
    Fintype.sum_prod_type]; simp [Finset.sum_const, smul_eq_mul]

/-- Per-question solve count scales by `k` under `replicateTrials`. -/
theorem solveCount_replicateTrials {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N)
    (l : Fin L) (m : Fin M) : solveCount (replicateTrials k R) l m = k * solveCount R l m := by
  rw [solveCount_apply, solveCount_apply]; simp_rw [replicateTrials_apply]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin k × Fin N ↦ if R l m p.2 then 1 else 0),
    Fintype.sum_prod_type]; simp [Finset.sum_const, smul_eq_mul]

/-- Total solve count scales by `k` under `replicateTrials`. -/
theorem totalSolveCount_replicateTrials {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N)
    (l : Fin L) : totalSolveCount (replicateTrials k R) l = k * totalSolveCount R l := by
  simp only [totalSolveCount_apply, solveCount_replicateTrials, ← Finset.mul_sum]

/-- `meanAccuracy` is invariant under question replication for `0 < k`. -/
theorem meanAccuracy_replicateQuestions {L M N k : ℕ} (hk : 0 < k)
    (R : ResponseTensor L M N) (l : Fin L) :
    meanAccuracy (replicateQuestions k R) l = meanAccuracy R l := by
  rw [meanAccuracy_apply, meanAccuracy_apply]
  have hsum : (∑ m' : Fin (k * M), solveRate (replicateQuestions k R) l m') =
      (k : ℝ) * ∑ m : Fin M, solveRate R l m := by
    simp_rw [solveRate_apply, solveCount_replicateQuestions]
    rw [Equiv.sum_comp finProdFinEquiv.symm
        (fun p : Fin k × Fin M ↦ (solveCount R l p.2 : ℝ) / (N : ℝ)), Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne')]

/-- `meanAccuracy` is invariant under trial replication for `0 < k`. -/
theorem meanAccuracy_replicateTrials {L M N k : ℕ} (hk : 0 < k)
    (R : ResponseTensor L M N) (l : Fin L) :
    meanAccuracy (replicateTrials k R) l = meanAccuracy R l := by
  rw [meanAccuracy_apply, meanAccuracy_apply]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [solveRate_apply, solveRate_apply, solveCount_replicateTrials, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne')]

/-- Decisive win counts scale by `k` under `replicateQuestions`. -/
theorem winCount_replicateQuestions {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N)
    (i j : Fin L) : winCount (replicateQuestions k R) i j = k * winCount R i j := by
  rw [winCount_apply, winCount_apply]; simp_rw [replicateQuestions_apply]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin k × Fin M ↦
        ∑ n : Fin N, if R i p.2 n = true ∧ R j p.2 n = false then 1 else 0),
    Fintype.sum_prod_type]; simp [Finset.sum_const, smul_eq_mul]

/-- Real decisive win matrix scales by `k` under `replicateQuestions`. -/
theorem winCountReal_replicateQuestions {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N)
    (i j : Fin L) :
    winCountReal (replicateQuestions k R) i j = (k : ℝ) * winCountReal R i j := by
  rw [winCountReal_apply, winCountReal_apply, winCount_replicateQuestions, Nat.cast_mul]

/-- Decisive win counts scale by `k` under `replicateTrials`. -/
theorem winCount_replicateTrials {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N)
    (i j : Fin L) : winCount (replicateTrials k R) i j = k * winCount R i j := by
  rw [winCount_apply, winCount_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; simp_rw [replicateTrials_apply]
  rw [Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin k × Fin N ↦ if R i m p.2 = true ∧ R j m p.2 = false then 1 else 0),
    Fintype.sum_prod_type]; simp [Finset.sum_const, smul_eq_mul]

/-- Real decisive win matrix scales by `k` under `replicateTrials`. -/
theorem winCountReal_replicateTrials {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N)
    (i j : Fin L) : winCountReal (replicateTrials k R) i j = (k : ℝ) * winCountReal R i j := by
  rw [winCountReal_apply, winCountReal_apply, winCount_replicateTrials, Nat.cast_mul]

/-- `bradleyTerryLogLik` scales by `k` under `replicateQuestions`. -/
theorem bradleyTerryLogLik_replicateQuestions {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N)
    (π : Fin L → ℝ) :
    bradleyTerryLogLik (winCountReal (replicateQuestions k R)) π =
      (k : ℝ) * bradleyTerryLogLik (winCountReal R) π := by
  rw [show winCountReal (replicateQuestions k R) = fun i j ↦ (k : ℝ) * winCountReal R i j from
    funext₂ (winCountReal_replicateQuestions k R), bradleyTerryLogLik_smul_weights]

/-- `bradleyTerryLogLik` scales by `k` under `replicateTrials`. -/
theorem bradleyTerryLogLik_replicateTrials {L M N : ℕ} (k : ℕ) (R : ResponseTensor L M N)
    (π : Fin L → ℝ) :
    bradleyTerryLogLik (winCountReal (replicateTrials k R)) π =
      (k : ℝ) * bradleyTerryLogLik (winCountReal R) π := by
  rw [show winCountReal (replicateTrials k R) = fun i j ↦ (k : ℝ) * winCountReal R i j from
    funext₂ (winCountReal_replicateTrials k R), bradleyTerryLogLik_smul_weights]

/-- `bradleyTerryFOC` is invariant under `replicateQuestions` for `0 < k`. -/
theorem bradleyTerryFOC_replicateQuestions_iff {L M N k : ℕ} (hk : 0 < k)
    (R : ResponseTensor L M N) (π : Fin L → ℝ) :
    bradleyTerryFOC (winCountReal (replicateQuestions k R)) π ↔
      bradleyTerryFOC (winCountReal R) π := by
  rw [show winCountReal (replicateQuestions k R) = fun i j ↦ (k : ℝ) * winCountReal R i j from
    funext₂ (winCountReal_replicateQuestions k R)]
  exact bradleyTerryFOC_smul_weights (winCountReal R) π (Nat.cast_pos.mpr hk)

/-- `bradleyTerryFOC` is invariant under `replicateTrials` for `0 < k`. -/
theorem bradleyTerryFOC_replicateTrials_iff {L M N k : ℕ} (hk : 0 < k)
    (R : ResponseTensor L M N) (π : Fin L → ℝ) :
    bradleyTerryFOC (winCountReal (replicateTrials k R)) π ↔
      bradleyTerryFOC (winCountReal R) π := by
  rw [show winCountReal (replicateTrials k R) = fun i j ↦ (k : ℝ) * winCountReal R i j from
    funext₂ (winCountReal_replicateTrials k R)]
  exact bradleyTerryFOC_smul_weights (winCountReal R) π (Nat.cast_pos.mpr hk)

private lemma winDigraph_smul_pos {ι : Type*} (W : ι → ι → ℝ) {c : ℝ} (hc : 0 < c) :
    winDigraph (fun i j ↦ c * W i j) = winDigraph W := by
  ext i j; simp only [winDigraph_adj, mul_pos_iff_of_pos_left hc]

private lemma isMaxOn_pos_smul_weights_iff {ι : Type*} [Fintype ι] (W : ι → ι → ℝ)
    {c : ℝ} (hc : 0 < c) (π : ι → ℝ) :
    IsMaxOn (bradleyTerryLogLik (fun i j ↦ c * W i j)) {p | ∀ i, 0 < p i} π ↔
      IsMaxOn (bradleyTerryLogLik W) {p | ∀ i, 0 < p i} π := by
  simp only [IsMaxOn, IsMaxFilter, eventually_principal, Set.mem_ofPred_eq,
    bradleyTerryLogLik_smul_weights]
  exact forall_congr' fun p ↦ imp_congr_right fun _ ↦ mul_le_mul_iff_right₀ hc

private lemma isMinOn_centered_smul_weights_iff {ι : Type*} [Fintype ι] (W : ι → ι → ℝ)
    {c : ℝ} (hc : 0 < c) (θ : EuclideanSpace ℝ ι) :
    IsMinOn (bradleyTerryNegLogLik (fun i j ↦ c * W i j)) (bradleyTerryCenteredSet ι) θ ↔
      IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet ι) θ := by
  simp only [IsMinOn, IsMinFilter, eventually_principal, bradleyTerryNegLogLik_smul_weights]
  exact forall_congr' fun φ ↦ imp_congr_right fun _ ↦ mul_le_mul_iff_right₀ hc

private lemma kendallTauB_order_012_vs_102 {x y : Fin 3 → ℝ}
    (hx : x 2 < x 1 ∧ x 1 < x 0) (hy : y 2 < y 0 ∧ y 0 < y 1) : kendallTauB x y = 1 / 3 := by
  have hs (a b : ℝ) (h : a < b) : Real.sign (b - a) = 1 ∧ Real.sign (a - b) = -1 :=
    ⟨Real.sign_of_pos (sub_pos.mpr h), Real.sign_of_neg (sub_neg.mpr h)⟩
  obtain ⟨hx01, hx10⟩ := hs _ _ hx.2; obtain ⟨hx12, hx21⟩ := hs _ _ hx.1
  obtain ⟨hx02, hx20⟩ := hs _ _ (hx.1.trans hx.2); obtain ⟨hy10, hy01⟩ := hs _ _ hy.2
  obtain ⟨hy02, hy20⟩ := hs _ _ hy.1; obtain ⟨hy12, hy21⟩ := hs _ _ (hy.1.trans hy.2)
  rw [kendallTauB_def, kendallConcordanceDiff_def, kendallPairNonTies_def, kendallPairNonTies_def]
  simp only [Fin.sum_univ_three, sub_self, Real.sign_zero, mul_zero, add_zero, zero_add,
    hx01, hx10, hx02, hx20, hx12, hx21, hy01, hy10, hy02, hy20, hy12, hy21]
  norm_num; rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-! ### Case-1 source erratum: `bayesUniformBinary` vs `meanAccuracy` -/

/-- Exact binary gap between `bayesUniformBinary` and `meanAccuracy` for `0 < M`. -/
theorem bayesUniformBinary_sub_meanAccuracy {L M N : ℕ} (hM : 0 < M) (R : ResponseTensor L M N)
    (l : Fin L) :
    bayesUniformBinary R l - meanAccuracy R l = (1 - 2 * meanAccuracy R l) / ((N : ℝ) + 2) := by
  rw [bayesUniformBinary_eq_affine_meanAccuracy R hM]
  have hden : (N : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

/-- Sharp uniform gap bound `|bayesUniformBinary R l - meanAccuracy R l| ≤ 1 / ((N : ℝ) + 2)`. -/
theorem abs_bayesUniformBinary_sub_meanAccuracy_le {L M N : ℕ} (R : ResponseTensor L M N)
    (l : Fin L) : |bayesUniformBinary R l - meanAccuracy R l| ≤ 1 / ((N : ℝ) + 2) := by
  by_cases hM : M = 0
  · subst hM
    rw [bayesUniformBinary_eq_score, bayesUniformBinaryScore_apply, meanAccuracy_apply]
    simp only [CharP.cast_eq_zero, zero_mul, div_zero, Finset.univ_eq_empty, Finset.sum_empty,
      sub_self, abs_zero]; positivity
  · rw [bayesUniformBinary_sub_meanAccuracy (Nat.pos_of_ne_zero hM), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
    have h0 := meanAccuracy_nonneg R l
    have h1 := meanAccuracy_le_one R l
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

/-- The uniform bound `1 / ((N : ℝ) + 2)` vanishes as `N → ∞`. -/
theorem tendsto_bayesUniformBinary_gap_bound :
    Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Constant-`true` response tensor exhibiting the `Θ(N⁻¹)` gap independently of `M`. -/
def allTrueTensor (L M N : ℕ) : ResponseTensor L M N := fun _ _ _ ↦ true

/-- Definitional expansion of `allTrueTensor`. -/
theorem allTrueTensor_def (L M N : ℕ) : allTrueTensor L M N = fun _ _ _ ↦ true := by rfl

/-- Pointwise evaluation of `allTrueTensor`. -/
@[simp]
theorem allTrueTensor_apply {L M N : ℕ} (l : Fin L) (m : Fin M) (n : Fin N) :
    allTrueTensor L M N l m n = true := by rfl

/-- `meanAccuracy` of `allTrueTensor` equals `1` when `0 < M` and `0 < N`. -/
theorem meanAccuracy_allTrueTensor {L M N : ℕ} (hM : 0 < M) (hN : 0 < N) (l : Fin L) :
    meanAccuracy (allTrueTensor L M N) l = 1 := by
  rw [meanAccuracy_eq_totalSolveCount, totalSolveCount_apply]
  simp only [solveCount_apply, allTrueTensor_apply, ↓reduceIte, Finset.sum_const,
    Finset.card_fin, smul_eq_mul, mul_one, Nat.cast_mul]
  exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') (Nat.cast_ne_zero.mpr hN.ne'))

/-- `bayesUniformBinary` of `allTrueTensor` equals `(N + 1) / (N + 2)` when `0 < M`. -/
theorem bayesUniformBinary_allTrueTensor {L M N : ℕ} (hM : 0 < M) (l : Fin L) :
    bayesUniformBinary (allTrueTensor L M N) l = ((N : ℝ) + 1) / ((N : ℝ) + 2) := by
  rw [bayesUniformBinary_eq_score, bayesUniformBinaryScore_apply, totalSolveCount_apply]
  simp only [solveCount_apply, allTrueTensor_apply, ↓reduceIte, Finset.sum_const,
    Finset.card_fin, smul_eq_mul, mul_one, Nat.cast_mul]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'; field_simp

/-- At `N = 1`, `|bayesUniformBinary (allTrueTensor 1 M 1) 0 - meanAccuracy ... 0| = 1 / 3`
for every `M ≥ 1`. -/
theorem abs_bayesUniformBinary_sub_meanAccuracy_allTrueTensor_one {M : ℕ} (hM : 0 < M) :
    |bayesUniformBinary (allTrueTensor 1 M 1) 0 - meanAccuracy (allTrueTensor 1 M 1) 0| =
      1 / 3 := by
  rw [bayesUniformBinary_allTrueTensor hM, meanAccuracy_allTrueTensor hM zero_lt_one]; norm_num

/-- Erratum refutation: the gap `|bayesUniformBinary - meanAccuracy|` is not `O((MN)⁻¹)`. -/
theorem not_exists_inv_MN_gap_bound :
    ¬ ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
      |bayesUniformBinary (allTrueTensor 1 M 1) 0 - meanAccuracy (allTrueTensor 1 M 1) 0| ≤
        C / ((M : ℝ) * 1) := by
  rintro ⟨C, hC⟩
  by_cases hle0 : C ≤ 0
  · have h1 := hC 1 le_rfl
    rw [abs_bayesUniformBinary_sub_meanAccuracy_allTrueTensor_one zero_lt_one] at h1
    norm_num at h1; linarith
  · push Not at hle0; obtain ⟨M, hM⟩ := exists_nat_gt (3 * C)
    have hM1 : 1 ≤ M := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_trans (by positivity) hM))
    have hMb := hC M hM1
    rw [abs_bayesUniformBinary_sub_meanAccuracy_allTrueTensor_one hM1, mul_one,
      le_div_iff₀ (Nat.cast_pos.mpr hM1)] at hMb; linarith

/-- Deterministic erratum refutation: at `N = 1`, `bayesUniformBinary (allTrueTensor 1 M 1) 0`
equals `2 / 3` for all `M ≥ 1` and does not converge to `1` as `M → ∞`. -/
theorem not_tendsto_bayesUniformBinary_allTrueTensor :
    ¬ Tendsto (fun M : ℕ ↦ bayesUniformBinary (allTrueTensor 1 M 1) 0) atTop (𝓝 (1 : ℝ)) := by
  intro hlim
  have hconst : Tendsto (fun M : ℕ ↦ bayesUniformBinary (allTrueTensor 1 M 1) 0)
      atTop (𝓝 ((2 : ℝ) / 3)) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [bayesUniformBinary_allTrueTensor hM]; norm_num)
  have heq : (2 : ℝ) / 3 = 1 := tendsto_nhds_unique hconst hlim; norm_num at heq

/-! ### Large-budget deterministic disagreement under replication -/

private lemma counterexample_disagreement_of_scaled {M N k : ℕ} (hM : 0 < M) (hk : 0 < k)
    (R : ResponseTensor 3 M N)
    (hmean_eq : ∀ l, meanAccuracy R l = meanAccuracy counterexampleTensor l)
    (hW : winCountReal R = fun i j ↦ (k : ℝ) * winCountReal counterexampleTensor i j) :
    (winDigraph (winCountReal R)).IsStronglyConnected ∧
      (meanAccuracy R 2 < meanAccuracy R 1 ∧ meanAccuracy R 1 < meanAccuracy R 0) ∧
      (bayesUniformBinary R 2 < bayesUniformBinary R 1 ∧
        bayesUniformBinary R 1 < bayesUniformBinary R 0) ∧
      (∃! θ : EuclideanSpace ℝ (Fin 3), θ ∈ bradleyTerryCenteredSet (Fin 3) ∧
        IsMinOn (bradleyTerryNegLogLik (winCountReal R)) (bradleyTerryCenteredSet (Fin 3)) θ) ∧
      (∀ θ ∈ bradleyTerryCenteredSet (Fin 3),
        IsMinOn (bradleyTerryNegLogLik (winCountReal R)) (bradleyTerryCenteredSet (Fin 3)) θ →
          θ 2 < θ 0 ∧ θ 0 < θ 1) ∧
      (∀ π : Fin 3 → ℝ, (∀ i, 0 < π i) →
        IsMaxOn (bradleyTerryLogLik (winCountReal R)) {p | ∀ i, 0 < p i} π →
          π 2 < π 0 ∧ π 0 < π 1 ∧ kendallTauB (meanAccuracy R) π = 1 / 3 ∧
            kendallTauB (bayesUniformBinary R) π = 1 / 3) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsc : (winDigraph (winCountReal R)).IsStronglyConnected := by
    rw [hW, winDigraph_smul_pos _ hk_pos]; exact winDigraph_counterexampleTensor_isStronglyConnected
  have hmean : meanAccuracy R 2 < meanAccuracy R 1 ∧ meanAccuracy R 1 < meanAccuracy R 0 := by
    simp only [hmean_eq]; exact meanAccuracy_counterexampleTensor_strictOrder
  have hbayes : bayesUniformBinary R 2 < bayesUniformBinary R 1 ∧
      bayesUniformBinary R 1 < bayesUniformBinary R 0 := by
    simp only [bayesUniformBinary_lt_iff_meanAccuracy_lt R hM]; exact hmean
  refine ⟨hsc, hmean, hbayes, existsUnique_isMinOn_bradleyTerryNegLogLik
    (fun i j ↦ by rw [winCountReal_apply]; exact Nat.cast_nonneg _) hsc, ?_, ?_⟩
  · intro θ _ hmin; rw [hW, isMinOn_centered_smul_weights_iff _ hk_pos] at hmin
    exact counterexample_centered_minimizer_strictOrder hmin
  · intro π hπ hmax; rw [hW, isMaxOn_pos_smul_weights_iff _ hk_pos] at hmax
    have hord := counterexample_bt_maximizer_strictOrder hπ hmax
    exact ⟨hord.1, hord.2, kendallTauB_order_012_vs_102 hmean hord,
      kendallTauB_order_012_vs_102 hbayes hord⟩

/-- Question replication `replicateQuestions k counterexampleTensor` (`M = k * 8, N = 1`)
preserves strict `0 > 1 > 2` vs `1 > 0 > 2` disagreement for every `k ≥ 1`. -/
theorem replicateQuestions_counterexample_disagreement {k : ℕ} (hk : 0 < k) :
    let R := replicateQuestions k counterexampleTensor
    (winDigraph (winCountReal R)).IsStronglyConnected ∧
      (meanAccuracy R 2 < meanAccuracy R 1 ∧ meanAccuracy R 1 < meanAccuracy R 0) ∧
      (bayesUniformBinary R 2 < bayesUniformBinary R 1 ∧
        bayesUniformBinary R 1 < bayesUniformBinary R 0) ∧
      (∃! θ : EuclideanSpace ℝ (Fin 3), θ ∈ bradleyTerryCenteredSet (Fin 3) ∧
        IsMinOn (bradleyTerryNegLogLik (winCountReal R)) (bradleyTerryCenteredSet (Fin 3)) θ) ∧
      (∀ θ ∈ bradleyTerryCenteredSet (Fin 3),
        IsMinOn (bradleyTerryNegLogLik (winCountReal R)) (bradleyTerryCenteredSet (Fin 3)) θ →
          θ 2 < θ 0 ∧ θ 0 < θ 1) ∧
      (∀ π : Fin 3 → ℝ, (∀ i, 0 < π i) →
        IsMaxOn (bradleyTerryLogLik (winCountReal R)) {p | ∀ i, 0 < p i} π →
          π 2 < π 0 ∧ π 0 < π 1 ∧ kendallTauB (meanAccuracy R) π = 1 / 3 ∧
            kendallTauB (bayesUniformBinary R) π = 1 / 3) :=
  counterexample_disagreement_of_scaled (Nat.mul_pos hk (by decide)) hk _
    (fun l ↦ meanAccuracy_replicateQuestions hk counterexampleTensor l)
    (funext₂ (winCountReal_replicateQuestions k counterexampleTensor))

/-- Trial replication `replicateTrials k counterexampleTensor` (`M = 8, N = k`)
preserves strict `0 > 1 > 2` vs `1 > 0 > 2` disagreement for every `k ≥ 1`. -/
theorem replicateTrials_counterexample_disagreement {k : ℕ} (hk : 0 < k) :
    let R := replicateTrials k counterexampleTensor
    (winDigraph (winCountReal R)).IsStronglyConnected ∧
      (meanAccuracy R 2 < meanAccuracy R 1 ∧ meanAccuracy R 1 < meanAccuracy R 0) ∧
      (bayesUniformBinary R 2 < bayesUniformBinary R 1 ∧
        bayesUniformBinary R 1 < bayesUniformBinary R 0) ∧
      (∃! θ : EuclideanSpace ℝ (Fin 3), θ ∈ bradleyTerryCenteredSet (Fin 3) ∧
        IsMinOn (bradleyTerryNegLogLik (winCountReal R)) (bradleyTerryCenteredSet (Fin 3)) θ) ∧
      (∀ θ ∈ bradleyTerryCenteredSet (Fin 3),
        IsMinOn (bradleyTerryNegLogLik (winCountReal R)) (bradleyTerryCenteredSet (Fin 3)) θ →
          θ 2 < θ 0 ∧ θ 0 < θ 1) ∧
      (∀ π : Fin 3 → ℝ, (∀ i, 0 < π i) →
        IsMaxOn (bradleyTerryLogLik (winCountReal R)) {p | ∀ i, 0 < p i} π →
          π 2 < π 0 ∧ π 0 < π 1 ∧ kendallTauB (meanAccuracy R) π = 1 / 3 ∧
            kendallTauB (bayesUniformBinary R) π = 1 / 3) :=
  counterexample_disagreement_of_scaled (by decide) hk _
    (fun l ↦ meanAccuracy_replicateTrials hk counterexampleTensor l)
    (funext₂ (winCountReal_replicateTrials k counterexampleTensor))

end Papers.arxiv_2603_10960
