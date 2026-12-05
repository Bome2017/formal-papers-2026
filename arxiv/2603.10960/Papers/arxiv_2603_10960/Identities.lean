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
public import Papers.arxiv_2603_10960.Defs
public import Papers.arxiv_2603_10960.Methods
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

/-!
# Structural Identities, Bounds, and Equivalences for Test-Time Scaling Ranking

This module proves the algebraic, probabilistic, combinatorial, order-equivalence, and
spectral/Hodge identities across the ranking definitions in `Papers.arxiv_2603_10960.Defs` and
`Papers.arxiv_2603_10960.Methods` from `arXiv:2603.10960v1` under standard Lean axioms.

## Main declarations

- Pointwise & inverse-difficulty: `meanAccuracy_eq_totalSolveCount`, `solveRate_nonneg`,
  `solveRate_le_one`, `meanAccuracy_nonneg`, `meanAccuracy_le_one`, `invDiffWeight_nonneg`,
  `sum_invDiffWeight_eq_one`.
- Pairwise, Tied-split, SerialRank, HodgeRank, Nash, setwise: `winCount_self`, `tieCount_symm`,
  `winCount_add_winCount_add_tieCount`, `tiedSplitWinProb_add_symm`, `tiedSplitWinProb_nonneg`,
  `tiedSplitWinProb_le_one`, `serialRankMatrix_self`, `serialRankMatrix_skew`,
  `abs_serialRankMatrix_le_one`, `hodgeFlow_self`, `hodgeFlow_skew`,
  `hodgeFlow_eq_neg_serialRankMatrix`, `nashPayoff_self`, `nashPayoff_skew`,
  `abs_nashPayoff_le_one`, `winnerSet_disjoint_loserSet`, `winnerSet_union_loserSet`,
  `winCount_eq_sum_winnerSet_loserSet`, `totalSolveCount_sub_eq_winCount_sub`.
- `Pass@k` family & Bayesian: `passAtK_one`, `passHatK_one`, `gPassAtK_zero_eq_passAtK`,
  `gPassAtK_pos_le_inv_eq_passAtK`, `gPassAtK_one_eq_passHatK`, `gPassAtK_antitone_tau`,
  `mgPassAtK_eq_sum`, `bayesUniformBinary_eq_score`, `bayesGreedyBinary_eq_score`,
  `bayesUniformBinary_eq_affine_meanAccuracy`, `bayesUniformBinary_lt_iff_meanAccuracy_lt`,
  `bayesUniformBinary_le_iff_meanAccuracy_le`, `kendallTauB_bayesUniformBinary_meanAccuracy`.
- Voting (`N = 1`), paired-comparison, Rasch, spectral, Hodge, Kendall $\tau_b$:
  `questionPrefTied_add_symm`, `questionMargin_self`, `questionMargin_skew`, `tieAvgRank_n1`,
  `bordaScore_n1_lt_iff`, `bordaScore_n1_le_iff`, `copelandScore_n1_lt_of_lt`,
  `copelandScore_n1_lt_iff`, `copelandScore_n1_le_iff`, `bradleyTerryLogLik_eq_sum_ne`,
  `davidsonProbs_sum_eq_one`, `raoKupperProbs_sum_eq_one`, `raschProb_shift_invariant`,
  `raschLogLik_shift_invariant`, `rankCentralityMatrix_nonneg`, `rankCentralityMatrix_rowSum`,
  `alphaRankFixation_mem_Icc`, `alphaRankMatrix_nonneg`, `alphaRankMatrix_rowSum`,
  `serialRankSimilarity_isSymm`, `serialRankLaplacian_mulVec_one`, `hodgeObjective_nonneg`,
  `hodgeObjective_add_const`, `kendallTauBCounts_eq_kendallTauB`.
-/

public section

open scoped BigOperators Matrix
open PaperLib

namespace Papers.arxiv_2603_10960

/-! ### Pointwise quantities and inverse-difficulty weights -/

theorem meanAccuracy_eq_totalSolveCount {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) :
    meanAccuracy R l = (totalSolveCount R l : ℝ) / ((M : ℝ) * (N : ℝ)) := by
  rw [meanAccuracy_apply, totalSolveCount_apply]
  simp only [solveRate_apply, ← Finset.sum_div, div_div, mul_comm (N : ℝ) (M : ℝ), Nat.cast_sum]

theorem solveRate_nonneg {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) (m : Fin M) :
    0 ≤ solveRate R l m := by rw [solveRate_apply]; positivity

theorem solveRate_le_one {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) (m : Fin M) :
    solveRate R l m ≤ 1 := by
  rw [solveRate_apply]; rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr (solveCount_le R l m))

theorem meanAccuracy_nonneg {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) :
    0 ≤ meanAccuracy R l := by
  rw [meanAccuracy_apply]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ solveRate_nonneg R l m) (Nat.cast_nonneg M)

theorem meanAccuracy_le_one {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) :
    meanAccuracy R l ≤ 1 := by
  rw [meanAccuracy_apply]; rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hM)).mpr
      ((Finset.sum_le_sum fun m _ ↦ solveRate_le_one R l m).trans_eq (by simp))

theorem invDiffWeight_nonneg {L M N : ℕ} (R : ResponseTensor L M N) {ε : ℝ} (hε : 0 < ε)
    (m : Fin M) : 0 ≤ invDiffWeight R ε m := by
  rw [invDiffWeight_apply]
  exact div_nonneg (one_div_nonneg.mpr (clipUnit_pos _ hε).le)
    (Finset.sum_nonneg fun _ _ ↦ one_div_nonneg.mpr (clipUnit_pos _ hε).le)

theorem sum_invDiffWeight_eq_one {L M N : ℕ} (R : ResponseTensor L M N) {ε : ℝ} (hε : 0 < ε)
    (hM : 0 < M) : ∑ m : Fin M, invDiffWeight R ε m = 1 := by
  simp only [invDiffWeight_apply, ← Finset.sum_div]
  have hden : 0 < ∑ m' : Fin M, 1 / clipUnit (itemGlobalSolveRate R m') ε :=
    Finset.sum_pos (fun m' _ ↦ one_div_pos.mpr (clipUnit_pos _ hε)) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact div_self hden.ne'

/-! ### Pairwise counts, Tied-split, SerialRank, HodgeRank, Nash, and setwise counts -/

theorem winCount_self {L M N : ℕ} (R : ResponseTensor L M N) (i : Fin L) : winCount R i i = 0 := by
  rw [winCount_apply]; exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ by simp

theorem tieCount_symm {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    tieCount R i j = tieCount R j i := by simp only [tieCount_apply, eq_comm]

theorem winCount_add_winCount_add_tieCount {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    winCount R i j + winCount R j i + tieCount R i j = M * N := by
  simp only [winCount_apply, tieCount_apply, ← Finset.sum_add_distrib]
  trans ∑ _m : Fin M, ∑ _n : Fin N, 1
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    cases R i m n <;> cases R j m n <;> simp
  · simp

theorem tiedSplitWinProb_add_symm {L M N : ℕ} (R : ResponseTensor L M N)
    (hM : 0 < M) (hN : 0 < N) (i j : Fin L) :
    tiedSplitWinProb R i j + tiedSplitWinProb R j i = 1 := by
  rw [tiedSplitWinProb_apply, tiedSplitWinProb_apply]
  by_cases hij : i = j
  · subst hij; norm_num
  · have hc : (winCount R i j : ℝ) + winCount R j i + tieCount R i j = M * N := by
      exact_mod_cast winCount_add_winCount_add_tieCount R i j
    have hc' : (winCount R j i : ℝ) + winCount R i j + tieCount R j i = M * N := by
      rw [tieCount_symm]; linear_combination hc
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hij)), hc, hc', tieCount_symm R j i,
      ← add_div, div_eq_one_iff_eq (by positivity)]
    linear_combination hc

theorem tiedSplitWinProb_nonneg {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    0 ≤ tiedSplitWinProb R i j := by rw [tiedSplitWinProb_apply]; split_ifs <;> positivity

theorem tiedSplitWinProb_le_one {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    tiedSplitWinProb R i j ≤ 1 := by
  rw [tiedSplitWinProb_apply]; split_ifs
  · norm_num
  · by_cases hden : (winCount R i j : ℝ) + winCount R j i + tieCount R i j = 0
    · rw [hden, div_zero]; norm_num
    · have hpos : 0 < (winCount R i j : ℝ) + winCount R j i + tieCount R i j :=
        lt_of_le_of_ne (by positivity) (Ne.symm hden)
      exact (div_le_one hpos).mpr (by
        linarith [Nat.cast_nonneg (α := ℝ) (winCount R j i),
          Nat.cast_nonneg (α := ℝ) (tieCount R i j)])

theorem serialRankMatrix_self {L M N : ℕ} (R : ResponseTensor L M N) (i : Fin L) :
    serialRankMatrix R i i = 0 := by rw [serialRankMatrix_apply, sub_self, zero_div]

theorem serialRankMatrix_skew {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    serialRankMatrix R j i = -serialRankMatrix R i j := by
  simp only [serialRankMatrix_apply, tieCount_symm R j i, ← neg_div]; ring

theorem abs_serialRankMatrix_le_one {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    |serialRankMatrix R i j| ≤ 1 := by
  rw [serialRankMatrix_apply]
  by_cases hden : (winCount R i j : ℝ) + winCount R j i + tieCount R i j = 0
  · rw [hden, div_zero, abs_zero]; norm_num
  · have hpos : 0 < (winCount R i j : ℝ) + winCount R j i + tieCount R i j :=
      lt_of_le_of_ne (by positivity) (Ne.symm hden)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
    have hnn : ∀ n : ℕ, (0 : ℝ) ≤ n := Nat.cast_nonneg
    exact ⟨by linarith [hnn (winCount R i j), hnn (winCount R j i), hnn (tieCount R i j)],
      by linarith [hnn (winCount R i j), hnn (winCount R j i), hnn (tieCount R i j)]⟩

theorem hodgeFlow_self {L M N : ℕ} (R : ResponseTensor L M N) (i : Fin L) :
    hodgeFlow R i i = 0 := by rw [hodgeFlow_apply, sub_self]

theorem hodgeFlow_skew {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    hodgeFlow R j i = -hodgeFlow R i j := by rw [hodgeFlow_apply, hodgeFlow_apply]; ring

theorem hodgeFlow_eq_neg_serialRankMatrix {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    hodgeFlow R i j = -serialRankMatrix R i j := by
  rw [hodgeFlow_apply, serialRankMatrix_apply, tiedSplitWinProb_apply, tiedSplitWinProb_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hij)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hij), tieCount_symm R j i,
      show (winCount R j i : ℝ) + winCount R i j + tieCount R i j =
        (winCount R i j : ℝ) + winCount R j i + tieCount R i j by ring,
      ← sub_div, ← neg_div]
    ring

theorem nashPayoff_self {L M N : ℕ} (R : ResponseTensor L M N) (i : Fin L) :
    nashPayoff R i i = 0 := by rw [nashPayoff_apply, tiedSplitWinProb_apply]; simp

theorem nashPayoff_skew {L M N : ℕ} (R : ResponseTensor L M N)
    (hM : 0 < M) (hN : 0 < N) (i j : Fin L) : nashPayoff R j i = -nashPayoff R i j := by
  have hsum := tiedSplitWinProb_add_symm R hM hN i j
  rw [nashPayoff_apply, nashPayoff_apply]; linarith

theorem abs_nashPayoff_le_one {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    |nashPayoff R i j| ≤ 1 := by
  rw [nashPayoff_apply, abs_le]
  exact ⟨by linarith [tiedSplitWinProb_nonneg R i j], by linarith [tiedSplitWinProb_le_one R i j]⟩

theorem winnerSet_disjoint_loserSet {L M N : ℕ} (R : ResponseTensor L M N)
    (m : Fin M) (n : Fin N) : Disjoint (winnerSet R m n) (loserSet R m n) :=
  Finset.disjoint_left.mpr fun l hlW hlL ↦ by
    rw [mem_winnerSet] at hlW; rw [mem_loserSet] at hlL; simp [hlW] at hlL

theorem winnerSet_union_loserSet {L M N : ℕ} (R : ResponseTensor L M N)
    (m : Fin M) (n : Fin N) : winnerSet R m n ∪ loserSet R m n = Finset.univ := by
  ext l; simp only [Finset.mem_union, mem_winnerSet, mem_loserSet, Finset.mem_univ, iff_true]
  cases R l m n <;> simp

theorem winCount_eq_sum_winnerSet_loserSet {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    winCount R i j =
      ∑ m : Fin M, ∑ n : Fin N, if i ∈ winnerSet R m n ∧ j ∈ loserSet R m n then 1 else 0 := by
  rw [winCount_apply]; simp only [mem_winnerSet, mem_loserSet]

theorem totalSolveCount_sub_eq_winCount_sub {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    (totalSolveCount R i : ℤ) - (totalSolveCount R j : ℤ) =
      (winCount R i j : ℤ) - (winCount R j i : ℤ) := by
  simp only [totalSolveCount_apply, solveCount_apply, winCount_apply, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  cases R i m n <;> cases R j m n <;> simp

/-! ### Pass@k, Pass-hat@k, G-Pass@k, and mG-Pass@k identities -/

theorem passAtK_one {N ν : ℕ} (hN : 0 < N) (hν : ν ≤ N) :
    passAtK N ν 1 = (ν : ℝ) / (N : ℝ) := by
  rw [passAtK_apply, Nat.choose_one_right, Nat.choose_one_right, Nat.cast_sub hν]
  have hNpos : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp; ring

theorem passHatK_one (N ν : ℕ) : passHatK N ν 1 = (ν : ℝ) / (N : ℝ) := by
  rw [passHatK_apply, Nat.choose_one_right, Nat.choose_one_right]

theorem gPassAtK_zero_eq_passAtK (N ν k : ℕ) : gPassAtK N ν k 0 = passAtK N ν k := by
  rw [gPassAtK_apply]; simp

private lemma sum_Icc_one_hypergeometricWeight {N ν k : ℕ} (hν : ν ≤ N) (hkN : k ≤ N) :
    ∑ j ∈ Finset.Icc 1 k, (TauCeti.Probability.hypergeometricWeight N ν k j).toReal =
      passAtK N ν k := by
  have htoReal :
      ∑ j ∈ Finset.range (k + 1), (TauCeti.Probability.hypergeometricWeight N ν k j).toReal =
        1 := by
    rw [← ENNReal.toReal_sum fun j _ ↦
        TauCeti.Probability.hypergeometricWeight_ne_top N ν k j hkN,
      TauCeti.Probability.sum_hypergeometricWeight hν hkN, ENNReal.toReal_one]
  have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at htoReal
  have hw0 : (TauCeti.Probability.hypergeometricWeight N ν k 0).toReal =
      ((N - ν).choose k : ℝ) / (N.choose k : ℝ) := by
    rw [TauCeti.Probability.hypergeometricWeight_of_le (Nat.zero_le k), Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul, ENNReal.toReal_div]; norm_cast
  rw [passAtK_apply, ← hw0]; linarith

theorem gPassAtK_pos_le_inv_eq_passAtK {N ν k : ℕ} {τ : ℝ}
    (hk : 0 < k) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / (k : ℝ)) (hν : ν ≤ N) (hkN : k ≤ N) :
    gPassAtK N ν k τ = passAtK N ν k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hceil : ⌈τ * (k : ℝ)⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff one_ne_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one]
    exact ⟨mul_pos hτ0 hkpos,
      (mul_le_mul_of_nonneg_right hτ1 hkpos.le).trans_eq (one_div_mul_cancel hkpos.ne')⟩
  rw [gPassAtK_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hτ0.not_ge), hceil]
  exact sum_Icc_one_hypergeometricWeight hν hkN

theorem gPassAtK_one_eq_passHatK (N ν k : ℕ) : gPassAtK N ν k 1 = passHatK N ν k := by
  have hceil : ⌈(1 : ℝ) * (k : ℝ)⌉₊ = k := by rw [one_mul, Nat.ceil_natCast]
  rw [gPassAtK_apply, ite_eq_right_iff.mpr (fun h ↦ by norm_num at h), hceil, Finset.Icc_self,
    Finset.sum_singleton, TauCeti.Probability.hypergeometricWeight_of_le (le_refl k),
    Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, ENNReal.toReal_div,
    passHatK_apply]
  norm_cast

theorem gPassAtK_antitone_tau {N ν k : ℕ} {τ₁ τ₂ : ℝ}
    (hk : 0 < k) (hν : ν ≤ N) (hkN : k ≤ N) (hτ : τ₁ ≤ τ₂) :
    gPassAtK N ν k τ₂ ≤ gPassAtK N ν k τ₁ := by
  rw [gPassAtK_apply, gPassAtK_apply]; split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (hτ.trans h2) h1
  · rw [← sum_Icc_one_hypergeometricWeight hν hkN]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left
      (Nat.ceil_pos.mpr (mul_pos (not_le.mp h2) (Nat.cast_pos.mpr hk))))
      fun _ _ _ ↦ ENNReal.toReal_nonneg
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg k))))
      fun _ _ _ ↦ ENNReal.toReal_nonneg

theorem mgPassAtK_eq_sum {N ν k : ℕ} (hν : ν ≤ N) :
    mgPassAtK N ν k = (2 / (k : ℝ)) * ∑ j ∈ Finset.range (k + 1),
      (TauCeti.Probability.hypergeometricWeight N ν k j).toReal *
        max ((j : ℝ) - (⌈(k : ℝ) / 2⌉₊ : ℝ)) 0 := by
  rw [mgPassAtK_apply, TauCeti.Probability.integral_map_cast_hypergeometricMeasure
    (fun x : ℝ ↦ max (x - (⌈(k : ℝ) / 2⌉₊ : ℝ)) 0) hν]
  simp only [smul_eq_mul]

/-! ### Bayesian estimators and exact `Bayes_U@N` vs `avg@N` order-equivalence -/

theorem bayesUniformBinary_eq_score {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) :
    bayesUniformBinary R l = bayesUniformBinaryScore R l := by
  rw [bayesUniformBinary_apply, bayesMean_apply, bayesUniformBinaryScore_apply,
    bayesTotalConcentration_apply]
  have hsum : (∑ m : Fin M, ∑ k : Fin 2,
      (bayesNu (fun l' m n ↦ if R l' m n then (1 : Fin 2) else 0)
        (fun (_ : Fin M) ↦ Fin.elim0) l m k : ℝ) *
        ((![0, 1] : Fin 2 → ℝ) k - (![0, 1] : Fin 2 → ℝ) 0)) =
      (totalSolveCount R l : ℝ) + (M : ℝ) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      sub_zero, mul_one, zero_add, bayesNu_apply, catCount_apply, priorPseudoCount_apply,
      Fin.sum_univ_zero, add_zero, totalSolveCount_apply, solveCount_apply, Nat.cast_sum,
      Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    cases R l m n <;> simp
  rw [hsum]; simp only [Matrix.cons_val_zero, zero_add]; congr 2; push_cast; ring

theorem bayesGreedyBinary_eq_score {L M N D : ℕ} (R : ResponseTensor L M N)
    (R₀ : Fin L → Fin M → Fin D → Bool) (l : Fin L) :
    bayesGreedyBinary R R₀ l = bayesGreedyBinaryScore R R₀ l := by
  rw [bayesGreedyBinary_apply, bayesMean_apply, bayesGreedyBinaryScore_apply,
    bayesTotalConcentration_apply]
  have hsum : (∑ m : Fin M, ∑ k : Fin 2,
      (bayesNu (fun l' m n ↦ if R l' m n then (1 : Fin 2) else 0)
        (fun m d ↦ if R₀ l m d then (1 : Fin 2) else 0) l m k : ℝ) *
        ((![0, 1] : Fin 2 → ℝ) k - (![0, 1] : Fin 2 → ℝ) 0)) =
      (totalSolveCount R l : ℝ) +
        (∑ m : Fin M, ∑ d : Fin D, if R₀ l m d then (1 : ℝ) else 0) + (M : ℝ) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      sub_zero, mul_one, zero_add, bayesNu_apply, catCount_apply, priorPseudoCount_apply,
      totalSolveCount_apply, solveCount_apply, Nat.cast_sum, Nat.cast_add, Nat.cast_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (∑ m : Fin M, ∑ n : Fin N,
        ((if (if R l m n then (1 : Fin 2) else 0) = 1 then 1 else 0 : ℕ) : ℝ)) =
        ∑ m : Fin M, ∑ n : Fin N, ((if R l m n then 1 else 0 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by cases R l m n <;> simp
    have h2 : (∑ m : Fin M, ∑ d : Fin D,
        ((if (if R₀ l m d then (1 : Fin 2) else 0) = 1 then 1 else 0 : ℕ) : ℝ)) =
        ∑ m : Fin M, ∑ d : Fin D, if R₀ l m d then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun d _ ↦ by cases R₀ l m d <;> simp
    rw [h1, h2]; ring
  rw [hsum]; simp only [Matrix.cons_val_zero, zero_add]; congr 2; push_cast; ring

theorem bayesUniformBinary_eq_affine_meanAccuracy {L M N : ℕ} (R : ResponseTensor L M N)
    (hM : 0 < M) (l : Fin L) :
    bayesUniformBinary R l = ((N : ℝ) * meanAccuracy R l + 1) / ((N : ℝ) + 2) := by
  rw [bayesUniformBinary_eq_score, bayesUniformBinaryScore_apply, meanAccuracy_eq_totalSolveCount]
  have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hS : totalSolveCount R l = 0 := by
      rw [totalSolveCount_apply]; exact Finset.sum_eq_zero fun m _ ↦ by simp [solveCount_apply]
    rw [hS]; simp only [Nat.cast_zero, zero_mul, zero_add]; field_simp
  · have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
    field_simp

theorem bayesUniformBinary_lt_iff_meanAccuracy_lt {L M N : ℕ} (R : ResponseTensor L M N)
    (hM : 0 < M) (i j : Fin L) :
    bayesUniformBinary R i < bayesUniformBinary R j ↔ meanAccuracy R i < meanAccuracy R j := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    simp_rw [bayesUniformBinary_eq_affine_meanAccuracy R hM]
    rw [div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

theorem bayesUniformBinary_le_iff_meanAccuracy_le {L M N : ℕ} (R : ResponseTensor L M N)
    (hM : 0 < M) (i j : Fin L) :
    bayesUniformBinary R i ≤ bayesUniformBinary R j ↔ meanAccuracy R i ≤ meanAccuracy R j := by
  rw [← not_lt, ← not_lt, bayesUniformBinary_lt_iff_meanAccuracy_lt R hM]

theorem kendallTauB_bayesUniformBinary_meanAccuracy {L M N : ℕ} (R : ResponseTensor L M N)
    (hM : 0 < M) (hnc : ∃ i j : Fin L, meanAccuracy R i ≠ meanAccuracy R j) :
    ProbabilityTheory.kendallTauB (bayesUniformBinary R) (meanAccuracy R) = 1 := by
  have hne_b : ∃ i j : Fin L, bayesUniformBinary R i ≠ bayesUniformBinary R j := by
    obtain ⟨i, j, hij⟩ := hnc
    exact ⟨i, j, fun heq ↦ hij (le_antisymm
      ((bayesUniformBinary_le_iff_meanAccuracy_le R hM i j).mp heq.le)
      ((bayesUniformBinary_le_iff_meanAccuracy_le R hM j i).mp heq.symm.le))⟩
  exact (ProbabilityTheory.kendallTauB_eq_one_iff
    ((ProbabilityTheory.kendallPairNonTies_pos_iff _).mpr hne_b)
    ((ProbabilityTheory.kendallPairNonTies_pos_iff _).mpr hnc)).mpr
    (bayesUniformBinary_le_iff_meanAccuracy_le R hM)

/-! ### Voting rules and single-trial (`N = 1`) reduction -/

theorem questionPrefTied_add_symm {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    questionPrefTied R i j + questionPrefTied R j i = (M : ℝ) := by
  simp only [questionPrefTied_apply, ← Finset.sum_add_distrib]
  trans ∑ _m : Fin M, (1 : ℝ)
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases lt_trichotomy (solveCount R j m) (solveCount R i m) with h | h | h
    · simp only [h, h.ne, h.ne.symm, h.not_gt, ↓reduceIte]; norm_num
    · simp only [h, lt_irrefl, ↓reduceIte]; norm_num
    · simp only [h, h.ne, h.ne.symm, h.not_gt, ↓reduceIte]; norm_num
  · simp

theorem questionMargin_self {L M N : ℕ} (R : ResponseTensor L M N) (i : Fin L) :
    questionMargin R i i = 0 := by rw [questionMargin_apply, sub_self]

theorem questionMargin_skew {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    questionMargin R j i = -questionMargin R i j := by
  rw [questionMargin_apply, questionMargin_apply]; ring

private lemma solveCount_n1 {L M : ℕ} (R : ResponseTensor L M 1) (l : Fin L) (m : Fin M) :
    solveCount R l m = if R l m 0 then 1 else 0 := by rw [solveCount_apply, Fin.sum_univ_one]

theorem tieAvgRank_n1 {L M : ℕ} (R : ResponseTensor L M 1) (m : Fin M) (l : Fin L) :
    tieAvgRank R m l =
      if R l m 0 then (((winnerSet R m 0).card : ℝ) + 1) / 2
      else ((L : ℝ) + ((winnerSet R m 0).card : ℝ) + 1) / 2 := by
  rw [tieAvgRank_apply]
  have hpart : (loserSet R m 0).card + (winnerSet R m 0).card = L := by
    have hu := congrArg Finset.card (winnerSet_union_loserSet R m 0)
    rw [Finset.card_union_of_disjoint (winnerSet_disjoint_loserSet R m 0), Finset.card_univ,
      Fintype.card_fin] at hu
    omega
  cases hl : R l m 0
  · have hf1 : (Finset.univ.filter fun l' ↦ solveCount R l m < solveCount R l' m) =
        winnerSet R m 0 := by
      ext l'; rw [Finset.mem_filter, mem_winnerSet]
      simp only [Finset.mem_univ, true_and, solveCount_n1, hl]; cases R l' m 0 <;> simp
    have hf2 : (Finset.univ.filter fun l' ↦ solveCount R l' m = solveCount R l m) =
        loserSet R m 0 := by
      ext l'; rw [Finset.mem_filter, mem_loserSet]
      simp only [Finset.mem_univ, true_and, solveCount_n1, hl]; cases R l' m 0 <;> simp
    have hloser : ((loserSet R m 0).card : ℝ) = (L : ℝ) - ((winnerSet R m 0).card : ℝ) := by
      rw [show (loserSet R m 0).card = L - (winnerSet R m 0).card by omega, Nat.cast_sub (by omega)]
    rw [hf1, hf2, hloser]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · have hf1 : (Finset.univ.filter fun l' ↦ solveCount R l m < solveCount R l' m) = ∅ := by
      ext l'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt, solveCount_n1, hl, ↓reduceIte]; split_ifs <;> omega
    have hf2 : (Finset.univ.filter fun l' ↦ solveCount R l' m = solveCount R l m) =
        winnerSet R m 0 := by
      ext l'; rw [Finset.mem_filter, mem_winnerSet]
      simp only [Finset.mem_univ, true_and, solveCount_n1, hl, ↓reduceIte]
      cases R l' m 0 <;> simp
    rw [hf1, hf2]; simp only [↓reduceIte, Finset.card_empty, Nat.cast_zero, add_zero]; ring

theorem bordaScore_n1_lt_iff {L M : ℕ} (R : ResponseTensor L M 1) (i j : Fin L) :
    bordaScore R i < bordaScore R j ↔ meanAccuracy R i < meanAccuracy R j := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr i.pos
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hdiff : bordaScore R j - bordaScore R i =
        ((L : ℝ) / 2) * ((totalSolveCount R j : ℝ) - (totalSolveCount R i : ℝ)) := by
      rw [bordaScore_apply, bordaScore_apply, ← Finset.sum_sub_distrib, totalSolveCount_apply,
        totalSolveCount_apply]
      simp only [solveCount_n1, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [tieAvgRank_n1 R m j, tieAvgRank_n1 R m i]
      cases R i m 0 <;> cases R j m 0 <;> simp <;> ring
    have hsub : bordaScore R j - bordaScore R i =
        ((L : ℝ) * (M : ℝ) / 2) * (meanAccuracy R j - meanAccuracy R i) := by
      rw [hdiff, meanAccuracy_eq_totalSolveCount, meanAccuracy_eq_totalSolveCount]
      simp only [Nat.cast_one, mul_one]; field_simp
    rw [← sub_pos, hsub, mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < L * M / 2), sub_pos]

theorem bordaScore_n1_le_iff {L M : ℕ} (R : ResponseTensor L M 1) (i j : Fin L) :
    bordaScore R i ≤ bordaScore R j ↔ meanAccuracy R i ≤ meanAccuracy R j := by
  rw [← not_lt, ← not_lt, bordaScore_n1_lt_iff]

private lemma sign_mono {a b : ℝ} (hab : a ≤ b) : Real.sign a ≤ Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp_all [Real.sign_of_neg, Real.sign_of_pos] <;> norm_num <;> linarith

private lemma copelandScore_n1_eq {L M : ℕ} (R : ResponseTensor L M 1) (i : Fin L) :
    copelandScore R i =
      ∑ k : Fin L, Real.sign ((totalSolveCount R i : ℝ) - (totalSolveCount R k : ℝ)) := by
  rw [copelandScore_apply]
  have hwin (a b : Fin L) : questionPrefCount R a b = winCount R a b := by
    rw [questionPrefCount_apply, winCount_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Fin.sum_univ_one, solveCount_n1]; cases R a m 0 <;> cases R b m 0 <;> simp
  have hdiff (a b : Fin L) : (questionPrefCount R a b : ℝ) - questionPrefCount R b a =
      (totalSolveCount R a : ℝ) - totalSolveCount R b := by
    rw [hwin, hwin]; exact_mod_cast (totalSolveCount_sub_eq_winCount_sub R a b).symm
  simp_rw [hdiff]; symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, Real.sign_zero, zero_add]

private lemma copelandScore_n1_lt_of_total {L M : ℕ} (R : ResponseTensor L M 1)
    {i j : Fin L} (h : totalSolveCount R i < totalSolveCount R j) :
    copelandScore R i < copelandScore R j := by
  rw [copelandScore_n1_eq, copelandScore_n1_eq]
  have hltR : (totalSolveCount R i : ℝ) < (totalSolveCount R j : ℝ) := Nat.cast_lt.mpr h
  refine Finset.sum_lt_sum (fun k _ ↦ sign_mono (sub_le_sub_right hltR.le _))
    ⟨i, Finset.mem_univ i, ?_⟩
  rw [sub_self, Real.sign_zero, Real.sign_of_pos (sub_pos.mpr hltR)]; exact zero_lt_one

theorem copelandScore_n1_lt_iff {L M : ℕ} (R : ResponseTensor L M 1) (i j : Fin L) :
    copelandScore R i < copelandScore R j ↔ meanAccuracy R i < meanAccuracy R j := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hiff :
        meanAccuracy R i < meanAccuracy R j ↔ totalSolveCount R i < totalSolveCount R j := by
      rw [meanAccuracy_eq_totalSolveCount, meanAccuracy_eq_totalSolveCount, Nat.cast_one,
        mul_one, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hM), Nat.cast_lt]
    rw [hiff]; refine ⟨fun hc ↦ ?_, copelandScore_n1_lt_of_total R⟩
    by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with heq | hgt
    · exact (show copelandScore R i = copelandScore R j by simp only [copelandScore_n1_eq, heq]
        ▸ hc).false
    · exact absurd (copelandScore_n1_lt_of_total R hgt) (not_lt_of_gt hc)

theorem copelandScore_n1_lt_of_lt {L M : ℕ} (R : ResponseTensor L M 1) {i j : Fin L}
    (h : meanAccuracy R i < meanAccuracy R j) : copelandScore R i < copelandScore R j :=
  (copelandScore_n1_lt_iff R i j).mpr h

theorem copelandScore_n1_le_iff {L M : ℕ} (R : ResponseTensor L M 1) (i j : Fin L) :
    copelandScore R i ≤ copelandScore R j ↔ meanAccuracy R i ≤ meanAccuracy R j := by
  rw [← not_lt, ← not_lt, copelandScore_n1_lt_iff]

/-! ### Paired-comparison, Rasch, spectral, and HodgeRank identities -/

theorem bradleyTerryLogLik_eq_sum_ne {L M N : ℕ} (R : ResponseTensor L M N)
    {π : Fin L → ℝ} (hπ : ∀ i, 0 < π i) :
    ProbabilityTheory.bradleyTerryLogLik (winCountReal R) π =
      ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
        winCountReal R i j * (Real.log (π i) - Real.log (π i + π j)) := by
  rw [ProbabilityTheory.bradleyTerryLogLik_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    show winCountReal R i i * Real.log (π i / (π i + π i)) = 0 by
      rw [winCountReal_apply, winCount_self, Nat.cast_zero, zero_mul], zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.log_div (hπ i).ne' (add_pos (hπ i) (hπ j)).ne']

theorem davidsonProbs_sum_eq_one {ι : Type*} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {ν : ℝ} (hν : 0 ≤ ν) (i j : ι) :
    davidsonWinProb π ν i j + davidsonWinProb π ν j i + davidsonTieProb π ν i j = 1 := by
  simp only [davidsonWinProb_apply, davidsonTieProb_apply]
  have hden : 0 < π i + π j + ν * Real.sqrt (π i * π j) := by
    have := mul_nonneg hν (Real.sqrt_nonneg (π i * π j)); linarith [hπ i, hπ j]
  rw [show π j + π i + ν * Real.sqrt (π j * π i) =
      π i + π j + ν * Real.sqrt (π i * π j) by rw [add_comm (π j), mul_comm (π j)],
    ← add_div, ← add_div, div_self hden.ne']

theorem raoKupperProbs_sum_eq_one {ι : Type*} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {κ : ℝ} (hκ : 1 ≤ κ) (i j : ι) :
    raoKupperWinProb π κ i j + raoKupperWinProb π κ j i + raoKupperTieProb π κ i j = 1 := by
  simp only [raoKupperWinProb_apply, raoKupperTieProb_apply]
  have hκpos : 0 < κ := by linarith
  have h1 : π i + κ * π j ≠ 0 := (add_pos (hπ i) (mul_pos hκpos (hπ j))).ne'
  have h2 : κ * π i + π j ≠ 0 := (add_pos (mul_pos hκpos (hπ i)) (hπ j)).ne'
  rw [add_comm (π j) (κ * π i), div_add_div _ _ h1 h2, div_add_div _ _ (mul_ne_zero h1 h2)
    (mul_ne_zero h1 h2), div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h1 h2))]
  ring

theorem raschProb_shift_invariant (θ b c : ℝ) :
    raschProb (θ + c) (b + c) = raschProb θ b := by simp [raschProb_apply]

theorem raschLogLik_shift_invariant {L M N : ℕ} (R : ResponseTensor L M N)
    (θ : Fin L → ℝ) (b : Fin M → ℝ) (c : ℝ) :
    raschLogLik R (fun l ↦ θ l + c) (fun m ↦ b m + c) = raschLogLik R θ b := by
  simp only [raschLogLik_apply, raschProb_shift_invariant]

private lemma rowStochEntry_nonneg {L : ℕ} (f : Fin L → Fin L → ℝ)
    (hf : ∀ a b, f a b ∈ Set.Icc (0 : ℝ) 1) (i j : Fin L) :
    0 ≤ (if i = j then 1 - ∑ k ∈ Finset.univ.erase i, f i k / ((L : ℝ) - 1)
      else f i j / ((L : ℝ) - 1)) := by
  split_ifs with hij
  · rw [sub_nonneg]; by_cases hL : L ≤ 1
    · have := Fin.subsingleton_iff_le_one.mpr hL
      have hem : Finset.univ.erase i = ∅ := by ext k; simp [Subsingleton.elim k i]
      simp [hem]
    · have hLm1 : (0 : ℝ) < (L : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < L))
      calc ∑ k ∈ Finset.univ.erase i, f i k / ((L : ℝ) - 1) ≤
            ∑ _k ∈ Finset.univ.erase i, 1 / ((L : ℝ) - 1) :=
          Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right (hf i k).2 hLm1.le
        _ = ((L - 1 : ℕ) : ℝ) * (1 / ((L : ℝ) - 1)) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one, mul_one_div, div_self hLm1.ne']
  · have hL2 : 2 ≤ L := by
      by_contra hle
      exact hij (@Subsingleton.elim _ (Fin.subsingleton_iff_le_one.mpr (by omega)) i j)
    exact div_nonneg (hf i j).1
      (sub_nonneg.mpr (show (1 : ℝ) ≤ L by exact_mod_cast (by omega : 1 ≤ L)))

private lemma rowStochEntry_rowSum {L : ℕ} (f : Fin L → Fin L → ℝ) (i : Fin L) :
    ∑ j : Fin L, (if i = j then 1 - ∑ k ∈ Finset.univ.erase i, f i k / ((L : ℝ) - 1)
      else f i j / ((L : ℝ) - 1)) = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj))]
  ring

theorem rankCentralityMatrix_nonneg {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    0 ≤ rankCentralityMatrix R i j := by
  rw [rankCentralityMatrix_apply]
  exact rowStochEntry_nonneg (fun a b ↦ tiedSplitWinProb R b a)
    (fun a b ↦ ⟨tiedSplitWinProb_nonneg R b a, tiedSplitWinProb_le_one R b a⟩) i j

theorem rankCentralityMatrix_rowSum {L M N : ℕ} (R : ResponseTensor L M N) (i : Fin L) :
    ∑ j : Fin L, rankCentralityMatrix R i j = 1 := by
  simp only [rankCentralityMatrix_apply]
  exact rowStochEntry_rowSum (fun a b ↦ tiedSplitWinProb R b a) i

theorem alphaRankFixation_mem_Icc (α : ℝ) (m : ℕ) (pᵣₛ : ℝ) :
    alphaRankFixation α m pᵣₛ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [alphaRankFixation_apply]; split_ifs with hu
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact ⟨one_div_nonneg.mpr (by linarith), div_le_one_of_le₀ hm1 (by linarith)⟩
  · have hm2 : 2 ≤ m := by
      by_contra hm; rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp at hu
    set u : ℝ := α * ((m : ℝ) / ((m : ℝ) - 1)) * (pᵣₛ - 1 / 2)
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · have : 1 < Real.exp (-u) := Real.one_lt_exp_iff.mpr (by linarith)
      have : Real.exp (-u) < Real.exp (-(m : ℝ) * u) := Real.exp_lt_exp.mpr (by nlinarith)
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
    · have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have : Real.exp (-(m : ℝ) * u) < Real.exp (-u) := Real.exp_lt_exp.mpr (by nlinarith)
      exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

theorem alphaRankMatrix_nonneg {L M N : ℕ} (R : ResponseTensor L M N) (α : ℝ) (m : ℕ)
    (s r : Fin L) : 0 ≤ alphaRankMatrix R α m s r := by
  rw [alphaRankMatrix_apply]
  exact rowStochEntry_nonneg (fun a b ↦ alphaRankFixation α m (tiedSplitWinProb R b a))
    (fun a b ↦ alphaRankFixation_mem_Icc α m (tiedSplitWinProb R b a)) s r

theorem alphaRankMatrix_rowSum {L M N : ℕ} (R : ResponseTensor L M N) (α : ℝ) (m : ℕ)
    (s : Fin L) : ∑ r : Fin L, alphaRankMatrix R α m s r = 1 := by
  simp only [alphaRankMatrix_apply]
  exact rowStochEntry_rowSum (fun a b ↦ alphaRankFixation α m (tiedSplitWinProb R b a)) s

theorem serialRankSimilarity_isSymm {L M N : ℕ} (R : ResponseTensor L M N) :
    (serialRankSimilarity R).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, serialRankSimilarity_apply]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem serialRankLaplacian_mulVec_one {L M N : ℕ} (R : ResponseTensor L M N) :
    serialRankLaplacian R *ᵥ (1 : Fin L → ℝ) = 0 := by
  ext i; rw [serialRankLaplacian_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]; simp

theorem hodgeObjective_nonneg {L M N : ℕ} (R : ResponseTensor L M N)
    {w : Fin L → Fin L → ℝ} (hw : ∀ i j, i < j → 0 ≤ w i j) (s : Fin L → ℝ) :
    0 ≤ hodgeObjective R w s := by
  rw [hodgeObjective_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
    mul_nonneg (hw i j (Finset.mem_filter.mp hj).2) (sq_nonneg _)

theorem hodgeObjective_add_const {L M N : ℕ} (R : ResponseTensor L M N)
    (w : Fin L → Fin L → ℝ) (s : Fin L → ℝ) (c : ℝ) :
    hodgeObjective R w (fun i ↦ s i + c) = hodgeObjective R w s := by
  simp only [hodgeObjective_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring_nf

/-! ### Equivalence of count-based and sign-sum Kendall's $\tau_b$ -/

private lemma tri_partition_univ {ι : Type*} [Fintype ι] [LinearOrder ι] :
    Disjoint (Finset.univ.filter fun p : ι × ι ↦ p.1 < p.2)
        (Finset.univ.filter fun p : ι × ι ↦ p.2 < p.1) ∧
      Disjoint ((Finset.univ.filter fun p : ι × ι ↦ p.1 < p.2) ∪
          (Finset.univ.filter fun p : ι × ι ↦ p.2 < p.1))
        (Finset.univ.filter fun p : ι × ι ↦ p.1 = p.2) ∧
      (Finset.univ.filter fun p : ι × ι ↦ p.1 < p.2) ∪
          (Finset.univ.filter fun p : ι × ι ↦ p.2 < p.1) ∪
          (Finset.univ.filter fun p : ι × ι ↦ p.1 = p.2) = Finset.univ := by
  refine ⟨Finset.disjoint_left.mpr fun p h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2,
    Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_, by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto⟩
  rcases Finset.mem_union.mp h1 with h | h
  · exact ne_of_lt (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h2).2
  · exact ne_of_gt (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h2).2

private lemma card_filter_lt_eq {ι : Type*} [Fintype ι] [LinearOrder ι] :
    (Finset.univ.filter fun p : ι × ι ↦ p.1 < p.2).card =
      Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  obtain ⟨hd1, hd2, hu⟩ := tri_partition_univ (ι := ι)
  have hgt : (Finset.univ.filter fun p : ι × ι ↦ p.2 < p.1).card =
      (Finset.univ.filter fun p : ι × ι ↦ p.1 < p.2).card :=
    Finset.card_bij (fun p _ ↦ p.swap) (fun _ hp ↦ by simpa using hp)
      (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
      (fun p hp ↦ ⟨p.swap, by simpa using hp, Prod.swap_swap p⟩)
  have heq : (Finset.univ.filter fun p : ι × ι ↦ p.1 = p.2).card = Fintype.card ι :=
    Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ hp₁ _ hp₂ h ↦
        Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
      (fun i _ ↦ ⟨(i, i), by simp, rfl⟩)
  have hcard := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hgt, heq,
    Finset.card_univ, Fintype.card_prod] at hcard
  refine Nat.eq_div_of_mul_eq_right (by norm_num) ?_
  rw [Nat.mul_sub_left_distrib, mul_one]; omega

private lemma sum_prod_eq_two_mul_sum_lt {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : ι × ι → ℝ) (hsymm : ∀ i j, f (j, i) = f (i, j)) (hdiag : ∀ i, f (i, i) = 0) :
    ∑ i : ι, ∑ j : ι, f (i, j) =
      2 * ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2), f p := by
  obtain ⟨hd1, hd2, hu⟩ := tri_partition_univ (ι := ι)
  rw [← Fintype.sum_prod_type']; conv_lhs => rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1]
  have hsum_eq : ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 = p.2), f p = 0 :=
    Finset.sum_eq_zero fun ⟨a, b⟩ hp ↦
      (show a = b from (Finset.mem_filter.mp hp).2) ▸ hdiag a
  have hsum_gt : ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.2 < p.1), f p =
      ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2), f p :=
    Finset.sum_bij (fun p _ ↦ p.swap) (fun _ hp ↦ by simpa using hp)
      (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
      (fun p hp ↦ ⟨p.swap, by simpa using hp, Prod.swap_swap p⟩) (fun p _ ↦ (hsymm p.1 p.2).symm)
  rw [hsum_eq, add_zero, hsum_gt, two_mul]

private lemma sign_mul_sign_eq_ite (a b : ℝ) :
    Real.sign a * Real.sign b =
      (if 0 < a * b then (1 : ℝ) else 0) - (if a * b < 0 then (1 : ℝ) else 0) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, *] <;> split_ifs <;> nlinarith

private lemma sign_sub_sq_eq_ite {a b : ℝ} :
    (Real.sign (a - b)) ^ 2 = 1 - (if a = b then (1 : ℝ) else 0) := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [Real.sign_of_neg (sub_neg.mpr h), h.ne]
  · simp
  · simp [Real.sign_of_pos (sub_pos.mpr h), h.ne.symm]

private lemma kendallPairNonTies_eq_two_mul {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι → ℝ) :
    ProbabilityTheory.kendallPairNonTies x =
      2 * (((Fintype.card ι * (Fintype.card ι - 1) / 2 : ℕ) : ℝ) -
        ((Finset.univ.filter fun p : ι × ι ↦ p.1 < p.2 ∧ x p.1 = x p.2).card : ℝ)) := by
  rw [ProbabilityTheory.kendallPairNonTies_def, sum_prod_eq_two_mul_sum_lt
    (fun p : ι × ι ↦ (Real.sign (x p.1 - x p.2)) ^ 2)
    (fun i j ↦ by dsimp only; rw [show x j - x i = -(x i - x j) by ring, Real.sign_neg, neg_sq])
    (fun i ↦ by simp)]
  congr 1; simp_rw [sign_sub_sq_eq_ite, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, card_filter_lt_eq]
  congr 1; rw [Finset.sum_boole, Finset.filter_filter]

theorem kendallTauBCounts_eq_kendallTauB {ι : Type*} [Fintype ι] [LinearOrder ι]
    (x y : ι → ℝ) : kendallTauBCounts x y = ProbabilityTheory.kendallTauB x y := by
  have hnum : ProbabilityTheory.kendallConcordanceDiff x y =
      2 * ((concordantPairs x y : ℝ) - (discordantPairs x y : ℝ)) := by
    rw [ProbabilityTheory.kendallConcordanceDiff_def, sum_prod_eq_two_mul_sum_lt
      (fun p : ι × ι ↦ Real.sign (x p.1 - x p.2) * Real.sign (y p.1 - y p.2))
      (fun i j ↦ by
        dsimp only; rw [show x j - x i = -(x i - x j) by ring,
          show y j - y i = -(y i - y j) by ring, Real.sign_neg, Real.sign_neg, neg_mul_neg])
      (fun i ↦ by simp)]
    congr 1; simp_rw [sign_mul_sign_eq_ite, Finset.sum_sub_distrib, Finset.sum_boole,
      Finset.filter_filter]; rw [concordantPairs_apply, discordantPairs_apply]
  rw [ProbabilityTheory.kendallTauB_def, kendallTauBCounts_apply, hnum,
    kendallPairNonTies_eq_two_mul x, kendallPairNonTies_eq_two_mul y,
    ← tiedPairsLeft_apply, ← tiedPairsRight_apply]
  set A : ℝ := ((Fintype.card ι * (Fintype.card ι - 1) / 2 : ℕ) : ℝ) - (tiedPairsLeft x : ℝ)
  set B : ℝ := ((Fintype.card ι * (Fintype.card ι - 1) / 2 : ℕ) : ℝ) - (tiedPairsRight y : ℝ)
  rw [show 2 * A * (2 * B) = 2 ^ 2 * (A * B) by ring, Real.sqrt_mul (sq_nonneg 2),
    Real.sqrt_sq (by norm_num), mul_div_mul_left _ _ (by norm_num)]

end Papers.arxiv_2603_10960
