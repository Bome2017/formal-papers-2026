module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.QueryLowerBound
public import Papers.arxiv_2608_00741.SamplingLowerBound
public import Papers.arxiv_2608_00741.SamplingUpperBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module records unconditional, non-degenerate finite witnesses showing that the hypotheses of
every headline theorem in `Papers.arxiv_2608_00741` are jointly satisfiable on intended-domain
objects (`m = 2`, `n = 1` or `n = 4`, `γ = 1/4`, `ε = 1/20`, non-trivial finite garbage registers,
and explicit quantum query/sampling testers obtained from Theorems 3.2 and 4.2).
-/

public section

namespace Papers.arxiv_2608_00741

open Cslib.Quantum Cslib.Probability.PMF

/-- Non-degenerate joint witness for **Theorem 3.2** and **Theorem 3.4**: on `m = 2`, `n = 1`,
`γ = 1/4`, `ε = 1/20`, `G = Fin 2`, there exists a valid quantum query-access tester `(C, acc)`
whose query count satisfies both the upper bound of Theorem 3.2 and the lower bound
`√(1 - γ) / (6 √2 ε) ≤ C.queries` of Theorem 3.4. -/
theorem witness_query_tester_bounds :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit (Fin 2 × Fin 2 × Fin 2) W)
      (acc : Finset ((Fin 2 × Fin 2 × Fin 2) × OracleMode × W)),
      IsQuantumQueryTester (1 / 4 : ℝ) (1 / 20 : ℝ) (0 : Fin 2) C acc ∧
      Real.sqrt (1 - (1 / 4 : ℝ)) / (6 * Real.sqrt 2 * (1 / 20 : ℝ)) ≤ (C.queries : ℝ) ∧
      (C.queries : ℝ) ≤
        3000000000000000000000 * (Real.log (1 / (1 / 20 : ℝ)) + 1) ^ 3 / (1 / 20 : ℝ) := by
  obtain ⟨W, hF, hD, C, acc, hq_ub, htest⟩ :=
    query_access_upper_bound (m := 2) (n := 1) (G := Fin 2) (by omega) (0 : Fin 2)
      (γ := 1 / 4) (ε := 1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let _ : Fintype W := hF
  have hq_lb := query_access_lower_bound (m := 2) (n := 1) (by omega) (by omega)
    (γ := 1 / 4) (ε := 1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    C acc htest
  exact ⟨W, hF, hD, C, acc, htest, hq_lb, hq_ub⟩

/-- Non-degenerate joint witness for **Theorem 4.2** and **Theorem 4.4**: on `m = 2`, `n = 1`,
`γ = 1/4`, `ε = 1/20`, `G = Fin 6` (`2^2 + (1 + 1) = 6 ≤ |G|`), there exists a valid quantum
sampling-access tester `(C, acc)` whose query count satisfies both the upper bound of Theorem 4.2
and the lower bound of Theorem 4.4. -/
theorem witness_sampling_tester_bounds :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit (Fin 2 × Fin 2 × Fin 6) W)
      (acc : Finset ((Fin 2 × Fin 2 × Fin 6) × OracleMode × W)),
      IsQuantumSamplingTester (1 / 4 : ℝ) (1 / 20 : ℝ) (0 : Fin 2) (0 : Fin 6) C acc ∧
      (1 / 1200 : ℝ) *
        ((2 : ℝ) ^ (1 / 3 : ℝ) + (1 - (1 / 4 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ) / (1 / 20 : ℝ)) ≤
        (C.queries : ℝ) ∧
      (C.queries : ℝ) ≤
        12000000000000000000000 * Real.sqrt (2 : ℝ) *
          (Real.log (1 / (1 / 20 : ℝ)) + 1) ^ 3 / (1 / 20 : ℝ) := by
  obtain ⟨W, hF, hD, C, acc, hq_ub, htest⟩ :=
    sampling_access_upper_bound (m := 2) (n := 1) (G := Fin 6) (by omega) (0 : Fin 2) (0 : Fin 6)
      (γ := 1 / 4) (ε := 1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let _ : Fintype W := hF
  have hq_lb := sampling_access_lower_bound (m := 2) (n := 1) (G := Fin 6) (by omega) (by omega)
    (by simp) (γ := 1 / 4) (ε := 1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (0 : Fin 2) (0 : Fin 6) C acc htest
  exact ⟨W, hF, hD, C, acc, htest, hq_lb, hq_ub⟩

/-- Non-degenerate joint witness for **Theorem 3.1 (`l1QFME`)** and **Lemma 4.1**: on `m = 2`,
`n = 2`, `G = Fin 3`, `β = 1/4`, `δ = 1/4`, valid query/sampling oracles exist on a concrete
non-constant collection `𝒟 = ![PMF.pure 0, PMF.pure (Fin.last 2)]`. -/
theorem witness_oracles_and_similar_means :
    let 𝒟_sim : Fin 2 → PMF (Fin 3) :=
      ![convexCombPMF (PMF.pure 0) (PMF.pure (Fin.last 2)) (1 / 2) (by norm_num) (by norm_num),
        convexCombPMF (PMF.pure 0) (PMF.pure (Fin.last 2)) (3 / 4) (by norm_num) (by norm_num)]
    let 𝒟_far : Fin 2 → PMF (Fin 3) := ![PMF.pure 0, PMF.pure (Fin.last 2)]
    HasSimilarMeans (1 / 4 : ℝ) 𝒟_sim ∧
    IsFarFromSimilarMeans (1 / 4 : ℝ) (1 / 4 : ℝ) 𝒟_far ∧
    (∃ O_A, IsQuantumQueryAccess 𝒟_sim (0 : Fin 3) O_A) ∧
    (∃ O_B, IsQuantumSamplingAccess 𝒟_far (0 : Fin 2) (0 : Fin 3) O_B) := by
  intro 𝒟_sim 𝒟_far
  have hsim : HasSimilarMeans (1 / 4 : ℝ) 𝒟_sim := by
    refine hasSimilarMeans_iff.mpr ⟨1, 3 / 2, by norm_num, by norm_num, fun i ↦ ?_⟩
    fin_cases i
    · simp only [𝒟_sim, Fin.zero_eta, Matrix.cons_val_zero, distMean_convexCombPMF, distMean_pure,
        Fin.val_zero, Fin.val_last, Nat.cast_zero, Nat.cast_ofNat, Set.mem_Icc]
      constructor <;> norm_num
    · simp only [𝒟_sim, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        distMean_convexCombPMF, distMean_pure, Fin.val_zero, Fin.val_last, Nat.cast_zero,
        Nat.cast_ofNat, Set.mem_Icc]
      constructor <;> norm_num
  have hfar : IsFarFromSimilarMeans (1 / 4 : ℝ) (1 / 4 : ℝ) 𝒟_far := by
    refine isFarFromSimilarMeans_iff.mpr fun 𝒟' hsim' ↦ ?_
    rcases hasSimilarMeans_iff.mp hsim' with ⟨a, b, _, hlen, hmem⟩
    have h0 : distMean (𝒟' 0) ≤ 2 * (1 - (𝒟' 0 0).toReal) := by
      rw [distMean_eq, Fin.sum_univ_three]
      have htot := Cslib.Probability.PMF.sum_toReal (𝒟' 0)
      rw [Fin.sum_univ_three] at htot
      have h1 : 0 ≤ (𝒟' 0 1).toReal := ENNReal.toReal_nonneg
      have h2 : 0 ≤ (𝒟' 0 2).toReal := ENNReal.toReal_nonneg
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, zero_mul, one_mul, zero_add] at htot ⊢
      linarith
    have h2 : 2 - distMean (𝒟' 1) ≤ 2 * (1 - (𝒟' 1 2).toReal) := by
      rw [distMean_eq, Fin.sum_univ_three]
      have htot := Cslib.Probability.PMF.sum_toReal (𝒟' 1)
      rw [Fin.sum_univ_three] at htot
      have h0' : 0 ≤ (𝒟' 1 0).toReal := ENNReal.toReal_nonneg
      have h1' : 0 ≤ (𝒟' 1 1).toReal := ENNReal.toReal_nonneg
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, zero_mul, one_mul, zero_add] at htot ⊢
      linarith
    have hl0 : 2 * (1 - (𝒟' 0 0).toReal) ≤ l1Dist (𝒟_far 0) (𝒟' 0) := by
      rw [l1Dist_eq, Fin.sum_univ_three]
      have htot := Cslib.Probability.PMF.sum_toReal (𝒟' 0)
      rw [Fin.sum_univ_three] at htot
      have hle : (𝒟' 0 0).toReal ≤ 1 := by
        linarith [ENNReal.toReal_nonneg (a := 𝒟' 0 1), ENNReal.toReal_nonneg (a := 𝒟' 0 2)]
      simp only [𝒟_far, Matrix.cons_val_zero, PMF.pure_apply, ite_true,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false,
        ENNReal.toReal_one, ENNReal.toReal_zero, zero_sub, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg ENNReal.toReal_nonneg]
      linarith
    have hl1 : 2 * (1 - (𝒟' 1 2).toReal) ≤ l1Dist (𝒟_far 1) (𝒟' 1) := by
      rw [l1Dist_eq, Fin.sum_univ_three]
      have htot := Cslib.Probability.PMF.sum_toReal (𝒟' 1)
      rw [Fin.sum_univ_three] at htot
      have hle : (𝒟' 1 2).toReal ≤ 1 := by
        linarith [ENNReal.toReal_nonneg (a := 𝒟' 1 0), ENNReal.toReal_nonneg (a := 𝒟' 1 1)]
      simp only [𝒟_far, Matrix.cons_val_one, Matrix.cons_val_zero, PMF.pure_apply,
        show Fin.last 2 = (2 : Fin 3) by rfl, ite_true, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ite_false, ENNReal.toReal_one,
        ENNReal.toReal_zero, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle),
        abs_of_nonneg ENNReal.toReal_nonneg]
      linarith
    rw [Fin.sum_univ_two]
    have hm0 := (hmem 0).1
    have hm1 := (hmem 1).2
    norm_num at hlen ⊢
    linarith
  exact ⟨hsim, hfar, exists_quantumQueryAccess 𝒟_sim, exists_quantumSamplingAccess 𝒟_far⟩

end Papers.arxiv_2608_00741
