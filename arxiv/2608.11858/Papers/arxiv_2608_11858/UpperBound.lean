module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Tight Scale-Locality
   Bound for Partial Detection in Non-Adaptive Group Testing", arXiv:2608.11858,
   https://arxiv.org/abs/2608.11858. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11858.Defs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_11858.LowerBound
import Papers.arxiv_2608_11858.UpperBoundComponents

/-!
# Matching Upper Bounds, Sharp Repairs, and Tight Complexity Corollaries

Combines the non-adaptive defective-count estimator, dyadic known-scale random isolators, and
COMP detector from `Papers.arxiv_2608_11858.UpperBoundComponents` in parallel to prove:

- `theorem_upper2_of_two_mul_le`: sharp repair of `Theorem 6` on the domain `|I| ≥ 2 * ℓ`,
  matching the paper's exact test count
  `O((ℓ + log₂(1 / δ)) * (log₂(n / ℓ))^2 + log₂(1 / δ) * log₂ n)` for all `1 ≤ ℓ ≤ n / 16`
  and `0 < δ < 1`.
- `theorem_upper_of_two_mul_le`: sharp repair of `Theorem 2` on `|I| ≥ 2 * ℓ` with constant
  success probability `2 / 3` and
  `O(ℓ * (log₂(n / ℓ))^2)` tests.
- `Papers.arxiv_2608_11858.corollary_tight_of_two_mul_le`: tight `Θ(ℓ * (log₂(n / ℓ))^2)`
  characterization on `|I| ≥ 2 * ℓ` combining `theorem_main_strong` and
  `theorem_upper_of_two_mul_le`.
- `Papers.arxiv_2608_11858.theorem_upper2_with_comp` and
  `Papers.arxiv_2608_11858.theorem_upper_with_ell_log_n`: full-domain (`|I| ≥ ℓ`) upper bounds
  including the necessary exact-recovery term `ℓ * log₂(n / δ)` (resp. `ℓ * log₂ n`).
- `Papers.arxiv_2608_11858.corollary_tight_poly_sparse`: literal Part 2 of `Corollary 3` —
  for every fixed `c < 1` and all `1 ≤ ℓ ≤ n / 16` with `ℓ ≤ n ^ c`, the randomized non-adaptive
  test complexity on the full domain `|I| ≥ ℓ` with success probability `2 / 3` is
  `Θ_c(ℓ * (log₂ n)^2)`.
- `Papers.arxiv_2608_11858.nonvacuity_intended_domain`: concrete non-degenerate joint-hypothesis
  witness on `n = 32, ℓ = 2`.
-/

public section

noncomputable section

universe u

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_11858

/-! ### Parallel composition of an estimator with an indexed family of non-adaptive algorithms -/

/-- Parallel non-adaptive composition of a selector stage (`estDist`, `estTests`, `estSelect`)
with an independent family of sub-algorithms `subAlg : ∀ i : ι, ...`. -/
private def combineEstimatorWithFamily {n qEst : ℕ} {SeedEst ι : Type*}
    [Fintype ι]
    (estDist : PMF SeedEst) (estTests : SeedEst → Fin qEst → Finset (Fin n))
    (estSelect : (Fin qEst → Bool) → ι)
    (qSub : ι → ℕ) (SeedSub : ι → Type*) [∀ i, Finite (SeedSub i)]
    (subAlg : ∀ i : ι, RandomizedNonAdaptiveAlgorithm n (qSub i) (SeedSub i)) :
    RandomizedNonAdaptiveAlgorithm n
      (Fintype.card (Fin qEst ⊕ Σ i : ι, Fin (qSub i)))
      (SeedEst × ∀ i : ι, SeedSub i) where
  seedDist := estDist.bind fun sE ↦ (pi fun i ↦ (subAlg i).seedDist).map (sE, ·)
  tests s idx :=
    match (Fintype.equivFin (Fin qEst ⊕ Σ i : ι, Fin (qSub i))).symm idx with
    | Sum.inl j => estTests s.1 j
    | Sum.inr ⟨i, j⟩ => (subAlg i).tests (s.2 i) j
  output s y :=
    let e := Fintype.equivFin (Fin qEst ⊕ Σ i : ι, Fin (qSub i))
    let i := estSelect fun j ↦ y (e (Sum.inl j))
    (subAlg i).output (s.2 i) fun j ↦ y (e (Sum.inr ⟨i, j⟩))

/-- Total test count of `combineEstimatorWithFamily` equals `qEst + ∑ i, qSub i`. -/
private theorem card_combined_tests (qEst : ℕ) {ι : Type*} [Fintype ι] (qSub : ι → ℕ) :
    Fintype.card (Fin qEst ⊕ Σ i : ι, Fin (qSub i)) = qEst + ∑ i : ι, qSub i := by
  simp [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]

/-- Product success-probability lower bound for `combineEstimatorWithFamily`: if the estimator
selects a `good` index with probability `≥ pEst` and every `good` sub-algorithm succeeds with
probability `≥ pSub`, then the combined algorithm succeeds with probability `≥ pEst * pSub`. -/
private theorem combineEstimatorWithFamily_successProb_ge {n qEst ℓ : ℕ} {SeedEst ι : Type*}
    [Finite SeedEst] [Fintype ι]
    (estDist : PMF SeedEst) (estTests : SeedEst → Fin qEst → Finset (Fin n))
    (estSelect : (Fin qEst → Bool) → ι)
    (qSub : ι → ℕ) (SeedSub : ι → Type*) [∀ i, Finite (SeedSub i)]
    (subAlg : ∀ i : ι, RandomizedNonAdaptiveAlgorithm n (qSub i) (SeedSub i))
    (I : Finset (Fin n)) (good : ι → Prop) {pEst pSub : ℝ} (hpSub : 0 ≤ pSub)
    (hEst : pEst ≤ (estDist.toOuterMeasure
      {sE | good (estSelect fun j ↦ testResult I (estTests sE j))}).toReal)
    (hSub : ∀ i : ι, good i → pSub ≤ (subAlg i).successProb ℓ I) :
    pEst * pSub ≤
      (combineEstimatorWithFamily estDist estTests estSelect qSub SeedSub subAlg).successProb
        ℓ I := by
  classical
  let : Fintype SeedEst := Fintype.ofFinite SeedEst
  let : ∀ i, Fintype (SeedSub i) := fun i ↦ Fintype.ofFinite (SeedSub i)
  let alg := combineEstimatorWithFamily estDist estTests estSelect qSub SeedSub subAlg
  let e := Fintype.equivFin (Fin qEst ⊕ Σ i : ι, Fin (qSub i))
  let sel : SeedEst → ι := fun sE ↦ estSelect fun j ↦ testResult I (estTests sE j)
  have hsuc_iff : ∀ (sE : SeedEst) (sSub : ∀ i, SeedSub i),
      alg.succeeds ℓ I (sE, sSub) ↔ (subAlg (sel sE)).succeeds ℓ I (sSub (sel sE)) := by
    intro sE sSub
    rw [alg.succeeds_iff, (subAlg (sel sE)).succeeds_iff]
    have hans_est : (fun j : Fin qEst ↦ alg.answerVector I (sE, sSub) (e (Sum.inl j))) =
        fun j ↦ testResult I (estTests sE j) := by
      funext j
      rw [alg.answerVector_apply]
      change testResult I
        (match e.symm (e (Sum.inl j)) with
         | Sum.inl j' => estTests sE j'
         | Sum.inr ⟨i, j'⟩ => (subAlg i).tests (sSub i) j') = _
      rw [e.symm_apply_apply]
    have hans_sub : ∀ i : ι,
        (fun j : Fin (qSub i) ↦ alg.answerVector I (sE, sSub) (e (Sum.inr ⟨i, j⟩))) =
          (subAlg i).answerVector I (sSub i) := by
      intro i
      funext j
      rw [alg.answerVector_apply, (subAlg i).answerVector_apply]
      change testResult I
        (match e.symm (e (Sum.inr ⟨i, j⟩)) with
         | Sum.inl j' => estTests sE j'
         | Sum.inr ⟨i', j'⟩ => (subAlg i').tests (sSub i') j') = _
      rw [e.symm_apply_apply]
    have hout : alg.output (sE, sSub) (alg.answerVector I (sE, sSub)) =
        (subAlg (sel sE)).output (sSub (sel sE))
          ((subAlg (sel sE)).answerVector I (sSub (sel sE))) := by
      have hdep : ∀ idx : ι, idx = sel sE →
          (subAlg idx).output (sSub idx)
            (fun j ↦ alg.answerVector I (sE, sSub) (e (Sum.inr ⟨idx, j⟩))) =
          (subAlg (sel sE)).output (sSub (sel sE))
            ((subAlg (sel sE)).answerVector I (sSub (sel sE))) := by
        rintro idx rfl
        rw [hans_sub (sel sE)]
      exact hdep _ (congrArg estSelect hans_est)
    rw [hout]
  rw [alg.successProb_eq_toOuterMeasure, toOuterMeasure_toReal_eq_sum_ite, Fintype.sum_prod_type]
  have hpair : ∀ sE sSub,
      (alg.seedDist (sE, sSub)).toReal =
        (estDist sE).toReal * (pi (fun i ↦ (subAlg i).seedDist) sSub).toReal := by
    intro sE sSub
    dsimp only [alg, combineEstimatorWithFamily]
    simp only [PMF.map, Function.comp_def]
    rw [bind_pair_apply estDist (fun _ ↦ pi fun i ↦ (subAlg i).seedDist) sE sSub,
      ENNReal.toReal_mul]
  have hinner : ∀ sE : SeedEst,
      (∑ sSub : ∀ i, SeedSub i, (alg.seedDist (sE, sSub)).toReal *
          if (sE, sSub) ∈ {s | alg.succeeds ℓ I s} then (1 : ℝ) else 0) =
        (estDist sE).toReal * (subAlg (sel sE)).successProb ℓ I := by
    intro sE
    simp_rw [hpair, mul_assoc, ← Finset.mul_sum]
    congr 1
    have hrew :
        (∑ sSub : ∀ i, SeedSub i, (pi (fun i ↦ (subAlg i).seedDist) sSub).toReal *
            if (sE, sSub) ∈ {s | alg.succeeds ℓ I s} then (1 : ℝ) else 0) =
          ∑ sSub : ∀ i, SeedSub i, (pi (fun i ↦ (subAlg i).seedDist) sSub).toReal *
            (fun a : SeedSub (sel sE) ↦
              if (subAlg (sel sE)).succeeds ℓ I a then (1 : ℝ) else 0) (sSub (sel sE)) := by
      refine Finset.sum_congr rfl fun sSub _ ↦ ?_
      simp only [Set.mem_ofPred_eq, hsuc_iff sE sSub]
    rw [hrew, sum_pi_mul_eval (fun i ↦ (subAlg i).seedDist) (sel sE)
        (fun a ↦ if (subAlg (sel sE)).succeeds ℓ I a then (1 : ℝ) else 0),
      (subAlg (sel sE)).successProb_eq_toOuterMeasure, toOuterMeasure_toReal_eq_sum_ite]
    rfl
  simp_rw [hinner]
  calc pEst * pSub
      ≤ (estDist.toOuterMeasure {sE | good (sel sE)}).toReal * pSub :=
        mul_le_mul_of_nonneg_right hEst hpSub
    _ = ∑ sE : SeedEst, (estDist sE).toReal * if good (sel sE) then pSub else 0 := by
        rw [toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
        refine Finset.sum_congr rfl fun sE _ ↦ ?_
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> ring
    _ ≤ ∑ sE : SeedEst, (estDist sE).toReal * (subAlg (sel sE)).successProb ℓ I := by
        refine Finset.sum_le_sum fun sE _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with hg
        · exact hSub (sel sE) hg
        · exact (subAlg (sel sE)).successProb_nonneg ℓ I

/-! ### Elementary analytic & scale-selection helpers -/

/-- For `16 ≤ x`, `4 ≤ log₂ x`. -/
private theorem four_le_logb_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) :
    (4 : ℝ) ≤ Real.logb 2 x := by
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hx
  have h16eq : Real.logb 2 (16 : ℝ) = 4 := by
    have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  linarith

/-- For `1 ≤ ℓ` and `16 * ℓ ≤ n`, `4 ≤ log₂(n / ℓ)`. -/
private theorem four_le_logb_div {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : 16 * ℓ ≤ n) :
    (4 : ℝ) ≤ Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  refine four_le_logb_of_sixteen_le ?_
  rw [le_div_iff₀ hℓ_pos]
  exact_mod_cast hn

/-- For `1 ≤ ℓ` and `ℓ ≤ n`, `⌊log₂(n / ℓ)⌋ ≤ log₂(n / ℓ)`. -/
private theorem nat_log_div_le_logb_div {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : ℓ ≤ n) :
    (Nat.log 2 (n / ℓ) : ℝ) ≤ Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hpow : (2 : ℝ) ^ Nat.log 2 (n / ℓ) ≤ (n : ℝ) / (ℓ : ℝ) := by
    have hnat : 2 ^ Nat.log 2 (n / ℓ) ≤ n / ℓ :=
      Nat.pow_log_le_self 2 (Nat.div_pos hn hℓ).ne'
    have hmul : 2 ^ Nat.log 2 (n / ℓ) * ℓ ≤ n :=
      (Nat.mul_le_mul_right ℓ hnat).trans (Nat.div_mul_le_self n ℓ)
    rw [le_div_iff₀ hℓ_pos]
    exact_mod_cast hmul
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h

/-- For `1 ≤ ℓ` and `16 * ℓ ≤ n`, `log₂ n ≤ ℓ * (log₂(n / ℓ)) ^ 2`. -/
private theorem logb_le_mul_sq_logb_div {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : 16 * ℓ ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := by
  have hn0 : 0 < n := by omega
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_div : (4 : ℝ) ≤ Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) := four_le_logb_div hℓ hn
  have hlog_ℓ : Real.logb 2 (ℓ : ℝ) ≤ (ℓ : ℝ) := by
    have hpow : (ℓ : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      exact_mod_cast (Nat.lt_two_pow_self (n := ℓ)).le
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hℓ_pos hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  have hsplit : Real.logb 2 (n : ℝ) = Real.logb 2 (ℓ : ℝ) + Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) := by
    rw [Real.logb_div hn_pos.ne' hℓ_pos.ne']; ring
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hsq : Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) + 1 ≤ (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := by
    nlinarith
  rw [hsplit]
  nlinarith

/-- For `x > 0`, `2 ^ (-Nat.ceil (log₂ x)) ≤ 1 / x`. -/
private theorem inv_two_pow_ceil_logb_le {x : ℝ} (hx : 0 < x) :
    ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 x)) ≤ 1 / x := by
  have hle : Real.logb 2 x ≤ (Nat.ceil (Real.logb 2 x) : ℝ) := Nat.le_ceil _
  have hpow : x ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 x)) := by
    calc x = (2 : ℝ) ^ (Real.logb 2 x) := (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
      _ ≤ (2 : ℝ) ^ ((Nat.ceil (Real.logb 2 x) : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = (2 : ℝ) ^ (Nat.ceil (Real.logb 2 x)) := Real.rpow_natCast 2 _
  rw [inv_pow, one_div]
  exact inv_anti₀ hx hpow

/-- Mapping an estimator output `khat` with `⌊log₂ d⌋ - 1 ≤ khat ≤ ⌊log₂ d⌋ + 1` to a dyadic
scale index `i ∈ Fin (M + 1)` where `M = Nat.log 2 (n / ℓ) + 1` and `D i = 2 ^ i * ℓ`. -/
private theorem dyadic_scale_selection {n ℓ d khat : ℕ} (hℓ : 1 ≤ ℓ) (hdn : d ≤ n)
    (h2ℓ : 2 * ℓ ≤ d) (hlo : Nat.log 2 d - 1 ≤ khat) (hhi : khat ≤ Nat.log 2 d + 1) :
    let M := Nat.log 2 (n / ℓ) + 1
    let i := min M (Nat.log 2 (2 ^ khat / ℓ))
    let D := 2 ^ i * ℓ
    D ≤ 4 * d ∧ d < 8 * D := by
  intro M i D
  have hd_pos : 1 ≤ d := by omega
  have hpow_le : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hpow_gt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have hDhat_le : 2 ^ khat ≤ 2 * d := by
    calc 2 ^ khat ≤ 2 ^ (Nat.log 2 d + 1) := Nat.pow_le_pow_right (by norm_num) hhi
      _ = 2 * 2 ^ Nat.log 2 d := by ring
      _ ≤ 2 * d := Nat.mul_le_mul_left 2 hpow_le
  have hd_lt_4Dhat : d < 4 * 2 ^ khat := by
    by_cases h0 : Nat.log 2 d = 0
    · rw [h0] at hpow_gt
      have : 1 ≤ 2 ^ khat := Nat.one_le_two_pow
      omega
    · have h1 : Nat.log 2 d + 1 ≤ khat + 2 := by omega
      calc d < 2 ^ (Nat.log 2 d + 1) := hpow_gt
        _ ≤ 2 ^ (khat + 2) := Nat.pow_le_pow_right (by norm_num) h1
        _ = 4 * 2 ^ khat := by ring
  by_cases hsmall : 2 ^ khat < ℓ
  · have hdiv0 : 2 ^ khat / ℓ = 0 := Nat.div_eq_of_lt hsmall
    have hi0 : i = 0 := by simp [i, hdiv0]
    have hD_eq : D = ℓ := by simp [D, hi0]
    rw [hD_eq]
    omega
  · have hℓ_le : ℓ ≤ 2 ^ khat := not_lt.mp hsmall
    have hq_pos : 1 ≤ 2 ^ khat / ℓ := Nat.div_pos hℓ_le hℓ
    have hq_lt_M : 2 ^ khat / ℓ < 2 ^ (M + 1) := by
      have h1 : n / ℓ < 2 ^ (Nat.log 2 (n / ℓ) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (n / ℓ)
      have hn_lt : n < ℓ * 2 ^ (Nat.log 2 (n / ℓ) + 1) := by
        calc n < ℓ * (n / ℓ + 1) := Nat.lt_mul_div_succ n hℓ
          _ ≤ ℓ * 2 ^ (Nat.log 2 (n / ℓ) + 1) := Nat.mul_le_mul_left ℓ h1
      have h2k_lt : 2 ^ khat < ℓ * 2 ^ (M + 1) := by
        have hMpow : 2 ^ (M + 1) = 2 * 2 ^ (Nat.log 2 (n / ℓ) + 1) := by
          dsimp only [M]; ring
        rw [hMpow]
        calc 2 ^ khat ≤ 2 * d := hDhat_le
          _ ≤ 2 * n := Nat.mul_le_mul_left 2 hdn
          _ < 2 * (ℓ * 2 ^ (Nat.log 2 (n / ℓ) + 1)) :=
            Nat.mul_lt_mul_of_pos_left hn_lt (by norm_num)
          _ = ℓ * (2 * 2 ^ (Nat.log 2 (n / ℓ) + 1)) := by ring
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hlog_le_M : Nat.log 2 (2 ^ khat / ℓ) ≤ M :=
      Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hq_lt_M)
    have hi_eq : i = Nat.log 2 (2 ^ khat / ℓ) := min_eq_right hlog_le_M
    have h2i_le : 2 ^ i ≤ 2 ^ khat / ℓ := hi_eq ▸ Nat.pow_log_le_self 2 (by omega)
    have h2i_gt : 2 ^ khat / ℓ < 2 ^ (i + 1) :=
      hi_eq ▸ Nat.lt_pow_succ_log_self (by norm_num) (2 ^ khat / ℓ)
    have hD_le_Dhat : D ≤ 2 ^ khat := by
      calc D = 2 ^ i * ℓ := rfl
        _ ≤ (2 ^ khat / ℓ) * ℓ := Nat.mul_le_mul_right ℓ h2i_le
        _ ≤ 2 ^ khat := Nat.div_mul_le_self _ _
    have hDhat_lt_2D : 2 ^ khat < 2 * D := by
      have h1 : 2 ^ khat < ℓ * (2 ^ khat / ℓ + 1) := Nat.lt_mul_div_succ (2 ^ khat) hℓ
      have h2 : ℓ * (2 ^ khat / ℓ + 1) ≤ ℓ * 2 ^ (i + 1) := Nat.mul_le_mul_left ℓ h2i_gt
      have h3 : ℓ * 2 ^ (i + 1) = 2 * D := by dsimp only [D]; ring
      omega
    omega

/-- Upper bound on `isolatorBitWidth n D` for `D ≥ ℓ` and `16 * ℓ ≤ n`:
`isolatorBitWidth n D ≤ 2 * log₂(n / ℓ)`. -/
private theorem isolatorBitWidth_le_two_logb {n ℓ D : ℕ} (hℓ : 1 ≤ ℓ) (hn : 16 * ℓ ≤ n)
    (hD : ℓ ≤ D) :
    (isolatorBitWidth n D : ℝ) ≤ 2 * Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) := by
  have hlog4 : (4 : ℝ) ≤ Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) := four_le_logb_div hℓ hn
  have hs_le : isolatorSampleSize n D ≤ n / ℓ := by
    rw [isolatorSampleSize_eq]
    refine max_le (Nat.div_pos (by omega) hℓ) ?_
    exact Nat.div_le_div_left (by omega) hℓ
  have hlog_le : Nat.log 2 (isolatorSampleSize n D) ≤ Nat.log 2 (n / ℓ) :=
    Nat.log_mono_right hs_le
  have hlog_real : (Nat.log 2 (n / ℓ) : ℝ) ≤ Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) :=
    nat_log_div_le_logb_div hℓ (by omega)
  rw [isolatorBitWidth_eq]
  push_cast
  have hlog_leR : (Nat.log 2 (isolatorSampleSize n D) : ℝ) ≤ (Nat.log 2 (n / ℓ) : ℝ) :=
    Nat.cast_le.mpr hlog_le
  linarith

/-! ### Sharp repairs of `thm:upper2` and `thm:upper` on `|I| ≥ 2 * ℓ` -/

/-- **Sharp repair of Theorem 6 (`thm:upper2`) on `|I| ≥ 2 * ℓ`**: there is an absolute constant
`C > 0` such that for all `1 ≤ ℓ ≤ n / 16` and `0 < δ < 1`, there exists a randomized non-adaptive
group testing algorithm succeeding with probability at least `1 - δ` on every defective set
`I ⊆ Fin n` with `|I| ≥ 2 * ℓ` using at most
`C * ((ℓ + log₂(1 / δ)) * (log₂(n / ℓ))^2 + log₂(1 / δ) * log₂ n)` tests. -/
theorem theorem_upper2_of_two_mul_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n ℓ : ℕ) (δ : ℝ), 1 ≤ ℓ → 16 * ℓ ≤ n → 0 < δ → δ < 1 →
        ∃ (q : ℕ) (Seed : Type) (alg : RandomizedNonAdaptiveAlgorithm n q Seed),
          (q : ℝ) ≤ C * (((ℓ : ℝ) + Real.logb 2 (1 / δ)) *
              (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 +
            Real.logb 2 (1 / δ) * Real.logb 2 (n : ℝ)) ∧
          alg.SucceedsWithProbFrom ℓ (2 * ℓ) (1 - δ) := by
  refine ⟨70000, by norm_num, ?_⟩
  intro n ℓ δ hℓ hn hδ0 hδ1
  have hn_pos : 0 < n := by omega
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ0 (by norm_num)
  have hδ'_le : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hlog_δ'_ge1 : (1 : ℝ) ≤ Real.logb 2 (1 / δ') := by
    have h2 : (2 : ℝ) ≤ 1 / δ' := by
      rw [le_div_iff₀ hδ'_pos]; linarith
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hlog_δ'_le : Real.logb 2 (1 / δ') ≤ Real.logb 2 (1 / δ) + 1 := by
    by_cases h : δ ≤ 1 / 2
    · have hmin : δ' = δ := min_eq_left h
      rw [hmin]; linarith
    · have hmin : δ' = 1 / 2 := min_eq_right (le_of_not_ge h)
      have hlog_nn : 0 ≤ Real.logb 2 (1 / δ) :=
        Real.logb_nonneg (by norm_num) (by rw [one_le_div hδ0]; exact hδ1.le)
      rw [hmin]
      have : Real.logb 2 (1 / (1 / 2 : ℝ)) = 1 := by
        norm_num [Real.logb_self_eq_one]
      linarith
  let K : ℕ := Nat.clog 2 n
  let r : ℕ := 8 * (Nat.ceil (Real.logb 2 (1 / δ')) + 4)
  let M : ℕ := Nat.log 2 (n / ℓ) + 1
  let D : Fin (M + 1) → ℕ := fun i ↦ 2 ^ i.1 * ℓ
  let R : ℕ := 1024 * (ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2)
  let sel : (Fin ((K + 1) * (2 * r)) → Bool) → Fin (M + 1) := fun y ↦
    let khat := (estimatorDecode K r y).1
    ⟨min M (Nat.log 2 (2 ^ khat / ℓ)), Nat.lt_succ_of_le (min_le_left _ _)⟩
  let qSub : Fin (M + 1) → ℕ := fun i ↦ R * (2 * isolatorBitWidth n (D i))
  let SeedSub : Fin (M + 1) → Type := fun i ↦ Fin R → Fin (isolatorSampleSize n (D i)) → Fin n
  let subAlg : ∀ i : Fin (M + 1), RandomizedNonAdaptiveAlgorithm n (qSub i) (SeedSub i) :=
    fun i ↦ isolatorAlg n ℓ (D i) R hn_pos
  let combAlg := combineEstimatorWithFamily (estimatorSeedDist n K r) (estimatorTests n K r) sel
    qSub SeedSub subAlg
  refine ⟨_, _, combAlg, ?_, ?_⟩
  · -- Test-count bound.
    rw [card_combined_tests]
    push_cast
    have hlog_div : (4 : ℝ) ≤ Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) := four_le_logb_div hℓ hn
    have hlog_n_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      four_le_logb_of_sixteen_le (by exact_mod_cast (by omega : 16 ≤ n))
    have hK_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
      have hK_nat : K ≤ Nat.log 2 n + 1 :=
        Nat.clog_le_iff_le_pow (by norm_num) |>.mpr (Nat.lt_pow_succ_log_self (by norm_num) n).le
      have hlog_nat : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne'
        have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
      have hK_R : (K : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hK_nat
      push_cast; linarith
    have hceil_le : (Nat.ceil (Real.logb 2 (1 / δ')) : ℝ) ≤ Real.logb 2 (1 / δ') + 1 :=
      (Nat.ceil_lt_add_one (by linarith)).le
    have h2r_le : ((2 * r : ℕ) : ℝ) ≤ 96 * Real.logb 2 (1 / δ') := by
      dsimp only [r]; push_cast; linarith
    have hest_le :
        (((K + 1) * (2 * r) : ℕ) : ℝ) ≤ 192 * Real.logb 2 (1 / δ') * Real.logb 2 (n : ℝ) := by
      push_cast
      have h1 : ((K : ℝ) + 1) * (2 * (r : ℝ)) ≤
          (2 * Real.logb 2 (n : ℝ)) * (96 * Real.logb 2 (1 / δ')) :=
        mul_le_mul (by push_cast at hK_le; linarith) (by push_cast at h2r_le; linarith)
          (by positivity) (by positivity)
      linarith
    have hR_le : (R : ℝ) ≤ 4096 * ((ℓ : ℝ) + Real.logb 2 (1 / δ')) := by
      dsimp only [R]; push_cast
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
      linarith
    have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) := by
      have hlog_nat := nat_log_div_le_logb_div hℓ (by omega : ℓ ≤ n)
      dsimp only [M]; push_cast; linarith
    have hiso_le : (∑ i : Fin (M + 1), (qSub i : ℝ)) ≤
        32768 * ((ℓ : ℝ) + Real.logb 2 (1 / δ')) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := by
      have hterm : ∀ i : Fin (M + 1),
          (qSub i : ℝ) ≤ (R : ℝ) * (4 * Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) := by
        intro i
        dsimp only [qSub]
        push_cast
        have hDge : ℓ ≤ D i := by
          dsimp only [D]
          have : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow
          nlinarith
        have hbw := isolatorBitWidth_le_two_logb hℓ hn hDge
        have hRnn : (0 : ℝ) ≤ (R : ℝ) := by positivity
        nlinarith
      calc ∑ i : Fin (M + 1), (qSub i : ℝ)
          ≤ ∑ _i : Fin (M + 1), (R : ℝ) * (4 * Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = ((M + 1 : ℕ) : ℝ) * ((R : ℝ) * (4 * Real.logb 2 ((n : ℝ) / (ℓ : ℝ)))) := by simp
        _ ≤ (2 * Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) *
              ((4096 * ((ℓ : ℝ) + Real.logb 2 (1 / δ'))) *
                (4 * Real.logb 2 ((n : ℝ) / (ℓ : ℝ)))) := by
            refine mul_le_mul hM1_le ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hR_le (by positivity)
        _ = 32768 * ((ℓ : ℝ) + Real.logb 2 (1 / δ')) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := by
            ring
    -- Convert δ' bounds back to δ using log₂ n ≤ ℓ * (log₂(n/ℓ))^2.
    have hlogn_dom := logb_le_mul_sq_logb_div hℓ hn
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
    have hsum_δ' : (ℓ : ℝ) + Real.logb 2 (1 / δ') ≤ 2 * ((ℓ : ℝ) + Real.logb 2 (1 / δ)) := by
      have hlog_nn : 0 ≤ Real.logb 2 (1 / δ) :=
        Real.logb_nonneg (by norm_num) (by rw [one_le_div hδ0]; exact hδ1.le)
      linarith
    have hprod_δ' :
        Real.logb 2 (1 / δ') * Real.logb 2 (n : ℝ) ≤
          Real.logb 2 (1 / δ) * Real.logb 2 (n : ℝ) +
            (ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := by
      have h1 : Real.logb 2 (1 / δ') * Real.logb 2 (n : ℝ) ≤
          (Real.logb 2 (1 / δ) + 1) * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_right hlog_δ'_le (by positivity)
      linarith
    have hlog_div_sq_nn : 0 ≤ (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := sq_nonneg _
    have hiso2 :
        32768 * ((ℓ : ℝ) + Real.logb 2 (1 / δ')) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 ≤
          65536 * ((ℓ : ℝ) + Real.logb 2 (1 / δ)) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := by
      nlinarith
    have hlog_nn : 0 ≤ Real.logb 2 (1 / δ) :=
      Real.logb_nonneg (by norm_num) (by rw [one_le_div hδ0]; exact hδ1.le)
    have hdom2 : (ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 ≤
        ((ℓ : ℝ) + Real.logb 2 (1 / δ)) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := by
      nlinarith
    push_cast at hest_le
    nlinarith
  · -- Success probability ≥ 1 - δ for all |I| ≥ 2 * ℓ.
    rw [combAlg.succeedsWithProbFrom_iff]
    intro I hI
    have hI1 : 1 ≤ I.card := by omega
    have hIn : I.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ I
    have hIK : I.card ≤ 2 ^ K := hIn.trans (Nat.le_pow_clog (by norm_num) n)
    have hr1 : 1 ≤ r := by dsimp only [r]; omega
    let good : Fin (M + 1) → Prop := fun i ↦ D i ≤ 4 * I.card ∧ I.card < 8 * D i
    have hEst_good : 1 - δ' / 2 ≤
        ((estimatorSeedDist n K r).toOuterMeasure
          {sE | good (sel fun j ↦ testResult I (estimatorTests n K r sE j))}).toReal := by
      have hest := estimator_succeeds (n := n) (K := K) (r := r) hr1 I hI1 hIK
      have h91 : (91 / 100 : ℝ) ^ (8 : ℕ) ≤ 1 / 2 := by norm_num
      have htail : 5 * (91 / 100 : ℝ) ^ r ≤ δ' / 2 := by
        have hr_pow : (91 / 100 : ℝ) ^ r ≤
            ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 (1 / δ')) + 4) := by
          dsimp only [r]
          rw [pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by simpa using h91) _
        have hinv := inv_two_pow_ceil_logb_le (show 0 < 1 / δ' by positivity)
        rw [one_div_one_div] at hinv
        have h4 : ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 (1 / δ')) + 4) =
            (1 / 16 : ℝ) * ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 (1 / δ'))) := by
          rw [pow_add]; norm_num; ring
        rw [h4] at hr_pow
        linarith
      have hcompl := toOuterMeasure_toReal_add_compl (estimatorSeedDist n K r)
        {sE | good (sel fun j ↦ testResult I (estimatorTests n K r sE j))}
      have hsub : {sE | good (sel fun j ↦ testResult I (estimatorTests n K r sE j))}ᶜ ⊆
          {sE | ¬ (Nat.log 2 I.card - 1 ≤
              (estimatorDecode K r (fun j ↦ testResult I (estimatorTests n K r sE j))).1 ∧
            (estimatorDecode K r (fun j ↦ testResult I (estimatorTests n K r sE j))).1 ≤
              Nat.log 2 I.card + 1)} := by
        intro sE hnot hok
        exact hnot (dyadic_scale_selection hℓ hIn hI hok.1 hok.2)
      have hfail :
          ((estimatorSeedDist n K r).toOuterMeasure
            {sE | good (sel fun j ↦ testResult I (estimatorTests n K r sE j))}ᶜ).toReal ≤
            δ' / 2 := by
        have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((estimatorSeedDist n K r).toOuterMeasure.mono hsub)
        exact hmono.trans (hest.trans htail)
      linarith
    have hSub_good : ∀ i : Fin (M + 1), good i → 1 - δ' / 2 ≤ (subAlg i).successProb ℓ I := by
      intro i hi
      have hDi : 1 ≤ D i := by
        dsimp only [D]; have := Nat.one_le_two_pow (n := i.1); nlinarith
      have hiso := isolatorAlg_succeeds (R := R) hn_pos hDi I hI hi.1 hi.2
      have h1023 : (1023 / 1024 : ℝ) ^ R * (2 : ℝ) ^ ℓ ≤ δ' / 2 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h1 : (1023 / 1024 : ℝ) ≤ Real.exp (-(1 / 1024 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 1024 : ℝ))
          linarith
        have h2 : (1023 / 1024 : ℝ) ^ R ≤
            Real.exp (-((ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2 : ℕ) : ℝ)) := by
          calc (1023 / 1024 : ℝ) ^ R
              ≤ (Real.exp (-(1 / 1024 : ℝ))) ^ R := pow_le_pow_left₀ (by norm_num) h1 R
            _ = Real.exp (-(R : ℝ) / 1024) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ = Real.exp (-((ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2 : ℕ) : ℝ)) := by
                congr 1; dsimp only [R]; push_cast; ring
        have h3 : Real.exp (-((ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2 : ℕ) : ℝ)) ≤
            ((2 : ℝ)⁻¹) ^ (ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2) := by
          rw [Real.exp_neg, ← mul_one ((ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2 : ℕ) : ℝ),
            Real.exp_nat_mul, ← inv_pow]
          exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h2e) _
        have h4 : ((2 : ℝ)⁻¹) ^ (ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2) * (2 : ℝ) ^ ℓ =
            (1 / 4 : ℝ) * ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 (1 / δ'))) := by
          rw [pow_add, pow_add, inv_pow]
          have h2ℓ_ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
          field_simp [h2ℓ_ne]; norm_num
        have hinv := inv_two_pow_ceil_logb_le (show 0 < 1 / δ' by positivity)
        rw [one_div_one_div] at hinv
        have h5 : (1023 / 1024 : ℝ) ^ R * (2 : ℝ) ^ ℓ ≤
            ((2 : ℝ)⁻¹) ^ (ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2) * (2 : ℝ) ^ ℓ :=
          mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
        rw [h4] at h5
        exact h5.trans (by
          calc (1 / 4 : ℝ) * ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 (1 / δ')))
              ≤ (1 / 4 : ℝ) * δ' := mul_le_mul_of_nonneg_left hinv (by norm_num)
            _ ≤ δ' / 2 := by linarith only [hδ'_pos])
      exact (sub_le_sub_left h1023 1).trans hiso
    have hcomb := combineEstimatorWithFamily_successProb_ge
      (estimatorSeedDist n K r) (estimatorTests n K r) sel qSub SeedSub subAlg
      I good (by linarith only [hδ'_le] : 0 ≤ 1 - δ' / 2) hEst_good hSub_good
    have hsq : 1 - δ ≤ (1 - δ' / 2) * (1 - δ' / 2) := by
      nlinarith only [hδ'_le_δ, hδ'_pos]
    exact hsq.trans hcomb

/-- **Sharp repair of Theorem 2 (`thm:upper`) on `|I| ≥ 2 * ℓ`**: there is an absolute constant
`C₀ > 0` such that for all `1 ≤ ℓ ≤ n / 16`, there exists a randomized non-adaptive algorithm
succeeding with probability at least `2 / 3` on every defective set `I ⊆ Fin n` with `|I| ≥ 2 * ℓ`
using at most `C₀ * ℓ * (log₂(n / ℓ)) ^ 2` tests. -/
theorem theorem_upper_of_two_mul_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n ℓ : ℕ), 1 ≤ ℓ → 16 * ℓ ≤ n →
        ∃ (q : ℕ) (Seed : Type) (alg : RandomizedNonAdaptiveAlgorithm n q Seed),
          (q : ℝ) ≤ C₀ * (ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 ∧
          alg.SucceedsWithProbFrom ℓ (2 * ℓ) (2 / 3) := by
  obtain ⟨C, hCpos, hU2⟩ := theorem_upper2_of_two_mul_le
  refine ⟨5 * C, by positivity, ?_⟩
  intro n ℓ hℓ hn
  obtain ⟨q, Seed, alg, hq, hsucc⟩ := hU2 n ℓ (1 / 3) hℓ hn (by norm_num) (by norm_num)
  have hlog3 : Real.logb 2 (1 / (1 / 3 : ℝ)) ≤ 2 := by
    have h1 : 1 / (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  have hlogn_dom := logb_le_mul_sq_logb_div hℓ hn
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hsq_nn : 0 ≤ (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := sq_nonneg _
  have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  refine ⟨q, Seed, alg, ?_, ?_⟩
  · have hrhs :
        ((ℓ : ℝ) + Real.logb 2 (1 / (1 / 3 : ℝ))) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 +
            Real.logb 2 (1 / (1 / 3 : ℝ)) * Real.logb 2 (n : ℝ) ≤
          5 * (ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := by
      have h1 : (ℓ : ℝ) + Real.logb 2 (1 / (1 / 3 : ℝ)) ≤ 3 * (ℓ : ℝ) := by linarith
      have h2 : Real.logb 2 (1 / (1 / 3 : ℝ)) * Real.logb 2 (n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_right hlog3 hlogn_nn
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hrhs hCpos.le
    linarith
  · convert hsucc using 1
    norm_num

/-- **Tight complexity corollary on `|I| ≥ 2 * ℓ`** (pairing `theorem_main_strong` and
`theorem_upper_of_two_mul_le`): for every `1 ≤ ℓ ≤ n / 16`, the randomized non-adaptive test
complexity on `|I| ≥ 2 * ℓ` with success probability `2 / 3` is `Θ(ℓ * (log₂(n / ℓ)) ^ 2)`. -/
theorem corollary_tight_of_two_mul_le :
    ∃ (c₀ C₀ : ℝ), 0 < c₀ ∧ 0 < C₀ ∧
      (∀ {Seed : Type u} {n ℓ q : ℕ} (alg : RandomizedNonAdaptiveAlgorithm n q Seed),
        1 ≤ ℓ → 16 * ℓ ≤ n → alg.SucceedsWithProbFrom ℓ (2 * ℓ) (2 / 3) →
        c₀ * (ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 ≤ (q : ℝ)) ∧
      (∀ (n ℓ : ℕ), 1 ≤ ℓ → 16 * ℓ ≤ n →
        ∃ (q : ℕ) (Seed : Type) (alg : RandomizedNonAdaptiveAlgorithm n q Seed),
          (q : ℝ) ≤ C₀ * (ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 ∧
          alg.SucceedsWithProbFrom ℓ (2 * ℓ) (2 / 3)) := by
  obtain ⟨C₀, hC₀pos, hupper⟩ := theorem_upper_of_two_mul_le
  refine ⟨1 / 1260, C₀, by norm_num, hC₀pos, ?_, hupper⟩
  intro Seed n ℓ q alg hℓ hn hsucc
  exact theorem_main_strong alg hℓ hn (hsucc.mono_dMin (by omega))

/-! ### Full-domain (`|I| ≥ ℓ`) upper bounds with COMP and literal Corollary 3 Part 2 -/

/-- **Full-domain (`|I| ≥ ℓ`) high-probability upper bound**: running COMP in parallel with the
estimator and dyadic isolators yields a randomized non-adaptive algorithm succeeding with
probability at least `1 - δ` on every `I ⊆ Fin n` with `|I| ≥ ℓ`, using
`O((ℓ + log₂(1 / δ)) * (log₂(n / ℓ))^2 + ℓ * log₂(n / δ) + log₂(1 / δ) * log₂ n)` tests. -/
theorem theorem_upper2_with_comp :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n ℓ : ℕ) (δ : ℝ), 1 ≤ ℓ → 16 * ℓ ≤ n → 0 < δ → δ < 1 →
        ∃ (q : ℕ) (Seed : Type) (alg : RandomizedNonAdaptiveAlgorithm n q Seed),
          (q : ℝ) ≤ C * (((ℓ : ℝ) + Real.logb 2 (1 / δ)) *
              (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 +
            (ℓ : ℝ) * Real.logb 2 ((n : ℝ) / δ) +
            Real.logb 2 (1 / δ) * Real.logb 2 (n : ℝ)) ∧
          alg.SucceedsWithProb ℓ (1 - δ) := by
  refine ⟨70000, by norm_num, ?_⟩
  intro n ℓ δ hℓ hn hδ0 hδ1
  have hn_pos : 0 < n := by omega
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ0 (by norm_num)
  have hδ'_le : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hlog_δ'_ge1 : (1 : ℝ) ≤ Real.logb 2 (1 / δ') := by
    have h2 : (2 : ℝ) ≤ 1 / δ' := by rw [le_div_iff₀ hδ'_pos]; linarith
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hlog_δ'_le : Real.logb 2 (1 / δ') ≤ Real.logb 2 (1 / δ) + 1 := by
    by_cases h : δ ≤ 1 / 2
    · have hmin : δ' = δ := min_eq_left h
      rw [hmin]; linarith
    · have hmin : δ' = 1 / 2 := min_eq_right (le_of_not_ge h)
      have hlog_nn : 0 ≤ Real.logb 2 (1 / δ) :=
        Real.logb_nonneg (by norm_num) (by rw [one_le_div hδ0]; exact hδ1.le)
      rw [hmin]
      have : Real.logb 2 (1 / (1 / 2 : ℝ)) = 1 := by norm_num [Real.logb_self_eq_one]
      linarith
  let K : ℕ := Nat.clog 2 n
  let r : ℕ := 8 * (Nat.ceil (Real.logb 2 (1 / δ')) + 4)
  let M : ℕ := Nat.log 2 (n / ℓ) + 1
  let D : Fin (M + 1) → ℕ := fun i ↦ 2 ^ i.1 * ℓ
  let R : ℕ := 1024 * (ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2)
  let Mcomp : ℕ := 64 * ℓ * (Nat.ceil (Real.logb 2 ((n : ℝ) / δ')) + 2)
  -- Index type: none = COMP, some i = i-th dyadic isolator.
  let sel : (Fin ((K + 1) * (2 * r)) → Bool) → Option (Fin (M + 1)) := fun y ↦
    let khat := (estimatorDecode K r y).1
    if 2 ^ khat ≤ 4 * ℓ then none
    else some ⟨min M (Nat.log 2 (2 ^ khat / ℓ)), Nat.lt_succ_of_le (min_le_left _ _)⟩
  let qSub : Option (Fin (M + 1)) → ℕ := fun o ↦
    match o with
    | none => Mcomp
    | some i => R * (2 * isolatorBitWidth n (D i))
  let SeedSub : Option (Fin (M + 1)) → Type := fun o ↦
    match o with
    | none => Fin Mcomp → Fin n → Bool
    | some i => Fin R → Fin (isolatorSampleSize n (D i)) → Fin n
  have : ∀ o : Option (Fin (M + 1)), Finite (SeedSub o) := fun o ↦ by
    cases o <;> dsimp [SeedSub] <;> infer_instance
  let subAlg : ∀ o : Option (Fin (M + 1)), RandomizedNonAdaptiveAlgorithm n (qSub o) (SeedSub o) :=
    fun o ↦
      match o with
      | none => compAlg n ℓ Mcomp
      | some i => isolatorAlg n ℓ (D i) R hn_pos
  let combAlg := combineEstimatorWithFamily (estimatorSeedDist n K r) (estimatorTests n K r) sel
    qSub SeedSub subAlg
  refine ⟨_, _, combAlg, ?_, ?_⟩
  · -- Test-count bound.
    rw [card_combined_tests, Fintype.sum_option]
    push_cast
    have hlog_div : (4 : ℝ) ≤ Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) := four_le_logb_div hℓ hn
    have hlog_n_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      four_le_logb_of_sixteen_le (by exact_mod_cast (by omega : 16 ≤ n))
    have hK_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
      have hK_nat : K ≤ Nat.log 2 n + 1 :=
        Nat.clog_le_iff_le_pow (by norm_num) |>.mpr (Nat.lt_pow_succ_log_self (by norm_num) n).le
      have hlog_nat : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne'
        have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
      have hK_R : (K : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hK_nat
      push_cast; linarith
    have hceil_le : (Nat.ceil (Real.logb 2 (1 / δ')) : ℝ) ≤ Real.logb 2 (1 / δ') + 1 :=
      (Nat.ceil_lt_add_one (by linarith)).le
    have h2r_le : ((2 * r : ℕ) : ℝ) ≤ 96 * Real.logb 2 (1 / δ') := by
      dsimp only [r]; push_cast; linarith
    have hest_le :
        (((K + 1) * (2 * r) : ℕ) : ℝ) ≤ 192 * Real.logb 2 (1 / δ') * Real.logb 2 (n : ℝ) := by
      push_cast
      have h1 : ((K : ℝ) + 1) * (2 * (r : ℝ)) ≤
          (2 * Real.logb 2 (n : ℝ)) * (96 * Real.logb 2 (1 / δ')) :=
        mul_le_mul (by push_cast at hK_le; linarith) (by push_cast at h2r_le; linarith)
          (by positivity) (by positivity)
      linarith
    have hR_le : (R : ℝ) ≤ 4096 * ((ℓ : ℝ) + Real.logb 2 (1 / δ')) := by
      dsimp only [R]; push_cast
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
      linarith
    have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) := by
      have hlog_nat := nat_log_div_le_logb_div hℓ (by omega : ℓ ≤ n)
      dsimp only [M]; push_cast; linarith
    have hiso_le : (∑ i : Fin (M + 1), (qSub (some i) : ℝ)) ≤
        32768 * ((ℓ : ℝ) + Real.logb 2 (1 / δ')) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := by
      have hterm : ∀ i : Fin (M + 1),
          (qSub (some i) : ℝ) ≤ (R : ℝ) * (4 * Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) := by
        intro i
        dsimp only [qSub]
        push_cast
        have hDge : ℓ ≤ D i := by
          dsimp only [D]; have := Nat.one_le_two_pow (n := i.1); nlinarith
        have hbw := isolatorBitWidth_le_two_logb hℓ hn hDge
        have hRnn : (0 : ℝ) ≤ (R : ℝ) := by positivity
        nlinarith
      calc ∑ i : Fin (M + 1), (qSub (some i) : ℝ)
          ≤ ∑ _i : Fin (M + 1), (R : ℝ) * (4 * Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = ((M + 1 : ℕ) : ℝ) * ((R : ℝ) * (4 * Real.logb 2 ((n : ℝ) / (ℓ : ℝ)))) := by simp
        _ ≤ (2 * Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) *
              ((4096 * ((ℓ : ℝ) + Real.logb 2 (1 / δ'))) *
                (4 * Real.logb 2 ((n : ℝ) / (ℓ : ℝ)))) := by
            refine mul_le_mul hM1_le ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hR_le (by positivity)
        _ = 32768 * ((ℓ : ℝ) + Real.logb 2 (1 / δ')) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := by
            ring
    have hcomp_le : (qSub none : ℝ) ≤ 192 * (ℓ : ℝ) * Real.logb 2 ((n : ℝ) / δ) := by
      dsimp only [qSub, Mcomp]
      push_cast
      have hlog_nd' : Real.logb 2 ((n : ℝ) / δ') =
          Real.logb 2 (n : ℝ) + Real.logb 2 (1 / δ') := by
        rw [div_eq_mul_one_div, Real.logb_mul (by positivity) (by positivity)]
      have hlog_nd : Real.logb 2 ((n : ℝ) / δ) =
          Real.logb 2 (n : ℝ) + Real.logb 2 (1 / δ) := by
        rw [div_eq_mul_one_div, Real.logb_mul (by positivity) (by positivity)]
      have hlog_nn : 0 ≤ Real.logb 2 (1 / δ) :=
        Real.logb_nonneg (by norm_num) (by rw [one_le_div hδ0]; exact hδ1.le)
      have hceil_nd : (Nat.ceil (Real.logb 2 ((n : ℝ) / δ')) : ℝ) ≤
          Real.logb 2 ((n : ℝ) / δ') + 1 :=
        (Nat.ceil_lt_add_one (by linarith)).le
      have h3 : (Nat.ceil (Real.logb 2 ((n : ℝ) / δ')) : ℝ) + 2 ≤
          3 * Real.logb 2 ((n : ℝ) / δ) := by
        linarith
      nlinarith
    have hlogn_dom := logb_le_mul_sq_logb_div hℓ hn
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
    have hlog_nn : 0 ≤ Real.logb 2 (1 / δ) :=
      Real.logb_nonneg (by norm_num) (by rw [one_le_div hδ0]; exact hδ1.le)
    have hsum_δ' : (ℓ : ℝ) + Real.logb 2 (1 / δ') ≤ 2 * ((ℓ : ℝ) + Real.logb 2 (1 / δ)) := by
      linarith
    have hprod_δ' :
        Real.logb 2 (1 / δ') * Real.logb 2 (n : ℝ) ≤
          Real.logb 2 (1 / δ) * Real.logb 2 (n : ℝ) +
            (ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := by
      have h1 : Real.logb 2 (1 / δ') * Real.logb 2 (n : ℝ) ≤
          (Real.logb 2 (1 / δ) + 1) * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_right hlog_δ'_le (by positivity)
      linarith
    have hlog_div_sq_nn : 0 ≤ (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := sq_nonneg _
    have hiso2 :
        32768 * ((ℓ : ℝ) + Real.logb 2 (1 / δ')) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 ≤
          65536 * ((ℓ : ℝ) + Real.logb 2 (1 / δ)) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := by
      nlinarith
    have hdom2 : (ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 ≤
        ((ℓ : ℝ) + Real.logb 2 (1 / δ)) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := by
      nlinarith
    have hcomp_nn : 0 ≤ (ℓ : ℝ) * Real.logb 2 ((n : ℝ) / δ) := by
      have hnd1 : 1 ≤ (n : ℝ) / δ := by
        rw [one_le_div hδ0]
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) hnd1)
    push_cast at hest_le
    nlinarith
  · -- Success probability ≥ 1 - δ for ALL |I| ≥ ℓ.
    rw [combAlg.succeedsWithProb_iff]
    intro I hI
    have hI1 : 1 ≤ I.card := by omega
    have hIn : I.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ I
    have hIK : I.card ≤ 2 ^ K := hIn.trans (Nat.le_pow_clog (by norm_num) n)
    have hr1 : 1 ≤ r := by dsimp only [r]; omega
    let good : Option (Fin (M + 1)) → Prop := fun o ↦
      match o with
      | none => I.card ≤ 16 * ℓ
      | some i => 2 * ℓ ≤ I.card ∧ D i ≤ 4 * I.card ∧ I.card < 8 * D i
    have hEst_good : 1 - δ' / 2 ≤
        ((estimatorSeedDist n K r).toOuterMeasure
          {sE | good (sel fun j ↦ testResult I (estimatorTests n K r sE j))}).toReal := by
      have hest := estimator_succeeds (n := n) (K := K) (r := r) hr1 I hI1 hIK
      have h91 : (91 / 100 : ℝ) ^ (8 : ℕ) ≤ 1 / 2 := by norm_num
      have htail : 5 * (91 / 100 : ℝ) ^ r ≤ δ' / 2 := by
        have hr_pow : (91 / 100 : ℝ) ^ r ≤
            ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 (1 / δ')) + 4) := by
          dsimp only [r]; rw [pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by simpa using h91) _
        have hinv := inv_two_pow_ceil_logb_le (show 0 < 1 / δ' by positivity)
        rw [one_div_one_div] at hinv
        have h4 : ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 (1 / δ')) + 4) =
            (1 / 16 : ℝ) * ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 (1 / δ'))) := by
          rw [pow_add]; norm_num; ring
        rw [h4] at hr_pow; linarith
      have hcompl := toOuterMeasure_toReal_add_compl (estimatorSeedDist n K r)
        {sE | good (sel fun j ↦ testResult I (estimatorTests n K r sE j))}
      have hsub : {sE | good (sel fun j ↦ testResult I (estimatorTests n K r sE j))}ᶜ ⊆
          {sE | ¬ (Nat.log 2 I.card - 1 ≤
              (estimatorDecode K r (fun j ↦ testResult I (estimatorTests n K r sE j))).1 ∧
            (estimatorDecode K r (fun j ↦ testResult I (estimatorTests n K r sE j))).1 ≤
              Nat.log 2 I.card + 1)} := by
        intro sE hnot hok
        apply hnot
        change good _
        dsimp only [sel]
        set khat := (estimatorDecode K r (fun j ↦ testResult I (estimatorTests n K r sE j))).1
        have hpow_le : 2 ^ Nat.log 2 I.card ≤ I.card := Nat.pow_log_le_self 2 (by omega)
        have hpow_gt : I.card < 2 ^ (Nat.log 2 I.card + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) I.card
        have hDhat_le : 2 ^ khat ≤ 2 * I.card := by
          calc 2 ^ khat ≤ 2 ^ (Nat.log 2 I.card + 1) := Nat.pow_le_pow_right (by norm_num) hok.2
            _ = 2 * 2 ^ Nat.log 2 I.card := by ring
            _ ≤ 2 * I.card := Nat.mul_le_mul_left 2 hpow_le
        have hd_lt_4Dhat : I.card < 4 * 2 ^ khat := by
          by_cases h0 : Nat.log 2 I.card = 0
          · rw [h0] at hpow_gt; have := Nat.one_le_two_pow (n := khat); omega
          · have h1 : Nat.log 2 I.card + 1 ≤ khat + 2 := by omega
            calc I.card < 2 ^ (Nat.log 2 I.card + 1) := hpow_gt
              _ ≤ 2 ^ (khat + 2) := Nat.pow_le_pow_right (by norm_num) h1
              _ = 4 * 2 ^ khat := by ring
        split_ifs with hle
        · dsimp only [good]; omega
        · have h2ℓ : 2 * ℓ ≤ I.card := by omega
          have hsel := dyadic_scale_selection hℓ hIn h2ℓ hok.1 hok.2
          exact ⟨h2ℓ, hsel.1, hsel.2⟩
      have hfail :
          ((estimatorSeedDist n K r).toOuterMeasure
            {sE | good (sel fun j ↦ testResult I (estimatorTests n K r sE j))}ᶜ).toReal ≤
            δ' / 2 :=
        (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((estimatorSeedDist n K r).toOuterMeasure.mono hsub)).trans (hest.trans htail)
      linarith
    have hSub_good :
        ∀ o : Option (Fin (M + 1)), good o → 1 - δ' / 2 ≤ (subAlg o).successProb ℓ I := by
      intro o ho
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      cases o with
      | none =>
        have hcomp := compAlg_succeeds (n := n) (ℓ := ℓ) (M := Mcomp) hℓ I hI ho
        have htail : (n : ℝ) * Real.exp (-(Mcomp : ℝ) / (64 * (ℓ : ℝ))) ≤ δ' / 2 := by
          have hexp_eq : -(Mcomp : ℝ) / (64 * (ℓ : ℝ)) =
              -((Nat.ceil (Real.logb 2 ((n : ℝ) / δ')) + 2 : ℕ) : ℝ) := by
            dsimp only [Mcomp]
            have hℓ_ne : (ℓ : ℝ) ≠ 0 := by positivity
            push_cast; field_simp [hℓ_ne]
          rw [hexp_eq]
          have h3 : Real.exp (-((Nat.ceil (Real.logb 2 ((n : ℝ) / δ')) + 2 : ℕ) : ℝ)) ≤
              ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 ((n : ℝ) / δ')) + 2) := by
            rw [Real.exp_neg, ← mul_one ((Nat.ceil (Real.logb 2 ((n : ℝ) / δ')) + 2 : ℕ) : ℝ),
              Real.exp_nat_mul, ← inv_pow]
            exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h2e) _
          have hinv := inv_two_pow_ceil_logb_le (show 0 < (n : ℝ) / δ' by positivity)
          have h4 : ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 ((n : ℝ) / δ')) + 2) =
              (1 / 4 : ℝ) * ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 ((n : ℝ) / δ'))) := by
            rw [pow_add]; norm_num; ring
          have h5 : (n : ℝ) * ((1 / 4 : ℝ) * (1 / ((n : ℝ) / δ'))) = δ' / 4 := by
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            field_simp [hn_ne]
          calc (n : ℝ) * Real.exp (-((Nat.ceil (Real.logb 2 ((n : ℝ) / δ')) + 2 : ℕ) : ℝ))
              ≤ (n : ℝ) * ((1 / 4 : ℝ) * ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 ((n : ℝ) / δ')))) :=
                mul_le_mul_of_nonneg_left (h3.trans_eq h4) (by positivity)
            _ ≤ (n : ℝ) * ((1 / 4 : ℝ) * (1 / ((n : ℝ) / δ'))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hinv (by norm_num)) (by positivity)
            _ = δ' / 4 := h5
            _ ≤ δ' / 2 := by linarith only [hδ'_pos]
        linarith only [hcomp, htail]
      | some i =>
        have hDi : 1 ≤ D i := by
          dsimp only [D]; have := Nat.one_le_two_pow (n := i.1); nlinarith
        have hiso := isolatorAlg_succeeds (R := R) hn_pos hDi I ho.1 ho.2.1 ho.2.2
        have h1023 : (1023 / 1024 : ℝ) ^ R * (2 : ℝ) ^ ℓ ≤ δ' / 2 := by
          have h1 : (1023 / 1024 : ℝ) ≤ Real.exp (-(1 / 1024 : ℝ)) := by
            linarith [Real.add_one_le_exp (-(1 / 1024 : ℝ))]
          have h2 : (1023 / 1024 : ℝ) ^ R ≤
              Real.exp (-((ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2 : ℕ) : ℝ)) := by
            calc (1023 / 1024 : ℝ) ^ R
                ≤ (Real.exp (-(1 / 1024 : ℝ))) ^ R := pow_le_pow_left₀ (by norm_num) h1 R
              _ = Real.exp (-(R : ℝ) / 1024) := by rw [← Real.exp_nat_mul]; congr 1; ring
              _ = Real.exp (-((ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2 : ℕ) : ℝ)) := by
                  congr 1; dsimp only [R]; push_cast; ring
          have h3 : Real.exp (-((ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2 : ℕ) : ℝ)) ≤
              ((2 : ℝ)⁻¹) ^ (ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2) := by
            rw [Real.exp_neg, ← mul_one ((ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2 : ℕ) : ℝ),
              Real.exp_nat_mul, ← inv_pow]
            exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h2e) _
          have h4 : ((2 : ℝ)⁻¹) ^ (ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2) * (2 : ℝ) ^ ℓ =
              (1 / 4 : ℝ) * ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 (1 / δ'))) := by
            rw [pow_add, pow_add, inv_pow]
            have h2ℓ_ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
            field_simp [h2ℓ_ne]; norm_num
          have hinv := inv_two_pow_ceil_logb_le (show 0 < 1 / δ' by positivity)
          rw [one_div_one_div] at hinv
          have h5 : (1023 / 1024 : ℝ) ^ R * (2 : ℝ) ^ ℓ ≤
              ((2 : ℝ)⁻¹) ^ (ℓ + Nat.ceil (Real.logb 2 (1 / δ')) + 2) * (2 : ℝ) ^ ℓ :=
            mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
          rw [h4] at h5
          exact h5.trans (by
            calc (1 / 4 : ℝ) * ((2 : ℝ)⁻¹) ^ (Nat.ceil (Real.logb 2 (1 / δ')))
                ≤ (1 / 4 : ℝ) * δ' := mul_le_mul_of_nonneg_left hinv (by norm_num)
              _ ≤ δ' / 2 := by linarith only [hδ'_pos])
        exact (sub_le_sub_left h1023 1).trans hiso
    have hcomb := combineEstimatorWithFamily_successProb_ge
      (estimatorSeedDist n K r) (estimatorTests n K r) sel qSub SeedSub subAlg
      I good (by linarith only [hδ'_le] : 0 ≤ 1 - δ' / 2) hEst_good hSub_good
    have hsq : 1 - δ ≤ (1 - δ' / 2) * (1 - δ' / 2) := by
      nlinarith only [hδ'_le_δ, hδ'_pos]
    exact hsq.trans hcomb

/-- **Full-domain (`|I| ≥ ℓ`) constant-probability upper bound**: for every `1 ≤ ℓ ≤ n / 16`,
`O(ℓ * (log₂(n / ℓ))^2 + ℓ * log₂ n)` non-adaptive tests suffice to succeed with probability
at least `2 / 3` on every defective set `I` with `|I| ≥ ℓ`. -/
theorem theorem_upper_with_ell_log_n :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n ℓ : ℕ), 1 ≤ ℓ → 16 * ℓ ≤ n →
        ∃ (q : ℕ) (Seed : Type) (alg : RandomizedNonAdaptiveAlgorithm n q Seed),
          (q : ℝ) ≤ C₀ * ((ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 +
            (ℓ : ℝ) * Real.logb 2 (n : ℝ)) ∧
          alg.SucceedsWithProb ℓ (2 / 3) := by
  obtain ⟨C, hCpos, hU2⟩ := theorem_upper2_with_comp
  refine ⟨6 * C, by positivity, ?_⟩
  intro n ℓ hℓ hn
  obtain ⟨q, Seed, alg, hq, hsucc⟩ := hU2 n ℓ (1 / 3) hℓ hn (by norm_num) (by norm_num)
  have hlog3 : Real.logb 2 (1 / (1 / 3 : ℝ)) ≤ 2 := by
    have h1 : 1 / (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  have hlogn_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 16 ≤ n)
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hn16
    have h16eq : Real.logb 2 (16 : ℝ) = 4 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    linarith
  have hlogn_dom := logb_le_mul_sq_logb_div hℓ hn
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hsq_nn : 0 ≤ (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 := sq_nonneg _
  have hlog_3n : Real.logb 2 ((n : ℝ) / (1 / 3 : ℝ)) ≤ 2 * Real.logb 2 (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [div_eq_mul_one_div, Real.logb_mul hn_ne (by norm_num)]
    linarith
  refine ⟨q, Seed, alg, ?_, ?_⟩
  · have hrhs :
        ((ℓ : ℝ) + Real.logb 2 (1 / (1 / 3 : ℝ))) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 +
            (ℓ : ℝ) * Real.logb 2 ((n : ℝ) / (1 / 3 : ℝ)) +
            Real.logb 2 (1 / (1 / 3 : ℝ)) * Real.logb 2 (n : ℝ) ≤
          6 * ((ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 +
            (ℓ : ℝ) * Real.logb 2 (n : ℝ)) := by
      have h1 : (ℓ : ℝ) + Real.logb 2 (1 / (1 / 3 : ℝ)) ≤ 3 * (ℓ : ℝ) := by linarith
      have h2 : Real.logb 2 (1 / (1 / 3 : ℝ)) * Real.logb 2 (n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_right hlog3 (by linarith)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hrhs hCpos.le
    linarith
  · convert hsucc using 1
    norm_num

/-- **Literal Corollary 3, Part 2 (`main.tex:206-210`)**: for every fixed `c < 1`, there exist
positive constants `c₁(c), C₁(c) > 0` such that for every `1 ≤ ℓ ≤ n / 16` with `ℓ ≤ n ^ c`, the
randomized non-adaptive partial-detection test complexity on the full domain `|I| ≥ ℓ` with
success probability `2 / 3` is `Θ_c(ℓ * (log₂ n) ^ 2)`. -/
theorem corollary_tight_poly_sparse (c : ℝ) (hc : c < 1) :
    ∃ (c₁ C₁ : ℝ), 0 < c₁ ∧ 0 < C₁ ∧
      (∀ {Seed : Type u} {n ℓ q : ℕ} (alg : RandomizedNonAdaptiveAlgorithm n q Seed),
        1 ≤ ℓ → 16 * ℓ ≤ n → (ℓ : ℝ) ≤ (n : ℝ) ^ c → alg.SucceedsWithProb ℓ (2 / 3) →
        c₁ * (ℓ : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (q : ℝ)) ∧
      (∀ (n ℓ : ℕ), 1 ≤ ℓ → 16 * ℓ ≤ n → (ℓ : ℝ) ≤ (n : ℝ) ^ c →
        ∃ (q : ℕ) (Seed : Type) (alg : RandomizedNonAdaptiveAlgorithm n q Seed),
          (q : ℝ) ≤ C₁ * (ℓ : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 ∧
          alg.SucceedsWithProb ℓ (2 / 3)) := by
  obtain ⟨c₀, hc₀pos, hlower⟩ := theorem_main
  obtain ⟨C₀, hC₀pos, hupper⟩ := theorem_upper_with_ell_log_n
  refine ⟨c₀ * (1 - c) ^ 2, 2 * C₀, by positivity, by positivity, ?_, ?_⟩
  · intro Seed n ℓ q alg hℓ hn hℓc hsucc
    have hlow := hlower alg hℓ hn hsucc
    have hn0 : 0 < n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have hlog_ge : (1 - c) * Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) := by
      have hdiv : (n : ℝ) ^ (1 - c) ≤ (n : ℝ) / (ℓ : ℝ) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one]
        exact div_le_div_of_nonneg_left hn_pos.le hℓ_pos hℓc
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos hn_pos _) hdiv
      rwa [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at h
    have hlog_nn : 0 ≤ (1 - c) * Real.logb 2 (n : ℝ) := by
      have h1 : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
      nlinarith
    have hsq : ((1 - c) * Real.logb 2 (n : ℝ)) ^ 2 ≤ (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_ge 2
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ c₀ * (ℓ : ℝ) by positivity)
    linarith
  · intro n ℓ hℓ hn _
    obtain ⟨q, Seed, alg, hq, hsucc⟩ := hupper n ℓ hℓ hn
    have hn0 : 0 < n := by omega
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
    have hlog_le : Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) ≤ Real.logb 2 (n : ℝ) := by
      refine Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) ?_
      exact div_le_self (by positivity) hℓ1
    have hlog_div_nn : 0 ≤ Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) := by
      refine Real.logb_nonneg (by norm_num) ?_
      rw [one_le_div hℓ_pos]; exact_mod_cast (by omega : ℓ ≤ n)
    have hlog_n_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hn2
      rwa [Real.logb_self_eq_one (by norm_num)] at h
    have hsq : (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 ≤ (Real.logb 2 (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_div_nn hlog_le 2
    have hlin : Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith
    refine ⟨q, Seed, alg, ?_, hsucc⟩
    have hrhs :
        (ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 + (ℓ : ℝ) * Real.logb 2 (n : ℝ) ≤
          2 * (ℓ : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hrhs hC₀pos.le
    linarith

/-! ### Non-degenerate intended-domain joint-hypothesis witness -/

/-- Concrete non-degenerate intended-domain witness (`n = 32`, `ℓ = 2`, `16 * ℓ ≤ n`,
deterministic singleton-testing algorithm of `q = 32` tests): establishes joint non-vacuity of
`RandomizedNonAdaptiveAlgorithm`, `SucceedsWithProb`, `SucceedsWithProbFrom`, and the
`1 ≤ ℓ ∧ 16 * ℓ ≤ n` regime on a non-trivial instance (`n = 32`, `ℓ = 2`, `q = 32`). -/
theorem nonvacuity_intended_domain :
    ∃ (alg : RandomizedNonAdaptiveAlgorithm 32 32 Unit),
      1 ≤ 2 ∧ 16 * 2 ≤ 32 ∧
      alg.SucceedsWithProb 2 (2 / 3) ∧
      alg.SucceedsWithProbFrom 2 (2 * 2) (2 / 3) ∧
      alg.SucceedsWithProbFrom 2 (4 * 2) (2 / 3) := by
  classical
  let alg : RandomizedNonAdaptiveAlgorithm 32 32 Unit :=
    { seedDist := PMF.pure ()
      tests := fun _ i ↦ {i}
      output := fun _ y ↦ takeFinset 2 (Finset.univ.filter fun i : Fin 32 ↦ y i = true) }
  have hsucc : alg.SucceedsWithProb 2 (2 / 3) := by
    rw [alg.succeedsWithProb_iff]
    intro I hI
    have hev : alg.succeeds 2 I () := by
      rw [alg.succeeds_iff]
      have hfilt : (Finset.univ.filter fun i : Fin 32 ↦ alg.answerVector I () i = true) = I := by
        ext i
        simp [alg, RandomizedNonAdaptiveAlgorithm.answerVector_apply]
      have hout : alg.output () (alg.answerVector I ()) = takeFinset 2 I := by
        change takeFinset 2 _ = takeFinset 2 I
        rw [hfilt]
      rw [hout]
      exact ⟨card_takeFinset_of_le hI, takeFinset_subset 2 I⟩
    rw [alg.successProb_eq_toOuterMeasure]
    have h1 : (alg.seedDist.toOuterMeasure {s | alg.succeeds 2 I s}).toReal = 1 := by
      rw [toOuterMeasure_toReal_eq_sum_ite]
      simp [alg, hev]
    linarith
  exact ⟨alg, by norm_num, by norm_num, hsucc, hsucc.toFrom (by norm_num),
    hsucc.toFrom (by norm_num)⟩

end Papers.arxiv_2608_11858
