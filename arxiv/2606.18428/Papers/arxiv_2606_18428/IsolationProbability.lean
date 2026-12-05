module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Kelly, Victoria S. Ordonez, Michael
   R. Geller, Yohannes Abate, "Quantum algorithm for Valiant-Vazirani reduction",
   arXiv:2606.18428, https://arxiv.org/abs/2606.18428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Density
public import Mathlib.Algebra.BigOperators.Expect
public import Papers.arxiv_2606_18428.Defs
import CslibFrontier.Foundations.Data.Finset.PaleyZygmund
import CslibFrontier.Probability.PairwiseIndependentHash
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability of a Unique Satisfying Assignment (Section 2.2)

Formalization of Section 2.2 ("Probability of unique solution", `main.tex:217-309`) and the
independent-trial amplification (`main.tex:448-450`) of Kelly, Ordonez, Geller, and Abate,
*Quantum algorithm for Valiant-Vazirani reduction* (`arXiv:2606.18428`).

## Main results

* `Papers.arxiv_2606_18428.exists_optimal_k`, `Papers.arxiv_2606_18428.optimal_k_unique`:
  for `1 ≤ s ≤ 2 ^ n`, there is a unique `k ∈ {3, ..., n + 3}` with `8 * s ≤ 2 ^ k < 16 * s`.
* `Papers.arxiv_2606_18428.expect_filteredCount`,
  `Papers.arxiv_2606_18428.expect_filteredCount_sq`: exact first and second moments of `X`
  under uniform affine hashing over `𝔽₂`.
* `Papers.arxiv_2606_18428.dens_filteredCount_pos_ge_secondMoment`,
  `Papers.arxiv_2606_18428.secondMomentRatio_gt_lambda_div`,
  `Papers.arxiv_2606_18428.secondMomentRatio_ne_lambda_div_witness`: Paley-Zygmund
  second-moment lower bound `Pr(X > 0) ≥ (𝔼 X)^2 / 𝔼(X^2) > λ / (1 + λ) > 1 / 17`, together
  with the strict-inequality witness for the `=` typo at `main.tex:272`.
* `Papers.arxiv_2606_18428.dens_filteredCount_ge_two_le_one_div_128`: pair-counting upper
  bound `Pr(X ≥ 2) ≤ λ^2 / 2 ≤ 1 / 128`.
* `Papers.arxiv_2606_18428.valiantVazirani_unique_prob_gt_one_div_32`,
  `Papers.arxiv_2606_18428.exists_k_unique_prob_gt_one_div_32`: `Pr(X = 1) > 1 / 32`.
* `Papers.arxiv_2606_18428.dens_all_fail_independent_trials_lt`: `T` independent trials fail
  with probability `< (31 / 32) ^ T`.
-/

public section

namespace Papers.arxiv_2606_18428

open Finset
open Cslib
open Cslib.BitString.LinearHash
open Cslib.Probability
open scoped BigOperators

/-! ### Existence and Uniqueness of Optimal `k` (`main.tex:237-245`) -/

/-- For every `1 ≤ s ≤ 2 ^ n`, there exists `k ∈ {3, ..., n + 3}` satisfying
`8 * s ≤ 2 ^ k < 16 * s` (`main.tex:238-240`). -/
theorem exists_optimal_k {n s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ n) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ n + 3 ∧ 8 * s ≤ 2 ^ k ∧ 2 ^ k < 16 * s := by
  let r := Nat.clog 2 s
  have hr_le : s ≤ 2 ^ r := Nat.le_pow_clog (by decide) s
  have hr_lt : 2 ^ r < 2 * s := by
    by_cases h1 : s = 1
    · subst h1
      simp [r]
    · have hsgt : 1 < s := by omega
      have hrpos : 0 < r := Nat.clog_pos (by decide) hsgt
      have hpred : 2 ^ (r - 1) < s := Nat.pow_pred_clog_lt_self 2 hsgt
      have hrpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      omega
  have hr_n : r ≤ n := by
    calc r = Nat.clog 2 s := rfl
      _ ≤ Nat.clog 2 (2 ^ n) := Nat.clog_mono_right 2 hs2
      _ = n := Nat.clog_pow 2 n (by decide)
  refine ⟨r + 3, by omega, by omega, ?_, ?_⟩
  · rw [pow_add]
    have : 2 ^ 3 = 8 := by norm_num
    omega
  · rw [pow_add]
    have : 2 ^ 3 = 8 := by norm_num
    omega

/-- The optimal parameter `k` satisfying `8 * s ≤ 2 ^ k < 16 * s` is unique. -/
theorem optimal_k_unique {s k₁ k₂ : ℕ}
    (h1l : 8 * s ≤ 2 ^ k₁) (h1u : 2 ^ k₁ < 16 * s)
    (h2l : 8 * s ≤ 2 ^ k₂) (h2u : 2 ^ k₂ < 16 * s) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 * 2 ^ k₁ ≤ 2 ^ k₂ := by
      have : k₁ + 1 ≤ k₂ := hlt
      calc 2 * 2 ^ k₁ = 2 ^ (k₁ + 1) := by rw [pow_succ']
        _ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) this
    omega
  · have hpow : 2 * 2 ^ k₂ ≤ 2 ^ k₁ := by
      have : k₂ + 1 ≤ k₁ := hgt
      calc 2 * 2 ^ k₂ = 2 ^ (k₂ + 1) := by rw [pow_succ']
        _ ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by decide) this
    omega

/-- Under `8 * s ≤ 2 ^ k < 16 * s`, the mean `λ = s / 2^k` satisfies `1 / 16 < λ ≤ 1 / 8`
(`main.tex:242-244`). -/
theorem lambda_bounds {s k : ℕ} (hl : 8 * s ≤ 2 ^ k) (hu : 2 ^ k < 16 * s) :
    (1 / 16 : ℝ) < (s : ℝ) / (2 ^ k : ℝ) ∧ (s : ℝ) / (2 ^ k : ℝ) ≤ 1 / 8 := by
  have hpow_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hl' : (8 : ℝ) * s ≤ (2 ^ k : ℝ) := by exact_mod_cast hl
  have hu' : (2 ^ k : ℝ) < 16 * s := by exact_mod_cast hu
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hpow_pos]
    linarith
  · rw [div_le_div_iff₀ hpow_pos (by norm_num)]
    linarith

/-! ### Exact First and Second Moments (`main.tex:246-268`) -/

private theorem card_bitString_eq (k : ℕ) : (Fintype.card (BitString k) : ℝ) = (2 ^ k : ℝ) := by
  simp [BitString]

/-- Single-point expectation: `𝔼[𝟏_{h(x) = 0}] = 2^{-k}` (`main.tex:248`). -/
theorem expect_hashZeroIndicator (k n : ℕ) (x : BitString n) :
    (𝔼 seed : HashSeed k n, if hashEval seed x = 0 then (1 : ℝ) else 0) = ((2 ^ k : ℝ))⁻¹ := by
  classical
  rw [Fintype.expect_boole]
  have hpi := isPairwiseIndependentHash_affineHash k n
  have hdens := hpi.dens_filter_apply_eq x 0
  have hcast : (Finset.dens {seed : HashSeed k n | hashEval seed x = 0} : ℝ) =
      ((Fintype.card (BitString k) : ℚ≥0)⁻¹ : ℝ) := by
    exact_mod_cast hdens
  rw [hcast]
  simp

/-- First moment of `X`: `𝔼[X] = s / 2^k = λ` (`main.tex:250`). -/
theorem expect_filteredCount (k n : ℕ) (S : Finset (BitString n)) :
    (𝔼 seed : HashSeed k n, (filteredCount S seed : ℝ)) = (S.card : ℝ) / (2 ^ k : ℝ) := by
  classical
  have hpi := isPairwiseIndependentHash_affineHash k n
  have h := hpi.expect_card_filter_apply_eq (𝕜 := ℝ) S 0
  simpa only [filteredCount_eq_card_filter, card_bitString_eq] using h

/-- Pairwise expectation: for `x ≠ y`, `𝔼[𝟏_{h(x) = 0} 𝟏_{h(y) = 0}] = 2^{-2k}`
(`main.tex:254-257`). -/
theorem expect_hashZeroIndicator_mul (k n : ℕ) {x y : BitString n} (hxy : x ≠ y) :
    (𝔼 seed : HashSeed k n,
      (if hashEval seed x = 0 then (1 : ℝ) else 0) *
        (if hashEval seed y = 0 then (1 : ℝ) else 0)) = ((2 ^ k : ℝ) ^ 2)⁻¹ := by
  classical
  have hprod :
      (fun seed : HashSeed k n =>
        (if hashEval seed x = 0 then (1 : ℝ) else 0) *
          (if hashEval seed y = 0 then (1 : ℝ) else 0)) =
      (fun seed : HashSeed k n =>
        if hashEval seed x = 0 ∧ hashEval seed y = 0 then (1 : ℝ) else 0) := by
    funext seed
    split_ifs <;> simp_all
  rw [hprod, Fintype.expect_boole]
  have hpi := isPairwiseIndependentHash_affineHash k n
  have hdens := hpi.dens_filter_apply_eq_and_apply_eq hxy 0 0
  have hcast :
      (Finset.dens {seed : HashSeed k n | hashEval seed x = 0 ∧ hashEval seed y = 0} : ℝ) =
      (((Fintype.card (BitString k) : ℚ≥0) ^ 2)⁻¹ : ℝ) := by
    exact_mod_cast hdens
  rw [hcast]
  simp

/-- Falling factorial second moment: `𝔼[X(X - 1)] = s(s - 1) / 2^{2k}` (`main.tex:266, 297`). -/
theorem expect_filteredCount_mul_sub_one (k n : ℕ) (S : Finset (BitString n)) :
    (𝔼 seed : HashSeed k n, (filteredCount S seed : ℝ) * ((filteredCount S seed : ℝ) - 1)) =
      (S.card : ℝ) * ((S.card : ℝ) - 1) / (2 ^ k : ℝ) ^ 2 := by
  classical
  have hpi := isPairwiseIndependentHash_affineHash k n
  have h := hpi.expect_card_filter_mul_card_filter_sub_one (𝕜 := ℝ) S 0
  simpa only [filteredCount_eq_card_filter, card_bitString_eq] using h

/-- Exact second moment of `X`: `𝔼[X^2] = s / 2^k + s(s - 1) / 2^{2k}` (`main.tex:261-266`). -/
theorem expect_filteredCount_sq (k n : ℕ) (S : Finset (BitString n)) :
    (𝔼 seed : HashSeed k n, (filteredCount S seed : ℝ) ^ 2) =
      (S.card : ℝ) / (2 ^ k : ℝ) + (S.card : ℝ) * ((S.card : ℝ) - 1) / (2 ^ k : ℝ) ^ 2 := by
  have hsplit : (fun seed : HashSeed k n => (filteredCount S seed : ℝ) ^ 2) =
      fun seed => (filteredCount S seed : ℝ) +
        (filteredCount S seed : ℝ) * ((filteredCount S seed : ℝ) - 1) := by
    funext seed
    ring
  rw [hsplit, expect_add_distrib, expect_filteredCount, expect_filteredCount_mul_sub_one]

/-- Upper bound `𝔼[X^2] ≤ λ + λ^2` (`main.tex:267`). -/
theorem expect_filteredCount_sq_le (k n : ℕ) (S : Finset (BitString n)) :
    (𝔼 seed : HashSeed k n, (filteredCount S seed : ℝ) ^ 2) ≤
      (S.card : ℝ) / (2 ^ k : ℝ) + ((S.card : ℝ) / (2 ^ k : ℝ)) ^ 2 := by
  rw [expect_filteredCount_sq, div_pow]
  have hpow_pos : (0 : ℝ) < (2 ^ k : ℝ) ^ 2 := by positivity
  have hs : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hnum : (S.card : ℝ) * ((S.card : ℝ) - 1) ≤ (S.card : ℝ) ^ 2 := by nlinarith
  linarith [div_le_div_of_nonneg_right hnum hpow_pos.le]

/-- Strict upper bound `𝔼[X^2] < λ + λ^2` whenever `S` is nonempty. -/
theorem expect_filteredCount_sq_lt (k n : ℕ) {S : Finset (BitString n)} (hS : S.Nonempty) :
    (𝔼 seed : HashSeed k n, (filteredCount S seed : ℝ) ^ 2) <
      (S.card : ℝ) / (2 ^ k : ℝ) + ((S.card : ℝ) / (2 ^ k : ℝ)) ^ 2 := by
  rw [expect_filteredCount_sq, div_pow]
  have hpow_pos : (0 : ℝ) < (2 ^ k : ℝ) ^ 2 := by positivity
  have hs : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hnum : (S.card : ℝ) * ((S.card : ℝ) - 1) < (S.card : ℝ) ^ 2 := by nlinarith
  linarith [div_lt_div_of_pos_right hnum hpow_pos]

/-! ### Second-Moment Lower Bound on `Pr(X > 0)` and Formalization Note (`main.tex:269-277`) -/

/-- The second-moment (Paley-Zygmund) inequality `Pr(X > 0) ≥ (𝔼 X)^2 / 𝔼(X^2)`
(`main.tex:271`), derived from `Fintype.sq_one_sub_mul_expect_le_dens_mul_expect_sq` at `θ = 0`. -/
theorem dens_filteredCount_pos_ge_secondMoment (k n : ℕ) {S : Finset (BitString n)}
    (hS : S.Nonempty) :
    (𝔼 seed : HashSeed k n, (filteredCount S seed : ℝ)) ^ 2 /
        (𝔼 seed : HashSeed k n, (filteredCount S seed : ℝ) ^ 2) ≤
      (Finset.dens {seed : HashSeed k n | 0 < filteredCount S seed} : ℝ) := by
  classical
  have hpz := Fintype.sq_one_sub_mul_expect_le_dens_mul_expect_sq
    (f := fun seed : HashSeed k n => (filteredCount S seed : ℝ))
    (fun seed => Nat.cast_nonneg _) (θ := (0 : ℝ)) le_rfl (by norm_num)
  have hset :
      (Finset.univ.filter fun seed : HashSeed k n =>
        (0 : ℝ) * (𝔼 s : HashSeed k n, (filteredCount S s : ℝ)) <
          (filteredCount S seed : ℝ)) =
        (Finset.univ.filter fun seed : HashSeed k n => 0 < filteredCount S seed) := by
    ext seed
    simp
  rw [hset] at hpz
  have hsq_pos : 0 < 𝔼 seed : HashSeed k n, (filteredCount S seed : ℝ) ^ 2 := by
    rw [expect_filteredCount_sq]
    have h1 : 0 < (S.card : ℝ) / (2 ^ k : ℝ) := by
      have : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
      positivity
    have h2 : 0 ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) / (2 ^ k : ℝ) ^ 2 := by
      have hge : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      have : 0 ≤ (S.card : ℝ) - 1 := by linarith
      positivity
    linarith
  rw [div_le_iff₀ hsq_pos]
  simpa using hpz

/-- Strict inequality `(𝔼 X)^2 / 𝔼(X^2) > λ / (1 + λ)` for every nonempty `S`, sharpening the
literal `=` written in the display chain at `main.tex:272`. -/
theorem secondMomentRatio_gt_lambda_div (k n : ℕ) {S : Finset (BitString n)} (hS : S.Nonempty) :
    ((S.card : ℝ) / (2 ^ k : ℝ)) / (1 + (S.card : ℝ) / (2 ^ k : ℝ)) <
      (𝔼 seed : HashSeed k n, (filteredCount S seed : ℝ)) ^ 2 /
        (𝔼 seed : HashSeed k n, (filteredCount S seed : ℝ) ^ 2) := by
  set lam : ℝ := (S.card : ℝ) / (2 ^ k : ℝ) with hlam
  have hlam_pos : 0 < lam := by
    have : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    rw [hlam]
    positivity
  have hmean : (𝔼 seed : HashSeed k n, (filteredCount S seed : ℝ)) = lam :=
    expect_filteredCount k n S
  have hsq_lt : (𝔼 seed : HashSeed k n, (filteredCount S seed : ℝ) ^ 2) < lam + lam ^ 2 :=
    expect_filteredCount_sq_lt k n hS
  have hsq_pos : 0 < 𝔼 seed : HashSeed k n, (filteredCount S seed : ℝ) ^ 2 := by
    rw [expect_filteredCount_sq]
    have hge : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
    have h2 : 0 ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) / (2 ^ k : ℝ) ^ 2 := by
      have : 0 ≤ (S.card : ℝ) - 1 := by linarith
      positivity
    linarith
  have h1 : lam / (1 + lam) = lam ^ 2 / (lam + lam ^ 2) := by
    field_simp
  rw [hmean, h1]
  exact div_lt_div_of_pos_left (pow_pos hlam_pos 2) hsq_pos hsq_lt

/-- Concrete witness refuting the literal equality `(𝔼 X)^2 / 𝔼(X^2) = λ / (1 + λ)` at
`main.tex:272` under all standing hypotheses (`n = 1`, `s = 1`, `k = 3`, `8s ≤ 2^k < 16s`):
here `(𝔼 X)^2 / 𝔼(X^2) = 1 / 8` whereas `λ / (1 + λ) = 1 / 9`. -/
theorem secondMomentRatio_ne_lambda_div_witness :
    let S : Finset (BitString 1) := {0}
    8 * S.card ≤ 2 ^ 3 ∧ 2 ^ 3 < 16 * S.card ∧
      (𝔼 seed : HashSeed 3 1, (filteredCount S seed : ℝ)) ^ 2 /
          (𝔼 seed : HashSeed 3 1, (filteredCount S seed : ℝ) ^ 2) = 1 / 8 ∧
      ((S.card : ℝ) / (2 ^ 3 : ℝ)) / (1 + (S.card : ℝ) / (2 ^ 3 : ℝ)) = 1 / 9 ∧
      (𝔼 seed : HashSeed 3 1, (filteredCount S seed : ℝ)) ^ 2 /
          (𝔼 seed : HashSeed 3 1, (filteredCount S seed : ℝ) ^ 2) ≠
        ((S.card : ℝ) / (2 ^ 3 : ℝ)) / (1 + (S.card : ℝ) / (2 ^ 3 : ℝ)) := by
  intro S
  have hcard : S.card = 1 := Finset.card_singleton 0
  have hmean : (𝔼 seed : HashSeed 3 1, (filteredCount S seed : ℝ)) = 1 / 8 := by
    rw [expect_filteredCount, hcard]
    norm_num
  have hsq : (𝔼 seed : HashSeed 3 1, (filteredCount S seed : ℝ) ^ 2) = 1 / 8 := by
    rw [expect_filteredCount_sq, hcard]
    norm_num
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · rw [hmean, hsq]; norm_num
  · rw [hcard]; norm_num
  · rw [hmean, hsq, hcard]; norm_num

/-- Lower bound `Pr(X > 0) > 1 / 17` for `8s ≤ 2^k < 16s` (`main.tex:276`). -/
theorem dens_filteredCount_pos_gt_one_div_seventeen (k n : ℕ) {S : Finset (BitString n)}
    (hS : S.Nonempty) (hl : 8 * S.card ≤ 2 ^ k) (hu : 2 ^ k < 16 * S.card) :
    (1 / 17 : ℝ) < (Finset.dens {seed : HashSeed k n | 0 < filteredCount S seed} : ℝ) := by
  set lam : ℝ := (S.card : ℝ) / (2 ^ k : ℝ) with hlam
  have ⟨hlam_gt, _⟩ := lambda_bounds hl hu
  have hstep1 : (1 / 17 : ℝ) < lam / (1 + lam) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hstep2 := secondMomentRatio_gt_lambda_div k n hS
  have hstep3 := dens_filteredCount_pos_ge_secondMoment k n hS
  linarith

/-! ### Upper Bound on `Pr(X ≥ 2)` (`main.tex:279-302`) -/

/-- Elementary indicator bound `𝟏_{m ≥ 2} ≤ m(m - 1) / 2` for all `m : ℕ` (`main.tex:290-293`). -/
theorem indicator_ge_two_le_choose_two (m : ℕ) :
    (if 2 ≤ m then (1 : ℝ) else 0) ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  match m with
  | 0 => norm_num
  | 1 => norm_num
  | m + 2 =>
    simp only [Nat.le_add_left, ↓reduceIte]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    nlinarith

/-- Pair-counting upper bound `Pr(X ≥ 2) ≤ λ^2 / 2` (`main.tex:296-297`). -/
theorem dens_filteredCount_ge_two_le (k n : ℕ) (S : Finset (BitString n)) :
    (Finset.dens {seed : HashSeed k n | 2 ≤ filteredCount S seed} : ℝ) ≤
      ((S.card : ℝ) / (2 ^ k : ℝ)) ^ 2 / 2 := by
  classical
  calc (Finset.dens {seed : HashSeed k n | 2 ≤ filteredCount S seed} : ℝ)
      = 𝔼 seed : HashSeed k n, if 2 ≤ filteredCount S seed then (1 : ℝ) else 0 := by
          rw [Fintype.expect_boole]
    _ ≤ 𝔼 seed : HashSeed k n,
          (filteredCount S seed : ℝ) * ((filteredCount S seed : ℝ) - 1) / 2 :=
          expect_le_expect fun seed _ => indicator_ge_two_le_choose_two (filteredCount S seed)
    _ = (𝔼 seed : HashSeed k n,
          (filteredCount S seed : ℝ) * ((filteredCount S seed : ℝ) - 1)) / 2 := by
          rw [← expect_div]
    _ = (S.card : ℝ) * ((S.card : ℝ) - 1) / (2 ^ k : ℝ) ^ 2 / 2 := by
          rw [expect_filteredCount_mul_sub_one]
    _ ≤ ((S.card : ℝ) / (2 ^ k : ℝ)) ^ 2 / 2 := by
          rw [div_pow]
          have hpow_pos : (0 : ℝ) < (2 ^ k : ℝ) ^ 2 := by positivity
          have hs : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
          have hnum : (S.card : ℝ) * ((S.card : ℝ) - 1) ≤ (S.card : ℝ) ^ 2 := by nlinarith
          have hdiv := div_le_div_of_nonneg_right hnum hpow_pos.le
          linarith

/-- Upper bound `Pr(X ≥ 2) ≤ 1 / 128` for `8s ≤ 2^k` (`main.tex:301`). -/
theorem dens_filteredCount_ge_two_le_one_div_128 (k n : ℕ) (S : Finset (BitString n))
    (hl : 8 * S.card ≤ 2 ^ k) :
    (Finset.dens {seed : HashSeed k n | 2 ≤ filteredCount S seed} : ℝ) ≤ 1 / 128 := by
  have hpow_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hl' : (8 : ℝ) * S.card ≤ (2 ^ k : ℝ) := by exact_mod_cast hl
  have hlam_nonneg : (0 : ℝ) ≤ (S.card : ℝ) / (2 ^ k : ℝ) := by positivity
  have hlam_le : (S.card : ℝ) / (2 ^ k : ℝ) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ hpow_pos (by norm_num)]
    linarith
  have hsq : ((S.card : ℝ) / (2 ^ k : ℝ)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
  calc (Finset.dens {seed : HashSeed k n | 2 ≤ filteredCount S seed} : ℝ)
      ≤ ((S.card : ℝ) / (2 ^ k : ℝ)) ^ 2 / 2 := dens_filteredCount_ge_two_le k n S
    _ ≤ (1 / 8 : ℝ) ^ 2 / 2 := by linarith
    _ = 1 / 128 := by norm_num

/-! ### Unique-Solution Isolation Probability (`main.tex:303-309`) -/

/-- Decomposition `Pr(X = 1) = Pr(X > 0) - Pr(X ≥ 2)` (`main.tex:307`). -/
theorem dens_filteredCount_eq_one_eq_sub (k n : ℕ) (S : Finset (BitString n)) :
    (Finset.dens {seed : HashSeed k n | filteredCount S seed = 1} : ℝ) =
      (Finset.dens {seed : HashSeed k n | 0 < filteredCount S seed} : ℝ) -
        (Finset.dens {seed : HashSeed k n | 2 ≤ filteredCount S seed} : ℝ) := by
  classical
  have hdisj : Disjoint
      ({seed : HashSeed k n | filteredCount S seed = 1} : Finset (HashSeed k n))
      ({seed : HashSeed k n | 2 ≤ filteredCount S seed} : Finset (HashSeed k n)) := by
    rw [Finset.disjoint_filter]
    intro seed _ h1 h2
    omega
  have hunion :
      ({seed : HashSeed k n | filteredCount S seed = 1} : Finset (HashSeed k n)) ∪
        ({seed : HashSeed k n | 2 ≤ filteredCount S seed} : Finset (HashSeed k n)) =
      ({seed : HashSeed k n | 0 < filteredCount S seed} : Finset (HashSeed k n)) := by
    ext seed
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  have hcard :
      ({seed : HashSeed k n | filteredCount S seed = 1} : Finset (HashSeed k n)).card +
        ({seed : HashSeed k n | 2 ≤ filteredCount S seed} : Finset (HashSeed k n)).card =
      ({seed : HashSeed k n | 0 < filteredCount S seed} : Finset (HashSeed k n)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have htot : (0 : ℝ) < (Fintype.card (HashSeed k n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcast :
      (({seed : HashSeed k n | filteredCount S seed = 1} : Finset (HashSeed k n)).card : ℝ) +
        (({seed : HashSeed k n | 2 ≤ filteredCount S seed} : Finset (HashSeed k n)).card : ℝ) =
      (({seed : HashSeed k n | 0 < filteredCount S seed} : Finset (HashSeed k n)).card : ℝ) := by
    exact_mod_cast hcard
  simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
  field_simp [htot.ne']
  linarith

/-- Sharp isolation bound `Pr(X = 1) > 111 / 2176` (= `1 / 17 - 1 / 128`) under
`8s ≤ 2^k < 16s`. -/
theorem valiantVazirani_unique_prob_gt_111_div_2176 (k n : ℕ) {S : Finset (BitString n)}
    (hS : S.Nonempty) (hl : 8 * S.card ≤ 2 ^ k) (hu : 2 ^ k < 16 * S.card) :
    (111 / 2176 : ℝ) < (Finset.dens {seed : HashSeed k n | filteredCount S seed = 1} : ℝ) := by
  rw [dens_filteredCount_eq_one_eq_sub]
  have hpos := dens_filteredCount_pos_gt_one_div_seventeen k n hS hl hu
  have hge2 := dens_filteredCount_ge_two_le_one_div_128 k n S hl
  linarith

/-- **Valiant-Vazirani isolation bound (`main.tex:307`)**: for any nonempty set `S ⊆ {0,1}^n`
and optimal `k` with `8 |S| ≤ 2^k < 16 |S|`, a uniform affine hash over `𝔽₂` isolates a unique
element of `S` with probability `p = Pr(X = 1) > 1 / 32`. -/
theorem valiantVazirani_unique_prob_gt_one_div_32 (k n : ℕ) {S : Finset (BitString n)}
    (hS : S.Nonempty) (hl : 8 * S.card ≤ 2 ^ k) (hu : 2 ^ k < 16 * S.card) :
    (1 / 32 : ℝ) < (Finset.dens {seed : HashSeed k n | filteredCount S seed = 1} : ℝ) := by
  have h := valiantVazirani_unique_prob_gt_111_div_2176 k n hS hl hu
  linarith

/-- For every satisfiable 3-CNF formula `φ` on `n` bits, there exists `k ∈ {3, ..., n + 3}`
(hence `k ∈ {1, ..., n + 3}`) at which uniform affine hashing isolates a unique satisfying
assignment with probability `> 1 / 32` (`main.tex:238-240, 307, 448`). -/
theorem exists_k_unique_prob_gt_one_div_32 {n : ℕ} {φ : ThreeCNF n} (hφ : IsSatisfiable φ) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ n + 3 ∧
      (1 / 32 : ℝ) <
        (Finset.dens {seed : HashSeed k n | filteredCount (satisfyingSet φ) seed = 1} : ℝ) := by
  have hpos' : 0 < (satisfyingSet φ).card := by
    rwa [isSatisfiable_iff_numSolutions_pos, numSolutions_eq_card] at hφ
  have hpos : 1 ≤ (satisfyingSet φ).card := hpos'
  have hle : (satisfyingSet φ).card ≤ 2 ^ n := by
    simpa only [numSolutions_eq_card] using numSolutions_le_two_pow φ
  obtain ⟨k, hk3, hkn, hl, hu⟩ := exists_optimal_k hpos hle
  refine ⟨k, hk3, hkn, valiantVazirani_unique_prob_gt_one_div_32 k n
    (Finset.card_pos.mp hpos') hl hu⟩

/-! ### Independent Repetition Amplification (`main.tex:448-450`) -/

/-- Over `T` independent uniform draws of `HashSeed k n`, the probability that none isolates a
unique solution equals `(1 - p)^T`, where `p = Pr(X = 1)`. -/
theorem dens_all_fail_independent_trials_eq (k n T : ℕ) (S : Finset (BitString n)) :
    (Finset.dens {seeds : Fin T → HashSeed k n | ∀ t, filteredCount S (seeds t) ≠ 1} : ℝ) =
      (1 - (Finset.dens {seed : HashSeed k n | filteredCount S seed = 1} : ℝ)) ^ T := by
  classical
  let bad : Finset (HashSeed k n) := Finset.univ.filter fun seed => filteredCount S seed ≠ 1
  have hset :
      ({seeds : Fin T → HashSeed k n | ∀ t, filteredCount S (seeds t) ≠ 1} :
        Finset (Fin T → HashSeed k n)) = Fintype.piFinset (fun _ : Fin T => bad) := by
    ext seeds
    simp [bad, Fintype.mem_piFinset]
  have hcard_prod :
      ({seeds : Fin T → HashSeed k n | ∀ t, filteredCount S (seeds t) ≠ 1} :
        Finset (Fin T → HashSeed k n)).card = bad.card ^ T := by
    rw [hset, Fintype.card_piFinset]
    simp
  have hbad_compl : bad = ({seed : HashSeed k n | filteredCount S seed = 1} : Finset _)ᶜ := by
    ext seed
    simp [bad]
  have hbad_card :
      (bad.card : ℝ) =
        (Fintype.card (HashSeed k n) : ℝ) -
          (({seed : HashSeed k n | filteredCount S seed = 1} : Finset _).card : ℝ) := by
    rw [hbad_compl, Finset.card_compl]
    have hle : ({seed : HashSeed k n | filteredCount S seed = 1} : Finset _).card ≤
        Fintype.card (HashSeed k n) := Finset.card_le_univ _
    exact Nat.cast_sub hle
  have htot : (0 : ℝ) < (Fintype.card (HashSeed k n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  simp only [Finset.dens, hcard_prod, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [← div_pow, hbad_card, sub_div, div_self htot.ne']

/-- Repeating `T > 0` independent uniform hash draws at the optimal `k` fails to isolate a
unique solution with probability strictly less than `(31 / 32) ^ T` (`main.tex:448-450`). -/
theorem dens_all_fail_independent_trials_lt (k n T : ℕ) {S : Finset (BitString n)}
    (hS : S.Nonempty) (hl : 8 * S.card ≤ 2 ^ k) (hu : 2 ^ k < 16 * S.card) (hT : 0 < T) :
    (Finset.dens {seeds : Fin T → HashSeed k n | ∀ t, filteredCount S (seeds t) ≠ 1} : ℝ) <
      (31 / 32 : ℝ) ^ T := by
  rw [dens_all_fail_independent_trials_eq]
  have hp := valiantVazirani_unique_prob_gt_one_div_32 k n hS hl hu
  have hle1 : (Finset.dens {seed : HashSeed k n | filteredCount S seed = 1} : ℝ) ≤ 1 := by
    have : Finset.dens {seed : HashSeed k n | filteredCount S seed = 1} ≤ 1 := Finset.dens_le_one
    exact_mod_cast this
  exact pow_lt_pow_left₀ (by linarith) (by linarith) hT.ne'

end Papers.arxiv_2606_18428

end
