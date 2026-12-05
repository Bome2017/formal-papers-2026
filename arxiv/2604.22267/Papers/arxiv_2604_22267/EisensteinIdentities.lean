module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   a new modular equation of degree five and Eisenstein series identities of associated levels",
   arXiv:2604.22267, https://arxiv.org/abs/2604.22267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22267.LambertEisenstein
import PaperLib.Analysis.QCalculus.AgarwalDifference

/-!
# Eisenstein Series Identities of Level Ten and Twenty

Formalizes Section 5 of *On a new modular equation of degree five and Eisenstein series
identities of associated levels* (`arXiv:2604.22267`, lines 388–475), establishing Bailey's
${}_6\psi_6$ Weierstrass specialization, Agarwal's bilateral difference identity, `\eqref{4.1.1}`,
repaired Theorems 5.1–5.2 with non-vacuity witnesses, and counterexamples to all eight Section 5
printed errata under standard Lean axioms.

## Main declarations

* Part A (`\eqref{B6p6*}`, `\eqref{RPA}`, `\eqref{4.1.1}`): `eq_B6p6_star`, `eq_RPA`, `eq_4_1_1`.
* Part B (Theorem 5.1): `eq_T4_1_1`, `eq_T4_1_2`, `tsum_odd_sub_five_tsum_eq`,
  `eisensteinL_thm51_step`, `thm51`, `thm51_witness`.
* Part C (Theorem 5.2): `eq_T4_2_1`, `eq_T4_2_2`, `eq_T4_2_3`, `eq_T4_2_4`,
  `eisensteinL_thm52_step`, `thm52`, `thm52_witness`.
* Part D (printed errata disproved at `q = 1 / 4 : ℂ`): `erratum_thm51_printed_false`,
  `erratum_thm51_l427_printed_false`, `erratum_t421_printed_false`, `erratum_t422_printed_false`,
  `erratum_t423_printed_false`, `erratum_t423_l466_printed_false`,
  `erratum_t423_l471_printed_false`, `erratum_thm52_printed_false`.

## Source correspondence

* Section 5 (`L390–401`): `eq_B6p6_star`, `eq_RPA`, `eq_4_1_1`.
* Theorem 5.1 (`L403–435`): `eq_T4_1_1`, `eq_T4_1_2`, `tsum_odd_sub_five_tsum_eq`,
  `eisensteinL_thm51_step`, `thm51`, `thm51_witness`.
* Theorem 5.2 (`L437–474`): `eq_T4_2_1`–`eq_T4_2_4`, `eisensteinL_thm52_step`, `thm52`,
  `thm52_witness`.

## Formalization Notes (all refuted at `q = 1 / 4 : ℂ`)

1. Theorem 5.1: prints `4 φ(-q^10)^4` instead of `2 φ(-q^10)^4` (`erratum_thm51_printed_false`).
2. Proof of Theorem 5.1 (`L427`): drops `n` in last two sums (`erratum_thm51_l427_printed_false`).
3. `\eqref{T4.2.1}`: prints `1/Ω₁² - 1/Ω₂²` instead of `+` (`erratum_t421_printed_false`).
4. `\eqref{T4.2.2}`: omits minus sign on `φ(-q^5)^4 / 4` (`erratum_t422_printed_false`).
5. `\eqref{T4.2.3}`: omits `-1/2` and flips `+ φ(-q^5)^4 / 2` (`erratum_t423_printed_false`).
6. Proof of Theorem 5.2 (`L466`): `+9`, dropped `n`, bad RHS (`erratum_t423_l466_printed_false`).
7. Proof of Theorem 5.2 (`L471`): `1/2 - φ(-q^5)^4/2` (`erratum_t423_l471_printed_false`).
8. Theorem 5.2: `8 - 8 φ(-q^5)^4` and drops `16 q^4` (`erratum_thm52_printed_false`).
-/

public section

namespace Papers.arxiv_2604_22267

open QCalculus TauCeti

/-! ### Private Helpers -/

private lemma norm_pow_lt_one_e {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma zpow_norm_ne_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℤ} (hk : k ≠ 0) :
    ‖q ^ k‖ ≠ 1 := fun h ↦ by
  have hpos := norm_pos_iff.mpr hq0
  have hlt : ‖q‖ ^ k.natAbs < 1 := pow_lt_one₀ hpos.le hq (Int.natAbs_ne_zero.mpr hk)
  rw [norm_zpow] at h
  rcases Int.natAbs_eq k with hk_eq | hk_eq <;> rw [hk_eq] at h
  · rw [zpow_natCast] at h; exact hlt.ne h
  · rw [zpow_neg, zpow_natCast] at h; exact ((one_lt_inv₀ (pow_pos hpos _)).mpr hlt).ne' h

private lemma zpow_ne_one_e {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℤ} (hk : k ≠ 0) :
    q ^ k ≠ 1 := fun h ↦ zpow_norm_ne_one hq0 hq hk (by rw [h, norm_one])

private lemma neg_zpow_ne_one_e {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℤ} (hk : k ≠ 0) :
    -(q ^ k) ≠ 1 := fun h ↦ zpow_norm_ne_one hq0 hq hk (by rw [← norm_neg, h, norm_one])

private lemma pow_mul_zpow_ten {q : ℂ} (hq0 : q ≠ 0) (a : ℕ) (n : ℤ) :
    q ^ a * q ^ (10 * n) = q ^ (10 * n + (a : ℤ)) := by
  rw [← zpow_natCast q a, ← zpow_add₀ hq0, add_comm]

private lemma pow_ten_div_pow {q : ℂ} (hq0 : q ≠ 0) {a : ℕ} (ha : a ≤ 10) :
    q ^ 10 / q ^ a = q ^ (10 - a) := by
  rw [show q ^ 10 = q ^ a * q ^ (10 - a) by rw [← pow_add, Nat.add_sub_cancel' ha],
    mul_div_cancel_left₀ _ (pow_ne_zero a hq0)]

private lemma phi_zero_e : phi 0 = 1 := by
  rw [phi_eq_qPochhammerInf (by norm_num), neg_zero, qPochhammerInf_zero_left, div_one]

private lemma neg_zpow_ten_ne_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : ℕ} (n : ℤ) :
    -(q ^ a) * q ^ (10 * n) ≠ 1 := by
  rw [neg_mul, pow_mul_zpow_ten hq0]
  rcases eq_or_ne (10 * n + (a : ℤ)) 0 with h0 | h0
  · rw [h0, zpow_zero]; norm_num
  · exact neg_zpow_ne_one_e hq0 hq h0

private lemma summable_zpow_ten_pos {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℤ)
    (hr : ∀ n : ℤ, 10 * n + r ≠ 0) :
    Summable fun n : ℤ ↦ q ^ (10 * n + r) / (1 - q ^ (10 * n + r)) ^ 2 := by
  have hne : ∀ n : ℤ, q ^ r * q ^ (((10 : ℕ) : ℤ) * n) ≠ 1 := fun n ↦ by
    rw [← zpow_add₀ hq0, Nat.cast_ofNat, add_comm r]; exact zpow_ne_one_e hq0 hq (hr n)
  refine (summable_zpow_mul_div_one_sub_sq hq0 hq (zpow_ne_zero r hq0) (by decide : 10 ≠ 0)
    hne).congr fun n ↦ by rw [← zpow_add₀ hq0, Nat.cast_ofNat, add_comm r]

private lemma summable_zpow_ten_neg_add {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℤ) :
    Summable fun n : ℤ ↦ q ^ (10 * n + r) / (1 + q ^ (10 * n + r)) ^ 2 := by
  have hne : ∀ n : ℤ, (-(q ^ r)) * q ^ (((10 : ℕ) : ℤ) * n) ≠ 1 := fun n ↦ by
    rw [neg_mul, ← zpow_add₀ hq0, Nat.cast_ofNat, add_comm r]
    rcases eq_or_ne (10 * n + r) 0 with h0 | h0
    · rw [h0, zpow_zero]; norm_num
    · exact neg_zpow_ne_one_e hq0 hq h0
  refine ((summable_zpow_mul_div_one_sub_sq hq0 hq (neg_ne_zero.mpr (zpow_ne_zero r hq0))
    (by decide : 10 ≠ 0) hne).neg).congr fun n ↦ by
      rw [neg_mul, sub_neg_eq_add, neg_div, neg_neg, ← zpow_add₀ hq0, Nat.cast_ofNat, add_comm r]

private lemma qPochhammerInf_zpow_ne_zero {a q : ℂ} (hq : ‖q‖ < 1)
    (ha_ne : ∀ n : ℤ, a * q ^ (10 * n) ≠ 1) : qPochhammerInf a (q ^ 10) ≠ 0 := by
  refine qPochhammerInf_ne_zero (norm_pow_lt_one_e hq (by decide : 10 ≠ 0)) fun k ↦ ?_
  rw [← zpow_natCast (q ^ 10) k, ← zpow_natCast q 10, ← zpow_mul]; exact ha_ne k

private lemma qPochhammerInf_div_zpow_ne_zero {a q : ℂ} (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha_ne : ∀ n : ℤ, a * q ^ (10 * n) ≠ 1) : qPochhammerInf (q ^ 10 / a) (q ^ 10) ≠ 0 := by
  refine qPochhammerInf_ne_zero (norm_pow_lt_one_e hq (by decide : 10 ≠ 0)) fun k hk ↦ ?_
  apply ha_ne (-((k + 1 : ℕ) : ℤ))
  have h1 : (q ^ 10) ^ (k + 1) = a := by
    have := congrArg (a * ·) hk
    rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ ha0] at this; rwa [pow_succ']
  have h2 : q ^ (10 * (-((k + 1 : ℕ) : ℤ))) = a⁻¹ := by
    rw [mul_neg, zpow_neg, zpow_mul, show q ^ (10 : ℤ) = q ^ 10 by norm_cast, zpow_natCast, h1]
  rw [h2, mul_inv_cancel₀ ha0]

private lemma nat_succ_le_two_pow (m : ℕ) : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
  norm_cast
  induction m with
  | zero => decide
  | succ n ih => have := Nat.one_le_two_pow (n := n); rw [pow_succ']; omega

private lemma phi_neg_quarter_pow5_bounds :
    (phi (-((1 / 4 : ℂ) ^ 5)) ^ 4).im = 0 ∧
      (9 / 10 : ℝ) ^ 4 ≤ (phi (-((1 / 4 : ℂ) ^ 5)) ^ 4).re := by
  have hq5 : -((1 / 4 : ℂ) ^ 5) = ((-(1 / 1024 : ℝ) : ℝ) : ℂ) := by norm_num
  have him : (phi (-((1 / 4 : ℂ) ^ 5))).im = 0 := hq5 ▸ phi_ofReal_im (by norm_num)
  have hre : (9 / 10 : ℝ) ≤ (phi (-((1 / 4 : ℂ) ^ 5))).re := by
    rw [hq5]
    exact (by norm_num : (9 / 10 : ℝ) ≤ 1 - 2 * ((1 / 1024 : ℝ) / (1 - 1 / 1024))).trans
      (phi_neg_ofReal_re_gt (by norm_num) (by norm_num))
  have hce : phi (-((1 / 4 : ℂ) ^ 5)) = ((phi (-((1 / 4 : ℂ) ^ 5))).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im, him])
  rw [hce, ← Complex.ofReal_pow, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, pow_le_pow_left₀ (by norm_num) hre 4⟩

private lemma quarter_tsum_pow_div_sq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    ∃ S : ℝ,
      (∑' n : ℕ, (1 / 4 : ℂ) ^ (a * n + b) /
          (1 + (s : ℂ) * (1 / 4 : ℂ) ^ (a * n + b)) ^ 2) = (S : ℂ) ∧
        (1 / 4 : ℝ) ^ b / (1 + s * (1 / 4 : ℝ) ^ b) ^ 2 ≤ S ∧
        S ≤ 16 / 3 * (1 / 4 : ℝ) ^ b := by
  let f : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) ^ (a * n + b) / (1 + s * (1 / 4 : ℝ) ^ (a * n + b)) ^ 2
  have hmaj : Summable fun n : ℕ ↦ 4 * (1 / 4 : ℝ) ^ b * (1 / 4 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ n : ℕ, f n ≤ 4 * (1 / 4 : ℝ) ^ b * (1 / 4 : ℝ) ^ n := fun n ↦ by
    have hlt : (1 / 4 : ℝ) ^ (a * n + b) ≤ 1 / 4 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
        (by nlinarith : 1 ≤ a * n + b)
    have hden : (1 / 4 : ℝ) ≤ (1 + s * (1 / 4 : ℝ) ^ (a * n + b)) ^ 2 := by
      rcases hs with rfl | rfl <;>
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (a * n + b)]
    have hnum : (1 / 4 : ℝ) ^ (a * n + b) ≤ (1 / 4 : ℝ) ^ b * (1 / 4 : ℝ) ^ n := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith : b + n ≤ a * n + b)
    rw [div_le_iff₀ (by positivity)]
    calc (1 / 4 : ℝ) ^ (a * n + b) ≤ (1 / 4 : ℝ) ^ b * (1 / 4 : ℝ) ^ n := hnum
      _ = 4 * (1 / 4 : ℝ) ^ b * (1 / 4 : ℝ) ^ n * (1 / 4) := by ring
      _ ≤ 4 * (1 / 4 : ℝ) ^ b * (1 / 4 : ℝ) ^ n *
            (1 + s * (1 / 4 : ℝ) ^ (a * n + b)) ^ 2 := by gcongr
  have hf_sum : Summable f := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hmaj
  have htsum := hf_sum.tsum_le_tsum hle hmaj
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum
  refine ⟨∑' n : ℕ, f n, ?_, by simpa [f] using hf_sum.le_tsum 0 fun _ _ ↦ by positivity,
    by linarith⟩
  rw [show (fun n : ℕ ↦ (1 / 4 : ℂ) ^ (a * n + b) /
        (1 + (s : ℂ) * (1 / 4 : ℂ) ^ (a * n + b)) ^ 2) = fun n ↦ ((f n : ℝ) : ℂ) from
      funext fun n ↦ by simp only [f]; push_cast; rfl,
    Complex.ofReal_tsum]

private lemma quarter_lambert_norm_le {k : ℕ} (hk : 10 ≤ k) :
    ‖∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (1 / 4 : ℂ) ^ (k * (m + 1)) /
        (1 - (1 / 4 : ℂ) ^ (k * (m + 1)))‖ ≤ 1 / 100000 ∧
      ‖∑' m : ℕ, (1 / 4 : ℂ) ^ (k * (m + 1)) /
        (1 - (1 / 4 : ℂ) ^ (k * (m + 1)))‖ ≤ 1 / 100000 := by
  have hs_w : Summable fun m : ℕ ↦ (1 / 524288 : ℝ) * (1 / 2 : ℝ) ^ m :=
    summable_geometric_two.mul_left _
  have hle1 : ∀ m : ℕ, ‖((m + 1 : ℕ) : ℂ) * (1 / 4 : ℂ) ^ (k * (m + 1)) /
      (1 - (1 / 4 : ℂ) ^ (k * (m + 1)))‖ ≤ (1 / 524288 : ℝ) * (1 / 2 : ℝ) ^ m := fun m ↦ by
    have hpow : (1 / 4 : ℝ) ^ (k * (m + 1)) ≤ (1 / 1048576 : ℝ) * (1 / 4 : ℝ) ^ m := by
      have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
        (by nlinarith : 10 + m ≤ k * (m + 1))
      rw [pow_add] at h1; norm_num at h1; exact h1
    have hqpow : ((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (k * (m + 1)) ≤
        (1 / 1048576 : ℝ) * (1 / 2 : ℝ) ^ m :=
      (mul_le_mul (nat_succ_le_two_pow m) hpow (by positivity) (by positivity)).trans_eq <| by
        rw [mul_left_comm, ← mul_pow]; norm_num
    have h2 : ‖(1 / 4 : ℂ) ^ (k * (m + 1))‖ ≤ 1 / 2 := by
      rw [norm_pow, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by nlinarith : 1 ≤ k * (m + 1))).trans (by norm_num)
    have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (1 / 4 : ℂ) ^ (k * (m + 1))‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) ((1 / 4 : ℂ) ^ (k * (m + 1)))
      rw [norm_one] at h1; linarith
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, div_le_iff₀ (by linarith),
      show ‖(1 / 4 : ℂ)‖ ^ (k * (m + 1)) = (1 / 4 : ℝ) ^ (k * (m + 1)) by norm_num]
    exact (hqpow.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hden (by positivity))
  have hle2 : ∀ m : ℕ, ‖(1 / 4 : ℂ) ^ (k * (m + 1)) / (1 - (1 / 4 : ℂ) ^ (k * (m + 1)))‖ ≤
      (1 / 524288 : ℝ) * (1 / 2 : ℝ) ^ m := fun m ↦ by
    have h1 := hle1 m; rw [norm_div, norm_mul, Complex.norm_natCast] at h1; rw [norm_div]
    exact (div_le_div_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _)
      (by exact_mod_cast Nat.succ_pos m)) (norm_nonneg _)).trans h1
  have hb1 : (∑' m : ℕ, (1 / 524288 : ℝ) * (1 / 2 : ℝ) ^ m) ≤ 1 / 100000 := by
    rw [tsum_mul_left, tsum_geometric_two]; norm_num
  have hn1 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle1 hs_w
  have hn2 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle2 hs_w
  exact ⟨(norm_tsum_le_tsum_norm hn1).trans ((hn1.tsum_le_tsum hle1 hs_w).trans hb1),
    (norm_tsum_le_tsum_norm hn2).trans ((hn2.tsum_le_tsum hle2 hs_w).trans hb1)⟩

private lemma norm_comb4_le (a b c d : ℂ) :
    ‖9 * a - 20 * b - 5 * c + 20 * d‖ ≤ 9 * ‖a‖ + 20 * ‖b‖ + 5 * ‖c‖ + 20 * ‖d‖ := by
  have h1 := norm_add_le (9 * a - 20 * b - 5 * c) (20 * d)
  have h2 := norm_sub_le (9 * a - 20 * b) (5 * c); have h3 := norm_sub_le (9 * a) (20 * b)
  simp only [norm_mul, Complex.norm_ofNat] at h1 h2 h3; linarith

private lemma eisensteinL_thm51_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    1 / 24 * (-eisensteinL_n 1 q + eisensteinL_n 2 q +
        5 * eisensteinL_n 5 q - 5 * eisensteinL_n 10 q) =
      (∑' n : ℕ, q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1)) ^ 2) -
        5 * ∑' n : ℕ, q ^ (10 * n + 5) / (1 - q ^ (10 * n + 5)) ^ 2 := by
  have h1 := tsum_odd_pow_div_one_sub_sq_eq_eisensteinL hq
  have h5 := tsum_odd_pow_div_one_sub_sq_eq_eisensteinL (norm_pow_lt_one_e hq (by decide : 5 ≠ 0))
  simp_rw [← pow_mul, show ∀ n : ℕ, 5 * (2 * n + 1) = 10 * n + 5 by intro; ring] at h5
  rw [eisensteinL_n_pow 5 1 q, eisensteinL_n_pow 5 2 q] at h5; rw [h1, h5]; ring

private lemma eisensteinL_thm52_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    1 / 24 * (eisensteinL_n 2 q - 4 * eisensteinL_n 4 q -
        5 * eisensteinL_n 10 q + 20 * eisensteinL_n 20 q) =
      1 / 2 - (∑' n : ℕ, q ^ (2 * n + 2) / (1 + q ^ (2 * n + 2)) ^ 2) +
        5 * ∑' n : ℕ, q ^ (10 * n + 10) / (1 + q ^ (10 * n + 10)) ^ 2 := by
  have h2 := tsum_pow_div_one_add_sq_eq_eisensteinL (norm_pow_lt_one_e hq two_ne_zero)
  have h10 := tsum_pow_div_one_add_sq_eq_eisensteinL (norm_pow_lt_one_e hq (by decide : 10 ≠ 0))
  simp_rw [← pow_mul, mul_add, mul_one] at h2 h10
  rw [eisensteinL_n_pow 2 1 q, eisensteinL_n_pow 2 2 q] at h2
  rw [eisensteinL_n_pow 10 1 q, eisensteinL_n_pow 10 2 q] at h10; rw [h2, h10]; ring

private lemma tsum_pow_add_sq_lambert_mul {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) :
    (∑' n : ℕ, q ^ (k * n + k) / (1 + q ^ (k * n + k)) ^ 2) =
      (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (k * (m + 1)) / (1 - q ^ (k * (m + 1)))) -
        4 * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (2 * k * (m + 1)) /
          (1 - q ^ (2 * k * (m + 1))) := by
  have h := tsum_pow_div_one_add_sq_eq_lambert (norm_pow_lt_one_e hq hk)
  simp_rw [← pow_mul, show ∀ n, k * (n + 1) = k * n + k by intro; ring,
    show ∀ m, k * (2 * (m + 1)) = 2 * k * (m + 1) by intro; ring] at h; exact h

/-! ### Part A: Bailey ${}_6\psi_6$, Agarwal Difference & Level-10 Reduction (`L390–401`) -/

/-- Weierstrass specialization `\eqref{B6p6*}` of Bailey's very-well poised ${}_6\psi_6$
summation formula in square-root form (`u^2 = x y`) over `ℂ`. -/
theorem eq_B6p6_star {x y u q : ℂ} (hu : u ^ 2 = x * y) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hu_ne : ∀ n : ℤ, u * q ^ n ≠ 1)
    (hnu_ne : ∀ n : ℤ, -u * q ^ n ≠ 1) (hxq : qPochhammerInf (x * q) q ≠ 0)
    (hyq : qPochhammerInf (y * q) q ≠ 0) (hqx : qPochhammerInf (q / x) q ≠ 0)
    (hqy : qPochhammerInf (q / y) q ≠ 0) :
    (∑' k : ℤ, (qPochhammerZ (q * u) q k * qPochhammerZ (-q * u) q k *
          qPochhammerZ x q k ^ 2 * qPochhammerZ y q k ^ 2) /
        (qPochhammerZ u q k * qPochhammerZ (-u) q k *
          qPochhammerZ (x * q) q k ^ 2 * qPochhammerZ (y * q) q k ^ 2) * q ^ k) =
      qPochhammerInf (x * y * q) q * qPochhammerInf (y * q / x) q *
          qPochhammerInf (x * q / y) q * qPochhammerInf (q / (x * y)) q *
          qPochhammerInf q q ^ 4 /
        (qPochhammerInf (y * q) q ^ 2 * qPochhammerInf (x * q) q ^ 2 *
          qPochhammerInf (q / x) q ^ 2 * qPochhammerInf (q / y) q ^ 2) :=
  tsum_weierstrass_bailey66_sq hu hq0 hq hx0 hy0 hu_ne hnu_ne hxq hyq hqx hqy

/-- Agarwal's bilateral difference identity `\eqref{RPA}` over `ℂ` in square-root form
(`u^2 = x y`). -/
theorem eq_RPA {x y u q : ℂ} (hu : u ^ 2 = x * y) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hx_ne : ∀ n : ℤ, x * q ^ n ≠ 1) (hy_ne : ∀ n : ℤ, y * q ^ n ≠ 1)
    (hu_ne : ∀ n : ℤ, u * q ^ n ≠ 1) (hnu_ne : ∀ n : ℤ, -u * q ^ n ≠ 1) :
    (∑' k : ℤ, (x * q ^ k / (1 - x * q ^ k) ^ 2 - y * q ^ k / (1 - y * q ^ k) ^ 2)) =
      x * (1 - y / x) * (1 - x * y) / ((1 - x) ^ 2 * (1 - y) ^ 2) *
        ∑' k : ℤ, (qPochhammerZ (q * u) q k * qPochhammerZ (-q * u) q k *
            qPochhammerZ x q k ^ 2 * qPochhammerZ y q k ^ 2) /
          (qPochhammerZ u q k * qPochhammerZ (-u) q k *
            qPochhammerZ (x * q) q k ^ 2 * qPochhammerZ (y * q) q k ^ 2) * q ^ k :=
  tsum_agarwal_bilateral_diff_sq hu hq0 hx0 hx_ne hy_ne hu_ne hnu_ne

/-- Level-10 bilateral difference theta identity `\eqref{4.1.1}`:
evaluating `\eqref{RPA}` with `q ↦ q ^ 10` via `\eqref{B6p6*}` and the Jacobi triple product. -/
theorem eq_4_1_1 {x y q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx_ne : ∀ n : ℤ, x * q ^ (10 * n) ≠ 1) (hy_ne : ∀ n : ℤ, y * q ^ (10 * n) ≠ 1) :
    (∑' n : ℤ, (x * q ^ (10 * n) / (1 - x * q ^ (10 * n)) ^ 2 -
        y * q ^ (10 * n) / (1 - y * q ^ (10 * n)) ^ 2)) =
      x * ramanujanF (-(x * y)) (-(q ^ 10 / (x * y))) *
          ramanujanF (-(y / x)) (-(x * q ^ 10 / y)) *
          qPochhammerInf (q ^ 10) (q ^ 10) ^ 6 /
        (ramanujanF (-x) (-(q ^ 10 / x)) ^ 2 * ramanujanF (-y) (-(q ^ 10 / y)) ^ 2) := by
  have hq10 := norm_pow_lt_one_e hq (by decide : 10 ≠ 0)
  have hpow : ∀ n : ℤ, (q ^ 10) ^ n = q ^ (10 * n) := fun n ↦ by
    rw [← zpow_natCast q 10, ← zpow_mul, Nat.cast_ofNat]
  have hprod := tsum_agarwal_bilateral_diff_eq_prod (pow_ne_zero 10 hq0) hq10 hx0 hy0
    (fun n ↦ by rw [hpow n]; exact hx_ne n) (fun n ↦ by rw [hpow n]; exact hy_ne n)
  simp_rw [hpow] at hprod
  have hrf : ∀ a b : ℂ, a * b = q ^ 10 → ramanujanF (-a) (-b) =
      qPochhammerInf a (q ^ 10) * qPochhammerInf b (q ^ 10) *
        qPochhammerInf (q ^ 10) (q ^ 10) := fun a b hab ↦ by
    have hnb : -a * -b = q ^ 10 := by rw [neg_mul_neg, hab]
    rw [ramanujanF_eq_qPochhammerInf (by rw [hnb]; exact hq10), hnb, neg_neg, neg_neg]
  have hsh := qPochhammerInf_eq_mul_shift hq10 (y / x)
  rw [show y / x * q ^ 10 = y * q ^ 10 / x by ring] at hsh
  rw [hprod, hrf _ _ (by field_simp [hx0, hy0]), hrf _ _ (by field_simp [hx0, hy0]),
    hrf _ _ (by field_simp [hx0]), hrf _ _ (by field_simp [hy0]), hsh]
  field_simp [qPochhammerInf_ne_zero_of_norm_lt_one hq10 hq10,
    qPochhammerInf_zpow_ne_zero hq hx_ne, qPochhammerInf_zpow_ne_zero hq hy_ne,
    qPochhammerInf_div_zpow_ne_zero hq hx0 hx_ne, qPochhammerInf_div_zpow_ne_zero hq hy0 hy_ne]

/-! ### Part B: Theorem 5.1 & Intermediate Identities (`L403–435`) -/

private lemma eq_4_1_1_neg_one_left {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : ℕ}
    (ha1 : 0 < a) (ha10 : a < 10) :
    (∑' n : ℤ, (q ^ (10 * n + (a : ℤ)) / (1 - q ^ (10 * n + (a : ℤ))) ^ 2 +
        q ^ (10 * n) / (1 + q ^ (10 * n)) ^ 2)) =
      q ^ a * ramanujanF (q ^ a) (q ^ (10 - a)) * ramanujanF ((q ^ a)⁻¹) (q ^ (10 + a)) *
          qPochhammerInf (q ^ 10) (q ^ 10) ^ 6 /
        (ramanujanF (-(q ^ a)) (-(q ^ (10 - a))) ^ 2 * ramanujanF 1 (q ^ 10) ^ 2) := by
  have hx_ne : ∀ n : ℤ, q ^ a * q ^ (10 * n) ≠ 1 := fun n ↦
    pow_mul_zpow_ten hq0 a n ▸ zpow_ne_one_e hq0 hq (by omega)
  have hy_ne : ∀ n : ℤ, (-1 : ℂ) * q ^ (10 * n) ≠ 1 := fun n ↦ by
    simpa using neg_zpow_ten_ne_one hq0 hq (a := 0) n
  have h := eq_4_1_1 hq0 hq (pow_ne_zero a hq0) (by norm_num : (-1 : ℂ) ≠ 0) hx_ne hy_ne
  have hlhs : (∑' n : ℤ, (q ^ a * q ^ (10 * n) / (1 - q ^ a * q ^ (10 * n)) ^ 2 -
        (-1 : ℂ) * q ^ (10 * n) / (1 - (-1 : ℂ) * q ^ (10 * n)) ^ 2)) =
      ∑' n : ℤ, (q ^ (10 * n + (a : ℤ)) / (1 - q ^ (10 * n + (a : ℤ))) ^ 2 +
        q ^ (10 * n) / (1 + q ^ (10 * n)) ^ 2) := tsum_congr fun n ↦ by
    rw [pow_mul_zpow_ten hq0, neg_one_mul, sub_neg_eq_add, neg_div, sub_neg_eq_add]
  have hd := pow_ten_div_pow hq0 ha10.le
  rw [hlhs, show -(q ^ a * (-1 : ℂ)) = q ^ a by ring,
    show -(q ^ 10 / (q ^ a * (-1 : ℂ))) = q ^ (10 - a) by
      rw [mul_neg_one, div_neg, neg_neg, hd],
    show -((-1 : ℂ) / q ^ a) = (q ^ a)⁻¹ by ring,
    show -(q ^ a * q ^ 10 / (-1 : ℂ)) = q ^ (10 + a) by
      rw [div_neg, div_one, neg_neg, ← pow_add, add_comm],
    show -(q ^ 10 / q ^ a) = -(q ^ (10 - a)) by rw [hd],
    show -(-1 : ℂ) = 1 by ring, show -(q ^ 10 / (-1 : ℂ)) = q ^ 10 by ring] at h; exact h

/-- Equation `\eqref{T4.1.1}`: level-10 bilateral/one-sided series identity for
`φ(-q^{10})⁴ / 4 * (Γ₁² + Γ₂²)`. -/
theorem eq_T4_1_1 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1)) ^ 2 -
        q ^ (10 * n + 5) / (1 - q ^ (10 * n + 5)) ^ 2)) +
        2 * ∑' n : ℤ, q ^ (10 * n) / (1 + q ^ (10 * n)) ^ 2 =
      phi (-(q ^ 10)) ^ 4 / 4 * (gamma1 q ^ 2 + gamma2 q ^ 2) := by
  have hq10 := norm_pow_lt_one_e hq (by decide : 10 ≠ 0)
  have he1 := eq_4_1_1_neg_one_left hq0 hq (a := 1) (by decide) (by decide)
  have he3 := eq_4_1_1_neg_one_left hq0 hq (a := 3) (by decide) (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_one, Nat.reduceSub, Nat.reduceAdd] at he1 he3
  have hs0 : Summable fun n : ℤ ↦ q ^ (10 * n) / (1 + q ^ (10 * n)) ^ 2 := by
    simpa using summable_zpow_ten_neg_add hq0 hq 0
  rw [(summable_zpow_ten_pos hq0 hq 1 fun _ ↦ by omega).tsum_add hs0] at he1
  rw [(summable_zpow_ten_pos hq0 hq 3 fun _ ↦ by omega).tsum_add hs0] at he3
  have hpsi := psi_ne_zero hq10
  have hrhs1 : q * ramanujanF q (q ^ 9) * ramanujanF q⁻¹ (q ^ 11) *
        qPochhammerInf (q ^ 10) (q ^ 10) ^ 6 /
        (ramanujanF (-q) (-(q ^ 9)) ^ 2 * ramanujanF 1 (q ^ 10) ^ 2) =
      phi (-(q ^ 10)) ^ 4 / 4 * gamma1 q ^ 2 := by
    rw [mul_assoc q, mul_comm (ramanujanF q (q ^ 9)), ← mul_assoc q,
      q_mul_ramanujanF_inv_pow11 hq0 hq, ramanujanF_one_left hq10,
      ← fSub_eq_qPochhammerInf hq10, gamma1_def, ← fSub_ten_pow_six_div_four_psi_ten_sq hq]
    have hf := ramanujanF_pow_ne_zero hq (-1) (-1) (by norm_num) (by norm_num) (a := 1) (b := 9)
      (by decide) (by decide)
    simp only [neg_one_mul, pow_one] at hf; field_simp [hpsi, hf]; ring
  have hrhs3 : q ^ 3 * ramanujanF (q ^ 3) (q ^ 7) * ramanujanF (q ^ 3)⁻¹ (q ^ 13) *
        qPochhammerInf (q ^ 10) (q ^ 10) ^ 6 /
        (ramanujanF (-(q ^ 3)) (-(q ^ 7)) ^ 2 * ramanujanF 1 (q ^ 10) ^ 2) =
      phi (-(q ^ 10)) ^ 4 / 4 * gamma2 q ^ 2 := by
    rw [mul_assoc (q ^ 3), mul_comm (ramanujanF (q ^ 3) (q ^ 7)), ← mul_assoc (q ^ 3),
      qpow3_mul_ramanujanF_inv_pow13 hq0 hq, ramanujanF_one_left hq10,
      ← fSub_eq_qPochhammerInf hq10, gamma2_def, ← fSub_ten_pow_six_div_four_psi_ten_sq hq]
    have hf := ramanujanF_pow_ne_zero hq (-1) (-1) (by norm_num) (by norm_num) (a := 3) (b := 7)
      (by decide) (by decide)
    simp only [neg_one_mul] at hf; field_simp [hpsi, hf]; ring
  rw [← tsum_zpow_ten_add_one_add_three hq0 hq]; linear_combination he1 + he3 + hrhs1 + hrhs3

/-- Equation `\eqref{T4.1.2}`: level-10 identity evaluating the `5 mod 10` and alternating
`0 mod 10` bilateral sum as `φ(q^5)⁴ / 4`. -/
theorem eq_T4_1_2 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' n : ℤ, (q ^ (10 * n + 5) / (1 - q ^ (10 * n + 5)) ^ 2 +
        q ^ (10 * n) / (1 + q ^ (10 * n)) ^ 2)) =
      phi (q ^ 5) ^ 4 / 4 := by
  have hq10 := norm_pow_lt_one_e hq (by decide : 10 ≠ 0)
  have he5 := eq_4_1_1_neg_one_left hq0 hq (a := 5) (by decide) (by decide)
  simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd] at he5
  rw [he5, mul_assoc (q ^ 5), mul_comm (ramanujanF (q ^ 5) (q ^ 5)), ← mul_assoc (q ^ 5),
    qpow5_mul_ramanujanF_inv_pow15 hq0 hq, ← phi_def (q ^ 5), ← phi_def (-(q ^ 5)),
    ramanujanF_one_left hq10, ← fSub_eq_qPochhammerInf hq10]
  have hpsi := psi_ne_zero hq10
  have hphi_n5 := phi_neg_ne_zero (norm_pow_lt_one_e hq (by decide : 5 ≠ 0))
  have hsq : phi (-(q ^ 10)) ^ 4 = phi (q ^ 5) ^ 2 * phi (-(q ^ 5)) ^ 2 := by
    rw [show phi (-(q ^ 10)) ^ 4 = (phi (-(q ^ 10)) ^ 2) ^ 2 by ring,
      ← phi_five_mul_phi_neg_five hq]; ring
  have hf6 := fSub_ten_pow_six_div_four_psi_ten_sq hq; rw [hsq] at hf6
  field_simp [hpsi] at hf6; rw [hf6]; field_simp [hpsi, hphi_n5]; ring

/-- Intermediate equation (`L423`) in Theorem 5.1, for all `‖q‖ < 1`. -/
theorem tsum_odd_sub_five_tsum_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1)) ^ 2) -
        5 * ∑' n : ℕ, q ^ (10 * n + 5) / (1 - q ^ (10 * n + 5)) ^ 2 =
      -(phi (q ^ 5) ^ 4 / 2) + phi (-(q ^ 10)) ^ 4 / 4 * (gamma1 q ^ 2 + gamma2 q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have h0 : ∀ k : ℕ, (0 : ℂ) ^ (k + 1) = 0 := fun _ ↦ zero_pow (Nat.succ_ne_zero _)
    simp [h0, gamma1_def, gamma2_def, ← phi_def, phi_zero_e]; norm_num
  · have hq5 := norm_pow_lt_one_e hq (by decide : 5 ≠ 0)
    have h1 := eq_T4_1_1 hq0 hq; have h2 := eq_T4_1_2 hq0 hq
    have hs_5 : Summable fun n : ℕ ↦ q ^ (10 * n + 5) / (1 - q ^ (10 * n + 5)) ^ 2 :=
      (summable_odd_pow_div_one_sub_sq hq5).congr fun n ↦ by
        rw [← pow_mul, show 5 * (2 * n + 1) = 10 * n + 5 by ring]
    rw [(summable_odd_pow_div_one_sub_sq hq).tsum_sub hs_5] at h1
    rw [(summable_zpow_ten_pos hq0 hq 5 fun _ ↦ by omega).tsum_add
        (by simpa using summable_zpow_ten_neg_add hq0 hq 0),
      tsum_zpow_ten_add_five_eq_two_mul hq0 hq] at h2
    linear_combination h1 - 2 * h2

/-- Eisenstein-series step (`L432`) in Theorem 5.1, for all `‖q‖ < 1`. -/
theorem eisensteinL_thm51_step {q : ℂ} (hq : ‖q‖ < 1) :
    1 / 24 * (-eisensteinL_n 1 q + eisensteinL_n 2 q +
        5 * eisensteinL_n 5 q - 5 * eisensteinL_n 10 q) =
      -(phi (q ^ 5) ^ 4 / 2) + phi (-(q ^ 10)) ^ 4 / 4 * (gamma1 q ^ 2 + gamma2 q ^ 2) := by
  rw [eisensteinL_thm51_eq_tsum hq, tsum_odd_sub_five_tsum_eq hq]

/-- **Repaired Theorem 5.1** (`L403–409`): correcting `4 * φ(-q^10)^4` in the third denominator
inside parentheses to `2 * φ(-q^10)^4` via Theorem 3.1. -/
theorem thm51 {q : ℂ} (hq : ‖q‖ < 1) :
    1 / 24 * (-eisensteinL_n 1 q + eisensteinL_n 2 q +
        5 * eisensteinL_n 5 q - 5 * eisensteinL_n 10 q) =
      -(phi (q ^ 5) ^ 4 / 2) + phi (-(q ^ 10)) ^ 4 / 4 *
        (phi q ^ 4 / (4 * phi (-(q ^ 10)) ^ 4) + phi (q ^ 5) ^ 4 / (4 * phi (-(q ^ 10)) ^ 4) -
          phi q ^ 2 * phi (q ^ 5) ^ 2 / (2 * phi (-(q ^ 10)) ^ 4) +
          2 * psi q * psi (-(q ^ 5)) / (psi (-q) * psi (q ^ 5))) := by
  rw [eisensteinL_thm51_step hq, gamma1_sq_add_gamma2_sq hq]

/-- Non-vacuity witness for `thm51` at `q = 1 / 4 : ℂ`, proving `‖q‖ < 1`, the identity, and
that the LHS is nonzero. -/
theorem thm51_witness :
    let q : ℂ := 1 / 4
    ‖q‖ < 1 ∧
      1 / 24 * (-eisensteinL_n 1 q + eisensteinL_n 2 q +
          5 * eisensteinL_n 5 q - 5 * eisensteinL_n 10 q) =
        -(phi (q ^ 5) ^ 4 / 2) + phi (-(q ^ 10)) ^ 4 / 4 *
          (phi q ^ 4 / (4 * phi (-(q ^ 10)) ^ 4) + phi (q ^ 5) ^ 4 / (4 * phi (-(q ^ 10)) ^ 4) -
            phi q ^ 2 * phi (q ^ 5) ^ 2 / (2 * phi (-(q ^ 10)) ^ 4) +
            2 * psi q * psi (-(q ^ 5)) / (psi (-q) * psi (q ^ 5))) ∧
      1 / 24 * (-eisensteinL_n 1 q + eisensteinL_n 2 q +
          5 * eisensteinL_n 5 q - 5 * eisensteinL_n 10 q) ≠ 0 := by
  intro q; have hq : ‖q‖ < 1 := by norm_num [q]
  refine ⟨hq, thm51 hq, fun h0 ↦ ?_⟩
  obtain ⟨S1, hS1_eq, hS1_ge, _⟩ :=
    quarter_tsum_pow_div_sq (a := 2) (b := 1) (by decide) (by decide) (-1) (Or.inr rfl)
  obtain ⟨S5, hS5_eq, _, hS5_le⟩ :=
    quarter_tsum_pow_div_sq (a := 10) (b := 5) (by decide) (by decide) (-1) (Or.inr rfl)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg]
    at hS1_eq hS5_eq
  have hre := congrArg Complex.re h0
  rw [eisensteinL_thm51_eq_tsum hq] at hre; dsimp only [q] at hre; rw [hS1_eq, hS5_eq] at hre
  norm_num at hre hS1_ge hS5_le; linarith

/-! ### Part C: Theorem 5.2 & Intermediate Identities (`L437–474`) -/

private lemma eq_4_1_1_neg_qpow_neg_five {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : ℕ}
    (ha5 : a < 5) :
    (∑' n : ℤ, (-(q ^ (10 * n + (a : ℤ)) / (1 + q ^ (10 * n + (a : ℤ))) ^ 2) +
        q ^ (10 * n + 5) / (1 + q ^ (10 * n + 5)) ^ 2)) =
      -(q ^ a * ramanujanF (-(q ^ (5 - a))) (-(q ^ (a + 5))) ^ 2 *
          qPochhammerInf (q ^ 10) (q ^ 10) ^ 6 /
        (ramanujanF (q ^ a) (q ^ (10 - a)) ^ 2 * phi (q ^ 5) ^ 2)) := by
  have h := eq_4_1_1 hq0 hq (neg_ne_zero.mpr (pow_ne_zero a hq0))
    (neg_ne_zero.mpr (pow_ne_zero 5 hq0))
    (neg_zpow_ten_ne_one hq0 hq) (neg_zpow_ten_ne_one hq0 hq)
  have hlhs : (∑' n : ℤ, (-(q ^ a) * q ^ (10 * n) / (1 - -(q ^ a) * q ^ (10 * n)) ^ 2 -
        -(q ^ 5) * q ^ (10 * n) / (1 - -(q ^ 5) * q ^ (10 * n)) ^ 2)) =
      ∑' n : ℤ, (-(q ^ (10 * n + (a : ℤ)) / (1 + q ^ (10 * n + (a : ℤ))) ^ 2) +
        q ^ (10 * n + 5) / (1 + q ^ (10 * n + 5)) ^ 2) := tsum_congr fun n ↦ by
    rw [neg_mul, neg_mul, sub_neg_eq_add, sub_neg_eq_add, neg_div, neg_div, sub_neg_eq_add,
      pow_mul_zpow_ten hq0, pow_mul_zpow_ten hq0, Nat.cast_ofNat]
  have hp5 : q ^ 5 = q ^ a * q ^ (5 - a) := by rw [← pow_add, Nat.add_sub_cancel' ha5.le]
  rw [hlhs, show -(-(q ^ a) * -(q ^ 5)) = -(q ^ (a + 5)) by rw [neg_mul_neg, ← pow_add],
    show -(q ^ 10 / (-(q ^ a) * -(q ^ 5))) = -(q ^ (5 - a)) by
      rw [neg_mul_neg, ← pow_add, pow_ten_div_pow hq0 (by omega)]; congr 2; omega,
    show -(-(q ^ 5) / -(q ^ a)) = -(q ^ (5 - a)) by
      rw [neg_div_neg_eq, hp5, mul_div_cancel_left₀ _ (pow_ne_zero a hq0)],
    show -(-(q ^ a) * q ^ 10 / -(q ^ 5)) = -(q ^ (a + 5)) by
      rw [show q ^ 10 = q ^ 5 * q ^ 5 by ring]; field_simp [pow_ne_zero 5 hq0]; rw [← pow_add],
    neg_neg, show -(q ^ 10 / -(q ^ a)) = q ^ (10 - a) by
      rw [div_neg, neg_neg, pow_ten_div_pow hq0 (by omega)],
    neg_neg, show -(q ^ 10 / -(q ^ 5)) = q ^ 5 by
      rw [div_neg, neg_neg, pow_ten_div_pow hq0 (by decide)],
    ramanujanF_comm (-(q ^ (a + 5))) (-(q ^ (5 - a))), ← phi_def (q ^ 5)] at h; rw [h]; ring

/-- Repaired equation `\eqref{T4.2.1}` (`L448–449`): replacing `-` with `+` in
`(1 / Ω₁² + 1 / Ω₂²)`. -/
theorem eq_T4_2_1 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-(q ^ (2 * n + 2) / (1 + q ^ (2 * n + 2)) ^ 2) +
        q ^ (10 * n + 10) / (1 + q ^ (10 * n + 10)) ^ 2)) +
        2 * ∑' n : ℤ, q ^ (10 * n + 5) / (1 + q ^ (10 * n + 5)) ^ 2 =
      -(q ^ 4 * psi (-(q ^ 5)) ^ 4 * (1 / omega1 q ^ 2 + 1 / omega2 q ^ 2)) := by
  have hq10 := norm_pow_lt_one_e hq (by decide : 10 ≠ 0)
  have hphi5 := phi_ne_zero (norm_pow_lt_one_e hq (by decide : 5 ≠ 0))
  have he2 := eq_4_1_1_neg_qpow_neg_five hq0 hq (a := 2) (by decide)
  have he4 := eq_4_1_1_neg_qpow_neg_five hq0 hq (a := 4) (by decide)
  simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd, pow_one] at he2 he4
  have hs5 := summable_zpow_ten_neg_add hq0 hq 5
  rw [(summable_zpow_ten_neg_add hq0 hq 2).neg.tsum_add hs5, tsum_neg] at he2
  rw [(summable_zpow_ten_neg_add hq0 hq 4).neg.tsum_add hs5, tsum_neg] at he4
  have hrhs2 : -(q ^ 2 * ramanujanF (-(q ^ 3)) (-(q ^ 7)) ^ 2 *
        qPochhammerInf (q ^ 10) (q ^ 10) ^ 6 /
        (ramanujanF (q ^ 2) (q ^ 8) ^ 2 * phi (q ^ 5) ^ 2)) =
      -(q ^ 4 * psi (-(q ^ 5)) ^ 4 / omega2 q ^ 2) := by
    rw [← fSub_eq_qPochhammerInf hq10, omega2_def, ← fSub_ten_pow_six_div_phi_five_sq hq]
    have hf := ramanujanF_pow_ne_zero hq 1 1 (by norm_num) (by norm_num) (a := 2) (b := 8)
      (by decide) (by decide)
    have hfn := ramanujanF_pow_ne_zero hq (-1) (-1) (by norm_num) (by norm_num) (a := 3) (b := 7)
      (by decide) (by decide)
    simp only [one_mul, neg_one_mul] at hf hfn; field_simp [hq0, hf, hfn, hphi5]
  have hrhs4 : -(q ^ 4 * ramanujanF (-q) (-(q ^ 9)) ^ 2 *
        qPochhammerInf (q ^ 10) (q ^ 10) ^ 6 /
        (ramanujanF (q ^ 4) (q ^ 6) ^ 2 * phi (q ^ 5) ^ 2)) =
      -(q ^ 4 * psi (-(q ^ 5)) ^ 4 / omega1 q ^ 2) := by
    rw [← fSub_eq_qPochhammerInf hq10, omega1_def, ← fSub_ten_pow_six_div_phi_five_sq hq]
    have hf := ramanujanF_pow_ne_zero hq 1 1 (by norm_num) (by norm_num) (a := 4) (b := 6)
      (by decide) (by decide)
    have hfn := ramanujanF_pow_ne_zero hq (-1) (-1) (by norm_num) (by norm_num) (a := 1) (b := 9)
      (by decide) (by decide)
    simp only [one_mul, neg_one_mul, pow_one] at hf hfn; field_simp [hf, hfn, hphi5]
  have hnat : (∑' n : ℕ, (-(q ^ (2 * n + 2) / (1 + q ^ (2 * n + 2)) ^ 2) +
        q ^ (10 * n + 10) / (1 + q ^ (10 * n + 10)) ^ 2)) =
      -((∑' n : ℤ, q ^ (10 * n + 2) / (1 + q ^ (10 * n + 2)) ^ 2) +
        (∑' n : ℤ, q ^ (10 * n + 4) / (1 + q ^ (10 * n + 4)) ^ 2)) := by
    rw [congrArg Neg.neg (tsum_zpow_ten_add_two_add_four hq0 hq), ← tsum_neg]
    exact tsum_congr fun _ ↦ by ring
  rw [hnat]; linear_combination he2 + he4 + hrhs2 + hrhs4

/-- Repaired equation `\eqref{T4.2.2}` (`L453`): restoring the leading minus sign on
`-φ(-q⁵)⁴ / 4`. -/
theorem eq_T4_2_2 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' n : ℤ, (-(q ^ (10 * n) / (1 + q ^ (10 * n)) ^ 2) +
        q ^ (10 * n + 5) / (1 + q ^ (10 * n + 5)) ^ 2)) =
      -(phi (-(q ^ 5)) ^ 4 / 4) := by
  have hq5 := norm_pow_lt_one_e hq (by decide : 5 ≠ 0)
  have hq10 := norm_pow_lt_one_e hq (by decide : 10 ≠ 0)
  have h := eq_4_1_1_neg_qpow_neg_five hq0 hq (a := 0) (by decide)
  simp only [Nat.cast_zero, add_zero, pow_zero, one_mul, Nat.sub_zero, zero_add] at h
  rw [h, ← phi_def (-(q ^ 5)), ramanujanF_one_left hq10, ← fSub_eq_qPochhammerInf hq10]
  have hpsi := psi_ne_zero hq10; have hphi5 := phi_ne_zero hq5
  have hf6 := fSub_ten_pow_six_div_four_psi_ten_sq_phi_five_sq hq
  field_simp [hpsi, hphi5] at hf6; rw [hf6]; field_simp [hpsi, hphi5]; ring

/-- Repaired equation `\eqref{T4.2.3}` (`L457–458`): restoring `-1 / 2` and fixing
`-φ(-q⁵)⁴ / 2` to `+φ(-q⁵)⁴ / 2`. -/
theorem eq_T4_2_3 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    -(∑' n : ℕ, q ^ (2 * n + 2) / (1 + q ^ (2 * n + 2)) ^ 2) +
        5 * ∑' n : ℕ, q ^ (10 * n + 10) / (1 + q ^ (10 * n + 10)) ^ 2 =
      -1 / 2 + phi (-(q ^ 5)) ^ 4 / 2 -
        q ^ 4 * psi (-(q ^ 5)) ^ 4 * (1 / omega1 q ^ 2 + 1 / omega2 q ^ 2) := by
  have h1 := eq_T4_2_1 hq0 hq; have h2 := eq_T4_2_2 hq0 hq
  have hsm : ∀ {k : ℕ}, k ≠ 0 →
      Summable fun n : ℕ ↦ q ^ (k * n + k) / (1 + q ^ (k * n + k)) ^ 2 := fun hk ↦
    (summable_pow_div_one_add_sq (norm_pow_lt_one_e hq hk)).congr fun _ ↦ by
      rw [← pow_mul, mul_add, mul_one]
  rw [(hsm two_ne_zero).neg.tsum_add (hsm (by decide : 10 ≠ 0)), tsum_neg] at h1
  rw [((summable_zpow_ten_neg_add hq0 hq 0).neg.congr fun _ ↦ by simp).tsum_add
    (summable_zpow_ten_neg_add hq0 hq 5), tsum_neg] at h2
  linear_combination h1 - 2 * h2 - 2 * tsum_zpow_ten_one_add_eq hq0 hq

/-- Alternating Lambert series identity `\eqref{T4.2.4}` (`L462`). -/
theorem eq_T4_2_4 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n + 1) / (1 + q ^ (n + 1)) ^ 2) =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))) -
        4 * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * q ^ (2 * (n + 1)) / (1 - q ^ (2 * (n + 1))) :=
  tsum_pow_div_one_add_sq_eq_lambert hq

/-- Repaired Eisenstein-series step (`L471`) in Theorem 5.2. -/
theorem eisensteinL_thm52_step {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 / 24 * (eisensteinL_n 2 q - 4 * eisensteinL_n 4 q -
        5 * eisensteinL_n 10 q + 20 * eisensteinL_n 20 q) =
      phi (-(q ^ 5)) ^ 4 / 2 -
        q ^ 4 * psi (-(q ^ 5)) ^ 4 * (1 / omega1 q ^ 2 + 1 / omega2 q ^ 2) := by
  have hstep := eq_T4_2_3 hq0 hq; rw [eisensteinL_thm52_eq_tsum hq]; linear_combination hstep

/-- **Repaired Theorem 5.2** (`L437–443`): replacing `8 - 8 φ(-q^5)^4` with `8 φ(-q^5)^4` and
restoring `16 q^4` in the denominator of the second term inside parentheses via Theorem 3.3. -/
theorem thm52 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    2 / 3 * (eisensteinL_n 2 q - 4 * eisensteinL_n 4 q -
        5 * eisensteinL_n 10 q + 20 * eisensteinL_n 20 q) =
      8 * phi (-(q ^ 5)) ^ 4 - 16 * q ^ 4 * psi (-(q ^ 5)) ^ 4 *
        (phi (-q) ^ 4 / (16 * q ^ 4 * psi (-(q ^ 5)) ^ 4) +
          phi (-(q ^ 5)) ^ 4 / (16 * q ^ 4 * psi (-(q ^ 5)) ^ 4) -
          phi (-q) ^ 2 * phi (-(q ^ 5)) ^ 2 / (8 * q ^ 4 * psi (-(q ^ 5)) ^ 4) +
          2 * phi (-q) * psi (q ^ 5) / (q * phi (-(q ^ 10)) * psi (-q))) := by
  have hstep := eisensteinL_thm52_step hq0 hq
  rw [inv_omega1_sq_add_inv_omega2_sq hq0 hq] at hstep; linear_combination 16 * hstep

/-- Non-vacuity witness for `thm52` at `q = 1 / 4 : ℂ`, proving `q ≠ 0`, `‖q‖ < 1`, the identity,
and that the LHS is nonzero. -/
theorem thm52_witness :
    let q : ℂ := 1 / 4
    q ≠ 0 ∧ ‖q‖ < 1 ∧
      2 / 3 * (eisensteinL_n 2 q - 4 * eisensteinL_n 4 q -
          5 * eisensteinL_n 10 q + 20 * eisensteinL_n 20 q) =
        8 * phi (-(q ^ 5)) ^ 4 - 16 * q ^ 4 * psi (-(q ^ 5)) ^ 4 *
          (phi (-q) ^ 4 / (16 * q ^ 4 * psi (-(q ^ 5)) ^ 4) +
            phi (-(q ^ 5)) ^ 4 / (16 * q ^ 4 * psi (-(q ^ 5)) ^ 4) -
            phi (-q) ^ 2 * phi (-(q ^ 5)) ^ 2 / (8 * q ^ 4 * psi (-(q ^ 5)) ^ 4) +
            2 * phi (-q) * psi (q ^ 5) / (q * phi (-(q ^ 10)) * psi (-q))) ∧
      2 / 3 * (eisensteinL_n 2 q - 4 * eisensteinL_n 4 q -
          5 * eisensteinL_n 10 q + 20 * eisensteinL_n 20 q) ≠ 0 := by
  intro q; have hq0 : q ≠ 0 := by norm_num [q]
  have hq : ‖q‖ < 1 := by norm_num [q]
  refine ⟨hq0, hq, thm52 hq0 hq, fun h0 ↦ ?_⟩
  obtain ⟨S2, hS2_eq, _, hS2_le⟩ :=
    quarter_tsum_pow_div_sq (a := 2) (b := 2) (by decide) (by decide) 1 (Or.inl rfl)
  obtain ⟨S10, hS10_eq, hS10_ge, _⟩ :=
    quarter_tsum_pow_div_sq (a := 10) (b := 10) (by decide) (by decide) 1 (Or.inl rfl)
  simp only [Complex.ofReal_one, one_mul] at hS2_eq hS10_eq
  have hre := congrArg Complex.re h0
  have hmul : ∀ x : ℂ, 2 / 3 * x = 16 * (1 / 24 * x) := fun _ ↦ by ring
  rw [hmul, eisensteinL_thm52_eq_tsum hq] at hre
  dsimp only [q] at hre; rw [hS2_eq, hS10_eq] at hre
  norm_num at hre hS2_le hS10_ge; linarith

/-! ### Part D: Disproofs / Counterexamples of All Section 5 Printed Errata (`q = 1 / 4`) -/

private lemma quarter_ne_zero : (1 / 4 : ℂ) ≠ 0 := by norm_num
private lemma quarter_lt_one : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num

private lemma quarter_phi_pow5_ne_half (h : phi (-((1 / 4 : ℂ) ^ 5)) ^ 4 = 1 / 2) : False := by
  have hre := congrArg Complex.re h; norm_num at hre
  linarith [phi_neg_quarter_pow5_bounds.2, show (1 / 2 : ℝ) < (9 / 10) ^ 4 by norm_num]

/-- Counterexample refuting the printed Theorem 5.1 equation (`L406`, `4 * φ(-q^10)^4` instead of
`2 * φ(-q^10)^4`). -/
theorem erratum_thm51_printed_false :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧
      1 / 24 * (-eisensteinL_n 1 q + eisensteinL_n 2 q +
          5 * eisensteinL_n 5 q - 5 * eisensteinL_n 10 q) ≠
        -(phi (q ^ 5) ^ 4 / 2) + phi (-(q ^ 10)) ^ 4 / 4 *
          (phi q ^ 4 / (4 * phi (-(q ^ 10)) ^ 4) +
            phi (q ^ 5) ^ 4 / (4 * phi (-(q ^ 10)) ^ 4) -
            phi q ^ 2 * phi (q ^ 5) ^ 2 / (4 * phi (-(q ^ 10)) ^ 4) +
            2 * psi q * psi (-(q ^ 5)) / (psi (-q) * psi (q ^ 5))) := by
  refine ⟨1 / 4, quarter_ne_zero, quarter_lt_one, fun hfalse ↦ ?_⟩
  let q : ℂ := 1 / 4
  have hphi10 : phi (-(q ^ 10)) ≠ 0 :=
    phi_neg_ne_zero (norm_pow_lt_one_e quarter_lt_one (by decide : 10 ≠ 0))
  have hsub : phi (-(q ^ 10)) ^ 4 / 4 *
        (phi q ^ 2 * phi (q ^ 5) ^ 2 / (2 * phi (-(q ^ 10)) ^ 4) -
          phi q ^ 2 * phi (q ^ 5) ^ 2 / (4 * phi (-(q ^ 10)) ^ 4)) = 0 := by
    linear_combination thm51 quarter_lt_one - hfalse
  have hq0 : phi q ^ 2 * phi (q ^ 5) ^ 2 / 16 = 0 := by
    rw [← hsub]; field_simp [hphi10]; ring
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 (phi_ne_zero quarter_lt_one))
    (pow_ne_zero 2 (phi_ne_zero (norm_pow_lt_one_e quarter_lt_one (by decide : 5 ≠ 0)))))
    (by norm_num) hq0

/-- Counterexample refuting printed `L427` in the proof of Theorem 5.1, where the weight `n` is
dropped in the last two Lambert sums. -/
theorem erratum_thm51_l427_printed_false :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧
      (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (m + 1) / (1 - q ^ (m + 1))) -
          (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (2 * (m + 1)) / (1 - q ^ (2 * (m + 1)))) -
          5 * (∑' m : ℕ, q ^ (5 * (m + 1)) / (1 - q ^ (5 * (m + 1)))) +
          5 * (∑' m : ℕ, q ^ (10 * (m + 1)) / (1 - q ^ (10 * (m + 1)))) ≠
        -(phi (q ^ 5) ^ 4 / 2) + phi (-(q ^ 10)) ^ 4 / 4 * (gamma1 q ^ 2 + gamma2 q ^ 2) := by
  refine ⟨1 / 4, quarter_ne_zero, quarter_lt_one, fun hfalse ↦ ?_⟩
  let q : ℂ := 1 / 4
  have htrue := tsum_odd_sub_five_tsum_eq quarter_lt_one
  have h5 :=
    tsum_odd_pow_div_one_sub_sq_eq_sub (norm_pow_lt_one_e quarter_lt_one (by decide : 5 ≠ 0))
  simp_rw [← pow_mul, show ∀ n : ℕ, 5 * (2 * n + 1) = 10 * n + 5 by intro; ring,
    show ∀ m : ℕ, 5 * (2 * (m + 1)) = 10 * (m + 1) by intro; ring] at h5
  rw [tsum_odd_pow_div_one_sub_sq_eq_sub quarter_lt_one, h5] at htrue
  have hdiff : 5 * ((∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (5 * (m + 1)) / (1 - q ^ (5 * (m + 1)))) -
        (∑' m : ℕ, q ^ (5 * (m + 1)) / (1 - q ^ (5 * (m + 1)))) -
        ((∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (10 * (m + 1)) / (1 - q ^ (10 * (m + 1)))) -
          ∑' m : ℕ, q ^ (10 * (m + 1)) / (1 - q ^ (10 * (m + 1))))) = 0 := by
    linear_combination hfalse - htrue
  have hs : ∀ {k : ℕ}, k ≠ 0 → Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℂ) * q ^ (k * (m + 1)) / (1 - q ^ (k * (m + 1))) := fun hk ↦
    (summable_eisensteinL_term (norm_pow_lt_one_e quarter_lt_one hk)).congr fun m ↦ by
      rw [← pow_mul]
  have hsu : ∀ {k : ℕ}, k ≠ 0 → Summable fun m : ℕ ↦
      q ^ (k * (m + 1)) / (1 - q ^ (k * (m + 1))) := fun hk ↦
    (hs hk).norm.of_norm_bounded fun m ↦ by
      rw [norm_div, norm_div, norm_mul, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _)
        (by exact_mod_cast Nat.succ_pos m)) (norm_nonneg _)
  have hs5 := hs (by decide : 5 ≠ 0); have hs10 := hs (by decide : 10 ≠ 0)
  have hs5' := hsu (by decide : 5 ≠ 0); have hs10' := hsu (by decide : 10 ≠ 0)
  rw [← hs5.tsum_sub hs5', ← hs10.tsum_sub hs10',
    ← (hs5.sub hs5').tsum_sub (hs10.sub hs10')] at hdiff
  let d : ℕ → ℝ := fun m ↦
    (m : ℝ) * ((1 / 4 : ℝ) ^ (5 * (m + 1)) / (1 - (1 / 4 : ℝ) ^ (10 * (m + 1))))
  have hterm : (fun m : ℕ ↦
      ((m + 1 : ℕ) : ℂ) * q ^ (5 * (m + 1)) / (1 - q ^ (5 * (m + 1))) -
        q ^ (5 * (m + 1)) / (1 - q ^ (5 * (m + 1))) -
        (((m + 1 : ℕ) : ℂ) * q ^ (10 * (m + 1)) / (1 - q ^ (10 * (m + 1))) -
          q ^ (10 * (m + 1)) / (1 - q ^ (10 * (m + 1))))) = fun m ↦ ((d m : ℝ) : ℂ) := by
    ext m
    have hne : ∀ {k : ℕ}, k ≠ 0 → 1 - q ^ (k * (m + 1)) ≠ 0 := fun hk h1 ↦ by
      have hlt := norm_pow_lt_one_e quarter_lt_one (mul_ne_zero hk (Nat.succ_ne_zero m))
      rw [← sub_eq_zero.mp h1, norm_one] at hlt; exact hlt.false
    have hne5 := hne (by decide : 5 ≠ 0); have hne10 := hne (by decide : 10 ≠ 0)
    have hsq : q ^ (10 * (m + 1)) = (q ^ (5 * (m + 1))) ^ 2 := by rw [← pow_mul]; ring
    rw [show ((d m : ℝ) : ℂ) = (m : ℂ) * (q ^ (5 * (m + 1)) / (1 - q ^ (10 * (m + 1)))) by
      simp only [d, q]; push_cast; rfl]
    push_cast; rw [hsq] at hne10 ⊢; field_simp [hne5, hne10]; ring
  have hd_sum : Summable d :=
    Complex.summable_ofReal.mp (hterm ▸ (hs5.sub hs5').sub (hs10.sub hs10'))
  rw [hterm, ← Complex.ofReal_tsum] at hdiff
  have hd_nn : ∀ m : ℕ, 0 ≤ d m := fun m ↦ mul_nonneg (Nat.cast_nonneg m) <| div_nonneg
    (by positivity) (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))).le
  have hlt : 0 < ∑' m : ℕ, d m :=
    (by norm_num [d] : 0 < d 1).trans_le (hd_sum.le_tsum 1 fun m _ ↦ hd_nn m)
  have hre := congrArg Complex.re hdiff; norm_num at hre; linarith

/-- Counterexample refuting printed `\eqref{T4.2.1}` (`L449`), `1/Ω₁² - 1/Ω₂²`. -/
theorem erratum_t421_printed_false :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧
      (∑' n : ℕ, (-(q ^ (2 * n + 2) / (1 + q ^ (2 * n + 2)) ^ 2) +
          q ^ (10 * n + 10) / (1 + q ^ (10 * n + 10)) ^ 2)) +
          2 * ∑' n : ℤ, q ^ (10 * n + 5) / (1 + q ^ (10 * n + 5)) ^ 2 ≠
        -(q ^ 4 * psi (-(q ^ 5)) ^ 4 * (1 / omega1 q ^ 2 - 1 / omega2 q ^ 2)) := by
  refine ⟨1 / 4, quarter_ne_zero, quarter_lt_one, fun hfalse ↦ ?_⟩
  have hdiff : 2 * (1 / 4 : ℂ) ^ 4 * psi (-((1 / 4 : ℂ) ^ 5)) ^ 4 /
      omega2 (1 / 4 : ℂ) ^ 2 = 0 := by
    linear_combination eq_T4_2_1 quarter_ne_zero quarter_lt_one - hfalse
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 quarter_ne_zero))
    (pow_ne_zero 4 (psi_neg_ne_zero (norm_pow_lt_one_e quarter_lt_one (by decide : 5 ≠ 0)))))
    (pow_ne_zero 2 (omega2_ne_zero quarter_ne_zero quarter_lt_one)) hdiff

/-- Counterexample refuting printed `\eqref{T4.2.2}` (`L453`), `+φ(-q⁵)⁴ / 4`. -/
theorem erratum_t422_printed_false :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧
      (∑' n : ℤ, (-(q ^ (10 * n) / (1 + q ^ (10 * n)) ^ 2) +
          q ^ (10 * n + 5) / (1 + q ^ (10 * n + 5)) ^ 2)) ≠
        phi (-(q ^ 5)) ^ 4 / 4 := by
  refine ⟨1 / 4, quarter_ne_zero, quarter_lt_one, fun hfalse ↦ ?_⟩
  have hdiff : phi (-((1 / 4 : ℂ) ^ 5)) ^ 4 / 2 = 0 := by
    linear_combination eq_T4_2_2 quarter_ne_zero quarter_lt_one - hfalse
  exact div_ne_zero (pow_ne_zero 4
    (phi_neg_ne_zero (norm_pow_lt_one_e quarter_lt_one (by decide : 5 ≠ 0)))) (by norm_num) hdiff

/-- Counterexample refuting printed `\eqref{T4.2.3}` (`L458`), omitting `-1 / 2` and flipping
`+φ(-q⁵)⁴ / 2`. -/
theorem erratum_t423_printed_false :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧
      -(∑' n : ℕ, q ^ (2 * n + 2) / (1 + q ^ (2 * n + 2)) ^ 2) +
          5 * ∑' n : ℕ, q ^ (10 * n + 10) / (1 + q ^ (10 * n + 10)) ^ 2 ≠
        -(phi (-(q ^ 5)) ^ 4 / 2) -
          q ^ 4 * psi (-(q ^ 5)) ^ 4 * (1 / omega1 q ^ 2 + 1 / omega2 q ^ 2) := by
  refine ⟨1 / 4, quarter_ne_zero, quarter_lt_one, fun hfalse ↦ ?_⟩
  exact quarter_phi_pow5_ne_half
    (by linear_combination hfalse - eq_T4_2_3 quarter_ne_zero quarter_lt_one)

/-- Counterexample refuting printed `L466` in the proof of Theorem 5.2. -/
theorem erratum_t423_l466_printed_false :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧
      -(∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (2 * (m + 1)) / (1 - q ^ (2 * (m + 1)))) +
          4 * (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (4 * (m + 1)) / (1 - q ^ (4 * (m + 1)))) +
          9 * (∑' m : ℕ, q ^ (10 * (m + 1)) / (1 - q ^ (10 * (m + 1)))) -
          20 * (∑' m : ℕ, q ^ (20 * (m + 1)) / (1 - q ^ (20 * (m + 1)))) ≠
        -(phi (-(q ^ 5)) ^ 4 / 2) -
          q ^ 4 * psi (-(q ^ 5)) ^ 4 * (1 / omega1 q ^ 2 + 1 / omega2 q ^ 2) := by
  refine ⟨1 / 4, quarter_ne_zero, quarter_lt_one, fun hfalse ↦ ?_⟩
  let q : ℂ := 1 / 4
  have htrue := eq_T4_2_3 quarter_ne_zero quarter_lt_one
  rw [tsum_pow_add_sq_lambert_mul quarter_lt_one (k := 2) two_ne_zero,
    tsum_pow_add_sq_lambert_mul quarter_lt_one (k := 10) (by decide : 10 ≠ 0)] at htrue
  have hdiff : 9 * (∑' m : ℕ, q ^ (10 * (m + 1)) / (1 - q ^ (10 * (m + 1)))) -
        20 * (∑' m : ℕ, q ^ (20 * (m + 1)) / (1 - q ^ (20 * (m + 1)))) -
        5 * (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (10 * (m + 1)) / (1 - q ^ (10 * (m + 1)))) +
        20 * (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (20 * (m + 1)) / (1 - q ^ (20 * (m + 1)))) =
      1 / 2 - phi (-(q ^ 5)) ^ 4 := by linear_combination hfalse - htrue
  have hb10 := quarter_lambert_norm_le (k := 10) (by decide)
  have hb20 := quarter_lambert_norm_le (k := 20) (by decide)
  have hnorm_lhs := (congrArg norm hdiff).symm.le.trans (norm_comb4_le _ _ _ _)
  have h1 := (neg_le_abs _).trans (Complex.abs_re_le_norm ((1 / 2 : ℂ) - phi (-(q ^ 5)) ^ 4))
  rw [Complex.sub_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num] at h1
  dsimp only [q] at hnorm_lhs h1
  linarith [hb10.1, hb10.2, hb20.1, hb20.2, phi_neg_quarter_pow5_bounds.2,
    show (1 / 10 : ℝ) < (9 / 10 : ℝ) ^ 4 - 1 / 2 by norm_num]

/-- Counterexample refuting printed `L471` in the proof of Theorem 5.2 (`1/2 - φ(-q⁵)⁴/2`). -/
theorem erratum_t423_l471_printed_false :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧
      1 / 24 * (eisensteinL_n 2 q - 4 * eisensteinL_n 4 q -
          5 * eisensteinL_n 10 q + 20 * eisensteinL_n 20 q) ≠
        1 / 2 - phi (-(q ^ 5)) ^ 4 / 2 -
          q ^ 4 * psi (-(q ^ 5)) ^ 4 * (1 / omega1 q ^ 2 + 1 / omega2 q ^ 2) := by
  refine ⟨1 / 4, quarter_ne_zero, quarter_lt_one, fun hfalse ↦ ?_⟩
  exact quarter_phi_pow5_ne_half
    (by linear_combination hfalse - eisensteinL_thm52_step quarter_ne_zero quarter_lt_one)

/-- Counterexample refuting printed Theorem 5.2 (`L439–441`), which prints `8 - 8 φ(-q⁵)⁴` and
omits `16 q⁴` from the denominator of the second term inside parentheses. -/
theorem erratum_thm52_printed_false :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧
      2 / 3 * (eisensteinL_n 2 q - 4 * eisensteinL_n 4 q -
          5 * eisensteinL_n 10 q + 20 * eisensteinL_n 20 q) ≠
        8 - 8 * phi (-(q ^ 5)) ^ 4 - 16 * q ^ 4 * psi (-(q ^ 5)) ^ 4 *
          (phi (-q) ^ 4 / (16 * q ^ 4 * psi (-(q ^ 5)) ^ 4) +
            phi (-(q ^ 5)) ^ 4 / psi (-(q ^ 5)) ^ 4 -
            phi (-q) ^ 2 * phi (-(q ^ 5)) ^ 2 / (8 * q ^ 4 * psi (-(q ^ 5)) ^ 4) +
            2 * phi (-q) * psi (q ^ 5) / (q * phi (-(q ^ 10)) * psi (-q))) := by
  refine ⟨1 / 4, quarter_ne_zero, quarter_lt_one, fun hfalse ↦ ?_⟩
  let q : ℂ := 1 / 4
  have hq0 : q ≠ 0 := quarter_ne_zero
  have hpsi5 : psi (-(q ^ 5)) ≠ 0 :=
    psi_neg_ne_zero (norm_pow_lt_one_e quarter_lt_one (by decide : 5 ≠ 0))
  have hcancel : 16 * q ^ 4 * psi (-(q ^ 5)) ^ 4 *
        (phi (-(q ^ 5)) ^ 4 / psi (-(q ^ 5)) ^ 4 -
          phi (-(q ^ 5)) ^ 4 / (16 * q ^ 4 * psi (-(q ^ 5)) ^ 4)) =
      (16 * q ^ 4 - 1) * phi (-(q ^ 5)) ^ 4 := by field_simp [hq0, hpsi5]
  have h0 : 8 - 16 * phi (-(q ^ 5)) ^ 4 - 16 * q ^ 4 * psi (-(q ^ 5)) ^ 4 *
        (phi (-(q ^ 5)) ^ 4 / psi (-(q ^ 5)) ^ 4 -
          phi (-(q ^ 5)) ^ 4 / (16 * q ^ 4 * psi (-(q ^ 5)) ^ 4)) = 0 := by
    linear_combination thm52 quarter_ne_zero quarter_lt_one - hfalse
  rw [hcancel] at h0
  have hre := congrArg Complex.re (show (15 + 16 * q ^ 4) * phi (-(q ^ 5)) ^ 4 = 8 by
    linear_combination -h0)
  have hc : 15 + 16 * q ^ 4 = (((15 + 16 * (1 / 4 : ℝ) ^ 4 : ℝ) : ℝ) : ℂ) := by norm_num [q]
  rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    phi_neg_quarter_pow5_bounds.1, mul_zero, sub_zero] at hre
  norm_num at hre; nlinarith [phi_neg_quarter_pow5_bounds.2]

end Papers.arxiv_2604_22267
