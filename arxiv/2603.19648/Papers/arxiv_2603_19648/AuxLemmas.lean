module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, Anuj Yadav, Ayfer Ozgur,
   Nicholas Bambos, "Heavy-Tailed and Long-Range Dependent Noise in Stochastic Approximation: A
   Finite-Time Analysis", arXiv:2603.19648 (v1), https://arxiv.org/abs/2603.19648. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Auxiliary Recursion and Scalar Inequalities

Auxiliary product and weighted-sum decay lemmas used in the finite-time analysis of stochastic
approximation, together with elementary scalar real-power and telescoping inequalities.

## Main declarations

* `Papers.arxiv_2603_19648.aux_prod_le`: harmonic-decay product bound
  `∏_{i=0}^{k-1} (1 - a * φ_i) ≤ K₀ / (k + K₀)`.
* `Papers.arxiv_2603_19648.aux_sum_prod_le`: inductive weighted-sum decay bound
  for `e ∈ (1, 2]`.
* `Papers.arxiv_2603_19648.add_rpow_le_two_mul_rpow`: `(a + b) ^ q ≤ 2 * (a ^ q + b ^ q)`
  for `q ∈ [1, 2]`.
* `Papers.arxiv_2603_19648.add_rpow_le_three_term`:
  `(b + c) ^ p ≤ b ^ p + 2 * b ^ (p - 1) * c + c ^ p` for `p ∈ (1, 2)`.
* `Papers.arxiv_2603_19648.rpow_sub_one_mul_le_young`: Young's inequality decoupling
  `u ^ (p - 1) * v`.
* `Papers.arxiv_2603_19648.sum_one_add_rpow_neg_le`: telescoping bound for
  `∑_{h=1}^{k-1} (1 + h) ^ (-δ)`.

## Source correspondence

* Lemma 5 (`main.tex:789-807`, `arXiv:2603.19648v1`):
  `Papers.arxiv_2603_19648.aux_prod_le` (with explicit `0 < a` and `0 < K₀`; see
  `README.md#formalization-notes`).
* Lemma 6 (`main.tex:809-837`, `arXiv:2603.19648v1`):
  `Papers.arxiv_2603_19648.aux_sum_prod_le`.
-/

public section

namespace Papers.arxiv_2603_19648

open Finset Set

/-! ### Auxiliary Product and Sum-Product Decay Lemmas -/

/-- Harmonic product decay bound: if `0 < a`, `0 < K₀`, `1 / a < phi`, and
`a * (phi / (i + K₀)) ≤ 1` for all `i : ℕ`, then
`∏ i ∈ Finset.range k, (1 - a * (phi / (i + K₀))) ≤ K₀ / (k + K₀)`. -/
theorem aux_prod_le {a phi K₀ : ℝ} (ha : 0 < a) (hK₀ : 0 < K₀)
    (haphi : 1 / a < phi)
    (hle : ∀ i : ℕ, a * (phi / ((i : ℝ) + K₀)) ≤ 1) (k : ℕ) :
    ∏ i ∈ Finset.range k, (1 - a * (phi / ((i : ℝ) + K₀))) ≤ K₀ / ((k : ℝ) + K₀) := by
  have hphi : 0 < phi := lt_trans (one_div_pos.mpr ha) haphi
  have hterm_nn : ∀ i : ℕ, 0 ≤ 1 - a * (phi / ((i : ℝ) + K₀)) := fun i ↦ sub_nonneg.mpr (hle i)
  have hprod_le_exp_range : ∀ m : ℕ,
      ∏ i ∈ Finset.range m, (1 - a * (phi / ((i : ℝ) + K₀))) ≤
        ∏ i ∈ Finset.range m, Real.exp (-(a * (phi / ((i : ℝ) + K₀)))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      refine mul_le_mul ih ?_ (hterm_nn m) (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
      linarith [Real.add_one_le_exp (-(a * (phi / ((m : ℝ) + K₀))))]
  have hprod_le_exp :
      ∏ i ∈ Finset.range k, (1 - a * (phi / ((i : ℝ) + K₀))) ≤
        Real.exp (-∑ i ∈ Finset.range k, a * (phi / ((i : ℝ) + K₀))) := by
    calc
      ∏ i ∈ Finset.range k, (1 - a * (phi / ((i : ℝ) + K₀)))
        ≤ ∏ i ∈ Finset.range k, Real.exp (-(a * (phi / ((i : ℝ) + K₀)))) :=
          hprod_le_exp_range k
      _ = Real.exp (-∑ i ∈ Finset.range k, a * (phi / ((i : ℝ) + K₀))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have haphi_gt : 1 < a * phi := by
    rwa [div_lt_iff₀ ha, mul_comm] at haphi
  have hsum_ge :
      ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + K₀) ≤
        ∑ i ∈ Finset.range k, a * (phi / ((i : ℝ) + K₀)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_pos : 0 < (i : ℝ) + K₀ := by positivity
    rw [mul_div_assoc', one_div]
    calc
      ((i : ℝ) + K₀)⁻¹ = 1 * ((i : ℝ) + K₀)⁻¹ := (one_mul _).symm
      _ ≤ (a * phi) * ((i : ℝ) + K₀)⁻¹ :=
          mul_le_mul_of_nonneg_right haphi_gt.le (inv_nonneg.mpr hi_pos.le)
      _ = a * phi / ((i : ℝ) + K₀) := (div_eq_mul_inv _ _).symm
  have hlog_le :
      Real.log (((k : ℝ) + K₀) / K₀) ≤ ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + K₀) := by
    have hstep : ∀ i : ℕ,
        Real.log (((i + 1 : ℕ) : ℝ) + K₀) - Real.log ((i : ℝ) + K₀) ≤ 1 / ((i : ℝ) + K₀) := by
      intro i
      have hi_pos : 0 < (i : ℝ) + K₀ := by positivity
      have hi1_pos : 0 < ((i + 1 : ℕ) : ℝ) + K₀ := by positivity
      rw [← Real.log_div hi1_pos.ne' hi_pos.ne']
      have hdiv : (((i + 1 : ℕ) : ℝ) + K₀) / ((i : ℝ) + K₀) = 1 + 1 / ((i : ℝ) + K₀) := by
        push_cast; field_simp [hi_pos.ne']; ring
      rw [hdiv]
      have hle1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((i : ℝ) + K₀))
      linarith
    have hsum_log :
        ∑ i ∈ Finset.range k,
            (Real.log (((i + 1 : ℕ) : ℝ) + K₀) - Real.log ((i : ℝ) + K₀)) ≤
          ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + K₀) :=
      Finset.sum_le_sum fun i _ ↦ hstep i
    rw [Finset.sum_range_sub (fun i : ℕ ↦ Real.log ((i : ℝ) + K₀)) k, Nat.cast_zero, zero_add,
      ← Real.log_div (by positivity) hK₀.ne'] at hsum_log
    exact hsum_log
  have hexp_le :
      Real.exp (-∑ i ∈ Finset.range k, a * (phi / ((i : ℝ) + K₀))) ≤ K₀ / ((k : ℝ) + K₀) := by
    have hk_pos : 0 < (k : ℝ) + K₀ := by positivity
    calc
      Real.exp (-∑ i ∈ Finset.range k, a * (phi / ((i : ℝ) + K₀)))
        ≤ Real.exp (-Real.log (((k : ℝ) + K₀) / K₀)) := by
          exact Real.exp_le_exp.mpr (neg_le_neg (hlog_le.trans hsum_ge))
      _ = (((k : ℝ) + K₀) / K₀)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (div_pos hk_pos hK₀)]
      _ = K₀ / ((k : ℝ) + K₀) := inv_div _ _
  exact hprod_le_exp.trans hexp_le

/-- Weighted sum-product decay bound for `1 < e`: if `0 < phi, K, eps, a`,
`2 * (e - 1) / a ≤ phi`, and `a * (phi / (i + K)) ≤ 1` for all `i : ℕ`, then
`∑_{i=0}^{k-1} ε_i ∏_{j=i+1}^{k-1} (1 - φ_j * a) ≤ (2 / a) * (ε_k / φ_k)`. -/
theorem aux_sum_prod_le {phi K eps e a : ℝ} (hphi : 0 < phi) (hK : 0 < K) (heps : 0 < eps)
    (he₁ : 1 < e) (ha : 0 < a) (hcond : 2 * (e - 1) / a ≤ phi)
    (hle : ∀ i : ℕ, a * (phi / ((i : ℝ) + K)) ≤ 1) (k : ℕ) :
    ∑ i ∈ Finset.range k,
        (eps / ((i : ℝ) + K) ^ e) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - (phi / ((j : ℝ) + K)) * a) ≤
      (2 / a) * ((eps / ((k : ℝ) + K) ^ e) / (phi / ((k : ℝ) + K))) := by
  let φ : ℕ → ℝ := fun n ↦ phi / ((n : ℝ) + K)
  let ε : ℕ → ℝ := fun n ↦ eps / ((n : ℝ) + K) ^ e
  let s : ℕ → ℝ := fun n ↦
    ∑ i ∈ Finset.range n, ε i * ∏ j ∈ Finset.Ico (i + 1) n, (1 - φ j * a)
  change s k ≤ (2 / a) * (ε k / φ k)
  have hs_zero : s 0 = 0 := by simp [s]
  have hs_succ : ∀ n : ℕ, s (n + 1) = (1 - φ n * a) * s n + ε n := by
    intro n
    dsimp only [s]
    rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    rw [Finset.prod_Ico_succ_top (by omega)]
    ring
  have hstep_diff : ∀ n : ℕ,
      ε (n + 1) / φ (n + 1) - ε n / φ n ≥ -((e - 1) / eps) * ε n * (eps / phi) := by
    intro n
    have hn_pos : 0 < (n : ℝ) + K := by positivity
    have hratio : ∀ m : ℕ, ε m / φ m = (eps / phi) * (((m : ℝ) + K) ^ (-(e - 1))) := by
      intro m
      have hm_pos : 0 < (m : ℝ) + K := by positivity
      have hpow : ((m : ℝ) + K) ^ e = ((m : ℝ) + K) ^ (e - 1) * ((m : ℝ) + K) := by
        conv_lhs => rw [show e = (e - 1) + 1 by ring]
        rw [Real.rpow_add hm_pos, Real.rpow_one]
      dsimp only [ε, φ]
      rw [div_div_div_eq, hpow, Real.rpow_neg hm_pos.le]
      field_simp [hm_pos.ne', hphi.ne', (Real.rpow_pos_of_pos hm_pos (e - 1)).ne']
    rw [hratio (n + 1), hratio n, ← mul_sub]
    have h1_add : (((n + 1 : ℕ) : ℝ) + K) = ((n : ℝ) + K) * (1 + 1 / ((n : ℝ) + K)) := by
      push_cast; field_simp [hn_pos.ne']; ring
    have hpow_le :
        (1 + 1 / ((n : ℝ) + K)) ^ (-(e - 1)) ≥ 1 - (e - 1) / ((n : ℝ) + K) := by
      have hexp1 : 1 + 1 / ((n : ℝ) + K) ≤ Real.exp (1 / ((n : ℝ) + K)) := by
        linarith [Real.add_one_le_exp (1 / ((n : ℝ) + K))]
      have hrpow_ge :
          (Real.exp (1 / ((n : ℝ) + K))) ^ (-(e - 1)) ≤
            (1 + 1 / ((n : ℝ) + K)) ^ (-(e - 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hexp1 (by linarith)
      rw [← Real.exp_mul, show 1 / ((n : ℝ) + K) * -(e - 1) = -((e - 1) / ((n : ℝ) + K)) by ring]
        at hrpow_ge
      have hexp2 : 1 - (e - 1) / ((n : ℝ) + K) ≤ Real.exp (-((e - 1) / ((n : ℝ) + K))) := by
        linarith [Real.add_one_le_exp (-((e - 1) / ((n : ℝ) + K)))]
      exact hexp2.trans hrpow_ge
    have hdiff_pow :
        (((n + 1 : ℕ) : ℝ) + K) ^ (-(e - 1)) - ((n : ℝ) + K) ^ (-(e - 1)) ≥
          -((e - 1) / ((n : ℝ) + K) ^ e) := by
      rw [h1_add, Real.mul_rpow hn_pos.le (by positivity)]
      have hr :
          ((n : ℝ) + K) ^ (-(e - 1)) * (1 + 1 / ((n : ℝ) + K)) ^ (-(e - 1)) -
              ((n : ℝ) + K) ^ (-(e - 1)) ≥
            ((n : ℝ) + K) ^ (-(e - 1)) * (1 - (e - 1) / ((n : ℝ) + K)) -
              ((n : ℝ) + K) ^ (-(e - 1)) := by
        have := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hn_pos.le (-(e - 1)))
        linarith
      have hsimp :
          ((n : ℝ) + K) ^ (-(e - 1)) * (1 - (e - 1) / ((n : ℝ) + K)) -
              ((n : ℝ) + K) ^ (-(e - 1)) =
            -((e - 1) / ((n : ℝ) + K) ^ e) := by
        rw [Real.rpow_neg hn_pos.le]
        have hpow_e : ((n : ℝ) + K) ^ e = ((n : ℝ) + K) ^ (e - 1) * ((n : ℝ) + K) := by
          conv_lhs => rw [show e = (e - 1) + 1 by ring]
          rw [Real.rpow_add hn_pos, Real.rpow_one]
        rw [hpow_e]
        field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (e - 1)).ne']
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_pow (div_pos heps hphi).le
    have heq : (eps / phi) * (-((e - 1) / ((n : ℝ) + K) ^ e)) =
        -((e - 1) / eps) * ε n * (eps / phi) := by
      dsimp only [ε]; field_simp [heps.ne']
    linarith
  induction k with
  | zero =>
    rw [hs_zero]
    dsimp only [ε, φ]
    rw [Nat.cast_zero, zero_add]
    positivity
  | succ k ih =>
    have h1_sub_nn : 0 ≤ 1 - φ k * a := by
      have hk := hle k
      dsimp only [φ] at hk ⊢
      linarith
    have hstep1 : s (k + 1) ≤ (1 - φ k * a) * ((2 / a) * (ε k / φ k)) + ε k := by
      rw [hs_succ]
      gcongr
    have hφ_ne : φ k ≠ 0 := by dsimp only [φ]; positivity
    have hstep2 :
        (1 - φ k * a) * ((2 / a) * (ε k / φ k)) + ε k =
          (2 / a) * (ε k / φ k) - ε k := by
      field_simp [ha.ne', hφ_ne]
      ring
    have hdiff := hstep_diff k
    have hgap : (2 / a) * (ε (k + 1) / φ (k + 1) - ε k / φ k) + ε k ≥ 0 := by
      have hmul := mul_le_mul_of_nonneg_left hdiff (div_pos zero_lt_two ha).le
      have hsimp :
          (2 / a) * (-((e - 1) / eps) * ε k * (eps / phi)) + ε k =
            ε k * (1 - 2 * (e - 1) / (a * phi)) := by
        field_simp [ha.ne', hphi.ne', heps.ne']; ring
      have hcond' : 2 * (e - 1) / (a * phi) ≤ 1 := by
        rw [div_le_one (mul_pos ha hphi)]
        rw [div_le_iff₀ ha] at hcond
        linarith
      have hε_nn : 0 ≤ ε k := by dsimp only [ε]; positivity
      have hge0 : 0 ≤ ε k * (1 - 2 * (e - 1) / (a * phi)) :=
        mul_nonneg hε_nn (sub_nonneg.mpr hcond')
      linarith
    linarith

/-- Simplified power form of `aux_sum_prod_le`:
`∑_{i=0}^{k-1} ε_i ∏_{j=i+1}^{k-1} (1 - φ_j * a) ≤ (2 * eps / (a * phi)) / (k + K) ^ (e - 1)`. -/
theorem aux_sum_prod_le' {phi K eps e a : ℝ} (hphi : 0 < phi) (hK : 0 < K) (heps : 0 < eps)
    (he₁ : 1 < e) (ha : 0 < a) (hcond : 2 * (e - 1) / a ≤ phi)
    (hle : ∀ i : ℕ, a * (phi / ((i : ℝ) + K)) ≤ 1) (k : ℕ) :
    ∑ i ∈ Finset.range k,
        (eps / ((i : ℝ) + K) ^ e) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - (phi / ((j : ℝ) + K)) * a) ≤
      (2 * eps / (a * phi)) / ((k : ℝ) + K) ^ (e - 1) := by
  have h := aux_sum_prod_le hphi hK heps he₁ ha hcond hle k
  have hk_pos : 0 < (k : ℝ) + K := by positivity
  have hpow : ((k : ℝ) + K) ^ e = ((k : ℝ) + K) ^ (e - 1) * ((k : ℝ) + K) := by
    conv_lhs => rw [show e = (e - 1) + 1 by ring]
    rw [Real.rpow_add hk_pos, Real.rpow_one]
  refine h.trans_eq ?_
  rw [hpow]
  field_simp [ha.ne', hphi.ne', hk_pos.ne', (Real.rpow_pos_of_pos hk_pos (e - 1)).ne']

/-! ### Elementary Scalar Real-Power and Telescoping Bounds -/

/-- Convexity bound `(a + b) ^ q ≤ 2 * (a ^ q + b ^ q)` for `1 ≤ q ≤ 2` and `a, b ≥ 0`. -/
theorem add_rpow_le_two_mul_rpow {q a b : ℝ} (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ q ≤ 2 * (a ^ q + b ^ q) := by
  have hconv := (convexOn_rpow hq₁).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hhalf : ((1 / 2 : ℝ) * a + 1 / 2 * b) ^ q = (a + b) ^ q / (2 : ℝ) ^ q := by
    rw [show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring,
      Real.div_rpow (add_nonneg ha hb) zero_le_two]
  rw [hhalf] at hconv
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos two_pos q
  have hmul := mul_le_mul_of_nonneg_left hconv h2q_pos.le
  rw [mul_div_cancel₀ _ h2q_pos.ne'] at hmul
  have h2qm1 : (2 : ℝ) ^ q * (1 / 2 : ℝ) = (2 : ℝ) ^ (q - 1) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    ring_nf
  have hpow_le : (2 : ℝ) ^ (q - 1) ≤ 2 := by
    calc
      (2 : ℝ) ^ (q - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  have hrhs_nn : 0 ≤ a ^ q + b ^ q := add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q)
  calc
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (1 / 2 * a ^ q + 1 / 2 * b ^ q) := hmul
    _ = (2 : ℝ) ^ (q - 1) * (a ^ q + b ^ q) := by rw [← h2qm1]; ring
    _ ≤ 2 * (a ^ q + b ^ q) := mul_le_mul_of_nonneg_right hpow_le hrhs_nn

/-- Subadditive derivative bound `(b + c) ^ p ≤ b ^ p + 2 * b ^ (p - 1) * c + c ^ p` for
`1 < p < 2` and `b, c ≥ 0`. -/
theorem add_rpow_le_three_term {p b c : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (b + c) ^ p ≤ b ^ p + 2 * b ^ (p - 1) * c + c ^ p := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · let g : ℝ → ℝ := fun t ↦ b ^ p + p * b ^ (p - 1) * t + t ^ p - (b + t) ^ p
    have hg_cont : ContinuousOn g (Ici 0) := by
      have h1 : Continuous (fun t : ℝ ↦ b ^ p + p * b ^ (p - 1) * t + t ^ p) :=
        (continuous_const.add (continuous_const.mul continuous_id)).add
          (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
      have h2 : Continuous (fun t : ℝ ↦ (b + t) ^ p) :=
        (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
      exact (h1.sub h2).continuousOn
    have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g
        (p * (b ^ (p - 1) + t ^ (p - 1) - (b + t) ^ (p - 1))) t := fun t ht ↦ by
      have ht0 : t ≠ 0 := ne_of_gt ht
      have hbt0 : b + t ≠ 0 := by linarith [mem_Ioi.mp ht]
      have hd1 : HasDerivAt (fun s : ℝ ↦ b ^ p + p * b ^ (p - 1) * s) (p * b ^ (p - 1)) t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (p * b ^ (p - 1))).const_add _
      have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0)
      have hid : HasDerivAt (fun s : ℝ ↦ b + s) 1 t := (hasDerivAt_id' t).const_add b
      have hd3 : HasDerivAt (fun s : ℝ ↦ (b + s) ^ p) (p * (b + t) ^ (p - 1)) t := by
        simpa only [Function.comp_def, mul_one] using
          (Real.hasDerivAt_rpow_const (Or.inl hbt0)).comp t hid
      convert (hd1.fun_add hd2).fun_sub hd3 using 1; ring
    have hg_mono : MonotoneOn g (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont
      · rw [interior_Ici]
        exact fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        rw [(hg_deriv t ht).deriv]
        have ht_pos : 0 < t := mem_Ioi.mp ht
        have hbt_pos : 0 < b + t := add_pos hb_pos ht_pos
        have hq1 : p - 1 ≤ 1 := by linarith
        have hu1 : b / (b + t) ≤ (b / (b + t)) ^ (p - 1) := by
          calc
            b / (b + t) = (b / (b + t)) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (b / (b + t)) ^ (p - 1) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity)
                ((div_le_one hbt_pos).mpr (by linarith)) hq1
        have hu2 : t / (b + t) ≤ (t / (b + t)) ^ (p - 1) := by
          calc
            t / (b + t) = (t / (b + t)) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (t / (b + t)) ^ (p - 1) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity)
                ((div_le_one hbt_pos).mpr (by linarith)) hq1
        have hsum : (1 : ℝ) ≤ (b / (b + t)) ^ (p - 1) + (t / (b + t)) ^ (p - 1) := by
          calc
            (1 : ℝ) = b / (b + t) + t / (b + t) := by field_simp [hbt_pos.ne']
            _ ≤ (b / (b + t)) ^ (p - 1) + (t / (b + t)) ^ (p - 1) := add_le_add hu1 hu2
        have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hbt_pos.le (p - 1))
        rw [one_mul, add_mul, ← Real.mul_rpow (by positivity) hbt_pos.le,
          ← Real.mul_rpow (by positivity) hbt_pos.le, div_mul_cancel₀ _ hbt_pos.ne',
          div_mul_cancel₀ _ hbt_pos.ne'] at hmul
        exact mul_nonneg (by linarith) (sub_nonneg.mpr hmul)
    have h0c := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hc) hc
    have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow (by linarith : p ≠ 0)]
    rw [hg0] at h0c
    dsimp only [g] at h0c
    have h2 : p * b ^ (p - 1) * c ≤ 2 * b ^ (p - 1) * c := by
      have : 0 ≤ b ^ (p - 1) * c := mul_nonneg (Real.rpow_nonneg hb_pos.le _) hc
      nlinarith
    linarith

/-- Young-type decoupling inequality: for `1 < p < 2`, `0 < lam' ≤ 1`, and `u, v ≥ 0`,
`u ^ (p - 1) * v ≤ (lam' / 4) * u ^ p + (4 / lam') * v ^ p`. -/
theorem rpow_sub_one_mul_le_young {p lam' u v : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2)
    (hlam₀ : 0 < lam') (hlam₁ : lam' ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ (p - 1) * v ≤ (lam' / 4) * u ^ p + (4 / lam') * v ^ p := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp₁
  let c : ℝ := (lam' / 4) ^ ((p - 1) / p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hy := Real.young_inequality_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hu (p - 1)))
    (mul_nonneg (inv_nonneg.mpr hc_pos.le) hv) hpq.symm
  have hlhs : c * u ^ (p - 1) * (c⁻¹ * v) = u ^ (p - 1) * v := by
    field_simp [hc_pos.ne']
  have hc_pow1 : (c * u ^ (p - 1)) ^ (p / (p - 1)) = (lam' / 4) * u ^ p := by
    rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hu _), ← Real.rpow_mul hu,
      mul_div_cancel₀ _ (by linarith : p - 1 ≠ 0)]
    dsimp only [c]
    rw [← Real.rpow_mul (by positivity),
      show (p - 1) / p * (p / (p - 1)) = 1 by
        field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith],
      Real.rpow_one]
  have hc_pow2 : (c⁻¹ * v) ^ p = (4 / lam') ^ (p - 1) * v ^ p := by
    rw [Real.mul_rpow (inv_nonneg.mpr hc_pos.le) hv, Real.inv_rpow hc_pos.le]
    dsimp only [c]
    rw [← Real.rpow_mul (by positivity),
      show (p - 1) / p * p = p - 1 by field_simp [show p ≠ 0 by linarith],
      ← Real.inv_rpow (by positivity), inv_div]
  rw [hlhs, hc_pow1, hc_pow2] at hy
  have hlam_ge : (1 : ℝ) ≤ 4 / lam' := by rw [one_le_div hlam₀]; linarith
  have hrpow_le : (4 / lam') ^ (p - 1) ≤ 4 / lam' := by
    calc
      (4 / lam') ^ (p - 1) ≤ (4 / lam') ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlam_ge (by linarith)
      _ = 4 / lam' := Real.rpow_one _
  have hp_gt1 : (1 : ℝ) < p / (p - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have h1 : ((lam' / 4) * u ^ p) / (p / (p - 1)) ≤ (lam' / 4) * u ^ p :=
    div_le_self (mul_nonneg (by positivity) (Real.rpow_nonneg hu p)) hp_gt1.le
  have h2 : ((4 / lam') ^ (p - 1) * v ^ p) / p ≤ (4 / lam') * v ^ p := by
    have hdiv : ((4 / lam') ^ (p - 1) * v ^ p) / p ≤ (4 / lam') ^ (p - 1) * v ^ p :=
      div_le_self (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hv p)) hp₁.le
    exact hdiv.trans (mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hv p))
  linarith

/-- Telescoping polynomial-tail sum bound: for `0 < δ < 1` and `k ≥ 1`,
`∑ h ∈ Finset.Ico 1 k, (1 + (h : ℝ)) ^ (-δ) ≤ (k : ℝ) ^ (1 - δ) / (1 - δ)`. -/
theorem sum_one_add_rpow_neg_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑ h ∈ Finset.Ico 1 k, (1 + (h : ℝ)) ^ (-δ) ≤ (k : ℝ) ^ (1 - δ) / (1 - δ) := by
  have hstep : ∀ h : ℕ, 1 ≤ h →
      (1 - δ) * (1 + (h : ℝ)) ^ (-δ) ≤ ((h + 1 : ℕ) : ℝ) ^ (1 - δ) - (h : ℝ) ^ (1 - δ) := by
    intro h hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hh_lt : (h : ℝ) < ((h + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - δ)) (Icc (h : ℝ) ((h + 1 : ℕ) : ℝ)) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
    have hderiv : ∀ x ∈ Ioo (h : ℝ) ((h + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ ↦ t ^ (1 - δ)) ((1 - δ) * x ^ (-δ)) x := by
      intro x hx
      have hx_pos : x ≠ 0 := ne_of_gt (hh_pos.trans hx.1)
      simpa only [sub_sub_cancel_left] using
        Real.hasDerivAt_rpow_const (Or.inl hx_pos) (p := 1 - δ)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - δ))
      (fun t ↦ (1 - δ) * t ^ (-δ)) hh_lt hcont hderiv
    have hξ_pos : 0 < ξ := hh_pos.trans hξ.1
    have hξ_le : ξ ≤ (1 + (h : ℝ)) := by
      have : ((h + 1 : ℕ) : ℝ) = 1 + (h : ℝ) := by push_cast; ring
      linarith [hξ.2]
    have hrpow_ge : (1 + (h : ℝ)) ^ (-δ) ≤ ξ ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ_le (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hrpow_ge (by linarith : 0 ≤ 1 - δ)
    have hdiv : ((h + 1 : ℕ) : ℝ) ^ (1 - δ) - (h : ℝ) ^ (1 - δ) = (1 - δ) * ξ ^ (-δ) := by
      have hne : ((h + 1 : ℕ) : ℝ) - (h : ℝ) = 1 := by push_cast; ring
      rw [eq_div_iff (by linarith), hne, mul_one] at hslope
      exact hslope.symm
    linarith
  have hsum : (1 - δ) * ∑ h ∈ Finset.Ico 1 k, (1 + (h : ℝ)) ^ (-δ) ≤
      ∑ h ∈ Finset.Ico 1 k, (((h + 1 : ℕ) : ℝ) ^ (1 - δ) - (h : ℝ) ^ (1 - δ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun h hh ↦ hstep h (Finset.mem_Ico.mp hh).1
  have htele :
      ∑ h ∈ Finset.Ico 1 k, (((h + 1 : ℕ) : ℝ) ^ (1 - δ) - (h : ℝ) ^ (1 - δ)) =
        (k : ℝ) ^ (1 - δ) - 1 := by
    rw [Finset.sum_Ico_eq_sub _ hk, Finset.sum_range_sub (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ)) k,
      Finset.sum_range_sub (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ)) 1]
    simp [Real.zero_rpow (by linarith : 1 - δ ≠ 0)]
  rw [htele] at hsum
  rw [le_div_iff₀ (by linarith : 0 < 1 - δ), mul_comm]
  linarith

end Papers.arxiv_2603_19648
