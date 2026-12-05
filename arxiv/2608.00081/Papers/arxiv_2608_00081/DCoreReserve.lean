module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00081.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# D-Reserve Endpoint Estimates (`arXiv:2608.00081v1`)

This module proves the endpoint reserve estimates for `5 ≤ k` and the exceptional four-element
reserve estimates at `k = 4` for Alexey Yashunsky and Dmitrii Tabalin, *Value distributions for
read-once polynomials on finite fields* (`arXiv:2608.00081v1`), under standard Lean axioms.

## Main Declarations

* `one_sub_capRoot_pow_le_inv_two_sqrt` and `delta_le_mul_psi_pi_of_five_le`: cap-complement power
  bound for `6 ≤ k` and the endpoint-concave reserve estimate
  `delta k u ≤ k * u * psi k (t + u - t * u)` for `5 ≤ k` and `0 ≤ u ≤ t ≤ capRoot k`.
* `capRoot_four_bounds`, `four_fifths_le_psi_four_div_delta_four`, `delta_four_le_two_sq`,
  `psi_four_ge_half_mul_one_sub`, and `dReserve_four_pi_bound`: exact rational cap enclosure,
  ratio bound, quadratic `delta 4` bound, and rectangle-corner concavity inequality at `k = 4`.

## Source Correspondence

* `app:D-reserve` (`all_q_standalone.tex:2031-2169`): `one_sub_capRoot_pow_le_inv_two_sqrt`,
  `delta_le_mul_psi_pi_of_five_le`, `capRoot_four_bounds`,
  `four_fifths_le_psi_four_div_delta_four`, `delta_four_le_two_sq`,
  `psi_four_ge_half_mul_one_sub`, `dReserve_four_pi_bound`.
-/

public section

namespace Papers.arxiv_2608_00081

open scoped BigOperators

/-! ## Appendix D.1: Endpoint estimates for `5 ≤ k` -/

private lemma cap_complement_eq {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * (1 - capRoot k) + ((k : ℝ) - 2) * (1 - capRoot k) ^ k = (k : ℝ) - 1 := by
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    linarith
  have hcap := capFunc_capRoot hk
  set a := 1 - capRoot k
  have hT : capRoot k = 1 - a := by dsimp [a]; ring
  rw [hT, capFunc_eq, psi_one_sub] at hcap
  field_simp [hk1] at hcap
  linarith

private lemma three_tenths_lt_capRoot_five : (3 / 10 : ℝ) < capRoot 5 := by
  rw [lt_capRoot_iff (k := 5) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
  norm_num

private lemma sub_sq_half_le_log_one_add {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2)
  have hderiv : ∀ x ∈ Set.Icc 0 y, HasDerivAt g (x ^ 2 / (1 + x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
    have hd2 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2) (1 - x) x :=
      ((hasDerivAt_id x).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
        (by push_cast; ring)
    refine ((hd1.log h1x.ne').fun_sub hd2).congr_deriv ?_
    field_simp [h1x.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc 0 y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have h1x : 0 < 1 + x := by linarith [hx'.1]
    positivity
  have h0 : g 0 = 0 := by simp [g]
  have hle := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  rw [h0] at hle
  dsimp [g] at hle
  linarith

private lemma log_two_sqrt_le_quad {r : ℝ} (hr : Real.sqrt 5 ≤ r) :
    Real.log (2 * r) ≤
      (1 + (r ^ 2 - 1) / (2 * r)) - (1 + (r ^ 2 - 1) / (2 * r)) ^ 2 / (2 * r ^ 2) := by
  have hr5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hr5_ge2 : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  let Φ : ℝ → ℝ := fun x ↦
    7 / 8 + x / 2 - x⁻¹ - (x ^ 2)⁻¹ / 4 + (x ^ 3)⁻¹ / 2 - (x ^ 4)⁻¹ / 8 - Real.log (2 * x)
  have hΦ_eq : ∀ x : ℝ, x ≠ 0 →
      (1 + (x ^ 2 - 1) / (2 * x)) - (1 + (x ^ 2 - 1) / (2 * x)) ^ 2 / (2 * x ^ 2) -
        Real.log (2 * x) = Φ x := by
    intro x hx
    dsimp [Φ]
    field_simp [hx]
    ring
  have hderiv : ∀ x ∈ Set.Icc (Real.sqrt 5) r,
      HasDerivAt Φ
        ((x ^ 5 - 2 * x ^ 4 + 2 * x ^ 3 + x ^ 2 - 3 * x + 1) / (2 * x ^ 5)) x := by
    intro x hx
    have hx_pos : 0 < x := hr5_pos.trans_le hx.1
    have hd_lin : HasDerivAt (fun z : ℝ ↦ 7 / 8 + z / 2) (1 / 2) x := by
      simpa using (hasDerivAt_const x (7 / 8 : ℝ)).fun_add ((hasDerivAt_id x).div_const 2)
    have hd_1 := hasDerivAt_inv hx_pos.ne'
    have hd_2 : HasDerivAt (fun z : ℝ ↦ (z ^ 2)⁻¹ / 4) (-(2 * x / (x ^ 2) ^ 2) / 4) x :=
      (((hasDerivAt_pow 2 x).inv (pow_pos hx_pos 2).ne').div_const 4).congr_deriv
        (by push_cast; ring)
    have hd_3 : HasDerivAt (fun z : ℝ ↦ (z ^ 3)⁻¹ / 2) (-(3 * x ^ 2 / (x ^ 3) ^ 2) / 2) x :=
      (((hasDerivAt_pow 3 x).inv (pow_pos hx_pos 3).ne').div_const 2).congr_deriv
        (by push_cast; ring)
    have hd_4 : HasDerivAt (fun z : ℝ ↦ (z ^ 4)⁻¹ / 8) (-(4 * x ^ 3 / (x ^ 4) ^ 2) / 8) x :=
      (((hasDerivAt_pow 4 x).inv (pow_pos hx_pos 4).ne').div_const 8).congr_deriv
        (by push_cast; ring)
    have hd_log : HasDerivAt (fun z : ℝ ↦ Real.log (2 * z)) (2 / (2 * x)) x := by
      have hd_mul : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 x :=
        ((hasDerivAt_id x).const_mul 2).congr_deriv (by ring)
      exact hd_mul.log (by positivity)
    have htot := (((((hd_lin.fun_sub hd_1).fun_sub hd_2).fun_add hd_3).fun_sub hd_4).fun_sub
      hd_log)
    refine htot.congr_deriv ?_
    field_simp [hx_pos.ne']
    ring
  have hmono : MonotoneOn Φ (Set.Icc (Real.sqrt 5) r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (Real.sqrt 5) r)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have hx2 : 2 ≤ x := hr5_ge2.trans hx'.1
    have hnum : 0 ≤ x ^ 5 - 2 * x ^ 4 + 2 * x ^ 3 + x ^ 2 - 3 * x + 1 := by
      have hid : x ^ 5 - 2 * x ^ 4 + 2 * x ^ 3 + x ^ 2 - 3 * x + 1 =
          x ^ 4 * (x - 2) + x * (2 * x ^ 2 - 3) + x ^ 2 + 1 := by ring
      rw [hid]
      have : 0 ≤ 2 * x ^ 2 - 3 := by nlinarith
      have : 0 ≤ x - 2 := by linarith
      positivity
    exact div_nonneg hnum (by positivity)
  have hΦ5 : 0 ≤ Φ (Real.sqrt 5) := by
    set s5 := Real.sqrt 5
    have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs5_lt : s5 < 9 / 4 := by
      have : s5 ^ 2 < (9 / 4 : ℝ) ^ 2 := by rw [hs5_sq]; norm_num
      nlinarith [hr5_pos]
    have hexp3 : 20 < Real.exp 3 := by
      have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      rw [he3]
      have hcube : (2718 / 1000 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by omega)
      linarith [show (20 : ℝ) < (2718 / 1000 : ℝ) ^ 3 by norm_num]
    have h2s5_lt : 2 * s5 < Real.exp (3 / 2) := by
      have hsq : (2 * s5) ^ 2 < (Real.exp (3 / 2)) ^ 2 := by
        have h1 : (2 * s5) ^ 2 = 20 := by nlinarith [hs5_sq]
        have h2 : (Real.exp (3 / 2)) ^ 2 = Real.exp 3 := by
          rw [sq, ← Real.exp_add]
          norm_num
        linarith
      nlinarith [Real.exp_pos (3 / 2), hr5_pos]
    have hlog_lt : Real.log (2 * s5) < 3 / 2 := by
      have := Real.log_lt_log (by positivity) h2s5_lt
      rwa [Real.log_exp] at this
    have hval : 7 / 8 + s5 / 2 - s5⁻¹ - (s5 ^ 2)⁻¹ / 4 + (s5 ^ 3)⁻¹ / 2 - (s5 ^ 4)⁻¹ / 8 =
        41 / 50 + 8 / (5 * s5) := by
      have hs5_3 : s5 ^ 3 = 5 * s5 := by nlinarith [hs5_sq]
      have hs5_4 : s5 ^ 4 = 25 := by nlinarith [hs5_sq]
      rw [hs5_sq, hs5_3, hs5_4]
      field_simp [hr5_pos.ne']
      nlinarith [hs5_sq]
    have hinv_gt : 32 / 45 < 8 / (5 * s5) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    dsimp [Φ]
    rw [hval]
    linarith
  have hΦr : 0 ≤ Φ r := hΦ5.trans (hmono ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr)
  have hr_pos : 0 < r := hr5_pos.trans_le hr
  have heq := hΦ_eq r hr_pos.ne'
  linarith

/-- For `6 ≤ k`, `(1 - capRoot k) ^ (k - 1) ≤ 1 / (2 * Real.sqrt (k - 1))`. -/
theorem one_sub_capRoot_pow_le_inv_two_sqrt {k : ℕ} (hk : 6 ≤ k) :
    (1 - capRoot k) ^ (k - 1) ≤ 1 / (2 * Real.sqrt ((k : ℝ) - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 5 ≤ n := by omega
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  set a := 1 - capRoot (n + 1)
  set s := a ^ n
  set r := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hn_pos
  have hr_sq : r ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have ha_pos : 0 < a := sub_pos.mpr (capRoot_mem_Ioo (by omega)).2
  set s₀ := 1 / (2 * r)
  have hs₀_pos : 0 < s₀ := by positivity
  by_contra hlt
  push Not at hlt
  have hcap := cap_complement_eq (k := n + 1) (by omega)
  have ha_pow : a ^ (n + 1) = a * s := by dsimp [s]; rw [pow_succ, mul_comm]
  have hcap_s : a * (((n : ℝ) + 1) + ((n : ℝ) - 1) * s) = (n : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_one] at hcap
    rw [ha_pow] at hcap
    linarith
  set E := 1 + ((n : ℝ) - 1) / (2 * r)
  have hE_pos : 0 < E := by
    dsimp [E]
    have : 0 ≤ (n : ℝ) - 1 := by
      have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    positivity
  have hden_s₀ : ((n : ℝ) + 1) + ((n : ℝ) - 1) * s₀ = (n : ℝ) * (1 + E / (n : ℝ)) := by
    dsimp [s₀, E]
    field_simp [hn_pos.ne', hr_pos.ne']
    ring
  have hden_lt : ((n : ℝ) + 1) + ((n : ℝ) - 1) * s₀ < ((n : ℝ) + 1) + ((n : ℝ) - 1) * s := by
    have : 0 < (n : ℝ) - 1 := by
      have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    nlinarith
  have ha_lt : a < 1 / (1 + E / (n : ℝ)) := by
    have hpos_den : 0 < (n : ℝ) * (1 + E / (n : ℝ)) := by positivity
    rw [← hden_s₀] at hpos_den
    have hmul : a * ((n : ℝ) * (1 + E / (n : ℝ))) < (n : ℝ) := by
      rw [← hden_s₀]
      nlinarith
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hs_lt : s < 1 / (1 + E / (n : ℝ)) ^ n := by
    dsimp [s]
    simpa [one_pow] using pow_lt_pow_left₀ ha_lt ha_pos.le (by omega : n ≠ 0)
  have hr_ge : Real.sqrt 5 ≤ r := Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hquad := log_two_sqrt_le_quad hr_ge
  rw [hr_sq] at hquad
  have hlog_step := sub_sq_half_le_log_one_add (y := E / (n : ℝ)) (by positivity)
  have hmul_log : E - E ^ 2 / (2 * (n : ℝ)) ≤ (n : ℝ) * Real.log (1 + E / (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hlog_step hn_pos.le
    have hsimp : (n : ℝ) * (E / (n : ℝ) - (E / (n : ℝ)) ^ 2 / 2) =
        E - E ^ 2 / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']
    rwa [hsimp] at this
  have hlog_pow : Real.log (2 * r) ≤ Real.log ((1 + E / (n : ℝ)) ^ n) := by
    rw [Real.log_pow]
    linarith
  have hpow_ge : 2 * r ≤ (1 + E / (n : ℝ)) ^ n :=
    (Real.log_le_log_iff (by positivity) (pow_pos (by positivity) n)).mp hlog_pow
  have hinv_le : 1 / (1 + E / (n : ℝ)) ^ n ≤ s₀ :=
    one_div_le_one_div_of_le (by positivity) hpow_ge
  linarith

private lemma one_sub_capRoot_pow_le_quarter {k : ℕ} (hk : 5 ≤ k) :
    (1 - capRoot k) ^ k ≤ 1 / 4 := by
  by_cases hk5 : k = 5
  · subst hk5
    have hlt : 1 - capRoot 5 < 7 / 10 := by linarith [three_tenths_lt_capRoot_five]
    have hnn : 0 ≤ 1 - capRoot 5 := sub_nonneg.mpr (capRoot_le_one 5)
    have hpow : (1 - capRoot 5) ^ 5 ≤ (7 / 10 : ℝ) ^ 5 := pow_le_pow_left₀ hnn hlt.le 5
    linarith [show (7 / 10 : ℝ) ^ 5 ≤ 1 / 4 by norm_num]
  · have hk6 : 6 ≤ k := by omega
    have ha_mem : 1 - capRoot k ∈ Set.Icc 0 1 :=
      ⟨sub_nonneg.mpr (capRoot_le_one k), by linarith [capRoot_nonneg k]⟩
    have hpow_le : (1 - capRoot k) ^ k ≤ (1 - capRoot k) ^ (k - 1) :=
      pow_le_pow_of_le_one ha_mem.1 ha_mem.2 (by omega)
    have hs := one_sub_capRoot_pow_le_inv_two_sqrt hk6
    have hr_ge : (2 : ℝ) ≤ Real.sqrt ((k : ℝ) - 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.sqrt_le_sqrt
      have : (6 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk6
      linarith
    have hinv : 1 / (2 * Real.sqrt ((k : ℝ) - 1)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact hpow_le.trans (hs.trans hinv)

private noncomputable def dMarginM (k : ℕ) (b : ℝ) : ℝ :=
  (k : ℝ) * (1 - b) * b ^ 2 * (1 - b ^ (2 * (k - 1))) - (((k : ℝ) - 1) - (k : ℝ) * b + b ^ k)

private noncomputable def dMarginN (k : ℕ) (a b : ℝ) : ℝ :=
  (k : ℝ) * (1 - b) * a * b * (1 - (a * b) ^ (k - 1)) - (((k : ℝ) - 1) - (k : ℝ) * b + b ^ k)

private noncomputable def dFactorR (n : ℕ) (b : ℝ) : ℝ :=
  -(n : ℝ) - ((n : ℝ) - 1) * b +
    (∑ j ∈ Finset.Ico 2 n, ((j : ℝ) + 1) * b ^ j) +
    ((n : ℝ) + 1) * ∑ j ∈ Finset.Ico n (2 * n + 2), b ^ j

private noncomputable def dFactorS (n : ℕ) (a b : ℝ) : ℝ :=
  -(n : ℝ) + (((n : ℝ) + 1) * a + 1) * b +
    (∑ j ∈ Finset.Ico 2 (n + 1), b ^ j) - ((n : ℝ) + 1) * a ^ (n + 1) * b ^ (n + 1)

private lemma quartic_sqrt_nonneg {n : ℕ} (hn : 5 ≤ n) :
    0 ≤ 2 * (Real.sqrt (n : ℝ)) ^ 4 - 5 * (Real.sqrt (n : ℝ)) ^ 3 +
      3 * (Real.sqrt (n : ℝ)) ^ 2 - 3 * Real.sqrt (n : ℝ) + 1 := by
  set r := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hn_pos
  have hr_sq : r ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  by_cases hn7 : 7 ≤ n
  · have hr_gt : 5 / 2 < r := by
      have hsq : (5 / 2 : ℝ) ^ 2 < r ^ 2 := by
        rw [hr_sq]
        have : (7 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn7
        linarith
      nlinarith [hr_pos]
    have hid : 2 * r ^ 4 - 5 * r ^ 3 + 3 * r ^ 2 - 3 * r + 1 =
        r ^ 3 * (2 * r - 5) + 3 * r * (r - 1) + 1 := by ring
    rw [hid]
    have : 0 ≤ 2 * r - 5 := by linarith
    have : 0 ≤ r - 1 := by linarith
    positivity
  · interval_cases n
    · norm_num at hr_sq
      have hr4 : r ^ 4 = 25 := by linear_combination (r ^ 2 + 5) * hr_sq
      have hr3 : r ^ 3 = 5 * r := by linear_combination r * hr_sq
      rw [hr4, hr3, hr_sq]
      have hlt : 28 * r < 66 := by
        have hsq : (28 * r) ^ 2 < 66 ^ 2 := by
          have : (28 * r) ^ 2 = 3920 := by linear_combination 784 * hr_sq
          linarith
        nlinarith [hr_pos]
      linarith
    · norm_num at hr_sq
      have hr4 : r ^ 4 = 36 := by linear_combination (r ^ 2 + 6) * hr_sq
      have hr3 : r ^ 3 = 6 * r := by linear_combination r * hr_sq
      rw [hr4, hr3, hr_sq]
      have hlt : 33 * r < 91 := by
        have hsq : (33 * r) ^ 2 < 91 ^ 2 := by
          have : (33 * r) ^ 2 = 6534 := by linear_combination 1089 * hr_sq
          linarith
        nlinarith [hr_pos]
      linarith

private lemma dMarginM_cap_nonneg {k : ℕ} (hk : 5 ≤ k) :
    0 ≤ dMarginM k (1 - capRoot k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 4 ≤ n := by omega
  set a := 1 - capRoot (n + 1)
  set s := a ^ n
  have hn_pos : (0 : ℝ) < n := by positivity
  have ha_pos : 0 < a := sub_pos.mpr (capRoot_mem_Ioo (by omega)).2
  have hs_nonneg : 0 ≤ s := pow_nonneg ha_pos.le n
  have hcap := cap_complement_eq (k := n + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hcap
  have ha_pow1 : a ^ (n + 1) = a * s := by dsimp [s]; rw [pow_succ, mul_comm]
  have ha_pow2 : a ^ (2 * n) = s ^ 2 := by dsimp [s]; rw [pow_mul']
  set D := ((n : ℝ) + 1) + ((n : ℝ) - 1) * s
  have hD_pos : 0 < D := by
    dsimp [D]
    have : 0 ≤ (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    positivity
  have ha_eq : a = (n : ℝ) / D := by
    rw [eq_div_iff hD_pos.ne']
    rw [ha_pow1] at hcap
    dsimp [D]
    linarith
  set En := ((n : ℝ) + 1) - 2 * ((n : ℝ) + 1) * s -
    (2 * (n : ℝ) ^ 2 + (n : ℝ) - 1) * s ^ 2 - 2 * (n : ℝ) * ((n : ℝ) - 1) * s ^ 3
  have hM_eq : dMarginM (n + 1) a = (n : ℝ) ^ 2 * En / D ^ 3 := by
    dsimp [dMarginM]
    rw [ha_pow1, ha_pow2, ha_eq]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    field_simp [hD_pos.ne']
    dsimp [En, D]
    ring
  rw [hM_eq]
  have hEn_nonneg : 0 ≤ En := by
    have hn4 : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    by_cases hn_eq4 : n = 4
    · subst hn_eq4
      have hs_lt : s < 2401 / 10000 := by
        have ha_lt : a < 7 / 10 := by
          dsimp [a]
          linarith [three_tenths_lt_capRoot_five]
        have : a ^ 4 < (7 / 10 : ℝ) ^ 4 := pow_lt_pow_left₀ ha_lt ha_pos.le (by omega)
        simpa [s] using this.trans_eq (by norm_num)
      have hs2 : s ^ 2 ≤ (2401 / 10000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hs_nonneg hs_lt.le 2
      have hs3 : s ^ 3 ≤ (2401 / 10000 : ℝ) ^ 3 :=
        pow_le_pow_left₀ hs_nonneg hs_lt.le 3
      dsimp [En]
      norm_num at hs2 hs3 ⊢
      linarith
    · have hn5 : 5 ≤ n := by omega
      set r := Real.sqrt (n : ℝ)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hn_pos
      have hr_sq : r ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hs_le : s ≤ 1 / (2 * r) := by
        have h := one_sub_capRoot_pow_le_inv_two_sqrt (k := n + 1) (by omega)
        simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, a, s, r]
          using h
      set s₀ := 1 / (2 * r)
      have hs2 : s ^ 2 ≤ s₀ ^ 2 := pow_le_pow_left₀ hs_nonneg hs_le 2
      have hs3 : s ^ 3 ≤ s₀ ^ 3 := pow_le_pow_left₀ hs_nonneg hs_le 3
      have hc1 : 0 ≤ 2 * ((n : ℝ) + 1) := by linarith
      have hc2 : 0 ≤ 2 * (n : ℝ) ^ 2 + (n : ℝ) - 1 := by nlinarith
      have hc3 : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hEn_ge : ((n : ℝ) + 1) - 2 * ((n : ℝ) + 1) * s₀ -
          (2 * (n : ℝ) ^ 2 + (n : ℝ) - 1) * s₀ ^ 2 -
            2 * (n : ℝ) * ((n : ℝ) - 1) * s₀ ^ 3 ≤ En := by
        dsimp [En]
        linear_combination hc1 * (s₀ - s) + hc2 * (s₀ ^ 2 - s ^ 2) + hc3 * (s₀ ^ 3 - s ^ 3)
      have hnum_eq :
          ((n : ℝ) + 1) - 2 * ((n : ℝ) + 1) * s₀ -
            (2 * (n : ℝ) ^ 2 + (n : ℝ) - 1) * s₀ ^ 2 -
              2 * (n : ℝ) * ((n : ℝ) - 1) * s₀ ^ 3 =
            (2 * r ^ 4 - 5 * r ^ 3 + 3 * r ^ 2 - 3 * r + 1) / (4 * r ^ 2) := by
        rw [← hr_sq]
        dsimp [s₀]
        field_simp [hr_pos.ne']
        ring
      have hEn0 : 0 ≤ (2 * r ^ 4 - 5 * r ^ 3 + 3 * r ^ 2 - 3 * r + 1) / (4 * r ^ 2) :=
        div_nonneg (quartic_sqrt_nonneg hn5) (by positivity)
      linarith
  exact div_nonneg (mul_nonneg (sq_nonneg _) hEn_nonneg) (pow_nonneg hD_pos.le 3)

private lemma mul_one_sub_sum_Ico_pow {p q : ℕ} (hpq : p ≤ q) (b : ℝ) :
    (1 - b) * ∑ j ∈ Finset.Ico p q, b ^ j = b ^ p - b ^ q := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ m hpm ih =>
    rw [Finset.sum_Ico_succ_top hpm, mul_add, ih, pow_succ]
    ring

private lemma mul_one_sub_sum_Ico_linear {n : ℕ} (hn : 3 ≤ n) (b : ℝ) :
    (1 - b) * ∑ j ∈ Finset.Ico 2 n, ((j : ℝ) + 1) * b ^ j =
      3 * b ^ 2 + (∑ j ∈ Finset.Ico 3 n, b ^ j) - (n : ℝ) * b ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h23 : Finset.Ico 2 3 = {2} := by decide
    rw [h23, Finset.sum_singleton]
    simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_ofNat]
    ring
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top hm, mul_add, ih,
      pow_succ, Nat.cast_add, Nat.cast_one]
    ring

private lemma dMarginM_eq_mul_dFactorR {n : ℕ} (hn : 3 ≤ n) (b : ℝ) :
    dMarginM (n + 1) b = (1 - b) ^ 2 * dFactorR n b := by
  have h1 := mul_one_sub_sum_Ico_linear hn b
  have h2 := mul_one_sub_sum_Ico_pow (p := n) (q := 2 * n + 2) (by omega) b
  have h3 := mul_one_sub_sum_Ico_pow (p := 3) (q := n) hn b
  have hb_2n2 : b ^ (2 * n + 2) = b ^ 2 * b ^ (2 * n) := by ring
  have hb_n1 : b ^ (n + 1) = b * b ^ n := by ring
  have step1 : (1 - b) * dFactorR n b =
      (1 - b) * (-(n : ℝ) - ((n : ℝ) - 1) * b) +
        (3 * b ^ 2 + (∑ j ∈ Finset.Ico 3 n, b ^ j) - (n : ℝ) * b ^ n) +
        ((n : ℝ) + 1) * (b ^ n - b ^ (2 * n + 2)) := by
    dsimp [dFactorR]
    linear_combination h1 + ((n : ℝ) + 1) * h2
  have step2 : (1 - b) ^ 2 * dFactorR n b =
      (1 - b) ^ 2 * (-(n : ℝ) - ((n : ℝ) - 1) * b) +
        (1 - b) * (3 * b ^ 2 - (n : ℝ) * b ^ n + ((n : ℝ) + 1) * (b ^ n - b ^ (2 * n + 2))) +
        (b ^ 3 - b ^ n) := by
    calc
      (1 - b) ^ 2 * dFactorR n b = (1 - b) * ((1 - b) * dFactorR n b) := by ring
      _ = _ := by
        rw [step1]
        linear_combination h3
  rw [step2, dMarginM]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub, hb_2n2, hb_n1]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  ring

private lemma dMarginM_nonneg {k : ℕ} (hk : 5 ≤ k) {b : ℝ}
    (hb_low : 1 - capRoot k ≤ b) :
    0 ≤ dMarginM k b := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 4 ≤ n := by omega
  set a := 1 - capRoot (n + 1)
  have ha_pos : 0 < a := sub_pos.mpr (capRoot_mem_Ioo (by omega)).2
  have hMa := dMarginM_cap_nonneg hk
  rw [dMarginM_eq_mul_dFactorR (by omega)] at hMa ⊢
  have h1a_sq : 0 < (1 - a) ^ 2 := by
    have : 1 - a = capRoot (n + 1) := by dsimp [a]; ring
    rw [this]
    exact sq_pos_of_pos (capRoot_mem_Ioo (by omega)).1
  have hRa : 0 ≤ dFactorR n a := nonneg_of_mul_nonneg_right hMa h1a_sq
  have hb_pos : 0 < b := ha_pos.trans_le hb_low
  set θ := a / b
  have hθ_pos : 0 < θ := div_pos ha_pos hb_pos
  have hθ_le1 : θ ≤ 1 := (div_le_one hb_pos).mpr hb_low
  have ha_θ : a = θ * b := (div_mul_cancel₀ a hb_pos.ne').symm
  have hpow_le : ∀ j : ℕ, 1 ≤ j → a ^ j ≤ θ * b ^ j := by
    intro j hj
    rw [ha_θ, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one hθ_pos.le hθ_le1 hj).trans_eq (pow_one θ))
      (pow_nonneg hb_pos.le j)
  have hs1 : ∑ j ∈ Finset.Ico 2 n, ((j : ℝ) + 1) * a ^ j ≤
      θ * ∑ j ∈ Finset.Ico 2 n, ((j : ℝ) + 1) * b ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have := mul_le_mul_of_nonneg_left (hpow_le j (by omega)) (by positivity : (0 : ℝ) ≤ j + 1)
    linarith
  have hs2 : ∑ j ∈ Finset.Ico n (2 * n + 2), a ^ j ≤
      θ * ∑ j ∈ Finset.Ico n (2 * n + 2), b ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    exact hpow_le j (by omega)
  have haff : -(n : ℝ) - ((n : ℝ) - 1) * a ≤ θ * (-(n : ℝ) - ((n : ℝ) - 1) * b) := by
    rw [ha_θ]
    have : 0 ≤ (1 - θ) * (n : ℝ) := mul_nonneg (sub_nonneg.mpr hθ_le1) (by positivity)
    linarith
  have hRa_le : dFactorR n a ≤ θ * dFactorR n b := by
    dsimp [dFactorR]
    have hs2' := mul_le_mul_of_nonneg_left hs2 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    linarith
  have hRb : 0 ≤ dFactorR n b := nonneg_of_mul_nonneg_right (hRa.trans hRa_le) hθ_pos
  exact mul_nonneg (sq_nonneg _) hRb

private lemma dMarginN_eq_mul_dFactorS {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) :
    dMarginN (n + 1) a b = (1 - b) * dFactorS n a b := by
  have h1 := mul_one_sub_sum_Ico_pow (p := 2) (q := n + 1) (by omega) b
  have hab_pow : (a * b) ^ n = a ^ n * b ^ n := mul_pow a b n
  have ha_n1 : a ^ (n + 1) = a * a ^ n := by ring
  have hb_n1 : b ^ (n + 1) = b * b ^ n := by ring
  have step : (1 - b) * dFactorS n a b =
      (1 - b) * (-(n : ℝ) + (((n : ℝ) + 1) * a + 1) * b -
        ((n : ℝ) + 1) * a ^ (n + 1) * b ^ (n + 1)) + (b ^ 2 - b ^ (n + 1)) := by
    dsimp [dFactorS]
    linear_combination h1
  rw [step, dMarginN]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub, hab_pow, ha_n1, hb_n1]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  ring

private lemma mul_pow_sub_le_mul_pow_sub {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (j : ℝ) * (b ^ k - a ^ k) ≤ (k : ℝ) * (b ^ j - a ^ j) := by
  let g : ℝ → ℝ := fun x ↦ (k : ℝ) * x ^ j - (j : ℝ) * x ^ k
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt g ((k : ℝ) * ((j : ℝ) * x ^ (j - 1)) - (j : ℝ) * ((k : ℝ) * x ^ (k - 1))) x :=
    fun x _ ↦ ((hasDerivAt_pow j x).const_mul (k : ℝ)).fun_sub
      ((hasDerivAt_pow k x).const_mul (j : ℝ))
  have hmono : MonotoneOn g (Set.Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have hx0 : 0 ≤ x := ha0.trans hx'.1
    have hx1 : x ≤ 1 := hx'.2.trans hb1
    have hpow : x ^ (k - 1) ≤ x ^ (j - 1) := pow_le_pow_of_le_one hx0 hx1 (by omega)
    have hkj : 0 ≤ (k : ℝ) * (j : ℝ) := by positivity
    nlinarith
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [g] at hle
  linarith

private lemma sum_Ico_two_succ (n : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Ico 2 (n + 1), (j : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 - 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : Finset.Ico 2 3 = {2} := by decide
    rw [h, Finset.sum_singleton]
    norm_num
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma dMarginN_nonneg {k : ℕ} (hk : 5 ≤ k) {b : ℝ}
    (hb_low : 1 - capRoot k ≤ b) (hb_high : b ≤ 1) :
    0 ≤ dMarginN k (1 - capRoot k) b := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 4 ≤ n := by omega
  set a := 1 - capRoot (n + 1)
  have ha_pos : 0 < a := sub_pos.mpr (capRoot_mem_Ioo (by omega)).2
  have h1a_pos : 0 < 1 - a := by
    have : 1 - a = capRoot (n + 1) := by dsimp [a]; ring
    rw [this]
    exact (capRoot_mem_Ioo (by omega)).1
  have hNa_eq_Ma : dMarginN (n + 1) a a = dMarginM (n + 1) a := by
    dsimp [dMarginN, dMarginM]
    have hpow : (a * a) ^ n = a ^ (2 * n) := by rw [← sq, ← pow_mul]
    rw [hpow]
    ring
  have hNa : 0 ≤ dMarginN (n + 1) a a := hNa_eq_Ma ▸ dMarginM_cap_nonneg hk
  rw [dMarginN_eq_mul_dFactorS (by omega)] at hNa ⊢
  have hSa : 0 ≤ dFactorS n a a := nonneg_of_mul_nonneg_right hNa h1a_pos
  have hsum_ge :
      ((n : ℝ) * ((n : ℝ) + 1) / 2 - 1) * (b ^ (n + 1) - a ^ (n + 1)) ≤
        ((n : ℝ) + 1) * ∑ j ∈ Finset.Ico 2 (n + 1), (b ^ j - a ^ j) := by
    rw [← sum_Ico_two_succ n (by omega), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have := mul_pow_sub_le_mul_pow_sub (j := j) (k := n + 1) (by omega) (by omega)
      ha_pos.le hb_low hb_high
    simpa [Nat.cast_add, Nat.cast_one] using this
  have ha_pow_q : a ^ (n + 1) ≤ 1 / 4 := one_sub_capRoot_pow_le_quarter hk
  have hn4 : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hcoeff : ((n : ℝ) + 1) ^ 2 * a ^ (n + 1) ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 - 1 := by
    have h1 : ((n : ℝ) + 1) ^ 2 * a ^ (n + 1) ≤ ((n : ℝ) + 1) ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left ha_pow_q (sq_nonneg _)
    nlinarith
  have hb_pow_sub : 0 ≤ b ^ (n + 1) - a ^ (n + 1) :=
    sub_nonneg.mpr (pow_le_pow_left₀ ha_pos.le hb_low (n + 1))
  have htail :
      ((n : ℝ) + 1) * a ^ (n + 1) * (b ^ (n + 1) - a ^ (n + 1)) ≤
        ∑ j ∈ Finset.Ico 2 (n + 1), (b ^ j - a ^ j) := by
    have hmul : ((n : ℝ) + 1) ^ 2 * a ^ (n + 1) * (b ^ (n + 1) - a ^ (n + 1)) ≤
        ((n : ℝ) + 1) * ∑ j ∈ Finset.Ico 2 (n + 1), (b ^ j - a ^ j) :=
      (mul_le_mul_of_nonneg_right hcoeff hb_pow_sub).trans hsum_ge
    have hpos : 0 < (n : ℝ) + 1 := by linarith
    nlinarith
  have hS_diff : dFactorS n a b - dFactorS n a a =
      (((n : ℝ) + 1) * a + 1) * (b - a) +
        (∑ j ∈ Finset.Ico 2 (n + 1), (b ^ j - a ^ j)) -
        ((n : ℝ) + 1) * a ^ (n + 1) * (b ^ (n + 1) - a ^ (n + 1)) := by
    dsimp [dFactorS]
    rw [Finset.sum_sub_distrib]
    ring
  have hlin_nn : 0 ≤ (((n : ℝ) + 1) * a + 1) * (b - a) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hb_low)
  have hSb : 0 ≤ dFactorS n a b := by linarith
  exact mul_nonneg (sub_nonneg.mpr hb_high) hSb

/-- Key reserve estimate for `5 ≤ k`: for `0 ≤ u ≤ t ≤ capRoot k`,
`delta k u ≤ k * u * psi k (t + u - t * u)`. -/
theorem delta_le_mul_psi_pi_of_five_le {k : ℕ} (hk : 5 ≤ k) {t u : ℝ}
    (hu0 : 0 ≤ u) (hut : u ≤ t) (htT : t ≤ capRoot k) :
    delta k u ≤ (k : ℝ) * u * psi k (t + u - t * u) := by
  set T := capRoot k
  set b := 1 - u
  have hk1_pos : 0 < (k : ℝ) - 1 := by
    have : (5 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    linarith
  have hT_le1 : T ≤ 1 := capRoot_le_one k
  have hb_low : 1 - T ≤ b := by dsimp [b]; linarith
  have hb_high : b ≤ 1 := by dsimp [b]; linarith
  have hdelta_b : ((k : ℝ) - 1) * delta k u = ((k : ℝ) - 1) - (k : ℝ) * b + b ^ k := by
    have hu_eq : u = 1 - b := by dsimp [b]; ring
    rw [hu_eq, delta_eq, psi_one_sub]
    field_simp [hk1_pos.ne']
    ring
  have hend_u : delta k u ≤ (k : ℝ) * u * psi k (u + u - u * u) := by
    have hM := dMarginM_nonneg hk hb_low
    have hpi_u : u + u - u * u = 1 - b ^ 2 := by dsimp [b]; ring
    have hpow2 : (b ^ 2) ^ k = b ^ 2 * b ^ (2 * (k - 1)) := by
      rw [← pow_mul, ← pow_add, show 2 + 2 * (k - 1) = 2 * k by omega]
    have hpsi_u : ((k : ℝ) - 1) * ((k : ℝ) * u * psi k (u + u - u * u)) =
        (k : ℝ) * (1 - b) * b ^ 2 * (1 - b ^ (2 * (k - 1))) := by
      have hu_eq : u = 1 - b := by dsimp [b]; ring
      rw [hpi_u, psi_one_sub, hpow2, hu_eq]
      field_simp [hk1_pos.ne']
    dsimp [dMarginM] at hM
    have hmul_le : ((k : ℝ) - 1) * delta k u ≤
        ((k : ℝ) - 1) * ((k : ℝ) * u * psi k (u + u - u * u)) := by linarith
    exact le_of_mul_le_mul_left hmul_le hk1_pos
  have hend_T : delta k u ≤ (k : ℝ) * u * psi k (T + u - T * u) := by
    have hN := dMarginN_nonneg hk hb_low hb_high
    set a := 1 - T
    have hpi_T : T + u - T * u = 1 - a * b := by dsimp [a, b]; ring
    have hpow_ab : (a * b) ^ k = a * b * (a * b) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    have hpsi_T : ((k : ℝ) - 1) * ((k : ℝ) * u * psi k (T + u - T * u)) =
        (k : ℝ) * (1 - b) * a * b * (1 - (a * b) ^ (k - 1)) := by
      have hu_eq : u = 1 - b := by dsimp [b]; ring
      rw [hpi_T, psi_one_sub, hpow_ab, hu_eq]
      field_simp [hk1_pos.ne']
    dsimp [dMarginN] at hN
    have hmul_le : ((k : ℝ) - 1) * delta k u ≤
        ((k : ℝ) - 1) * ((k : ℝ) * u * psi k (T + u - T * u)) := by
      change 0 ≤ (k : ℝ) * (1 - b) * a * b * (1 - (a * b) ^ (k - 1)) -
        (((k : ℝ) - 1) - (k : ℝ) * b + b ^ k) at hN
      linarith
    exact le_of_mul_le_mul_left hmul_le hk1_pos
  by_cases huT_eq : u = T
  · have ht_eq : t = u := le_antisymm (htT.trans_eq huT_eq.symm) hut
    subst ht_eq
    exact hend_u
  · have huT_lt : u < T := lt_of_le_of_ne (hut.trans htT) huT_eq
    set w₁ := (T - t) / (T - u)
    set w₂ := (t - u) / (T - u)
    have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr htT) (sub_pos.mpr huT_lt).le
    have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr hut) (sub_pos.mpr huT_lt).le
    have hw_sum : w₁ + w₂ = 1 := by
      dsimp [w₁, w₂]
      field_simp [(sub_pos.mpr huT_lt).ne']
      ring
    have hu_le1 : u ≤ 1 := (hut.trans htT).trans hT_le1
    have hpi_u_mem : u + u - u * u ∈ Set.Icc 0 1 :=
      ⟨by nlinarith, by nlinarith⟩
    have hpi_T_mem : T + u - T * u ∈ Set.Icc 0 1 :=
      ⟨by nlinarith [capRoot_nonneg k], by nlinarith [capRoot_nonneg k]⟩
    have hcomb_arg :
        w₁ • (u + u - u * u) + w₂ • (T + u - T * u) = t + u - t * u := by
      simp only [smul_eq_mul]
      dsimp [w₁, w₂]
      field_simp [(sub_pos.mpr huT_lt).ne']
      ring
    have hconc := (concaveOn_psi (k := k) (by omega)).2 hpi_u_mem hpi_T_mem hw₁ hw₂ hw_sum
    rw [hcomb_arg] at hconc
    simp only [smul_eq_mul] at hconc
    have hku_nn : 0 ≤ (k : ℝ) * u := by positivity
    have hmul_conc := mul_le_mul_of_nonneg_left hconc hku_nn
    have hlin : (k : ℝ) * u * (w₁ * psi k (u + u - u * u) + w₂ * psi k (T + u - T * u)) =
        w₁ * ((k : ℝ) * u * psi k (u + u - u * u)) +
          w₂ * ((k : ℝ) * u * psi k (T + u - T * u)) := by ring
    rw [hlin] at hmul_conc
    have h1 := mul_le_mul_of_nonneg_left hend_u hw₁
    have h2 := mul_le_mul_of_nonneg_left hend_T hw₂
    have hsum_d : w₁ * delta k u + w₂ * delta k u = delta k u := by
      rw [← add_mul, hw_sum, one_mul]
    linarith

/-! ## Appendix D.2: Exceptional endpoint estimates at `k = 4` -/

/-- Enclosure `1 / 3 ≤ capRoot 4 ∧ capRoot 4 ≤ 9 / 26` for the four-element cap root. -/
theorem capRoot_four_bounds : 1 / 3 ≤ capRoot 4 ∧ capRoot 4 ≤ 9 / 26 := by
  refine ⟨?_, ?_⟩
  · rw [le_capRoot_iff (k := 4) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num
  · rw [capRoot_le_iff (k := 4) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num

/-- Ratio lower bound `4 / 5 ≤ psi 4 t / delta 4 t` for `0 < t ≤ capRoot 4`. -/
theorem four_fifths_le_psi_four_div_delta_four {t : ℝ}
    (ht0 : 0 < t) (htT : t ≤ capRoot 4) :
    4 / 5 ≤ psi 4 t / delta 4 t := by
  have ht9 : t ≤ 9 / 26 := htT.trans capRoot_four_bounds.2
  have hdelta_pos : 0 < delta 4 t := by
    have hid : delta 4 t = t ^ 2 * ((t - 2) ^ 2 + 2) / 3 := by
      rw [delta_eq, psi_eq]
      norm_num
      ring
    rw [hid]
    positivity
  rw [le_div_iff₀ hdelta_pos]
  have hid : 5 * psi 4 t - 4 * delta 4 t =
      t * (1453 / 17576 + (9 / 26 - t) * (3 * (t - 95 / 52) ^ 2 + 11337 / 2704)) := by
    rw [delta_eq, psi_eq]
    norm_num
    ring
  have hdiff_nn : 0 ≤ 5 * psi 4 t - 4 * delta 4 t := by
    rw [hid]
    have : 0 ≤ 9 / 26 - t := sub_nonneg.mpr ht9
    positivity
  linarith

/-- Quadratic upper bound `delta 4 u ≤ 2 * u ^ 2` on `[0, 1]`. -/
theorem delta_four_le_two_sq {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    delta 4 u ≤ 2 * u ^ 2 := by
  have hid : 2 * u ^ 2 - delta 4 u = u ^ 3 * (4 - u) / 3 := by
    rw [delta_eq, psi_eq]
    norm_num
    ring
  have hnn : 0 ≤ 2 * u ^ 2 - delta 4 u := by
    rw [hid]
    have : 0 ≤ 4 - u := by linarith [hu.2]
    have : 0 ≤ u := hu.1
    positivity
  linarith

/-- Lower bound `π * (1 - π) / 2 ≤ psi 4 π` for `0 ≤ π ≤ 3 / 5`. -/
theorem psi_four_ge_half_mul_one_sub {π : ℝ} (hπ0 : 0 ≤ π) (hπ : π ≤ 3 / 5) :
    π * (1 - π) / 2 ≤ psi 4 π := by
  have hid : psi 4 π - π * (1 - π) / 2 =
      π * (1 - π) * (3 / 50 + (3 / 5 - π) * (12 / 5 - π)) / 3 := by
    rw [psi_eq]
    norm_num
    ring
  have hnn : 0 ≤ psi 4 π - π * (1 - π) / 2 := by
    rw [hid]
    have : 0 ≤ 1 - π := by linarith
    have : 0 ≤ 3 / 5 - π := by linarith
    have : 0 ≤ 12 / 5 - π := by linarith
    positivity
  linarith

/-- Four-element reserve product bound `5 * u ≤ π * (1 - π) * (5 + 8 * u)` for `π = t + u - t * u`
and `0 ≤ u ≤ t ≤ capRoot 4`. -/
theorem dReserve_four_pi_bound {t u : ℝ}
    (hu0 : 0 ≤ u) (hut : u ≤ t) (htT : t ≤ capRoot 4) :
    5 * u ≤ (t + u - t * u) * (1 - (t + u - t * u)) * (5 + 8 * u) := by
  set T := capRoot 4
  have hT_low : 1 / 3 ≤ T := capRoot_four_bounds.1
  have hT_high : T ≤ 9 / 26 := capRoot_four_bounds.2
  have hu9 : u ≤ 9 / 26 := (hut.trans htT).trans hT_high
  let J : ℝ → ℝ → ℝ := fun x y ↦
    (1 - x) * (1 - y) * (x + (1 - x) * y) * (5 + 8 * y) - 5 * y
  have hJu : 0 ≤ J u u := by
    have hid : J u u =
        u * (112687 / 228488 +
          (9 / 26 - u) * ((114417 / 8788 - 315 / 13 * u ^ 2) + 8 * u ^ 3 + 3925 / 338 * u)) := by
      dsimp [J]
      ring
    rw [hid]
    have hu_sq : u ^ 2 ≤ (9 / 26 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu9 2
    have hbr : 0 ≤ 114417 / 8788 - 315 / 13 * u ^ 2 := by
      norm_num at hu_sq
      linarith
    have : 0 ≤ 9 / 26 - u := sub_nonneg.mpr hu9
    positivity
  have hJ_third : 0 ≤ J (1 / 3) u := by
    have hid : (9 / 26 : ℝ) * J (1 / 3) u =
        (9 / 26 - u) * (10 / 9 : ℝ) + u * (7103 / 39546 : ℝ) +
          u * (9 / 26 - u) * ((9 / 26) * (4 / 9) + (32 / 9) * (9 / 26) * (u + 9 / 26)) := by
      dsimp [J]
      ring
    have : 0 ≤ 9 / 26 - u := sub_nonneg.mpr hu9
    have hmul : 0 ≤ (9 / 26 : ℝ) * J (1 / 3) u := by rw [hid]; positivity
    linarith
  have hJ_nine26 : 0 ≤ J (9 / 26) u := by
    have hid : (9 / 26 : ℝ) * J (9 / 26) u =
        (9 / 26 - u) * (765 / 676 : ℝ) + u * (1014183 / 5940688 : ℝ) +
          u * (9 / 26 - u) *
            ((9 / 26) * (357 / 676) + (2312 / 676) * (9 / 26) * (u + 9 / 26)) := by
      dsimp [J]
      ring
    have : 0 ≤ 9 / 26 - u := sub_nonneg.mpr hu9
    have hmul : 0 ≤ (9 / 26 : ℝ) * J (9 / 26) u := by rw [hid]; positivity
    linarith
  have hJT : 0 ≤ J T u := by
    have hid : (9 / 26 - 1 / 3 : ℝ) * J T u =
        (9 / 26 - T) * J (1 / 3) u + (T - 1 / 3) * J (9 / 26) u +
          (1 - u) ^ 2 * (5 + 8 * u) * (9 / 26 - 1 / 3) * (T - 1 / 3) * (9 / 26 - T) := by
      dsimp [J]
      ring
    have : 0 ≤ 9 / 26 - T := sub_nonneg.mpr hT_high
    have : 0 ≤ T - 1 / 3 := sub_nonneg.mpr hT_low
    have hmul : 0 ≤ (9 / 26 - 1 / 3 : ℝ) * J T u := by rw [hid]; positivity
    linarith
  have hJt : 0 ≤ J t u := by
    by_cases huT_eq : u = T
    · have ht_eq : t = u := le_antisymm (htT.trans_eq huT_eq.symm) hut
      subst ht_eq
      exact hJu
    · have huT_lt : u < T := lt_of_le_of_ne (hut.trans htT) huT_eq
      have hid : (T - u) * J t u =
          (T - t) * J u u + (t - u) * J T u +
            (1 - u) ^ 2 * (5 + 8 * u) * (T - u) * (t - u) * (T - t) := by
        dsimp [J]
        ring
      have : 0 ≤ T - t := sub_nonneg.mpr htT
      have : 0 ≤ t - u := sub_nonneg.mpr hut
      have : 0 < T - u := sub_pos.mpr huT_lt
      have hmul : 0 ≤ (T - u) * J t u := by rw [hid]; positivity
      exact nonneg_of_mul_nonneg_right hmul (sub_pos.mpr huT_lt)
  have hJ_rewrite : J t u = (t + u - t * u) * (1 - (t + u - t * u)) * (5 + 8 * u) - 5 * u := by
    dsimp [J]
    ring
  linarith

end Papers.arxiv_2608_00081

end
