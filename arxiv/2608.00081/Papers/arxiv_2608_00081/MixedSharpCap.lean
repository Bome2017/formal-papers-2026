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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2608_00081.DCoreReserve

/-!
# Cap-Root Enclosures, Moment Reserve, and Direct-Cap Reduction (`arXiv:2608.00081v1`)

This module formalizes the small cap-root brackets, asymptotic cap-complement power bounds,
integral representation and scaling moment reserve for `delta k`, and the reduction of the
direct-cap sharp mixed inequality to the cap endpoint for Alexey Yashunsky and Dmitrii Tabalin,
*Value distributions for read-once polynomials on finite fields* (`arXiv:2608.00081v1`), under
standard Lean axioms.

## Main Declarations

* `capRoot_bounds_four` through `capRoot_bounds_ten`, `cap_complement_pow_le`, and
  `four_div_three_mul_le_one_sub_capRoot_pow`: thousandth-precision rational enclosures for small
  cap roots and upper and lower asymptotic bounds on `(1 - capRoot k) ^ (k - 1)`.
* `delta_eq_mul_integral`: integral representation `delta k x = k * ∫ r in 0..x,
  (x - r) * (1 - r) ^ (k - 2)` for `2 ≤ k`.
* `mixedGeomSum`, `mixedPhi`, `direct_cap_of_one_le_mixedPhi`, `mixedPhi_capRoot_le_mixedPhi`,
  `mixedPhi_b_mono_of_five_le`, and `one_le_mixedPhi_four`: direct-cap reduction via the moment
  reserve, monotonicity of `mixedPhi k b p` in `p` and `b`, and the direct-cap bound at `k = 4`.

## Source Correspondence

* `app:mixed-sharp` (`all_q_standalone.tex:1873-2030`): `capRoot_bounds_four`..`capRoot_bounds_ten`,
  `cap_complement_pow_le`, `four_div_three_mul_le_one_sub_capRoot_pow`, `delta_eq_mul_integral`,
  `mixedGeomSum`, `mixedPhi`, `direct_cap_of_one_le_mixedPhi`, `mixedPhi_capRoot_le_mixedPhi`,
  `mixedPhi_b_mono_of_five_le`, `one_le_mixedPhi_four`.
-/

public section

namespace Papers.arxiv_2608_00081

open scoped BigOperators

/-! ## Small cap-root brackets and cap-complement power bounds -/

/-- Exact cap-complement identity `k * (1 - capRoot k) + (k - 2) * (1 - capRoot k) ^ k = k - 1`. -/
theorem cap_complement_eq {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * (1 - capRoot k) + ((k : ℝ) - 2) * (1 - capRoot k) ^ k = (k : ℝ) - 1 := by
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by
    linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  have hcap := capFunc_capRoot hk
  set a := 1 - capRoot k
  have hT : capRoot k = 1 - a := by dsimp [a]; ring
  rw [hT, capFunc_eq, psi_one_sub] at hcap
  field_simp [hk1] at hcap
  linarith

/-- Thousandth-precision rational enclosure for `capRoot 4`. -/
theorem capRoot_bounds_four : 343 / 1000 ≤ capRoot 4 ∧ capRoot 4 ≤ 344 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [le_capRoot_iff (k := 4) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num
  · rw [capRoot_le_iff (k := 4) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num

/-- Thousandth-precision rational enclosure for `capRoot 5`. -/
theorem capRoot_bounds_five : 300 / 1000 ≤ capRoot 5 ∧ capRoot 5 ≤ 301 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [le_capRoot_iff (k := 5) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num
  · rw [capRoot_le_iff (k := 5) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num

/-- Thousandth-precision rational enclosure for `capRoot 6`. -/
theorem capRoot_bounds_six : 268 / 1000 ≤ capRoot 6 ∧ capRoot 6 ≤ 269 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [le_capRoot_iff (k := 6) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num
  · rw [capRoot_le_iff (k := 6) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num

/-- Thousandth-precision rational enclosure for `capRoot 7`. -/
theorem capRoot_bounds_seven : 243 / 1000 ≤ capRoot 7 ∧ capRoot 7 ≤ 244 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [le_capRoot_iff (k := 7) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num
  · rw [capRoot_le_iff (k := 7) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num

/-- Thousandth-precision rational enclosure for `capRoot 8`. -/
theorem capRoot_bounds_eight : 223 / 1000 ≤ capRoot 8 ∧ capRoot 8 ≤ 224 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [le_capRoot_iff (k := 8) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num
  · rw [capRoot_le_iff (k := 8) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num

/-- Thousandth-precision rational enclosure for `capRoot 9`. -/
theorem capRoot_bounds_nine : 207 / 1000 ≤ capRoot 9 ∧ capRoot 9 ≤ 208 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [le_capRoot_iff (k := 9) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num
  · rw [capRoot_le_iff (k := 9) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num

/-- Thousandth-precision rational enclosure for `capRoot 10`. -/
theorem capRoot_bounds_ten : 193 / 1000 ≤ capRoot 10 ∧ capRoot 10 ≤ 194 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [le_capRoot_iff (k := 10) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num
  · rw [capRoot_le_iff (k := 10) (by omega) ⟨by norm_num, by norm_num⟩, capFunc_eq, psi_eq]
    norm_num

/-- Upper bound `(1 - capRoot k) ^ (k - 1) ≤ 1 / (2 * Real.sqrt (k - 1))` for `6 ≤ k`. -/
theorem cap_complement_pow_le {k : ℕ} (hk : 6 ≤ k) :
    (1 - capRoot k) ^ (k - 1) ≤ 1 / (2 * Real.sqrt ((k : ℝ) - 1)) :=
  one_sub_capRoot_pow_le_inv_two_sqrt hk

/-- Lower bound `4 / (3 * (k - 1)) ≤ (1 - capRoot k) ^ (k - 1)` for `11 ≤ k`. -/
theorem four_div_three_mul_le_one_sub_capRoot_pow {k : ℕ} (hk : 11 ≤ k) :
    4 / (3 * ((k : ℝ) - 1)) ≤ (1 - capRoot k) ^ (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 10 ≤ n := by omega
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  set a := 1 - capRoot (n + 1)
  set s := a ^ n
  have hn_pos : (0 : ℝ) < n := by positivity
  have ha_pos : 0 < a := sub_pos.mpr (capRoot_mem_Ioo (by omega)).2
  by_contra hlt
  push Not at hlt
  have hcap := cap_complement_eq (k := n + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hcap
  have ha_pow : a ^ (n + 1) = a * s := by dsimp [s]; rw [pow_succ, mul_comm]
  have hE₀_pos : 0 < 7 / 3 - 4 / (3 * (n : ℝ)) := by
    have : 4 / (3 * (n : ℝ)) ≤ 4 / 30 := by
      refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
      have : (10 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    linarith
  have ha_gt : 1 / (1 + (7 / 3 - 4 / (3 * (n : ℝ))) / (n : ℝ)) < a := by
    have h1 : ((n : ℝ) - 1) * s < ((n : ℝ) - 1) * (4 / (3 * (n : ℝ))) :=
      mul_lt_mul_of_pos_left hlt (by
        have : (10 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith)
    have h2 : (n : ℝ) + 1 + ((n : ℝ) - 1) * (4 / (3 * (n : ℝ))) =
        (n : ℝ) * (1 + (7 / 3 - 4 / (3 * (n : ℝ))) / (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    have hmul : (n : ℝ) < a * ((n : ℝ) * (1 + (7 / 3 - 4 / (3 * (n : ℝ))) / (n : ℝ))) := by
      rw [← h2]; rw [ha_pow] at hcap; nlinarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hs_gt : 1 / (1 + (7 / 3 - 4 / (3 * (n : ℝ))) / (n : ℝ)) ^ n < s := by
    dsimp [s]
    simpa [one_pow] using pow_lt_pow_left₀ ha_gt (by positivity) (by omega : n ≠ 0)
  have hpow_le : (1 + (7 / 3 - 4 / (3 * (n : ℝ))) / (n : ℝ)) ^ n ≤ 3 * (n : ℝ) / 4 := by
    by_cases hn13 : n ≤ 13
    · interval_cases n <;> norm_num
    · push Not at hn13
      have hE₀_lt : 7 / 3 - 4 / (3 * (n : ℝ)) ≤ 7 / 3 := by
        linarith [show 0 ≤ 4 / (3 * (n : ℝ)) by positivity]
      have hstep1 : 1 + (7 / 3 - 4 / (3 * (n : ℝ))) / (n : ℝ) ≤
          Real.exp ((7 / 3 : ℝ) / (n : ℝ)) := by
        have hle : (7 / 3 - 4 / (3 * (n : ℝ))) / (n : ℝ) ≤ (7 / 3 : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right hE₀_lt hn_pos.le
        linarith [Real.add_one_le_exp ((7 / 3 : ℝ) / (n : ℝ))]
      have hstep2 : (1 + (7 / 3 - 4 / (3 * (n : ℝ))) / (n : ℝ)) ^ n ≤ Real.exp (7 / 3) := by
        calc
          (1 + (7 / 3 - 4 / (3 * (n : ℝ))) / (n : ℝ)) ^ n ≤
              (Real.exp ((7 / 3 : ℝ) / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity) hstep1 n
          _ = Real.exp ((n : ℝ) * ((7 / 3 : ℝ) / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp (7 / 3) := by rw [mul_div_cancel₀ _ hn_pos.ne']
      have hexp : Real.exp (7 / 3) ≤ 21 / 2 := by
        have he1 : Real.exp 1 < 68 / 25 := by linarith [Real.exp_one_lt_d9]
        have hcube : (Real.exp (7 / 3)) ^ 3 = (Real.exp 1) ^ 7 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        have hpow7 : (Real.exp 1) ^ 7 < (21 / 2 : ℝ) ^ 3 := by
          calc
            (Real.exp 1) ^ 7 < (68 / 25 : ℝ) ^ 7 :=
              pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by omega)
            _ < (21 / 2 : ℝ) ^ 3 := by norm_num
        by_contra hge
        push Not at hge
        have : (21 / 2 : ℝ) ^ 3 < (Real.exp (7 / 3)) ^ 3 :=
          pow_lt_pow_left₀ hge (by norm_num) (by omega)
        linarith
      have hn14 : (14 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn13
      linarith
  have hinv_ge : 4 / (3 * (n : ℝ)) ≤ 1 / (1 + (7 / 3 - 4 / (3 * (n : ℝ))) / (n : ℝ)) ^ n := by
    have := one_div_le_one_div_of_le (by positivity) hpow_le
    simpa [one_div_div] using this
  linarith

/-! ## Integral representation and scaling moment reserve -/

/-- Integral representation `delta k x = k * ∫ r in 0..x, (x - r) * (1 - r) ^ (k - 2)` for
`2 ≤ k`. -/
theorem delta_eq_mul_integral {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    delta k x = (k : ℝ) * ∫ r in (0 : ℝ)..x, (x - r) * (1 - r) ^ (k - 2) := by
  set N := k - 2
  have hk_eq : k = N + 2 := by omega
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  let F : ℝ → ℝ := fun r ↦
    -(x - r) * (1 - r) ^ (N + 1) / ((N : ℝ) + 1) +
      (1 - r) ^ (N + 2) / (((N : ℝ) + 1) * ((N : ℝ) + 2))
  have hderiv : ∀ r ∈ Set.uIcc 0 x, HasDerivAt F ((x - r) * (1 - r) ^ N) r := by
    intro r _
    have hsub1 : HasDerivAt (fun z : ℝ ↦ -(x - z)) 1 r := by
      have h : HasDerivAt (fun z : ℝ ↦ x - z) (-1) r := by
        simpa using (hasDerivAt_const r x).fun_sub (hasDerivAt_id r)
      simpa using h.fun_neg
    have hsub2 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
    have hp1 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (N + 1))
        (((N : ℝ) + 1) * (1 - r) ^ N * (-1)) r :=
      (hsub2.pow (N + 1)).congr_deriv (by push_cast; ring)
    have hp2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (N + 2))
        (((N : ℝ) + 2) * (1 - r) ^ (N + 1) * (-1)) r :=
      (hsub2.pow (N + 2)).congr_deriv (by push_cast; ring)
    have hd1 := (hsub1.fun_mul hp1).div_const ((N : ℝ) + 1)
    have hd2 := hp2.div_const (((N : ℝ) + 1) * ((N : ℝ) + 2))
    refine (hd1.fun_add hd2).congr_deriv ?_
    rw [pow_succ' (1 - r) N]
    field_simp [hN1_pos.ne', hN2_pos.ne']
    ring
  have hint : IntervalIntegrable (fun r : ℝ ↦ (x - r) * (1 - r) ^ N) MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous (fun r : ℝ ↦ (x - r) * (1 - r) ^ N)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [delta_eq, psi_eq, hk_eq]
  simp only [Nat.cast_add, Nat.cast_ofNat, sub_self, neg_zero, zero_mul, zero_div, zero_add,
    sub_zero, one_pow]
  have hcast : ((N : ℝ) + 2 - 1) = (N : ℝ) + 1 := by ring
  rw [hcast]
  field_simp [hN1_pos.ne', hN2_pos.ne']
  ring

private lemma moment_reserve_ineq {k : ℕ} (hk : 4 ≤ k) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    p * delta k p ≤
      (3 + ((k : ℝ) - 2) * p) *
        (delta k p - ((k : ℝ) / ((k : ℝ) + 1)) * delta (k + 1) p) := by
  set N := k - 2
  have hk_eq : k = N + 2 := by omega
  have hN_cast : ((k : ℝ) - 2) = (N : ℝ) := by rw [hk_eq]; push_cast; ring
  have hk1_eq : k - 1 = N + 1 := by omega
  have hk1_cast : ((k : ℝ) - 1) = (N : ℝ) + 1 := by rw [hk_eq]; push_cast; ring
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    linarith [show (4 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_add_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let F₁ : ℝ → ℝ := fun r ↦
    -(k : ℝ) * (p - r) * (1 - r) ^ (k - 1) / ((k : ℝ) - 1) +
      (1 - r) ^ k / ((k : ℝ) - 1)
  let F₂ : ℝ → ℝ := fun r ↦
    F₁ r -
      (-(k : ℝ) * (p - r) * (1 - r) ^ k / (k : ℝ) +
        (k : ℝ) * (1 - r) ^ (k + 1) / ((k : ℝ) * ((k : ℝ) + 1)))
  let H : ℝ → ℝ := fun r ↦
    (3 + (N : ℝ) * p) * F₂ r - p * F₁ r + (k : ℝ) * r * (p - r) ^ 2 * (1 - r) ^ N
  have hs1 : ∀ r : ℝ, HasDerivAt (fun z : ℝ ↦ -(k : ℝ) * (p - z)) (k : ℝ) r := fun r ↦ by
    simpa using (((hasDerivAt_const r p).fun_sub (hasDerivAt_id r)).const_mul
      (-(k : ℝ))).congr_deriv (by ring)
  have hs2 : ∀ r : ℝ, HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) r := fun r ↦ by
    simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
  have hdF₁ : ∀ r : ℝ, HasDerivAt F₁ ((k : ℝ) * (p - r) * (1 - r) ^ N) r := by
    intro r
    have hp1 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (k - 1))
        (((k : ℝ) - 1) * (1 - r) ^ N * (-1)) r := by
      have h : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (k - 1))
          (((k - 1 : ℕ) : ℝ) * (1 - r) ^ (k - 1 - 1) * (-1)) r :=
        (hasDerivAt_pow (k - 1) (1 - r)).comp r (hs2 r)
      exact h.congr_deriv (by
        rw [show k - 1 - 1 = N by omega, Nat.cast_sub (by omega), Nat.cast_one])
    have hp2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ k)
        ((k : ℝ) * (1 - r) ^ (k - 1) * (-1)) r :=
      (hasDerivAt_pow k (1 - r)).comp r (hs2 r)
    have hd1 := ((hs1 r).fun_mul hp1).div_const ((k : ℝ) - 1)
    have hd2 := hp2.div_const ((k : ℝ) - 1)
    refine (hd1.fun_add hd2).congr_deriv ?_
    rw [hk1_eq, pow_succ' (1 - r) N]
    field_simp [hk1_pos.ne']
    ring
  have hdF₂ : ∀ r : ℝ, HasDerivAt F₂ ((k : ℝ) * r * (p - r) * (1 - r) ^ N) r := by
    intro r
    have hp1 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ k)
        ((k : ℝ) * (1 - r) ^ (k - 1) * (-1)) r :=
      (hasDerivAt_pow k (1 - r)).comp r (hs2 r)
    have hp2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (k + 1))
        (((k : ℝ) + 1) * (1 - r) ^ k * (-1)) r := by
      have h := (hasDerivAt_pow (k + 1) (1 - r)).comp r (hs2 r)
      exact h.congr_deriv (by rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one])
    have hd1 := ((hs1 r).fun_mul hp1).div_const (k : ℝ)
    have hd2 := (hp2.const_mul (k : ℝ)).div_const ((k : ℝ) * ((k : ℝ) + 1))
    refine ((hdF₁ r).fun_sub (hd1.fun_add hd2)).congr_deriv ?_
    have hk_pow1 : (1 - r) ^ (k - 1) = (1 - r) * (1 - r) ^ N := by
      rw [hk1_eq, pow_succ']
    have hk_pow2 : (1 - r) ^ k = (1 - r) ^ 2 * (1 - r) ^ N := by
      rw [hk_eq, pow_add]; ring
    rw [hk_pow1, hk_pow2]
    field_simp [hk_pos.ne', hk_add_pos.ne']
    ring
  have hdH : ∀ r : ℝ,
      HasDerivAt H ((k : ℝ) * (N : ℝ) * (1 - p) * r ^ 2 * (p - r) * (1 - r) ^ (N - 1)) r := by
    intro r
    have hpoly : HasDerivAt (fun z : ℝ ↦ (k : ℝ) * z * (p - z) ^ 2)
        ((k : ℝ) * (p - r) ^ 2 - 2 * (k : ℝ) * r * (p - r)) r := by
      have h1 : HasDerivAt (fun z : ℝ ↦ (k : ℝ) * z) (k : ℝ) r := by
        simpa using (hasDerivAt_id r).const_mul (k : ℝ)
      have hsub : HasDerivAt (fun z : ℝ ↦ p - z) (-1) r := by
        simpa using (hasDerivAt_const r p).fun_sub (hasDerivAt_id r)
      have h2 : HasDerivAt (fun z : ℝ ↦ (p - z) ^ 2) (2 * (p - r) * (-1)) r :=
        ((hasDerivAt_pow 2 (p - r)).comp r hsub).congr_deriv (by push_cast; ring)
      exact (h1.fun_mul h2).congr_deriv (by ring)
    have hpN : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ N)
        ((N : ℝ) * (1 - r) ^ (N - 1) * (-1)) r :=
      (hasDerivAt_pow N (1 - r)).comp r (hs2 r)
    have hd3 := hpoly.fun_mul hpN
    refine ((((hdF₂ r).const_mul (3 + (N : ℝ) * p)).fun_sub ((hdF₁ r).const_mul p)).fun_add
      hd3).congr_deriv ?_
    have hN1 : (1 - r) ^ N = (1 - r) * (1 - r) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    rw [hN1]
    ring
  have hmono : MonotoneOn H (Set.Icc 0 p) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 p)
      (fun r _ ↦ (hdH r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hdH r).hasDerivWithinAt) ?_
    intro r hr
    have hr' := interior_subset hr
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    have hpr : 0 ≤ p - r := sub_nonneg.mpr hr'.2
    have h1r : 0 ≤ 1 - r := by linarith [hp.2, hr'.2]
    positivity
  have hle := hmono ⟨le_rfl, hp.1⟩ ⟨hp.1, le_rfl⟩ hp.1
  have hF₁_diff : F₁ p - F₁ 0 = delta k p := by
    dsimp [F₁]
    rw [delta_eq, psi_eq]
    simp only [sub_self, mul_zero, sub_zero, one_pow]
    field_simp [hk1_pos.ne']
    ring
  have hF₂_diff : F₂ p - F₂ 0 =
      delta k p - ((k : ℝ) / ((k : ℝ) + 1)) * delta (k + 1) p := by
    have hsub : F₂ p - F₂ 0 = (F₁ p - F₁ 0) -
        ((-(k : ℝ) * (p - p) * (1 - p) ^ k / (k : ℝ) +
          (k : ℝ) * (1 - p) ^ (k + 1) / ((k : ℝ) * ((k : ℝ) + 1))) -
         (-(k : ℝ) * (p - 0) * (1 - 0) ^ k / (k : ℝ) +
          (k : ℝ) * (1 - 0) ^ (k + 1) / ((k : ℝ) * ((k : ℝ) + 1)))) := by
      dsimp [F₂]; ring
    rw [hsub, hF₁_diff, delta_eq (k + 1), psi_eq (k + 1)]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sub_self, mul_zero, sub_zero,
      one_pow]
    field_simp [hk_pos.ne', hk_add_pos.ne']
    ring
  have hH_diff : H p - H 0 =
      (3 + (N : ℝ) * p) * (F₂ p - F₂ 0) - p * (F₁ p - F₁ 0) := by
    dsimp [H]; ring
  rw [hF₁_diff, hF₂_diff] at hH_diff
  rw [hN_cast]
  linarith

private lemma delta_scale_lower_bound {k : ℕ} (hk : 4 ≤ k) {b p : ℝ}
    (hb : b ∈ Set.Icc 0 1) (hp : p ∈ Set.Icc 0 1) :
    b ^ 2 * (1 - b ^ (k - 2)) * delta k p +
      b ^ 2 * ((k : ℝ) - 2) * (1 - b) *
        (delta k p - ((k : ℝ) / ((k : ℝ) + 1)) * delta (k + 1) p) ≤
      delta k (b * p) - b ^ k * delta k p := by
  set N := k - 2
  set t := 1 - b
  have hk2 : 2 ≤ k := by omega
  have hk_eq : k = N + 2 := by omega
  have hN_cast : ((k : ℝ) - 2) = (N : ℝ) := by rw [hk_eq]; push_cast; ring
  have hk_add_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let D : ℝ → ℝ := fun x ↦
    delta k (b * x) - b ^ k * delta k x - b ^ 2 * (1 - b ^ N) * delta k x -
      b ^ 2 * (N : ℝ) * t * (delta k x - ((k : ℝ) / ((k : ℝ) + 1)) * delta (k + 1) x)
  let D' : ℝ → ℝ := fun x ↦
    b * (1 - psiDeriv k (b * x)) - b ^ k * (1 - psiDeriv k x) -
      b ^ 2 * (1 - b ^ N) * (1 - psiDeriv k x) -
      b ^ 2 * (N : ℝ) * t *
        ((1 - psiDeriv k x) - ((k : ℝ) / ((k : ℝ) + 1)) * (1 - psiDeriv (k + 1) x))
  have hdD : ∀ x : ℝ, HasDerivAt D (D' x) x := by
    intro x
    have hd1 : HasDerivAt (fun z : ℝ ↦ delta k (b * z)) (b * (1 - psiDeriv k (b * x))) x := by
      have hmul : HasDerivAt (fun z : ℝ ↦ b * z) b x := by
        simpa using (hasDerivAt_id x).const_mul b
      exact ((hasDerivAt_delta k (b * x)).comp x hmul).congr_deriv (by ring)
    have hd2 := (hasDerivAt_delta k x).const_mul (b ^ k)
    have hd3 := (hasDerivAt_delta k x).const_mul (b ^ 2 * (1 - b ^ N))
    have hd4 := ((hasDerivAt_delta k x).fun_sub
      ((hasDerivAt_delta (k + 1) x).const_mul
        ((k : ℝ) / ((k : ℝ) + 1)))).const_mul (b ^ 2 * (N : ℝ) * t)
    exact ((hd1.fun_sub hd2).fun_sub hd3).fun_sub hd4
  have hdD' : ∀ x : ℝ, HasDerivAt D'
      ((k : ℝ) * b ^ 2 * ((1 - b * x) ^ N - (1 + (N : ℝ) * t * x) * (1 - x) ^ N)) x := by
    intro x
    have hk1_ne : ((k : ℝ) - 1) ≠ 0 := by
      linarith [show (4 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hd_sub : ∀ c : ℝ, HasDerivAt (fun z : ℝ ↦ 1 - c * z) (-c) x := fun c ↦ by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul c)
    have h1 : ∀ c : ℝ,
        HasDerivAt (fun z : ℝ ↦ 1 - psiDeriv k (c * z))
          ((k : ℝ) * c * (1 - c * x) ^ N) x := by
      intro c
      have heq : (fun z : ℝ ↦ 1 - psiDeriv k (c * z)) =
          fun z : ℝ ↦ (k : ℝ) * (1 - (1 - c * z) ^ (N + 1)) / ((k : ℝ) - 1) := by
        ext z
        rw [psiDeriv_eq, show k - 1 = N + 1 by omega]
        field_simp [hk1_ne]; ring
      rw [heq]
      have hp1 : HasDerivAt (fun z : ℝ ↦ (1 - c * z) ^ (N + 1))
          (((N : ℝ) + 1) * (1 - c * x) ^ N * (-c)) x :=
        ((hd_sub c).pow (N + 1)).congr_deriv (by push_cast; ring)
      refine ((((hasDerivAt_const x (1 : ℝ)).fun_sub hp1).const_mul
        (k : ℝ)).div_const ((k : ℝ) - 1)).congr_deriv ?_
      have hk1_cast : ((k : ℝ) - 1) = (N : ℝ) + 1 := by rw [hk_eq]; push_cast; ring
      rw [hk1_cast]
      field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]; ring
    have h1_id : HasDerivAt (fun z : ℝ ↦ 1 - psiDeriv k z) ((k : ℝ) * (1 - x) ^ N) x := by
      simpa only [one_mul, mul_one] using h1 1
    have h2 : HasDerivAt (fun z : ℝ ↦ 1 - psiDeriv (k + 1) z)
        (((k : ℝ) + 1) * (1 - x) ^ (N + 1)) x := by
      have heq : (fun z : ℝ ↦ 1 - psiDeriv (k + 1) z) =
          fun z : ℝ ↦ ((k : ℝ) + 1) * (1 - (1 - z) ^ (N + 2)) / (k : ℝ) := by
        ext z
        rw [psiDeriv_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
          hk_eq]
        field_simp [hk_ne]; ring
      rw [heq]
      have hs : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have hp2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (N + 2))
          (((N : ℝ) + 2) * (1 - x) ^ (N + 1) * (-1)) x :=
        (hs.pow (N + 2)).congr_deriv (by push_cast; ring)
      refine ((((hasDerivAt_const x (1 : ℝ)).fun_sub hp2).const_mul
        ((k : ℝ) + 1)).div_const (k : ℝ)).congr_deriv ?_
      have hk_cast : (k : ℝ) = (N : ℝ) + 2 := by rw [hk_eq]; push_cast; ring
      rw [hk_cast]
      field_simp [show (N : ℝ) + 2 ≠ 0 by positivity]; ring
    have ha := (h1 b).const_mul b
    have hb1 := h1_id.const_mul (b ^ k)
    have hc1 := h1_id.const_mul (b ^ 2 * (1 - b ^ N))
    have hd1 := (h1_id.fun_sub (h2.const_mul ((k : ℝ) / ((k : ℝ) + 1)))).const_mul
      (b ^ 2 * (N : ℝ) * t)
    have htot : HasDerivAt D' _ x := ((ha.fun_sub hb1).fun_sub hc1).fun_sub hd1
    refine htot.congr_deriv ?_
    have hbk : b ^ k = b ^ 2 * b ^ N := by rw [hk_eq, pow_add]; ring
    have hpN1 : (1 - x) ^ (N + 1) = (1 - x) * (1 - x) ^ N := pow_succ' (1 - x) N
    rw [hbk, hpN1]
    field_simp [hk_add_pos.ne']
    ring
  have hD'_mono : MonotoneOn D' (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun x _ ↦ (hdD' x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdD' x).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have ht_nn : 0 ≤ t := sub_nonneg.mpr hb.2
    have h1x_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx'.2
    have htx_nn : 0 ≤ t * x := mul_nonneg ht_nn hx'.1
    have hbern : 1 + (N : ℝ) * (t * x) ≤ (1 + t * x) ^ N :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t * x) N
    have hprod_le : (1 + t * x) * (1 - x) ≤ 1 - b * x := by
      dsimp [t]; nlinarith [ht_nn, hx'.1]
    have hpow_le : (1 + (N : ℝ) * t * x) * (1 - x) ^ N ≤ (1 - b * x) ^ N := by
      calc
        (1 + (N : ℝ) * t * x) * (1 - x) ^ N =
            (1 + (N : ℝ) * (t * x)) * (1 - x) ^ N := by ring
        _ ≤ (1 + t * x) ^ N * (1 - x) ^ N :=
          mul_le_mul_of_nonneg_right hbern (pow_nonneg h1x_nn N)
        _ = ((1 + t * x) * (1 - x)) ^ N := (mul_pow _ _ _).symm
        _ ≤ (1 - b * x) ^ N :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) h1x_nn) hprod_le N
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hpow_le)
  have hD'0 : D' 0 = 0 := by
    dsimp [D']
    rw [mul_zero, psiDeriv_zero hk2, psiDeriv_zero (k := k + 1) (by omega)]
    ring
  have hD_mono : MonotoneOn D (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun x _ ↦ (hdD x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdD x).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have := hD'_mono ⟨le_rfl, zero_le_one⟩ hx' hx'.1
    linarith [hD'0]
  have hD0 : D 0 = 0 := by
    dsimp [D]; simp only [mul_zero, delta_zero]; ring
  have hDp := hD_mono ⟨le_rfl, zero_le_one⟩ hp hp.1
  rw [hD0] at hDp
  dsimp [D, t] at hDp
  rw [hN_cast]
  linarith

/-! ## Auxiliary function `mixedPhi` and reduction to `b = 1 - capRoot k` -/

/-- Partial geometric sum `∑ j ∈ Finset.range n, b ^ j` appearing in the direct-cap reduction. -/
noncomputable def mixedGeomSum (n : ℕ) (b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, b ^ j

theorem mixedGeomSum_def :
    mixedGeomSum = fun (n : ℕ) (b : ℝ) ↦ ∑ j ∈ Finset.range n, b ^ j := by rfl

theorem mixedGeomSum_eq (n : ℕ) (b : ℝ) :
    mixedGeomSum n b = ∑ j ∈ Finset.range n, b ^ j := by rfl

theorem one_sub_mul_mixedGeomSum (n : ℕ) (b : ℝ) :
    (1 - b) * mixedGeomSum n b = 1 - b ^ n := by
  rw [mixedGeomSum_eq]
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem mixedGeomSum_pos {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 ≤ b) :
    0 < mixedGeomSum n b := by
  rw [mixedGeomSum_eq]
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hle : (1 : ℝ) ≤ ∑ j ∈ Finset.range n, b ^ j := by
    simpa using Finset.single_le_sum (fun j _ ↦ pow_nonneg hb j) h0
  linarith

/-- Direct-cap auxiliary ratio governing the sharp mixed inequality on `p, t ∈ [0, capRoot k]`. -/
noncomputable def mixedPhi (k : ℕ) (b p : ℝ) : ℝ :=
  mixedGeomSum (k - 1) b * (1 - b * p) ^ (k - 1) *
    (3 + ((k : ℝ) - 2) * p) / (3 + ((k : ℝ) - 2) * (1 - b) * p)

theorem mixedPhi_def :
    mixedPhi = fun (k : ℕ) (b p : ℝ) ↦
      mixedGeomSum (k - 1) b * (1 - b * p) ^ (k - 1) *
        (3 + ((k : ℝ) - 2) * p) / (3 + ((k : ℝ) - 2) * (1 - b) * p) := by rfl

theorem mixedPhi_eq (k : ℕ) (b p : ℝ) :
    mixedPhi k b p =
      mixedGeomSum (k - 1) b * (1 - b * p) ^ (k - 1) *
        (3 + ((k : ℝ) - 2) * p) / (3 + ((k : ℝ) - 2) * (1 - b) * p) := by rfl

/-- Reduction of the direct-cap sharp mixed inequality to `1 ≤ mixedPhi k (1 - t) p`. -/
theorem direct_cap_of_one_le_mixedPhi {k : ℕ} (hk : 4 ≤ k) {p t : ℝ}
    (hp : p ∈ Set.Icc 0 1) (ht0 : 0 ≤ t) (htT : t ≤ capRoot k)
    (hPhi : 1 ≤ mixedPhi k (1 - t) p) :
    (1 - t) ^ k * delta k p ≤
      delta k ((1 - t) * p - ((k : ℝ) - 2) * psi k t * delta k p) := by
  have hk2 : 2 ≤ k := by omega
  set n := k - 1
  set N := k - 2
  set b := 1 - t
  have hn_cast : (n : ℝ) = (k : ℝ) - 1 := by dsimp [n]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hN_cast : (N : ℝ) = (k : ℝ) - 2 := by dsimp [N]; rw [Nat.cast_sub hk2, Nat.cast_ofNat]
  have ht1 : t ≤ 1 := htT.trans (capRoot_le_one k)
  have hb_mem : b ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr ht1, by dsimp [b]; linarith⟩
  have hcap_t : 2 * t + ((k : ℝ) - 2) * psi k t ≤ 1 := by
    have := (le_capRoot_iff hk2 ⟨ht0, ht1⟩).mp htT
    rwa [capFunc_eq] at this
  have hNpsi_le_b : ((k : ℝ) - 2) * psi k t ≤ b := by dsimp [b]; linarith
  have hpsi_t_nn : 0 ≤ psi k t := psi_nonneg hk2 ⟨ht0, ht1⟩
  have hdelta_nn : 0 ≤ delta k p := delta_nonneg hk2 hp
  have hdelta_le_p : delta k p ≤ p := by
    rw [delta_eq]; linarith [psi_nonneg hk2 hp]
  set x₀ := b * p - ((k : ℝ) - 2) * psi k t * delta k p
  have hx₀_nn : 0 ≤ x₀ := by
    have h2 : ((k : ℝ) - 2) * psi k t * delta k p ≤ b * p :=
      mul_le_mul hNpsi_le_b hdelta_le_p hdelta_nn hb_mem.1
    dsimp [x₀]; linarith
  have hbp_mem : b * p ∈ Set.Icc 0 1 :=
    ⟨mul_nonneg hb_mem.1 hp.1, (mul_le_mul hb_mem.2 hp.2 hp.1 zero_le_one).trans_eq (mul_one 1)⟩
  have hx₀_le_bp : x₀ ≤ b * p := by
    have : 0 ≤ ((k : ℝ) - 2) * psi k t * delta k p :=
      mul_nonneg (mul_nonneg (by linarith [show (4 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk])
        hpsi_t_nn) hdelta_nn
    dsimp [x₀]; linarith
  have hx₀_mem : x₀ ∈ Set.Icc 0 1 := ⟨hx₀_nn, hx₀_le_bp.trans hbp_mem.2⟩
  have htan := psi_le_add_psiDeriv hk2 hx₀_mem hbp_mem
  have hdelta_tan : delta k (b * p) -
      ((k : ℝ) - 2) * psi k t * delta k p * (1 - psiDeriv k (b * p)) ≤ delta k x₀ := by
    rw [delta_eq k x₀, delta_eq k (b * p)]
    have hdiff : x₀ - b * p = -(((k : ℝ) - 2) * psi k t * delta k p) := by dsimp [x₀]; ring
    rw [hdiff] at htan
    linarith
  suffices hstep : ((k : ℝ) - 2) * psi k t * delta k p * (1 - psiDeriv k (b * p)) ≤
      delta k (b * p) - b ^ k * delta k p by
    dsimp [b, x₀] at hdelta_tan hstep ⊢
    linarith
  have hmom := moment_reserve_ineq hk hp
  have hscale := delta_scale_lower_bound hk hb_mem hp
  have hk2_nn : 0 ≤ (k : ℝ) - 2 := by
    linarith [show (4 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  have h1b_nn : 0 ≤ 1 - b := sub_nonneg.mpr hb_mem.2
  have hden_pos : 0 < 3 + ((k : ℝ) - 2) * p := by
    linarith [mul_nonneg hk2_nn hp.1]
  have hden2_pos : 0 < 3 + ((k : ℝ) - 2) * (1 - b) * p := by
    linarith [mul_nonneg (mul_nonneg hk2_nn h1b_nn) hp.1]
  have hmom_div : (p / (3 + ((k : ℝ) - 2) * p)) * delta k p ≤
      delta k p - ((k : ℝ) / ((k : ℝ) + 1)) * delta (k + 1) p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith
  have hcoeff_nn : 0 ≤ b ^ 2 * ((k : ℝ) - 2) * (1 - b) :=
    mul_nonneg (mul_nonneg (sq_nonneg b) hk2_nn) h1b_nn
  have hscale2 : (b ^ 2 * (1 - b ^ N) +
      b ^ 2 * ((k : ℝ) - 2) * (1 - b) * (p / (3 + ((k : ℝ) - 2) * p))) * delta k p ≤
      delta k (b * p) - b ^ k * delta k p := by
    have hm := mul_le_mul_of_nonneg_left hmom_div hcoeff_nn
    linarith
  have h1b_eq : 1 - b = t := by dsimp [b]; ring
  have hbN : 1 - b ^ N = t * mixedGeomSum N b := by
    rw [← h1b_eq, ← one_sub_mul_mixedGeomSum]
  have hb_geom : b * mixedGeomSum N b = mixedGeomSum n b - 1 := by
    have hnN : n = N + 1 := by omega
    rw [hnN, mixedGeomSum_eq, mixedGeomSum_eq]
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, pow_succ']; ring
  have hlhs_eq : b ^ 2 * (1 - b ^ N) +
      b ^ 2 * ((k : ℝ) - 2) * (1 - b) * (p / (3 + ((k : ℝ) - 2) * p)) =
      t * b * (mixedGeomSum n b - (3 + ((k : ℝ) - 2) * t * p) / (3 + ((k : ℝ) - 2) * p)) := by
    rw [hbN, h1b_eq]
    have : b ^ 2 * (t * mixedGeomSum N b) = t * b * (b * mixedGeomSum N b) := by ring
    rw [this, hb_geom]
    field_simp [hden_pos.ne']; ring
  have hPhi_ineq : (3 + ((k : ℝ) - 2) * t * p) / (3 + ((k : ℝ) - 2) * p) ≤
      mixedGeomSum n b * (1 - b * p) ^ n := by
    rw [mixedPhi_eq] at hPhi
    rw [h1b_eq] at hPhi hden2_pos
    rw [div_le_iff₀ hden_pos]
    have := (le_div_iff₀ hden2_pos).mp hPhi
    linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    linarith [show (4 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  have hpsi_t_eq : psi k t = t * b * mixedGeomSum n b / (n : ℝ) := by
    have ht_b : t = 1 - b := by dsimp [b]; ring
    have hbk : b ^ k = b * b ^ n := by
      conv_lhs => rw [show k = n + 1 by omega, pow_succ']
    rw [ht_b, psi_one_sub, hbk, hn_cast]
    have hbn : 1 - b ^ n = (1 - b) * mixedGeomSum n b := (one_sub_mul_mixedGeomSum n b).symm
    have hbbn : b - b * b ^ n = (1 - b) * b * mixedGeomSum n b := by linear_combination b * hbn
    rw [hbbn]
  have h1_psiDeriv : 1 - psiDeriv k (b * p) =
      (k : ℝ) * (1 - (1 - b * p) ^ n) / (n : ℝ) := by
    rw [psiDeriv_eq, hn_cast]; field_simp [hk1_pos.ne']; ring
  have hrhs_le : ((k : ℝ) - 2) * psi k t * (1 - psiDeriv k (b * p)) ≤
      t * b * mixedGeomSum n b * (1 - (1 - b * p) ^ n) := by
    rw [hpsi_t_eq, h1_psiDeriv, ← hN_cast]
    have hprod : (N : ℝ) * (t * b * mixedGeomSum n b / (n : ℝ)) *
        ((k : ℝ) * (1 - (1 - b * p) ^ n) / (n : ℝ)) =
        (((N : ℝ) * (k : ℝ)) / (n : ℝ) ^ 2) *
          (t * b * mixedGeomSum n b * (1 - (1 - b * p) ^ n)) := by ring
    rw [hprod]
    have hNk_le : ((N : ℝ) * (k : ℝ)) / (n : ℝ) ^ 2 ≤ 1 := by
      rw [hN_cast, hn_cast, div_le_one (sq_pos_of_pos hk1_pos)]
      nlinarith
    have hfac_nn : 0 ≤ t * b * mixedGeomSum n b * (1 - (1 - b * p) ^ n) := by
      have h1bp : (1 - b * p) ^ n ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr hbp_mem.2) (by linarith [hbp_mem.1])
      have hg_pos := mixedGeomSum_pos (n := n) (by omega) hb_mem.1
      have : 0 ≤ 1 - (1 - b * p) ^ n := sub_nonneg.mpr h1bp
      positivity
    simpa using mul_le_mul_of_nonneg_right hNk_le hfac_nn
  have hchain : ((k : ℝ) - 2) * psi k t * (1 - psiDeriv k (b * p)) ≤
      b ^ 2 * (1 - b ^ N) +
        b ^ 2 * ((k : ℝ) - 2) * (1 - b) * (p / (3 + ((k : ℝ) - 2) * p)) := by
    rw [hlhs_eq]
    have htb_nn : 0 ≤ t * b := mul_nonneg ht0 hb_mem.1
    have hsub : mixedGeomSum n b * (1 - (1 - b * p) ^ n) ≤
        mixedGeomSum n b - (3 + ((k : ℝ) - 2) * t * p) / (3 + ((k : ℝ) - 2) * p) := by linarith
    have := mul_le_mul_of_nonneg_left hsub htb_nn
    linarith
  calc
    ((k : ℝ) - 2) * psi k t * delta k p * (1 - psiDeriv k (b * p)) =
        (((k : ℝ) - 2) * psi k t * (1 - psiDeriv k (b * p))) * delta k p := by ring
    _ ≤ (b ^ 2 * (1 - b ^ N) +
          b ^ 2 * ((k : ℝ) - 2) * (1 - b) * (p / (3 + ((k : ℝ) - 2) * p))) * delta k p :=
      mul_le_mul_of_nonneg_right hchain hdelta_nn
    _ ≤ delta k (b * p) - b ^ k * delta k p := hscale2

/-- Monotonicity of `mixedPhi k b p` in `p` on `[0, capRoot k]`. -/
theorem mixedPhi_capRoot_le_mixedPhi {k : ℕ} (hk : 4 ≤ k) {b p : ℝ}
    (hb : b ∈ Set.Icc (1 - capRoot k) 1) (hp0 : 0 ≤ p) (hpT : p ≤ capRoot k) :
    mixedPhi k b (capRoot k) ≤ mixedPhi k b p := by
  set T := capRoot k
  set n := k - 1
  set N := (k : ℝ) - 2
  have hT_half : T ≤ 1 / 2 := capRoot_le_half k
  have hb_pos : 0 < b := by linarith [hb.1]
  have hSn_pos : 0 < mixedGeomSum n b := mixedGeomSum_pos (by omega) hb_pos.le
  have hN_nn : 0 ≤ N := by dsimp [N]; linarith [show (4 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  have h1b_nn : 0 ≤ 1 - b := sub_nonneg.mpr hb.2
  let g : ℝ → ℝ := fun x ↦
    Real.log (mixedGeomSum n b) + (n : ℝ) * Real.log (1 - b * x) +
      Real.log (3 + N * x) - Real.log (3 + N * (1 - b) * x)
  have hderiv : ∀ x ∈ Set.Icc 0 T,
      HasDerivAt g
        (b * (-(n : ℝ) / (1 - b * x) + 3 * N / ((3 + N * x) * (3 + N * (1 - b) * x)))) x := by
    intro x hx
    have hbx_lt : b * x < 1 := by nlinarith [hb.2, hx.2, hT_half]
    have h1bx : 0 < 1 - b * x := sub_pos.mpr hbx_lt
    have hd1_pos : 0 < 3 + N * x := by nlinarith [hx.1]
    have hd2_pos : 0 < 3 + N * (1 - b) * x := by
      have : 0 ≤ N * (1 - b) * x := mul_nonneg (mul_nonneg hN_nn h1b_nn) hx.1
      linarith
    have hd_bx : HasDerivAt (fun z : ℝ ↦ 1 - b * z) (-b) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul b)
    have hd_1 : HasDerivAt (fun z : ℝ ↦ 3 + N * z) N x := by
      simpa using (hasDerivAt_const x (3 : ℝ)).fun_add ((hasDerivAt_id x).const_mul N)
    have hd_2 : HasDerivAt (fun z : ℝ ↦ 3 + N * (1 - b) * z) (N * (1 - b)) x := by
      simpa using (hasDerivAt_const x (3 : ℝ)).fun_add
        ((hasDerivAt_id x).const_mul (N * (1 - b)))
    have htot := (((hasDerivAt_const x (Real.log (mixedGeomSum n b))).fun_add
      ((hd_bx.log h1bx.ne').const_mul (n : ℝ))).fun_add (hd_1.log hd1_pos.ne')).fun_sub
      (hd_2.log hd2_pos.ne')
    refine htot.congr_deriv ?_
    have hfrac : N / (3 + N * x) - N * (1 - b) / (3 + N * (1 - b) * x) =
        b * (3 * N / ((3 + N * x) * (3 + N * (1 - b) * x))) := by
      have hd12 : (3 + N * x) * (3 + N * (1 - b) * x) ≠ 0 := (mul_pos hd1_pos hd2_pos).ne'
      rw [div_sub_div _ _ hd1_pos.ne' hd2_pos.ne', mul_div_assoc', eq_div_iff hd12,
        div_mul_cancel₀ _ hd12]
      ring
    have hfirst : (n : ℝ) * (-b / (1 - b * x)) = b * (-(n : ℝ) / (1 - b * x)) := by ring
    linarith
  have hanti : AntitoneOn g (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have hbx_lt : b * x < 1 := by nlinarith [hb.2, hx'.2, hT_half]
    have h1bx : 0 < 1 - b * x := sub_pos.mpr hbx_lt
    have h1bx_le1 : 1 - b * x ≤ 1 := by nlinarith [hb_pos, hx'.1]
    have hd1 : 3 ≤ 3 + N * x := by nlinarith [hx'.1]
    have hd2 : 3 ≤ 3 + N * (1 - b) * x := by
      have : 0 ≤ N * (1 - b) * x := mul_nonneg (mul_nonneg hN_nn h1b_nn) hx'.1
      linarith
    have hprod9 : 9 ≤ (3 + N * x) * (3 + N * (1 - b) * x) := by nlinarith
    have hn_cast : (n : ℝ) = N + 1 := by
      dsimp [n, N]
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hdiv1 : 3 * N / ((3 + N * x) * (3 + N * (1 - b) * x)) ≤ N / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hdiv2 : (n : ℝ) ≤ (n : ℝ) / (1 - b * x) := by
      rw [le_div_iff₀ h1bx]
      have hn_pos : (0 : ℝ) < n := by rw [hn_cast]; linarith
      nlinarith
    have hneg : -(n : ℝ) / (1 - b * x) + 3 * N / ((3 + N * x) * (3 + N * (1 - b) * x)) ≤ 0 := by
      rw [neg_div]
      rw [hn_cast] at hdiv2 ⊢
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hb_pos.le hneg
  have hg_le := hanti ⟨hp0, hpT⟩ ⟨hp0.trans hpT, le_rfl⟩ hpT
  have hexp_eq : ∀ x ∈ Set.Icc 0 T, Real.exp (g x) = mixedPhi k b x := by
    intro x hx
    have hbx_lt : b * x < 1 := by nlinarith [hb.2, hx.2, hT_half]
    have h1bx : 0 < 1 - b * x := sub_pos.mpr hbx_lt
    have hd1_pos : 0 < 3 + N * x := by nlinarith [hx.1]
    have hd2_pos : 0 < 3 + N * (1 - b) * x := by
      have : 0 ≤ N * (1 - b) * x := mul_nonneg (mul_nonneg hN_nn h1b_nn) hx.1
      linarith
    dsimp [g, n, N]
    rw [mixedPhi_eq, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hSn_pos,
      Real.exp_nat_mul, Real.exp_log h1bx, Real.exp_log hd1_pos, Real.exp_log hd2_pos]
  rw [← hexp_eq T ⟨hp0.trans hpT, le_rfl⟩, ← hexp_eq p ⟨hp0, hpT⟩]
  exact Real.exp_le_exp.mpr hg_le

/-! ## Convexity of `log (mixedGeomSum n)` and `b`-monotonicity on `[1 - capRoot k, 1]` -/

private noncomputable def geomSumDeriv (n : ℕ) (b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (j : ℝ) * b ^ (j - 1)

private noncomputable def geomSumDeriv2 (n : ℕ) (b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (j : ℝ) * ((j - 1 : ℕ) : ℝ) * b ^ (j - 2)

private lemma hasDerivAt_mixedGeomSum (n : ℕ) (b : ℝ) :
    HasDerivAt (mixedGeomSum n) (geomSumDeriv n b) b := by
  have heq : mixedGeomSum n = ∑ j ∈ Finset.range n, fun x : ℝ ↦ x ^ j := by
    ext x; simp [mixedGeomSum_eq]
  rw [heq]
  exact HasDerivAt.sum fun j _ ↦ hasDerivAt_pow j b

private lemma hasDerivAt_geomSumDeriv (n : ℕ) (b : ℝ) :
    HasDerivAt (geomSumDeriv n) (geomSumDeriv2 n b) b := by
  have heq : geomSumDeriv n = ∑ j ∈ Finset.range n, fun x : ℝ ↦ (j : ℝ) * x ^ (j - 1) := by
    ext x; simp [geomSumDeriv]
  rw [heq]
  refine (HasDerivAt.sum fun j _ ↦ (hasDerivAt_pow (j - 1) b).const_mul (j : ℝ)).congr_deriv ?_
  dsimp [geomSumDeriv2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.sub_sub]; ring

private lemma one_sub_mul_geomSumDeriv {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    (1 - b) * geomSumDeriv n b = mixedGeomSum n b - (n : ℝ) * b ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp [geomSumDeriv, mixedGeomSum_eq]
  | succ m hm ih =>
    rw [mixedGeomSum_eq] at ih ⊢
    dsimp [geomSumDeriv] at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    simp only [Nat.cast_add, Nat.cast_one]
    have hm1 : b ^ m = b * b ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hm1]; ring

private lemma sq_one_sub_mul_geomSumDeriv2 {n : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    (1 - b) ^ 2 * geomSumDeriv2 n b =
      2 * mixedGeomSum n b - 2 * (n : ℝ) * b ^ (n - 1) -
        (n : ℝ) * ((n : ℝ) - 1) * (1 - b) * b ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [mixedGeomSum_eq]
    dsimp [geomSumDeriv2]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  | succ m hm ih =>
    have hstep : geomSumDeriv2 (m + 1) b =
        geomSumDeriv2 m b + (m : ℝ) * ((m - 1 : ℕ) : ℝ) * b ^ (m - 2) := by
      dsimp [geomSumDeriv2]
      rw [Finset.sum_range_succ]
    have hg : mixedGeomSum (m + 1) b = mixedGeomSum m b + b ^ m := by
      rw [mixedGeomSum_eq, mixedGeomSum_eq, Finset.sum_range_succ]
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hb1 : b ^ (m - 1) = b * b ^ (m - 2) := by
      conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
    have hb2 : b ^ m = b ^ 2 * b ^ (m - 2) := by
      conv_lhs => rw [show m = (m - 2) + 2 by omega]
      rw [pow_add]; ring
    rw [hstep, mul_add, ih, hg, Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega,
      hcast, hb1, hb2]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private lemma sq_one_sub_mul_wronskian {n : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    (1 - b) ^ 2 * (geomSumDeriv2 n b * mixedGeomSum n b - (geomSumDeriv n b) ^ 2) =
      (mixedGeomSum n b) ^ 2 - (n : ℝ) * b ^ (n - 2) * ((n : ℝ) - 1 + b ^ n) := by
  have h1 := one_sub_mul_mixedGeomSum n b
  have h2 := one_sub_mul_geomSumDeriv (n := n) (by omega) b
  have h3 := sq_one_sub_mul_geomSumDeriv2 hn b
  have hb1 : b ^ (n - 1) = b * b ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hbn : b ^ n = b ^ 2 * b ^ (n - 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega]
    rw [pow_add]; ring
  have hlhs : (1 - b) ^ 2 * (geomSumDeriv2 n b * mixedGeomSum n b - (geomSumDeriv n b) ^ 2) =
      ((1 - b) ^ 2 * geomSumDeriv2 n b) * mixedGeomSum n b - ((1 - b) * geomSumDeriv n b) ^ 2 := by
    ring
  rw [hlhs, h3, h2, hb1]
  have h1' : (1 - b) * mixedGeomSum n b = 1 - b ^ 2 * b ^ (n - 2) := by rwa [hbn] at h1
  rw [hbn]
  linear_combination -(n : ℝ) * ((n : ℝ) - 1) * b ^ (n - 2) * h1'

private noncomputable def logGeomC (n : ℕ) (b : ℝ) : ℝ :=
  (∑ m ∈ Finset.range (n - 2),
    ((((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) / 6) * b ^ m)) +
  (∑ m ∈ Finset.range (n - 1),
    ((((m : ℝ) + 1) * (((m : ℝ) + 2) * ((m : ℝ) + 3) - 6 * (n : ℝ)) / 6) *
      b ^ (2 * n - 4 - m)))

private lemma sum_cubic_binom (k : ℕ) :
    ∑ m ∈ Finset.range k, (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) / 6) =
      (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / 24 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_linear_one (k : ℕ) :
    ∑ m ∈ Finset.range k, ((m : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring

private lemma logGeomC_one {n : ℕ} (hn : 5 ≤ n) :
    logGeomC n 1 = (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) - 5) / 12 := by
  dsimp [logGeomC]
  simp only [one_pow, mul_one]
  have hsplit : ∑ m ∈ Finset.range (n - 1),
      (((m : ℝ) + 1) * (((m : ℝ) + 2) * ((m : ℝ) + 3) - 6 * (n : ℝ)) / 6) =
      (∑ m ∈ Finset.range (n - 1),
        (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) / 6)) -
      (n : ℝ) * ∑ m ∈ Finset.range (n - 1), ((m : ℝ) + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsplit, sum_cubic_binom (n - 2), sum_cubic_binom (n - 1), sum_linear_one (n - 1)]
  have hc2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc2, hc1]; ring

private lemma pow_four_one_sub_mul_cubic_sum (k : ℕ) (b : ℝ) :
    (1 - b) ^ 4 *
      ∑ m ∈ Finset.range k, ((((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) / 6) * b ^ m) =
      1 - b ^ k *
        ((((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / 6) -
          ((k : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2) * b +
          ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 3) / 2) * b ^ 2 -
          ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 6) * b ^ 3) := by
  induction k with
  | zero => simp; norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ, Nat.cast_add, Nat.cast_one]
    ring

private lemma pow_four_one_sub_mul_rev_sum (M N k : ℕ) (hk : k ≤ M) (b : ℝ) :
    (1 - b) ^ 4 *
      ∑ m ∈ Finset.range k,
        ((((m : ℝ) + 1) * (((m : ℝ) + 2) * ((m : ℝ) + 3) - 6 * (N : ℝ)) / 6) * b ^ (M - m)) =
      b ^ (M + 2) * (b ^ 2 - (N : ℝ) * (1 - b) ^ 2) +
      b ^ (M + 1 - k) *
        (((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 6 - (N : ℝ) * (k : ℝ)) +
          (-(k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 3) / 2 + (N : ℝ) * (3 * (k : ℝ) + 1)) * b +
          ((k : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2 - (N : ℝ) * (3 * (k : ℝ) + 2)) * b ^ 2 +
          (-(((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / 6) + (N : ℝ) * ((k : ℝ) + 1)) *
            b ^ 3) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.sub_zero, Nat.cast_zero]
    rw [show M + 2 = (M + 1) + 1 by omega, pow_succ]
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]
    have hexp : M + 1 - k = (M - k) + 1 := by omega
    have hexp2 : M + 1 - (k + 1) = M - k := by omega
    rw [hexp, hexp2, pow_succ, Nat.cast_add, Nat.cast_one]
    ring

private lemma pow_four_one_sub_mul_logGeomC {n : ℕ} (hn : 5 ≤ n) (b : ℝ) :
    (1 - b) ^ 4 * logGeomC n b =
      (1 - b ^ n) ^ 2 - (n : ℝ) * (1 - b) ^ 2 * b ^ (n - 2) * ((n : ℝ) - 1 + b ^ n) := by
  dsimp [logGeomC]
  rw [mul_add, pow_four_one_sub_mul_cubic_sum (n - 2) b,
    pow_four_one_sub_mul_rev_sum (2 * n - 4) n (n - 1) (by omega) b]
  have h1 : 2 * n - 4 + 2 = 2 * n - 2 := by omega
  have h2 : 2 * n - 4 + 1 - (n - 1) = n - 2 := by omega
  have hc2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hbn : b ^ n = b ^ 2 * b ^ (n - 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega]
    rw [pow_add]; ring
  have hb2n : b ^ (2 * n - 2) = b ^ 2 * (b ^ (n - 2)) ^ 2 := by
    rw [← pow_mul, ← pow_add, show 2 + (n - 2) * 2 = 2 * n - 2 by omega]
  rw [h1, h2, hc2, hc1, hbn, hb2n]
  ring

private lemma logGeomC_nonneg {n : ℕ} (hn : 5 ≤ n) {b : ℝ} (hb : b ∈ Set.Ioo 0 1) :
    0 ≤ logGeomC n b := by
  set ρ := Real.sqrt (6 * (n : ℝ) + 1 / 4) - 3 / 2
  set μ := 2 * (n : ℝ) - 3 - ρ
  have hn5 : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hρ_sq : (ρ + 3 / 2) ^ 2 = 6 * (n : ℝ) + 1 / 4 := by
    dsimp [ρ]; rw [sub_add_cancel, Real.sq_sqrt (by linarith)]
  have hρ_le : ρ ≤ (n : ℝ) - 1 := by
    have hsq : (ρ + 3 / 2) ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 := by rw [hρ_sq]; nlinarith
    have hpos : 0 ≤ (n : ℝ) + 1 / 2 := by linarith
    have := le_of_sq_le_sq hsq hpos
    linarith
  set B := Real.rpow b μ
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hb.1.le μ
  have hterm1 : ∀ m ∈ Finset.range (n - 2),
      (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) / 6) * B ≤
        (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) / 6) * b ^ m := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hm_lt : (m : ℝ) ≤ (n : ℝ) - 3 := by
      have : m ≤ n - 3 := by omega
      have hle : (m : ℝ) ≤ ((n - 3 : ℕ) : ℝ) := Nat.cast_le.mpr this
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at hle
      exact hle
    have hm_le_μ : (m : ℝ) ≤ μ := by dsimp [μ]; linarith
    have hpow : B ≤ b ^ m := by
      rw [← Real.rpow_natCast b m]
      exact Real.rpow_le_rpow_of_exponent_ge hb.1 hb.2.le hm_le_μ
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hterm2 : ∀ m ∈ Finset.range (n - 1),
      (((m : ℝ) + 1) * (((m : ℝ) + 2) * ((m : ℝ) + 3) - 6 * (n : ℝ)) / 6) * B ≤
        (((m : ℝ) + 1) * (((m : ℝ) + 2) * ((m : ℝ) + 3) - 6 * (n : ℝ)) / 6) *
          b ^ (2 * n - 4 - m) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hexp_cast : ((2 * n - 4 - m : ℕ) : ℝ) = 2 * (n : ℝ) - 4 - (m : ℝ) := by
      have hle1 : m ≤ 2 * n - 4 := by omega
      rw [Nat.cast_sub hle1, Nat.cast_sub (by omega)]; push_cast; ring
    set c := ((m : ℝ) + 1) * (((m : ℝ) + 2) * ((m : ℝ) + 3) - 6 * (n : ℝ)) / 6
    have hquad : ((m : ℝ) + 2) * ((m : ℝ) + 3) - 6 * (n : ℝ) =
        ((m : ℝ) + 1 + 3 / 2) ^ 2 - (ρ + 3 / 2) ^ 2 := by rw [hρ_sq]; ring
    rcases le_total ρ ((m : ℝ) + 1) with hge | hle
    · have hc_nn : 0 ≤ c := by
        dsimp [c]; rw [hquad]
        have hpos_ρ : 0 ≤ ρ + 3 / 2 := by dsimp [ρ]; rw [sub_add_cancel]; positivity
        have hsq : (ρ + 3 / 2) ^ 2 ≤ ((m : ℝ) + 1 + 3 / 2) ^ 2 :=
          pow_le_pow_left₀ hpos_ρ (by linarith) 2
        exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hsq)) (by norm_num)
      have hexp_le : ((2 * n - 4 - m : ℕ) : ℝ) ≤ μ := by
        rw [hexp_cast]; dsimp [μ]; linarith
      have hpow : B ≤ b ^ (2 * n - 4 - m) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hb.1 hb.2.le hexp_le
      exact mul_le_mul_of_nonneg_left hpow hc_nn
    · have hc_np : c ≤ 0 := by
        dsimp [c]; rw [hquad]
        have hsq : ((m : ℝ) + 1 + 3 / 2) ^ 2 ≤ (ρ + 3 / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hsq)) (by norm_num)
      have hexp_ge : μ ≤ ((2 * n - 4 - m : ℕ) : ℝ) := by
        rw [hexp_cast]; dsimp [μ]; linarith
      have hpow : b ^ (2 * n - 4 - m) ≤ B := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hb.1 hb.2.le hexp_ge
      exact mul_le_mul_of_nonpos_left hpow hc_np
  have hs1 := Finset.sum_le_sum hterm1
  have hs2 := Finset.sum_le_sum hterm2
  have htot : logGeomC n 1 * B ≤ logGeomC n b := by
    dsimp [logGeomC]
    simp only [one_pow, mul_one, ← Finset.sum_mul] at hs1 hs2 ⊢
    linarith
  have hC1_nn : 0 ≤ logGeomC n 1 := by
    rw [logGeomC_one hn]
    have : 0 ≤ (n : ℝ) - 5 := by linarith
    have : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity
  exact (mul_nonneg hC1_nn hB_nn).trans htot

private lemma monotoneOn_geomSumDeriv_div {n : ℕ} (hn : 5 ≤ n) :
    MonotoneOn (fun b : ℝ ↦ geomSumDeriv n b / mixedGeomSum n b) (Set.Icc 0 1) := by
  have hderiv : ∀ b ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ geomSumDeriv n x / mixedGeomSum n x)
        ((geomSumDeriv2 n b * mixedGeomSum n b - (geomSumDeriv n b) ^ 2) /
          (mixedGeomSum n b) ^ 2) b := by
    intro b hb
    have hpos := mixedGeomSum_pos (n := n) (by omega) hb.1
    exact ((hasDerivAt_geomSumDeriv n b).fun_div (hasDerivAt_mixedGeomSum n b)
      hpos.ne').congr_deriv (by ring)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun b hb ↦ (hderiv b hb).continuousAt.continuousWithinAt)
    (fun b hb ↦ (hderiv b (interior_subset hb)).hasDerivWithinAt) ?_
  intro b hb
  rw [interior_Icc] at hb
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb.2
  have hw := sq_one_sub_mul_wronskian (n := n) (by omega) b
  have h1 := one_sub_mul_mixedGeomSum n b
  have hmul : (1 - b) ^ 4 * (geomSumDeriv2 n b * mixedGeomSum n b - (geomSumDeriv n b) ^ 2) =
      (1 - b) ^ 4 * logGeomC n b := by
    rw [pow_four_one_sub_mul_logGeomC hn b]
    have hsq1 : ((1 - b) * mixedGeomSum n b) ^ 2 = (1 - b ^ n) ^ 2 := by rw [h1]
    linear_combination (1 - b) ^ 2 * hw + hsq1
  have hpos4 : 0 < (1 - b) ^ 4 := pow_pos h1b_pos 4
  have heq : geomSumDeriv2 n b * mixedGeomSum n b - (geomSumDeriv n b) ^ 2 = logGeomC n b :=
    mul_left_cancel₀ hpos4.ne' hmul
  rw [heq]
  exact div_nonneg (logGeomC_nonneg hn hb) (sq_nonneg _)

private lemma cap_s_quad_nonneg {n : ℕ} (hn : 5 ≤ n) :
    0 ≤ 1 - 3 * (1 - capRoot (n + 1)) ^ n -
      2 * ((n : ℝ) - 1) * ((1 - capRoot (n + 1)) ^ n) ^ 2 := by
  by_cases hn8 : n ≤ 8
  · interval_cases n
    · have hT := capRoot_bounds_six.1
      have hs_le : (1 - capRoot 6) ^ 5 ≤ (732 / 1000 : ℝ) ^ 5 :=
        pow_le_pow_left₀ (sub_nonneg.mpr (capRoot_le_one 6)) (by linarith) 5
      have hs2 : ((1 - capRoot 6) ^ 5) ^ 2 ≤ ((732 / 1000 : ℝ) ^ 5) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr (capRoot_le_one 6)) 5) hs_le 2
      norm_num at hs_le hs2 ⊢; linarith
    · have hT := capRoot_bounds_seven.1
      have hs_le : (1 - capRoot 7) ^ 6 ≤ (757 / 1000 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (sub_nonneg.mpr (capRoot_le_one 7)) (by linarith) 6
      have hs2 : ((1 - capRoot 7) ^ 6) ^ 2 ≤ ((757 / 1000 : ℝ) ^ 6) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr (capRoot_le_one 7)) 6) hs_le 2
      norm_num at hs_le hs2 ⊢; linarith
    · have hT := capRoot_bounds_eight.1
      have hs_le : (1 - capRoot 8) ^ 7 ≤ (777 / 1000 : ℝ) ^ 7 :=
        pow_le_pow_left₀ (sub_nonneg.mpr (capRoot_le_one 8)) (by linarith) 7
      have hs2 : ((1 - capRoot 8) ^ 7) ^ 2 ≤ ((777 / 1000 : ℝ) ^ 7) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr (capRoot_le_one 8)) 7) hs_le 2
      norm_num at hs_le hs2 ⊢; linarith
    · have hT := capRoot_bounds_nine.1
      have hs_le : (1 - capRoot 9) ^ 8 ≤ (793 / 1000 : ℝ) ^ 8 :=
        pow_le_pow_left₀ (sub_nonneg.mpr (capRoot_le_one 9)) (by linarith) 8
      have hs2 : ((1 - capRoot 9) ^ 8) ^ 2 ≤ ((793 / 1000 : ℝ) ^ 8) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr (capRoot_le_one 9)) 8) hs_le 2
      norm_num at hs_le hs2 ⊢; linarith
  · push Not at hn8
    set s := (1 - capRoot (n + 1)) ^ n
    have hs_nn : 0 ≤ s := pow_nonneg (sub_nonneg.mpr (capRoot_le_one (n + 1))) n
    have hn9 : (9 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn8
    have hs_up : s ≤ 1 / (2 * Real.sqrt (n : ℝ)) := by
      have h := one_sub_capRoot_pow_le_inv_two_sqrt (k := n + 1) (by omega)
      simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, s] using h
    have hsqrt3 : (3 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs_six : s ≤ 1 / 6 :=
      hs_up.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have hs2_le : s ^ 2 ≤ 1 / (4 * (n : ℝ)) := by
      calc
        s ^ 2 ≤ (1 / (2 * Real.sqrt (n : ℝ))) ^ 2 := pow_le_pow_left₀ hs_nn hs_up 2
        _ = 1 / (4 * (Real.sqrt (n : ℝ)) ^ 2) := by ring
        _ = 1 / (4 * (n : ℝ)) := by rw [Real.sq_sqrt (by positivity)]
    have hquad_le : 2 * ((n : ℝ) - 1) * s ^ 2 ≤ 1 / 2 := by
      have h1 : 2 * ((n : ℝ) - 1) * s ^ 2 ≤ 2 * (n : ℝ) * s ^ 2 := by nlinarith [sq_nonneg s]
      have h2 : 2 * (n : ℝ) * s ^ 2 ≤ 2 * (n : ℝ) * (1 / (4 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hs2_le (by positivity)
      have h3 : 2 * (n : ℝ) * (1 / (4 * (n : ℝ))) = 1 / 2 := by
        field_simp [show (n : ℝ) ≠ 0 by positivity]
        norm_num
      linarith
    linarith

private noncomputable def logMixedPhiCap (k : ℕ) (x : ℝ) : ℝ :=
  Real.log (mixedGeomSum (k - 1) x) + ((k - 1 : ℕ) : ℝ) * Real.log (1 - x * capRoot k) +
    Real.log (3 + ((k : ℝ) - 2) * capRoot k) -
    Real.log (3 + ((k : ℝ) - 2) * (1 - x) * capRoot k)

private lemma logMixedPhiCap_pos {k : ℕ} (hk : 4 ≤ k) {b : ℝ}
    (hb : b ∈ Set.Icc (1 - capRoot k) 1) :
    0 < mixedGeomSum (k - 1) b ∧
      0 < 1 - b * capRoot k ∧
      0 < 3 + ((k : ℝ) - 2) * capRoot k ∧
      0 < 3 + ((k : ℝ) - 2) * (1 - b) * capRoot k := by
  have hT_half : capRoot k ≤ 1 / 2 := capRoot_le_half k
  have hb_pos : 0 < b := by linarith [hb.1]
  have hN_nn : 0 ≤ (k : ℝ) - 2 := by
    linarith [show (4 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  have hT_nn := capRoot_nonneg k
  have h1b_nn : 0 ≤ 1 - b := sub_nonneg.mpr hb.2
  refine ⟨mixedGeomSum_pos (by omega) hb_pos.le, by nlinarith [hb.2], by nlinarith, ?_⟩
  linarith [mul_nonneg (mul_nonneg hN_nn h1b_nn) hT_nn]

private lemma hasDerivAt_log_mixedPhi_b {k : ℕ} (hk : 4 ≤ k) {b : ℝ}
    (hb : b ∈ Set.Icc (1 - capRoot k) 1) :
    HasDerivAt (logMixedPhiCap k)
      (geomSumDeriv (k - 1) b / mixedGeomSum (k - 1) b -
        ((k - 1 : ℕ) : ℝ) * capRoot k / (1 - b * capRoot k) +
        ((k : ℝ) - 2) * capRoot k / (3 + ((k : ℝ) - 2) * (1 - b) * capRoot k)) b := by
  obtain ⟨hSn_pos, h1bT, _, hd2_pos⟩ := logMixedPhiCap_pos hk hb
  have hd1 := (hasDerivAt_mixedGeomSum (k - 1) b).log hSn_pos.ne'
  have hd_lin : HasDerivAt (fun x : ℝ ↦ 1 - x * capRoot k) (-capRoot k) b := by
    simpa using (hasDerivAt_const b (1 : ℝ)).fun_sub ((hasDerivAt_id b).mul_const (capRoot k))
  have hd2 := (hd_lin.log h1bT.ne').const_mul ((k - 1 : ℕ) : ℝ)
  have hd_den : HasDerivAt (fun x : ℝ ↦ 3 + ((k : ℝ) - 2) * (1 - x) * capRoot k)
      (-(((k : ℝ) - 2) * capRoot k)) b := by
    have hs : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) b := by
      simpa using (hasDerivAt_const b (1 : ℝ)).fun_sub (hasDerivAt_id b)
    exact ((hasDerivAt_const b (3 : ℝ)).fun_add
      ((hs.const_mul ((k : ℝ) - 2)).mul_const (capRoot k))).congr_deriv (by ring)
  have hd3 := hd_den.log hd2_pos.ne'
  refine (((hd1.fun_add hd2).add_const
    (Real.log (3 + ((k : ℝ) - 2) * capRoot k))).fun_sub hd3).congr_deriv ?_
  field_simp [hSn_pos.ne', h1bT.ne', hd2_pos.ne']
  ring

private lemma exp_log_mixedPhi_b_eq {k : ℕ} (hk : 4 ≤ k) {b : ℝ}
    (hb : b ∈ Set.Icc (1 - capRoot k) 1) :
    Real.exp (logMixedPhiCap k b) = mixedPhi k b (capRoot k) := by
  obtain ⟨hSn_pos, h1bT, hd1_pos, hd2_pos⟩ := logMixedPhiCap_pos hk hb
  dsimp [logMixedPhiCap]
  rw [mixedPhi_eq, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hSn_pos,
    Real.exp_nat_mul, Real.exp_log h1bT, Real.exp_log hd1_pos, Real.exp_log hd2_pos]

private lemma mixedPhi_b_mono_of_six_le {k : ℕ} (hk : 6 ≤ k) {b : ℝ}
    (hb : b ∈ Set.Icc (1 - capRoot k) 1) :
    mixedPhi k (1 - capRoot k) (capRoot k) ≤ mixedPhi k b (capRoot k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 5 ≤ n := by omega
  set T := capRoot (n + 1)
  set a := 1 - T
  set s := a ^ n
  have hT_ioo := capRoot_mem_Ioo (k := n + 1) (by omega)
  have hT_pos : 0 < T := hT_ioo.1
  have ha_pos : 0 < a := sub_pos.mpr hT_ioo.2
  have ha_le1 : a ≤ 1 := by dsimp [a]; linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hSn_a_pos : 0 < mixedGeomSum n a := mixedGeomSum_pos (by omega) ha_pos.le
  have hslope_a : (n : ℝ) * T / a ≤ geomSumDeriv n a / mixedGeomSum n a := by
    have h1a : 1 - a = T := by dsimp [a]; ring
    have hg1 : T * mixedGeomSum n a = 1 - s := by
      have := one_sub_mul_mixedGeomSum n a; rwa [h1a] at this
    have hg2 : a * T ^ 2 * geomSumDeriv n a = a * (1 - s) - (n : ℝ) * T * s := by
      have hd := one_sub_mul_geomSumDeriv (n := n) (by omega) a
      rw [h1a] at hd
      have hmul : a * T * (T * geomSumDeriv n a) =
          a * (T * mixedGeomSum n a) - (n : ℝ) * T * (a * a ^ (n - 1)) := by
        linear_combination a * T * hd
      have hap : a * a ^ (n - 1) = s := by
        dsimp [s]; conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      rw [hg1, hap] at hmul
      linarith
    set E := 1 + ((n : ℝ) - 1) * s
    set D := (n : ℝ) + E
    have hE_pos : 0 < E := by
      dsimp [E]
      have : 0 ≤ (n : ℝ) - 1 := by linarith [show (5 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
      have : 0 ≤ s := pow_nonneg ha_pos.le n
      positivity
    have hD_pos : 0 < D := by dsimp [D]; positivity
    have hcap := cap_complement_eq (k := n + 1) (by omega)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hcap
    have ha_D : a * D = (n : ℝ) := by
      have hap : a ^ (n + 1) = a * s := by dsimp [s]; rw [pow_succ, mul_comm]
      rw [show 1 - capRoot (n + 1) = a from rfl, hap] at hcap
      dsimp [D, E]; linarith
    have ha_eq : a = (n : ℝ) / D := eq_div_of_mul_eq hD_pos.ne' ha_D
    have hT_eq : T = E / D := by
      have : T = 1 - a := by dsimp [a]; ring
      rw [this, ha_eq]; dsimp [D]; field_simp [hD_pos.ne']; ring
    have hid : a * (1 - s) - (n : ℝ) * T * s - (n : ℝ) * T ^ 2 * (1 - s) =
        (n : ℝ) ^ 2 * (1 - 3 * s - 2 * ((n : ℝ) - 1) * s ^ 2) / D ^ 2 := by
      rw [ha_eq, hT_eq]
      dsimp [D, E]
      field_simp [hD_pos.ne']
      ring
    have hnum_nn : 0 ≤ a * (1 - s) - (n : ℝ) * T * s - (n : ℝ) * T ^ 2 * (1 - s) := by
      rw [hid]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (cap_s_quad_nonneg hn)) (sq_nonneg _)
    rw [div_le_div_iff₀ ha_pos hSn_a_pos]
    have hmul_pos : 0 < T ^ 2 := sq_pos_of_pos hT_pos
    suffices T ^ 2 * ((n : ℝ) * T * mixedGeomSum n a) ≤ T ^ 2 * (geomSumDeriv n a * a) by
      exact le_of_mul_le_mul_left this hmul_pos
    have hlhs : T ^ 2 * ((n : ℝ) * T * mixedGeomSum n a) = (n : ℝ) * T ^ 2 * (1 - s) := by
      linear_combination (n : ℝ) * T ^ 2 * hg1
    have hrhs : T ^ 2 * (geomSumDeriv n a * a) = a * (1 - s) - (n : ℝ) * T * s := by
      linarith [hg2]
    linarith
  have hmono : MonotoneOn (logMixedPhiCap (n + 1)) (Set.Icc a 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a 1)
      (fun x hx ↦
        (hasDerivAt_log_mixedPhi_b (k := n + 1) (by omega) hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_log_mixedPhi_b (k := n + 1) (by omega)
        (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have hsl : geomSumDeriv n a / mixedGeomSum n a ≤ geomSumDeriv n x / mixedGeomSum n x :=
      monotoneOn_geomSumDeriv_div hn ⟨ha_pos.le, ha_le1⟩ ⟨ha_pos.le.trans hx'.1, hx'.2⟩ hx'.1
    have h1xT : a ≤ 1 - x * T := by dsimp [a]; nlinarith [hx'.2, hT_pos]
    have hsub_le : (n : ℝ) * T / (1 - x * T) ≤ (n : ℝ) * T / a :=
      div_le_div_of_nonneg_left (by positivity) ha_pos h1xT
    have hlast_nn : 0 ≤ (((n + 1 : ℕ) : ℝ) - 2) * T /
        (3 + (((n + 1 : ℕ) : ℝ) - 2) * (1 - x) * T) := by
      have hN : 0 ≤ ((n + 1 : ℕ) : ℝ) - 2 := by
        simp only [Nat.cast_add, Nat.cast_one]
        linarith [show (5 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx'.2
      exact div_nonneg (mul_nonneg hN hT_pos.le) (by positivity)
    rw [Nat.add_sub_cancel]
    change 0 ≤ geomSumDeriv n x / mixedGeomSum n x - (n : ℝ) * T / (1 - x * T) +
      (((n + 1 : ℕ) : ℝ) - 2) * T / (3 + (((n + 1 : ℕ) : ℝ) - 2) * (1 - x) * T)
    linarith
  have hg_le := hmono ⟨le_rfl, ha_le1⟩ hb hb.1
  rw [← exp_log_mixedPhi_b_eq (k := n + 1) (by omega) ⟨le_rfl, ha_le1⟩,
    ← exp_log_mixedPhi_b_eq (k := n + 1) (by omega) hb]
  exact Real.exp_le_exp.mpr hg_le

private lemma mixedPhi_b_mono_five {b : ℝ} (hb : b ∈ Set.Icc (1 - capRoot 5) 1) :
    mixedPhi 5 (1 - capRoot 5) (capRoot 5) ≤ mixedPhi 5 b (capRoot 5) := by
  set T := capRoot 5
  have hTb := capRoot_bounds_five
  have hT_lo : 300 / 1000 ≤ T := hTb.1
  have hT_hi : T ≤ 301 / 1000 := hTb.2
  have hmono : MonotoneOn (logMixedPhiCap 5) (Set.Icc (1 - T) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (1 - T) 1)
      (fun x hx ↦
        (hasDerivAt_log_mixedPhi_b (k := 5) (by omega) hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_log_mixedPhi_b (k := 5) (by omega)
        (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have hx_lo : 699 / 1000 ≤ x := by linarith [hx'.1]
    have hSn_pos : 0 < mixedGeomSum 4 x := mixedGeomSum_pos (by omega) (by linarith)
    have hS4_eq : mixedGeomSum 4 x = 1 + x + x ^ 2 + x ^ 3 := by
      rw [mixedGeomSum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    have hS4'_eq : geomSumDeriv 4 x = 1 + 2 * x + 3 * x ^ 2 := by
      dsimp [geomSumDeriv]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have hsl : 3 / 2 ≤ geomSumDeriv 4 x / mixedGeomSum 4 x := by
      rw [le_div_iff₀ hSn_pos, hS4_eq, hS4'_eq]
      have hid : (1 + 2 * x + 3 * x ^ 2) - 3 / 2 * (1 + x + x ^ 2 + x ^ 3) =
          (1 - x) * (3 * x ^ 2 - 1) / 2 := by ring
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx'.2
      have h3x2 : 0 ≤ 3 * x ^ 2 - 1 := by nlinarith
      nlinarith
    have h1xT : 699 / 1000 ≤ 1 - x * T := by nlinarith [hx'.2, hT_lo, hT_hi]
    have ht1 : (4 : ℝ) * T / (1 - x * T) ≤ 1204 / 699 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hden_le : 3 + ((5 : ℝ) - 2) * (1 - x) * T ≤ 3271803 / 1000000 := by
      have h1x_le : 1 - x ≤ 301 / 1000 := by linarith [hx'.1, hT_hi]
      nlinarith [sub_nonneg.mpr hx'.2]
    have ht2 : 900000 / 3271803 ≤ ((5 : ℝ) - 2) * T / (3 + ((5 : ℝ) - 2) * (1 - x) * T) := by
      have hd_pos : 0 < 3 + ((5 : ℝ) - 2) * (1 - x) * T := by
        have : 0 ≤ (1 - x) * T := mul_nonneg (sub_nonneg.mpr hx'.2) (by linarith)
        linarith
      rw [div_le_div_iff₀ (by norm_num) hd_pos]
      nlinarith
    change 0 ≤ geomSumDeriv 4 x / mixedGeomSum 4 x - (4 : ℝ) * T / (1 - x * T) +
      ((5 : ℝ) - 2) * T / (3 + ((5 : ℝ) - 2) * (1 - x) * T)
    linarith [show (1204 / 699 : ℝ) - 900000 / 3271803 ≤ 3 / 2 by norm_num]
  have hg_le := hmono ⟨le_rfl, by linarith⟩ hb hb.1
  rw [← exp_log_mixedPhi_b_eq (k := 5) (by omega) ⟨le_rfl, by linarith⟩,
    ← exp_log_mixedPhi_b_eq (k := 5) (by omega) hb]
  exact Real.exp_le_exp.mpr hg_le

/-- Monotonicity of `b ↦ mixedPhi k b (capRoot k)` on `[1 - capRoot k, 1]` for `5 ≤ k`. -/
theorem mixedPhi_b_mono_of_five_le {k : ℕ} (hk : 5 ≤ k) {b : ℝ}
    (hb : b ∈ Set.Icc (1 - capRoot k) 1) :
    mixedPhi k (1 - capRoot k) (capRoot k) ≤ mixedPhi k b (capRoot k) := by
  by_cases hk5 : k = 5
  · subst hk5; exact mixedPhi_b_mono_five hb
  · exact mixedPhi_b_mono_of_six_le (by omega) hb

/-- Direct-cap bound `1 ≤ mixedPhi 4 b (capRoot 4)` on `[1 - capRoot 4, 1]`. -/
theorem one_le_mixedPhi_four {b : ℝ} (hb : b ∈ Set.Icc (1 - capRoot 4) 1) :
    1 ≤ mixedPhi 4 b (capRoot 4) := by
  set T := capRoot 4
  have hTb := capRoot_bounds_four
  have hT_lo : 343 / 1000 ≤ T := hTb.1
  have hT_hi : T ≤ 344 / 1000 := hTb.2
  have hanti : AntitoneOn (logMixedPhiCap 4) (Set.Icc (1 - T) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (1 - T) 1)
      (fun x hx ↦
        (hasDerivAt_log_mixedPhi_b (k := 4) (by omega) hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_log_mixedPhi_b (k := 4) (by omega)
        (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have hx_lo : 656 / 1000 ≤ x := by linarith [hx'.1]
    have hS3_pos : 0 < mixedGeomSum 3 x := mixedGeomSum_pos (by omega) (by linarith)
    have h1xT : 0 < 1 - x * T := by nlinarith [hx'.2]
    have hd2_pos : 0 < 3 + ((4 : ℝ) - 2) * (1 - x) * T := by
      have : 0 ≤ (1 - x) * T := mul_nonneg (sub_nonneg.mpr hx'.2) (by linarith)
      linarith
    have hS3_eq : mixedGeomSum 3 x = 1 + x + x ^ 2 := by
      rw [mixedGeomSum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      ring
    have hS3'_eq : geomSumDeriv 3 x = 1 + 2 * x := by
      dsimp [geomSumDeriv]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      norm_num
    have hcomb : geomSumDeriv 3 x / mixedGeomSum 3 x - ((4 - 1 : ℕ) : ℝ) * T / (1 - x * T) +
        ((4 : ℝ) - 2) * T / (3 + ((4 : ℝ) - 2) * (1 - x) * T) =
        ((1 + 2 * x) * (1 - x * T) * (3 + 2 * (1 - x) * T) -
          3 * T * (1 + x + x ^ 2) * (3 + 2 * (1 - x) * T) +
          2 * T * (1 + x + x ^ 2) * (1 - x * T)) /
          (mixedGeomSum 3 x * (1 - x * T) * (3 + ((4 : ℝ) - 2) * (1 - x) * T)) := by
      have hd1_ne : 1 + x + x ^ 2 ≠ 0 := by linarith
      have hd2_ne : 3 + 2 * (1 - x) * T ≠ 0 := by linarith
      have hc3 : ((4 - 1 : ℕ) : ℝ) = 3 := by norm_num
      have h42 : ((4 : ℝ) - 2) = 2 := by norm_num
      rw [hS3_eq, hS3'_eq, hc3, h42,
        div_sub_div _ _ hd1_ne h1xT.ne', div_add_div _ _ (mul_ne_zero hd1_ne h1xT.ne') hd2_ne]
      congr 1
      ring
    change geomSumDeriv 3 x / mixedGeomSum 3 x - ((4 - 1 : ℕ) : ℝ) * T / (1 - x * T) +
      ((4 : ℝ) - 2) * T / (3 + ((4 : ℝ) - 2) * (1 - x) * T) ≤ 0
    rw [hcomb]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    set u := x - 656 / 1000
    have hu0 : 0 ≤ u := sub_nonneg.mpr hx_lo
    have hu_hi : u ≤ 344 / 1000 := by dsimp [u]; linarith [hx'.2]
    have hx_u : x = 656 / 1000 + u := by dsimp [u]; ring
    rw [hx_u]
    have hid : (1 + 2 * (656 / 1000 + u)) * (1 - (656 / 1000 + u) * T) *
        (3 + 2 * (1 - (656 / 1000 + u)) * T) -
        3 * T * (1 + (656 / 1000 + u) + (656 / 1000 + u) ^ 2) *
          (3 + 2 * (1 - (656 / 1000 + u)) * T) +
        2 * T * (1 + (656 / 1000 + u) + (656 / 1000 + u) ^ 2) *
          (1 - (656 / 1000 + u) * T) =
        (867 / 125 - 274433 / 15625 * T - 15794806 / 1953125 * T ^ 2) +
          (6 - 3788 / 125 * T + 16876 / 15625 * T ^ 2) * u +
          u ^ 2 * (-17 * T + (1468 / 125 + 8 * u) * T ^ 2) := by ring
    rw [hid]
    have hc0 : 867 / 125 - 274433 / 15625 * T - 15794806 / 1953125 * T ^ 2 ≤ 0 := by
      have hT2 : (343 / 1000 : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by norm_num) hT_lo 2
      nlinarith
    have hc1 : 6 - 3788 / 125 * T + 16876 / 15625 * T ^ 2 ≤ 0 := by
      have hT2 : T ^ 2 ≤ (344 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hT_hi 2
      nlinarith
    have hc2 : -17 * T + (1468 / 125 + 8 * u) * T ^ 2 ≤ 0 := by
      have h1 : (1468 / 125 + 8 * u) * T ^ 2 ≤ 15 * T ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg T)
      have h2 : -17 * T + 15 * T ^ 2 ≤ 0 := by nlinarith
      linarith
    nlinarith [sq_nonneg u]
  have hg_ge := hanti hb ⟨by linarith, le_rfl⟩ hb.2
  have hPhi_ge : mixedPhi 4 1 T ≤ mixedPhi 4 b T := by
    rw [← exp_log_mixedPhi_b_eq (k := 4) (by omega) ⟨by linarith, le_rfl⟩,
      ← exp_log_mixedPhi_b_eq (k := 4) (by omega) hb]
    exact Real.exp_le_exp.mpr hg_ge
  have hPhi1 : 1 ≤ mixedPhi 4 1 T := by
    rw [mixedPhi_eq]
    have hS3 : mixedGeomSum 3 1 = 3 := by
      rw [mixedGeomSum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      norm_num
    rw [hS3]
    simp only [one_mul, sub_self, mul_zero, zero_mul, add_zero]
    have hpow : (656 / 1000 : ℝ) ^ 3 ≤ (1 - T) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hlin : (3686 / 1000 : ℝ) ≤ 3 + ((4 : ℝ) - 2) * T := by linarith
    have hprod : (656 / 1000 : ℝ) ^ 3 * (3686 / 1000) ≤
        (1 - T) ^ 3 * (3 + ((4 : ℝ) - 2) * T) :=
      mul_le_mul hpow hlin (by norm_num) (by positivity)
    have h1 : (1 : ℝ) ≤ (1 - T) ^ 3 * (3 + ((4 : ℝ) - 2) * T) :=
      (by norm_num : (1 : ℝ) ≤ (656 / 1000) ^ 3 * (3686 / 1000)).trans hprod
    linarith
  exact hPhi1.trans hPhi_ge

end Papers.arxiv_2608_00081

end
