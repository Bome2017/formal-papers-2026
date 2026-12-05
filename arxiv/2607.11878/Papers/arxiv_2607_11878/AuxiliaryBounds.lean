module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Jiang, Ke Tang, Zhe Zhang, "Optimal
   Parameter-Free First-Order Methods for Convex Optimization with Unknown Growth and
   Smoothness", arXiv:2607.11878, https://arxiv.org/abs/2607.11878. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Scalar Bounds for Optimal Parameter-Free First-Order Methods

This module formalizes the self-contained real-analytic and combinatorial inequalities supporting
the accelerated bundle-level certify-or-improve (`A-BLCI`) subroutine and the outer accelerated
bundle-level W-certificate (`A-BLW`) method under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.11878».sum_le_rpow_mul_cutoff_of_moment_bound`: the cutoff decomposition
  bound splitting a geometrically capped moment sum into a Hölder prefix and a geometric tail.
* `Papers.«arxiv-2607.11878».sum_le_five_mul_rpow_of_moment_bound`: the geometrically capped
  moment bound proving $\sum_{i=0}^N a_i \le 5 B^{(1+\rho)/(1+3\rho)}$.
* `Papers.«arxiv-2607.11878».ablciAlpha`, `Papers.«arxiv-2607.11878».ablciOmega`: the
  Nesterov-type estimate-sequence step sizes $\alpha_t = 2/(t+1)$ and weights $\omega_t = t(t+1)/2$,
  together with their telescoping recursion bound `ablciOmega_mul_le_sum_Icc`.
* `Papers.«arxiv-2607.11878».sum_Icc_rpow_mul_rpow_le`: the weighted Hölder bound on
  $\sum_{j=1}^t j^{1-\rho} d_j^{1+\rho}$.
* `Papers.«arxiv-2607.11878».one_hundredth_le_holderConst`: the universal lower bound
  $1/100 \le ((1+\rho)/(5 \cdot 2^{\rho+1}))^{2/(1+\rho)}$ for $\rho \in [0, 1]$.
* `Papers.«arxiv-2607.11878».holderComplexityScale`, `Papers.«arxiv-2607.11878».holderStepFactor`,
  `Papers.«arxiv-2607.11878».blwStopIter`: the inner complexity scale $Q_\rho(\mu, \Delta)$,
  outer geometric step factor, envelope sum bound, and outer stopping index $S_\varepsilon$.

## Source correspondence

* Appendix A.1 (`lem:moment`, lines 1805–1858): `sum_le_rpow_mul_cutoff_of_moment_bound` and
  `sum_le_five_mul_rpow_of_moment_bound`.
* Section 4.1 (`alg:ablw` and `prop:ablw`, lines 942, 973–1076): `ablciAlpha`, `ablciOmega`,
  `ablciOmega_mul_le_sum_Icc`, `sum_Icc_rpow_mul_rpow_le`, `one_hundredth_le_holderConst`, and
  `holderComplexityScale`.
* Section 4.2 (`prop:outer-ablw` and `thm:ablw-complexity`, lines 1106–1245):
  `holderComplexityScale_four_fifths_le`, `holderComplexityScale_mono_of_mul_eq`,
  `holderStepFactor`, `sum_Icc_three_fourths_rpow_le`, and `blwStopIter`.
-/

public section

namespace Papers.arxiv_2607_11878

/-! ### Appendix A.1: Geometrically Capped Moment Bound -/

private lemma nat_add_one_le_two_pow {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    calc m + 1 + 1 ≤ 2 ^ m + 2 ^ m := by omega
      _ = 2 ^ (m + 1) := by ring

private lemma logb_two_lt_self_of_two_le {u : ℝ} (hu : 2 ≤ u) : Real.logb 2 u < u := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
  let n : ℕ := ⌊u⌋₊
  have hn : 2 ≤ n := (Nat.le_floor_iff (by positivity)).2 (by norm_num; exact hu)
  have hle_pow : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast nat_add_one_le_two_pow hn
  calc
    u < ((n + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one u
    _ ≤ ((2 ^ n : ℕ) : ℝ) := hle_pow
    _ = (2 : ℝ) ^ (n : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ (2 : ℝ) ^ u := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))

private lemma neg_mul_log_le_inv_exp_one {τ : ℝ} (hτ : 0 < τ) :
    -τ * Real.log τ ≤ (Real.exp 1)⁻¹ := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (Real.exp 1 * τ))
  rw [Real.log_div one_ne_zero (mul_ne_zero he.ne' hτ.ne'), Real.log_one, zero_sub,
    Real.log_mul he.ne' hτ.ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
  have htau_ne : τ ≠ 0 := hτ.ne'
  have he_ne : Real.exp 1 ≠ 0 := he.ne'
  have hident : τ * (1 / (Real.exp 1 * τ) - 1) = (Real.exp 1)⁻¹ - τ := by field_simp
  have hlhs : τ * -(1 + Real.log τ) = -τ - τ * Real.log τ := by ring
  linarith

private lemma sqrt_three_mul_exp_two_div_exp_one_lt_four :
    Real.sqrt 3 * Real.exp (2 / Real.exp 1) < 4 := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hquarter : 1 / (2 * Real.exp 1) < 0.184 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 0.816)
  have hexp_quarter : Real.exp (1 / (2 * Real.exp 1)) < (0.816 : ℝ)⁻¹ := by
    refine lt_of_lt_of_le (Real.exp_lt_exp.mpr hquarter) ?_
    calc Real.exp 0.184 ≤ Real.exp (-Real.log 0.816) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log 0.816))⁻¹ := Real.exp_neg _
      _ = (0.816 : ℝ)⁻¹ := by rw [Real.exp_log (by norm_num)]
  have hexp_two : Real.exp (2 / Real.exp 1) < ((0.816 : ℝ)⁻¹) ^ 4 := by
    rw [show 2 / Real.exp 1 = (4 : ℕ) * (1 / (2 * Real.exp 1)) by push_cast; ring, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hexp_quarter (Real.exp_nonneg _) (by omega)
  have hsqrt : Real.sqrt 3 < 1.733 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hprod1 := mul_lt_mul_of_pos_right hsqrt (Real.exp_pos (2 / Real.exp 1))
  have hprod2 := mul_lt_mul_of_pos_left hexp_two (by norm_num : (0 : ℝ) < 1.733)
  have hnum : (1.733 : ℝ) * ((0.816 : ℝ)⁻¹) ^ 4 < 4 := by norm_num
  linarith

private lemma half_mul_le_one_sub_two_rpow_neg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) :
    τ / 2 ≤ 1 - (2 : ℝ) ^ (-τ) := by
  have hineq := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 / 2 : ℝ))
    (by linarith : 0 ≤ 1 - 2 * τ) (by linarith : 0 ≤ 2 * τ) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.rpow_zero, mul_one] at hineq
  rw [show 2 * τ * (-1 / 2 : ℝ) = -τ by ring,
    show (2 : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow]] at hineq
  have hsqrt2 : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num),
      show (3 / 4 : ℝ)⁻¹ = Real.sqrt ((4 / 3 : ℝ) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]; norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsqrt2 (by linarith : 0 ≤ 2 * τ)
  linarith

private lemma prefix_sum_le_rpow {p : ℝ} (hp : 1 < p) {b : ℕ → ℝ} {k : ℕ}
    (hb_nonneg : ∀ i < k, 0 ≤ b i)
    (hb_sum : ∑ i ∈ Finset.range k, b i ^ p ≤ 1) :
    ∑ i ∈ Finset.range k, b i ≤ (k : ℝ) ^ (1 - 1 / p) := by
  rcases eq_or_ne k 0 with rfl | _
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    exact Real.rpow_nonneg le_rfl _
  · have hp0 : 0 < p := by linarith
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range k, b i :=
      Finset.sum_nonneg fun i hi => hb_nonneg i (Finset.mem_range.mp hi)
    have hrpow := Real.rpow_sum_le_const_mul_sum_rpow (Finset.range k) b hp.le
    have habs_sum : ∑ i ∈ Finset.range k, |b i| = ∑ i ∈ Finset.range k, b i :=
      Finset.sum_congr rfl fun i hi => abs_of_nonneg (hb_nonneg i (Finset.mem_range.mp hi))
    have habs_p : ∑ i ∈ Finset.range k, |b i| ^ p = ∑ i ∈ Finset.range k, b i ^ p :=
      Finset.sum_congr rfl fun i hi => by
        rw [abs_of_nonneg (hb_nonneg i (Finset.mem_range.mp hi))]
    rw [habs_sum, habs_p, Finset.card_range] at hrpow
    have hbound_p : (∑ i ∈ Finset.range k, b i) ^ p ≤ (k : ℝ) ^ (p - 1) := by
      calc (∑ i ∈ Finset.range k, b i) ^ p
        _ ≤ (k : ℝ) ^ (p - 1) * ∑ i ∈ Finset.range k, b i ^ p := hrpow
        _ ≤ (k : ℝ) ^ (p - 1) * 1 :=
          mul_le_mul_of_nonneg_left hb_sum (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        _ = (k : ℝ) ^ (p - 1) := mul_one _
    have hinv :=
      Real.rpow_le_rpow (Real.rpow_nonneg hsum_nonneg p) hbound_p (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul hsum_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (Nat.cast_nonneg k), show (p - 1) * (1 / p) = 1 - 1 / p by field_simp] at hinv
    exact hinv

/-- Cutoff decomposition bound for a geometrically capped moment sequence: splitting at any cutoff
index `k ≤ N + 1` bounds `∑ i ∈ Finset.range (N + 1), a i` by the Hölder prefix term `(k : ℝ) ^ τ`
plus the finite geometric tail, scaled by `B ^ ((1 + ρ) / (1 + 3 * ρ))`. -/
theorem sum_le_rpow_mul_cutoff_of_moment_bound {ρ B : ℝ} {N k : ℕ} {a : ℕ → ℝ}
    (hρ0 : 0 < ρ) (hB : 0 < B) (hk : k ≤ N + 1)
    (ha_nonneg : ∀ i ≤ N, 0 ≤ a i)
    (ha_sum : ∑ i ∈ Finset.range (N + 1), a i ^ ((1 + 3 * ρ) / (1 + ρ)) ≤ B)
    (ha_cap : ∀ i ≤ N, a i ^ ((1 + 3 * ρ) / (1 + ρ)) ≤ 2 ^ (-(i : ℝ) * (2 * ρ / (1 + ρ))) * B) :
    let τ : ℝ := 2 * ρ / (1 + 3 * ρ)
    ∑ i ∈ Finset.range (N + 1), a i ≤
      B ^ ((1 + ρ) / (1 + 3 * ρ)) *
        ((k : ℝ) ^ τ + 2 ^ (-(k : ℝ) * τ) * (1 - 2 ^ (-τ * (N + 1 - k : ℕ))) / (1 - 2 ^ (-τ))) := by
  intro τ
  set p : ℝ := (1 + 3 * ρ) / (1 + ρ)
  have h1ρ : 0 < 1 + ρ := by linarith
  have h13ρ : 0 < 1 + 3 * ρ := by linarith
  have hp_gt_one : 1 < p := by rw [one_lt_div h1ρ]; linarith
  have hp_pos : 0 < p := by linarith
  have hinv_p : 1 / p = (1 + ρ) / (1 + 3 * ρ) := by simp only [p]; field_simp
  have hτ_eq : 1 - 1 / p = τ := by rw [hinv_p]; simp only [τ]; field_simp; ring
  have hτ_pos : 0 < τ := by positivity
  set Bp : ℝ := B ^ ((1 + ρ) / (1 + 3 * ρ))
  have hBp_pos : 0 < Bp := Real.rpow_pos_of_pos hB _
  let b : ℕ → ℝ := fun i => a i / Bp
  have hb_nonneg : ∀ i ≤ N, 0 ≤ b i := fun i hi => div_nonneg (ha_nonneg i hi) hBp_pos.le
  have hBp_rpow : Bp ^ p = B := by
    rw [← Real.rpow_mul hB.le, show (1 + ρ) / (1 + 3 * ρ) * p = 1 by simp only [p]; field_simp,
      Real.rpow_one]
  have hb_rpow : ∀ i ≤ N, b i ^ p = a i ^ p / B := fun i hi => by
    rw [Real.div_rpow (ha_nonneg i hi) hBp_pos.le, hBp_rpow]
  have hb_sum_N : ∑ i ∈ Finset.range (N + 1), b i ^ p ≤ 1 := by
    calc ∑ i ∈ Finset.range (N + 1), b i ^ p
      _ = ∑ i ∈ Finset.range (N + 1), a i ^ p / B :=
          Finset.sum_congr rfl fun i hi => hb_rpow i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = (∑ i ∈ Finset.range (N + 1), a i ^ p) / B := (Finset.sum_div _ _ _).symm
      _ ≤ B / B := div_le_div_of_nonneg_right ha_sum hB.le
      _ = 1 := div_self hB.ne'
  have hb_sum_k : ∑ i ∈ Finset.range k, b i ^ p ≤ 1 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) ?_) hb_sum_N
    intro i hi _
    exact Real.rpow_nonneg (hb_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) _
  have hprefix : ∑ i ∈ Finset.range k, b i ≤ (k : ℝ) ^ τ := by
    rw [← hτ_eq]
    exact prefix_sum_le_rpow hp_gt_one
      (fun i hi => hb_nonneg i (Nat.lt_succ_iff.mp (lt_of_lt_of_le hi hk))) hb_sum_k
  have hb_cap : ∀ i ≤ N, b i ≤ (2 : ℝ) ^ (-τ * (i : ℝ)) := fun i hi => by
    have hbi_p : b i ^ p ≤ (2 : ℝ) ^ (-(i : ℝ) * (2 * ρ / (1 + ρ))) := by
      rw [hb_rpow i hi, div_le_iff₀ hB]; exact ha_cap i hi
    have hbi_nonneg : 0 ≤ b i := hb_nonneg i hi
    have hinv :=
      Real.rpow_le_rpow (Real.rpow_nonneg hbi_nonneg p) hbi_p (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul hbi_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hinv
    have hexp_i : -(i : ℝ) * (2 * ρ / (1 + ρ)) * (1 / p) = -τ * (i : ℝ) := by
      rw [hinv_p]; simp only [τ]; field_simp
    rwa [hexp_i] at hinv
  let r : ℝ := (2 : ℝ) ^ (-τ)
  have hr_ne_one : r ≠ 1 :=
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)).ne
  have htail : ∑ i ∈ Finset.Ico k (N + 1), b i ≤
      (2 : ℝ) ^ (-(k : ℝ) * τ) * (1 - (2 : ℝ) ^ (-τ * (N + 1 - k : ℕ))) /
        (1 - (2 : ℝ) ^ (-τ)) := by
    calc ∑ i ∈ Finset.Ico k (N + 1), b i
      _ ≤ ∑ i ∈ Finset.Ico k (N + 1), r ^ i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
          have hpow_eq : r ^ i = (2 : ℝ) ^ (-τ * (i : ℝ)) := by
            dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          exact hpow_eq ▸ hb_cap i hiN
      _ = (r ^ k - r ^ (N + 1)) / (1 - r) := geom_sum_Ico' hr_ne_one hk
      _ = (2 : ℝ) ^ (-(k : ℝ) * τ) * (1 - (2 : ℝ) ^ (-τ * (N + 1 - k : ℕ))) /
            (1 - (2 : ℝ) ^ (-τ)) := by
          have hrk : r ^ k = (2 : ℝ) ^ (-(k : ℝ) * τ) := by
            dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
          have hrN : r ^ (N + 1) =
              (2 : ℝ) ^ (-(k : ℝ) * τ) * (2 : ℝ) ^ (-τ * (N + 1 - k : ℕ)) := by
            dsimp [r]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; rw [Nat.cast_sub hk]; push_cast; ring
          rw [hrk, hrN]; dsimp [r]; ring
  have hsplit := (Finset.sum_range_add_sum_Ico b hk).symm
  have ha_eq : ∑ i ∈ Finset.range (N + 1), a i = Bp * ∑ i ∈ Finset.range (N + 1), b i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_div_cancel₀ (a i) hBp_pos.ne').symm
  rw [ha_eq]
  exact mul_le_mul_of_nonneg_left (by linarith) hBp_pos.le

/-- Geometrically capped moment bound: if `0 ≤ ρ ≤ 1`, `0 < B`, and `a₀, …, a_N ≥ 0` satisfy both
the aggregate moment bound `∑ i ∈ Finset.range (N + 1), a i ^ ((1 + 3 * ρ) / (1 + ρ)) ≤ B` and
the geometric decay cap `a i ^ ((1 + 3 * ρ) / (1 + ρ)) ≤ 2 ^ (-i * (2 * ρ / (1 + ρ))) * B`, then
`∑ i ∈ Finset.range (N + 1), a i ≤ 5 * B ^ ((1 + ρ) / (1 + 3 * ρ))`. -/
theorem sum_le_five_mul_rpow_of_moment_bound {ρ B : ℝ} {N : ℕ} {a : ℕ → ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hB : 0 < B)
    (ha_nonneg : ∀ i ≤ N, 0 ≤ a i)
    (ha_sum : ∑ i ∈ Finset.range (N + 1), a i ^ ((1 + 3 * ρ) / (1 + ρ)) ≤ B)
    (ha_cap : ∀ i ≤ N, a i ^ ((1 + 3 * ρ) / (1 + ρ)) ≤ 2 ^ (-(i : ℝ) * (2 * ρ / (1 + ρ))) * B) :
    ∑ i ∈ Finset.range (N + 1), a i ≤ 5 * B ^ ((1 + ρ) / (1 + 3 * ρ)) := by
  rcases hρ0.eq_or_lt with rfl | hρ_pos
  · simp only [mul_zero, add_zero, div_one, Real.rpow_one] at ha_sum ⊢
    linarith
  · set τ : ℝ := 2 * ρ / (1 + 3 * ρ)
    have h13ρ : 0 < 1 + 3 * ρ := by linarith
    have hτ_pos : 0 < τ := by positivity
    have hτ_le_half : τ ≤ 1 / 2 := by
      simp only [τ]; rw [div_le_div_iff₀ h13ρ (by norm_num)]; linarith
    have hu_ge_two : 2 ≤ 1 / τ := by rw [le_div_iff₀ hτ_pos]; linarith
    let K : ℕ := ⌈(2 / τ) * Real.logb 2 (1 / τ)⌉₊
    let k : ℕ := min (N + 1) K
    have hk_le : k ≤ N + 1 := Nat.min_le_left _ _
    have hcutoff :=
      sum_le_rpow_mul_cutoff_of_moment_bound hρ_pos hB hk_le ha_nonneg ha_sum ha_cap
    dsimp only at hcutoff
    change ∑ i ∈ Finset.range (N + 1), a i ≤ B ^ ((1 + ρ) / (1 + 3 * ρ)) *
      ((k : ℝ) ^ τ +
        2 ^ (-(k : ℝ) * τ) * (1 - 2 ^ (-τ * (N + 1 - k : ℕ))) / (1 - 2 ^ (-τ))) at hcutoff
    have hK_le : (K : ℝ) ≤ 3 / τ ^ 2 := by
      have hlog_pos : 0 < Real.logb 2 (1 / τ) := Real.logb_pos (by norm_num) (by linarith)
      have hceil : (K : ℝ) < (2 / τ) * Real.logb 2 (1 / τ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hprod_lt := mul_lt_mul_of_pos_left (logb_two_lt_self_of_two_le hu_ge_two)
        (by positivity : 0 < 2 / τ)
      have hprod_eq : (2 / τ) * (1 / τ) = 2 / τ ^ 2 := by ring
      have hone_le : 1 ≤ 1 / τ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hadd_eq : 2 / τ ^ 2 + 1 / τ ^ 2 = 3 / τ ^ 2 := by ring
      linarith
    have hK_rpow_lt_four : (K : ℝ) ^ τ < 4 := by
      have h2 : (3 / τ ^ 2) ^ τ = (3 : ℝ) ^ τ * (τ ^ 2) ^ (-τ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr (sq_nonneg τ)),
          Real.inv_rpow (sq_nonneg τ), ← Real.rpow_neg (sq_nonneg τ)]
      have h3 : (3 : ℝ) ^ τ ≤ Real.sqrt 3 := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hτ_le_half
      have h4 : (τ ^ 2) ^ (-τ) ≤ Real.exp (2 / Real.exp 1) := by
        rw [← Real.rpow_natCast τ 2, ← Real.rpow_mul hτ_pos.le, show (2 : ℕ) * -τ = -2 * τ by
          push_cast; ring, Real.rpow_def_of_pos hτ_pos]
        apply Real.exp_le_exp.mpr
        have hlog_bound := neg_mul_log_le_inv_exp_one hτ_pos
        have hrew : Real.log τ * (-2 * τ) = 2 * (-τ * Real.log τ) := by ring
        have hdiv_eq : 2 * (Real.exp 1)⁻¹ = 2 / Real.exp 1 := by ring
        linarith
      calc (K : ℝ) ^ τ
        _ ≤ (3 / τ ^ 2) ^ τ := Real.rpow_le_rpow (Nat.cast_nonneg K) hK_le hτ_pos.le
        _ = (3 : ℝ) ^ τ * (τ ^ 2) ^ (-τ) := h2
        _ ≤ Real.sqrt 3 * Real.exp (2 / Real.exp 1) :=
          mul_le_mul h3 h4 (Real.rpow_nonneg (sq_nonneg τ) _) (Real.sqrt_nonneg _)
        _ < 4 := sqrt_three_mul_exp_two_div_exp_one_lt_four
    have hk_rpow_lt_four : (k : ℝ) ^ τ < 4 :=
      lt_of_le_of_lt
        (Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast Nat.min_le_right _ _) hτ_pos.le)
        hK_rpow_lt_four
    have hdenom_ge := half_mul_le_one_sub_two_rpow_neg hτ_pos.le hτ_le_half
    have hdenom_pos : 0 < 1 - (2 : ℝ) ^ (-τ) := by linarith
    have htail_le_one :
        (2 : ℝ) ^ (-(k : ℝ) * τ) * (1 - (2 : ℝ) ^ (-τ * (N + 1 - k : ℕ))) /
          (1 - (2 : ℝ) ^ (-τ)) ≤ 1 := by
      rcases le_or_gt (N + 1) K with hNK | hKN
      · have hk_eq : k = N + 1 := Nat.min_eq_left hNK
        simp [hk_eq]
      · have hk_eq : k = K := Nat.min_eq_right hKN.le
        have hK_ge : (2 / τ) * Real.logb 2 (1 / τ) ≤ (k : ℝ) := by
          rw [hk_eq]; exact Nat.le_ceil _
        have hmul_tau : 2 * Real.logb 2 (1 / τ) ≤ (k : ℝ) * τ := by
          have := mul_le_mul_of_nonneg_right hK_ge hτ_pos.le
          have hsimp : (2 / τ) * Real.logb 2 (1 / τ) * τ = 2 * Real.logb 2 (1 / τ) := by field_simp
          linarith
        have htwo_pow_k : (2 : ℝ) ^ (-(k : ℝ) * τ) ≤ τ ^ 2 := by
          calc (2 : ℝ) ^ (-(k : ℝ) * τ)
            _ ≤ (2 : ℝ) ^ (-2 * Real.logb 2 (1 / τ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = ((2 : ℝ) ^ Real.logb 2 (1 / τ)) ^ (-2 : ℝ) := by
              rw [mul_comm (-2 : ℝ), Real.rpow_mul (by norm_num)]
            _ = (1 / τ) ^ (-2 : ℝ) := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
            _ = τ ^ 2 := by
              rw [one_div, Real.inv_rpow hτ_pos.le, ← Real.rpow_neg hτ_pos.le]; norm_num
        have hfactor_le_one : 1 - (2 : ℝ) ^ (-τ * (N + 1 - k : ℕ)) ≤ 1 := by
          have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-τ * (N + 1 - k : ℕ))
          linarith
        rw [div_le_one hdenom_pos]
        calc (2 : ℝ) ^ (-(k : ℝ) * τ) * (1 - (2 : ℝ) ^ (-τ * (N + 1 - k : ℕ)))
          _ ≤ (2 : ℝ) ^ (-(k : ℝ) * τ) * 1 :=
            mul_le_mul_of_nonneg_left hfactor_le_one (Real.rpow_nonneg (by norm_num) _)
          _ ≤ τ ^ 2 := by linarith
          _ ≤ τ / 2 := by nlinarith
          _ ≤ 1 - (2 : ℝ) ^ (-τ) := hdenom_ge
    calc ∑ i ∈ Finset.range (N + 1), a i
      _ ≤ B ^ ((1 + ρ) / (1 + 3 * ρ)) * 5 :=
        le_trans hcutoff (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hB.le _))
      _ = 5 * B ^ ((1 + ρ) / (1 + 3 * ρ)) := by ring

/-! ### Section 4.1: Estimate-Sequence Step Sizes, Weights, and Weighted Hölder Bounds -/

/-- Estimate-sequence step size `α_t = 2 / (t + 1)` used in the `A-BLCI` subroutine. -/
noncomputable def ablciAlpha (t : ℕ) : ℝ := 2 / ((t : ℝ) + 1)

theorem ablciAlpha_def (t : ℕ) : ablciAlpha t = 2 / ((t : ℝ) + 1) := by rfl

@[simp, grind =]
theorem ablciAlpha_one : ablciAlpha 1 = 1 := by norm_num [ablciAlpha]

theorem ablciAlpha_pos (t : ℕ) : 0 < ablciAlpha t := by rw [ablciAlpha_def]; positivity

theorem ablciAlpha_nonneg (t : ℕ) : 0 ≤ ablciAlpha t := (ablciAlpha_pos t).le

theorem ablciAlpha_le_one {t : ℕ} (ht : 1 ≤ t) : ablciAlpha t ≤ 1 := by
  rw [ablciAlpha_def, div_le_one (by positivity)]
  have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  linarith

/-- Estimate-sequence telescoping weight `ω_t = t * (t + 1) / 2` paired with `ablciAlpha`. -/
noncomputable def ablciOmega (t : ℕ) : ℝ := (t : ℝ) * ((t : ℝ) + 1) / 2

theorem ablciOmega_def (t : ℕ) : ablciOmega t = (t : ℝ) * ((t : ℝ) + 1) / 2 := by rfl

@[simp, grind =]
theorem ablciOmega_zero : ablciOmega 0 = 0 := by simp [ablciOmega]

@[simp, grind =]
theorem ablciOmega_one : ablciOmega 1 = 1 := by norm_num [ablciOmega]

theorem ablciOmega_nonneg (t : ℕ) : 0 ≤ ablciOmega t := by rw [ablciOmega_def]; positivity

/-- Telescoping identity `ω_t * (1 - α_t) = ω_{t - 1}` for `1 ≤ t`. -/
theorem ablciOmega_mul_one_sub_alpha {t : ℕ} (ht : 1 ≤ t) :
    ablciOmega t * (1 - ablciAlpha t) = ablciOmega (t - 1) := by
  rw [ablciOmega_def, ablciAlpha_def, ablciOmega_def, Nat.cast_sub ht, Nat.cast_one]
  have : (t : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Quadratic lower bound `t ^ 2 / 2 ≤ ω_t`. -/
theorem half_sq_le_ablciOmega (t : ℕ) : (t : ℝ) ^ 2 / 2 ≤ ablciOmega t := by
  rw [ablciOmega_def]; have : 0 ≤ (t : ℝ) := Nat.cast_nonneg t; nlinarith

/-- Upper bound `ω_j * α_j ^ (1 + ρ) ≤ 2 ^ ρ * j ^ (1 - ρ)` for `0 ≤ ρ` and `1 ≤ j`. -/
theorem ablciOmega_mul_alpha_rpow_le {ρ : ℝ} {j : ℕ} (hρ0 : 0 ≤ ρ) (hj : 1 ≤ j) :
    ablciOmega j * ablciAlpha j ^ (1 + ρ) ≤ 2 ^ ρ * (j : ℝ) ^ (1 - ρ) := by
  rw [ablciOmega_def, ablciAlpha_def]
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hj)
  have hj1_pos : 0 < (j : ℝ) + 1 := by linarith
  rw [Real.div_rpow (by norm_num) hj1_pos.le, Real.rpow_add (by norm_num), Real.rpow_one,
    Real.rpow_add hj1_pos, Real.rpow_one, show (j : ℝ) * ((j : ℝ) + 1) / 2 *
      (2 * (2 : ℝ) ^ ρ / (((j : ℝ) + 1) * ((j : ℝ) + 1) ^ ρ)) =
      (2 : ℝ) ^ ρ * ((j : ℝ) / ((j : ℝ) + 1) ^ ρ) by
    have : (j : ℝ) + 1 ≠ 0 := hj1_pos.ne'
    have : ((j : ℝ) + 1) ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hj1_pos ρ).ne'
    field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
  simpa [Real.rpow_sub hj_pos] using div_le_div_of_nonneg_left hj_pos.le
    (Real.rpow_pos_of_pos hj_pos ρ) (Real.rpow_le_rpow hj_pos.le (by linarith) hρ0)

/-- Estimate-sequence telescoping bound: if `g j ≤ (1 - α_j) * g (j - 1) + c * α_j ^ (1 + ρ) *
d j ^ (1 + ρ)` for all `j ∈ {1, …, t}`, then `ω_t * g t ≤ c * ∑_{j=1}^t ω_j α_j^{1+ρ} d_j^{1+ρ}`. -/
theorem ablciOmega_mul_le_sum_Icc {ρ c : ℝ} {t : ℕ} {g d : ℕ → ℝ}
    (hrec : ∀ j ∈ Finset.Icc 1 t,
      g j ≤ (1 - ablciAlpha j) * g (j - 1) + c * ablciAlpha j ^ (1 + ρ) * d j ^ (1 + ρ)) :
    ablciOmega t * g t ≤
      c * ∑ j ∈ Finset.Icc 1 t, ablciOmega j * ablciAlpha j ^ (1 + ρ) * d j ^ (1 + ρ) := by
  induction t with
  | zero => simp
  | succ m ih =>
    have ih' := ih fun j hj => hrec j (Finset.Icc_subset_Icc_right (Nat.le_succ m) hj)
    have hrec_m := hrec (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [Nat.add_sub_cancel] at hrec_m
    have hstep := mul_le_mul_of_nonneg_left hrec_m (ablciOmega_nonneg (m + 1))
    have htel : ablciOmega (m + 1) * ((1 - ablciAlpha (m + 1)) * g m) = ablciOmega m * g m := by
      rw [← mul_assoc, ablciOmega_mul_one_sub_alpha (by omega), Nat.add_sub_cancel]
    rw [Finset.sum_Icc_succ_top (by omega), mul_add]
    have hexpand : ablciOmega (m + 1) * ((1 - ablciAlpha (m + 1)) * g m +
        c * ablciAlpha (m + 1) ^ (1 + ρ) * d (m + 1) ^ (1 + ρ)) = ablciOmega m * g m +
        c * (ablciOmega (m + 1) * ablciAlpha (m + 1) ^ (1 + ρ) * d (m + 1) ^ (1 + ρ)) := by
      rw [mul_add, htel]; ring
    linarith

private lemma sum_Icc_sq_le_cube (t : ℕ) : ∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := by
  calc ∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ 2
    _ ≤ ∑ _j ∈ Finset.Icc 1 t, (t : ℝ) ^ 2 := Finset.sum_le_sum fun j hj => by
        have : (j : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
        have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith
    _ = (t : ℝ) ^ 3 := by
        rw [Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul]; ring

/-- Weighted Hölder inequality for `A-BLCI` step lengths: for `0 ≤ ρ ≤ 1` and nonnegative `d j`,
`∑_{j=1}^t j^{1-ρ} d_j^{1+ρ} ≤ (∑_{j=1}^t d_j^2)^{(1+ρ)/2} * t^{3(1-ρ)/2}`. -/
theorem sum_Icc_rpow_mul_rpow_le {ρ : ℝ} {t : ℕ} {d : ℕ → ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hd : ∀ j ∈ Finset.Icc 1 t, 0 ≤ d j) :
    ∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ (1 - ρ) * d j ^ (1 + ρ) ≤
      (∑ j ∈ Finset.Icc 1 t, d j ^ 2) ^ ((1 + ρ) / 2) * (t : ℝ) ^ (3 * (1 - ρ) / 2) := by
  rcases hρ1.eq_or_lt with rfl | hρ_lt_one
  · simp only [sub_self, Real.rpow_zero, one_mul, mul_zero, zero_div, mul_one]
    rw [show (1 + (1 : ℝ)) / 2 = 1 by norm_num, Real.rpow_one]
    exact Finset.sum_le_sum fun j _ => by
      rw [show (1 + (1 : ℝ)) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  · set p : ℝ := 2 / (1 + ρ)
    set q : ℝ := 2 / (1 - ρ)
    have h1ρ : 0 < 1 + ρ := by linarith
    have h1mρ : 0 < 1 - ρ := by linarith
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
      ⟨by simp only [p]; rw [one_lt_div h1ρ]; linarith, by simp only [p, q]; field_simp; ring⟩
    let f : ℕ → ℝ := fun j => d j ^ (1 + ρ)
    let g : ℕ → ℝ := fun j => (j : ℝ) ^ (1 - ρ)
    have hf_nonneg : ∀ j ∈ Finset.Icc 1 t, 0 ≤ f j := fun j hj => Real.rpow_nonneg (hd j hj) _
    have hg_nonneg : ∀ j ∈ Finset.Icc 1 t, 0 ≤ g j :=
      fun j _ => Real.rpow_nonneg (Nat.cast_nonneg j) _
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.Icc 1 t) hpq hf_nonneg hg_nonneg
    have hfp : ∑ j ∈ Finset.Icc 1 t, f j ^ p = ∑ j ∈ Finset.Icc 1 t, d j ^ 2 :=
      Finset.sum_congr rfl fun j hj => by
        dsimp [f]; rw [← Real.rpow_mul (hd j hj), show (1 + ρ) * p = 2 by simp only [p]; field_simp,
          Real.rpow_two]
    have hgq : ∑ j ∈ Finset.Icc 1 t, g j ^ q = ∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by
        dsimp [g]; rw [← Real.rpow_mul (Nat.cast_nonneg j),
          show (1 - ρ) * q = 2 by simp only [q]; field_simp, Real.rpow_two]
    rw [show ∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ (1 - ρ) * d j ^ (1 + ρ) =
      ∑ j ∈ Finset.Icc 1 t, f j * g j from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    rw [hfp, hgq, show 1 / p = (1 + ρ) / 2 by simp only [p]; field_simp,
      show 1 / q = (1 - ρ) / 2 by simp only [q]; field_simp] at hholder
    have hj_bound : (∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ 2) ^ ((1 - ρ) / 2) ≤
        (t : ℝ) ^ (3 * (1 - ρ) / 2) := by
      calc (∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ 2) ^ ((1 - ρ) / 2)
        _ ≤ ((t : ℝ) ^ 3) ^ ((1 - ρ) / 2) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sum_Icc_sq_le_cube t) (by positivity)
        _ = (t : ℝ) ^ (3 * (1 - ρ) / 2) := by
          rw [← Real.rpow_natCast (t : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg t)]; ring_nf
    exact le_trans hholder (mul_le_mul_of_nonneg_left hj_bound
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _))

/-- Universal constant lower bound `(1 / 100 : ℝ) ≤ ((1 + ρ) / (5 * 2 ^ (ρ + 1))) ^ (2 / (1 + ρ))`
for all `ρ ≥ 0` (in particular `ρ ∈ [0, 1]`). -/
theorem one_hundredth_le_holderConst {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    (1 / 100 : ℝ) ≤ ((1 + ρ) / (5 * 2 ^ (ρ + 1))) ^ (2 / (1 + ρ)) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hfive_rpow : 1 ≤ (1 + ρ) * (5 : ℝ) ^ ρ := by
    have : (1 : ℝ) ≤ (5 : ℝ) ^ ρ := Real.one_le_rpow (by norm_num) hρ0; nlinarith
  have hbase : (1 / 10 : ℝ) ^ (1 + ρ) ≤ (1 + ρ) / (5 * 2 ^ (ρ + 1)) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
      show (10 : ℝ) ^ ρ = (2 * 5 : ℝ) ^ ρ by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
      ← one_div, Real.rpow_add (by norm_num), Real.rpow_one,
      show 5 * ((2 : ℝ) ^ ρ * 2) = 10 * (2 : ℝ) ^ ρ by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (10 * (2 : ℝ) ^ ρ)
      _ ≤ ((1 + ρ) * (5 : ℝ) ^ ρ) * (10 * (2 : ℝ) ^ ρ) :=
        mul_le_mul_of_nonneg_right hfive_rpow (by positivity)
      _ = (1 + ρ) * (10 * ((2 : ℝ) ^ ρ * (5 : ℝ) ^ ρ)) := by ring
  have hrpow := Real.rpow_le_rpow (by positivity) hbase (by positivity : 0 ≤ 2 / (1 + ρ))
  rwa [← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ h1ρ.ne',
    show (1 / 10 : ℝ) ^ (2 : ℝ) = 1 / 100 by norm_num] at hrpow

/-! ### Section 4.1 & 4.2: Inner Complexity Scale `Q_ρ(μ, Δ)` and Outer Complexity Helpers -/

/-- The inner `A-BLCI` oracle complexity scale
`Q_ρ(μ, Δ) = (M_ρ ^ 2 / (μ ^ (1 + ρ) * Δ ^ (1 - ρ))) ^ (1 / (1 + 3 * ρ))`. -/
noncomputable def holderComplexityScale (ρ Mρ μ Δ : ℝ) : ℝ :=
  (Mρ ^ 2 / (μ ^ (1 + ρ) * Δ ^ (1 - ρ))) ^ (1 / (1 + 3 * ρ))

theorem holderComplexityScale_def (ρ Mρ μ Δ : ℝ) :
    holderComplexityScale ρ Mρ μ Δ =
      (Mρ ^ 2 / (μ ^ (1 + ρ) * Δ ^ (1 - ρ))) ^ (1 / (1 + 3 * ρ)) := by rfl

@[simp, grind =]
theorem holderComplexityScale_zero (M₀ μ Δ : ℝ) :
    holderComplexityScale 0 M₀ μ Δ = M₀ ^ 2 / (μ * Δ) := by simp [holderComplexityScale]

@[simp, grind =]
theorem holderComplexityScale_one {M₁ μ Δ : ℝ} (hM : 0 ≤ M₁) (hμ : 0 < μ) :
    holderComplexityScale 1 M₁ μ Δ = Real.sqrt (M₁ / μ) := by
  rw [holderComplexityScale_def, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num,
    show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) / (1 + 3 * 1) = 1 / 4 by norm_num,
    Real.rpow_natCast, Real.rpow_zero, mul_one, ← div_pow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (M₁ / μ) 2, ← Real.rpow_mul (div_nonneg hM hμ.le)]
  norm_num

theorem holderComplexityScale_nonneg {ρ Mρ μ Δ : ℝ} (hμ : 0 ≤ μ) (hΔ : 0 ≤ Δ) :
    0 ≤ holderComplexityScale ρ Mρ μ Δ := by
  rw [holderComplexityScale_def]
  exact Real.rpow_nonneg
    (div_nonneg (sq_nonneg Mρ) (mul_nonneg (Real.rpow_nonneg hμ _) (Real.rpow_nonneg hΔ _))) _

theorem holderComplexityScale_pos {ρ Mρ μ Δ : ℝ} (hM : 0 < Mρ) (hμ : 0 < μ) (hΔ : 0 < Δ) :
    0 < holderComplexityScale ρ Mρ μ Δ := by
  rw [holderComplexityScale_def]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Safety-check gap contraction bound `Q_ρ(μ, 4Δ/5) ≤ (5/4) * Q_ρ(μ, Δ)`. -/
theorem holderComplexityScale_four_fifths_le {ρ Mρ μ Δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hμ : 0 < μ) (hΔ : 0 < Δ) :
    holderComplexityScale ρ Mρ μ (4 * Δ / 5) ≤ (5 / 4 : ℝ) * holderComplexityScale ρ Mρ μ Δ := by
  rw [holderComplexityScale_def, holderComplexityScale_def]
  have h13ρ : 0 < 1 + 3 * ρ := by linarith
  have hrew : Mρ ^ 2 / (μ ^ (1 + ρ) * (4 * Δ / 5) ^ (1 - ρ)) =
      (5 / 4 : ℝ) ^ (1 - ρ) * (Mρ ^ 2 / (μ ^ (1 + ρ) * Δ ^ (1 - ρ))) := by
    rw [show 4 * Δ / 5 = (4 / 5 : ℝ) * Δ by ring, Real.mul_rpow (by norm_num) hΔ.le]
    have h54 : ((4 / 5 : ℝ) ^ (1 - ρ))⁻¹ = (5 / 4 : ℝ) ^ (1 - ρ) := by
      rw [← Real.inv_rpow (by norm_num)]; norm_num
    calc Mρ ^ 2 / (μ ^ (1 + ρ) * ((4 / 5 : ℝ) ^ (1 - ρ) * Δ ^ (1 - ρ)))
      _ = ((4 / 5 : ℝ) ^ (1 - ρ))⁻¹ * (Mρ ^ 2 / (μ ^ (1 + ρ) * Δ ^ (1 - ρ))) := by ring
      _ = (5 / 4 : ℝ) ^ (1 - ρ) * (Mρ ^ 2 / (μ ^ (1 + ρ) * Δ ^ (1 - ρ))) := by rw [h54]
  rw [hrew, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
  have hexp_le : (1 - ρ) * (1 / (1 + 3 * ρ)) ≤ 1 := by rw [mul_one_div, div_le_one h13ρ]; linarith
  exact mul_le_mul_of_nonneg_right
    (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5 / 4) hexp_le)
    (by positivity)

/-- Along an embedded `μ`-search with constant product `μ₁ * Δ₁ = μ₂ * Δ₂` and decreasing modulus
`μ₂ ≤ μ₁`, the complexity scale is monotone: `Q_ρ(μ₁, Δ₁) ≤ Q_ρ(μ₂, Δ₂)`. -/
theorem holderComplexityScale_mono_of_mul_eq {ρ Mρ μ₁ Δ₁ μ₂ Δ₂ : ℝ}
    (hρ0 : 0 ≤ ρ) (hμ₂ : 0 < μ₂) (hμ_le : μ₂ ≤ μ₁) (hΔ₁ : 0 < Δ₁) (hmul : μ₁ * Δ₁ = μ₂ * Δ₂) :
    holderComplexityScale ρ Mρ μ₁ Δ₁ ≤ holderComplexityScale ρ Mρ μ₂ Δ₂ := by
  rw [holderComplexityScale_def, holderComplexityScale_def]
  have hμ₁ : 0 < μ₁ := lt_of_lt_of_le hμ₂ hμ_le
  have hΔ₂ : 0 < Δ₂ := (mul_pos_iff_of_pos_left hμ₂).mp (hmul ▸ mul_pos hμ₁ hΔ₁)
  have hdenom_eq : ∀ {μ Δ : ℝ}, 0 < μ → 0 < Δ →
      μ ^ (1 + ρ) * Δ ^ (1 - ρ) = μ ^ (2 * ρ) * (μ * Δ) ^ (1 - ρ) := fun hμ hΔ => by
    rw [Real.mul_rpow hμ.le hΔ.le, ← mul_assoc, ← Real.rpow_add hμ]; congr 2; ring
  rw [hdenom_eq hμ₁ hΔ₁, hdenom_eq hμ₂ hΔ₂, hmul]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply div_le_div_of_nonneg_left (sq_nonneg Mρ) (by positivity)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hμ₂.le hμ_le (by positivity))
    (Real.rpow_nonneg (mul_pos hμ₂ hΔ₂).le _)

/-- Outer geometric step factor: `S` at `ρ = 1`, and `min (1 / (1 - ρ)) S` for `ρ ≠ 1`. -/
noncomputable def holderStepFactor (ρ : ℝ) (S : ℕ) : ℝ :=
  if ρ = 1 then (S : ℝ) else min (1 / (1 - ρ)) (S : ℝ)

theorem holderStepFactor_def (ρ : ℝ) (S : ℕ) :
    holderStepFactor ρ S = if ρ = 1 then (S : ℝ) else min (1 / (1 - ρ)) (S : ℝ) := by rfl

@[simp, grind =]
theorem holderStepFactor_one (S : ℕ) : holderStepFactor 1 S = (S : ℝ) := by simp [holderStepFactor]

theorem holderStepFactor_of_ne_one {ρ : ℝ} (hρ : ρ ≠ 1) (S : ℕ) :
    holderStepFactor ρ S = min (1 / (1 - ρ)) (S : ℝ) := by simp [holderStepFactor, hρ]

theorem holderStepFactor_nonneg {ρ : ℝ} (hρ1 : ρ ≤ 1) (S : ℕ) : 0 ≤ holderStepFactor ρ S := by
  rw [holderStepFactor_def]; split_ifs with h
  · exact Nat.cast_nonneg S
  · have : ρ < 1 := lt_of_le_of_ne hρ1 h
    exact le_min (by positivity) (Nat.cast_nonneg S)

/-- Geometric envelope sum bound across outer `A-BLW` iterations: for `0 ≤ ρ ≤ 1` and `S : ℕ`,
`∑_{k=1}^S ((3/4)^{(1-ρ)/(1+3ρ)})^{S-k} ≤ 16 * holderStepFactor ρ S`. -/
theorem sum_Icc_three_fourths_rpow_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (S : ℕ) :
    ∑ k ∈ Finset.Icc 1 S, (((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (S - k)) ≤
      16 * holderStepFactor ρ S := by
  set α : ℝ := (1 - ρ) / (1 + 3 * ρ)
  set r : ℝ := (3 / 4 : ℝ) ^ α
  have h13ρ : 0 < 1 + 3 * ρ := by linarith
  have hα_nonneg : 0 ≤ α := div_nonneg (by linarith) h13ρ.le
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hsum_le_S : ∑ k ∈ Finset.Icc 1 S, r ^ (S - k) ≤ (S : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 S, r ^ (S - k)
      _ ≤ ∑ _k ∈ Finset.Icc 1 S, (1 : ℝ) := Finset.sum_le_sum fun _ _ =>
          pow_le_one₀ hr_nonneg (Real.rpow_le_one (by norm_num) (by norm_num) hα_nonneg)
      _ = (S : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, show S + 1 - 1 = S by omega, nsmul_eq_mul, mul_one]
  rcases eq_or_ne ρ 1 with rfl | hρ_ne_one
  · rw [holderStepFactor_one]; have : 0 ≤ (S : ℝ) := Nat.cast_nonneg S; linarith
  · rw [holderStepFactor_of_ne_one hρ_ne_one, mul_min_of_nonneg _ _ (by norm_num)]
    have hρ_lt_one : ρ < 1 := lt_of_le_of_ne hρ1 hρ_ne_one
    have hα_pos : 0 < α := div_pos (by linarith) h13ρ
    have hα_le_one : α ≤ 1 := by rw [div_le_one h13ρ]; linarith
    have hr_lt_one : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα_pos
    have hone_sub_r : α / 4 ≤ 1 - r := by
      have hineq := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 3 / 4)).2
        (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (by linarith : 0 ≤ 1 - α) hα_nonneg (by ring : (1 - α) + α = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.rpow_zero, Real.rpow_one] at hineq
      linarith
    have hsum_reindex : ∑ k ∈ Finset.Icc 1 S, r ^ (S - k) = ∑ j ∈ Finset.range S, r ^ j :=
      Finset.sum_bij (fun k _ => S - k)
        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun _ hk₁ _ hk₂ _ => by
          have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
        (fun j hj => ⟨S - j, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; omega⟩) (fun _ _ => rfl)
    refine le_min ?_ (by have : 0 ≤ (S : ℝ) := Nat.cast_nonneg S; linarith)
    rw [hsum_reindex, geom_sum_eq hr_lt_one.ne]
    have hpos_denom : 0 < 1 - r := by linarith
    have hrS_nonneg : 0 ≤ r ^ S := pow_nonneg hr_nonneg S
    have hgeom_le : (r ^ S - 1) / (r - 1) ≤ 1 / (1 - r) := by
      rw [show (r ^ S - 1) / (r - 1) = (1 - r ^ S) / (1 - r) by
        have : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt_one.ne
        have : 1 - r ≠ 0 := hpos_denom.ne'; field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) hpos_denom.le
    have hinv_le : 1 / (1 - r) ≤ 4 / α := by
      rw [one_div]; have h1 := inv_anti₀ (by positivity) hone_sub_r
      have h2 : (α / 4)⁻¹ = 4 / α := by have : α ≠ 0 := hα_pos.ne'; field_simp
      linarith
    have hfour_alpha : 4 / α ≤ 16 * (1 / (1 - ρ)) := by
      simp only [α]
      rw [show 4 / ((1 - ρ) / (1 + 3 * ρ)) = 4 * (1 + 3 * ρ) * (1 / (1 - ρ)) by field_simp]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- Outer `BLW` / `A-BLW` stopping-iteration index
`S_ε = max 0 ⌈log_{4/3}(4 * μ₀ * Δ₀ / (μ^* * ε))⌉` represented in `ℕ`. -/
noncomputable def blwStopIter (μ₀ Δ₀ μStar ε : ℝ) : ℕ :=
  Int.toNat ⌈Real.logb (4 / 3) (4 * μ₀ * Δ₀ / (μStar * ε))⌉

theorem blwStopIter_def (μ₀ Δ₀ μStar ε : ℝ) :
    blwStopIter μ₀ Δ₀ μStar ε =
      Int.toNat ⌈Real.logb (4 / 3) (4 * μ₀ * Δ₀ / (μStar * ε))⌉ := by rfl

/-- Cast to `ℤ`, `blwStopIter` coincides with `max 0 ⌈log_{4/3}(4 * μ₀ * Δ₀ / (μ^* * ε))⌉`. -/
theorem natCast_blwStopIter (μ₀ Δ₀ μStar ε : ℝ) :
    (blwStopIter μ₀ Δ₀ μStar ε : ℤ) =
      max 0 ⌈Real.logb (4 / 3) (4 * μ₀ * Δ₀ / (μStar * ε))⌉ := by
  rw [blwStopIter_def, Int.toNat_eq_max, max_comm]

/-- Product contraction at `S = blwStopIter μ₀ Δ₀ μStar ε`:
`(3 / 4) ^ S * (μ₀ * Δ₀) ≤ μStar * ε / 4`. -/
theorem three_fourths_pow_blwStopIter_mul_le {μ₀ Δ₀ μStar ε : ℝ}
    (hprod : 0 ≤ μ₀ * Δ₀) (hμStar : 0 < μStar) (hε : 0 < ε) :
    (3 / 4 : ℝ) ^ blwStopIter μ₀ Δ₀ μStar ε * (μ₀ * Δ₀) ≤ μStar * ε / 4 := by
  rcases hprod.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]; positivity
  · set S := blwStopIter μ₀ Δ₀ μStar ε
    set X : ℝ := 4 * μ₀ * Δ₀ / (μStar * ε)
    have hX_pos : 0 < X := by
      simp only [X]; rw [show 4 * μ₀ * Δ₀ = 4 * (μ₀ * Δ₀) by ring]; positivity
    have hceil_le : ⌈Real.logb (4 / 3) X⌉ ≤ (S : ℤ) := by
      rw [natCast_blwStopIter]; exact le_max_right 0 _
    have hpow_ge : X ≤ (4 / 3 : ℝ) ^ S := by
      rw [← Real.rpow_natCast]
      exact (Real.logb_le_iff_le_rpow (by norm_num) hX_pos).mp
        (le_trans (Int.le_ceil _) (by exact_mod_cast hceil_le))
    have h1 : (3 / 4 : ℝ) ^ S * X ≤ 1 := by
      rw [show (3 / 4 : ℝ) ^ S = ((4 / 3 : ℝ) ^ S)⁻¹ by rw [← inv_pow]; norm_num,
        inv_mul_le_iff₀ (by positivity), mul_one]
      exact hpow_ge
    rw [show μ₀ * Δ₀ = X * (μStar * ε / 4) by simp only [X]; field_simp, ← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ μStar * ε / 4)

/-- When `1 ≤ blwStopIter μ₀ Δ₀ μStar ε`, the contracted product at `blwStopIter` remains strictly
above `3 * μStar * ε / 16`. -/
theorem lt_three_fourths_pow_blwStopIter_mul {μ₀ Δ₀ μStar ε : ℝ}
    (hS : 1 ≤ blwStopIter μ₀ Δ₀ μStar ε)
    (hprod : 0 < μ₀ * Δ₀) (hμStar : 0 < μStar) (hε : 0 < ε) :
    3 * μStar * ε / 16 < (3 / 4 : ℝ) ^ blwStopIter μ₀ Δ₀ μStar ε * (μ₀ * Δ₀) := by
  set S := blwStopIter μ₀ Δ₀ μStar ε
  set X : ℝ := 4 * μ₀ * Δ₀ / (μStar * ε)
  have hX_pos : 0 < X := by
    simp only [X]; rw [show 4 * μ₀ * Δ₀ = 4 * (μ₀ * Δ₀) by ring]; positivity
  have hceil_pos : (0 : ℤ) < ⌈Real.logb (4 / 3) X⌉ := by
    by_contra hle; push Not at hle
    have : S = 0 := by
      rw [show S = _ from blwStopIter_def μ₀ Δ₀ μStar ε]; exact Int.toNat_of_nonpos hle
    omega
  have hS_eq : (S : ℤ) = ⌈Real.logb (4 / 3) X⌉ := by
    rw [show S = _ from blwStopIter_def μ₀ Δ₀ μStar ε]; exact Int.toNat_of_nonneg hceil_pos.le
  have hlt_log : ((S : ℝ) - 1) < Real.logb (4 / 3) X := by
    have hceil_lt := Int.ceil_lt_add_one (Real.logb (4 / 3) X)
    rw [← hS_eq] at hceil_lt; push_cast at hceil_lt; linarith
  have hpow_S : (4 / 3 : ℝ) ^ S < (4 / 3 : ℝ) * X := by
    rw [← Real.rpow_natCast, show (4 / 3 : ℝ) ^ (S : ℝ) =
      (4 / 3 : ℝ) * (4 / 3 : ℝ) ^ ((S : ℝ) - 1) by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]; field_simp]
    exact mul_lt_mul_of_pos_left
      ((Real.lt_logb_iff_rpow_lt (by norm_num) hX_pos).mp hlt_log) (by norm_num)
  have hinv_gt : (3 / 4 : ℝ) / X < (3 / 4 : ℝ) ^ S := by
    rw [show (3 / 4 : ℝ) ^ S = ((4 / 3 : ℝ) ^ S)⁻¹ by rw [← inv_pow]; norm_num, div_eq_mul_inv,
      show (3 / 4 : ℝ) * X⁻¹ = ((4 / 3 : ℝ) * X)⁻¹ by field_simp]
    exact inv_strictAnti₀ (by positivity) hpow_S
  rw [show μ₀ * Δ₀ = X * (μStar * ε / 4) by simp only [X]; field_simp, ← mul_assoc]
  have hprod_lt := mul_lt_mul_of_pos_right hinv_gt (by positivity : 0 < X * (μStar * ε / 4))
  have hlhs : (3 / 4 : ℝ) / X * (X * (μStar * ε / 4)) = 3 * μStar * ε / 16 := by
    have : X ≠ 0 := hX_pos.ne'; field_simp; ring
  linarith

/-- Monotonicity of `blwStopIter` under the initial `BLW`/`A-BLW` gap bound
`μ₀ * Δ₀ ≤ 2 * ‖g₀‖²`. -/
theorem blwStopIter_le {μ₀ Δ₀ gradNormSq μStar ε : ℝ}
    (hprod_pos : 0 < μ₀ * Δ₀) (hle : μ₀ * Δ₀ ≤ 2 * gradNormSq)
    (hμStar : 0 < μStar) (hε : 0 < ε) :
    blwStopIter μ₀ Δ₀ μStar ε ≤
      Int.toNat ⌈Real.logb (4 / 3) (8 * gradNormSq / (μStar * ε))⌉ := by
  rw [blwStopIter_def]
  refine Int.toNat_le_toNat (Int.ceil_mono (Real.logb_le_logb_of_le (by norm_num) ?_
    (div_le_div_of_nonneg_right (by linarith) (by positivity))))
  rw [show 4 * μ₀ * Δ₀ = 4 * (μ₀ * Δ₀) by ring]; positivity

end Papers.arxiv_2607_11878
