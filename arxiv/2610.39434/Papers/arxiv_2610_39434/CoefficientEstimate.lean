module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Chen, Chuangqiang Hu, Guorui Ma,
   "Length Bounds for MDS Algebraic Geometry Codes of Arbitrary Positive Genus",
   arXiv:2610.39434 (v1), https://arxiv.org/abs/2610.39434v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.MeanInequalities
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Elementary Symmetric Polynomials and Coefficient Estimate (`arXiv:2610.39434v1`)

This module formalizes Subsection 2.1 of Haojie Chen, Chuangqiang Hu, and Guorui Ma,
*Length Bounds for MDS Algebraic Geometry Codes of Arbitrary Positive Genus*
(`arXiv:2610.39434v1`), defining elementary symmetric polynomials over finite index sets,
establishing their generating polynomial identity, and proving the Cauchy coefficient estimate for
unit-modulus complex numbers.

## Main declarations

* `Papers.arxiv_2610_39434.elemSymm`, `Papers.arxiv_2610_39434.elemSymm_def`,
  `Papers.arxiv_2610_39434.elemSymm_zero`,
  `Papers.arxiv_2610_39434.elemSymm_eq_zero_of_lt`
* `Papers.arxiv_2610_39434.prod_one_add_mul_eq_sum_elemSymm`
* `Papers.arxiv_2610_39434.norm_elemSymm_div_choose_le`
* `Papers.arxiv_2610_39434.norm_elemSymm_le`

## Source correspondence

* Subsection 2.1 (`\eqref{eq:elementary-symmetric}`,
  `\eqref{eq:coefficient-bound}`): `elemSymm`, `prod_one_add_mul_eq_sum_elemSymm`,
  `norm_elemSymm_div_choose_le`, `norm_elemSymm_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_39434

/-- The `m`-th elementary symmetric polynomial evaluated on `z : ι → ℂ` over a finite set `s`,
defined as the sum of products `∏ i ∈ t, z i` over all `m`-element subsets `t ⊆ s`. -/
def elemSymm {ι : Type*} (s : Finset ι) (m : ℕ) (z : ι → ℂ) : ℂ :=
  ∑ t ∈ s.powersetCard m, ∏ i ∈ t, z i

/-- Unfolding identity for `elemSymm`. -/
theorem elemSymm_def {ι : Type*} (s : Finset ι) (m : ℕ) (z : ι → ℂ) :
    elemSymm s m z = ∑ t ∈ s.powersetCard m, ∏ i ∈ t, z i :=
  rfl

@[simp]
theorem elemSymm_zero {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    elemSymm s 0 z = 1 := by
  simp [elemSymm_def]

/-- When `s.card < m`, `s` has no `m`-element subsets, so `elemSymm s m z = 0`. -/
theorem elemSymm_eq_zero_of_lt {ι : Type*} (s : Finset ι) {m : ℕ} (hm : s.card < m)
    (z : ι → ℂ) :
    elemSymm s m z = 0 := by
  simp [elemSymm_def, Finset.powersetCard_eq_empty.mpr hm]

/-- Generating identity for elementary symmetric polynomials:
`∏ i ∈ s, (1 + u * z i) = ∑ m ∈ Finset.range (s.card + 1), elemSymm s m z * u ^ m`. -/
theorem prod_one_add_mul_eq_sum_elemSymm {ι : Type*} (s : Finset ι) (u : ℂ) (z : ι → ℂ) :
    ∏ i ∈ s, (1 + u * z i) =
      ∑ m ∈ Finset.range (s.card + 1), elemSymm s m z * u ^ m := by
  classical
  rw [Finset.prod_one_add, Finset.powerset_card_biUnion s, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [elemSymm_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2, mul_comm]
  · intro i _ j _ hij
    exact Finset.disjoint_powersetCard_of_ne hij s s

private lemma prod_one_add_mul_norm_le {ι : Type*} [Fintype ι] (hne : Nonempty ι)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ = 1) {w : ℂ} {r : ℝ} (hr : 0 ≤ r) (hw : ‖w‖ = r) :
    ‖∏ i : ι, (1 + w * z i)‖ ≤
      (1 + r) ^ (Fintype.card ι) *
        Real.exp (-(r * ((Fintype.card ι : ℝ) - ‖∑ i, z i‖) / (1 + r) ^ 2)) := by
  set n : ℕ := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  set R : ℝ := ‖∑ i, z i‖
  have h1r : (0 : ℝ) < 1 + r := by linarith
  have hsq : ∀ i : ι, ‖1 + w * z i‖ ^ 2 = 1 + r ^ 2 + 2 * (w * z i).re := by
    intro i
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    have hnorm : Complex.normSq (w * z i) = r ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, hw, hz i, mul_one]
    simp only [Complex.normSq_one, one_mul, Complex.conj_re, hnorm]
  have hsum_sq : ∑ i : ι, ‖1 + w * z i‖ ^ 2 ≤ (n : ℝ) * (1 + r ^ 2) + 2 * r * R := by
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
    have hre : (w * ∑ i : ι, z i).re ≤ r * R := by
      calc (w * ∑ i : ι, z i).re ≤ ‖w * ∑ i : ι, z i‖ := Complex.re_le_norm _
        _ = ‖w‖ * ‖∑ i : ι, z i‖ := norm_mul _ _
        _ = r * R := by rw [hw]
    linarith
  have hamgm :
      ∏ i : ι, (‖1 + w * z i‖ ^ 2) ^ ((1 : ℝ) / n) ≤
        ∑ i : ι, ((1 : ℝ) / n) * ‖1 + w * z i‖ ^ 2 :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : ι ↦ (1 : ℝ) / n)
      (fun i : ι ↦ ‖1 + w * z i‖ ^ 2) (fun _ _ ↦ by positivity)
      (by simp [n]) (fun _ _ ↦ by positivity)
  have harith :
      ∑ i : ι, ((1 : ℝ) / n) * ‖1 + w * z i‖ ^ 2 ≤ 1 + r ^ 2 + 2 * r * R / n := by
    rw [← Finset.mul_sum]
    calc ((1 : ℝ) / n) * ∑ i : ι, ‖1 + w * z i‖ ^ 2
        ≤ ((1 : ℝ) / n) * ((n : ℝ) * (1 + r ^ 2) + 2 * r * R) :=
          mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ = 1 + r ^ 2 + 2 * r * R / n := by field_simp
  set x : ℝ := 2 * r * ((n : ℝ) - R) / ((n : ℝ) * (1 + r) ^ 2)
  have hexp_step : 1 + r ^ 2 + 2 * r * R / n ≤ (1 + r) ^ 2 * Real.exp (-x) := by
    have hid : 1 + r ^ 2 + 2 * r * R / n = (1 + r) ^ 2 * (1 - x) := by
      dsimp only [x]
      field_simp
      ring
    rw [hid]
    have h1x : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    exact mul_le_mul_of_nonneg_left h1x (sq_nonneg _)
  have hpow_le :
      (∏ i : ι, (‖1 + w * z i‖ ^ 2) ^ ((1 : ℝ) / n)) ^ n ≤
        ((1 + r) ^ 2 * Real.exp (-x)) ^ n :=
    pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
      (hamgm.trans (harith.trans hexp_step)) n
  have hlhs :
      (∏ i : ι, (‖1 + w * z i‖ ^ 2) ^ ((1 : ℝ) / n)) ^ n = ‖∏ i : ι, (1 + w * z i)‖ ^ 2 := by
    rw [← Finset.prod_pow]
    have hterm : ∀ i : ι, ((‖1 + w * z i‖ ^ 2) ^ ((1 : ℝ) / n)) ^ n = ‖1 + w * z i‖ ^ 2 := by
      intro i
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _), one_div_mul_cancel hnR.ne',
        Real.rpow_one]
    simp_rw [hterm, Finset.prod_pow, norm_prod]
  have hrhs :
      ((1 + r) ^ 2 * Real.exp (-x)) ^ n =
        ((1 + r) ^ n * Real.exp (-(r * ((n : ℝ) - R) / (1 + r) ^ 2))) ^ 2 := by
    rw [mul_pow, pow_right_comm, ← Real.exp_nat_mul]
    have hexp_id :
        Real.exp ((n : ℝ) * -x) = (Real.exp (-(r * ((n : ℝ) - R) / (1 + r) ^ 2))) ^ 2 := by
      have harg : (n : ℝ) * -x = ((2 : ℕ) : ℝ) * -(r * ((n : ℝ) - R) / (1 + r) ^ 2) := by
        dsimp only [x]
        push_cast
        field_simp
      rw [harg, Real.exp_nat_mul]
    rw [hexp_id, ← mul_pow]
  rw [hlhs, hrhs] at hpow_le
  exact le_of_sq_le_sq hpow_le (by positivity)

private lemma inv_le_choose_mul_add_one {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    ((m : ℝ) / ((n - m : ℕ) : ℝ))⁻¹ ^ m * (1 + (m : ℝ) / ((n - m : ℕ) : ℝ)) ^ n ≤
      (Nat.choose n m : ℝ) * ((n : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hnm_pos : (0 : ℝ) < (n - m : ℕ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
  set r : ℝ := (m : ℝ) / ((n - m : ℕ) : ℝ)
  set p : ℝ := (m : ℝ) / (n : ℝ)
  have hp_pos : 0 < p := by positivity
  have h1p_eq : 1 - p = ((n - m : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [p]
    rw [hnm_cast]
    field_simp
  have h1p_pos : 0 < 1 - p := by rw [h1p_eq]; positivity
  set f : ℕ → ℝ := fun k ↦ (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦ by positivity
  have hstep : ∀ k, k < n →
      ((k + 1 : ℕ) : ℝ) * (1 - p) * f (k + 1) = ((n - k : ℕ) : ℝ) * p * f k := by
    intro k hk
    have hk_sub : n - (k + 1) + 1 = n - k := by omega
    have hch : (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    dsimp only [f]
    calc ((k + 1 : ℕ) : ℝ) * (1 - p) *
          ((Nat.choose n (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)))
        = ((Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
            (p ^ k * p) * ((1 - p) ^ (n - (k + 1)) * (1 - p)) := by ring
      _ = ((Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ)) *
            (p ^ k * p) * (1 - p) ^ (n - k) := by
          rw [hch, ← pow_succ (1 - p) (n - (k + 1)), hk_sub]
      _ = ((n - k : ℕ) : ℝ) * p * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by ring
  have hincr : ∀ k, k < m → f k ≤ f (k + 1) := by
    intro k hk
    have hkn : k < n := by omega
    have hcoeff : ((k + 1 : ℕ) : ℝ) * (1 - p) ≤ ((n - k : ℕ) : ℝ) * p := by
      rw [h1p_eq]
      dsimp only [p]
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
      have h2 : ((n - m : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hmul : ((k + 1 : ℕ) : ℝ) * ((n - m : ℕ) : ℝ) ≤ (m : ℝ) * ((n - k : ℕ) : ℝ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      calc ((k + 1 : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) / (n : ℝ))
          = (((k + 1 : ℕ) : ℝ) * ((n - m : ℕ) : ℝ)) / (n : ℝ) := by ring
        _ ≤ ((m : ℝ) * ((n - k : ℕ) : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hmul hn_pos.le
        _ = ((n - k : ℕ) : ℝ) * ((m : ℝ) / (n : ℝ)) := by ring
    have hpos_left : 0 < ((k + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hmul_le : ((k + 1 : ℕ) : ℝ) * (1 - p) * f k ≤
        ((k + 1 : ℕ) : ℝ) * (1 - p) * f (k + 1) := by
      calc ((k + 1 : ℕ) : ℝ) * (1 - p) * f k
          ≤ ((n - k : ℕ) : ℝ) * p * f k := mul_le_mul_of_nonneg_right hcoeff (hf_nonneg k)
        _ = ((k + 1 : ℕ) : ℝ) * (1 - p) * f (k + 1) := (hstep k hkn).symm
    exact le_of_mul_le_mul_left hmul_le hpos_left
  have hdecr : ∀ k, m ≤ k → k < n → f (k + 1) ≤ f k := by
    intro k hmk hkn
    have hcoeff : ((n - k : ℕ) : ℝ) * p ≤ ((k + 1 : ℕ) : ℝ) * (1 - p) := by
      rw [h1p_eq]
      dsimp only [p]
      have h1 : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have h2 : ((n - k : ℕ) : ℝ) ≤ ((n - m : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hmul : (m : ℝ) * ((n - k : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((n - m : ℕ) : ℝ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      calc ((n - k : ℕ) : ℝ) * ((m : ℝ) / (n : ℝ))
          = ((m : ℝ) * ((n - k : ℕ) : ℝ)) / (n : ℝ) := by ring
        _ ≤ (((k + 1 : ℕ) : ℝ) * ((n - m : ℕ) : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hmul hn_pos.le
        _ = ((k + 1 : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) / (n : ℝ)) := by ring
    have hpos_left : 0 < ((k + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hmul_le : ((k + 1 : ℕ) : ℝ) * (1 - p) * f (k + 1) ≤
        ((k + 1 : ℕ) : ℝ) * (1 - p) * f k := by
      calc ((k + 1 : ℕ) : ℝ) * (1 - p) * f (k + 1)
          = ((n - k : ℕ) : ℝ) * p * f k := hstep k hkn
        _ ≤ ((k + 1 : ℕ) : ℝ) * (1 - p) * f k := mul_le_mul_of_nonneg_right hcoeff (hf_nonneg k)
    exact le_of_mul_le_mul_left hmul_le hpos_left
  have hle_left : ∀ d k, k + d ≤ m → f k ≤ f (k + d) := by
    intro d
    induction d with
    | zero => intro k _; simp
    | succ d ih =>
      intro k hk
      exact (ih k (by omega)).trans (hincr (k + d) (by omega))
  have hle_right : ∀ d, m + d ≤ n → f (m + d) ≤ f m := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      exact (hdecr (m + d) (by omega) (by omega)).trans (ih (by omega))
  have hmode : ∀ k ∈ Finset.range (n + 1), f k ≤ f m := by
    intro k hk
    rw [Finset.mem_range] at hk
    rcases le_or_gt k m with hkm | hmk
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
      exact hle_left d k (by omega)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk.le
      exact hle_right d (by omega)
  have hsum_one : ∑ k ∈ Finset.range (n + 1), f k = 1 := by
    have h := add_pow p (1 - p) n
    simp only [add_sub_cancel, one_pow] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    ring
  have hone_le : 1 ≤ ((n : ℝ) + 1) * f m := by
    calc (1 : ℝ) = ∑ k ∈ Finset.range (n + 1), f k := hsum_one.symm
      _ ≤ ∑ _k ∈ Finset.range (n + 1), f m := Finset.sum_le_sum hmode
      _ = ((n : ℝ) + 1) * f m := by simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]
  have hpow_eq : r⁻¹ ^ m * (1 + r) ^ n = (p ^ m * (1 - p) ^ (n - m))⁻¹ := by
    have hnm_add : m + (n - m) = n := Nat.add_sub_cancel' (by omega)
    have hr1 : r⁻¹ * (1 + r) = p⁻¹ := by
      dsimp only [r, p]
      field_simp
      rw [hnm_cast]
      ring
    have hr2 : 1 + r = (1 - p)⁻¹ := by
      dsimp only [r]
      rw [h1p_eq]
      field_simp
      rw [hnm_cast]
      ring
    calc r⁻¹ ^ m * (1 + r) ^ n
        = r⁻¹ ^ m * (1 + r) ^ (m + (n - m)) := by rw [hnm_add]
      _ = (r⁻¹ * (1 + r)) ^ m * (1 + r) ^ (n - m) := by rw [pow_add, mul_pow]; ring
      _ = (p⁻¹) ^ m * ((1 - p)⁻¹) ^ (n - m) := by rw [hr1, hr2]
      _ = (p ^ m * (1 - p) ^ (n - m))⁻¹ := by
          have hinv : (p ^ m * (1 - p) ^ (n - m))⁻¹ = (p⁻¹) ^ m * ((1 - p)⁻¹) ^ (n - m) := by
            rw [mul_inv, inv_pow, inv_pow]
          exact hinv.symm
  have hpm_pos : 0 < p ^ m * (1 - p) ^ (n - m) := by positivity
  rw [hpow_eq, inv_le_iff_one_le_mul₀ hpm_pos]
  calc (1 : ℝ) ≤ ((n : ℝ) + 1) * f m := hone_le
    _ = (Nat.choose n m : ℝ) * ((n : ℝ) + 1) * (p ^ m * (1 - p) ^ (n - m)) := by
        dsimp only [f]
        ring

private lemma sum_inv_pow_mul_prod_one_add_eq {ι : Type*} [Fintype ι] (z : ι → ℂ)
    {m : ℕ} (hm : m ≤ Fintype.card ι) {r : ℝ} (hr_pos : 0 < r) :
    let n : ℕ := Fintype.card ι
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ))
    let w : Fin (n + 1) → ℂ := fun j ↦ (r : ℂ) * ω ^ (j : ℕ)
    ∑ j : Fin (n + 1), (w j)⁻¹ ^ m * ∏ i : ι, (1 + w j * z i) =
      ((n + 1 : ℕ) : ℂ) * elemSymm Finset.univ m z := by
  intro n ω w
  have hω_prim : IsPrimitiveRoot ω (n + 1) :=
    Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hw_ne : ∀ j : Fin (n + 1), w j ≠ 0 := fun j ↦
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (pow_ne_zero _ hω_ne)
  have hprod : ∀ j : Fin (n + 1),
      ∏ i : ι, (1 + w j * z i) =
        ∑ k ∈ Finset.range (n + 1), elemSymm Finset.univ k z * (w j) ^ k := by
    intro j
    simpa [n] using prod_one_add_mul_eq_sum_elemSymm Finset.univ (w j) z
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (∑ j : Fin (n + 1), (w j)⁻¹ ^ m * (elemSymm Finset.univ k z * (w j) ^ k)) =
        if k = m then ((n + 1 : ℕ) : ℂ) * elemSymm Finset.univ m z else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hreord : ∀ j : Fin (n + 1),
        (w j)⁻¹ ^ m * (elemSymm Finset.univ k z * (w j) ^ k) =
          elemSymm Finset.univ k z * ((w j)⁻¹ ^ m * (w j) ^ k) := fun j ↦ by ring
    simp_rw [hreord, ← Finset.mul_sum]
    split_ifs with hkm
    · subst hkm
      have hone : ∀ j : Fin (n + 1), (w j)⁻¹ ^ k * (w j) ^ k = 1 := fun j ↦ by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero k (hw_ne j))]
      simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      rw [mul_comm]
    · have hsplit : ∀ j : Fin (n + 1),
          (w j)⁻¹ ^ m * (w j) ^ k =
            ((r : ℂ)⁻¹ ^ m * (r : ℂ) ^ k) * (ω⁻¹ ^ m * ω ^ k) ^ (j : ℕ) := by
        intro j
        dsimp only [w]
        rw [mul_inv, mul_pow, mul_pow]
        simp only [← inv_pow, pow_right_comm]
        ring
      simp_rw [hsplit, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
      set ζ : ℂ := ω⁻¹ ^ m * ω ^ k
      have hζ_ne : ζ ≠ 1 := by
        intro hζ
        have hpow_eq : ω ^ k = ω ^ m := by
          calc ω ^ k = ω ^ m * ζ := by
                dsimp only [ζ]
                rw [inv_pow]
                field_simp
            _ = ω ^ m := by rw [hζ, mul_one]
        exact hkm (hω_prim.pow_inj hk (by omega) hpow_eq)
      rw [geom_sum_eq hζ_ne (n + 1)]
      have hζ_pow : ζ ^ (n + 1) = 1 := by
        dsimp only [ζ]
        rw [mul_pow, inv_pow, inv_pow, ← pow_mul, mul_comm m (n + 1), pow_mul,
          hω_prim.pow_eq_one, one_pow, inv_one, one_mul, ← pow_mul, mul_comm k (n + 1), pow_mul,
          hω_prim.pow_eq_one, one_pow]
      rw [hζ_pow, sub_self, zero_div, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hm_mem
  · rfl
  · exact False.elim (hm_mem (Finset.mem_range.mpr (by omega)))

/-- Normalized upper bound on the `m`-th elementary symmetric polynomial of unit-modulus complex
numbers: for `‖z i‖ = 1` and `1 ≤ m ≤ n - 1` where `n = Fintype.card ι`,
`‖elemSymm Finset.univ m z‖ / Nat.choose n m ≤
(n + 1) * exp (- (m * (n - m) / n ^ 2) * (n - ‖∑ i, z i‖))`. -/
theorem norm_elemSymm_div_choose_le {ι : Type*} [Fintype ι] {z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card ι - 1) :
    ‖elemSymm Finset.univ m z‖ / (Nat.choose (Fintype.card ι) m : ℝ) ≤
      ((Fintype.card ι : ℝ) + 1) *
        Real.exp (-((m : ℝ) * ((Fintype.card ι - m : ℕ) : ℝ) / (Fintype.card ι : ℝ) ^ 2) *
          ((Fintype.card ι : ℝ) - ‖∑ i, z i‖)) := by
  set n : ℕ := Fintype.card ι
  have hn2 : 2 ≤ n := by omega
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hnm_pos : (0 : ℝ) < (n - m : ℕ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
  set r : ℝ := (m : ℝ) / ((n - m : ℕ) : ℝ)
  have hr_pos : 0 < r := by positivity
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ)) =
        ((2 * Real.pi / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [show ω = Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ)) from rfl, harg]
    exact Complex.norm_exp_ofReal_mul_I _
  set w : Fin (n + 1) → ℂ := fun j ↦ (r : ℂ) * ω ^ (j : ℕ)
  have hw_norm : ∀ j : Fin (n + 1), ‖w j‖ = r := fun j ↦ by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_pow, hω_norm,
      one_pow, mul_one]
  have hcauchy :
      ∑ j : Fin (n + 1), (w j)⁻¹ ^ m * ∏ i : ι, (1 + w j * z i) =
        ((n + 1 : ℕ) : ℂ) * elemSymm Finset.univ m z :=
    sum_inv_pow_mul_prod_one_add_eq z (by omega) hr_pos
  have hnorm_sum :
      ((n : ℝ) + 1) * ‖elemSymm Finset.univ m z‖ ≤
        ((n : ℝ) + 1) *
          (r⁻¹ ^ m * ((1 + r) ^ n *
            Real.exp (-(r * ((n : ℝ) - ‖∑ i, z i‖) / (1 + r) ^ 2)))) := by
    have hlhs : ‖((n + 1 : ℕ) : ℂ) * elemSymm Finset.univ m z‖ =
        ((n : ℝ) + 1) * ‖elemSymm Finset.univ m z‖ := by
      rw [norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    rw [← hlhs, ← hcauchy]
    calc ‖∑ j : Fin (n + 1), (w j)⁻¹ ^ m * ∏ i : ι, (1 + w j * z i)‖
        ≤ ∑ j : Fin (n + 1), ‖(w j)⁻¹ ^ m * ∏ i : ι, (1 + w j * z i)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (n + 1),
            r⁻¹ ^ m * ((1 + r) ^ n *
              Real.exp (-(r * ((n : ℝ) - ‖∑ i, z i‖) / (1 + r) ^ 2))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_pow, norm_inv, hw_norm j]
          exact mul_le_mul_of_nonneg_left
            (prod_one_add_mul_norm_le hne hz hr_pos.le (hw_norm j)) (by positivity)
      _ = ((n : ℝ) + 1) *
            (r⁻¹ ^ m * ((1 + r) ^ n *
              Real.exp (-(r * ((n : ℝ) - ‖∑ i, z i‖) / (1 + r) ^ 2)))) := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]
  have hnorm_elem :
      ‖elemSymm Finset.univ m z‖ ≤
        r⁻¹ ^ m * (1 + r) ^ n *
          Real.exp (-(r * ((n : ℝ) - ‖∑ i, z i‖) / (1 + r) ^ 2)) := by
    have h1 := le_of_mul_le_mul_left hnorm_sum (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    simpa [mul_assoc] using h1
  have hexp_eq :
      r * ((n : ℝ) - ‖∑ i, z i‖) / (1 + r) ^ 2 =
        (m : ℝ) * ((n - m : ℕ) : ℝ) / (n : ℝ) ^ 2 * ((n : ℝ) - ‖∑ i, z i‖) := by
    dsimp only [r]
    field_simp
    rw [hnm_cast]
    ring
  have hchoose_pos : (0 : ℝ) < Nat.choose n m := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_le_iff₀ hchoose_pos]
  calc ‖elemSymm Finset.univ m z‖
      ≤ r⁻¹ ^ m * (1 + r) ^ n *
          Real.exp (-(r * ((n : ℝ) - ‖∑ i, z i‖) / (1 + r) ^ 2)) := hnorm_elem
    _ ≤ ((Nat.choose n m : ℝ) * ((n : ℝ) + 1)) *
          Real.exp (-(r * ((n : ℝ) - ‖∑ i, z i‖) / (1 + r) ^ 2)) := by
        exact mul_le_mul_of_nonneg_right (inv_le_choose_mul_add_one hm1 hmn) (Real.exp_pos _).le
    _ = ((n : ℝ) + 1) *
          Real.exp (-((m : ℝ) * ((n - m : ℕ) : ℝ) / (n : ℝ) ^ 2) *
            ((n : ℝ) - ‖∑ i, z i‖)) * (Nat.choose n m : ℝ) := by
        rw [hexp_eq, neg_mul]
        ring

/-- Unnormalized upper bound on the `m`-th elementary symmetric polynomial of unit-modulus
complex numbers: for `‖z i‖ = 1` and `1 ≤ m ≤ n - 1` where `n = Fintype.card ι`,
`‖elemSymm Finset.univ m z‖ ≤
Nat.choose n m * (n + 1) * exp (- (m * (n - m) / n ^ 2) * (n - ‖∑ i, z i‖))`. -/
theorem norm_elemSymm_le {ι : Type*} [Fintype ι] {z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card ι - 1) :
    ‖elemSymm Finset.univ m z‖ ≤
      (Nat.choose (Fintype.card ι) m : ℝ) * ((Fintype.card ι : ℝ) + 1) *
        Real.exp (-((m : ℝ) * ((Fintype.card ι - m : ℕ) : ℝ) / (Fintype.card ι : ℝ) ^ 2) *
          ((Fintype.card ι : ℝ) - ‖∑ i, z i‖)) := by
  have hchoose_pos : (0 : ℝ) < Nat.choose (Fintype.card ι) m :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hdiv := (div_le_iff₀ hchoose_pos).mp (norm_elemSymm_div_choose_le hz hm1 hmn)
  calc ‖elemSymm Finset.univ m z‖
      ≤ ((Fintype.card ι : ℝ) + 1) *
          Real.exp (-((m : ℝ) * ((Fintype.card ι - m : ℕ) : ℝ) / (Fintype.card ι : ℝ) ^ 2) *
            ((Fintype.card ι : ℝ) - ‖∑ i, z i‖)) *
          (Nat.choose (Fintype.card ι) m : ℝ) := hdiv
    _ = (Nat.choose (Fintype.card ι) m : ℝ) * ((Fintype.card ι : ℝ) + 1) *
          Real.exp (-((m : ℝ) * ((Fintype.card ι - m : ℕ) : ℝ) / (Fintype.card ι : ℝ) ^ 2) *
            ((Fintype.card ι : ℝ) - ‖∑ i, z i‖)) := by ring

end Papers.arxiv_2610_39434
