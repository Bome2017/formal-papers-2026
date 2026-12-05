module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijia Fang, Hao Huang, "Average pairwise
   Hamming distance of a subset in a hypercube", arXiv:2610.40486,
   https://arxiv.org/abs/2610.40486v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cosine Product Inequality and Equality Characterization

This module formalizes the trigonometric product estimate used in `arXiv:2610.40486v1` to
control the level-1 Fourier weight of density-$1 / 8$ subsets of the Boolean hypercube:
for $\theta_i \in [0, \pi / 2]$ with $\sum_i \theta_i^2 = 3 \pi^2 / 4$, we have
$$12 \prod_i \cos \theta_i \le 1 + \prod_i \cos(2 \theta_i),$$
with equality if and only if exactly three $\theta_i$ equal $\pi / 2$ and all others equal $0$.

## Main declarations

- `Papers.arxiv_2610_40486.cosine_product_le`: the cosine product inequality under the
  quadratic constraint $\sum_i \theta_i^2 = 3 \pi^2 / 4$.
- `Papers.arxiv_2610_40486.cosine_product_eq_iff`: exact characterization of the equality
  case.

## Source correspondence

- `main.tex` (`arXiv:2610.40486v1`):
  - Section 2 (`main.tex:113-137`, ): `cosine_product_le`,
    `cosine_product_eq_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_40486

private lemma cos_le_exp_neg_sq_div_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) :
    Real.cos u ≤ Real.exp (-(u ^ 2 / 2)) := by
  rcases eq_or_lt_of_le hu1 with rfl | hu_lt
  · rw [Real.cos_pi_div_two]
    exact (Real.exp_pos _).le
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  let f : ℝ → ℝ := fun t ↦ Real.log (Real.cos t) + t ^ 2 / 2
  have hcos_pos : ∀ t ∈ Set.Icc 0 u, 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_lt hu_lt⟩
  have hf_cont : ContinuousOn f (Set.Icc 0 u) :=
    (ContinuousOn.log Real.continuous_cos.continuousOn fun t ht ↦ (hcos_pos t ht).ne').add
      ((continuous_pow 2).div_const 2).continuousOn
  have hf_deriv : ∀ t ∈ interior (Set.Icc 0 u),
      HasDerivAt f (-Real.sin t / Real.cos t + t) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have ht_mem : t ∈ Set.Icc 0 u := ⟨ht.1.le, ht.2.le⟩
    have h1 : HasDerivAt (fun x ↦ Real.log (Real.cos x)) (-Real.sin t / Real.cos t) t :=
      (Real.hasDerivAt_cos t).log (hcos_pos t ht_mem).ne'
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    exact h1.add h2
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc 0 u)) := fun t ht ↦
    (hf_deriv t ht).differentiableAt.differentiableWithinAt
  have hf_nonpos : ∀ t ∈ interior (Set.Icc 0 u), deriv f t ≤ 0 := fun t ht ↦ by
    rw [(hf_deriv t ht).deriv]
    rw [interior_Icc] at ht
    have htan : t ≤ Real.tan t := Real.le_tan ht.1.le (ht.2.trans hu_lt)
    rw [Real.tan_eq_sin_div_cos] at htan
    rw [neg_div]
    linarith
  have hanti : AntitoneOn f (Set.Icc 0 u) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 u) hf_cont hf_diff hf_nonpos
  have hle : f u ≤ f 0 := hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hlog : Real.log (Real.cos u) ≤ -(u ^ 2 / 2) := by
    simp only [f, Real.cos_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero] at hle
    linarith
  calc
    Real.cos u = Real.exp (Real.log (Real.cos u)) :=
      (Real.exp_log (hcos_pos u ⟨hu0, le_rfl⟩)).symm
    _ ≤ Real.exp (-(u ^ 2 / 2)) := Real.exp_le_exp.mpr hlog

private lemma cos_nonneg_of_mem_Icc_half_pi {x : ℝ} (hx : x ∈ Set.Icc 0 (Real.pi / 2)) :
    0 ≤ Real.cos x :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩

private lemma cos_pos_of_mem_Ico_half_pi {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < Real.pi / 2) :
    0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx1⟩

private lemma cos_two_mul_eq_one_iff {x : ℝ} (hx : x ∈ Set.Icc 0 (Real.pi / 2)) :
    Real.cos (2 * x) = 1 ↔ x = 0 := by
  have h1 : -(2 * Real.pi) < 2 * x := by linarith [Real.pi_pos, hx.1]
  have h2 : 2 * x < 2 * Real.pi := by linarith [Real.pi_pos, hx.2]
  rw [Real.cos_eq_one_iff_of_lt_of_lt h1 h2]
  constructor
  · intro h; linarith
  · intro h; simp [h]

private lemma cos_two_mul_eq_neg_one_iff {x : ℝ} (hx : x ∈ Set.Icc 0 (Real.pi / 2)) :
    Real.cos (2 * x) = -1 ↔ x = Real.pi / 2 := by
  rw [Real.cos_two_mul]
  constructor
  · intro h
    have hcos0 : Real.cos x = 0 := by nlinarith
    by_contra hne
    have hlt : x < Real.pi / 2 := lt_of_le_of_ne hx.2 hne
    exact (cos_pos_of_mem_Ico_half_pi hx.1 hlt).ne' hcos0
  · intro h
    rw [h, Real.cos_pi_div_two]
    ring

private lemma abs_cos_two_mul_eq_one_iff {x : ℝ} (hx : x ∈ Set.Icc 0 (Real.pi / 2)) :
    |Real.cos (2 * x)| = 1 ↔ x = 0 ∨ x = Real.pi / 2 := by
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1), cos_two_mul_eq_one_iff hx,
    cos_two_mul_eq_neg_one_iff hx]

private lemma prod_eq_one_imp {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) (hprod : ∏ i ∈ s, f i = 1) :
    ∀ i ∈ s, f i = 1 := by
  classical
  intro j hj
  by_contra hne
  have hlt : f j < 1 := lt_of_le_of_ne (hf1 j hj) hne
  have hrest_nonneg : 0 ≤ ∏ i ∈ s.erase j, f i :=
    Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_of_mem_erase hi)
  have hrest_le : ∏ i ∈ s.erase j, f i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi ↦ hf0 i (Finset.mem_of_mem_erase hi))
      (fun i hi ↦ hf1 i (Finset.mem_of_mem_erase hi))
  have hsplit : ∏ i ∈ s, f i = f j * ∏ i ∈ s.erase j, f i :=
    (Finset.mul_prod_erase s f hj).symm
  have hprod_lt : ∏ i ∈ s, f i < 1 := by
    rw [hsplit]
    have hmul : f j * ∏ i ∈ s.erase j, f i ≤ f j * 1 :=
      mul_le_mul_of_nonneg_left hrest_le (hf0 j hj)
    linarith
  linarith

private lemma twenty_four_lt_exp_three_pi_sq_div_eight :
    (24 : ℝ) < Real.exp (3 * Real.pi ^ 2 / 8) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have harg : (3.6 : ℝ) ≤ 3 * Real.pi ^ 2 / 8 := by nlinarith
  have hsum : (24 : ℝ) < ∑ i ∈ Finset.range 5, (3.6 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact hsum.trans_le
    ((Real.sum_le_exp_of_nonneg (by norm_num) 5).trans (Real.exp_le_exp.mpr harg))

private lemma two_lt_exp_pi_sq : (2 : ℝ) < Real.exp (Real.pi ^ 2) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h1 : (2 : ℝ) < Real.pi ^ 2 + 1 := by nlinarith
  exact h1.trans_le (Real.add_one_le_exp (Real.pi ^ 2))

private lemma neg_one_le_prod_cos_two_mul {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    -1 ≤ ∏ i, Real.cos (2 * θ i) := by
  have habs : |∏ i, Real.cos (2 * θ i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ Real.abs_cos_le_one _)
  exact (abs_le.mp habs).1

private lemma prod_cos_lt_of_pos_of_neg_half_le {ι : Type*} [Fintype ι] (θ : ι → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Icc 0 (Real.pi / 2))
    (hsum : ∑ i, (θ i) ^ 2 = 3 * Real.pi ^ 2 / 4)
    (hprod2 : -(1 / 2 : ℝ) ≤ ∏ i, Real.cos (2 * θ i)) :
    12 * ∏ i, Real.cos (θ i) < 1 + ∏ i, Real.cos (2 * θ i) := by
  have hprod_le : ∏ i, Real.cos (θ i) ≤ ∏ i, Real.exp (-((θ i) ^ 2 / 2)) :=
    Finset.prod_le_prod₀ (fun i _ ↦ cos_nonneg_of_mem_Icc_half_pi (hθ i))
      (fun i _ ↦ cos_le_exp_neg_sq_div_two (hθ i).1 (hθ i).2)
  have hexp_eq : ∏ i, Real.exp (-((θ i) ^ 2 / 2)) = Real.exp (-(3 * Real.pi ^ 2 / 8)) := by
    rw [← Real.exp_sum]
    congr 1
    have hsum_neg : ∑ i, -((θ i) ^ 2 / 2) = -(∑ i, (θ i) ^ 2) / 2 := by
      simp_rw [Finset.sum_neg_distrib, ← Finset.sum_div]
      ring
    rw [hsum_neg, hsum]
    ring
  have hexp_lt : 12 * Real.exp (-(3 * Real.pi ^ 2 / 8)) < 1 / 2 := by
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp (3 * Real.pi ^ 2 / 8) := Real.exp_pos _
    have h24 : (24 : ℝ) < Real.exp (3 * Real.pi ^ 2 / 8) :=
      twenty_four_lt_exp_three_pi_sq_div_eight
    have hinv : (Real.exp (3 * Real.pi ^ 2 / 8))⁻¹ < 1 / 24 := by
      rw [one_div]
      exact (inv_lt_inv₀ hexp_pos (by norm_num)).mpr h24
    linarith
  have hlt_half : 12 * ∏ i, Real.cos (θ i) < 1 / 2 := by
    calc
      12 * ∏ i, Real.cos (θ i) ≤ 12 * ∏ i, Real.exp (-((θ i) ^ 2 / 2)) := by linarith
      _ = 12 * Real.exp (-(3 * Real.pi ^ 2 / 8)) := by rw [hexp_eq]
      _ < 1 / 2 := hexp_lt
  linarith

private lemma three_am_gm_ineq {c₁ c₂ c₃ : ℝ}
    (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1)
    (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    (hc₃0 : 0 < c₃) (hc₃1 : c₃ < 1)
    (hq_lb : (1 / 2 : ℝ) < c₁ * c₂ * c₃) :
    18 * ((1 - c₁) * (1 - c₂) * (1 - c₃)) < (1 - c₁ * c₂ * c₃) ^ 2 := by
  let q : ℝ := (c₁ * c₂ * c₃) ^ (1 / 3 : ℝ)
  have hprod_pos : 0 < c₁ * c₂ * c₃ := by positivity
  have hq_nonneg : 0 ≤ q := Real.rpow_nonneg hprod_pos.le _
  have hq_cube : q ^ 3 = c₁ * c₂ * c₃ := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le]
    norm_num
  have hq_gt : (3 / 4 : ℝ) < q := by
    have h1 : (27 / 64 : ℝ) < q ^ 3 := by linarith
    have hfac : q ^ 3 - (3 / 4 : ℝ) ^ 3 = (q - 3 / 4) * (q ^ 2 + 3 / 4 * q + 9 / 16) := by
      ring
    have hpos_fac : 0 < q ^ 2 + 3 / 4 * q + 9 / 16 := by nlinarith
    have hdiff : 0 < (q - 3 / 4) * (q ^ 2 + 3 / 4 * q + 9 / 16) := by
      rw [← hfac]
      linarith
    nlinarith
  have hq_lt : q < 1 := by
    have h12 : c₁ * c₂ < 1 := by nlinarith
    have hprod_lt : c₁ * c₂ * c₃ < 1 := by nlinarith
    have hfac : 1 - q ^ 3 = (1 - q) * (1 + q + q ^ 2) := by ring
    have hpos_fac : 0 < 1 + q + q ^ 2 := by nlinarith
    have hdiff : 0 < (1 - q) * (1 + q + q ^ 2) := by
      rw [← hfac]
      linarith
    nlinarith
  have hw : (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1 := by norm_num
  have hgm1 : q ≤ (c₁ + c₂ + c₃) / 3 := by
    have hle := Real.geom_mean_le_arith_mean3_weighted
      (by norm_num) (by norm_num) (by norm_num)
      hc₁0.le hc₂0.le hc₃0.le hw
    have hmul : q = c₁ ^ (1 / 3 : ℝ) * c₂ ^ (1 / 3 : ℝ) * c₃ ^ (1 / 3 : ℝ) := by
      dsimp [q]
      rw [Real.mul_rpow (mul_nonneg hc₁0.le hc₂0.le) hc₃0.le, Real.mul_rpow hc₁0.le hc₂0.le]
    linarith
  have hgm2 : ((1 - c₁) * (1 - c₂) * (1 - c₃)) ^ (1 / 3 : ℝ) ≤ 1 - q := by
    have hle := Real.geom_mean_le_arith_mean3_weighted
      (by norm_num) (by norm_num) (by norm_num)
      (sub_pos.mpr hc₁1).le (sub_pos.mpr hc₂1).le (sub_pos.mpr hc₃1).le hw
    have hmul : ((1 - c₁) * (1 - c₂) * (1 - c₃)) ^ (1 / 3 : ℝ) =
        (1 - c₁) ^ (1 / 3 : ℝ) * (1 - c₂) ^ (1 / 3 : ℝ) * (1 - c₃) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (mul_nonneg (sub_pos.mpr hc₁1).le (sub_pos.mpr hc₂1).le)
          (sub_pos.mpr hc₃1).le,
        Real.mul_rpow (sub_pos.mpr hc₁1).le (sub_pos.mpr hc₂1).le]
    linarith
  have hcube_le : (1 - c₁) * (1 - c₂) * (1 - c₃) ≤ (1 - q) ^ 3 := by
    have hnonneg : 0 ≤ ((1 - c₁) * (1 - c₂) * (1 - c₃)) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    have hpow := pow_le_pow_left₀ hnonneg hgm2 3
    have hLHS : (((1 - c₁) * (1 - c₂) * (1 - c₃)) ^ (1 / 3 : ℝ)) ^ 3 =
        (1 - c₁) * (1 - c₂) * (1 - c₃) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hlin : 18 * (1 - q) < (1 + q + q ^ 2) ^ 2 := by
    have h1 : 18 * (1 - q) < 9 / 2 := by linarith
    have h2 : (9 / 4 : ℝ) < 1 + q + q ^ 2 := by nlinarith
    nlinarith
  have hstrict : 18 * (1 - q) ^ 3 < (1 - q) ^ 2 * (1 + q + q ^ 2) ^ 2 := by
    have hsq_pos : 0 < (1 - q) ^ 2 := sq_pos_of_pos h1mq_pos
    nlinarith
  have hRHS_eq : (1 - c₁ * c₂ * c₃) ^ 2 = (1 - q) ^ 2 * (1 + q + q ^ 2) ^ 2 := by
    rw [← hq_cube]
    ring
  linarith

private lemma cosine_product_strict_of_pos {ι : Type*} [Fintype ι] (θ : ι → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Icc 0 (Real.pi / 2))
    (hsum : ∑ i, (θ i) ^ 2 = 3 * Real.pi ^ 2 / 4)
    (hpos : 0 < ∏ i, Real.cos (θ i)) :
    12 * ∏ i, Real.cos (θ i) < 1 + ∏ i, Real.cos (2 * θ i) := by
  classical
  by_cases hprod2 : -(1 / 2 : ℝ) ≤ ∏ i, Real.cos (2 * θ i)
  · exact prod_cos_lt_of_pos_of_neg_half_le θ hθ hsum hprod2
  have hprod2_lt : ∏ i, Real.cos (2 * θ i) < -(1 / 2 : ℝ) := lt_of_not_ge hprod2
  have hθ_lt : ∀ i, θ i < Real.pi / 2 := fun i ↦ by
    by_contra hge
    have heq : θ i = Real.pi / 2 := le_antisymm (hθ i).2 (le_of_not_gt hge)
    have hzero : ∏ j, Real.cos (θ j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [heq, Real.cos_pi_div_two])
    linarith
  have hcos_pos : ∀ i, 0 < Real.cos (θ i) := fun i ↦
    cos_pos_of_mem_Ico_half_pi (hθ i).1 (hθ_lt i)
  have hcos2_ne : ∀ i, Real.cos (2 * θ i) ≠ 0 := fun i hi ↦ by
    have hzero : ∏ j, Real.cos (2 * θ j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    linarith
  have hθ_ne_quarter : ∀ i, θ i ≠ Real.pi / 4 := fun i hi ↦ by
    apply hcos2_ne i
    have h2 : 2 * θ i = Real.pi / 2 := by linarith
    rw [h2, Real.cos_pi_div_two]
  let S : Finset ι := Finset.univ.filter (fun i ↦ Real.pi / 4 < θ i)
  have hcos2_neg_on_S : ∀ i ∈ S, Real.cos (2 * θ i) < 0 := fun i hi ↦ by
    have hiS : Real.pi / 4 < θ i := (Finset.mem_filter.mp hi).2
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
      (by linarith [Real.pi_pos, hθ_lt i])
  have hcos2_gt_neg_one_on_S : ∀ i ∈ S, -1 < Real.cos (2 * θ i) := fun i _ ↦
    lt_of_le_of_ne (Real.neg_one_le_cos _) fun h ↦
      (hθ_lt i).ne ((cos_two_mul_eq_neg_one_iff (hθ i)).mp h.symm)
  have hcos2_pos_compl : ∀ i ∈ Sᶜ, 0 < Real.cos (2 * θ i) := fun i hi ↦ by
    have hnot : ¬ Real.pi / 4 < θ i := by
      intro hlt
      exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    have hlt : θ i < Real.pi / 4 := lt_of_le_of_ne (le_of_not_gt hnot) (hθ_ne_quarter i)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, (hθ i).1], by linarith⟩
  have hS_odd : Odd S.card := by
    rw [← Nat.not_even_iff_odd]
    intro heven
    have hsplit : ∏ i, Real.cos (2 * θ i) =
        (∏ i ∈ S, Real.cos (2 * θ i)) * ∏ i ∈ Sᶜ, Real.cos (2 * θ i) :=
      (Finset.prod_mul_prod_compl S fun i ↦ Real.cos (2 * θ i)).symm
    have hS_eq : ∏ i ∈ S, Real.cos (2 * θ i) =
        (-1) ^ S.card * ∏ i ∈ S, (-Real.cos (2 * θ i)) := by
      calc
        ∏ i ∈ S, Real.cos (2 * θ i) = ∏ i ∈ S, -(-Real.cos (2 * θ i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ by ring
        _ = (-1) ^ S.card * ∏ i ∈ S, (-Real.cos (2 * θ i)) :=
          Finset.prod_neg fun i ↦ -Real.cos (2 * θ i)
    have hS_pos : 0 < ∏ i ∈ S, Real.cos (2 * θ i) := by
      rw [hS_eq, heven.neg_one_pow, one_mul]
      exact Finset.prod_pos fun i hi ↦ neg_pos.mpr (hcos2_neg_on_S i hi)
    have hc_pos : 0 < ∏ i ∈ Sᶜ, Real.cos (2 * θ i) :=
      Finset.prod_pos fun i hi ↦ hcos2_pos_compl i hi
    have hpos2 : 0 < ∏ i, Real.cos (2 * θ i) := by
      rw [hsplit]
      exact mul_pos hS_pos hc_pos
    linarith
  have hS_ne_one : S.card ≠ 1 := by
    intro hcard1
    rcases Finset.card_eq_one.mp hcard1 with ⟨i₀, hi₀⟩
    have hsum_split : (∑ i ∈ S, (θ i) ^ 2) + ∑ i ∈ Sᶜ, (θ i) ^ 2 = ∑ i, (θ i) ^ 2 :=
      Finset.sum_add_sum_compl S fun i ↦ (θ i) ^ 2
    have hS_sq : ∑ i ∈ S, (θ i) ^ 2 = (θ i₀) ^ 2 := by rw [hi₀, Finset.sum_singleton]
    have hi₀_sq : (θ i₀) ^ 2 ≤ Real.pi ^ 2 / 4 := by
      have h0 : 0 ≤ θ i₀ := (hθ i₀).1
      have h1 : θ i₀ ≤ Real.pi / 2 := (hθ i₀).2
      nlinarith
    have hcompl_sum : Real.pi ^ 2 / 2 ≤ ∑ i ∈ Sᶜ, (θ i) ^ 2 := by linarith
    have hcompl_prod : ∏ i ∈ Sᶜ, Real.cos (2 * θ i) ≤ Real.exp (-(Real.pi ^ 2)) := by
      have hle_exp : ∏ i ∈ Sᶜ, Real.cos (2 * θ i) ≤ ∏ i ∈ Sᶜ, Real.exp (-(2 * (θ i) ^ 2)) := by
        refine Finset.prod_le_prod₀ (fun i hi ↦ (hcos2_pos_compl i hi).le) fun i hi ↦ ?_
        have hnot : ¬ Real.pi / 4 < θ i := fun hlt ↦
          (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        have hle_exp' := cos_le_exp_neg_sq_div_two (u := 2 * θ i)
          (by linarith [(hθ i).1]) (by linarith [le_of_not_gt hnot])
        have harg_eq : -((2 * θ i) ^ 2 / 2) = -(2 * (θ i) ^ 2) := by ring
        rwa [harg_eq] at hle_exp'
      have hexp_compl :
          ∏ i ∈ Sᶜ, Real.exp (-(2 * (θ i) ^ 2)) = Real.exp (-2 * ∑ i ∈ Sᶜ, (θ i) ^ 2) := by
        rw [← Real.exp_sum]
        congr 1
        simp_rw [← neg_mul, ← Finset.mul_sum]
      rw [hexp_compl] at hle_exp
      exact hle_exp.trans (Real.exp_le_exp.mpr (by linarith))
    have hsplit_prod : ∏ i, Real.cos (2 * θ i) =
        Real.cos (2 * θ i₀) * ∏ i ∈ Sᶜ, Real.cos (2 * θ i) := by
      rw [← Finset.prod_mul_prod_compl S fun i ↦ Real.cos (2 * θ i), hi₀, Finset.prod_singleton]
    have hc_nonneg : 0 ≤ ∏ i ∈ Sᶜ, Real.cos (2 * θ i) :=
      Finset.prod_nonneg fun i hi ↦ (hcos2_pos_compl i hi).le
    have hlower : -Real.exp (-(Real.pi ^ 2)) ≤ ∏ i, Real.cos (2 * θ i) := by
      have hm : -1 * ∏ i ∈ Sᶜ, Real.cos (2 * θ i) ≤
          Real.cos (2 * θ i₀) * ∏ i ∈ Sᶜ, Real.cos (2 * θ i) :=
        mul_le_mul_of_nonneg_right (Real.neg_one_le_cos _) hc_nonneg
      rw [hsplit_prod]
      linarith
    have hexp_inv : Real.exp (-(Real.pi ^ 2)) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr two_lt_exp_pi_sq
    linarith
  have hS_ge_three : 3 ≤ S.card := by
    rcases hS_odd with ⟨k, hk⟩
    omega
  rcases Finset.exists_subset_card_eq hS_ge_three with ⟨T, hTS, hTcard⟩
  rcases Finset.card_eq_three.mp hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  let P : ℝ := ∏ i ∈ ({a, b, c} : Finset ι), Real.cos (2 * θ i)
  let Q : ℝ := ∏ i ∈ ({a, b, c} : Finset ι)ᶜ, Real.cos (2 * θ i)
  let c₁ : ℝ := -Real.cos (2 * θ a)
  let c₂ : ℝ := -Real.cos (2 * θ b)
  let c₃ : ℝ := -Real.cos (2 * θ c)
  have haS : a ∈ S := hTS (by simp)
  have hbS : b ∈ S := hTS (by simp)
  have hcS : c ∈ S := hTS (by simp)
  have hc₁0 : 0 < c₁ := neg_pos.mpr (hcos2_neg_on_S a haS)
  have hc₁1 : c₁ < 1 := by dsimp [c₁]; linarith [hcos2_gt_neg_one_on_S a haS]
  have hc₂0 : 0 < c₂ := neg_pos.mpr (hcos2_neg_on_S b hbS)
  have hc₂1 : c₂ < 1 := by dsimp [c₂]; linarith [hcos2_gt_neg_one_on_S b hbS]
  have hc₃0 : 0 < c₃ := neg_pos.mpr (hcos2_neg_on_S c hcS)
  have hc₃1 : c₃ < 1 := by dsimp [c₃]; linarith [hcos2_gt_neg_one_on_S c hcS]
  have hP_eq : P = -(c₁ * c₂ * c₃) := by
    dsimp [P, c₁, c₂, c₃]
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
      Finset.prod_singleton]
    ring
  have hP_neg : P < 0 := by rw [hP_eq]; exact neg_lt_zero.mpr (by positivity)
  have hPQ : P * Q = ∏ i, Real.cos (2 * θ i) :=
    Finset.prod_mul_prod_compl ({a, b, c} : Finset ι) fun i ↦ Real.cos (2 * θ i)
  have hQ_pos : 0 < Q := by nlinarith
  have hQ_le : Q ≤ 1 := by
    have habs : |Q| ≤ 1 := by
      dsimp [Q]
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ Real.abs_cos_le_one _)
    exact (abs_le.mp habs).2
  have hP_le_PQ : P ≤ P * Q := by nlinarith
  have hprod_cos_le_T :
      ∏ i, Real.cos (θ i) ≤ ∏ i ∈ ({a, b, c} : Finset ι), Real.cos (θ i) := by
    rw [← Finset.prod_mul_prod_compl ({a, b, c} : Finset ι) fun i ↦ Real.cos (θ i)]
    have hT_nonneg : 0 ≤ ∏ i ∈ ({a, b, c} : Finset ι), Real.cos (θ i) :=
      Finset.prod_nonneg fun i _ ↦ (hcos_pos i).le
    have hTc_le : ∏ i ∈ ({a, b, c} : Finset ι)ᶜ, Real.cos (θ i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ (hcos_pos i).le) (fun i _ ↦ Real.cos_le_one _)
    nlinarith
  have hq_lb : (1 / 2 : ℝ) < c₁ * c₂ * c₃ := by linarith [hP_eq]
  have hamgm := three_am_gm_ineq hc₁0 hc₁1 hc₂0 hc₂1 hc₃0 hc₃1 hq_lb
  have hcos_T_eq : ∏ i ∈ ({a, b, c} : Finset ι), Real.cos (θ i) =
      Real.cos (θ a) * Real.cos (θ b) * Real.cos (θ c) := by
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
      Finset.prod_singleton]
    ring
  have hsq_a : Real.cos (θ a) ^ 2 = (1 - c₁) / 2 := by
    have h := Real.cos_two_mul (θ a)
    dsimp [c₁]
    linarith
  have hsq_b : Real.cos (θ b) ^ 2 = (1 - c₂) / 2 := by
    have h := Real.cos_two_mul (θ b)
    dsimp [c₂]
    linarith
  have hsq_c : Real.cos (θ c) ^ 2 = (1 - c₃) / 2 := by
    have h := Real.cos_two_mul (θ c)
    dsimp [c₃]
    linarith
  have hsq_LHS : (12 * ∏ i ∈ ({a, b, c} : Finset ι), Real.cos (θ i)) ^ 2 =
      18 * ((1 - c₁) * (1 - c₂) * (1 - c₃)) := by
    rw [hcos_T_eq]
    calc
      (12 * (Real.cos (θ a) * Real.cos (θ b) * Real.cos (θ c))) ^ 2
        = 144 * (Real.cos (θ a) ^ 2 * Real.cos (θ b) ^ 2 * Real.cos (θ c) ^ 2) := by ring
      _ = 144 * (((1 - c₁) / 2) * ((1 - c₂) / 2) * ((1 - c₃) / 2)) := by
        rw [hsq_a, hsq_b, hsq_c]
      _ = 18 * ((1 - c₁) * (1 - c₂) * (1 - c₃)) := by ring
  have h1P_pos : 0 < 1 + P := by rw [hP_eq]; nlinarith
  have hsq_lt : (12 * ∏ i ∈ ({a, b, c} : Finset ι), Real.cos (θ i)) ^ 2 < (1 + P) ^ 2 := by
    rw [hsq_LHS, hP_eq]
    linarith
  have hT_lt : 12 * ∏ i ∈ ({a, b, c} : Finset ι), Real.cos (θ i) < 1 + P := by
    have hLHS_nonneg : 0 ≤ 12 * ∏ i ∈ ({a, b, c} : Finset ι), Real.cos (θ i) :=
      mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ ↦ (hcos_pos i).le)
    nlinarith
  calc
    12 * ∏ i, Real.cos (θ i) ≤ 12 * ∏ i ∈ ({a, b, c} : Finset ι), Real.cos (θ i) := by
      linarith
    _ < 1 + P := hT_lt
    _ ≤ 1 + P * Q := by linarith
    _ = 1 + ∏ i, Real.cos (2 * θ i) := by rw [hPQ]

/-- **Cosine Product Inequality**: if $\theta_i \in [0, \pi / 2]$ satisfy
$\sum_i \theta_i^2 = 3 \pi^2 / 4$, then
$12 \prod_i \cos \theta_i \le 1 + \prod_i \cos(2 \theta_i)$. -/
theorem cosine_product_le {ι : Type*} [Fintype ι] (θ : ι → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Icc 0 (Real.pi / 2))
    (hsum : ∑ i, (θ i) ^ 2 = 3 * Real.pi ^ 2 / 4) :
    12 * ∏ i, Real.cos (θ i) ≤ 1 + ∏ i, Real.cos (2 * θ i) := by
  have hnonneg : 0 ≤ ∏ i, Real.cos (θ i) :=
    Finset.prod_nonneg fun i _ ↦ cos_nonneg_of_mem_Icc_half_pi (hθ i)
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · rw [← hzero, mul_zero]
    linarith [neg_one_le_prod_cos_two_mul θ]
  · exact (cosine_product_strict_of_pos θ hθ hsum hpos).le

/-- **Cosine Product Equality Characterization**: for $\theta_i \in [0, \pi / 2]$ with
$\sum_i \theta_i^2 = 3 \pi^2 / 4$, equality
$12 \prod_i \cos \theta_i = 1 + \prod_i \cos(2 \theta_i)$ holds if and only if
exactly three indices satisfy $\theta_i = \pi / 2$ and all remaining indices satisfy
$\theta_i = 0$. -/
theorem cosine_product_eq_iff {ι : Type*} [Fintype ι] (θ : ι → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Icc 0 (Real.pi / 2))
    (hsum : ∑ i, (θ i) ^ 2 = 3 * Real.pi ^ 2 / 4) :
    12 * ∏ i, Real.cos (θ i) = 1 + ∏ i, Real.cos (2 * θ i) ↔
      ∃ S : Finset ι, S.card = 3 ∧ (∀ i ∈ S, θ i = Real.pi / 2) ∧ (∀ i ∉ S, θ i = 0) := by
  classical
  constructor
  · intro heq
    have hnonneg : 0 ≤ ∏ i, Real.cos (θ i) :=
      Finset.prod_nonneg fun i _ ↦ cos_nonneg_of_mem_Icc_half_pi (hθ i)
    have hzero : ∏ i, Real.cos (θ i) = 0 := by
      rcases eq_or_lt_of_le hnonneg with hz | hp
      · exact hz.symm
      · exfalso
        exact (cosine_product_strict_of_pos θ hθ hsum hp).ne heq
    have hprod2_eq : ∏ i, Real.cos (2 * θ i) = -1 := by linarith
    have habs_prod : ∏ i, |Real.cos (2 * θ i)| = 1 := by
      rw [← Finset.abs_prod, hprod2_eq]
      norm_num
    have habs_each : ∀ i, |Real.cos (2 * θ i)| = 1 := fun i ↦
      prod_eq_one_imp Finset.univ (fun j ↦ |Real.cos (2 * θ j)|)
        (fun j _ ↦ abs_nonneg _) (fun j _ ↦ Real.abs_cos_le_one _)
        habs_prod i (Finset.mem_univ i)
    have hcases : ∀ i, θ i = 0 ∨ θ i = Real.pi / 2 := fun i ↦
      (abs_cos_two_mul_eq_one_iff (hθ i)).mp (habs_each i)
    let S : Finset ι := Finset.univ.filter (fun i ↦ θ i = Real.pi / 2)
    have hS_mem : ∀ i ∈ S, θ i = Real.pi / 2 := fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hS_not : ∀ i ∉ S, θ i = 0 := fun i hi ↦ by
      have hne : θ i ≠ Real.pi / 2 := fun h ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      exact (hcases i).resolve_right hne
    have hsum_S : ∑ i, (θ i) ^ 2 = (S.card : ℝ) * (Real.pi ^ 2 / 4) := by
      rw [← Finset.sum_add_sum_compl S fun i ↦ (θ i) ^ 2]
      have h1 : ∑ i ∈ S, (θ i) ^ 2 = (S.card : ℝ) * (Real.pi ^ 2 / 4) := by
        calc
          ∑ i ∈ S, (θ i) ^ 2 = ∑ _i ∈ S, Real.pi ^ 2 / 4 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [hS_mem i hi]
            ring
          _ = (S.card : ℝ) * (Real.pi ^ 2 / 4) := by simp [nsmul_eq_mul]
      have h2 : ∑ i ∈ Sᶜ, (θ i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hS_not i (Finset.mem_compl.mp hi)]; ring
      rw [h1, h2, add_zero]
    have hcard_real : (S.card : ℝ) = 3 := by
      have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
      have hmul : (S.card : ℝ) * (Real.pi ^ 2 / 4) = 3 * (Real.pi ^ 2 / 4) := by
        linarith
      exact mul_right_cancel₀ (div_ne_zero hpi2 (by norm_num)) hmul
    have hcard : S.card = 3 := by exact_mod_cast hcard_real
    exact ⟨S, hcard, hS_mem, hS_not⟩
  · rintro ⟨S, hcard, hS_mem, hS_not⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨i₀, hi₀⟩
    have hLHS : ∏ i, Real.cos (θ i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hS_mem i₀ hi₀, Real.cos_pi_div_two])
    have hRHS : ∏ i, Real.cos (2 * θ i) = -1 := by
      rw [← Finset.prod_mul_prod_compl S fun i ↦ Real.cos (2 * θ i)]
      have h1 : ∏ i ∈ S, Real.cos (2 * θ i) = -1 := by
        calc
          ∏ i ∈ S, Real.cos (2 * θ i) = ∏ _i ∈ S, (-1 : ℝ) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have h2 : 2 * θ i = Real.pi := by linarith [hS_mem i hi]
            rw [h2, Real.cos_pi]
          _ = (-1 : ℝ) ^ S.card := Finset.prod_const (-1 : ℝ)
          _ = -1 := by rw [hcard]; norm_num
      have h2 : ∏ i ∈ Sᶜ, Real.cos (2 * θ i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          rw [hS_not i (Finset.mem_compl.mp hi), mul_zero, Real.cos_zero]
      rw [h1, h2, mul_one]
    rw [hLHS, hRHS]
    norm_num

end Papers.arxiv_2610_40486
