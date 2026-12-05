module

/- Source paper attribution (adapted work):
   Title: The Winding Number at the Critical Hölder Exponent 1/3:
     Failure of Universal Fourier Summation
   Authors: Rupert L. Frank, Paata Ivanisvili
   Source: arXiv:2607.25862 (July 28, 2026), https://arxiv.org/abs/2607.25862
   Copyright © 2026 Rupert L. Frank, Paata Ivanisvili.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
     https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation & disclaimer: Adapted into Lean 4 as an AI-generated formalization,
     provided without warranties (see Section 5 of CC BY 4.0) and without
     endorsement by the original authors. -/

public import Papers.arxiv_2607_25862.CircleDegreeHolder
public import Papers.arxiv_2607_25862.CubicAutocorrelationAtoms

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Kahane's Lacunary Cubic Functional Identity (Lemma 3.3)

This module formalizes Section 3.1 of Frank–Ivanisvili (`arXiv:2607.25862`):
* Kahane's lacunary series
  $\psi(x) = \frac{2^{1/9}}{3^{1/3}} \sum_{j=0}^\infty 2^{-j/3} \sin(2^j x)$
  (`eq:kahane-function`) as an element of $C^{0,1/3}(\mathbb{T}; \mathbb{R})$
  (`HolderSpace (1 / 3)`).
* The exact finite partial-sum identity (`eq:finite-kahane-exact`):
  $\int_0^{2\pi} (\psi_L(x+t) - \psi_L(x))^3\,\frac{dx}{2\pi} = \sin t - 2^{-L}\sin(2^L t)$.
* Lemma 3.3 (`lem:kahane`, `eq:kahane-identity`):
  $\int_0^{2\pi} (\psi(x+t) - \psi(x))^3\,\frac{dx}{2\pi} = \sin t$ for all $t \in \mathbb{R}$.

## Main declarations

* `Papers.arxiv_2607_25862.kahaneCoeff`: the lacunary scaling constant
  $A = 2^{1/9} / 3^{1/3}$.
* `Papers.arxiv_2607_25862.kahanePartial`: the $L$-th partial sum $\psi_L(x)$.
* `Papers.arxiv_2607_25862.kahaneReal`: the infinite series $\psi(x)$ on $\mathbb{R}$.
* `Papers.arxiv_2607_25862.kahaneFun`: Kahane's function
  $\psi \in C^{0,1/3}(\mathbb{T}; \mathbb{R})$.
* `Papers.arxiv_2607_25862.kahane_partial_cubic_identity`: exact finite identity
  (`eq:finite-kahane-exact`).
* `Papers.arxiv_2607_25862.kahane_cubic_identity`: Lemma 3.3 (`lem:kahane`,
  `eq:kahane-identity`).

## Source correspondence

* `Brezis_5.6_V4.tex` (`arXiv:2607.25862`, July 28, 2026):
  * Section 3.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2607_25862

/-! ### 1. Kahane's Lacunary Series $\psi \in C^{0,1/3}(\mathbb{T}; \mathbb{R})$ -/

/-- Kahane's normalizing constant $A = 2^{1/9} / 3^{1/3}$, satisfying $3 A^3 2^{-1/3} = 1$. -/
def kahaneCoeff : ℝ :=
  (2 : ℝ) ^ ((1 / 9 : ℝ)) / (3 : ℝ) ^ ((1 / 3 : ℝ))

lemma kahaneCoeff_pos : 0 < kahaneCoeff := by
  dsimp [kahaneCoeff]
  positivity

lemma kahaneCoeff_cube_identity :
    3 * kahaneCoeff ^ 3 * (2 : ℝ) ^ ((-1 / 3 : ℝ)) = 1 := by
  dsimp [kahaneCoeff]
  rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 9 : ℝ)) 3,
    ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  have h1 : (1 / 9 : ℝ) * (3 : ℕ) = 1 / 3 := by norm_num
  have h2 : (1 / 3 : ℝ) * (3 : ℕ) = 1 := by norm_num
  rw [h1, h2, Real.rpow_one]
  calc 3 * ((2 : ℝ) ^ (1 / 3 : ℝ) / 3) * (2 : ℝ) ^ (-1 / 3 : ℝ)
      = (2 : ℝ) ^ ((1 / 3 : ℝ) + (-1 / 3 : ℝ)) := by
          rw [Real.rpow_add (by norm_num)]
          ring
    _ = 1 := by norm_num

/-- Finite partial sum $\psi_L(x) = A \sum_{j=0}^L 2^{-j/3} \sin(2^j x)$. -/
def kahanePartial (L : ℕ) (x : ℝ) : ℝ :=
  kahaneCoeff * ∑ j ∈ Finset.range (L + 1), (2 : ℝ) ^ (-(j : ℝ) / 3) * Real.sin ((2 : ℝ) ^ j * x)

/-- Geometric ratio $r = 2^{-1/3} < 1$ governing Kahane's lacunary series. -/
def lacunaryRatio : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))

lemma lacunaryRatio_nonneg : 0 ≤ lacunaryRatio := Real.rpow_nonneg (by norm_num) _

lemma lacunaryRatio_lt_one : lacunaryRatio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

lemma lacunaryRatio_pow (j : ℕ) :
    lacunaryRatio ^ j = (2 : ℝ) ^ (-(j : ℝ) / 3) := by
  dsimp [lacunaryRatio]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

private lemma norm_kahane_term_le (j : ℕ) (x : ℝ) :
    ‖kahaneCoeff * ((2 : ℝ) ^ (-(j : ℝ) / 3) * Real.sin ((2 : ℝ) ^ j * x))‖ ≤
      kahaneCoeff * lacunaryRatio ^ j := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos kahaneCoeff_pos,
    abs_of_nonneg (Real.rpow_nonneg (by norm_num) _), ← lacunaryRatio_pow]
  have hsin := Real.abs_sin_le_one ((2 : ℝ) ^ j * x)
  calc kahaneCoeff * (lacunaryRatio ^ j * |Real.sin ((2 : ℝ) ^ j * x)|)
      ≤ kahaneCoeff * (lacunaryRatio ^ j * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsin (pow_nonneg lacunaryRatio_nonneg j))
          kahaneCoeff_pos.le
    _ = kahaneCoeff * lacunaryRatio ^ j := by ring

private lemma summable_kahane_term (x : ℝ) :
    Summable (fun j : ℕ ↦ kahaneCoeff * ((2 : ℝ) ^ (-(j : ℝ) / 3) * Real.sin ((2 : ℝ) ^ j * x))) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one lacunaryRatio_nonneg lacunaryRatio_lt_one).mul_left kahaneCoeff)
    fun j ↦ norm_kahane_term_le j x

/-- Equation (`eq:kahane-function`) on $\mathbb{R}$:
$\psi(x) = A \sum_{j=0}^\infty 2^{-j/3} \sin(2^j x)$. -/
def kahaneReal (x : ℝ) : ℝ :=
  ∑' j : ℕ, kahaneCoeff * ((2 : ℝ) ^ (-(j : ℝ) / 3) * Real.sin ((2 : ℝ) ^ j * x))

theorem periodic_kahaneReal : Function.Periodic kahaneReal (2 * Real.pi) := fun x ↦ by
  dsimp [kahaneReal]
  refine tsum_congr fun j ↦ ?_
  have hsin : Real.sin ((2 : ℝ) ^ j * (x + 2 * Real.pi)) = Real.sin ((2 : ℝ) ^ j * x) := by
    rw [show (2 : ℝ) ^ j * (x + 2 * Real.pi) =
      (2 : ℝ) ^ j * x + ((2 ^ j : ℕ) : ℤ) * (2 * Real.pi) by push_cast; ring]
    exact Real.sin_add_int_mul_two_pi ((2 : ℝ) ^ j * x) ((2 ^ j : ℕ) : ℤ)
  rw [hsin]

theorem continuous_kahaneReal : Continuous kahaneReal :=
  continuous_tsum
    (fun _ ↦ continuous_const.mul (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
    ((summable_geometric_of_lt_one lacunaryRatio_nonneg lacunaryRatio_lt_one).mul_left kahaneCoeff)
    fun j x ↦ norm_kahane_term_le j x

theorem dist_kahanePartial_le (L : ℕ) (x : ℝ) :
    dist (kahanePartial L x) (kahaneReal x) ≤
      kahaneCoeff * (lacunaryRatio ^ (L + 1) / (1 - lacunaryRatio)) := by
  rw [Real.dist_eq]
  have htail := (summable_kahane_term x).sum_add_tsum_nat_add (L + 1)
  dsimp [kahaneReal, kahanePartial]
  rw [← htail, Finset.mul_sum]
  have hsub :
      (∑ i ∈ Finset.range (L + 1),
          kahaneCoeff * ((2 : ℝ) ^ (-(i : ℝ) / 3) * Real.sin ((2 : ℝ) ^ i * x))) -
        ((∑ i ∈ Finset.range (L + 1),
            kahaneCoeff * ((2 : ℝ) ^ (-(i : ℝ) / 3) * Real.sin ((2 : ℝ) ^ i * x))) +
          ∑' i : ℕ, kahaneCoeff * ((2 : ℝ) ^ (-((i + (L + 1) : ℕ) : ℝ) / 3) *
            Real.sin ((2 : ℝ) ^ (i + (L + 1)) * x))) =
      -(∑' i : ℕ, kahaneCoeff * ((2 : ℝ) ^ (-((i + (L + 1) : ℕ) : ℝ) / 3) *
        Real.sin ((2 : ℝ) ^ (i + (L + 1)) * x))) := by ring
  rw [hsub, abs_neg]
  have htsum_dom :
      Summable (fun i : ℕ ↦ kahaneCoeff * (lacunaryRatio ^ (L + 1) * lacunaryRatio ^ i)) :=
    ((summable_geometric_of_lt_one lacunaryRatio_nonneg lacunaryRatio_lt_one).mul_left
      (lacunaryRatio ^ (L + 1))).mul_left kahaneCoeff
  calc |∑' i : ℕ, kahaneCoeff * ((2 : ℝ) ^ (-((i + (L + 1) : ℕ) : ℝ) / 3) *
          Real.sin ((2 : ℝ) ^ (i + (L + 1)) * x))|
      ≤ ∑' i : ℕ, ‖kahaneCoeff * ((2 : ℝ) ^ (-((i + (L + 1) : ℕ) : ℝ) / 3) *
          Real.sin ((2 : ℝ) ^ (i + (L + 1)) * x))‖ :=
        norm_tsum_le_tsum_norm ((summable_kahane_term x).comp_injective
          (fun i j hij ↦ by omega)).norm
    _ ≤ ∑' i : ℕ, kahaneCoeff * (lacunaryRatio ^ (L + 1) * lacunaryRatio ^ i) := by
        refine Summable.tsum_le_tsum (fun i ↦ ?_)
          ((summable_kahane_term x).comp_injective (fun i j hij ↦ by omega)).norm htsum_dom
        calc ‖kahaneCoeff * ((2 : ℝ) ^ (-((i + (L + 1) : ℕ) : ℝ) / 3) *
                Real.sin ((2 : ℝ) ^ (i + (L + 1)) * x))‖
            ≤ kahaneCoeff * lacunaryRatio ^ (i + (L + 1)) :=
              norm_kahane_term_le (i + (L + 1)) x
          _ = kahaneCoeff * (lacunaryRatio ^ (L + 1) * lacunaryRatio ^ i) := by
              rw [pow_add, mul_comm (lacunaryRatio ^ i)]
    _ = kahaneCoeff * (lacunaryRatio ^ (L + 1) * ∑' i : ℕ, lacunaryRatio ^ i) := by
        rw [tsum_mul_left, tsum_mul_left]
    _ = kahaneCoeff * (lacunaryRatio ^ (L + 1) / (1 - lacunaryRatio)) := by
        rw [tsum_geometric_of_lt_one lacunaryRatio_nonneg lacunaryRatio_lt_one, div_eq_mul_inv]

theorem tendsto_kahanePartial :
    TendstoUniformly kahanePartial kahaneReal atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim :
      Tendsto (fun L : ℕ ↦ kahaneCoeff * (lacunaryRatio ^ (L + 1) / (1 - lacunaryRatio)))
        atTop (𝓝 0) := by
    have hpow :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one lacunaryRatio_nonneg lacunaryRatio_lt_one).comp
        (tendsto_add_atTop_nat 1)
    simpa using (hpow.div_const (1 - lacunaryRatio)).const_mul kahaneCoeff
  filter_upwards [(tendsto_order.mp hlim).2 ε hε] with L hL x
  rw [dist_comm]
  exact (dist_kahanePartial_le L x).trans_lt hL

/-- Low-frequency dyadic geometric bound: $\sum_{j=0}^m 2^{2j/3} \le 3 \cdot 2^{2m/3}$. -/
private lemma sum_two_rpow_two_thirds_le (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ (2 * (j : ℝ) / 3)) ≤
      3 * (2 : ℝ) ^ (2 * (m : ℝ) / 3) := by
  let q : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  have hq_gt_one : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hq_ne_one : q ≠ 1 := hq_gt_one.ne'
  have hq_pow (j : ℕ) : q ^ j = (2 : ℝ) ^ (2 * (j : ℝ) / 3) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  simp_rw [← hq_pow]
  rw [geom_sum_eq hq_ne_one]
  have hq3 : q ^ 3 = 4 := by
    rw [hq_pow 3]
    norm_num
  have hle_32 : (3 / 2 : ℝ) ≤ q := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : q ^ 3 < (3 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _)
      (by norm_num)
    linarith
  have hq_sub : 0 < q - 1 := by linarith
  have hq_pos : 0 < q := by linarith
  have hnum : q ^ m * q - 1 ≤ q * q ^ m := by nlinarith [pow_nonneg hq_pos.le m]
  have hratio : q ≤ 3 * (q - 1) := by linarith
  calc (q ^ (m + 1) - 1) / (q - 1)
      = (q ^ m * q - 1) / (q - 1) := by rw [pow_succ]
    _ ≤ (q * q ^ m) / (q - 1) := div_le_div_of_nonneg_right hnum hq_sub.le
    _ ≤ (3 * (q - 1) * q ^ m) / (q - 1) := by gcongr
    _ = 3 * q ^ m := by field_simp [hq_sub.ne']

private lemma abs_kahaneReal_le (x : ℝ) :
    |kahaneReal x| ≤ kahaneCoeff / (1 - lacunaryRatio) := by
  dsimp [kahaneReal]
  calc |∑' j : ℕ, kahaneCoeff * ((2 : ℝ) ^ (-(j : ℝ) / 3) * Real.sin ((2 : ℝ) ^ j * x))|
      ≤ ∑' j : ℕ, ‖kahaneCoeff * ((2 : ℝ) ^ (-(j : ℝ) / 3) * Real.sin ((2 : ℝ) ^ j * x))‖ :=
        norm_tsum_le_tsum_norm (summable_kahane_term x).norm
    _ ≤ ∑' j : ℕ, kahaneCoeff * lacunaryRatio ^ j :=
        Summable.tsum_le_tsum (fun j ↦ norm_kahane_term_le j x) (summable_kahane_term x).norm
          ((summable_geometric_of_lt_one lacunaryRatio_nonneg lacunaryRatio_lt_one).mul_left
            kahaneCoeff)
    _ = kahaneCoeff * ∑' j : ℕ, lacunaryRatio ^ j := tsum_mul_left
    _ = kahaneCoeff / (1 - lacunaryRatio) := by
        rw [tsum_geometric_of_lt_one lacunaryRatio_nonneg lacunaryRatio_lt_one, div_eq_mul_inv]

/-- Hölder regularity $\psi \in C^{0,1/3}(\mathbb{R}; \mathbb{R})$ (first part of Lemma 3.3). -/
theorem memHolder_kahaneReal : MemHolder (1 / 3 : ℝ≥0) kahaneReal := by
  let C_sup : ℝ := kahaneCoeff / (1 - lacunaryRatio)
  have hC_sup_pos : 0 < C_sup := div_pos kahaneCoeff_pos (sub_pos.mpr lacunaryRatio_lt_one)
  let K : ℝ := max (2 * C_sup) (kahaneCoeff * (3 * (2 : ℝ) ^ (2 / 3 : ℝ) +
    2 / (1 - lacunaryRatio)))
  have hK0 : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  have hA0 : 0 ≤ kahaneCoeff := kahaneCoeff_pos.le
  have hthird : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
  refine ⟨⟨K, hK0⟩, holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)⟩
  change dist (kahaneReal x) (kahaneReal y) ≤ K * dist x y ^ ((1 / 3 : ℝ≥0) : ℝ)
  rw [Real.dist_eq, Real.dist_eq]
  set h : ℝ := x - y
  have hx_eq : x = y + h := by ring
  rw [hx_eq]
  by_cases hh0 : h = 0
  · simp [hh0]
  have habs_h : 0 < |h| := abs_pos.mpr hh0
  by_cases hh1 : 1 < |h|
  · have h1_le : (1 : ℝ) ≤ |h| ^ ((1 / 3 : ℝ≥0) : ℝ) := Real.one_le_rpow hh1.le (by norm_num)
    calc |kahaneReal (y + h) - kahaneReal y|
        ≤ |kahaneReal (y + h)| + |kahaneReal y| := abs_sub _ _
      _ ≤ C_sup + C_sup := add_le_add (abs_kahaneReal_le _) (abs_kahaneReal_le _)
      _ = 2 * C_sup * 1 := by ring
      _ ≤ 2 * C_sup * |h| ^ ((1 / 3 : ℝ≥0) : ℝ) := by gcongr
      _ ≤ K * |h| ^ ((1 / 3 : ℝ≥0) : ℝ) := by gcongr; exact le_max_left _ _
  · push Not at hh1
    obtain ⟨m, hm_lo, hm_hi⟩ : ∃ m : ℕ, (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) < |h| ∧
        |h| ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
      have hlog_nonneg : 0 ≤ -Real.logb 2 |h| := by
        rw [neg_nonneg]
        exact Real.logb_nonpos (by norm_num) habs_h.le hh1
      refine ⟨⌊-Real.logb 2 |h|⌋₊, ?_, ?_⟩
      · have hlt := Nat.lt_floor_add_one (-Real.logb 2 |h|)
        have h1 : -((⌊-Real.logb 2 |h|⌋₊ + 1 : ℕ) : ℝ) < Real.logb 2 |h| := by
          push_cast; linarith
        calc (2 : ℝ) ^ (-((⌊-Real.logb 2 |h|⌋₊ + 1 : ℕ) : ℝ))
            < (2 : ℝ) ^ Real.logb 2 |h| := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
          _ = |h| := Real.rpow_logb (by norm_num) (by norm_num) habs_h
      · have hle := Nat.floor_le hlog_nonneg
        have h1 : Real.logb 2 |h| ≤ -(⌊-Real.logb 2 |h|⌋₊ : ℝ) := by linarith
        calc |h| = (2 : ℝ) ^ Real.logb 2 |h| :=
              (Real.rpow_logb (by norm_num) (by norm_num) habs_h).symm
          _ ≤ (2 : ℝ) ^ (-(⌊-Real.logb 2 |h|⌋₊ : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    have hsplit_yh := (summable_kahane_term (y + h)).sum_add_tsum_nat_add (m + 1)
    have hsplit_y := (summable_kahane_term y).sum_add_tsum_nat_add (m + 1)
    dsimp [kahaneReal]
    rw [← hsplit_yh, ← hsplit_y]
    have hdiff_eq :
        ((∑ i ∈ Finset.range (m + 1),
            kahaneCoeff * ((2 : ℝ) ^ (-(i : ℝ) / 3) * Real.sin ((2 : ℝ) ^ i * (y + h)))) +
          ∑' i : ℕ, kahaneCoeff * ((2 : ℝ) ^ (-((i + (m + 1) : ℕ) : ℝ) / 3) *
            Real.sin ((2 : ℝ) ^ (i + (m + 1)) * (y + h)))) -
        ((∑ i ∈ Finset.range (m + 1),
            kahaneCoeff * ((2 : ℝ) ^ (-(i : ℝ) / 3) * Real.sin ((2 : ℝ) ^ i * y))) +
          ∑' i : ℕ, kahaneCoeff * ((2 : ℝ) ^ (-((i + (m + 1) : ℕ) : ℝ) / 3) *
            Real.sin ((2 : ℝ) ^ (i + (m + 1)) * y))) =
        (∑ i ∈ Finset.range (m + 1),
          kahaneCoeff * ((2 : ℝ) ^ (-(i : ℝ) / 3) *
            (Real.sin ((2 : ℝ) ^ i * (y + h)) - Real.sin ((2 : ℝ) ^ i * y)))) +
        (∑' i : ℕ, kahaneCoeff * ((2 : ℝ) ^ (-((i + (m + 1) : ℕ) : ℝ) / 3) *
          (Real.sin ((2 : ℝ) ^ (i + (m + 1)) * (y + h)) -
            Real.sin ((2 : ℝ) ^ (i + (m + 1)) * y)))) := by
      have hsum_sub :
          (∑ i ∈ Finset.range (m + 1),
            kahaneCoeff * ((2 : ℝ) ^ (-(i : ℝ) / 3) * Real.sin ((2 : ℝ) ^ i * (y + h)))) -
          (∑ i ∈ Finset.range (m + 1),
            kahaneCoeff * ((2 : ℝ) ^ (-(i : ℝ) / 3) * Real.sin ((2 : ℝ) ^ i * y))) =
          ∑ i ∈ Finset.range (m + 1),
            kahaneCoeff * ((2 : ℝ) ^ (-(i : ℝ) / 3) *
              (Real.sin ((2 : ℝ) ^ i * (y + h)) - Real.sin ((2 : ℝ) ^ i * y))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have htsum_sub :
          (∑' i : ℕ, kahaneCoeff * ((2 : ℝ) ^ (-((i + (m + 1) : ℕ) : ℝ) / 3) *
            Real.sin ((2 : ℝ) ^ (i + (m + 1)) * (y + h)))) -
          (∑' i : ℕ, kahaneCoeff * ((2 : ℝ) ^ (-((i + (m + 1) : ℕ) : ℝ) / 3) *
            Real.sin ((2 : ℝ) ^ (i + (m + 1)) * y))) =
          ∑' i : ℕ, kahaneCoeff * ((2 : ℝ) ^ (-((i + (m + 1) : ℕ) : ℝ) / 3) *
            (Real.sin ((2 : ℝ) ^ (i + (m + 1)) * (y + h)) -
              Real.sin ((2 : ℝ) ^ (i + (m + 1)) * y))) := by
        have hs1 : Summable (fun i : ℕ ↦ kahaneCoeff *
            ((2 : ℝ) ^ (-((i + (m + 1) : ℕ) : ℝ) / 3) *
              Real.sin ((2 : ℝ) ^ (i + (m + 1)) * (y + h)))) :=
          (summable_kahane_term (y + h)).comp_injective (add_left_injective (m + 1))
        have hs2 : Summable (fun i : ℕ ↦ kahaneCoeff *
            ((2 : ℝ) ^ (-((i + (m + 1) : ℕ) : ℝ) / 3) *
              Real.sin ((2 : ℝ) ^ (i + (m + 1)) * y))) :=
          (summable_kahane_term y).comp_injective (add_left_injective (m + 1))
        rw [← hs1.tsum_sub hs2]
        refine tsum_congr fun i ↦ by ring
      linarith
    have hlow :
        |∑ i ∈ Finset.range (m + 1),
          kahaneCoeff * ((2 : ℝ) ^ (-(i : ℝ) / 3) *
            (Real.sin ((2 : ℝ) ^ i * (y + h)) - Real.sin ((2 : ℝ) ^ i * y)))| ≤
        kahaneCoeff * (3 * (2 : ℝ) ^ (2 / 3 : ℝ)) * |h| ^ ((1 / 3 : ℝ≥0) : ℝ) := by
      calc |∑ i ∈ Finset.range (m + 1), _|
          ≤ ∑ i ∈ Finset.range (m + 1),
              |kahaneCoeff * ((2 : ℝ) ^ (-(i : ℝ) / 3) *
                (Real.sin ((2 : ℝ) ^ i * (y + h)) - Real.sin ((2 : ℝ) ^ i * y)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (m + 1),
              kahaneCoeff * |h| * (2 : ℝ) ^ (2 * (i : ℝ) / 3) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_pos kahaneCoeff_pos,
              abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
            have hsin_lip :
                |Real.sin ((2 : ℝ) ^ i * (y + h)) - Real.sin ((2 : ℝ) ^ i * y)| ≤
                (2 : ℝ) ^ i * |h| := by
              have hderiv : ∀ x : ℝ, HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin
              have hlip : ∀ a b : ℝ, |Real.sin a - Real.sin b| ≤ |a - b| := by
                intro a b
                have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
                  (fun x _ ↦ (hderiv x).hasDerivWithinAt)
                  (fun x _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x)
                  (Set.mem_univ b) (Set.mem_univ a)
                simpa [Real.norm_eq_abs, one_mul] using h
              calc |Real.sin ((2 : ℝ) ^ i * (y + h)) - Real.sin ((2 : ℝ) ^ i * y)|
                  ≤ |(2 : ℝ) ^ i * (y + h) - (2 : ℝ) ^ i * y| := hlip _ _
                _ = (2 : ℝ) ^ i * |h| := by
                    rw [show (2 : ℝ) ^ i * (y + h) - (2 : ℝ) ^ i * y = (2 : ℝ) ^ i * h by ring,
                      abs_mul, abs_of_nonneg (by positivity)]
            have hpow_comb :
                (2 : ℝ) ^ (-(i : ℝ) / 3) * ((2 : ℝ) ^ i * |h|) =
                |h| * (2 : ℝ) ^ (2 * (i : ℝ) / 3) := by
              rw [← Real.rpow_natCast (2 : ℝ) i, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(i : ℝ) / 3)),
                ← Real.rpow_add (by norm_num)]
              have hexp : (i : ℝ) + -(i : ℝ) / 3 = 2 * (i : ℝ) / 3 := by ring
              rw [hexp, mul_comm]
            calc kahaneCoeff * ((2 : ℝ) ^ (-(i : ℝ) / 3) *
                    |Real.sin ((2 : ℝ) ^ i * (y + h)) - Real.sin ((2 : ℝ) ^ i * y)|)
                ≤ kahaneCoeff * ((2 : ℝ) ^ (-(i : ℝ) / 3) * ((2 : ℝ) ^ i * |h|)) := by gcongr
              _ = kahaneCoeff * |h| * (2 : ℝ) ^ (2 * (i : ℝ) / 3) := by rw [hpow_comb]; ring
        _ = kahaneCoeff * |h| * ∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ (2 * (i : ℝ) / 3) := by
            rw [Finset.mul_sum]
        _ ≤ kahaneCoeff * |h| * (3 * (2 : ℝ) ^ (2 * (m : ℝ) / 3)) := by
            gcongr
            exact sum_two_rpow_two_thirds_le m
        _ ≤ kahaneCoeff * (2 : ℝ) ^ (-(m : ℝ)) * (3 * (2 : ℝ) ^ (2 * (m : ℝ) / 3)) := by
            gcongr
        _ = kahaneCoeff * 3 * (2 : ℝ) ^ (-(m : ℝ) / 3) := by
            have hcomb : (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (2 * (m : ℝ) / 3) =
                (2 : ℝ) ^ (-(m : ℝ) / 3) := by
              rw [← Real.rpow_add (by norm_num)]
              congr 1; ring
            calc kahaneCoeff * (2 : ℝ) ^ (-(m : ℝ)) * (3 * (2 : ℝ) ^ (2 * (m : ℝ) / 3))
                = kahaneCoeff * 3 * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (2 * (m : ℝ) / 3)) := by ring
              _ = kahaneCoeff * 3 * (2 : ℝ) ^ (-(m : ℝ) / 3) := by rw [hcomb]
        _ ≤ kahaneCoeff * (3 * (2 : ℝ) ^ (2 / 3 : ℝ)) * |h| ^ ((1 / 3 : ℝ≥0) : ℝ) := by
            have hm_rpow : (2 : ℝ) ^ (-(m : ℝ) / 3) ≤
                (2 : ℝ) ^ (1 / 3 : ℝ) * |h| ^ ((1 / 3 : ℝ≥0) : ℝ) := by
              have hlo_pow := Real.rpow_le_rpow (by positivity) hm_lo.le
                (by norm_num : (0 : ℝ) ≤ 1 / 3)
              rw [← Real.rpow_mul (by norm_num)] at hlo_pow
              have h2m : (2 : ℝ) ^ (-(m : ℝ) / 3) =
                  (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * (1 / 3 : ℝ)) := by
                rw [← Real.rpow_add (by norm_num)]
                congr 1; push_cast; ring
              rw [h2m, hthird]
              gcongr
            have h2_comb : (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) =
                (2 : ℝ) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_add (by norm_num)]; norm_num
            have h1_le_2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) :=
              Real.one_le_rpow (by norm_num) (by norm_num)
            have hpos_r : 0 ≤ kahaneCoeff * |h| ^ ((1 / 3 : ℝ≥0) : ℝ) :=
              mul_nonneg hA0 (Real.rpow_nonneg habs_h.le _)
            calc kahaneCoeff * 3 * (2 : ℝ) ^ (-(m : ℝ) / 3)
                ≤ kahaneCoeff * 3 * ((2 : ℝ) ^ (1 / 3 : ℝ) * |h| ^ ((1 / 3 : ℝ≥0) : ℝ)) := by
                  gcongr
              _ = (kahaneCoeff * |h| ^ ((1 / 3 : ℝ≥0) : ℝ)) * (3 * (2 : ℝ) ^ (1 / 3 : ℝ)) := by
                  ring
              _ ≤ (kahaneCoeff * |h| ^ ((1 / 3 : ℝ≥0) : ℝ)) *
                    (3 * ((2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ))) := by
                  gcongr
                  exact le_mul_of_one_le_right (by positivity) h1_le_2
              _ = kahaneCoeff * (3 * (2 : ℝ) ^ (2 / 3 : ℝ)) * |h| ^ ((1 / 3 : ℝ≥0) : ℝ) := by
                  rw [h2_comb]; ring
    have hhigh :
        |∑' i : ℕ, kahaneCoeff * ((2 : ℝ) ^ (-((i + (m + 1) : ℕ) : ℝ) / 3) *
          (Real.sin ((2 : ℝ) ^ (i + (m + 1)) * (y + h)) -
            Real.sin ((2 : ℝ) ^ (i + (m + 1)) * y)))| ≤
        kahaneCoeff * (2 / (1 - lacunaryRatio)) * |h| ^ ((1 / 3 : ℝ≥0) : ℝ) := by
      have hdom : Summable (fun i : ℕ ↦
          kahaneCoeff * (2 * lacunaryRatio ^ (m + 1) * lacunaryRatio ^ i)) :=
        ((summable_geometric_of_lt_one lacunaryRatio_nonneg lacunaryRatio_lt_one).mul_left
          (2 * lacunaryRatio ^ (m + 1))).mul_left kahaneCoeff
      have hdiff_sum : Summable (fun i : ℕ ↦
          kahaneCoeff * ((2 : ℝ) ^ (-((i + (m + 1) : ℕ) : ℝ) / 3) *
            (Real.sin ((2 : ℝ) ^ (i + (m + 1)) * (y + h)) -
              Real.sin ((2 : ℝ) ^ (i + (m + 1)) * y)))) := by
        refine Summable.of_norm_bounded hdom fun i ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos kahaneCoeff_pos,
          abs_of_nonneg (Real.rpow_nonneg (by norm_num) _), ← lacunaryRatio_pow, pow_add,
          mul_comm (lacunaryRatio ^ i)]
        have hsin2 : |Real.sin ((2 : ℝ) ^ (i + (m + 1)) * (y + h)) -
            Real.sin ((2 : ℝ) ^ (i + (m + 1)) * y)| ≤ 2 := by
          calc |Real.sin _ - Real.sin _| ≤ |Real.sin _| + |Real.sin _| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
            _ = 2 := by norm_num
        have hp0 : 0 ≤ lacunaryRatio ^ (m + 1) * lacunaryRatio ^ i :=
          mul_nonneg (pow_nonneg lacunaryRatio_nonneg _) (pow_nonneg lacunaryRatio_nonneg _)
        calc kahaneCoeff * (lacunaryRatio ^ (m + 1) * lacunaryRatio ^ i * |Real.sin _ - Real.sin _|)
            ≤ kahaneCoeff * (lacunaryRatio ^ (m + 1) * lacunaryRatio ^ i * 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin2 hp0) kahaneCoeff_pos.le
          _ = kahaneCoeff * (2 * lacunaryRatio ^ (m + 1) * lacunaryRatio ^ i) := by ring
      have hlo_pow : lacunaryRatio ^ (m + 1) ≤ |h| ^ ((1 / 3 : ℝ≥0) : ℝ) := by
        rw [lacunaryRatio_pow, hthird]
        have h1 := Real.rpow_le_rpow (by positivity) hm_lo.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul (by norm_num)] at h1
        convert h1 using 2
        ring
      calc |∑' i : ℕ, _|
          ≤ ∑' i : ℕ, ‖kahaneCoeff * ((2 : ℝ) ^ (-((i + (m + 1) : ℕ) : ℝ) / 3) *
              (Real.sin ((2 : ℝ) ^ (i + (m + 1)) * (y + h)) -
                Real.sin ((2 : ℝ) ^ (i + (m + 1)) * y)))‖ :=
            norm_tsum_le_tsum_norm hdiff_sum.norm
        _ ≤ ∑' i : ℕ, kahaneCoeff * (2 * lacunaryRatio ^ (m + 1) * lacunaryRatio ^ i) := by
            refine Summable.tsum_le_tsum (fun i ↦ ?_) hdiff_sum.norm hdom
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos kahaneCoeff_pos,
              abs_of_nonneg (Real.rpow_nonneg (by norm_num) _), ← lacunaryRatio_pow, pow_add,
              mul_comm (lacunaryRatio ^ i)]
            have hsin2 : |Real.sin ((2 : ℝ) ^ (i + (m + 1)) * (y + h)) -
                Real.sin ((2 : ℝ) ^ (i + (m + 1)) * y)| ≤ 2 := by
              calc |Real.sin _ - Real.sin _| ≤ |Real.sin _| + |Real.sin _| := abs_sub _ _
                _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
                _ = 2 := by norm_num
            have hp0 : 0 ≤ lacunaryRatio ^ (m + 1) * lacunaryRatio ^ i :=
              mul_nonneg (pow_nonneg lacunaryRatio_nonneg _) (pow_nonneg lacunaryRatio_nonneg _)
            calc kahaneCoeff * (lacunaryRatio ^ (m + 1) * lacunaryRatio ^ i *
                    |Real.sin _ - Real.sin _|)
                ≤ kahaneCoeff * (lacunaryRatio ^ (m + 1) * lacunaryRatio ^ i * 2) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin2 hp0) kahaneCoeff_pos.le
              _ = kahaneCoeff * (2 * lacunaryRatio ^ (m + 1) * lacunaryRatio ^ i) := by ring
        _ = kahaneCoeff * (2 * lacunaryRatio ^ (m + 1) / (1 - lacunaryRatio)) := by
            rw [tsum_mul_left, tsum_mul_left,
              tsum_geometric_of_lt_one lacunaryRatio_nonneg lacunaryRatio_lt_one, div_eq_mul_inv]
        _ ≤ kahaneCoeff * (2 * |h| ^ ((1 / 3 : ℝ≥0) : ℝ) / (1 - lacunaryRatio)) := by
            have : 0 ≤ 1 - lacunaryRatio := sub_nonneg.mpr lacunaryRatio_lt_one.le
            gcongr
        _ = kahaneCoeff * (2 / (1 - lacunaryRatio)) * |h| ^ ((1 / 3 : ℝ≥0) : ℝ) := by ring
    rw [hdiff_eq]
    calc |(_ : ℝ) + _|
        ≤ |∑ i ∈ Finset.range (m + 1), _| + |∑' i : ℕ, _| := abs_add_le _ _
      _ ≤ kahaneCoeff * (3 * (2 : ℝ) ^ (2 / 3 : ℝ)) * |h| ^ ((1 / 3 : ℝ≥0) : ℝ) +
            kahaneCoeff * (2 / (1 - lacunaryRatio)) * |h| ^ ((1 / 3 : ℝ≥0) : ℝ) :=
          add_le_add hlow hhigh
      _ = (kahaneCoeff * (3 * (2 : ℝ) ^ (2 / 3 : ℝ) + 2 / (1 - lacunaryRatio))) *
            |h| ^ ((1 / 3 : ℝ≥0) : ℝ) := by ring
      _ ≤ K * |h| ^ ((1 / 3 : ℝ≥0) : ℝ) := by gcongr; exact le_max_right _ _

/-- Kahane's function $\psi \in C^{0,1/3}(\mathbb{T}; \mathbb{R})$ (`HolderSpace (1 / 3)`). -/
def kahaneFun : HolderSpace (1 / 3 : ℝ≥0) :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact
      (liftPeriodic kahaneReal periodic_kahaneReal continuous_kahaneReal))
    (by
      obtain ⟨K, hK⟩ := memHolder_kahaneReal
      refine ⟨K, holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)⟩
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      let m₀ : ℤ := round ((2 * Real.pi)⁻¹ * (u - v))
      have hk_dist : |u - v - (m₀ : ℝ) * (2 * Real.pi)| =
          dist (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) u)
            (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) v) := by
        change |u - v - (m₀ : ℝ) * (2 * Real.pi)| = dist (u : Torus) (v : Torus)
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub,
          AddCircle.norm_eq' (2 * Real.pi) Real.two_pi_pos]
        rw [show (2 * Real.pi)⁻¹ * (u - v) - (m₀ : ℝ) =
            (2 * Real.pi)⁻¹ * (u - v - (m₀ : ℝ) * (2 * Real.pi)) by
              dsimp [m₀]; field_simp [hpi_ne],
          abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
        field_simp [hpi_ne]
      have hper_k : kahaneReal (u - (m₀ : ℝ) * (2 * Real.pi)) = kahaneReal u := by
        have h := periodic_kahaneReal.int_mul (-m₀) u
        simpa [mul_comm, sub_eq_add_neg] using h
      change dist
          ((BoundedContinuousFunction.mkOfCompact
            (liftPeriodic kahaneReal periodic_kahaneReal continuous_kahaneReal))
              (u : Torus))
          ((BoundedContinuousFunction.mkOfCompact
            (liftPeriodic kahaneReal periodic_kahaneReal continuous_kahaneReal))
              (v : Torus)) ≤
        (K : ℝ) * dist (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) u)
          (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) v) ^
          ((1 / 3 : ℝ≥0) : ℝ)
      rw [BoundedContinuousFunction.mkOfCompact_apply, liftPeriodic_coe,
        BoundedContinuousFunction.mkOfCompact_apply, liftPeriodic_coe, ← hper_k, ← hk_dist]
      have hdist_eq : dist (u - (m₀ : ℝ) * (2 * Real.pi)) v =
          |u - v - (m₀ : ℝ) * (2 * Real.pi)| := by
        rw [Real.dist_eq]; ring_nf
      rw [← hdist_eq]
      exact hK.dist_le (u - (m₀ : ℝ) * (2 * Real.pi)) v)

@[simp]
theorem kahaneFun_coe (x : ℝ) : kahaneFun (x : Torus) = kahaneReal x := by
  dsimp only [kahaneFun]
  rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.mkOfCompact_apply, liftPeriodic_coe]

/-! ### 2. Lacunary Dyadic Frequency Resonance and Lemma 3.3 (`lem:kahane`) -/

/-- Dyadic signed frequency resonance: $\sigma_1 2^{j_1} + \sigma_2 2^{j_2} + \sigma_3 2^{j_3} = 0$
for $\sigma_i \in \{0, 1\}$ (representing $(-1)^{\sigma_i}$) holds if and only if two indices equal
some $j$ with equal signs $\sigma$ and the third equals $j + 1$ with opposite sign $1 - \sigma$. -/
private lemma dyadic_three_resonance {j₁ j₂ j₃ : ℕ} {s₁ s₂ s₃ : Fin 2} :
    ((if s₁ = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ j₁ +
      (if s₂ = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ j₂ +
      (if s₃ = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ j₃ = 0) ↔
    ((j₁ = j₂ ∧ j₃ = j₁ + 1 ∧ s₁ = s₂ ∧ s₃ ≠ s₁) ∨
     (j₁ = j₃ ∧ j₂ = j₁ + 1 ∧ s₁ = s₃ ∧ s₂ ≠ s₁) ∨
     (j₂ = j₃ ∧ j₁ = j₂ + 1 ∧ s₂ = s₃ ∧ s₁ ≠ s₂)) := by
  constructor
  · intro hsum
    let m : ℕ := min j₁ (min j₂ j₃)
    have hm1 : m ≤ j₁ := min_le_left _ _
    have hm2 : m ≤ j₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : m ≤ j₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hm_eq : m = j₁ ∨ m = j₂ ∨ m = j₃ := by omega
    obtain ⟨a, ha⟩ : ∃ a : ℕ, j₁ = m + a := ⟨j₁ - m, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, j₂ = m + b := ⟨j₂ - m, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ, j₃ = m + c := ⟨j₃ - m, by omega⟩
    rw [ha, hb, hc, pow_add, pow_add, pow_add] at hsum
    have h2m : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hred :
        (if s₁ = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ a +
        (if s₂ = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ b +
        (if s₃ = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ c = 0 := by
      apply mul_right_cancel₀ h2m
      linarith
    have habc0 : a = 0 ∨ b = 0 ∨ c = 0 := by omega
    have h_case (x y z : ℕ) (sx sy sz : Fin 2)
        (hxyz : (if sx = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ x +
          (if sy = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ y +
          (if sz = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ z = 0)
        (hx0 : x = 0) :
        (y = 0 ∧ z = 1 ∧ sx = sy ∧ sz ≠ sx) ∨ (z = 0 ∧ y = 1 ∧ sx = sz ∧ sy ≠ sx) := by
      subst hx0
      simp only [pow_zero, mul_one] at hxyz
      by_cases hy0 : y = 0
      · subst hy0
        simp only [pow_zero, mul_one] at hxyz
        have hz_ne : z ≠ 0 := by
          intro hz0; subst hz0; fin_cases sx <;> fin_cases sy <;> fin_cases sz <;> simp at hxyz
        have hz1 : z = 1 := by
          by_contra hz_ne1
          have hz2 : 2 ≤ z := by omega
          have h4 : (4 : ℤ) ∣ (2 : ℤ) ^ z := by
            obtain ⟨d, rfl⟩ : ∃ d, z = d + 2 := ⟨z - 2, by omega⟩
            rw [pow_add]
            exact dvd_mul_left 4 _
          have h2z_pos : (0 : ℤ) < (2 : ℤ) ^ z := by positivity
          obtain ⟨q, hq⟩ := h4
          rw [hq] at hxyz h2z_pos
          fin_cases sx <;> fin_cases sy <;> fin_cases sz <;> simp at hxyz <;> omega
        subst hz1
        fin_cases sx <;> fin_cases sy <;> fin_cases sz <;> simp at hxyz ⊢
      · have hz0 : z = 0 := by
          by_contra hz_ne0
          have hy2 : (2 : ℤ) ∣ (2 : ℤ) ^ y := dvd_pow_self 2 hy0
          have hz2 : (2 : ℤ) ∣ (2 : ℤ) ^ z := dvd_pow_self 2 hz_ne0
          obtain ⟨qy, hqy⟩ := hy2
          obtain ⟨qz, hqz⟩ := hz2
          rw [hqy, hqz] at hxyz
          fin_cases sx <;> fin_cases sy <;> fin_cases sz <;> simp at hxyz <;> omega
        subst hz0
        simp only [pow_zero, mul_one] at hxyz
        have hy1 : y = 1 := by
          by_contra hy_ne1
          have hy2 : 2 ≤ y := by omega
          have h4 : (4 : ℤ) ∣ (2 : ℤ) ^ y := by
            obtain ⟨d, rfl⟩ : ∃ d, y = d + 2 := ⟨y - 2, by omega⟩
            rw [pow_add]
            exact dvd_mul_left 4 _
          have h2y_pos : (0 : ℤ) < (2 : ℤ) ^ y := by positivity
          obtain ⟨q, hq⟩ := h4
          rw [hq] at hxyz h2y_pos
          fin_cases sx <;> fin_cases sy <;> fin_cases sz <;> simp at hxyz <;> omega
        subst hy1
        fin_cases sx <;> fin_cases sy <;> fin_cases sz <;> simp at hxyz ⊢
    rcases habc0 with ha0 | hb0 | hc0
    · rcases h_case a b c s₁ s₂ s₃ hred ha0 with ⟨hb0, hc1, hs12, hs31⟩ | ⟨hc0, hb1, hs13, hs21⟩
      · left; exact ⟨by omega, by omega, hs12, hs31⟩
      · right; left; exact ⟨by omega, by omega, hs13, hs21⟩
    · have hred' :
          (if s₂ = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ b +
          (if s₁ = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ a +
          (if s₃ = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ c = 0 := by linarith
      rcases h_case b a c s₂ s₁ s₃ hred' hb0 with ⟨ha0, hc1, hs21, hs32⟩ | ⟨hc0, ha1, hs23, hs12⟩
      · left; exact ⟨by omega, by omega, hs21.symm, fun h ↦ hs32 (h.trans hs21.symm)⟩
      · right; right; exact ⟨by omega, by omega, hs23, hs12⟩
    · have hred' :
          (if s₃ = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ c +
          (if s₁ = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ a +
          (if s₂ = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ b = 0 := by linarith
      rcases h_case c a b s₃ s₁ s₂ hred' hc0 with ⟨ha0, hb1, hs31, hs23⟩ | ⟨hb0, ha1, hs32, hs13⟩
      · right; left; exact ⟨by omega, by omega, hs31.symm, fun h ↦ hs23 (h.trans hs31.symm)⟩
      · right; right; exact ⟨by omega, by omega, hs32.symm, fun h ↦ hs13 (h.trans hs32.symm)⟩
  · rintro (⟨rfl, rfl, hs12, hs3⟩ | ⟨rfl, rfl, hs13, hs2⟩ | ⟨rfl, rfl, hs23, hs1⟩) <;>
    · fin_cases s₁ <;> fin_cases s₂ <;> fin_cases s₃ <;> simp at * <;> ring

private lemma continuous_kahanePartial (L : ℕ) : Continuous (kahanePartial L) := by
  unfold kahanePartial
  fun_prop

private lemma continuous_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x : ℝ in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add
      ((hf i (Finset.mem_insert_self i s)).intervalIntegrable a b)
      ((continuous_finset_sum_complex s _ fun j hj ↦
        hf j (Finset.mem_insert_of_mem hj)).intervalIntegrable a b),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Exact finite Kahane identity (`eq:finite-kahane-exact`):
$\int_0^{2\pi} (\psi_L(x + t) - \psi_L(x))^3\,\frac{dx}{2\pi} = \sin t - 2^{-L} \sin(2^L t)$. -/
theorem kahane_partial_cubic_identity (L : ℕ) (t : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
      (kahanePartial L (x + t) - kahanePartial L x) ^ 3 =
    Real.sin t - (2 : ℝ) ^ (-(L : ℝ)) * Real.sin ((2 : ℝ) ^ L * t) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_cast; exact Real.two_pi_pos.ne'
  apply Complex.ofReal_injective
  push_cast
  have hcont : Continuous (fun x : ℝ ↦ (kahanePartial L (x + t) - kahanePartial L x) ^ 3) := by
    have hc := continuous_kahanePartial L
    fun_prop
  have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
    (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
    (hcont.intervalIntegrable 0 (2 * Real.pi))
  have hcomm' :
      ((∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        (kahanePartial L (x + t) - kahanePartial L x) ^ 3 : ℝ) : ℂ) =
      ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        ((kahanePartial L (x + t) - kahanePartial L x : ℝ) : ℂ) ^ 3 := by
    simpa [Complex.ofRealCLM_apply, Complex.ofReal_pow] using hcomm.symm
  rw [hcomm']
  let u : ℕ → Fin 2 → ℂ := fun j s ↦
    if s = 0 then
      (kahaneCoeff : ℂ) * (((2 : ℝ) ^ (-(j : ℝ) / 3) : ℝ) : ℂ) *
        (Complex.exp (((2 ^ j : ℕ) : ℂ) * t * Complex.I) - 1) / (2 * Complex.I)
    else
      -((kahaneCoeff : ℂ) * (((2 : ℝ) ^ (-(j : ℝ) / 3) : ℝ) : ℂ) *
        (Complex.exp (-(((2 ^ j : ℕ) : ℂ) * t * Complex.I)) - 1) / (2 * Complex.I))
  let freq : ℕ → Fin 2 → ℤ := fun j s ↦
    (if s = 0 then (1 : ℤ) else -1) * ((2 ^ j : ℕ) : ℤ)
  have hdiff_eq (x : ℝ) :
      ((kahanePartial L (x + t) - kahanePartial L x : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (L + 1), ∑ s : Fin 2,
        u j s * Complex.exp ((freq j s : ℂ) * x * Complex.I) := by
    dsimp [kahanePartial]
    push_cast
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    dsimp [u, freq]
    simp only [one_mul, neg_mul]
    have hsin_diff (a : ℝ) :
        Complex.sin (a : ℂ) =
        (Complex.exp ((a : ℂ) * Complex.I) - Complex.exp (-((a : ℂ) * Complex.I))) /
          (2 * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
      have hinv : (Complex.cos a + Complex.sin a * Complex.I)⁻¹ =
          Complex.cos a - Complex.sin a * Complex.I := by
        apply inv_eq_of_mul_eq_one_right
        calc (Complex.cos a + Complex.sin a * Complex.I) *
              (Complex.cos a - Complex.sin a * Complex.I)
            = Complex.cos a ^ 2 - Complex.sin a ^ 2 * Complex.I ^ 2 := by ring
          _ = Complex.cos a ^ 2 + Complex.sin a ^ 2 := by rw [Complex.I_sq]; ring
          _ = 1 := Complex.cos_sq_add_sin_sq a
      rw [hinv]
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [h2I]
      ring
    have hsin1 := hsin_diff ((2 : ℝ) ^ j * (x + t))
    have hsin2 := hsin_diff ((2 : ℝ) ^ j * x)
    push_cast at hsin1 hsin2 ⊢
    rw [hsin1, hsin2]
    have hexp1 : Complex.exp ((((2 : ℝ) ^ j * (x + t) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 ^ j : ℕ) : ℂ) * t * Complex.I) *
          Complex.exp (((2 ^ j : ℕ) : ℂ) * x * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 : Complex.exp (-((((2 : ℝ) ^ j * (x + t) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-(((2 ^ j : ℕ) : ℂ) * t * Complex.I)) *
          Complex.exp (-(((2 ^ j : ℕ) : ℂ) * x * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp3 : Complex.exp ((((2 : ℝ) ^ j * x : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 ^ j : ℕ) : ℂ) * x * Complex.I) := by
      congr 1; push_cast; ring
    have hexp4 : Complex.exp (-((((2 : ℝ) ^ j * x : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-(((2 ^ j : ℕ) : ℂ) * x * Complex.I)) := by
      congr 1; push_cast; ring
    push_cast at hexp1 hexp2 hexp3 hexp4
    rw [hexp1, hexp2, hexp3, hexp4]
    ring
  simp_rw [hdiff_eq]
  let S := (Finset.range (L + 1)) ×ˢ (Finset.univ : Finset (Fin 2))
  have hS_eq (x : ℝ) :
      (∑ j ∈ Finset.range (L + 1), ∑ s : Fin 2,
        u j s * Complex.exp ((freq j s : ℂ) * x * Complex.I)) =
      ∑ p ∈ S, u p.1 p.2 * Complex.exp ((freq p.1 p.2 : ℂ) * x * Complex.I) := by
    dsimp [S]
    rw [Finset.sum_product]
  simp_rw [hS_eq]
  have hcube (x : ℝ) :
      (∑ p ∈ S, u p.1 p.2 * Complex.exp ((freq p.1 p.2 : ℂ) * x * Complex.I)) ^ 3 =
      ∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ p₃ ∈ S,
        (u p₁.1 p₁.2 * u p₂.1 p₂.2 * u p₃.1 p₃.2) *
          Complex.exp (((freq p₁.1 p₁.2 + freq p₂.1 p₂.2 + freq p₃.1 p₃.2 : ℤ) : ℂ) *
            x * Complex.I) := by
    let g : ℕ × Fin 2 → ℂ := fun p ↦ u p.1 p.2 * Complex.exp ((freq p.1 p.2 : ℂ) * x * Complex.I)
    change (∑ p ∈ S, g p) ^ 3 = _
    calc (∑ p ∈ S, g p) ^ 3
        = ((∑ p₁ ∈ S, g p₁) * ∑ p₂ ∈ S, g p₂) * ∑ p₃ ∈ S, g p₃ := by ring
      _ = (∑ p₁ ∈ S, ∑ p₂ ∈ S, g p₁ * g p₂) * ∑ p₃ ∈ S, g p₃ := by
            congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ p₃ ∈ S, g p₁ * g p₂ * g p₃ := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ p₃ ∈ S,
            (u p₁.1 p₁.2 * u p₂.1 p₂.2 * u p₃.1 p₃.2) *
              Complex.exp (((freq p₁.1 p₁.2 + freq p₂.1 p₂.2 + freq p₃.1 p₃.2 : ℤ) : ℂ) *
                x * Complex.I) := by
            refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦
              Finset.sum_congr rfl fun p₃ _ ↦ ?_
            have hexp_all :
                Complex.exp ((freq p₁.1 p₁.2 : ℂ) * x * Complex.I) *
                  Complex.exp ((freq p₂.1 p₂.2 : ℂ) * x * Complex.I) *
                  Complex.exp ((freq p₃.1 p₃.2 : ℂ) * x * Complex.I) =
                Complex.exp (((freq p₁.1 p₁.2 + freq p₂.1 p₂.2 + freq p₃.1 p₃.2 : ℤ) : ℂ) *
                  x * Complex.I) := by
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 1
              push_cast
              ring
            dsimp [g]
            calc u p₁.1 p₁.2 * Complex.exp ((freq p₁.1 p₁.2 : ℂ) * x * Complex.I) *
                  (u p₂.1 p₂.2 * Complex.exp ((freq p₂.1 p₂.2 : ℂ) * x * Complex.I)) *
                  (u p₃.1 p₃.2 * Complex.exp ((freq p₃.1 p₃.2 : ℂ) * x * Complex.I))
                = (u p₁.1 p₁.2 * u p₂.1 p₂.2 * u p₃.1 p₃.2) *
                    (Complex.exp ((freq p₁.1 p₁.2 : ℂ) * x * Complex.I) *
                      Complex.exp ((freq p₂.1 p₂.2 : ℂ) * x * Complex.I) *
                      Complex.exp ((freq p₃.1 p₃.2 : ℂ) * x * Complex.I)) := by ring
              _ = (u p₁.1 p₁.2 * u p₂.1 p₂.2 * u p₃.1 p₃.2) *
                    Complex.exp (((freq p₁.1 p₁.2 + freq p₂.1 p₂.2 + freq p₃.1 p₃.2 : ℤ) : ℂ) *
                      x * Complex.I) := by rw [hexp_all]
  simp_rw [hcube]
  have hint_fn (p₁ p₂ p₃ : ℕ × Fin 2) :
      Continuous (fun x : ℝ ↦ (u p₁.1 p₁.2 * u p₂.1 p₂.2 * u p₃.1 p₃.2) *
        Complex.exp (((freq p₁.1 p₁.2 + freq p₂.1 p₂.2 + freq p₃.1 p₃.2 : ℤ) : ℂ) *
          x * Complex.I)) :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  rw [intervalIntegral_finset_sum_complex S _ 0 (2 * Real.pi) fun p₁ _ ↦ by
    exact continuous_finset_sum_complex S _ fun p₂ _ ↦
      continuous_finset_sum_complex S _ fun p₃ _ ↦ hint_fn p₁ p₂ p₃]
  simp_rw [intervalIntegral_finset_sum_complex S _ 0 (2 * Real.pi) fun p₂ _ ↦
    continuous_finset_sum_complex S _ fun p₃ _ ↦ hint_fn _ p₂ p₃]
  simp_rw [intervalIntegral_finset_sum_complex S _ 0 (2 * Real.pi) fun p₃ _ ↦ hint_fn _ _ p₃]
  let term : (ℕ × Fin 2) → (ℕ × Fin 2) → (ℕ × Fin 2) → ℂ := fun p₁ p₂ p₃ ↦
    if freq p₁.1 p₁.2 + freq p₂.1 p₂.2 + freq p₃.1 p₃.2 = 0 then
      u p₁.1 p₁.2 * u p₂.1 p₂.2 * u p₃.1 p₃.2
    else 0
  have hint_eval (p₁ p₂ p₃ : ℕ × Fin 2) :
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          (u p₁.1 p₁.2 * u p₂.1 p₂.2 * u p₃.1 p₃.2) *
            Complex.exp (((freq p₁.1 p₁.2 + freq p₂.1 p₂.2 + freq p₃.1 p₃.2 : ℤ) : ℂ) *
              x * Complex.I) = term p₁ p₂ p₃ := by
    rw [intervalIntegral.integral_const_mul]
    dsimp [term]
    split_ifs with h0
    · simp only [h0, Int.cast_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, sub_zero]
      rw [Complex.real_smul, mul_one]
      push_cast
      field_simp [hpi]
    · rw [integral_exp_int_mul_eq_zero h0, mul_zero, mul_zero]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, hint_eval]
  have hterm_single (j : ℕ) (s : Fin 2) :
      u j s * u j s * u (j + 1) (1 - s) =
      ((kahaneCoeff ^ 3 * (2 : ℝ) ^ (-(j : ℝ) - 1 / 3) *
        (2 * Real.sin ((2 : ℝ) ^ j * t) - Real.sin ((2 : ℝ) ^ (j + 1) * t)) : ℝ) : ℂ) / 4 := by
    have h2I3 : (2 * Complex.I) ^ 3 = -8 * Complex.I := by
      calc (2 * Complex.I) ^ 3 = 8 * Complex.I ^ 2 * Complex.I := by ring
        _ = 8 * (-1) * Complex.I := by rw [Complex.I_sq]
        _ = -8 * Complex.I := by ring
    have hexp_pow : ((2 ^ (j + 1) : ℕ) : ℂ) = ((2 ^ j + 2 ^ j : ℕ) : ℂ) := by
      congr 1; omega
    have hpow_comb : (((2 : ℝ) ^ (-(j : ℝ) / 3) : ℝ) : ℂ) *
        (((2 : ℝ) ^ (-(j : ℝ) / 3) : ℝ) : ℂ) *
        (((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 3) : ℝ) : ℂ) =
        (((2 : ℝ) ^ (-(j : ℝ) - 1 / 3) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    have hsin_eq :
        ((Real.sin ((2 ^ j : ℕ) * t) + Real.sin ((2 ^ j : ℕ) * t) -
          Real.sin (((2 ^ j + 2 ^ j : ℕ) : ℝ) * t) : ℝ) : ℂ) =
        ((2 * Real.sin ((2 : ℝ) ^ j * t) - Real.sin ((2 : ℝ) ^ (j + 1) * t) : ℝ) : ℂ) := by
      congr 1
      have h1 : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by norm_cast
      have h2 : ((2 ^ j + 2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by
        have : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by omega
        rw [this]
        norm_cast
      rw [h1, h2]
      ring
    fin_cases s
    · dsimp [u]
      simp only [hexp_pow]
      have hprod := exp_triangle_product (2 ^ j) (2 ^ j) t
      calc ((kahaneCoeff : ℂ) * (((2 : ℝ) ^ (-(j : ℝ) / 3) : ℝ) : ℂ) *
              (Complex.exp (((2 ^ j : ℕ) : ℂ) * t * Complex.I) - 1) / (2 * Complex.I)) *
            ((kahaneCoeff : ℂ) * (((2 : ℝ) ^ (-(j : ℝ) / 3) : ℝ) : ℂ) *
              (Complex.exp (((2 ^ j : ℕ) : ℂ) * t * Complex.I) - 1) / (2 * Complex.I)) *
            (-((kahaneCoeff : ℂ) * (((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 3) : ℝ) : ℂ) *
              (Complex.exp (-(((2 ^ j + 2 ^ j : ℕ) : ℂ) * t * Complex.I)) - 1) /
                (2 * Complex.I)))
          = -(kahaneCoeff : ℂ) ^ 3 *
              ((((2 : ℝ) ^ (-(j : ℝ) / 3) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(j : ℝ) / 3) : ℝ) : ℂ) *
                (((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 3) : ℝ) : ℂ)) *
              ((Complex.exp (((2 ^ j : ℕ) : ℂ) * t * Complex.I) - 1) *
                (Complex.exp (((2 ^ j : ℕ) : ℂ) * t * Complex.I) - 1) *
                (Complex.exp (-(((2 ^ j + 2 ^ j : ℕ) : ℂ) * t * Complex.I)) - 1)) /
              ((2 * Complex.I) ^ 3) := by ring
        _ = -(kahaneCoeff : ℂ) ^ 3 * (((2 : ℝ) ^ (-(j : ℝ) - 1 / 3) : ℝ) : ℂ) *
              (2 * Complex.I *
                ((Real.sin ((2 ^ j : ℕ) * t) + Real.sin ((2 ^ j : ℕ) * t) -
                  Real.sin (((2 ^ j + 2 ^ j : ℕ) : ℝ) * t) : ℝ) : ℂ)) /
              (-8 * Complex.I) := by rw [hpow_comb, hprod, h2I3]
        _ = ((kahaneCoeff ^ 3 * (2 : ℝ) ^ (-(j : ℝ) - 1 / 3) *
              (2 * Real.sin ((2 : ℝ) ^ j * t) -
                Real.sin ((2 : ℝ) ^ (j + 1) * t)) : ℝ) : ℂ) / 4 := by
            rw [hsin_eq]
            push_cast
            have hI : Complex.I ≠ 0 := Complex.I_ne_zero
            field_simp [hI]
            ring
    · dsimp [u]
      simp only [hexp_pow]
      have hprod_conj :
          (Complex.exp (-(((2 ^ j : ℕ) : ℂ) * t * Complex.I)) - 1) *
          (Complex.exp (-(((2 ^ j : ℕ) : ℂ) * t * Complex.I)) - 1) *
          (Complex.exp (((2 ^ j + 2 ^ j : ℕ) : ℂ) * t * Complex.I) - 1) =
          -(2 * Complex.I *
            ((Real.sin ((2 ^ j : ℕ) * t) + Real.sin ((2 ^ j : ℕ) * t) -
              Real.sin (((2 ^ j + 2 ^ j : ℕ) : ℝ) * t) : ℝ) : ℂ)) := by
        have h := congrArg (starRingEnd ℂ) (exp_triangle_product (2 ^ j) (2 ^ j) t)
        have hc1 : (starRingEnd ℂ) (Complex.exp (((2 ^ j : ℕ) : ℂ) * t * Complex.I) - 1) =
            Complex.exp (-(((2 ^ j : ℕ) : ℂ) * t * Complex.I)) - 1 := by
          rw [map_sub, map_one, ← Complex.exp_conj]
          congr 1
          simp only [map_mul, Complex.conj_I, map_natCast, Complex.conj_ofReal]
          ring
        have hc2 : (starRingEnd ℂ)
            (Complex.exp (-(((2 ^ j + 2 ^ j : ℕ) : ℂ) * t * Complex.I)) - 1) =
            Complex.exp (((2 ^ j + 2 ^ j : ℕ) : ℂ) * t * Complex.I) - 1 := by
          rw [map_sub, map_one, ← Complex.exp_conj]
          congr 1
          simp only [map_neg, map_mul, Complex.conj_I, map_natCast, Complex.conj_ofReal]
          ring
        have hc3 : (starRingEnd ℂ)
            (2 * Complex.I * ((Real.sin ((2 ^ j : ℕ) * t) + Real.sin ((2 ^ j : ℕ) * t) -
              Real.sin (((2 ^ j + 2 ^ j : ℕ) : ℝ) * t) : ℝ) : ℂ)) =
            -(2 * Complex.I * ((Real.sin ((2 ^ j : ℕ) * t) + Real.sin ((2 ^ j : ℕ) * t) -
              Real.sin (((2 ^ j + 2 ^ j : ℕ) : ℝ) * t) : ℝ) : ℂ)) := by
          simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
          ring
        rw [map_mul, map_mul, hc1, hc2, hc3] at h
        exact h
      calc (-((kahaneCoeff : ℂ) * (((2 : ℝ) ^ (-(j : ℝ) / 3) : ℝ) : ℂ) *
              (Complex.exp (-(((2 ^ j : ℕ) : ℂ) * t * Complex.I)) - 1) / (2 * Complex.I))) *
            (-((kahaneCoeff : ℂ) * (((2 : ℝ) ^ (-(j : ℝ) / 3) : ℝ) : ℂ) *
              (Complex.exp (-(((2 ^ j : ℕ) : ℂ) * t * Complex.I)) - 1) / (2 * Complex.I))) *
            ((kahaneCoeff : ℂ) * (((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 3) : ℝ) : ℂ) *
              (Complex.exp (((2 ^ j + 2 ^ j : ℕ) : ℂ) * t * Complex.I) - 1) / (2 * Complex.I))
          = (kahaneCoeff : ℂ) ^ 3 *
              ((((2 : ℝ) ^ (-(j : ℝ) / 3) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(j : ℝ) / 3) : ℝ) : ℂ) *
                (((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 3) : ℝ) : ℂ)) *
              ((Complex.exp (-(((2 ^ j : ℕ) : ℂ) * t * Complex.I)) - 1) *
                (Complex.exp (-(((2 ^ j : ℕ) : ℂ) * t * Complex.I)) - 1) *
                (Complex.exp (((2 ^ j + 2 ^ j : ℕ) : ℂ) * t * Complex.I) - 1)) /
              ((2 * Complex.I) ^ 3) := by ring
        _ = (kahaneCoeff : ℂ) ^ 3 * (((2 : ℝ) ^ (-(j : ℝ) - 1 / 3) : ℝ) : ℂ) *
              (-(2 * Complex.I *
                ((Real.sin ((2 ^ j : ℕ) * t) + Real.sin ((2 ^ j : ℕ) * t) -
                  Real.sin (((2 ^ j + 2 ^ j : ℕ) : ℝ) * t) : ℝ) : ℂ))) /
              (-8 * Complex.I) := by rw [hpow_comb, hprod_conj, h2I3]
        _ = ((kahaneCoeff ^ 3 * (2 : ℝ) ^ (-(j : ℝ) - 1 / 3) *
              (2 * Real.sin ((2 : ℝ) ^ j * t) -
                Real.sin ((2 : ℝ) ^ (j + 1) * t)) : ℝ) : ℂ) / 4 := by
            rw [hsin_eq]
            push_cast
            have hI : Complex.I ≠ 0 := Complex.I_ne_zero
            field_simp [hI]
            ring
  have htriple_sum :
      (∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ p₃ ∈ S, term p₁ p₂ p₃) =
      ∑ j ∈ Finset.range L, ∑ s : Fin 2, 3 * (u j s * u j s * u (j + 1) (1 - s)) := by
    let T := Finset.range L ×ˢ (Finset.univ : Finset (Fin 2))
    let f1 : ℕ × Fin 2 → (ℕ × Fin 2) × (ℕ × Fin 2) × (ℕ × Fin 2) := fun q ↦
      ((q.1, q.2), (q.1, q.2), (q.1 + 1, 1 - q.2))
    let f2 : ℕ × Fin 2 → (ℕ × Fin 2) × (ℕ × Fin 2) × (ℕ × Fin 2) := fun q ↦
      ((q.1, q.2), (q.1 + 1, 1 - q.2), (q.1, q.2))
    let f3 : ℕ × Fin 2 → (ℕ × Fin 2) × (ℕ × Fin 2) × (ℕ × Fin 2) := fun q ↦
      ((q.1 + 1, 1 - q.2), (q.1, q.2), (q.1, q.2))
    have hf1_inj : Function.Injective f1 := fun a b h ↦ by
      have h1 := congrArg Prod.fst h
      exact Prod.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1)
    have hf2_inj : Function.Injective f2 := fun a b h ↦ by
      have h1 := congrArg Prod.fst h
      exact Prod.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1)
    have hf3_inj : Function.Injective f3 := fun a b h ↦ by
      have h1 := congrArg (fun x ↦ x.2.1) h
      exact Prod.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1)
    have hdisj12 : Disjoint (T.image f1) (T.image f2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
      have hfst : b.1 = a.1 := congrArg (fun z ↦ z.1.1) h
      have hsnd : b.1 + 1 = a.1 := congrArg (fun z ↦ z.2.1.1) h
      omega
    have hdisj13 : Disjoint (T.image f1) (T.image f3) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx3
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx3 with ⟨b, _, h⟩
      have hfst : b.1 + 1 = a.1 := congrArg (fun z ↦ z.1.1) h
      have hsnd : b.1 = a.1 := congrArg (fun z ↦ z.2.1.1) h
      omega
    have hdisj23 : Disjoint (T.image f2) (T.image f3) := by
      rw [Finset.disjoint_left]
      intro x hx2 hx3
      rcases Finset.mem_image.mp hx2 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx3 with ⟨b, _, h⟩
      have hfst : b.1 + 1 = a.1 := congrArg (fun z ↦ z.1.1) h
      have hsnd : b.1 = a.1 := congrArg (fun z ↦ z.2.2.1) h
      omega
    let R := T.image f1 ∪ (T.image f2 ∪ T.image f3)
    have hR_sub : R ⊆ S ×ˢ (S ×ˢ S) := by
      intro x hx
      simp only [R, Finset.mem_union, Finset.mem_image, T, S, Finset.mem_product,
        Finset.mem_range, Finset.mem_univ, and_true] at hx ⊢
      rcases hx with ⟨⟨j, s⟩, hj, rfl⟩ | ⟨⟨j, s⟩, hj, rfl⟩ | ⟨⟨j, s⟩, hj, rfl⟩ <;>
        exact ⟨by dsimp [f1, f2, f3]; omega, by dsimp [f1, f2, f3]; omega,
          by dsimp [f1, f2, f3]; omega⟩
    have hterm_zero : ∀ x ∈ S ×ˢ (S ×ˢ S), x ∉ R → term x.1 x.2.1 x.2.2 = 0 := by
      intro ⟨p₁, p₂, p₃⟩ hx hnotR
      dsimp [term]
      split_ifs with h0
      · exfalso
        apply hnotR
        simp only [S, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hx
        have hres : freq p₁.1 p₁.2 + freq p₂.1 p₂.2 + freq p₃.1 p₃.2 = 0 := h0
        dsimp [freq] at hres
        rcases (dyadic_three_resonance.mp hres) with
          ⟨hj12, hj3, hs12, hs3⟩ | ⟨hj13, hj2, hs13, hs2⟩ | ⟨hj23, hj1, hs23, hs1⟩
        · have hs3_eq : p₃.2 = 1 - p₁.2 := by
            rcases p₁ with ⟨j1, s1⟩; rcases p₃ with ⟨j3, s3⟩
            fin_cases s1 <;> fin_cases s3 <;> simp at hs3 ⊢
          simp only [R, Finset.mem_union, Finset.mem_image, T, Finset.mem_product,
            Finset.mem_range, Finset.mem_univ, and_true]
          left
          refine ⟨⟨p₁.1, p₁.2⟩, by omega, ?_⟩
          ext <;> simp [f1, hj12, hj3, hs12, hs3_eq]
        · have hs2_eq : p₂.2 = 1 - p₁.2 := by
            rcases p₁ with ⟨j1, s1⟩; rcases p₂ with ⟨j2, s2⟩
            fin_cases s1 <;> fin_cases s2 <;> simp at hs2 ⊢
          simp only [R, Finset.mem_union, Finset.mem_image, T, Finset.mem_product,
            Finset.mem_range, Finset.mem_univ, and_true]
          right; left
          refine ⟨⟨p₁.1, p₁.2⟩, by omega, ?_⟩
          ext <;> simp [f2, hj13, hj2, hs13, hs2_eq]
        · have hs1_eq : p₁.2 = 1 - p₂.2 := by
            rcases p₂ with ⟨j2, s2⟩; rcases p₁ with ⟨j1, s1⟩
            fin_cases s2 <;> fin_cases s1 <;> simp at hs1 ⊢
          simp only [R, Finset.mem_union, Finset.mem_image, T, Finset.mem_product,
            Finset.mem_range, Finset.mem_univ, and_true]
          right; right
          refine ⟨⟨p₂.1, p₂.2⟩, by omega, ?_⟩
          ext <;> simp [f3, hj23, hj1, hs23, hs1_eq]
      · rfl
    have hprod_sum :
        (∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ p₃ ∈ S, term p₁ p₂ p₃) =
        ∑ x ∈ S ×ˢ (S ×ˢ S), term x.1 x.2.1 x.2.2 := by
      calc (∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ p₃ ∈ S, term p₁ p₂ p₃)
          = ∑ p₁ ∈ S, ∑ y ∈ S ×ˢ S, term p₁ y.1 y.2 := by
              refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
              exact (Finset.sum_product' S S (fun p₂ p₃ ↦ term p₁ p₂ p₃)).symm
        _ = ∑ x ∈ S ×ˢ (S ×ˢ S), term x.1 x.2.1 x.2.2 :=
              (Finset.sum_product' S (S ×ˢ S) (fun p₁ y ↦ term p₁ y.1 y.2)).symm
    rw [hprod_sum, ← Finset.sum_subset hR_sub hterm_zero]
    dsimp [R]
    rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj13⟩),
      Finset.sum_union hdisj23, Finset.sum_image (fun _ _ _ _ h ↦ hf1_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hf2_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hf3_inj h)]
    have hnot_eq (s : Fin 2) : 1 - s ≠ s := by fin_cases s <;> decide
    have heval_f1 (q : ℕ × Fin 2) :
        term (f1 q).1 (f1 q).2.1 (f1 q).2.2 = u q.1 q.2 * u q.1 q.2 * u (q.1 + 1) (1 - q.2) := by
      dsimp [term, f1, freq]
      rw [ite_eq_left_iff]
      intro hne
      exfalso
      apply hne
      exact dyadic_three_resonance.mpr (Or.inl ⟨rfl, rfl, rfl, hnot_eq q.2⟩)
    have heval_f2 (q : ℕ × Fin 2) :
        term (f2 q).1 (f2 q).2.1 (f2 q).2.2 = u q.1 q.2 * u q.1 q.2 * u (q.1 + 1) (1 - q.2) := by
      dsimp only [term, f2]
      rw [show u q.1 q.2 * u q.1 q.2 * u (q.1 + 1) (1 - q.2) =
        u q.1 q.2 * u (q.1 + 1) (1 - q.2) * u q.1 q.2 by ring]
      rw [ite_eq_left_iff]
      intro hne
      exfalso
      apply hne
      dsimp only [freq]
      push_cast
      exact dyadic_three_resonance.mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hnot_eq q.2⟩))
    have heval_f3 (q : ℕ × Fin 2) :
        term (f3 q).1 (f3 q).2.1 (f3 q).2.2 = u q.1 q.2 * u q.1 q.2 * u (q.1 + 1) (1 - q.2) := by
      dsimp only [term, f3]
      rw [show u q.1 q.2 * u q.1 q.2 * u (q.1 + 1) (1 - q.2) =
        u (q.1 + 1) (1 - q.2) * u q.1 q.2 * u q.1 q.2 by ring]
      rw [ite_eq_left_iff]
      intro hne
      exfalso
      apply hne
      dsimp only [freq]
      push_cast
      exact dyadic_three_resonance.mpr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hnot_eq q.2⟩))
    simp_rw [f1, f2, f3] at heval_f1 heval_f2 heval_f3
    have hf1_eq : (∑ x ∈ T, term (f1 x).1 (f1 x).2.1 (f1 x).2.2) =
        ∑ x ∈ T, u x.1 x.2 * u x.1 x.2 * u (x.1 + 1) (1 - x.2) :=
      Finset.sum_congr rfl fun q _ ↦ heval_f1 q
    have hf2_eq : (∑ x ∈ T, term (f2 x).1 (f2 x).2.1 (f2 x).2.2) =
        ∑ x ∈ T, u x.1 x.2 * u x.1 x.2 * u (x.1 + 1) (1 - x.2) :=
      Finset.sum_congr rfl fun q _ ↦ heval_f2 q
    have hf3_eq : (∑ x ∈ T, term (f3 x).1 (f3 x).2.1 (f3 x).2.2) =
        ∑ x ∈ T, u x.1 x.2 * u x.1 x.2 * u (x.1 + 1) (1 - x.2) :=
      Finset.sum_congr rfl fun q _ ↦ heval_f3 q
    rw [hf1_eq, hf2_eq, hf3_eq]
    have hT_eq :
        (∑ x ∈ T, u x.1 x.2 * u x.1 x.2 * u (x.1 + 1) (1 - x.2)) =
        ∑ j ∈ Finset.range L, ∑ s : Fin 2, u j s * u j s * u (j + 1) (1 - s) := by
      dsimp [T]
      exact Finset.sum_product' (Finset.range L) (Finset.univ : Finset (Fin 2))
        (fun j s ↦ u j s * u j s * u (j + 1) (1 - s))
    rw [hT_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [htriple_sum]
  simp_rw [hterm_single]
  have hsum_s (j : ℕ) :
      (∑ s : Fin 2, 3 * (((kahaneCoeff ^ 3 * (2 : ℝ) ^ (-(j : ℝ) - 1 / 3) *
        (2 * Real.sin ((2 : ℝ) ^ j * t) - Real.sin ((2 : ℝ) ^ (j + 1) * t)) : ℝ) : ℂ) / 4)) =
      (((3 / 2 : ℝ) * kahaneCoeff ^ 3 * (2 : ℝ) ^ (-1 / 3 : ℝ) *
        ((2 : ℝ) ^ (-(j : ℝ)) *
          (2 * Real.sin ((2 : ℝ) ^ j * t) - Real.sin ((2 : ℝ) ^ (j + 1) * t))) : ℝ) : ℂ) := by
    rw [Fin.sum_univ_two]
    have hpow : (2 : ℝ) ^ (-(j : ℝ) - 1 / 3) = (2 : ℝ) ^ (-1 / 3 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [hpow]
    push_cast
    ring
  simp_rw [hsum_s]
  rw [← Complex.ofReal_sum]
  rw [← Finset.mul_sum]
  have htele (n : ℕ) :
      (∑ j ∈ Finset.range n,
        (2 : ℝ) ^ (-(j : ℝ)) *
          (2 * Real.sin ((2 : ℝ) ^ j * t) - Real.sin ((2 : ℝ) ^ (j + 1) * t))) =
      2 * (Real.sin t - (2 : ℝ) ^ (-(n : ℝ)) * Real.sin ((2 : ℝ) ^ n * t)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      rw [hpow]
      ring
  rw [htele L]
  have hcoeff1 := kahaneCoeff_cube_identity
  have hreal_final :
      (3 / 2 : ℝ) * kahaneCoeff ^ 3 * (2 : ℝ) ^ (-1 / 3 : ℝ) *
          (2 * (Real.sin t - (2 : ℝ) ^ (-(L : ℝ)) * Real.sin ((2 : ℝ) ^ L * t))) =
      Real.sin t - (2 : ℝ) ^ (-(L : ℝ)) * Real.sin ((2 : ℝ) ^ L * t) := by
    calc (3 / 2 : ℝ) * kahaneCoeff ^ 3 * (2 : ℝ) ^ (-1 / 3 : ℝ) *
            (2 * (Real.sin t - (2 : ℝ) ^ (-(L : ℝ)) * Real.sin ((2 : ℝ) ^ L * t)))
        = (3 * kahaneCoeff ^ 3 * (2 : ℝ) ^ (-1 / 3 : ℝ)) *
            (Real.sin t - (2 : ℝ) ^ (-(L : ℝ)) * Real.sin ((2 : ℝ) ^ L * t)) := by ring
      _ = Real.sin t - (2 : ℝ) ^ (-(L : ℝ)) * Real.sin ((2 : ℝ) ^ L * t) := by
            rw [hcoeff1, one_mul]
  exact_mod_cast hreal_final

/-- Lemma 3.3 (`lem:kahane`):
Kahane's function $\psi \in C^{0,1/3}(\mathbb{T}; \mathbb{R})$ satisfies
$\int_0^{2\pi} (\psi(x + t) - \psi(x))^3\,\frac{dx}{2\pi} = \sin t$ for every $t \in \mathbb{R}$. -/
theorem kahane_cubic_identity (t : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
      (kahaneReal (x + t) - kahaneReal x) ^ 3 = Real.sin t := by
  have hlim_rhs :
      Tendsto (fun L : ℕ ↦ Real.sin t - (2 : ℝ) ^ (-(L : ℝ)) * Real.sin ((2 : ℝ) ^ L * t))
        atTop (𝓝 (Real.sin t)) := by
    have h0 : Tendsto (fun L : ℕ ↦ (2 : ℝ) ^ (-(L : ℝ)) * Real.sin ((2 : ℝ) ^ L * t))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun L : ℕ ↦ ((1 / 2 : ℝ)) ^ L)
        (Filter.Eventually.of_forall fun L ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
      calc (2 : ℝ) ^ (-(L : ℝ)) * |Real.sin ((2 : ℝ) ^ L * t)|
          ≤ (2 : ℝ) ^ (-(L : ℝ)) * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = ((1 / 2 : ℝ)) ^ L := by
            rw [mul_one, ← Real.rpow_natCast (1 / 2 : ℝ) L,
              show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num)]
            congr 1; ring
    simpa using tendsto_const_nhds.sub h0
  have hlim_lhs :
      Tendsto (fun L : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        (kahanePartial L (x + t) - kahanePartial L x) ^ 3)
        atTop (𝓝 ((2 * Real.pi)⁻¹ * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          (kahaneReal (x + t) - kahaneReal x) ^ 3)) := by
    refine Tendsto.const_mul _ ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ : ℝ ↦ ((2 * (kahaneCoeff / (1 - lacunaryRatio)) + 1) ^ 3)) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun L ↦ ?_
      have hc := continuous_kahanePartial L
      exact (by fun_prop : Continuous fun x : ℝ ↦
        (kahanePartial L (x + t) - kahanePartial L x) ^ 3).aestronglyMeasurable
    · obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
        ((Metric.tendstoUniformly_iff.mp tendsto_kahanePartial) (1 / 2) (by norm_num))
      refine Filter.eventually_atTop.mpr ⟨N0, fun L hL ↦ ae_of_all _ fun x _ ↦ ?_⟩
      have h_yh : |kahanePartial L (x + t) - kahaneReal (x + t)| ≤ 1 / 2 := by
        have hm := hN0 L hL (x + t)
        rw [dist_comm, Real.dist_eq] at hm
        exact hm.le
      have h_y : |kahanePartial L x - kahaneReal x| ≤ 1 / 2 := by
        have hm := hN0 L hL x
        rw [dist_comm, Real.dist_eq] at hm
        exact hm.le
      have hdiff_bound :
          |kahanePartial L (x + t) - kahanePartial L x| ≤
          2 * (kahaneCoeff / (1 - lacunaryRatio)) + 1 := by
        calc |kahanePartial L (x + t) - kahanePartial L x|
            = |(kahanePartial L (x + t) - kahaneReal (x + t)) +
                (kahaneReal (x + t) - kahaneReal x) -
                (kahanePartial L x - kahaneReal x)| := by ring_nf
          _ ≤ |(kahanePartial L (x + t) - kahaneReal (x + t)) +
                (kahaneReal (x + t) - kahaneReal x)| +
                |kahanePartial L x - kahaneReal x| := abs_sub _ _
          _ ≤ |kahanePartial L (x + t) - kahaneReal (x + t)| +
                |kahaneReal (x + t) - kahaneReal x| +
                |kahanePartial L x - kahaneReal x| := by gcongr; exact abs_add_le _ _
          _ ≤ |kahanePartial L (x + t) - kahaneReal (x + t)| +
                (|kahaneReal (x + t)| + |kahaneReal x|) +
                |kahanePartial L x - kahaneReal x| := by gcongr; exact abs_sub _ _
          _ ≤ 1 / 2 + (kahaneCoeff / (1 - lacunaryRatio) + kahaneCoeff / (1 - lacunaryRatio)) +
                1 / 2 := by linarith [abs_kahaneReal_le (x + t), abs_kahaneReal_le x]
          _ = 2 * (kahaneCoeff / (1 - lacunaryRatio)) + 1 := by ring
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff_bound 3
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun x _ ↦ ?_
      have h1 := tendsto_kahanePartial.tendsto_at (x + t)
      have h2 := tendsto_kahanePartial.tendsto_at x
      exact (h1.sub h2).pow 3
  simp_rw [kahane_partial_cubic_identity] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

end Papers.arxiv_2607_25862
