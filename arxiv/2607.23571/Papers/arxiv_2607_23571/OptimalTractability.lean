module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, "Optimal Polynomial
   Tractability Exponents for the Inverse Star Discrepancy", arXiv:2607.23571,
   https://arxiv.org/abs/2607.23571. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23571.GramMatrixBound
public import Papers.arxiv_2607_23571.TractabilityDefs

import PaperLib.NumberTheory.BracketingCover.InverseBounds

/-!
# Optimal Polynomial Tractability Exponents and Regime Comparisons for Inverse Star Discrepancy

Unconditional resolution of the Novak--Woźniakowski conjecture establishing the optimal polynomial
tractability exponents $p^* = 2$ and $q^* = 1$ for the inverse star discrepancy, complete
characterization of the uniform polynomial tractability region $(p, q) \in [2, \infty) \times
[1, \infty)$ and admissible exponent intervals, two-sided polynomial-strip sandwich bounds, and
quantitative regime comparisons between the Gram-matrix polynomial-strip lower bound and the
Hinrichs--Steinerberger linear lower bound across intermediate strips, ultra-high dimensions, and
fixed dimensions.

## Main declarations

* `Papers.arxiv_2607_23571.not_hasUniformPolyInvDiscrepancyBound_of_lt_two`,
  `Papers.arxiv_2607_23571.hasUniformPolyInvDiscrepancyBound_iff_ge`,
  `Papers.arxiv_2607_23571.two_le_of_mem_admissibleAccuracyExponents`,
  `Papers.arxiv_2607_23571.admissibleAccuracyExponents_eq_Ici`,
  `Papers.arxiv_2607_23571.admissibleDimensionExponents_eq_Ici`,
  `Papers.arxiv_2607_23571.two_le_invStarAccuracyExponent`,
  `Papers.arxiv_2607_23571.invStarAccuracyExponent_eq_two`,
  `Papers.arxiv_2607_23571.optimal_polynomial_tractability_exponents`:
  refutation of uniform polynomial bounds for $p < 2$, exact tractability region
  $2 \le p \wedge 1 \le q$, admissible exponent rays $[2, \infty)$ and $[1, \infty)$, and the
  unconditional determination $p^* = 2$ and $q^* = 1$.
* `Papers.arxiv_2607_23571.exists_invStarDiscrepancy_polyStrip_sandwich`:
  two-sided bounds $\varepsilon^{-2} \lesssim n^*_\infty(\varepsilon, d) \lesssim
  \varepsilon^{-(2 + \alpha)}$ along polynomial strips $A \varepsilon^{-\alpha} \le d \le
  B \varepsilon^{-\alpha}$.
* `Papers.arxiv_2607_23571.exists_polyStrip_gram_gt_hinrichs_scale`,
  `Papers.arxiv_2607_23571.exists_highDim_hinrichs_gt_inv_sq_scale`,
  `Papers.arxiv_2607_23571.exists_fixedDim_not_in_polyStrip_and_hinrichs_lower`:
  complementary dominance of the Gram-matrix bound on intermediate strips $0 < \alpha < 1$ and of
  the Hinrichs bound in ultra-high dimensions $d \gg \varepsilon^{-1}$ and fixed dimensions.

## Source correspondence

* `Inv_Star_rev1.tex`:
  * `\label{thm:tractability-exponents}` and `\label{sec:proof-tractability}`:
    `not_hasUniformPolyInvDiscrepancyBound_of_lt_two`,
    `hasUniformPolyInvDiscrepancyBound_iff_ge`,
    `two_le_of_mem_admissibleAccuracyExponents`,
    `admissibleAccuracyExponents_eq_Ici`, `admissibleDimensionExponents_eq_Ici`,
    `two_le_invStarAccuracyExponent`, `invStarAccuracyExponent_eq_two`,
    `optimal_polynomial_tractability_exponents`.
  * `\label{rem:strip-optimality}`: `exists_invStarDiscrepancy_polyStrip_sandwich`.
  * `\label{rem:comparison-hinrichs-gram}`:
    `exists_polyStrip_gram_gt_hinrichs_scale`,
    `exists_highDim_hinrichs_gt_inv_sq_scale`,
    `exists_fixedDim_not_in_polyStrip_and_hinrichs_lower`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23571

open NumberTheory.BracketingCover Set

/-! ### 1. Optimal Polynomial Tractability Exponents ($p^* = 2$ and $q^* = 1$) -/

section OptimalExponents

/-- No uniform polynomial upper estimate holds with accuracy exponent $p < 2$: choosing
$\alpha > 0$ small enough that $p + \alpha \max(q, 0) < 2$ and evaluating along the curve
$d_\varepsilon = \lceil \varepsilon^{-\alpha} \rceil$ contradicts the polynomial-strip lower bound
of order $\varepsilon^{-2}$ for small $\varepsilon > 0$. -/
theorem not_hasUniformPolyInvDiscrepancyBound_of_lt_two {p q : ℝ} (hp : p < 2) :
    ¬ HasUniformPolyInvDiscrepancyBound p q := by
  intro h
  set q' : ℝ := max q 0
  have hq'_nn : 0 ≤ q' := le_max_right q 0
  obtain ⟨C, hC, ε₁, hε₁, hup⟩ := h.mono le_rfl (le_max_left q 0)
  have hsub_pos : 0 < 2 - p := sub_pos.mpr hp
  have hq1_pos : 0 < 2 * (q' + 1) := by positivity
  set α : ℝ := min (1 / 2) ((2 - p) / (2 * (q' + 1)))
  have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hsub_pos hq1_pos)
  have hα_le_frac : α ≤ (2 - p) / (2 * (q' + 1)) := min_le_right _ _
  have hγ_pos : 0 < 2 - (p + α * q') := by
    have h1 : α * q' < α * (q' + 1) := by nlinarith
    have h2 : α * (q' + 1) ≤ (2 - p) / 2 := by
      calc α * (q' + 1) ≤ ((2 - p) / (2 * (q' + 1))) * (q' + 1) :=
            mul_le_mul_of_nonneg_right hα_le_frac (by positivity)
        _ = (2 - p) / 2 := by
            have hne : q' + 1 ≠ 0 := by positivity
            field_simp [hne]
    linarith
  set γ : ℝ := 2 - (p + α * q')
  let m : ℕ := ⌊2 / α⌋₊ + 1
  have hm : 2 / α < (m : ℝ) := by
    dsimp only [m]
    exact_mod_cast Nat.lt_floor_add_one (2 / α)
  set ε₀ : ℝ := polyStripThreshold α 1 m
  have hε₀_pos : 0 < ε₀ := polyStripThreshold_pos hα_pos one_pos hm
  set c : ℝ := 1 / (8 * 2 * (64 : ℝ) ^ m)
  have hc_pos : 0 < c := by positivity
  set K : ℝ := C * (2 : ℝ) ^ q'
  have hK_pos : 0 < K := mul_pos hC (Real.rpow_pos_of_pos two_pos q')
  set r : ℝ := (c / (2 * K)) ^ (1 / γ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hc_pos (by positivity)) _
  set ε : ℝ := min (min ε₁ ε₀) (min (1 / 2) r)
  have hε_pos : 0 < ε := lt_min (lt_min hε₁ hε₀_pos) (lt_min (by norm_num) hr_pos)
  have hε_le_ε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_ε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_half : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_one : ε ≤ 1 := by linarith
  have hε_le_r : ε ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  set x : ℝ := ε ^ (-α)
  have hx_ge_one : 1 ≤ x :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε_pos hε_le_one (neg_nonpos.mpr hα_pos.le)
  set d : ℕ := ⌈x⌉₊
  have hd_ge_one : 1 ≤ d := by exact_mod_cast hx_ge_one.trans (Nat.le_ceil x)
  have hx_le_d : x ≤ (d : ℝ) := Nat.le_ceil x
  have hd_lo : 1 * ε ^ (-α) ≤ (d : ℝ) := by simpa [x] using hx_le_d
  have hd_hi : (d : ℝ) ≤ 2 * ε ^ (-α) := by
    have hlt : (d : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
    change (d : ℝ) ≤ 2 * x
    linarith
  have hlow := invStarDiscrepancy_polyStrip_lower_bound hα_pos one_pos (by norm_num : (1 : ℝ) ≤ 2)
    hm hε_pos hε_le_ε₀ hd_lo hd_hi
  have hlow_ε : c * ε ^ (-(2 : ℝ)) ≤ ((invStarDiscrepancy ε d).toNat : ℝ) := by
    refine (?_ : c * ε ^ (-(2 : ℝ)) ≤ c * (d : ℝ) * ε ^ (-(2 - α))).trans hlow
    calc c * ε ^ (-(2 : ℝ))
        = c * (ε ^ (-α) * ε ^ (-(2 - α))) := by
          rw [← Real.rpow_add hε_pos, show -α + -(2 - α) = -(2 : ℝ) by ring]
      _ = c * x * ε ^ (-(2 - α)) := by dsimp only [x]; ring
      _ ≤ c * (d : ℝ) * ε ^ (-(2 - α)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_le_d hc_pos.le)
            (Real.rpow_nonneg hε_pos.le _)
  have hup_ε : ((invStarDiscrepancy ε d).toNat : ℝ) ≤ K * ε ^ (-(p + α * q')) := by
    refine (hup d hd_ge_one ε hε_pos hε_le_ε₁).trans ?_
    have hd_pow : (d : ℝ) ^ q' ≤ (2 : ℝ) ^ q' * ε ^ (-(α * q')) := by
      calc (d : ℝ) ^ q' ≤ (2 * ε ^ (-α)) ^ q' :=
            Real.rpow_le_rpow (Nat.cast_nonneg d) hd_hi hq'_nn
        _ = (2 : ℝ) ^ q' * (ε ^ (-α)) ^ q' :=
            Real.mul_rpow zero_le_two (Real.rpow_nonneg hε_pos.le _)
        _ = (2 : ℝ) ^ q' * ε ^ (-(α * q')) := by
            rw [← Real.rpow_mul hε_pos.le, neg_mul]
    calc C * (d : ℝ) ^ q' * ε ^ (-p)
        ≤ C * ((2 : ℝ) ^ q' * ε ^ (-(α * q'))) * ε ^ (-p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_pow hC.le)
            (Real.rpow_nonneg hε_pos.le _)
      _ = K * (ε ^ (-(α * q')) * ε ^ (-p)) := by dsimp only [K]; ring
      _ = K * ε ^ (-(p + α * q')) := by
          rw [← Real.rpow_add hε_pos, show -(α * q') + -p = -(p + α * q') by ring]
  have hcomb : c ≤ K * ε ^ γ := by
    have hle : c * ε ^ (-(2 : ℝ)) ≤ K * ε ^ (-(p + α * q')) := hlow_ε.trans hup_ε
    have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hε_pos.le (2 : ℝ))
    have hlhs : c * ε ^ (-(2 : ℝ)) * ε ^ (2 : ℝ) = c := by
      rw [mul_assoc, ← Real.rpow_add hε_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have hrhs : K * ε ^ (-(p + α * q')) * ε ^ (2 : ℝ) = K * ε ^ γ := by
      rw [mul_assoc, ← Real.rpow_add hε_pos]
      congr 2; dsimp only [γ]; ring
    linarith
  have hγ_le : ε ^ γ ≤ c / (2 * K) := by
    calc ε ^ γ ≤ r ^ γ := Real.rpow_le_rpow hε_pos.le hε_le_r hγ_pos.le
      _ = c / (2 * K) := by
          dsimp only [r]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
  have hKγ_le : K * ε ^ γ ≤ c / 2 := by
    calc K * ε ^ γ ≤ K * (c / (2 * K)) := mul_le_mul_of_nonneg_left hγ_le hK_pos.le
      _ = c / 2 := by field_simp [hK_pos.ne']
  linarith

/-- Complete characterization of uniform polynomial upper estimates:
`HasUniformPolyInvDiscrepancyBound p q` holds if and only if $2 \le p$ and $1 \le q$. -/
theorem hasUniformPolyInvDiscrepancyBound_iff_ge {p q : ℝ} :
    HasUniformPolyInvDiscrepancyBound p q ↔ 2 ≤ p ∧ 1 ≤ q := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hp, hq⟩ ↦
    hasUniformPolyInvDiscrepancyBound_two_one.mono hp hq⟩
  · by_contra hp
    exact not_hasUniformPolyInvDiscrepancyBound_of_lt_two (lt_of_not_ge hp) h
  · by_contra hq
    exact not_hasUniformPolyInvDiscrepancyBound_of_lt_one (lt_of_not_ge hq) h

/-- Every admissible accuracy exponent satisfies $2 \le p$. -/
theorem two_le_of_mem_admissibleAccuracyExponents {p : ℝ}
    (hp : p ∈ admissibleAccuracyExponents) : 2 ≤ p := by
  rcases mem_admissibleAccuracyExponents_iff.mp hp with ⟨_, _, _, hpq⟩
  exact (hasUniformPolyInvDiscrepancyBound_iff_ge.mp hpq).1

/-- Exact characterization of the set of admissible accuracy exponents:
`admissibleAccuracyExponents = [2, ∞)`. -/
theorem admissibleAccuracyExponents_eq_Ici :
    admissibleAccuracyExponents = Set.Ici 2 := by
  ext p
  refine ⟨two_le_of_mem_admissibleAccuracyExponents, fun hp ↦ ?_⟩
  have hp2 : 2 ≤ p := hp
  exact mem_admissibleAccuracyExponents_iff.mpr
    ⟨by linarith, 1, zero_le_one, hasUniformPolyInvDiscrepancyBound_two_one.mono hp2 le_rfl⟩

/-- Exact characterization of the set of admissible dimension exponents:
`admissibleDimensionExponents = [1, ∞)`. -/
theorem admissibleDimensionExponents_eq_Ici :
    admissibleDimensionExponents = Set.Ici 1 := by
  ext q
  refine ⟨one_le_of_mem_admissibleDimensionExponents, fun hq ↦ ?_⟩
  have hq1 : 1 ≤ q := hq
  exact mem_admissibleDimensionExponents_iff.mpr
    ⟨by linarith, 2, by norm_num, hasUniformPolyInvDiscrepancyBound_two_one.mono le_rfl hq1⟩

/-- Lower bound $2 \le p^*$ on the optimal accuracy exponent. -/
theorem two_le_invStarAccuracyExponent : 2 ≤ invStarAccuracyExponent := by
  rw [invStarAccuracyExponent_def]
  exact le_csInf admissibleAccuracyExponents_nonempty fun _ hp ↦
    two_le_of_mem_admissibleAccuracyExponents hp

/-- Novak--Woźniakowski conjecture: the optimal polynomial tractability accuracy exponent for the
inverse star discrepancy is $p^* = 2$. -/
theorem invStarAccuracyExponent_eq_two : invStarAccuracyExponent = 2 :=
  le_antisymm invStarAccuracyExponent_le_two two_le_invStarAccuracyExponent

/-- Optimal polynomial tractability exponents for the inverse star discrepancy:
$p^* = 2$ and $q^* = 1$. -/
theorem optimal_polynomial_tractability_exponents :
    invStarAccuracyExponent = 2 ∧ invStarDimensionExponent = 1 :=
  ⟨invStarAccuracyExponent_eq_two, invStarDimensionExponent_eq_one⟩

end OptimalExponents

/-! ### 2. Two-Sided Polynomial-Strip Sandwich Bounds -/

section StripSandwich

/-- Two-sided polynomial-strip sandwich bounds: there exists an absolute constant
$C_{\mathrm{H}} > 0$ such that on every polynomial strip
$A \varepsilon^{-\alpha} \le d \le B \varepsilon^{-\alpha}$ with $\alpha > 0$, $0 < A \le B$,
$m > 2 / \alpha$, and $0 < \varepsilon \le \varepsilon_{\alpha, A, m}$, the inverse star
discrepancy satisfies
$\frac{A}{8 B \cdot 64^m} \varepsilon^{-2} \le n^*_\infty(\varepsilon, d) \le
C_{\mathrm{H}} B \varepsilon^{-(2 + \alpha)}$. -/
theorem exists_invStarDiscrepancy_polyStrip_sandwich :
    ∃ C_H > 0, ∀ {d m : ℕ} {α A B ε : ℝ},
      0 < α → 0 < A → A ≤ B → 2 / α < (m : ℝ) →
      0 < ε → ε ≤ polyStripThreshold α A m →
      A * ε ^ (-α) ≤ (d : ℝ) → (d : ℝ) ≤ B * ε ^ (-α) →
        (A / (8 * B * (64 : ℝ) ^ m)) * ε ^ (-(2 : ℝ)) ≤
          ((invStarDiscrepancy ε d).toNat : ℝ) ∧
        ((invStarDiscrepancy ε d).toNat : ℝ) ≤ C_H * B * ε ^ (-(2 + α)) := by
  obtain ⟨C_H, hCH_pos, hHNWW⟩ := exists_invStarDiscrepancy_le_mul_dim_div_sq
  refine ⟨C_H, hCH_pos, fun {d m α A B ε} hα hA hAB hm hε0 hε hd_lo hd_hi ↦ ⟨?_, ?_⟩⟩
  · have hB : 0 < B := lt_of_lt_of_le hA hAB
    have hlow := invStarDiscrepancy_polyStrip_lower_bound hα hA hAB hm hε0 hε hd_lo hd_hi
    refine (?_ : (A / (8 * B * (64 : ℝ) ^ m)) * ε ^ (-(2 : ℝ)) ≤
      (1 / (8 * B * (64 : ℝ) ^ m)) * (d : ℝ) * ε ^ (-(2 - α))).trans hlow
    calc (A / (8 * B * (64 : ℝ) ^ m)) * ε ^ (-(2 : ℝ))
        = (1 / (8 * B * (64 : ℝ) ^ m)) * (A * (ε ^ (-α) * ε ^ (-(2 - α)))) := by
          rw [← Real.rpow_add hε0, show -α + -(2 - α) = -(2 : ℝ) by ring]
          ring
      _ = (1 / (8 * B * (64 : ℝ) ^ m)) * (A * ε ^ (-α)) * ε ^ (-(2 - α)) := by ring
      _ ≤ (1 / (8 * B * (64 : ℝ) ^ m)) * (d : ℝ) * ε ^ (-(2 - α)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd_lo (by positivity))
            (Real.rpow_nonneg hε0.le _)
  · have hd1 : 1 ≤ d := Nat.succ_le_of_lt
      (Nat.cast_pos.mp ((mul_pos hA (Real.rpow_pos_of_pos hε0 _)).trans_le hd_lo))
    have hε_le_one : ε ≤ 1 := by
      have h1 : ε ≤ (2 : ℝ) ^ (-(m : ℝ) - 1) :=
        hε.trans (by rw [polyStripThreshold_def]; exact min_le_left _ _)
      have h2 : (2 : ℝ) ^ (-(m : ℝ) - 1) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) m])
      rw [Real.rpow_zero] at h2
      exact h1.trans h2
    refine (hHNWW d hd1 ε hε0 hε_le_one).trans ?_
    have hinv_sq : ε⁻¹ ^ 2 = ε ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hε0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        inv_pow]
    calc C_H * (d : ℝ) * ε⁻¹ ^ 2
        ≤ C_H * (B * ε ^ (-α)) * ε⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_hi hCH_pos.le) (by positivity)
      _ = C_H * B * (ε ^ (-α) * ε ^ (-(2 : ℝ))) := by rw [hinv_sq]; ring
      _ = C_H * B * ε ^ (-(2 + α)) := by
          rw [← Real.rpow_add hε0, show -α + -(2 : ℝ) = -(2 + α) by ring]

end StripSandwich

/-! ### 3. Complementarity of Gram-Matrix and Hinrichs Lower Bounds -/

section RegimeComparison

/-- Intermediate polynomial-strip regime ($0 < \alpha < 1$): for any fixed strip parameters
$0 < A \le B$, $m > 2 / \alpha$, and any constant $K \in \mathbb{R}$, for sufficiently small
$\varepsilon > 0$ and $A \varepsilon^{-\alpha} \le d \le B \varepsilon^{-\alpha}$, the Gram-matrix
lower bound strictly exceeds $K d \varepsilon^{-1}$ while bounding $n^*_\infty(\varepsilon, d)$
from below. -/
theorem exists_polyStrip_gram_gt_hinrichs_scale {α A B : ℝ} {m : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hAB : A ≤ B) (hm : 2 / α < (m : ℝ)) (K : ℝ) :
    ∃ ε₂ > 0, ε₂ ≤ polyStripThreshold α A m ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₂ → ∀ {d : ℕ},
        A * ε ^ (-α) ≤ (d : ℝ) → (d : ℝ) ≤ B * ε ^ (-α) →
          K * (d : ℝ) * ε⁻¹ < (1 / (8 * B * (64 : ℝ) ^ m)) * (d : ℝ) * ε ^ (-(2 - α)) ∧
          (1 / (8 * B * (64 : ℝ) ^ m)) * (d : ℝ) * ε ^ (-(2 - α)) ≤
            ((invStarDiscrepancy ε d).toNat : ℝ) := by
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set c_G : ℝ := 1 / (8 * B * (64 : ℝ) ^ m)
  have hcG_pos : 0 < c_G := by positivity
  set ε₁ : ℝ := polyStripThreshold α A m
  have hε₁_pos : 0 < ε₁ := polyStripThreshold_pos hα0 hA hm
  set K' : ℝ := max K 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le one_pos (le_max_right K 1)
  have hK_le_K' : K ≤ K' := le_max_left K 1
  set r : ℝ := (c_G / (2 * K')) ^ (1 / (1 - α))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hcG_pos (by positivity)) _
  refine ⟨min ε₁ r, lt_min hε₁_pos hr_pos, min_le_left _ _,
    fun {ε} hε0 hε {d} hd_lo hd_hi ↦ ⟨?_,
      invStarDiscrepancy_polyStrip_lower_bound hα0 hA hAB hm hε0
        (hε.trans (min_le_left _ _)) hd_lo hd_hi⟩⟩
  have hd_pos : 0 < (d : ℝ) := (mul_pos hA (Real.rpow_pos_of_pos hε0 _)).trans_le hd_lo
  have hε_le_r : ε ≤ r := hε.trans (min_le_right _ _)
  have hpow_le : ε ^ (1 - α) ≤ c_G / (2 * K') := by
    calc ε ^ (1 - α) ≤ r ^ (1 - α) := Real.rpow_le_rpow hε0.le hε_le_r h1α.le
      _ = c_G / (2 * K') := by
          dsimp only [r]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one]
  have hK'_mul_lt : K' * ε ^ (1 - α) < c_G := by
    have hle : K' * ε ^ (1 - α) ≤ c_G / 2 := by
      calc K' * ε ^ (1 - α) ≤ K' * (c_G / (2 * K')) :=
            mul_le_mul_of_nonneg_left hpow_le hK'_pos.le
        _ = c_G / 2 := by field_simp [hK'_pos.ne']
    linarith
  have hinv_eq : ε⁻¹ = ε ^ (1 - α) * ε ^ (-(2 - α)) := by
    rw [← Real.rpow_add hε0, show (1 - α) + -(2 - α) = -(1 : ℝ) by ring,
      Real.rpow_neg hε0.le, Real.rpow_one]
  calc K * (d : ℝ) * ε⁻¹
      ≤ K' * (d : ℝ) * ε⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le_K' hd_pos.le)
          (inv_nonneg.mpr hε0.le)
    _ = (K' * ε ^ (1 - α)) * ((d : ℝ) * ε ^ (-(2 - α))) := by rw [hinv_eq]; ring
    _ < c_G * ((d : ℝ) * ε ^ (-(2 - α))) :=
        mul_lt_mul_of_pos_right hK'_mul_lt (mul_pos hd_pos (Real.rpow_pos_of_pos hε0 _))
    _ = c_G * (d : ℝ) * ε ^ (-(2 - α)) := by ring

/-- Ultra-high-dimensional regime ($d \gg \varepsilon^{-1}$): there exist universal constants
$c_{\mathrm{H}} > 0$ and $\varepsilon_{\mathrm{H}} > 0$ such that for every $K \in \mathbb{R}$,
every $0 < \varepsilon \le \varepsilon_{\mathrm{H}}$, and every integer $d \ge 1$ satisfying
$(K / c_{\mathrm{H}}) \varepsilon^{-1} < d$, the Hinrichs lower bound strictly exceeds
$K \varepsilon^{-2}$ while bounding $n^*_\infty(\varepsilon, d)$ from below. -/
theorem exists_highDim_hinrichs_gt_inv_sq_scale :
    ∃ c_H > 0, ∃ ε_H > 0, ∀ (K : ℝ) {ε : ℝ}, 0 < ε → ε ≤ ε_H →
      ∀ {d : ℕ}, 1 ≤ d → (K / c_H) * ε⁻¹ < (d : ℝ) →
        K * ε ^ (-(2 : ℝ)) < c_H * (d : ℝ) * ε⁻¹ ∧
        c_H * (d : ℝ) * ε⁻¹ ≤ ((invStarDiscrepancy ε d).toNat : ℝ) := by
  obtain ⟨c_H, hc_H, ε_H, hε_H, hHin⟩ := exists_mul_dim_div_le_invStarDiscrepancy_toNat
  refine ⟨c_H, hc_H, ε_H, hε_H, fun K {ε} hε0 hε {d} hd hd_hi ↦ ⟨?_, hHin d hd ε hε0 hε⟩⟩
  have hmul : c_H * ((K / c_H) * ε⁻¹) * ε⁻¹ < c_H * (d : ℝ) * ε⁻¹ :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hd_hi hc_H) (inv_pos.mpr hε0)
  refine (?_ : K * ε ^ (-(2 : ℝ)) = c_H * ((K / c_H) * ε⁻¹) * ε⁻¹) ▸ hmul
  rw [Real.rpow_neg hε0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [hc_H.ne', hε0.ne']

/-- Fixed-dimension regime: there exist universal constants $c_{\mathrm{H}} > 0$ and
$\varepsilon_{\mathrm{H}} > 0$ such that for every fixed dimension $d \ge 1$ and any strip
parameters $\alpha > 0$ and $A > 0$, for all sufficiently small $\varepsilon > 0$ the pair
$(d, \varepsilon)$ leaves the strip $A \varepsilon^{-\alpha} \le d$ while the Hinrichs lower bound
$c_{\mathrm{H}} d \varepsilon^{-1} \le n^*_\infty(\varepsilon, d)$ remains valid. -/
theorem exists_fixedDim_not_in_polyStrip_and_hinrichs_lower :
    ∃ c_H > 0, ∃ ε_H > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α A : ℝ}, 0 < α → 0 < A →
      ∃ ε₂ > 0, ε₂ ≤ ε_H ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₂ →
        ¬ (A * ε ^ (-α) ≤ (d : ℝ)) ∧
        c_H * (d : ℝ) * ε⁻¹ ≤ ((invStarDiscrepancy ε d).toNat : ℝ) := by
  obtain ⟨c_H, hc_H, ε_H, hε_H, hHin⟩ := exists_mul_dim_div_le_invStarDiscrepancy_toNat
  refine ⟨c_H, hc_H, ε_H, hε_H, fun {d} hd {α A} hα hA ↦ ?_⟩
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  set r : ℝ := (A / (2 * (d : ℝ))) ^ (1 / α)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hA (by positivity)) _
  refine ⟨min ε_H r, lt_min hε_H hr_pos, min_le_left _ _,
    fun {ε} hε0 hε ↦ ⟨?_, hHin d hd ε hε0 (hε.trans (min_le_left _ _))⟩⟩
  have hε_le_r : ε ≤ r := hε.trans (min_le_right _ _)
  have hpow_le : ε ^ α ≤ A / (2 * (d : ℝ)) := by
    calc ε ^ α ≤ r ^ α := Real.rpow_le_rpow hε0.le hε_le_r hα.le
      _ = A / (2 * (d : ℝ)) := by
          dsimp only [r]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  have hd_mul_lt : (d : ℝ) * ε ^ α < A := by
    have hle : (d : ℝ) * ε ^ α ≤ A / 2 := by
      calc (d : ℝ) * ε ^ α ≤ (d : ℝ) * (A / (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow_le hd_pos.le
        _ = A / 2 := by field_simp [hd_pos.ne']
    linarith
  have hd_lt : (d : ℝ) < A * ε ^ (-α) := by
    calc (d : ℝ) = ((d : ℝ) * ε ^ α) * ε ^ (-α) := by
          rw [mul_assoc, ← Real.rpow_add hε0, add_neg_cancel, Real.rpow_zero, mul_one]
      _ < A * ε ^ (-α) := mul_lt_mul_of_pos_right hd_mul_lt (Real.rpow_pos_of_pos hε0 _)
  exact not_le_of_gt hd_lt

end RegimeComparison

end Papers.arxiv_2607_23571
