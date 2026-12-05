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

public import PaperLib.NumberTheory.BracketingCover.Discrepancy

import PaperLib.NumberTheory.BracketingCover.InverseBounds

/-!
# Polynomial Tractability Exponents and Fixed-Dimensional Obstructions for Inverse Star Discrepancy

Uniform polynomial upper estimates $n^*_\infty(\varepsilon, d) \le C d^q \varepsilon^{-p}$ for the
inverse star discrepancy, sets of admissible accuracy and dimension exponents, optimal polynomial
tractability exponents $p^*$ and $q^*$, unconditional proof that $q^* = 1$ from the
Heinrich--Novak--Wasilkowski--Woźniakowski upper bound and the Hinrichs--Steinerberger lower bound,
and unconditional fixed-dimensional $o(\varepsilon^{-2})$ and pointwise-lower-bound obstructions
from Hammersley point sets.

## Main declarations

* `Papers.arxiv_2607_23571.HasUniformPolyInvDiscrepancyBound`,
  `Papers.arxiv_2607_23571.hasUniformPolyInvDiscrepancyBound_def`,
  `Papers.arxiv_2607_23571.hasUniformPolyInvDiscrepancyBound_iff`,
  `Papers.arxiv_2607_23571.HasUniformPolyInvDiscrepancyBound.mono`,
  `Papers.arxiv_2607_23571.hasUniformPolyInvDiscrepancyBound_two_one`:
  uniform polynomial inverse star discrepancy upper estimates and the unconditional
  $(p, q) = (2, 1)$ bound.
* `Papers.arxiv_2607_23571.admissibleAccuracyExponents`,
  `Papers.arxiv_2607_23571.admissibleAccuracyExponents_def`,
  `Papers.arxiv_2607_23571.mem_admissibleAccuracyExponents_iff`,
  `Papers.arxiv_2607_23571.bddBelow_admissibleAccuracyExponents`,
  `Papers.arxiv_2607_23571.two_mem_admissibleAccuracyExponents`,
  `Papers.arxiv_2607_23571.admissibleAccuracyExponents_nonempty`,
  `Papers.arxiv_2607_23571.invStarAccuracyExponent`,
  `Papers.arxiv_2607_23571.invStarAccuracyExponent_def`,
  `Papers.arxiv_2607_23571.invStarAccuracyExponent_le_of_mem`,
  `Papers.arxiv_2607_23571.invStarAccuracyExponent_le_two`,
  `Papers.arxiv_2607_23571.invStarAccuracyExponent_nonneg`:
  admissible accuracy exponents and the optimal accuracy exponent $p^*$.
* `Papers.arxiv_2607_23571.admissibleDimensionExponents`,
  `Papers.arxiv_2607_23571.admissibleDimensionExponents_def`,
  `Papers.arxiv_2607_23571.mem_admissibleDimensionExponents_iff`,
  `Papers.arxiv_2607_23571.bddBelow_admissibleDimensionExponents`,
  `Papers.arxiv_2607_23571.one_mem_admissibleDimensionExponents`,
  `Papers.arxiv_2607_23571.admissibleDimensionExponents_nonempty`,
  `Papers.arxiv_2607_23571.invStarDimensionExponent`,
  `Papers.arxiv_2607_23571.invStarDimensionExponent_def`,
  `Papers.arxiv_2607_23571.invStarDimensionExponent_le_of_mem`,
  `Papers.arxiv_2607_23571.invStarDimensionExponent_le_one`,
  `Papers.arxiv_2607_23571.invStarDimensionExponent_nonneg`:
  admissible dimension exponents and the optimal dimension exponent $q^*$.
* `Papers.arxiv_2607_23571.not_hasUniformPolyInvDiscrepancyBound_of_lt_one`,
  `Papers.arxiv_2607_23571.one_le_of_mem_admissibleDimensionExponents`,
  `Papers.arxiv_2607_23571.one_le_invStarDimensionExponent`,
  `Papers.arxiv_2607_23571.invStarDimensionExponent_eq_one`:
  unconditional determination $q^* = 1$ of the optimal dimension exponent.
* `Papers.arxiv_2607_23571.tendsto_invStarDiscrepancy_div_inv_sq_nhdsWithin_zero`,
  `Papers.arxiv_2607_23571.isLittleO_invStarDiscrepancy_inv_sq`,
  `Papers.arxiv_2607_23571.not_exists_fixed_dim_inv_sq_lower_bound`,
  `Papers.arxiv_2607_23571.not_exists_pointwise_dim_mul_inv_sq_lower_bound`:
  fixed-dimensional $o(\varepsilon^{-2})$ asymptotics and refutation of pointwise
  $d \varepsilon^{-2}$ lower bounds.

## Source correspondence

* `Inv_Star_rev1.tex`:
  * `\label{eq:HNWW-upper-intro}` and `\label{eq:intro-hypothetical-upper}`:
    `HasUniformPolyInvDiscrepancyBound`, `HasUniformPolyInvDiscrepancyBound.mono`,
    `hasUniformPolyInvDiscrepancyBound_two_one`, `admissibleAccuracyExponents`,
    `invStarAccuracyExponent`, `admissibleDimensionExponents`, `invStarDimensionExponent`.
  * `\label{eq:Hinrichs-lower-intro}` and `\label{thm:tractability-exponents}` ($q^* = 1$):
    `not_hasUniformPolyInvDiscrepancyBound_of_lt_one`,
    `one_le_of_mem_admissibleDimensionExponents`, `one_le_invStarDimensionExponent`,
    `invStarDimensionExponent_eq_one`.
  * `\label{rem:fixed-d-obstruction}`:
    `tendsto_invStarDiscrepancy_div_inv_sq_nhdsWithin_zero`,
    `isLittleO_invStarDiscrepancy_inv_sq`, `not_exists_fixed_dim_inv_sq_lower_bound`,
    `not_exists_pointwise_dim_mul_inv_sq_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23571

open Filter NumberTheory.BracketingCover Set

/-! ### 1. Uniform Polynomial Upper Estimates -/

section UniformPolyBound

/-- Uniform polynomial upper estimate for the inverse star discrepancy: there exist constants
$C > 0$ and $\varepsilon_1 > 0$ such that
$n^*_\infty(\varepsilon, d) \le C d^q \varepsilon^{-p}$ for all integers $d \ge 1$ and all
$0 < \varepsilon \le \varepsilon_1$. -/
def HasUniformPolyInvDiscrepancyBound (p q : ℝ) : Prop :=
  ∃ C > 0, ∃ ε₁ > 0, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
    ((invStarDiscrepancy ε d).toNat : ℝ) ≤ C * (d : ℝ) ^ q * ε ^ (-p)

/-- Definitional equality for `HasUniformPolyInvDiscrepancyBound`. -/
theorem hasUniformPolyInvDiscrepancyBound_def (p q : ℝ) :
    HasUniformPolyInvDiscrepancyBound p q =
      (∃ C > 0, ∃ ε₁ > 0, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
        ((invStarDiscrepancy ε d).toNat : ℝ) ≤ C * (d : ℝ) ^ q * ε ^ (-p)) := rfl

/-- Characterization of `HasUniformPolyInvDiscrepancyBound`. -/
@[simp, grind =]
theorem hasUniformPolyInvDiscrepancyBound_iff (p q : ℝ) :
    HasUniformPolyInvDiscrepancyBound p q ↔
      ∃ C > 0, ∃ ε₁ > 0, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
        ((invStarDiscrepancy ε d).toNat : ℝ) ≤ C * (d : ℝ) ^ q * ε ^ (-p) := Iff.rfl

/-- Monotonicity of `HasUniformPolyInvDiscrepancyBound` in both exponents: increasing either the
accuracy exponent $p$ or the dimension exponent $q$ preserves uniform polynomial upper bounds. -/
theorem HasUniformPolyInvDiscrepancyBound.mono {p₁ p₂ q₁ q₂ : ℝ}
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) (h : HasUniformPolyInvDiscrepancyBound p₁ q₁) :
    HasUniformPolyInvDiscrepancyBound p₂ q₂ := by
  obtain ⟨C, hC, ε₁, hε₁, hbound⟩ := h
  refine ⟨C, hC, min ε₁ 1, lt_min hε₁ one_pos, fun d hd ε hε hε_min ↦ ?_⟩
  have hε_le_ε₁ : ε ≤ ε₁ := hε_min.trans (min_le_left ε₁ 1)
  have hε_le_one : ε ≤ 1 := hε_min.trans (min_le_right ε₁ 1)
  have hd_ge_one : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hd_pow : (d : ℝ) ^ q₁ ≤ (d : ℝ) ^ q₂ :=
    Real.rpow_le_rpow_of_exponent_le hd_ge_one hq
  have hε_pow : ε ^ (-p₁) ≤ ε ^ (-p₂) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε_le_one (neg_le_neg hp)
  have hd_pos : 0 ≤ (d : ℝ) ^ q₁ := Real.rpow_nonneg (Nat.cast_nonneg d) q₁
  have hε_pos : 0 ≤ ε ^ (-p₂) := Real.rpow_nonneg hε.le (-p₂)
  refine (hbound d hd ε hε hε_le_ε₁).trans ?_
  calc C * (d : ℝ) ^ q₁ * ε ^ (-p₁)
      ≤ C * (d : ℝ) ^ q₁ * ε ^ (-p₂) :=
        mul_le_mul_of_nonneg_left hε_pow (mul_nonneg hC.le hd_pos)
    _ ≤ C * (d : ℝ) ^ q₂ * ε ^ (-p₂) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_pow hC.le) hε_pos

/-- Unconditional Heinrich--Novak--Wasilkowski--Woźniakowski polynomial tractability upper bound:
the inverse star discrepancy satisfies a uniform polynomial upper estimate with accuracy exponent
$p = 2$ and dimension exponent $q = 1$. -/
theorem hasUniformPolyInvDiscrepancyBound_two_one :
    HasUniformPolyInvDiscrepancyBound 2 1 := by
  obtain ⟨C, hC, hbound⟩ := exists_invStarDiscrepancy_le_mul_dim_div_sq
  refine ⟨C, hC, 1, one_pos, fun d hd ε hε hε1 ↦ ?_⟩
  refine (hbound d hd ε hε hε1).trans_eq ?_
  have hε_pow : ε⁻¹ ^ 2 = ε ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hε.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  rw [Real.rpow_one, hε_pow]

end UniformPolyBound

/-! ### 2. Admissible Exponent Sets and Optimal Tractability Exponents -/

section TractabilityExponents

/-- Set of admissible accuracy exponents $p \ge 0$ for which $n^*_\infty(\varepsilon, d)$ admits a
uniform polynomial upper bound $C d^q \varepsilon^{-p}$ for some dimension exponent $q \ge 0$. -/
def admissibleAccuracyExponents : Set ℝ :=
  {p : ℝ | 0 ≤ p ∧ ∃ q ≥ 0, HasUniformPolyInvDiscrepancyBound p q}

/-- Definitional equality for `admissibleAccuracyExponents`. -/
theorem admissibleAccuracyExponents_def :
    admissibleAccuracyExponents =
      {p : ℝ | 0 ≤ p ∧ ∃ q ≥ 0, HasUniformPolyInvDiscrepancyBound p q} := rfl

/-- Membership characterization for `admissibleAccuracyExponents`. -/
@[simp, grind =]
theorem mem_admissibleAccuracyExponents_iff {p : ℝ} :
    p ∈ admissibleAccuracyExponents ↔
      0 ≤ p ∧ ∃ q ≥ 0, HasUniformPolyInvDiscrepancyBound p q := Iff.rfl

/-- `admissibleAccuracyExponents` is bounded below by $0$. -/
theorem bddBelow_admissibleAccuracyExponents : BddBelow admissibleAccuracyExponents :=
  ⟨0, fun _ hp ↦ hp.1⟩

/-- The accuracy exponent $2$ belongs to `admissibleAccuracyExponents`. -/
theorem two_mem_admissibleAccuracyExponents : (2 : ℝ) ∈ admissibleAccuracyExponents :=
  ⟨by norm_num, 1, zero_le_one, hasUniformPolyInvDiscrepancyBound_two_one⟩

/-- `admissibleAccuracyExponents` is nonempty. -/
theorem admissibleAccuracyExponents_nonempty : admissibleAccuracyExponents.Nonempty :=
  ⟨2, two_mem_admissibleAccuracyExponents⟩

/-- Optimal polynomial tractability accuracy exponent $p^*$ for the inverse star discrepancy,
defined as the infimum of `admissibleAccuracyExponents`. -/
noncomputable def invStarAccuracyExponent : ℝ := sInf admissibleAccuracyExponents

/-- Definitional equality for `invStarAccuracyExponent`. -/
theorem invStarAccuracyExponent_def :
    invStarAccuracyExponent = sInf admissibleAccuracyExponents := rfl

/-- Every admissible accuracy exponent is an upper bound for `invStarAccuracyExponent`. -/
theorem invStarAccuracyExponent_le_of_mem {p : ℝ} (hp : p ∈ admissibleAccuracyExponents) :
    invStarAccuracyExponent ≤ p :=
  csInf_le bddBelow_admissibleAccuracyExponents hp

/-- Upper bound $p^* \le 2$ on the optimal accuracy exponent. -/
theorem invStarAccuracyExponent_le_two : invStarAccuracyExponent ≤ 2 :=
  invStarAccuracyExponent_le_of_mem two_mem_admissibleAccuracyExponents

/-- Nonnegativity $0 \le p^*$ of the optimal accuracy exponent. -/
theorem invStarAccuracyExponent_nonneg : 0 ≤ invStarAccuracyExponent :=
  le_csInf admissibleAccuracyExponents_nonempty fun _ hp ↦ hp.1

/-- Set of admissible dimension exponents $q \ge 0$ for which $n^*_\infty(\varepsilon, d)$ admits a
uniform polynomial upper bound $C d^q \varepsilon^{-p}$ for some accuracy exponent $p \ge 0$. -/
def admissibleDimensionExponents : Set ℝ :=
  {q : ℝ | 0 ≤ q ∧ ∃ p ≥ 0, HasUniformPolyInvDiscrepancyBound p q}

/-- Definitional equality for `admissibleDimensionExponents`. -/
theorem admissibleDimensionExponents_def :
    admissibleDimensionExponents =
      {q : ℝ | 0 ≤ q ∧ ∃ p ≥ 0, HasUniformPolyInvDiscrepancyBound p q} := rfl

/-- Membership characterization for `admissibleDimensionExponents`. -/
@[simp, grind =]
theorem mem_admissibleDimensionExponents_iff {q : ℝ} :
    q ∈ admissibleDimensionExponents ↔
      0 ≤ q ∧ ∃ p ≥ 0, HasUniformPolyInvDiscrepancyBound p q := Iff.rfl

/-- `admissibleDimensionExponents` is bounded below by $0$. -/
theorem bddBelow_admissibleDimensionExponents : BddBelow admissibleDimensionExponents :=
  ⟨0, fun _ hq ↦ hq.1⟩

/-- The dimension exponent $1$ belongs to `admissibleDimensionExponents`. -/
theorem one_mem_admissibleDimensionExponents : (1 : ℝ) ∈ admissibleDimensionExponents :=
  ⟨zero_le_one, 2, by norm_num, hasUniformPolyInvDiscrepancyBound_two_one⟩

/-- `admissibleDimensionExponents` is nonempty. -/
theorem admissibleDimensionExponents_nonempty : admissibleDimensionExponents.Nonempty :=
  ⟨1, one_mem_admissibleDimensionExponents⟩

/-- Optimal polynomial tractability dimension exponent $q^*$ for the inverse star discrepancy,
defined as the infimum of `admissibleDimensionExponents`. -/
noncomputable def invStarDimensionExponent : ℝ := sInf admissibleDimensionExponents

/-- Definitional equality for `invStarDimensionExponent`. -/
theorem invStarDimensionExponent_def :
    invStarDimensionExponent = sInf admissibleDimensionExponents := rfl

/-- Every admissible dimension exponent is an upper bound for `invStarDimensionExponent`. -/
theorem invStarDimensionExponent_le_of_mem {q : ℝ} (hq : q ∈ admissibleDimensionExponents) :
    invStarDimensionExponent ≤ q :=
  csInf_le bddBelow_admissibleDimensionExponents hq

/-- Upper bound $q^* \le 1$ on the optimal dimension exponent. -/
theorem invStarDimensionExponent_le_one : invStarDimensionExponent ≤ 1 :=
  invStarDimensionExponent_le_of_mem one_mem_admissibleDimensionExponents

/-- Nonnegativity $0 \le q^*$ of the optimal dimension exponent. -/
theorem invStarDimensionExponent_nonneg : 0 ≤ invStarDimensionExponent :=
  le_csInf admissibleDimensionExponents_nonempty fun _ hq ↦ hq.1

end TractabilityExponents

/-! ### 3. Unconditional Optimal Dimension Exponent $q^* = 1$ -/

section OptimalDimensionExponent

/-- No uniform polynomial upper estimate holds with dimension exponent $q < 1$: fixing a small
accuracy $\varepsilon > 0$ and comparing against the unconditional linear dimension lower bound
forces $(d : \mathbb{R})^{1 - q}$ to remain bounded for all $d \ge 1$, a contradiction as
$d \to \infty$. -/
theorem not_hasUniformPolyInvDiscrepancyBound_of_lt_one {p q : ℝ} (hq : q < 1) :
    ¬ HasUniformPolyInvDiscrepancyBound p q := by
  rintro ⟨C, hC, ε₁, hε₁, hup⟩
  obtain ⟨c, hc, ε₀, hε₀, hlow⟩ := exists_mul_dim_div_le_invStarDiscrepancy_toNat
  set ε : ℝ := min ε₁ ε₀
  have hε_pos : 0 < ε := lt_min hε₁ hε₀
  have hε_le_ε₁ : ε ≤ ε₁ := min_le_left ε₁ ε₀
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_right ε₁ ε₀
  have hsub_pos : 0 < 1 - q := sub_pos.mpr hq
  have hden_pos : 0 < c * ε⁻¹ := mul_pos hc (inv_pos.mpr hε_pos)
  set M : ℝ := C * ε ^ (-p) / (c * ε⁻¹)
  have hM_pos : 0 < M := div_pos (mul_pos hC (Real.rpow_pos_of_pos hε_pos (-p))) hden_pos
  set B : ℝ := max 1 (M + 1)
  have hB_ge_one : 1 ≤ B := le_max_left 1 (M + 1)
  have hM_lt_B : M < B := lt_of_lt_of_le (lt_add_one M) (le_max_right 1 (M + 1))
  set x : ℝ := B ^ (1 - q)⁻¹
  have hx_ge_one : 1 ≤ x := Real.one_le_rpow hB_ge_one (inv_nonneg.mpr hsub_pos.le)
  set d : ℕ := ⌈x⌉₊
  have hd_ge_one : 1 ≤ d := by exact_mod_cast hx_ge_one.trans (Nat.le_ceil x)
  have hx_le_d : x ≤ (d : ℝ) := Nat.le_ceil x
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_ge_one
  have hcomb : c * (d : ℝ) * ε⁻¹ ≤ C * (d : ℝ) ^ q * ε ^ (-p) :=
    (hlow d hd_ge_one ε hε_pos hε_le_ε₀).trans (hup d hd_ge_one ε hε_pos hε_le_ε₁)
  have hd_rpow_le : (d : ℝ) ^ (1 - q) ≤ M := by
    rw [le_div_iff₀ hden_pos]
    have hsplit : (d : ℝ) ^ (1 - q) * (c * ε⁻¹) = c * (d : ℝ) * ε⁻¹ * (d : ℝ) ^ (-q) := by
      rw [show 1 - q = (1 : ℝ) + (-q) by ring, Real.rpow_add hd_pos, Real.rpow_one]
      ring
    have hcancel : C * ε ^ (-p) = C * (d : ℝ) ^ q * ε ^ (-p) * (d : ℝ) ^ (-q) := by
      have hmul : (d : ℝ) ^ q * (d : ℝ) ^ (-q) = 1 := by
        rw [← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero]
      calc C * ε ^ (-p) = C * ((d : ℝ) ^ q * (d : ℝ) ^ (-q)) * ε ^ (-p) := by rw [hmul, mul_one]
        _ = C * (d : ℝ) ^ q * ε ^ (-p) * (d : ℝ) ^ (-q) := by ring
    rw [hsplit, hcancel]
    exact mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hd_pos.le (-q))
  have hB_le_d : B ≤ (d : ℝ) ^ (1 - q) := by
    have hx_pow : x ^ (1 - q) = B := by
      dsimp only [x]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hsub_pos.ne', Real.rpow_one]
    calc B = x ^ (1 - q) := hx_pow.symm
      _ ≤ (d : ℝ) ^ (1 - q) := Real.rpow_le_rpow (by positivity) hx_le_d hsub_pos.le
  linarith

/-- Every admissible dimension exponent satisfies $1 \le q$. -/
theorem one_le_of_mem_admissibleDimensionExponents {q : ℝ}
    (hq : q ∈ admissibleDimensionExponents) : 1 ≤ q := by
  rcases hq with ⟨_, _, _, hpq⟩
  by_contra hlt
  exact not_hasUniformPolyInvDiscrepancyBound_of_lt_one (lt_of_not_ge hlt) hpq

/-- Lower bound $1 \le q^*$ on the optimal dimension exponent. -/
theorem one_le_invStarDimensionExponent : 1 ≤ invStarDimensionExponent :=
  le_csInf admissibleDimensionExponents_nonempty fun _ hq ↦
    one_le_of_mem_admissibleDimensionExponents hq

/-- The optimal polynomial tractability dimension exponent for the inverse star discrepancy is
$q^* = 1$. -/
theorem invStarDimensionExponent_eq_one : invStarDimensionExponent = 1 :=
  le_antisymm invStarDimensionExponent_le_one one_le_invStarDimensionExponent

end OptimalDimensionExponent

/-! ### 4. Fixed-Dimensional Hammersley Obstruction -/

section FixedDimensionObstruction

/-- For every fixed dimension $d \in \mathbb{N}$, the ratio
$n^*_\infty(\varepsilon, d) / \varepsilon^{-2}$ tends to $0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_invStarDiscrepancy_div_inv_sq_nhdsWithin_zero (d : ℕ) :
    Filter.Tendsto (fun ε : ℝ ↦ ((invStarDiscrepancy ε d).toNat : ℝ) / ε⁻¹ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨C, hC, ε₀, hε₀, hham⟩ := exists_invStarDiscrepancy_le_mul_inv_mul_log_pow d
  set m : ℕ := d - 1
  set k : ℝ := max 1 (m : ℝ)
  have hk_ge_one : 1 ≤ k := le_max_left 1 (m : ℝ)
  have hm_le_k : (m : ℝ) ≤ k := le_max_right 1 (m : ℝ)
  have h2k_pos : 0 < 2 * k := by positivity
  set K : ℝ := C * (2 * k) ^ m
  have hupper_tendsto : Filter.Tendsto (fun ε : ℝ ↦ K * Real.sqrt ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Filter.Tendsto (fun ε : ℝ ↦ K * Real.sqrt ε) (nhds 0) (nhds (K * Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).const_mul K
    rw [Real.sqrt_zero, mul_zero] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hmem : Set.Ioc 0 (min ε₀ 1) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioc_mem_nhdsGT (lt_min hε₀ one_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · refine Filter.eventually_of_mem hmem fun ε _ ↦ ?_
    positivity
  · refine Filter.eventually_of_mem hmem fun ε hε_mem ↦ ?_
    have hε : 0 < ε := hε_mem.1
    have hε_le_ε₀ : ε ≤ ε₀ := hε_mem.2.trans (min_le_left ε₀ 1)
    have hε_le_one : ε ≤ 1 := hε_mem.2.trans (min_le_right ε₀ 1)
    set u : ℝ := ε⁻¹
    have hu_ge_one : 1 ≤ u := (one_le_inv₀ hε).mpr hε_le_one
    have hu_pos : 0 < u := inv_pos.mpr hε
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu_ge_one
    have h1log_le : 1 + Real.log u ≤ 2 * k * u ^ (1 / (2 * k)) := by
      have hrpow_pos : 0 < u ^ (1 / (2 * k)) := Real.rpow_pos_of_pos hu_pos _
      have hlog_rpow := Real.log_le_sub_one_of_pos hrpow_pos
      rw [Real.log_rpow hu_pos, div_mul_eq_mul_div, one_mul, div_le_iff₀ h2k_pos] at hlog_rpow
      nlinarith
    have hpow_le : (1 + Real.log u) ^ m ≤ (2 * k) ^ m * Real.sqrt u := by
      have h1 : (1 + Real.log u) ^ m ≤ (2 * k * u ^ (1 / (2 * k))) ^ m :=
        pow_le_pow_left₀ (by positivity) h1log_le m
      rw [mul_pow] at h1
      have h2 : (u ^ (1 / (2 * k))) ^ m ≤ Real.sqrt u := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, Real.sqrt_eq_rpow]
        refine Real.rpow_le_rpow_of_exponent_le hu_ge_one ?_
        rw [one_div, inv_mul_le_iff₀ h2k_pos]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hnum_le : ((invStarDiscrepancy ε d).toNat : ℝ) ≤ K * u * Real.sqrt u := by
      calc ((invStarDiscrepancy ε d).toNat : ℝ)
          ≤ C * u * (1 + Real.log u) ^ m := hham ε hε hε_le_ε₀
        _ ≤ C * u * ((2 * k) ^ m * Real.sqrt u) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = K * u * Real.sqrt u := by dsimp only [K]; ring
    refine (div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq ?_
    have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hsqrt_u : Real.sqrt u = (Real.sqrt ε)⁻¹ := Real.sqrt_inv ε
    have hsq_s : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    rw [hsqrt_u]
    dsimp only [u]
    field_simp [hε.ne', hs_pos.ne']
    rw [hsq_s]

/-- For every fixed dimension $d \in \mathbb{N}$, the inverse star discrepancy satisfies
$n^*_\infty(\varepsilon, d) = o(\varepsilon^{-2})$ as $\varepsilon \to 0^+$. -/
theorem isLittleO_invStarDiscrepancy_inv_sq (d : ℕ) :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε : ℝ ↦ ((invStarDiscrepancy ε d).toNat : ℝ))
      (fun ε : ℝ ↦ ε⁻¹ ^ 2) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
    (tendsto_invStarDiscrepancy_div_inv_sq_nhdsWithin_zero d)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) hzero
  exact absurd hzero (pow_ne_zero 2 (inv_ne_zero hε.ne'))

/-- Fixed-dimensional obstruction: for every fixed dimension $d \in \mathbb{N}$, there do not exist
constants $c > 0$ and $\varepsilon_0 > 0$ such that
$c \varepsilon^{-2} \le n^*_\infty(\varepsilon, d)$ for all $0 < \varepsilon \le \varepsilon_0$. -/
theorem not_exists_fixed_dim_inv_sq_lower_bound (d : ℕ) :
    ¬ ∃ c > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c * ε⁻¹ ^ 2 ≤ ((invStarDiscrepancy ε d).toNat : ℝ) := by
  rintro ⟨c, hc, ε₀, hε₀, hlow⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_invStarDiscrepancy_div_inv_sq_nhdsWithin_zero d) c hc
  set ε : ℝ := min ε₀ (r / 2)
  have hε_pos : 0 < ε := lt_min hε₀ (half_pos hr_pos)
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left ε₀ (r / 2)
  have hε_lt_r : dist ε 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    linarith [min_le_right ε₀ (r / 2)]
  have hlt : ((invStarDiscrepancy ε d).toNat : ℝ) / ε⁻¹ ^ 2 < c := by
    have hdist := hr hε_pos hε_lt_r
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hge : c ≤ ((invStarDiscrepancy ε d).toNat : ℝ) / ε⁻¹ ^ 2 :=
    (le_div_iff₀ (pow_pos (inv_pos.mpr hε_pos) 2)).mpr (hlow ε hε_pos hε_le_ε₀)
  exact hlt.not_ge hge

/-- Pointwise obstruction: there do not exist constants $c > 0$ and $\varepsilon_0 > 0$ such that
$c d \varepsilon^{-2} \le n^*_\infty(\varepsilon, d)$ holds simultaneously for all $d \ge 1$ and
all $0 < \varepsilon \le \varepsilon_0$. -/
theorem not_exists_pointwise_dim_mul_inv_sq_lower_bound :
    ¬ ∃ c > 0, ∃ ε₀ > 0, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c * (d : ℝ) * ε⁻¹ ^ 2 ≤ ((invStarDiscrepancy ε d).toNat : ℝ) := by
  rintro ⟨c, hc, ε₀, hε₀, hlow⟩
  exact not_exists_fixed_dim_inv_sq_lower_bound 1
    ⟨c, hc, ε₀, hε₀, fun ε hε hε₀' ↦ by simpa using hlow 1 le_rfl ε hε hε₀'⟩

end FixedDimensionObstruction

end Papers.arxiv_2607_23571
