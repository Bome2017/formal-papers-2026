module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven E. Landsburg, "Some Integer Sequences Arising From Game Theory", arXiv:2607.17102v1 (2026),
https://arxiv.org/abs/2607.17102. Original paper copyright (c) 2026 Steven E. Landsburg, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_17102/README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2607_17102.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Papers.arxiv_2607_17102.SimpleProtocols

/-!
# Diagonal Generating Series and Cauchy Residue Formulas (`arXiv:2607.17102v1`, Section 3)

This module formalizes Section 3 ("Asymptotics") of Steven E. Landsburg,
*Some Integer Sequences Arising From Game Theory* (`arXiv:2607.17102v1`,
`vercounts-arxiv.tex`). It defines the diagonal $t$-numbers
$g(k, j) = t(k + j, j)$ and their generating functions $G_k(y) = \sum_{j=0}^\infty g(k, j) y^j$,
proves the symmetry $g(k, j) = g(-k, j + k)$ and Laurent expansion
$T(x, y / x) = \sum_{k=-\infty}^\infty x^k G_k(y)$, introduces $Q(y)$, $S(y) = \sqrt{Q(y)}$,
$A(y)$, and $M(y) = (A(y) - S(y)) / (2 y^2)$, and evaluates $G_0$, $G_{-k}$, and $G_k$ via
Cauchy's integral formula on a small circle around the origin.

## Main declarations

- `Papers.«arxiv-2607.17102».gDiag`: diagonal $t$-number $g(k, j) = t_{\mathbb{Z}}(k + j, j)$.
- `Papers.«arxiv-2607.17102».diagSeries`: complex diagonal generating function $G_k(y)$.
- `Papers.«arxiv-2607.17102».tComplex`, `Papers.«arxiv-2607.17102».tComplex_rational`: bivariate
  generating function $T(x, y)$ and its rational formula
  $(1 + x)(1 + y) / (1 - xy(2 + x + y + xy))$.
- `Papers.«arxiv-2607.17102».gDiag_neg`, `Papers.«arxiv-2607.17102».diagSeries_eq_div_zpow`,
  `Papers.«arxiv-2607.17102».diagSeries_eq_div_pow`,
  `Papers.«arxiv-2607.17102».tComplex_div_eq_tsum_diagSeries`: Proposition 3.2(a)–(c).
- `Papers.«arxiv-2607.17102».qPoly`, `Papers.«arxiv-2607.17102».sBranch`,
  `Papers.«arxiv-2607.17102».aPoly`, `Papers.«arxiv-2607.17102».mBranch`,
  `Papers.«arxiv-2607.17102».diagG0Branch`: Notation 3.4 quantities.
- `Papers.«arxiv-2607.17102».diagSeries_zero_eq`, `Papers.«arxiv-2607.17102».diagSeries_neg_eq`,
  `Papers.«arxiv-2607.17102».diagSeries_pos_eq`: Proposition 3.5(a)–(c) closed-form formulas for
  $G_0$, $G_{-k}$, and $G_k$ on `Metric.ball 0 (1 / 5)`.

## Source correspondence

All references point to `vercounts-arxiv.tex`, Section 3
(`\newsec{Asymptotics}`, lines 234–315):
- **Equation (3.1)**: `Papers.«arxiv-2607.17102».tComplex`,
  `Papers.«arxiv-2607.17102».tComplex_rational`.
- **Notation 3.1** (eqs. `(3.2)`–`(3.3)`): `Papers.«arxiv-2607.17102».gDiag`,
  `Papers.«arxiv-2607.17102».diagSeries`.
- **Proposition 3.2**: `Papers.«arxiv-2607.17102».gDiag_neg`,
  `Papers.«arxiv-2607.17102».diagSeries_eq_div_zpow`,
  `Papers.«arxiv-2607.17102».diagSeries_eq_div_pow`,
  `Papers.«arxiv-2607.17102».tComplex_div_eq_tsum_diagSeries`.
- **Notation 3.4** (eq. `(3.4)`): `Papers.«arxiv-2607.17102».qPoly`,
  `Papers.«arxiv-2607.17102».sBranch`, `Papers.«arxiv-2607.17102».aPoly`,
  `Papers.«arxiv-2607.17102».mBranch`.
- **Proposition 3.5**: `Papers.«arxiv-2607.17102».diagSeries_zero_eq`,
  `Papers.«arxiv-2607.17102».diagSeries_neg_eq`, `Papers.«arxiv-2607.17102».diagSeries_pos_eq`.
-/

@[expose] public section

open scoped Topology Real

namespace Papers.arxiv_2607_17102

/-! ### Diagonal $t$-numbers and generating series (Notation 3.1 & Proposition 3.2) -/

/-- Diagonal $t$-number $g(k, j) = t(k + j, j)$ for $k \in \mathbb{Z}$ and $j \in \mathbb{N}$
(extended by $0$ when $k + j < 0$). -/
def gDiag (k : ℤ) (j : ℕ) : ℕ := tNumInt (k + j) j

/-- Unfolding equation for `Papers.«arxiv-2607.17102».gDiag`. -/
theorem gDiag_def (k : ℤ) (j : ℕ) : gDiag k j = tNumInt (k + j) j := rfl

/-- Recovery of `tNum i j` from `gDiag`: $g(i - j, j) = t(i, j)$. -/
theorem gDiag_sub_nat (i j : ℕ) : gDiag ((i : ℤ) - j) j = tNum i j := by
  simp [gDiag_def]

/-- Vanishing of `gDiag k j` when $k + j < 0$. -/
theorem gDiag_eq_zero_of_add_lt_zero {k : ℤ} {j : ℕ} (h : k + j < 0) : gDiag k j = 0 :=
  tNumInt_of_lt_zero_left h

/-- Vanishing of `gDiag k j` when $k > j + 1$. -/
theorem gDiag_eq_zero_of_gt {k : ℤ} {j : ℕ} (hk : (j : ℤ) + 1 < k) : gDiag k j = 0 := by
  rw [gDiag_def, tNumInt_def]
  split_ifs
  · exact tNum_eq_zero_of_gt (by omega)
  · rfl

/-- Symmetry of diagonal $t$-numbers: $g(k, j) = g(-k, j + k)$ whenever $0 \le k + j$
(in particular for all $k \ge 0$ and all $j \in \mathbb{N}$). -/
theorem gDiag_neg (k : ℤ) (j : ℕ) (hkj : 0 ≤ k + j) :
    gDiag k j = gDiag (-k) (k + j).toNat := by
  rw [gDiag_def, gDiag_def, Int.toNat_of_nonneg hkj, neg_add_cancel_left, tNumInt_comm]

/-- Exponential bound $g(k, j) \le 2^{2j + 1}$ for all $k \in \mathbb{Z}$ and $j \in \mathbb{N}$. -/
theorem gDiag_le_two_pow (k : ℤ) (j : ℕ) : gDiag k j ≤ 2 ^ (2 * j + 1) := by
  rw [gDiag_def, tNumInt_def]
  split_ifs with h
  · have ht := tNum_le_choose (k + (j : ℤ)).toNat j
    by_cases hi : (k + (j : ℤ)).toNat < 2 * j + 2
    · have hsub := Finset.single_le_sum (f := fun i ↦ (2 * j + 1).choose i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 hi)
      exact ht.trans (hsub.trans_eq (Nat.sum_range_choose (2 * j + 1)))
    · have hcz : (2 * j + 1).choose (k + (j : ℤ)).toNat = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hcz, Nat.le_zero] at ht
      simp only [Int.toNat_natCast]
      rw [ht]
      exact Nat.zero_le _
  · exact Nat.zero_le _

/-- Complex diagonal generating function $G_k(y) = \sum_{j = 0}^{\infty} g(k, j) y^j$. -/
noncomputable def diagSeries (k : ℤ) (y : ℂ) : ℂ := ∑' j : ℕ, (gDiag k j : ℂ) * y ^ j

/-- Unfolding equation for `Papers.«arxiv-2607.17102».diagSeries`. -/
theorem diagSeries_def (k : ℤ) (y : ℂ) :
    diagSeries k y = ∑' j : ℕ, (gDiag k j : ℂ) * y ^ j := rfl

/-- Constant term of `diagSeries k` at $y = 0$. -/
@[simp]
theorem diagSeries_zero (k : ℤ) : diagSeries k 0 = (gDiag k 0 : ℂ) := by
  rw [diagSeries_def, tsum_eq_single (0 : ℕ) fun j hj ↦ by simp [hj]]
  simp

/-- Summability of the power series defining `diagSeries k y` for `‖y‖ < 1 / 4`. -/
theorem summable_norm_diagSeries (k : ℤ) {y : ℂ} (hy : ‖y‖ < 1 / 4) :
    Summable fun j : ℕ ↦ ‖(gDiag k j : ℂ) * y ^ j‖ := by
  have hlt : 4 * ‖y‖ < 1 := by linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hlt).mul_left 2)
  have hg : (gDiag k j : ℝ) ≤ 2 * (4 : ℝ) ^ j := by
    have hpow : (2 : ℝ) ^ (2 * j + 1) = 2 * (4 : ℝ) ^ j := by
      rw [pow_succ', pow_mul]
      norm_num
    calc
      (gDiag k j : ℝ) ≤ (2 ^ (2 * j + 1) : ℕ) := by exact_mod_cast gDiag_le_two_pow k j
      _ = 2 * (4 : ℝ) ^ j := by push_cast; exact hpow
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  calc
    (gDiag k j : ℝ) * ‖y‖ ^ j ≤ (2 * (4 : ℝ) ^ j) * ‖y‖ ^ j :=
        mul_le_mul_of_nonneg_right hg (pow_nonneg (norm_nonneg y) j)
    _ = 2 * (4 * ‖y‖) ^ j := by rw [mul_pow]; ring

/-- Convergence of `diagSeries k y` for `‖y‖ < 1 / 4`. -/
theorem hasSum_diagSeries (k : ℤ) {y : ℂ} (hy : ‖y‖ < 1 / 4) :
    HasSum (fun j : ℕ ↦ (gDiag k j : ℂ) * y ^ j) (diagSeries k y) :=
  (summable_norm_diagSeries k hy).of_norm.hasSum

/-- Relation $G_k(y) = G_{-k}(y) / y^k$ for $k \in \mathbb{N}$, $y \ne 0$, and `‖y‖ < 1 / 4`. -/
theorem diagSeries_eq_div_pow (k : ℕ) {y : ℂ} (hy0 : y ≠ 0) (hy : ‖y‖ < 1 / 4) :
    diagSeries (k : ℤ) y = diagSeries (-(k : ℤ)) y / y ^ k := by
  have hs_neg : Summable fun j : ℕ ↦ (gDiag (-(k : ℤ)) j : ℂ) * y ^ j :=
    (summable_norm_diagSeries (-(k : ℤ)) hy).of_norm
  have hshift :=
    (hasSum_nat_add_iff' k (f := fun j : ℕ ↦ (gDiag (-(k : ℤ)) j : ℂ) * y ^ j)).mpr hs_neg.hasSum
  have hzero : ∑ j ∈ Finset.range k, (gDiag (-(k : ℤ)) j : ℂ) * y ^ j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [gDiag_eq_zero_of_add_lt_zero (by have := Finset.mem_range.1 hj; omega), Nat.cast_zero,
        zero_mul]
  rw [hzero, sub_zero] at hshift
  have hterm : (fun j : ℕ ↦ (gDiag (-(k : ℤ)) (j + k) : ℂ) * y ^ (j + k)) =
      fun j : ℕ ↦ ((gDiag (k : ℤ) j : ℂ) * y ^ j) * y ^ k := by
    ext j
    have hsym := gDiag_neg (k : ℤ) j (by positivity)
    have hnat : j + k = ((k : ℤ) + j).toNat := by omega
    have hsym' : gDiag (-(k : ℤ)) (j + k) = gDiag (k : ℤ) j := by
      rw [hnat]
      exact hsym.symm
    rw [hsym', pow_add]
    ring
  rw [hterm] at hshift
  have hpos := (hasSum_diagSeries (k : ℤ) hy).mul_right (y ^ k)
  exact (eq_div_iff (pow_ne_zero k hy0)).2 (hpos.unique hshift)

/-- Relation $G_k(y) = G_{-k}(y) / y^k$ for all $k \in \mathbb{Z}$, $y \ne 0$, and
`‖y‖ < 1 / 4`. -/
theorem diagSeries_eq_div_zpow (k : ℤ) {y : ℂ} (hy0 : y ≠ 0) (hy : ‖y‖ < 1 / 4) :
    diagSeries k y = diagSeries (-k) y / y ^ k := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa only [zpow_natCast] using diagSeries_eq_div_pow m hy0 hy
  · have hpos := diagSeries_eq_div_pow m hy0 hy
    have hpow : y ^ m ≠ 0 := pow_ne_zero m hy0
    have hmul : diagSeries (-(m : ℤ)) y = diagSeries (m : ℤ) y * y ^ m := by
      exact ((eq_div_iff hpow).1 hpos).symm
    rw [neg_neg, zpow_neg, zpow_natCast, div_inv_eq_mul, hmul]

/-- Analyticity of `diagSeries k` on `Metric.ball 0 (1 / 4)`. -/
theorem analyticOnNhd_diagSeries (k : ℤ) :
    AnalyticOnNhd ℂ (diagSeries k) (Metric.ball 0 (1 / 4)) := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun j ↦ (gDiag k j : ℂ)
  let r₀ : NNReal := ⟨1 / 4, by norm_num⟩
  have hr₀_pos : (0 : ENNReal) < r₀ := by
    rw [ENNReal.coe_pos]
    change (0 : ℝ) < 1 / 4
    norm_num
  have hr₀_rad : (r₀ : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound (2 : ℝ) fun j ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_natCast]
    have hg : (gDiag k j : ℝ) ≤ (2 ^ (2 * j + 1) : ℕ) := by exact_mod_cast gDiag_le_two_pow k j
    have hr : (r₀ : ℝ) = 1 / 4 := rfl
    rw [hr]
    push_cast at hg
    have hpow : (2 : ℝ) ^ (2 * j + 1) * (1 / 4 : ℝ) ^ j = 2 := by
      rw [pow_add, pow_one, pow_mul]
      calc ((2 : ℝ) ^ 2) ^ j * 2 * (1 / 4 : ℝ) ^ j = 2 * ((2 : ℝ) ^ 2 * (1 / 4)) ^ j := by
            rw [mul_pow]; ring
        _ = 2 := by norm_num
    calc
      (gDiag k j : ℝ) * (1 / 4 : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * j + 1) * (1 / 4 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ = 2 := hpow
  have hfps : HasFPowerSeriesOnBall (diagSeries k) p 0 r₀ := by
    refine ⟨hr₀_rad, hr₀_pos, fun {y} hy ↦ ?_⟩
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
    rw [zero_add]
    refine (hasSum_diagSeries k hy).congr_fun fun j ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  intro y hy
  have hy_eb : y ∈ Metric.eball (0 : ℂ) r₀ := by
    rw [Metric.eball_coe]
    exact hy
  exact hfps.analyticAt_of_mem hy_eb

/-- Complex differentiability of `diagSeries k` on `Metric.ball 0 (1 / 4)`. -/
theorem differentiableOn_diagSeries (k : ℤ) :
    DifferentiableOn ℂ (diagSeries k) (Metric.ball 0 (1 / 4)) :=
  (analyticOnNhd_diagSeries k).differentiableOn

/-! ### Bivariate generating function $T(x, y)$ and Laurent expansion (Eq. (3.1) & Prop. 3.2(c)) -/

/-- Bivariate complex generating function $T(x, y) = \sum_{i, j \ge 0} t(i, j) x^i y^j$,
summed by rows over $j \in \mathbb{N}$ (each row polynomial in $x$ having degree $\le 2j + 1$). -/
noncomputable def tComplex (x y : ℂ) : ℂ :=
  ∑' j : ℕ, (∑ i ∈ Finset.range (2 * j + 2), (tNum i j : ℂ) * x ^ i) * y ^ j

/-- Unfolding equation for `Papers.«arxiv-2607.17102».tComplex`. -/
theorem tComplex_def (x y : ℂ) :
    tComplex x y =
      ∑' j : ℕ, (∑ i ∈ Finset.range (2 * j + 2), (tNum i j : ℂ) * x ^ i) * y ^ j := rfl

private lemma rowPoly_abs_bound (x : ℂ) (j : ℕ) :
    ∑ i ∈ Finset.range (2 * j + 2), ‖(tNum i j : ℂ) * x ^ i‖ ≤ (1 + ‖x‖) ^ (2 * j + 1) := by
  have hsum : ∑ i ∈ Finset.range (2 * j + 2), ((2 * j + 1).choose i : ℝ) * ‖x‖ ^ i =
      (1 + ‖x‖) ^ (2 * j + 1) := by
    rw [add_comm (1 : ℝ) ‖x‖, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one]
    ring
  calc
    ∑ i ∈ Finset.range (2 * j + 2), ‖(tNum i j : ℂ) * x ^ i‖
      = ∑ i ∈ Finset.range (2 * j + 2), (tNum i j : ℝ) * ‖x‖ ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_natCast]
    _ ≤ ∑ i ∈ Finset.range (2 * j + 2), ((2 * j + 1).choose i : ℝ) * ‖x‖ ^ i := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast tNum_le_choose i j
    _ = (1 + ‖x‖) ^ (2 * j + 1) := hsum

/-- Double absolute summability of $\sum_{i, j} t(i, j) x^i y^j$ when `(1 + ‖x‖)^2 * ‖y‖ < 1`. -/
theorem summable_tComplex_prod {x y : ℂ} (hxy : (1 + ‖x‖) ^ 2 * ‖y‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ (tNum p.1 p.2 : ℂ) * x ^ p.1 * y ^ p.2 := by
  refine Summable.of_norm ?_
  have hswap : Summable fun q : ℕ × ℕ ↦ ‖(tNum q.2 q.1 : ℂ) * x ^ q.2 * y ^ q.1‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun j ↦ ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := Finset.range (2 * j + 2)) fun i hi ↦ ?_
      rw [Finset.mem_range, not_lt] at hi
      rw [tNum_eq_zero_of_gt (by omega : 2 * j + 1 < i), Nat.cast_zero, zero_mul, zero_mul,
        norm_zero]
    · have hsum_row : ∀ j : ℕ,
          (∑' i : ℕ, ‖(tNum i j : ℂ) * x ^ i * y ^ j‖) ≤ (1 + ‖x‖) ^ (2 * j + 1) * ‖y‖ ^ j := by
        intro j
        have hfin : (∑' i : ℕ, ‖(tNum i j : ℂ) * x ^ i * y ^ j‖) =
            (∑ i ∈ Finset.range (2 * j + 2), ‖(tNum i j : ℂ) * x ^ i‖) * ‖y‖ ^ j := by
          rw [tsum_eq_sum (s := Finset.range (2 * j + 2))]
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, norm_pow]
          · intro i hi
            rw [Finset.mem_range, not_lt] at hi
            rw [tNum_eq_zero_of_gt (by omega : 2 * j + 1 < i), Nat.cast_zero, zero_mul, zero_mul,
              norm_zero]
        rw [hfin]
        exact mul_le_mul_of_nonneg_right (rowPoly_abs_bound x j) (by positivity)
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hsum_row ?_
      have hgeom : Summable fun j : ℕ ↦ (1 + ‖x‖) * ((1 + ‖x‖) ^ 2 * ‖y‖) ^ j :=
        (summable_geometric_of_lt_one (by positivity) hxy).mul_left (1 + ‖x‖)
      refine hgeom.congr fun j ↦ ?_
      rw [mul_pow, ← pow_mul, pow_succ', ← mul_assoc]
  exact (Equiv.prodComm ℕ ℕ).summable_iff.1 hswap

private lemma hasSum_tComplex_rows {x y : ℂ} (hxy : (1 + ‖x‖) ^ 2 * ‖y‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ (tNum p.1 p.2 : ℂ) * x ^ p.1 * y ^ p.2) (tComplex x y) := by
  have hs := summable_tComplex_prod hxy
  have hrow : ∀ j : ℕ,
      HasSum (fun i : ℕ ↦ (tNum i j : ℂ) * x ^ i * y ^ j)
        ((∑ i ∈ Finset.range (2 * j + 2), (tNum i j : ℂ) * x ^ i) * y ^ j) := by
    intro j
    rw [Finset.sum_mul]
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [tNum_eq_zero_of_gt (by omega : 2 * j + 1 < i), Nat.cast_zero, zero_mul, zero_mul]
  have hs_swap : HasSum (fun p : ℕ × ℕ ↦ (tNum p.2 p.1 : ℂ) * x ^ p.2 * y ^ p.1)
      (∑' p : ℕ × ℕ, (tNum p.1 p.2 : ℂ) * x ^ p.1 * y ^ p.2) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hs.hasSum
  have h_fiber : HasSum
      (fun j : ℕ ↦ (∑ i ∈ Finset.range (2 * j + 2), (tNum i j : ℂ) * x ^ i) * y ^ j)
      (∑' p : ℕ × ℕ, (tNum p.1 p.2 : ℂ) * x ^ p.1 * y ^ p.2) :=
    hs_swap.prod_fiberwise hrow
  have htsum : (∑' p : ℕ × ℕ, (tNum p.1 p.2 : ℂ) * x ^ p.1 * y ^ p.2) = tComplex x y := by
    rw [tComplex_def, h_fiber.tsum_eq]
  rw [← htsum]
  exact hs.hasSum

private lemma tComplex_recurrence_rhs {x y : ℂ} (hxy : (1 + ‖x‖) ^ 2 * ‖y‖ < 1) :
    tComplex x y * (1 - 2 * x * y - x ^ 2 * y - x * y ^ 2 - x ^ 2 * y ^ 2) =
      (1 + x) * (1 + y) := by
  have hT := hasSum_tComplex_rows hxy
  have hshift : ∀ r s : ℕ,
      HasSum (fun p : ℕ × ℕ ↦ (tNum p.1 p.2 : ℂ) * x ^ (p.1 + r) * y ^ (p.2 + s))
        (tComplex x y * x ^ r * y ^ s) := fun r s ↦ by
    have hh : HasSum (fun p : ℕ × ℕ ↦ (tNum p.1 p.2 : ℂ) * x ^ (p.1 + r) * y ^ (p.2 + s))
        (tComplex x y * (x ^ r * y ^ s)) :=
      (hT.mul_right (x ^ r * y ^ s)).congr_fun fun p ↦ by
        rw [pow_add, pow_add]
        ring
    rwa [← mul_assoc] at hh
  have h00 : HasSum (fun p : ℕ × ℕ ↦ (tNumInt p.1 p.2 : ℂ) * x ^ p.1 * y ^ p.2) (tComplex x y) :=
    hT.congr_fun fun p ↦ by simp
  have hreindex : ∀ r s : ℕ,
      HasSum (fun q : ℕ × ℕ ↦
        (tNumInt ((q.1 : ℤ) - r) ((q.2 : ℤ) - s) : ℂ) * x ^ q.1 * y ^ q.2)
        (tComplex x y * x ^ r * y ^ s) := by
    intro r s
    let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + r, p.2 + s)
    have hf_inj : Function.Injective f := fun a b h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (by omega) (by omega)
    have hcomp : ((fun q : ℕ × ℕ ↦
        (tNumInt ((q.1 : ℤ) - r) ((q.2 : ℤ) - s) : ℂ) * x ^ q.1 * y ^ q.2) ∘ f) =
        fun p : ℕ × ℕ ↦ (tNum p.1 p.2 : ℂ) * x ^ (p.1 + r) * y ^ (p.2 + s) := by
      ext p
      simp [f]
    have hzero : ∀ q : ℕ × ℕ, q ∉ Set.range f →
        (tNumInt ((q.1 : ℤ) - r) ((q.2 : ℤ) - s) : ℂ) * x ^ q.1 * y ^ q.2 = 0 := by
      intro ⟨i, j⟩ hq
      have hij : i < r ∨ j < s := by
        by_contra h
        push Not at h
        exact hq ⟨(i - r, j - s), Prod.ext (Nat.sub_add_cancel h.1) (Nat.sub_add_cancel h.2)⟩
      rcases hij with hi | hj
      · rw [tNumInt_of_lt_zero_left (by omega), Nat.cast_zero, zero_mul, zero_mul]
      · rw [tNumInt_of_lt_zero_right (by omega), Nat.cast_zero, zero_mul, zero_mul]
    rw [← hf_inj.hasSum_iff hzero, hcomp]
    exact hshift r s
  have hs11 := (hreindex 1 1).const_smul (2 : ℂ)
  have hs21 := hreindex 2 1
  have hs12 := hreindex 1 2
  have hs22 := hreindex 2 2
  let c : ℕ × ℕ → ℂ := fun p ↦
    ((tNumInt p.1 p.2 : ℤ) - 2 * (tNumInt (p.1 - 1 : ℤ) (p.2 - 1 : ℤ) : ℤ) -
      (tNumInt (p.1 - 2 : ℤ) (p.2 - 1 : ℤ) : ℤ) -
      (tNumInt (p.1 - 1 : ℤ) (p.2 - 2 : ℤ) : ℤ) -
      (tNumInt (p.1 - 2 : ℤ) (p.2 - 2 : ℤ) : ℤ) : ℤ) * x ^ p.1 * y ^ p.2
  have hc_has : HasSum c
      (tComplex x y * (1 - 2 * x * y - x ^ 2 * y - x * y ^ 2 - x ^ 2 * y ^ 2)) := by
    have hsub := (((h00.sub hs11).sub hs21).sub hs12).sub hs22
    have heq_lim : tComplex x y - (2 : ℂ) • (tComplex x y * x ^ 1 * y ^ 1) -
        tComplex x y * x ^ 2 * y ^ 1 - tComplex x y * x ^ 1 * y ^ 2 -
        tComplex x y * x ^ 2 * y ^ 2 =
        tComplex x y * (1 - 2 * x * y - x ^ 2 * y - x * y ^ 2 - x ^ 2 * y ^ 2) := by
      rw [smul_eq_mul]
      ring
    rw [heq_lim] at hsub
    refine hsub.congr_fun fun p ↦ ?_
    dsimp only [c, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  have htsum_c : ∑' p : ℕ × ℕ, c p =
      tComplex x y * (1 - 2 * x * y - x ^ 2 * y - x * y ^ 2 - x ^ 2 * y ^ 2) :=
    hc_has.tsum_eq
  have hc_fin : ∑' p : ℕ × ℕ, c p = (1 + x) * (1 + y) := by
    have hsupp : ∀ p : ℕ × ℕ, p ∉ Finset.range 2 ×ˢ Finset.range 2 → c p = 0 := by
      intro ⟨i, j⟩ hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      push Not at hp
      have hrec := tNumInt_rec (i := (i : ℤ)) (j := (j : ℤ)) (by omega) (by omega)
        (by intro h; have := (Prod.mk.inj h).1; have := (Prod.mk.inj h).2; omega)
        (by intro h; have := (Prod.mk.inj h).1; have := (Prod.mk.inj h).2; omega)
        (by intro h; have := (Prod.mk.inj h).1; have := (Prod.mk.inj h).2; omega)
        (by intro h; have := (Prod.mk.inj h).1; have := (Prod.mk.inj h).2; omega)
      have hz : ((tNumInt i j : ℤ) - 2 * tNumInt (i - 1 : ℤ) (j - 1 : ℤ) -
          tNumInt (i - 2 : ℤ) (j - 1 : ℤ) - tNumInt (i - 1 : ℤ) (j - 2 : ℤ) -
          tNumInt (i - 2 : ℤ) (j - 2 : ℤ)) = 0 := by omega
      dsimp only [c]
      rw [hz, Int.cast_zero, zero_mul, zero_mul]
    rw [tsum_eq_sum hsupp, Finset.sum_product]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hc00 : c (0, 0) = 1 := by
      simp [c, tNumInt_of_lt_zero_left]
    have hc01 : c (0, 1) = y := by
      simp [c, tNumInt_of_lt_zero_left]
    have hc10 : c (1, 0) = x := by
      simp [c, tNumInt_of_lt_zero_right]
    have hc11 : c (1, 1) = x * y := by
      have h00' : tNumInt 0 0 = 1 := by simp [tNumInt_def]
      have hm10 : tNumInt (-1) 0 = 0 := tNumInt_of_lt_zero_left (by omega)
      have h0m1 : tNumInt 0 (-1) = 0 := tNumInt_of_lt_zero_right (by omega)
      have hm1m1 : tNumInt (-1) (-1) = 0 := tNumInt_of_lt_zero_left (by omega)
      have h11 : tNumInt 1 1 = 3 := by simp [tNumInt_def, tNum_one_one]
      dsimp only [c]
      norm_num [h11, h00', hm10, h0m1, hm1m1]
    rw [hc00, hc01, hc10, hc11]
    ring
  exact htsum_c.symm.trans hc_fin

/-- Rational generating function formula: when `(1 + ‖x‖)^2 * ‖y‖ < 1` and
`1 - 2xy - x^2 y - x y^2 - x^2 y^2 ≠ 0`,
$$T(x, y) = \frac{(1 + x)(1 + y)}{1 - xy(2 + x + y + xy)}.$$ -/
theorem tComplex_rational {x y : ℂ} (hxy : (1 + ‖x‖) ^ 2 * ‖y‖ < 1)
    (hden : 1 - x * y * (2 + x + y + x * y) ≠ 0) :
    tComplex x y = (1 + x) * (1 + y) / (1 - x * y * (2 + x + y + x * y)) := by
  have hD : 1 - x * y * (2 + x + y + x * y) =
      1 - 2 * x * y - x ^ 2 * y - x * y ^ 2 - x ^ 2 * y ^ 2 := by ring
  rw [hD] at hden ⊢
  exact (eq_div_iff hden).2 (tComplex_recurrence_rhs hxy)

/-- Diagonal Laurent expansion of `T(x, y / x)`: for `x ≠ 0` and
`(1 + ‖x‖) ^ 2 * ‖y / x‖ < 1` (which also ensures `‖y‖ < 1 / 4`),
$$T(x, y / x) = \sum_{k = -\infty}^{\infty} x^k G_k(y).$$ -/
theorem tComplex_div_eq_tsum_diagSeries {x y : ℂ} (hx : x ≠ 0)
    (hxy : (1 + ‖x‖) ^ 2 * ‖y / x‖ < 1) :
    HasSum (fun k : ℤ ↦ x ^ k * diagSeries k y) (tComplex x (y / x)) := by
  have hy4 : ‖y‖ < 1 / 4 := by
    have hnorm : ‖y‖ = ‖x‖ * ‖y / x‖ := by
      rw [← norm_mul, mul_div_cancel₀ y hx]
    have h4x : 4 * ‖x‖ ≤ (1 + ‖x‖) ^ 2 := by nlinarith [sq_nonneg (1 - ‖x‖)]
    have h4y : 4 * ‖y‖ ≤ (1 + ‖x‖) ^ 2 * ‖y / x‖ := by
      calc
        4 * ‖y‖ = 4 * ‖x‖ * ‖y / x‖ := by rw [hnorm]; ring
        _ ≤ (1 + ‖x‖) ^ 2 * ‖y / x‖ := mul_le_mul_of_nonneg_right h4x (norm_nonneg _)
    linarith
  have hT := hasSum_tComplex_rows hxy
  let e : ℕ × ℕ ≃ { p : ℤ × ℕ // 0 ≤ p.1 + (p.2 : ℤ) } :=
    { toFun := fun ⟨i, j⟩ ↦ ⟨⟨(i : ℤ) - j, j⟩, by omega⟩
      invFun := fun ⟨⟨k, j⟩, hk⟩ ↦ ⟨(k + j).toNat, j⟩
      left_inv := fun ⟨i, j⟩ ↦ Prod.ext (by dsimp; omega) rfl
      right_inv := fun ⟨⟨k, j⟩, hk⟩ ↦ Subtype.ext (Prod.ext (by dsimp; omega) rfl) }
  let F : ℤ × ℕ → ℂ := fun p ↦ x ^ p.1 * ((gDiag p.1 p.2 : ℂ) * y ^ p.2)
  have hzero : ∀ p : ℤ × ℕ, p ∉ Set.range (Subtype.val : { p : ℤ × ℕ // 0 ≤ p.1 + (p.2 : ℤ) } →
      ℤ × ℕ) → F p = 0 := by
    intro ⟨k, j⟩ hp
    have hlt : k + j < 0 := by
      by_contra h
      push Not at h
      exact hp ⟨⟨⟨k, j⟩, h⟩, rfl⟩
    simp [F, gDiag_eq_zero_of_add_lt_zero hlt]
  have heq_term : ∀ ij : ℕ × ℕ,
      F (e ij).1 = (tNum ij.1 ij.2 : ℂ) * x ^ ij.1 * (y / x) ^ ij.2 := by
    intro ⟨i, j⟩
    dsimp [F, e]
    rw [gDiag_sub_nat, div_pow, zpow_sub₀ hx, zpow_natCast, zpow_natCast]
    have hxj : x ^ j ≠ 0 := pow_ne_zero j hx
    field_simp [hxj]
  have hs_sub : HasSum (fun q : { p : ℤ × ℕ // 0 ≤ p.1 + (p.2 : ℤ) } ↦ F q.1)
      (tComplex x (y / x)) :=
    e.hasSum_iff.mp (hT.congr_fun heq_term)
  have hs_full : HasSum F (tComplex x (y / x)) :=
    (Function.Injective.hasSum_iff Subtype.coe_injective hzero).mp hs_sub
  exact hs_full.prod_fiberwise fun k ↦ (hasSum_diagSeries k hy4).mul_left (x ^ k)

private lemma summable_norm_zpow_mul_diagSeries {x y : ℂ} (hx : x ≠ 0)
    (hxy : (1 + ‖x‖) ^ 2 * ‖y / x‖ < 1) :
    Summable fun k : ℤ ↦ ‖x ^ k * diagSeries k y‖ := by
  have hy4 : ‖y‖ < 1 / 4 := by
    have hnorm : ‖y‖ = ‖x‖ * ‖y / x‖ := by
      rw [← norm_mul, mul_div_cancel₀ y hx]
    have h4x : 4 * ‖x‖ ≤ (1 + ‖x‖) ^ 2 := by nlinarith [sq_nonneg (1 - ‖x‖)]
    have h4y : 4 * ‖y‖ ≤ (1 + ‖x‖) ^ 2 * ‖y / x‖ := by
      calc
        4 * ‖y‖ = 4 * ‖x‖ * ‖y / x‖ := by rw [hnorm]; ring
        _ ≤ (1 + ‖x‖) ^ 2 * ‖y / x‖ := mul_le_mul_of_nonneg_right h4x (norm_nonneg _)
    linarith
  have hs_prod : Summable fun p : ℕ × ℕ ↦ ‖(tNum p.1 p.2 : ℂ) * x ^ p.1 * (y / x) ^ p.2‖ :=
    (summable_tComplex_prod hxy).norm
  let e : ℕ × ℕ ≃ { p : ℤ × ℕ // 0 ≤ p.1 + (p.2 : ℤ) } :=
    { toFun := fun ⟨i, j⟩ ↦ ⟨⟨(i : ℤ) - j, j⟩, by omega⟩
      invFun := fun ⟨⟨k, j⟩, hk⟩ ↦ ⟨(k + j).toNat, j⟩
      left_inv := fun ⟨i, j⟩ ↦ Prod.ext (by dsimp; omega) rfl
      right_inv := fun ⟨⟨k, j⟩, hk⟩ ↦ Subtype.ext (Prod.ext (by dsimp; omega) rfl) }
  let G : ℤ × ℕ → ℝ := fun p ↦ ‖x ^ p.1 * ((gDiag p.1 p.2 : ℂ) * y ^ p.2)‖
  have hzero : ∀ p : ℤ × ℕ, p ∉ Set.range (Subtype.val : { p : ℤ × ℕ // 0 ≤ p.1 + (p.2 : ℤ) } →
      ℤ × ℕ) → G p = 0 := by
    intro ⟨k, j⟩ hp
    have hlt : k + j < 0 := by
      by_contra h
      push Not at h
      exact hp ⟨⟨⟨k, j⟩, h⟩, rfl⟩
    simp [G, gDiag_eq_zero_of_add_lt_zero hlt]
  have heq_term : ∀ ij : ℕ × ℕ,
      G (e ij).1 = ‖(tNum ij.1 ij.2 : ℂ) * x ^ ij.1 * (y / x) ^ ij.2‖ := by
    intro ⟨i, j⟩
    dsimp [G, e]
    congr 1
    rw [gDiag_sub_nat, div_pow, zpow_sub₀ hx, zpow_natCast, zpow_natCast]
    have hxj : x ^ j ≠ 0 := pow_ne_zero j hx
    field_simp [hxj]
  have hs_sub : Summable fun q : { p : ℤ × ℕ // 0 ≤ p.1 + (p.2 : ℤ) } ↦ G q.1 := by
    rw [← e.summable_iff]
    exact hs_prod.congr fun ij ↦ (heq_term ij).symm
  have hs_full : Summable G :=
    (Function.Injective.summable_iff Subtype.coe_injective hzero).mp hs_sub
  have hs_fiber : Summable fun k : ℤ ↦ ∑' j : ℕ, G (k, j) := hs_full.prod
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hs_fiber
  rw [← ((hasSum_diagSeries k hy4).mul_left (x ^ k)).tsum_eq]
  exact norm_tsum_le_tsum_norm
    (by simpa [G, norm_mul] using (summable_norm_diagSeries k hy4).mul_left ‖x ^ k‖)

/-! ### Notation 3.4 & Proposition 3.5: Closed-form Cauchy residue formulas for $G_k$ -/

/-- Auxiliary polynomial $Q(y) = 1 - 4y + 2y^2 + y^4$. -/
def qPoly (y : ℂ) : ℂ := 1 - 4 * y + 2 * y ^ 2 + y ^ 4

/-- Unfolding equation for `Papers.«arxiv-2607.17102».qPoly`. -/
theorem qPoly_def (y : ℂ) : qPoly y = 1 - 4 * y + 2 * y ^ 2 + y ^ 4 := rfl

/-- Auxiliary polynomial $A(y) = 1 - 2y - y^2$. -/
def aPoly (y : ℂ) : ℂ := 1 - 2 * y - y ^ 2

/-- Unfolding equation for `Papers.«arxiv-2607.17102».aPoly`. -/
theorem aPoly_def (y : ℂ) : aPoly y = 1 - 2 * y - y ^ 2 := rfl

/-- Principal square root branch $S(y) = \sqrt{Q(y)} = Q(y)^{1/2}$. -/
noncomputable def sBranch (y : ℂ) : ℂ := qPoly y ^ (1 / 2 : ℂ)

/-- Unfolding equation for `Papers.«arxiv-2607.17102».sBranch`. -/
theorem sBranch_def (y : ℂ) : sBranch y = qPoly y ^ (1 / 2 : ℂ) := rfl

/-- Algebraic root-product quantity $M(y) = (A(y) - S(y)) / (2 y^2)$, extended
analytically at $y = 0$ by `M(0) = 0`. -/
noncomputable def mBranch (y : ℂ) : ℂ :=
  if y = 0 then 0 else (aPoly y - sBranch y) / (2 * y ^ 2)

/-- Unfolding equation for `Papers.«arxiv-2607.17102».mBranch`. -/
theorem mBranch_def (y : ℂ) :
    mBranch y = if y = 0 then 0 else (aPoly y - sBranch y) / (2 * y ^ 2) := rfl

@[simp]
theorem qPoly_zero : qPoly 0 = 1 := by simp [qPoly_def]

@[simp]
theorem aPoly_zero : aPoly 0 = 1 := by simp [aPoly_def]

@[simp]
theorem sBranch_zero : sBranch 0 = 1 := by simp [sBranch_def]

@[simp]
theorem mBranch_zero : mBranch 0 = 0 := by simp [mBranch_def]

/-- Fundamental algebraic identity $A(y)^2 - Q(y) = 4 y^3$. -/
theorem aPoly_sq_sub_qPoly (y : ℂ) : aPoly y ^ 2 - qPoly y = 4 * y ^ 3 := by
  rw [aPoly_def, qPoly_def]
  ring

/-- Squaring property $S(y)^2 = Q(y)$ for `sBranch`. -/
theorem sBranch_sq (y : ℂ) : sBranch y ^ 2 = qPoly y := by
  rw [sBranch_def, ← Complex.cpow_mul_nat, show (1 / 2 : ℂ) * (2 : ℕ) = 1 by norm_num,
    Complex.cpow_one]

/-- Positive real part of `qPoly y` on the disk `‖y‖ < 1 / 5`. -/
theorem re_qPoly_pos_of_norm_lt {y : ℂ} (hy : ‖y‖ < 1 / 5) : 0 < (qPoly y).re := by
  have hbound : ‖qPoly y - 1‖ ≤ 4 * ‖y‖ + 2 * ‖y‖ ^ 2 + ‖y‖ ^ 4 := by
    rw [qPoly_def]
    have h1 : 1 - 4 * y + 2 * y ^ 2 + y ^ 4 - 1 = (-4 * y + 2 * y ^ 2) + y ^ 4 := by ring
    rw [h1]
    calc
      ‖(-4 * y + 2 * y ^ 2) + y ^ 4‖ ≤ ‖-4 * y + 2 * y ^ 2‖ + ‖y ^ 4‖ := norm_add_le _ _
      _ ≤ (‖-4 * y‖ + ‖2 * y ^ 2‖) + ‖y ^ 4‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = 4 * ‖y‖ + 2 * ‖y‖ ^ 2 + ‖y‖ ^ 4 := by simp [norm_pow]
  have hlt1 : 4 * ‖y‖ + 2 * ‖y‖ ^ 2 + ‖y‖ ^ 4 < 1 := by
    have hnn : 0 ≤ ‖y‖ := norm_nonneg y
    have hy2 : ‖y‖ ^ 2 < 1 / 25 := by nlinarith
    have hy4 : ‖y‖ ^ 4 < 1 / 625 := by nlinarith
    linarith
  have hre : |(qPoly y - 1).re| ≤ ‖qPoly y - 1‖ := Complex.abs_re_le_norm _
  have hsub : (qPoly y - 1).re = (qPoly y).re - 1 := by simp
  linarith [abs_le.1 hre]

/-- Positive real part of `sBranch y` on `‖y‖ < 1 / 5`. -/
theorem re_sBranch_pos_of_norm_lt {y : ℂ} (hy : ‖y‖ < 1 / 5) : 0 < (sBranch y).re := by
  have hq : 0 < (qPoly y).re := re_qPoly_pos_of_norm_lt hy
  have hq0 : qPoly y ≠ 0 := fun h ↦ by simp [h] at hq
  rw [sBranch_def, Complex.cpow_def_of_ne_zero hq0]
  have harg : |(Complex.log (qPoly y) * (1 / 2 : ℂ)).im| < Real.pi / 2 := by
    have him : (Complex.log (qPoly y) * (1 / 2 : ℂ)).im = (qPoly y).arg / 2 := by
      simp [Complex.log_im]
      ring
    rw [him, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hpi : |(qPoly y).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hq)
    linarith [Real.pi_pos]
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 harg))

/-- Nonvanishing of `aPoly y + sBranch y` on `‖y‖ < 1 / 5`. -/
theorem aPoly_add_sBranch_ne_zero {y : ℂ} (hy : ‖y‖ < 1 / 5) : aPoly y + sBranch y ≠ 0 := by
  have hre_a : (0 : ℝ) < (aPoly y).re := by
    rw [aPoly_def]
    have h1 : ‖2 * y + y ^ 2‖ ≤ 2 * ‖y‖ + ‖y‖ ^ 2 :=
      (norm_add_le (2 * y) (y ^ 2)).trans_eq (by simp [norm_pow])
    have h2 : 2 * ‖y‖ + ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
    have hre : |(2 * y + y ^ 2).re| ≤ ‖2 * y + y ^ 2‖ := Complex.abs_re_le_norm _
    have ha_re : (1 - 2 * y - y ^ 2).re = 1 - (2 * y + y ^ 2).re := by simp; ring
    rw [ha_re]
    linarith [(abs_le.1 hre).2]
  have hre_s : 0 < (sBranch y).re := re_sBranch_pos_of_norm_lt hy
  intro h0
  have hre0 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.zero_re] at hre0
  linarith

/-- Nonsingular formula `mBranch y = 2 * y / (aPoly y + sBranch y)` for `‖y‖ < 1 / 5`. -/
theorem mBranch_eq_of_norm_lt {y : ℂ} (hy : ‖y‖ < 1 / 5) :
    mBranch y = 2 * y / (aPoly y + sBranch y) := by
  have hden := aPoly_add_sBranch_ne_zero hy
  by_cases hy0 : y = 0
  · subst hy0
    simp [mBranch_zero]
  · rw [mBranch_def]
    simp only [hy0, ↓reduceIte]
    have hdiff : (aPoly y - sBranch y) * (aPoly y + sBranch y) = 4 * y ^ 3 := by
      calc
        (aPoly y - sBranch y) * (aPoly y + sBranch y) = aPoly y ^ 2 - sBranch y ^ 2 := by ring
        _ = aPoly y ^ 2 - qPoly y := by rw [sBranch_sq]
        _ = 4 * y ^ 3 := aPoly_sq_sub_qPoly y
    have hy2 : 2 * y ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hy0)
    field_simp [hy2, hden]
    linear_combination hdiff

/-- Nonvanishing of `1 - y + sBranch y` on `‖y‖ < 1 / 5`. -/
theorem one_sub_add_sBranch_ne_zero {y : ℂ} (hy : ‖y‖ < 1 / 5) : 1 - y + sBranch y ≠ 0 := by
  have hre_s : 0 < (sBranch y).re := re_sBranch_pos_of_norm_lt hy
  have hre_y : |(1 - y).re - 1| ≤ ‖y‖ := by
    simpa [sub_eq_add_neg] using Complex.abs_re_le_norm (-y)
  have h1y : 0 < (1 - y).re := by
    have := (abs_le.1 hre_y).1
    linarith
  intro h0
  have hre0 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.zero_re] at hre0
  linarith

/-- Analyticity of `sBranch` on `Metric.ball 0 (1 / 5)`. -/
theorem analyticOnNhd_sBranch : AnalyticOnNhd ℂ sBranch (Metric.ball 0 (1 / 5)) := by
  intro y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hq_ana : AnalyticAt ℂ qPoly y := by
    unfold qPoly
    fun_prop
  have hmem : qPoly y ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (re_qPoly_pos_of_norm_lt hy))
  exact hq_ana.cpow analyticAt_const hmem

/-- Analyticity of `mBranch` on `Metric.ball 0 (1 / 5)`. -/
theorem analyticOnNhd_mBranch : AnalyticOnNhd ℂ mBranch (Metric.ball 0 (1 / 5)) := by
  have hg :
      AnalyticOnNhd ℂ (fun y ↦ 2 * y / (aPoly y + sBranch y)) (Metric.ball 0 (1 / 5)) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have ha : AnalyticAt ℂ aPoly y := by unfold aPoly; fun_prop
    have hs := analyticOnNhd_sBranch y (Metric.mem_ball.2 (by rwa [dist_zero_right]))
    exact (analyticAt_const.mul analyticAt_id).div (ha.add hs)
      (aPoly_add_sBranch_ne_zero hy)
  intro y hy
  refine (hg y hy).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (mBranch_eq_of_norm_lt hz).symm

/-- Analytic branch of $G_0(y) = (1 - y - S(y)) / (y S(y))$ near $y = 0$, given in nonsingular
form by $(2 - y - y^3) / (S(y)(1 - y + S(y)))$. -/
noncomputable def diagG0Branch (y : ℂ) : ℂ :=
  (2 - y - y ^ 3) / (sBranch y * (1 - y + sBranch y))

/-- Unfolding equation for `Papers.«arxiv-2607.17102».diagG0Branch`. -/
theorem diagG0Branch_def (y : ℂ) :
    diagG0Branch y = (2 - y - y ^ 3) / (sBranch y * (1 - y + sBranch y)) := rfl

/-- On `0 < ‖y‖ < 1 / 5`, `diagG0Branch y = (1 - y - sBranch y) / (y * sBranch y)`. -/
theorem diagG0Branch_eq {y : ℂ} (hy0 : y ≠ 0) (hy : ‖y‖ < 1 / 5) :
    diagG0Branch y = (1 - y - sBranch y) / (y * sBranch y) := by
  have hs0 : sBranch y ≠ 0 := fun h ↦ by
    have hre := re_sBranch_pos_of_norm_lt hy
    simp [h] at hre
  have h1s : 1 - y + sBranch y ≠ 0 := one_sub_add_sBranch_ne_zero hy
  have hdiff : (1 - y - sBranch y) * (1 - y + sBranch y) = y * (2 - y - y ^ 3) := by
    calc
      (1 - y - sBranch y) * (1 - y + sBranch y) = (1 - y) ^ 2 - sBranch y ^ 2 := by ring
      _ = (1 - y) ^ 2 - qPoly y := by rw [sBranch_sq]
      _ = y * (2 - y - y ^ 3) := by rw [qPoly_def]; ring
  rw [diagG0Branch_def]
  field_simp [hy0, hs0, h1s]
  rw [← hdiff]
  ring

/-- Algebraic identity $y G_0(y) + 1 = (1 - y) / S(y)$ for `diagG0Branch`. -/
theorem mul_diagG0Branch_add_one {y : ℂ} (hy : ‖y‖ < 1 / 5) :
    y * diagG0Branch y + 1 = (1 - y) / sBranch y := by
  have hs0 : sBranch y ≠ 0 := fun h ↦ by
    have hre := re_sBranch_pos_of_norm_lt hy
    simp [h] at hre
  by_cases hy0 : y = 0
  · subst hy0
    simp [diagG0Branch_def, sBranch_zero]
  · rw [diagG0Branch_eq hy0 hy]
    field_simp [hy0, hs0]
    ring

/-- Analyticity of `diagG0Branch` on `Metric.ball 0 (1 / 5)`. -/
theorem analyticOnNhd_diagG0Branch : AnalyticOnNhd ℂ diagG0Branch (Metric.ball 0 (1 / 5)) := by
  intro y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hs := analyticOnNhd_sBranch y (Metric.mem_ball.2 (by rwa [dist_zero_right]))
  have hs0 : sBranch y ≠ 0 := fun h ↦ by
    have hre := re_sBranch_pos_of_norm_lt hy
    simp [h] at hre
  have h1s := one_sub_add_sBranch_ne_zero hy
  unfold diagG0Branch
  exact ((analyticAt_const.sub analyticAt_id).sub (analyticAt_id.pow 3)).div
    (hs.mul ((analyticAt_const.sub analyticAt_id).add hs)) (mul_ne_zero hs0 h1s)

private lemma denom_laurent_factor {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    1 - 2 * y - y ^ 2 - x * y - y ^ 2 / x =
      (-y / x) * (x - (aPoly y - sBranch y) / (2 * y)) *
        (x - (aPoly y + sBranch y) / (2 * y)) := by
  rw [aPoly_def]
  field_simp [hx, hy]
  ring_nf
  rw [sBranch_sq, qPoly_def]
  ring

private lemma rational_laurent_eq {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (1 + x) * (1 + y / x) / (1 - x * (y / x) * (2 + x + (y / x) + x * (y / x))) =
      -((1 + x) * (x + y)) /
        (y * (x - y * mBranch y) * (x - (aPoly y + sBranch y) / (2 * y))) := by
  have hxm : (aPoly y - sBranch y) / (2 * y) = y * mBranch y := by
    rw [mBranch_def]
    simp only [hy, ↓reduceIte]
    field_simp [hy]
  have hden : 1 - x * (y / x) * (2 + x + (y / x) + x * (y / x)) =
      1 - 2 * y - y ^ 2 - x * y - y ^ 2 / x := by
    field_simp [hx]
    ring
  rw [hden, denom_laurent_factor hx hy, hxm]
  have hnum : (1 + x) * (1 + y / x) = (1 + x) * (x + y) / x := by
    field_simp [hx]
  rw [hnum]
  by_cases hzero : (x - y * mBranch y) * (x - (aPoly y + sBranch y) / (2 * y)) = 0
  · rcases mul_eq_zero.1 hzero with h1 | h2
    · simp [h1]
    · simp [h2]
  · have h1 : x - y * mBranch y ≠ 0 := left_ne_zero_of_mul hzero
    have h2 : x - (aPoly y + sBranch y) / (2 * y) ≠ 0 := right_ne_zero_of_mul hzero
    field_simp [hx, hy, h1, h2]

private lemma mBranch_norm_le_one {y : ℂ} (hy : ‖y‖ < 1 / 40) : ‖mBranch y‖ ≤ 1 := by
  have hy5 : ‖y‖ < 1 / 5 := by linarith
  rw [mBranch_eq_of_norm_lt hy5]
  have hre_a : (1 / 2 : ℝ) ≤ (aPoly y).re := by
    rw [aPoly_def]
    have h1 : ‖2 * y + y ^ 2‖ ≤ 2 * ‖y‖ + ‖y‖ ^ 2 :=
      (norm_add_le (2 * y) (y ^ 2)).trans_eq (by simp [norm_pow])
    have h2 : 2 * ‖y‖ + ‖y‖ ^ 2 < 1 / 2 := by nlinarith [norm_nonneg y]
    have hre : |(2 * y + y ^ 2).re| ≤ ‖2 * y + y ^ 2‖ := Complex.abs_re_le_norm _
    have ha_re : (1 - 2 * y - y ^ 2).re = 1 - (2 * y + y ^ 2).re := by simp; ring
    rw [ha_re]
    linarith [(abs_le.1 hre).2]
  have hre_s : 0 < (sBranch y).re := re_sBranch_pos_of_norm_lt hy5
  have hden_norm : 1 / 2 ≤ ‖aPoly y + sBranch y‖ := by
    have hle : (1 / 2 : ℝ) ≤ (aPoly y + sBranch y).re := by
      rw [Complex.add_re]; linarith
    exact hle.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hnum_norm : ‖2 * y‖ ≤ 1 / 20 := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  rw [norm_div]
  calc
    ‖2 * y‖ / ‖aPoly y + sBranch y‖ ≤ (1 / 20) / (1 / 2) :=
        div_le_div₀ (by norm_num) hnum_norm (by positivity) hden_norm
    _ ≤ 1 := by norm_num

private lemma outer_pole_norm_gt {y : ℂ} (hy0 : y ≠ 0) (hy : ‖y‖ < 1 / 40) :
    1 < ‖(aPoly y + sBranch y) / (2 * y)‖ := by
  have hy5 : ‖y‖ < 1 / 5 := by linarith
  have hre_a : (1 / 2 : ℝ) ≤ (aPoly y).re := by
    rw [aPoly_def]
    have h1 : ‖2 * y + y ^ 2‖ ≤ 2 * ‖y‖ + ‖y‖ ^ 2 :=
      (norm_add_le (2 * y) (y ^ 2)).trans_eq (by simp [norm_pow])
    have h2 : 2 * ‖y‖ + ‖y‖ ^ 2 < 1 / 2 := by nlinarith [norm_nonneg y]
    have hre : |(2 * y + y ^ 2).re| ≤ ‖2 * y + y ^ 2‖ := Complex.abs_re_le_norm _
    have ha_re : (1 - 2 * y - y ^ 2).re = 1 - (2 * y + y ^ 2).re := by simp; ring
    rw [ha_re]
    linarith [(abs_le.1 hre).2]
  have hre_s : 0 < (sBranch y).re := re_sBranch_pos_of_norm_lt hy5
  have hden_norm : 1 / 2 ≤ ‖aPoly y + sBranch y‖ := by
    have hle : (1 / 2 : ℝ) ≤ (aPoly y + sBranch y).re := by
      rw [Complex.add_re]; linarith
    exact hle.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  rw [norm_div, norm_mul, Complex.norm_ofNat]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  rw [lt_div_iff₀ (by positivity)]
  linarith

private lemma inner_pole_norm_lt {y : ℂ} (hy : ‖y‖ < 1 / 40) : ‖y * mBranch y‖ < 1 / 2 := by
  rw [norm_mul]
  calc
    ‖y‖ * ‖mBranch y‖ ≤ ‖y‖ * 1 :=
        mul_le_mul_of_nonneg_left (mBranch_norm_le_one hy) (norm_nonneg _)
    _ < 1 / 2 := by linarith

private lemma circleIntegral_tComplex_div_eq_diagSeries (k : ℤ) {y : ℂ} (hy : ‖y‖ < 1 / 40) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ x in C((0 : ℂ), (1 / 2 : ℝ)), tComplex x (y / x) / x ^ (1 + k)) = diagSeries k y := by
  have hR_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hR_ne : (1 / 2 : ℝ) ≠ 0 := hR_pos.ne'
  have hcirc_ne : ∀ θ : ℝ, circleMap (0 : ℂ) (1 / 2 : ℝ) θ ≠ 0 := fun θ ↦
    circleMap_ne_center hR_ne
  have hcirc_norm : ∀ θ : ℝ, ‖circleMap (0 : ℂ) (1 / 2 : ℝ) θ‖ = 1 / 2 := fun θ ↦ by simp
  have hhalf_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hxy_half : (1 + ‖(1 / 2 : ℂ)‖) ^ 2 * ‖y / (1 / 2 : ℂ)‖ < 1 := by
    simp only [norm_div, Complex.norm_ofNat, norm_one]
    nlinarith
  have hsum_half := summable_norm_zpow_mul_diagSeries hhalf_ne hxy_half
  have hsum_const : Summable fun m : ℤ ↦
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (-(1 + k)) * ‖(1 / 2 : ℂ) ^ m * diagSeries m y‖ :=
    hsum_half.mul_left _
  have hdom : HasSum
      (fun m : ℤ ↦ ∮ x in C((0 : ℂ), (1 / 2 : ℝ)),
        (x ^ m * diagSeries m y) / x ^ (1 + k))
      (∮ x in C((0 : ℂ), (1 / 2 : ℝ)), tComplex x (y / x) / x ^ (1 + k)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m θ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (-(1 + k)) *
        ‖(1 / 2 : ℂ) ^ m * diagSeries m y‖) ?_ ?_ ?_ ?_ ?_
    · intro m
      have hc_cm : Continuous fun θ : ℝ ↦ circleMap (0 : ℂ) (1 / 2 : ℝ) θ :=
        continuous_circleMap 0 (1 / 2)
      have hc : Continuous fun θ : ℝ ↦
          deriv (circleMap (0 : ℂ) (1 / 2 : ℝ)) θ •
            (((circleMap (0 : ℂ) (1 / 2 : ℝ) θ) ^ m * diagSeries m y) /
              (circleMap (0 : ℂ) (1 / 2 : ℝ) θ) ^ (1 + k)) := by
        simp only [deriv_circleMap]
        exact (hc_cm.mul continuous_const).smul
          (((hc_cm.zpow₀ _ fun θ ↦ Or.inl (hcirc_ne θ)).mul continuous_const).div
            (hc_cm.zpow₀ _ fun θ ↦ Or.inl (hcirc_ne θ))
            fun θ ↦ zpow_ne_zero _ (hcirc_ne θ))
      exact hc.aestronglyMeasurable
    · intro m
      refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      simp only [deriv_circleMap, smul_eq_mul, norm_mul, norm_div, Complex.norm_I, mul_one,
        norm_zpow, hcirc_norm, hhalf_norm]
      have hinv : ((1 / 2 : ℝ) ^ (1 + k))⁻¹ = (1 / 2 : ℝ) ^ (-(1 + k)) :=
        (zpow_neg (1 / 2 : ℝ) (1 + k)).symm
      rw [div_eq_mul_inv _ ((1 / 2 : ℝ) ^ (1 + k)), hinv]
      ring_nf
      exact le_rfl
    · exact Filter.Eventually.of_forall fun _ _ ↦ hsum_const
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      have hxy_θ : (1 + ‖circleMap (0 : ℂ) (1 / 2 : ℝ) θ‖) ^ 2 *
          ‖y / circleMap (0 : ℂ) (1 / 2 : ℝ) θ‖ < 1 := by
        rw [norm_div, hcirc_norm]
        nlinarith
      have hlaur := tComplex_div_eq_tsum_diagSeries (hcirc_ne θ) hxy_θ
      have hmul := (hlaur.div_const ((circleMap (0 : ℂ) (1 / 2 : ℝ) θ) ^ (1 + k))).const_smul
        (deriv (circleMap (0 : ℂ) (1 / 2 : ℝ)) θ)
      simpa [smul_eq_mul] using hmul
  have heval : ∀ m : ℤ,
      (∮ x in C((0 : ℂ), (1 / 2 : ℝ)), (x ^ m * diagSeries m y) / x ^ (1 + k)) =
        if m = k then 2 * Real.pi * Complex.I * diagSeries k y else 0 := by
    intro m
    have hcongr : (∮ x in C((0 : ℂ), (1 / 2 : ℝ)), (x ^ m * diagSeries m y) / x ^ (1 + k)) =
        ∮ x in C((0 : ℂ), (1 / 2 : ℝ)), diagSeries m y * (x - 0) ^ (m - 1 - k) := by
      refine circleIntegral.integral_congr hR_pos.le fun x hx ↦ ?_
      have hx0 : x ≠ 0 := by
        rw [Metric.mem_sphere, dist_zero_right] at hx
        intro h0
        simp [h0] at hx
      rw [sub_zero, show m - 1 - k = m - (1 + k) by omega, zpow_sub₀ hx0]
      ring
    rw [hcongr, circleIntegral.integral_const_mul]
    split_ifs with hmk
    · subst hmk
      rw [show m - 1 - m = (-1 : ℤ) by omega]
      have hinv : (fun x : ℂ ↦ (x - 0) ^ (-1 : ℤ)) = fun x ↦ (x - 0)⁻¹ := by
        ext x; rw [zpow_neg_one]
      rw [hinv, circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hR_pos)]
      ring
    · rw [circleIntegral.integral_sub_zpow_of_ne (by omega : m - 1 - k ≠ -1), mul_zero]
  have hsingle : (∮ x in C((0 : ℂ), (1 / 2 : ℝ)), tComplex x (y / x) / x ^ (1 + k)) =
      2 * Real.pi * Complex.I * diagSeries k y := by
    have hsum_single := hdom.congr_fun fun m ↦ (heval m).symm
    have hval := (hasSum_ite_eq k (2 * Real.pi * Complex.I * diagSeries k y)).unique hsum_single
    exact hval.symm
  rw [hsingle, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma diagSeries_neg_pos_small {y : ℂ} (hy0 : y ≠ 0) (hy : ‖y‖ < 1 / 40)
    (k : ℕ) (hk : 1 ≤ k) :
    diagSeries (-(k : ℤ)) y =
      -((1 + y * mBranch y) * (y * mBranch y + y)) * (y * mBranch y) ^ (k - 1) /
        (y * (y * mBranch y - (aPoly y + sBranch y) / (2 * y))) := by
  have hR_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hx1_lt : y * mBranch y ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact inner_pole_norm_lt hy
  have hx2_gt : 1 < ‖(aPoly y + sBranch y) / (2 * y)‖ := outer_pole_norm_gt hy0 hy
  let x₂ : ℂ := (aPoly y + sBranch y) / (2 * y)
  let F : ℂ → ℂ := fun x ↦ -((1 + x) * (x + y)) * x ^ (k - 1) / (y * (x - x₂))
  have hF_diff : DifferentiableOn ℂ F (Metric.closedBall 0 (1 / 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hx_sub : x - x₂ ≠ 0 := by
      intro h0
      have hnorm : ‖x‖ = ‖x₂‖ := by rw [sub_eq_zero.1 h0]
      linarith
    have hnum : DifferentiableAt ℂ (fun x : ℂ ↦ -((1 + x) * (x + y)) * x ^ (k - 1)) x := by
      fun_prop
    have hden : DifferentiableAt ℂ (fun x : ℂ ↦ y * (x - x₂)) x := by fun_prop
    exact (hnum.div hden (mul_ne_zero hy0 hx_sub)).differentiableWithinAt
  have hcif := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (c := (0 : ℂ)) (R := 1 / 2) (s := ∅) Set.countable_empty hx1_lt hF_diff.continuousOn
    fun z hz ↦ hF_diff.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz.1)
  have hcongr : (∮ x in C((0 : ℂ), (1 / 2 : ℝ)), tComplex x (y / x) / x ^ (1 + (-(k : ℤ)))) =
      ∮ x in C((0 : ℂ), (1 / 2 : ℝ)), (x - y * mBranch y)⁻¹ • F x := by
    refine circleIntegral.integral_congr hR_pos.le fun x hx ↦ ?_
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
    have hx_sub1 : x - y * mBranch y ≠ 0 := by
      intro h0
      have hnorm : ‖x‖ = ‖y * mBranch y‖ := by rw [sub_eq_zero.1 h0]
      linarith [inner_pole_norm_lt hy]
    have hx_sub2 : x - x₂ ≠ 0 := by
      intro h0
      have hnorm : ‖x‖ = ‖x₂‖ := by rw [sub_eq_zero.1 h0]
      linarith
    have hxy : (1 + ‖x‖) ^ 2 * ‖y / x‖ < 1 := by
      rw [norm_div, hx]
      nlinarith
    have hden : 1 - x * (y / x) * (2 + x + y / x + x * (y / x)) ≠ 0 := by
      have hfac : 1 - x * (y / x) * (2 + x + y / x + x * (y / x)) =
          (-y / x) * (x - y * mBranch y) * (x - x₂) := by
        have hxm : (aPoly y - sBranch y) / (2 * y) = y * mBranch y := by
          rw [mBranch_def]
          simp only [hy0, ↓reduceIte]
          field_simp [hy0]
        calc
          1 - x * (y / x) * (2 + x + y / x + x * (y / x))
            = 1 - 2 * y - y ^ 2 - x * y - y ^ 2 / x := by field_simp [hx0]; ring
          _ = (-y / x) * (x - (aPoly y - sBranch y) / (2 * y)) * (x - x₂) :=
              denom_laurent_factor hx0 hy0
          _ = (-y / x) * (x - y * mBranch y) * (x - x₂) := by rw [hxm]
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.2 hy0) hx0) hx_sub1) hx_sub2
    rw [tComplex_rational hxy hden, rational_laurent_eq hx0 hy0]
    have hpow_eq : x ^ (1 + (-(k : ℤ))) = (x ^ (k - 1))⁻¹ := by
      have hexp : 1 + (-(k : ℤ)) = -((k - 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast]
    rw [div_eq_mul_inv _ (x ^ (1 + (-(k : ℤ)))), hpow_eq, inv_inv]
    dsimp only [F, x₂]
    change -((1 + x) * (x + y)) /
        (y * (x - y * mBranch y) * (x - (aPoly y + sBranch y) / (2 * y))) * x ^ (k - 1) =
      (x - y * mBranch y)⁻¹ *
        (-((1 + x) * (x + y)) * x ^ (k - 1) / (y * (x - (aPoly y + sBranch y) / (2 * y))))
    field_simp [hy0, hx_sub1, hx_sub2]
  have hint := (circleIntegral_tComplex_div_eq_diagSeries (-(k : ℤ)) hy).symm
  rw [hcongr, hcif, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul] at hint
  · exact hint
  · exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero

private lemma mul_one_add_pole_eq {y : ℂ} (hy0 : y ≠ 0) :
    (1 + y * mBranch y) * (y * mBranch y + y) = (1 - y) * mBranch y := by
  set x₁ : ℂ := y * mBranch y
  set x₂ : ℂ := (aPoly y + sBranch y) / (2 * y)
  have hxm : x₁ = (aPoly y - sBranch y) / (2 * y) := by
    dsimp [x₁]
    rw [mBranch_def]
    simp only [hy0, ↓reduceIte]
    field_simp [hy0]
  have hsum : x₁ + x₂ = aPoly y / y := by
    rw [hxm]
    dsimp [x₂]
    field_simp [hy0]
    ring
  have hprod : x₁ * x₂ = y := by
    rw [hxm]
    dsimp [x₂]
    have hdiff : (aPoly y - sBranch y) * (aPoly y + sBranch y) = 4 * y ^ 3 := by
      calc
        (aPoly y - sBranch y) * (aPoly y + sBranch y) = aPoly y ^ 2 - sBranch y ^ 2 := by ring
        _ = aPoly y ^ 2 - qPoly y := by rw [sBranch_sq]
        _ = 4 * y ^ 3 := aPoly_sq_sub_qPoly y
    field_simp [hy0]
    linear_combination hdiff
  have hx₁_sq : x₁ ^ 2 - (aPoly y / y) * x₁ + y = 0 := by
    rw [← hsum, ← hprod]
    ring
  have hy_eq : y * ((1 + x₁) * (x₁ + y)) = (1 - y) * x₁ := by
    have hcomb : y * ((1 + x₁) * (x₁ + y)) - (1 - y) * x₁ =
        y * (x₁ ^ 2 - (aPoly y / y) * x₁ + y) := by
      rw [aPoly_def]
      field_simp [hy0]
      ring
    rw [hx₁_sq, mul_zero] at hcomb
    exact sub_eq_zero.1 hcomb
  apply mul_left_cancel₀ hy0
  calc
    y * ((1 + x₁) * (x₁ + y)) = (1 - y) * x₁ := hy_eq
    _ = y * ((1 - y) * mBranch y) := by dsimp [x₁]; ring

private lemma neg_branch_simplification {y : ℂ} (hy0 : y ≠ 0) (hy : ‖y‖ < 1 / 40) :
    -((1 + y * mBranch y) * (y * mBranch y + y)) /
        (y * (y * mBranch y - (aPoly y + sBranch y) / (2 * y))) =
      mBranch y * ((1 - y) / sBranch y) := by
  have hy5 : ‖y‖ < 1 / 5 := by linarith
  have hs0 : sBranch y ≠ 0 := fun h ↦ by
    have hre := re_sBranch_pos_of_norm_lt hy5
    simp [h] at hre
  have hxm : y * mBranch y = (aPoly y - sBranch y) / (2 * y) := by
    rw [mBranch_def]
    simp only [hy0, ↓reduceIte]
    field_simp [hy0]
  have hdiff : y * mBranch y - (aPoly y + sBranch y) / (2 * y) = -(sBranch y / y) := by
    rw [hxm]
    field_simp [hy0]
    ring
  rw [mul_one_add_pole_eq hy0, hdiff]
  field_simp [hy0, hs0]

private lemma diagSeries_zero_small {y : ℂ} (hy0 : y ≠ 0) (hy : ‖y‖ < 1 / 40) :
    diagSeries 0 y = (1 - y - sBranch y) / (y * sBranch y) := by
  have hR_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hy5 : ‖y‖ < 1 / 5 := by linarith
  have hs0 : sBranch y ≠ 0 := fun h ↦ by
    have hre := re_sBranch_pos_of_norm_lt hy5
    simp [h] at hre
  have hm0 : mBranch y ≠ 0 := by
    rw [mBranch_eq_of_norm_lt hy5]
    exact div_ne_zero (mul_ne_zero two_ne_zero hy0) (aPoly_add_sBranch_ne_zero hy5)
  let x₁ : ℂ := y * mBranch y
  let x₂ : ℂ := (aPoly y + sBranch y) / (2 * y)
  have hx₁0 : x₁ ≠ 0 := mul_ne_zero hy0 hm0
  have hx₁_mem : x₁ ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact inner_pole_norm_lt hy
  have hx₂_gt : 1 < ‖x₂‖ := outer_pole_norm_gt hy0 hy
  let H : ℂ → ℂ := fun x ↦ -((1 + x) * (x + y)) / (y * (x - x₂))
  have hH_cont : ContinuousOn H (Metric.sphere (0 : ℂ) (1 / 2)) := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hx_sub2 : x - x₂ ≠ 0 := by
      intro h0
      have hnorm : ‖x‖ = ‖x₂‖ := by rw [sub_eq_zero.1 h0]
      linarith
    refine ContinuousAt.continuousWithinAt ?_
    have hnum : ContinuousAt (fun x : ℂ ↦ -((1 + x) * (x + y))) x :=
      ((continuousAt_const.add continuousAt_id).mul (continuousAt_id.add continuousAt_const)).neg
    exact hnum.div (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
      (mul_ne_zero hy0 hx_sub2)
  have hH_diff : DifferentiableOn ℂ H (Metric.closedBall 0 (1 / 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hx_sub : x - x₂ ≠ 0 := by
      intro h0
      have hnorm : ‖x‖ = ‖x₂‖ := by rw [sub_eq_zero.1 h0]
      linarith
    have hnum : DifferentiableAt ℂ (fun x : ℂ ↦ -((1 + x) * (x + y))) x := by fun_prop
    have hden : DifferentiableAt ℂ (fun x : ℂ ↦ y * (x - x₂)) x := by fun_prop
    exact (hnum.div hden (mul_ne_zero hy0 hx_sub)).differentiableWithinAt
  have hcif1 := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (c := (0 : ℂ)) (R := 1 / 2) (s := ∅) Set.countable_empty hx₁_mem hH_diff.continuousOn
    fun z hz ↦ hH_diff.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz.1)
  have hcif0 := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (c := (0 : ℂ)) (R := 1 / 2) (s := ∅) Set.countable_empty (Metric.mem_ball_self hR_pos)
    hH_diff.continuousOn
    fun z hz ↦ hH_diff.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz.1)
  have hint1 : CircleIntegrable (fun x ↦ (x - x₁)⁻¹ • H x) 0 (1 / 2) := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    have hinv : ContinuousOn (fun x : ℂ ↦ (x - x₁)⁻¹) (Metric.sphere 0 (1 / 2)) := by
      intro x hx
      rw [Metric.mem_sphere, dist_zero_right] at hx
      have hx_sub1 : x - x₁ ≠ 0 := by
        intro h0
        have hnorm : ‖x‖ = ‖x₁‖ := by rw [sub_eq_zero.1 h0]
        linarith [inner_pole_norm_lt hy]
      exact (continuousAt_id.sub continuousAt_const).inv₀ hx_sub1 |>.continuousWithinAt
    exact hinv.smul hH_cont
  have hint0 : CircleIntegrable (fun x ↦ (x - (0 : ℂ))⁻¹ • H x) 0 (1 / 2) := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    have hinv : ContinuousOn (fun x : ℂ ↦ (x - (0 : ℂ))⁻¹) (Metric.sphere 0 (1 / 2)) := by
      intro x hx
      rw [Metric.mem_sphere, dist_zero_right] at hx
      have hx0 : x - (0 : ℂ) ≠ 0 := by
        rw [sub_zero]
        intro h0
        simp [h0] at hx
      exact (continuousAt_id.sub continuousAt_const).inv₀ hx0 |>.continuousWithinAt
    exact hinv.smul hH_cont
  have hcongr : (∮ x in C((0 : ℂ), (1 / 2 : ℝ)), tComplex x (y / x) / x ^ (1 + (0 : ℤ))) =
      ∮ x in C((0 : ℂ), (1 / 2 : ℝ)), x₁⁻¹ * ((x - x₁)⁻¹ • H x - (x - 0)⁻¹ • H x) := by
    refine circleIntegral.integral_congr hR_pos.le fun x hx ↦ ?_
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
    have hx_sub1 : x - x₁ ≠ 0 := by
      intro h0
      have hnorm : ‖x‖ = ‖x₁‖ := by rw [sub_eq_zero.1 h0]
      linarith [inner_pole_norm_lt hy]
    have hx_sub2 : x - x₂ ≠ 0 := by
      intro h0
      have hnorm : ‖x‖ = ‖x₂‖ := by rw [sub_eq_zero.1 h0]
      linarith
    have hxy : (1 + ‖x‖) ^ 2 * ‖y / x‖ < 1 := by
      rw [norm_div, hx]
      nlinarith
    have hden : 1 - x * (y / x) * (2 + x + y / x + x * (y / x)) ≠ 0 := by
      have hfac : 1 - x * (y / x) * (2 + x + y / x + x * (y / x)) =
          (-y / x) * (x - x₁) * (x - x₂) := by
        have hxm : (aPoly y - sBranch y) / (2 * y) = x₁ := by
          dsimp [x₁]
          rw [mBranch_def]
          simp only [hy0, ↓reduceIte]
          field_simp [hy0]
        calc
          1 - x * (y / x) * (2 + x + y / x + x * (y / x))
            = 1 - 2 * y - y ^ 2 - x * y - y ^ 2 / x := by field_simp [hx0]; ring
          _ = (-y / x) * (x - (aPoly y - sBranch y) / (2 * y)) * (x - x₂) :=
              denom_laurent_factor hx0 hy0
          _ = (-y / x) * (x - x₁) * (x - x₂) := by rw [hxm]
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.2 hy0) hx0) hx_sub1) hx_sub2
    rw [add_zero, zpow_one, tComplex_rational hxy hden, rational_laurent_eq hx0 hy0]
    dsimp [H]
    simp only [sub_zero]
    change (-((1 + x) * (x + y)) / (y * (x - x₁) * (x - x₂))) / x =
      x₁⁻¹ * ((x - x₁)⁻¹ * (-((1 + x) * (x + y)) / (y * (x - x₂))) -
        x⁻¹ * (-((1 + x) * (x + y)) / (y * (x - x₂))))
    field_simp [hx0, hy0, hx₁0, hx_sub1, hx_sub2]
    ring
  have hcirc := circleIntegral_tComplex_div_eq_diagSeries 0 hy
  rw [hcongr, circleIntegral.integral_const_mul, circleIntegral.integral_sub hint1 hint0,
    hcif1, hcif0] at hcirc
  have hpi_ne : 2 * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  have hval : diagSeries 0 y = x₁⁻¹ * (H x₁ - H 0) := by
    rw [← hcirc]
    simp only [smul_eq_mul]
    field_simp [hpi_ne]
  have hH0 : x₁⁻¹ * H 0 = 1 / y := by
    have hprod : x₁ * x₂ = y := by
      have hxm : x₁ = (aPoly y - sBranch y) / (2 * y) := by
        dsimp [x₁]
        rw [mBranch_def]
        simp only [hy0, ↓reduceIte]
        field_simp [hy0]
      rw [hxm]
      dsimp [x₂]
      have hdiff : (aPoly y - sBranch y) * (aPoly y + sBranch y) = 4 * y ^ 3 := by
        calc
          (aPoly y - sBranch y) * (aPoly y + sBranch y) = aPoly y ^ 2 - sBranch y ^ 2 := by ring
          _ = aPoly y ^ 2 - qPoly y := by rw [sBranch_sq]
          _ = 4 * y ^ 3 := aPoly_sq_sub_qPoly y
      field_simp [hy0]
      linear_combination hdiff
    have hx₂0 : x₂ ≠ 0 := fun h0 ↦ by simp [h0] at hx₂_gt; norm_num at hx₂_gt
    dsimp [H]
    rw [← hprod]
    field_simp [hx₁0, hx₂0, hy0]
    ring
  have hHx1 : x₁⁻¹ * H x₁ = (1 - y) / (y * sBranch y) := by
    have hneg := neg_branch_simplification hy0 hy
    have heq : H x₁ =
        -((1 + y * mBranch y) * (y * mBranch y + y)) /
          (y * (y * mBranch y - (aPoly y + sBranch y) / (2 * y))) := rfl
    rw [heq, hneg]
    dsimp [x₁]
    field_simp [hy0, hm0, hs0]
  rw [hval, mul_sub, hHx1, hH0]
  field_simp [hy0, hs0]

/-- Closed-form analytic branch formula $G_0(y) = \mathrm{diagG0Branch}(y)$ on
`Metric.ball 0 (1 / 5)`. -/
theorem diagSeries_zero_eq_branch {y : ℂ} (hy : ‖y‖ < 1 / 5) :
    diagSeries 0 y = diagG0Branch y := by
  have hy_ball : y ∈ Metric.ball (0 : ℂ) (1 / 5) := by
    rwa [Metric.mem_ball, dist_zero_right]
  have hana_lhs : AnalyticOnNhd ℂ (diagSeries 0) (Metric.ball 0 (1 / 5)) :=
    (analyticOnNhd_diagSeries 0).mono (Metric.ball_subset_ball (by norm_num))
  have hev : diagSeries 0 =ᶠ[𝓝 0] diagG0Branch := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 40)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    by_cases hz0 : z = 0
    · subst hz0
      have h00 : gDiag 0 0 = 1 := by simp [gDiag_def, tNumInt_def]
      simp only [diagSeries_zero, h00, Nat.cast_one, diagG0Branch_def, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sBranch_zero]
      norm_num
    · exact (diagSeries_zero_small hz0 hz).trans (diagG0Branch_eq hz0 (by linarith)).symm
  exact hana_lhs.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_diagG0Branch
    (convex_ball (0 : ℂ) (1 / 5)).isPreconnected (Metric.mem_ball_self (by norm_num)) hev hy_ball

/-- Closed-form generating function for the main diagonal $G_0(y) = (1 - y - S(y)) / (y S(y))$
for $0 < \lVert y \rVert < 1 / 5$. -/
theorem diagSeries_zero_eq {y : ℂ} (hy0 : y ≠ 0) (hy : ‖y‖ < 1 / 5) :
    diagSeries 0 y = (1 - y - sBranch y) / (y * sBranch y) :=
  (diagSeries_zero_eq_branch hy).trans (diagG0Branch_eq hy0 hy)

/-- Nonsingular closed-form formula for negative diagonals $G_{-k}(y)$ on `Metric.ball 0 (1 / 5)`
when $k \ge 1$. -/
theorem diagSeries_neg_nonsingular {k : ℕ} (hk : 1 ≤ k) {y : ℂ} (hy : ‖y‖ < 1 / 5) :
    diagSeries (-(k : ℤ)) y = y ^ (k - 1) * mBranch y ^ k * ((1 - y) / sBranch y) := by
  have hy_ball : y ∈ Metric.ball (0 : ℂ) (1 / 5) := by
    rwa [Metric.mem_ball, dist_zero_right]
  have hana_lhs : AnalyticOnNhd ℂ (diagSeries (-(k : ℤ))) (Metric.ball 0 (1 / 5)) :=
    (analyticOnNhd_diagSeries (-(k : ℤ))).mono (Metric.ball_subset_ball (by norm_num))
  have hana_rhs :
      AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ (k - 1) * mBranch z ^ k * ((1 - z) / sBranch z))
        (Metric.ball 0 (1 / 5)) := by
    intro z hz
    have hz' : ‖z‖ < 1 / 5 := by rwa [Metric.mem_ball, dist_zero_right] at hz
    have hs0 : sBranch z ≠ 0 := fun h ↦ by
      have hre := re_sBranch_pos_of_norm_lt hz'
      simp [h] at hre
    have hm := analyticOnNhd_mBranch z hz
    have hs := analyticOnNhd_sBranch z hz
    exact ((analyticAt_id.pow (k - 1)).mul (hm.pow k)).mul
      ((analyticAt_const.sub analyticAt_id).div hs hs0)
  have hev : diagSeries (-(k : ℤ)) =ᶠ[𝓝 0]
      fun z : ℂ ↦ z ^ (k - 1) * mBranch z ^ k * ((1 - z) / sBranch z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 40)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    by_cases hz0 : z = 0
    · subst hz0
      have hk0 : k ≠ 0 := by omega
      have hneg : gDiag (-(k : ℤ)) 0 = 0 := gDiag_eq_zero_of_add_lt_zero (by omega)
      simp [hneg, zero_pow hk0]
    · rw [diagSeries_neg_pos_small hz0 hz k hk]
      have hfrac :
          -((1 + z * mBranch z) * (z * mBranch z + z)) * (z * mBranch z) ^ (k - 1) /
              (z * (z * mBranch z - (aPoly z + sBranch z) / (2 * z))) =
            (-((1 + z * mBranch z) * (z * mBranch z + z)) /
              (z * (z * mBranch z - (aPoly z + sBranch z) / (2 * z)))) *
                (z * mBranch z) ^ (k - 1) := by
        ring
      rw [hfrac, neg_branch_simplification hz0 hz, mul_pow]
      have hpow : mBranch z * mBranch z ^ (k - 1) = mBranch z ^ k := by
        calc
          mBranch z * mBranch z ^ (k - 1) = mBranch z ^ (1 + (k - 1)) := by
              rw [pow_add, pow_one]
          _ = mBranch z ^ k := by rw [Nat.add_sub_of_le hk]
      calc
        mBranch z * ((1 - z) / sBranch z) * (z ^ (k - 1) * mBranch z ^ (k - 1))
          = z ^ (k - 1) * (mBranch z * mBranch z ^ (k - 1)) * ((1 - z) / sBranch z) := by ring
        _ = z ^ (k - 1) * mBranch z ^ k * ((1 - z) / sBranch z) := by rw [hpow]
  exact hana_lhs.eqOn_of_preconnected_of_eventuallyEq hana_rhs
    (convex_ball (0 : ℂ) (1 / 5)).isPreconnected (Metric.mem_ball_self (by norm_num)) hev hy_ball

/-- Closed-form generating function for negative diagonals
$G_{-k}(y) = y^k M(y)^k (G_0(y) + 1 / y)$ when $k \ge 1$ and $\lVert y \rVert < 1 / 5$. -/
theorem diagSeries_neg_eq {k : ℕ} (hk : 1 ≤ k) {y : ℂ} (hy : ‖y‖ < 1 / 5) :
    diagSeries (-(k : ℤ)) y = y ^ k * mBranch y ^ k * (diagSeries 0 y + 1 / y) := by
  by_cases hy0 : y = 0
  · subst hy0
    have hk0 : k ≠ 0 := by omega
    have hneg : gDiag (-(k : ℤ)) 0 = 0 := gDiag_eq_zero_of_add_lt_zero (by omega)
    simp [hneg, zero_pow hk0]
  · rw [diagSeries_neg_nonsingular hk hy, diagSeries_zero_eq hy0 hy]
    have hs0 : sBranch y ≠ 0 := fun h ↦ by
      have hre := re_sBranch_pos_of_norm_lt hy
      simp [h] at hre
    have hsum : (1 - y - sBranch y) / (y * sBranch y) + 1 / y = (1 - y) / (y * sBranch y) := by
      field_simp [hy0, hs0]
      ring
    rw [hsum]
    have hyk : y ^ k = y ^ (k - 1) * y := by
      calc
        y ^ k = y ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
        _ = y ^ (k - 1) * y := by rw [pow_add, pow_one]
    rw [hyk]
    field_simp [hy0, hs0]

/-- Closed-form generating function for positive diagonals
$G_k(y) = M(y)^k (G_0(y) + 1 / y)$ when $k \ge 1$, $y \ne 0$, and $\lVert y \rVert < 1 / 5$. -/
theorem diagSeries_pos_eq {k : ℕ} (hk : 1 ≤ k) {y : ℂ} (hy0 : y ≠ 0) (hy : ‖y‖ < 1 / 5) :
    diagSeries (k : ℤ) y = mBranch y ^ k * (diagSeries 0 y + 1 / y) := by
  rw [diagSeries_eq_div_pow k hy0 (by linarith), diagSeries_neg_eq hk hy]
  have hyk : y ^ k ≠ 0 := pow_ne_zero k hy0
  field_simp [hyk]

/-- Cleared-denominator identity $2^k y^{2k + 1} G_k(y) = ((1 - y) / S(y)) (A(y) - S(y))^k$
for $k \ge 1$ and $\lVert y \rVert < 1 / 5$. -/
theorem two_pow_mul_pow_mul_diagSeries_pos {k : ℕ} (hk : 1 ≤ k) {y : ℂ} (hy : ‖y‖ < 1 / 5) :
    2 ^ k * y ^ (2 * k + 1) * diagSeries (k : ℤ) y =
      ((1 - y) / sBranch y) * (aPoly y - sBranch y) ^ k := by
  have hk0 : k ≠ 0 := by omega
  by_cases hy0 : y = 0
  · subst hy0
    simp [zero_pow hk0]
  · rw [diagSeries_pos_eq hk hy0 hy, diagSeries_zero_eq hy0 hy, mBranch_def]
    simp only [hy0, ↓reduceIte]
    have hs0 : sBranch y ≠ 0 := fun h ↦ by
      have hre := re_sBranch_pos_of_norm_lt hy
      simp [h] at hre
    have hsum : (1 - y - sBranch y) / (y * sBranch y) + 1 / y = (1 - y) / (y * sBranch y) := by
      field_simp [hy0, hs0]
      ring
    rw [hsum, div_pow, mul_pow, ← pow_mul]
    have hyk : y ^ (2 * k + 1) = y * y ^ (2 * k) := by
      rw [pow_succ']
    rw [hyk]
    have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    have hy2k : y ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hy0
    field_simp [h2k, hy0, hy2k, hs0]

end Papers.arxiv_2607_17102
