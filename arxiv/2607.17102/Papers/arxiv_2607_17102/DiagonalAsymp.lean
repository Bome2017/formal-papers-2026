module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven E. Landsburg, "Some Integer Sequences Arising From Game Theory", arXiv:2607.17102v1 (2026),
https://arxiv.org/abs/2607.17102. Original paper copyright (c) 2026 Steven E. Landsburg, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_17102/README.md. -/

public import Mathlib.Data.Finset.NatAntidiagonal
public import Papers.arxiv_2607_17102.ZetaRoot

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.TaylorSeries
import Papers.arxiv_2607_17102.SimpleProtocols

/-!
# Off-Diagonal Asymptotics and Uniform $t$-Number Bounds (`arXiv:2607.17102v1`, Sections 6–7)

This module formalizes Sections 6 and 7 (`vercounts-arxiv.tex`, lines 469–556) of Steven E.
Landsburg, *Some Integer Sequences Arising From Game Theory* (`arXiv:2607.17102v1`).

Section 6 introduces $P(y) = 2 y^2 M(y) = A(y) - \sqrt{R(y)}(1 - y / \zeta)^{1/2}$ (Notation 6.1),
expresses $G_k(y)$ via $P(y)^k$ (Lemma 6.2), expands $2^k y^{2k+1} G_k(y)$ binomially, analyzes the
Taylor coefficients of the $j = 0$, odd $j$, and positive even $j$ summands on `Metric.ball 0 zeta`,
and proves the asymptotic expansion and equivalence for $g(k, n)$ when $k \ge 1$ (Theorem 6.3) and
for all $k \in \mathbb{N}$ (Remark 6.4). Section 7 translates these asymptotics to $t(j + k, j)$
(Theorem 7.1) and proves the uniform bound $t(i, j) = O(\zeta^{-(i + j) / 2})$ (Theorem 7.2) via
$s(p) = \sum_{i + j = p} t(i, j)$, $S(z) = T(z, z)$, and the Tribonacci recurrence for $s(p)$.

## Main declarations

- `pBranch`, `pBranch_eq_two_mul_sq_mul_mBranch`, `pBranch_eq_aPoly_sub_rSqrt_mul`, `aPoly_zeta`,
  `diagSeries_pos_eq_pBranch_pow`: Notation 6.1 and Lemma 6.2.
- `two_pow_mul_pow_mul_diagSeries_eq_sum`, `two_pow_mul_gDiag_pos_isBigO`, `gDiag_pos_isBigO`,
  `gDiag_pos_isEquivalent`, `gDiag_nat_isBigO`, `gDiag_nat_isEquivalent`: eq. `(6.1)`, repaired
  eq. `(6.3)`, Theorem 6.3(a)–(b), and Remark 6.4.
- `tNum_diag_isBigO`, `tNum_diag_isEquivalent`: Theorem 7.1(a)–(b).
- `sDiag`, `sDiagSeries`, `sDiagSeries_eq_tComplex`, `sDiagSeries_rational`,
  `sqrt_zeta_smallest_root_sDiagDenom`, `sDiag_add_three`, `sDiag_le_two_mul_zeta_rpow`,
  `sDiag_isBigO`, `tNum_le_two_mul_zeta_rpow`, `tNum_isBigO_top`: Theorem 7.2 and supporting API.

## Source correspondence

`vercounts-arxiv.tex`, Sections 6–7 (lines 469–556):
- **Notation 6.1** (lines 471–472, 520): `pBranch`, `pBranch_eq_two_mul_sq_mul_mBranch`,
  `pBranch_eq_aPoly_sub_rSqrt_mul`, `aPoly_zeta`.
- **Lemma 6.2** (lines 474–476): `diagSeries_pos_eq_pBranch_pow`.
- **Theorem 6.3 & Eqs. (6.1)–(6.3)** (lines 479–523): `two_pow_mul_pow_mul_diagSeries_eq_sum`,
  `two_pow_mul_gDiag_pos_isBigO`, `gDiag_pos_isBigO`, `gDiag_pos_isEquivalent`.
- **Remark 6.4** (line 525): `gDiag_nat_isBigO`, `gDiag_nat_isEquivalent`.
- **Theorem 7.1** (lines 531–543): `tNum_diag_isBigO`, `tNum_diag_isEquivalent`.
- **Theorem 7.2** (lines 547–555): `sDiag`, `sDiagSeries`, `sDiagSeries_eq_tComplex`,
  `sDiagSeries_rational`, `sqrt_zeta_smallest_root_sDiagDenom`, `sDiag_add_three`,
  `sDiag_le_two_mul_zeta_rpow`, `sDiag_isBigO`, `tNum_le_two_mul_zeta_rpow`, `tNum_isBigO_top`.
-/

@[expose] public section

open scoped Asymptotics Topology Real

namespace Papers.arxiv_2607_17102

/-! ### Section 6: Notation 6.1 and Lemma 6.2 -/

/-- Auxiliary branch $P(y) = A(y) - S(y)$. -/
noncomputable def pBranch (y : ℂ) : ℂ := aPoly y - sBranch y

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».pBranch`. -/
theorem pBranch_def (y : ℂ) : pBranch y = aPoly y - sBranch y := rfl

@[simp] theorem pBranch_zero : pBranch 0 = 0 := by simp [pBranch_def]

/-- Relation $P(y) = 2 y^2 M(y)$ valid for all $y \in \mathbb{C}$. -/
theorem pBranch_eq_two_mul_sq_mul_mBranch (y : ℂ) : pBranch y = 2 * y ^ 2 * mBranch y := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  · rw [pBranch_def, mBranch_def]; simp only [hy0, ↓reduceIte]
    have hy2 : 2 * y ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hy0)
    field_simp [hy2]

/-- Principal-branch factorization $P(y) = A(y) - \sqrt{R(y)}(1 - y / \zeta)^{1/2}$ on
`‖y‖ < 1 / 5`. -/
theorem pBranch_eq_aPoly_sub_rSqrt_mul {y : ℂ} (hy : ‖y‖ < 1 / 5) :
    pBranch y = aPoly y - rSqrt y * (1 - y / (zeta : ℂ)) ^ (1 / 2 : ℂ) := by
  rw [pBranch_def, sBranch_eq_rSqrt_mul hy]

/-- Exact evaluation $A(\zeta) = 2 \zeta \sqrt{\zeta} = 2 \zeta^{3/2}$ at the dominant singularity
$\zeta$. -/
theorem aPoly_zeta : aPoly (zeta : ℂ) = ((2 * zeta * Real.sqrt zeta : ℝ) : ℂ) := by
  have hζ_pos : 0 < zeta := zeta_pos
  have ha_pos : 0 < 1 - 2 * zeta - zeta ^ 2 := by nlinarith [zeta_lt]
  have hrhs_pos : 0 < 2 * zeta * Real.sqrt zeta :=
    mul_pos (mul_pos two_pos hζ_pos) (Real.sqrt_pos.2 hζ_pos)
  have h1 : (1 - 2 * zeta - zeta ^ 2) ^ 2 = 4 * zeta ^ 3 := by
    linear_combination (1 - zeta) * zeta_spec
  have h2 : (2 * zeta * Real.sqrt zeta) ^ 2 = 4 * zeta ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hζ_pos.le]; ring
  have hreal : 1 - 2 * zeta - zeta ^ 2 = 2 * zeta * Real.sqrt zeta := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans h2.symm) with hpos | hneg
    · exact hpos
    · linarith
  rw [aPoly_def, ← hreal]; push_cast; ring

/-- Closed-form representation of $G_k(y)$ in terms of $P(y)^k$ for $k \ge 1$,
$y \ne 0$, and `‖y‖ < 1 / 5`:
$$G_k(y) = \frac{1 - y}{2^k y^{2k + 1}} \cdot
  \frac{1}{\sqrt{R(y)}(1 - y / \zeta)^{1/2}} \cdot P(y)^k.$$ -/
theorem diagSeries_pos_eq_pBranch_pow {k : ℕ} (hk : 1 ≤ k) {y : ℂ} (hy0 : y ≠ 0)
    (hy : ‖y‖ < 1 / 5) :
    diagSeries (k : ℤ) y =
      ((1 - y) / (2 ^ k * y ^ (2 * k + 1))) *
        (1 / (rSqrt y * (1 - y / (zeta : ℂ)) ^ (1 / 2 : ℂ))) * pBranch y ^ k := by
  have hclear := two_pow_mul_pow_mul_diagSeries_pos hk hy
  rw [← pBranch_def, sBranch_eq_rSqrt_mul hy] at hclear
  have h2k : (2 : ℂ) ^ k * y ^ (2 * k + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k two_ne_zero) (pow_ne_zero (2 * k + 1) hy0)
  have hdiv : diagSeries (k : ℤ) y =
      (((1 - y) / (rSqrt y * (1 - y / (zeta : ℂ)) ^ (1 / 2 : ℂ))) * pBranch y ^ k) /
        (2 ^ k * y ^ (2 * k + 1)) := (eq_div_iff h2k).2 (by linear_combination hclear)
  rw [hdiv]; ring

/-! ### Binomial expansion (Eq. 6.1) and Taylor coefficient decomposition -/

private lemma cpow_half_pow {w : ℂ} (hw : w ≠ 0) (j : ℕ) :
    (w ^ (1 / 2 : ℂ)) ^ j = w ^ ((j : ℂ) / 2) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, ← Complex.cpow_add _ _ hw]; congr 1; push_cast; ring

private lemma one_sub_div_zeta_re_pos {y : ℂ} (hy : ‖y‖ < zeta) :
    0 < (1 - y / (zeta : ℂ)).re := by
  have hdiv_lt : ‖y / (zeta : ℂ)‖ < 1 := by
    rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg zeta_pos.le, div_lt_one zeta_pos]
  have hre_le : |(y / (zeta : ℂ)).re| ≤ ‖y / (zeta : ℂ)‖ := Complex.abs_re_le_norm _
  have hsub : (1 - y / (zeta : ℂ)).re = 1 - (y / (zeta : ℂ)).re := by simp
  linarith [(abs_le.1 hre_le).2]

private lemma one_sub_div_zeta_ne_zero {y : ℂ} (hy : ‖y‖ < zeta) :
    1 - y / (zeta : ℂ) ≠ 0 := by
  intro h0; have hre := one_sub_div_zeta_re_pos hy; simp [h0] at hre

/-- Binomial expansion of $2^k y^{2k + 1} G_k(y)$ on `‖y‖ < 1 / 5` for $k \ge 1$:
$$2^k y^{2k + 1} G_k(y) = \sum_{j = 0}^{k} (1 - y) (-1)^j \binom{k}{j} A(y)^{k - j}
  \sqrt{R(y)}^{\, j - 1} (1 - y / \zeta)^{(j - 1) / 2}.$$ -/
theorem two_pow_mul_pow_mul_diagSeries_eq_sum {k : ℕ} (hk : 1 ≤ k) {y : ℂ} (hy : ‖y‖ < 1 / 5) :
    2 ^ k * y ^ (2 * k + 1) * diagSeries (k : ℤ) y =
      ∑ j ∈ Finset.range (k + 1),
        (1 - y) * (-1) ^ j * (k.choose j : ℂ) * aPoly y ^ (k - j) *
          rSqrt y ^ ((j : ℤ) - 1) * (1 - y / (zeta : ℂ)) ^ (((j : ℂ) - 1) / 2) := by
  rw [two_pow_mul_pow_mul_diagSeries_pos hk hy, sBranch_eq_rSqrt_mul hy]
  set u : ℂ := rSqrt y
  set w : ℂ := 1 - y / (zeta : ℂ)
  have hu0 : u ≠ 0 := rSqrt_ne_zero_of_norm_lt (by linarith : ‖y‖ < 1 / 2)
  have hw0 : w ≠ 0 := one_sub_div_zeta_ne_zero (hy.trans one_fifth_lt_zeta)
  have hpow : (aPoly y - u * w ^ (1 / 2 : ℂ)) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (-1) ^ j * (k.choose j : ℂ) * aPoly y ^ (k - j) * u ^ j * (w ^ (1 / 2 : ℂ)) ^ j := by
    rw [show aPoly y - u * w ^ (1 / 2 : ℂ) = -(u * w ^ (1 / 2 : ℂ)) + aPoly y by ring, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_pow, mul_pow]; ring
  rw [hpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hu_pow : u⁻¹ * u ^ j = u ^ ((j : ℤ) - 1) := by rw [zpow_sub_one₀ hu0, zpow_natCast, mul_comm]
  have hw_pow : (w ^ (1 / 2 : ℂ))⁻¹ * (w ^ (1 / 2 : ℂ)) ^ j = w ^ (((j : ℂ) - 1) / 2) := by
    rw [← Complex.cpow_neg, cpow_half_pow hw0 j, ← Complex.cpow_add _ _ hw0]; congr 1; ring
  rw [div_eq_mul_inv, mul_inv]
  calc
    (1 - y) * (u⁻¹ * (w ^ (1 / 2 : ℂ))⁻¹) *
        ((-1) ^ j * (k.choose j : ℂ) * aPoly y ^ (k - j) * u ^ j * (w ^ (1 / 2 : ℂ)) ^ j)
      = (1 - y) * (-1) ^ j * (k.choose j : ℂ) * aPoly y ^ (k - j) *
          (u⁻¹ * u ^ j) * ((w ^ (1 / 2 : ℂ))⁻¹ * (w ^ (1 / 2 : ℂ)) ^ j) := by ring
    _ = (1 - y) * (-1) ^ j * (k.choose j : ℂ) * aPoly y ^ (k - j) *
          u ^ ((j : ℤ) - 1) * w ^ (((j : ℂ) - 1) / 2) := by rw [hu_pow, hw_pow]

private noncomputable def binomTerm (k j : ℕ) (y : ℂ) : ℂ :=
  (1 - y) * (-1) ^ j * (k.choose j : ℂ) * aPoly y ^ (k - j) *
    rSqrt y ^ ((j : ℤ) - 1) * (1 - y / (zeta : ℂ)) ^ (((j : ℂ) - 1) / 2)

private noncomputable def binomTermCoeff (k j n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n (binomTerm k j) 0

private lemma differentiable_aPoly : Differentiable ℂ aPoly := by rw [funext aPoly_def]; fun_prop

private lemma differentiableOn_binomTerm (k j : ℕ) :
    DifferentiableOn ℂ (binomTerm k j) (Metric.ball 0 zeta) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz_half : z ∈ Metric.ball (0 : ℂ) (1 / 2) :=
    Metric.mem_ball.2 (by rw [dist_zero_right]; exact hz.trans zeta_lt_half)
  have hpoly : DifferentiableAt ℂ
      (fun w : ℂ ↦ (1 - w) * (-1) ^ j * (k.choose j : ℂ) * aPoly w ^ (k - j)) z :=
    ((((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).mul
      (differentiableAt_const _)).mul (differentiableAt_const _)).mul
      ((differentiable_aPoly z).pow (k - j))
  have hr : DifferentiableAt ℂ (fun w : ℂ ↦ rSqrt w ^ ((j : ℤ) - 1)) z :=
    (analyticOnNhd_rSqrt z hz_half).differentiableAt.zpow
      (Or.inl (rSqrt_ne_zero_of_norm_lt (hz.trans zeta_lt_half)))
  have h1z_ana : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w / (zeta : ℂ)) z :=
    analyticAt_const.sub
      (analyticAt_id.div analyticAt_const (Complex.ofReal_ne_zero.2 zeta_pos.ne'))
  have hcpow : DifferentiableAt ℂ
      (fun w : ℂ ↦ (1 - w / (zeta : ℂ)) ^ (((j : ℂ) - 1) / 2)) z :=
    (h1z_ana.cpow analyticAt_const
      (Complex.mem_slitPlane_iff.2 (Or.inl (one_sub_div_zeta_re_pos hz)))).differentiableAt
  exact ((hpoly.mul hr).mul hcpow).differentiableWithinAt

private lemma hasSum_binomTermCoeff (k j : ℕ) {y : ℂ} (hy : y ∈ Metric.ball (0 : ℂ) zeta) :
    HasSum (fun n : ℕ ↦ binomTermCoeff k j n * y ^ n) (binomTerm k j y) :=
  (Complex.hasSum_taylorSeries_on_ball (differentiableOn_binomTerm k j) hy).congr_fun fun n ↦ by
    simp only [binomTermCoeff, smul_eq_mul]; ring

private lemma eq_of_hasSum_pow_ball {r : ℝ} (hr : 0 < r) {φ ψ : ℕ → ℂ} {Φ : ℂ → ℂ}
    (hφ : ∀ y ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ φ n * y ^ n) (Φ y))
    (hψ : ∀ y ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ ψ n * y ^ n) (Φ y)) : φ = ψ := by
  have hasFPS : ∀ {c : ℕ → ℂ},
      (∀ y ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ c n * y ^ n) (Φ y)) →
      HasFPowerSeriesAt Φ (FormalMultilinearSeries.ofScalars ℂ c) 0 := fun {c} hc ↦ by
    let r₀ : NNReal := ⟨r / 2, by positivity⟩
    have hr₀_mem : ((r₀ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact half_lt_self hr
    have ht := (hc ((r₀ : ℝ) : ℂ) hr₀_mem).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    have hlim0 : Filter.Tendsto (fun n : ℕ ↦ ‖(FormalMultilinearSeries.ofScalars ℂ c) n‖ *
        (r₀ : ℝ) ^ n) Filter.atTop (𝓝 0) :=
      ht.congr fun n ↦ by
        rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
    refine ⟨r₀, (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_tendsto hlim0,
      ENNReal.coe_pos.2 (by change 0 < r / 2; positivity), fun {y} hy ↦ ?_⟩
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
    rw [zero_add]
    refine (hc y (Metric.mem_ball.2 (by rw [dist_zero_right]; exact hy.trans (half_lt_self hr))))
      |>.congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((hasFPS hφ).eq_formalMultilinearSeries (hasFPS hψ))

private def shiftedDiagSeq (k n : ℕ) : ℂ :=
  if n < 2 * k + 1 then 0 else 2 ^ k * (gDiag (k : ℤ) (n - (2 * k + 1)) : ℂ)

private lemma shiftedDiagSeq_eq_sum_binomTermCoeff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    shiftedDiagSeq k n = ∑ j ∈ Finset.range (k + 1), binomTermCoeff k j n := by
  let Φ : ℂ → ℂ := fun y ↦ ∑ j ∈ Finset.range (k + 1), binomTerm k j y
  have h1 : ∀ y ∈ Metric.ball (0 : ℂ) (1 / 5),
      HasSum (fun m : ℕ ↦ shiftedDiagSeq k m * y ^ m) (Φ y) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hbase := (hasSum_diagSeries (k : ℤ) (by linarith : ‖y‖ < 1 / 4)).mul_left
      (2 ^ k * y ^ (2 * k + 1))
    dsimp only [Φ, binomTerm]
    rw [← two_pow_mul_pow_mul_diagSeries_eq_sum hk hy, ← hasSum_nat_add_iff' (2 * k + 1),
      Finset.sum_eq_zero fun i hi ↦ by simp [shiftedDiagSeq, Finset.mem_range.1 hi], sub_zero]
    refine hbase.congr_fun fun j ↦ ?_
    simp only [shiftedDiagSeq, show ¬(j + (2 * k + 1) < 2 * k + 1) by omega, ↓reduceIte,
      Nat.add_sub_cancel, pow_add]; ring
  have h2 : ∀ y ∈ Metric.ball (0 : ℂ) (1 / 5),
      HasSum (fun m : ℕ ↦ (∑ j ∈ Finset.range (k + 1), binomTermCoeff k j m) * y ^ m)
        (Φ y) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hy_zeta : y ∈ Metric.ball (0 : ℂ) zeta :=
      Metric.mem_ball.2 (by rw [dist_zero_right]; exact hy.trans one_fifth_lt_zeta)
    exact (hasSum_sum fun j (_ : j ∈ Finset.range (k + 1)) ↦
      hasSum_binomTermCoeff k j hy_zeta).congr_fun fun _ ↦ Finset.sum_mul _ _ _
  exact congrFun (eq_of_hasSum_pow_ball (by norm_num : (0 : ℝ) < 1 / 5) h1 h2) n

/-- For odd $j$, the $j$-th binomial summand is a polynomial in $y$, so its Taylor coefficients
vanish eventually. -/
private lemma binomTermCoeff_odd_eventuallyEq_zero (k : ℕ) {j : ℕ} (hj : Odd j) :
    (fun n : ℕ ↦ binomTermCoeff k j n) =ᶠ[Filter.atTop] 0 := by
  obtain ⟨m, rfl⟩ := hj
  let aPolyP : Polynomial ℂ := 1 - 2 * Polynomial.X - Polynomial.X ^ 2
  let qPolyP : Polynomial ℂ := 1 - 4 * Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 4
  let P : Polynomial ℂ :=
    (1 - Polynomial.X) * Polynomial.C ((-1 : ℂ) ^ (2 * m + 1) * (k.choose (2 * m + 1) : ℂ)) *
      aPolyP ^ (k - (2 * m + 1)) * qPolyP ^ m
  have heval : ∀ y : ℂ, P.eval y = binomTerm k (2 * m + 1) y := fun y ↦ by
    have ha : aPolyP.eval y = aPoly y := by simp [aPolyP, aPoly_def]
    have hq : qPolyP.eval y = qPoly y := by simp [qPolyP, qPoly_def]
    have hrw : rSqrt y ^ (((2 * m + 1 : ℕ) : ℤ) - 1) *
        (1 - y / (zeta : ℂ)) ^ ((((2 * m + 1 : ℕ) : ℂ) - 1) / 2) = qPoly y ^ m := by
      rw [show ((2 * m + 1 : ℕ) : ℤ) - 1 = ((2 * m : ℕ) : ℤ) by omega, zpow_natCast, pow_mul,
        rSqrt_sq, show (((2 * m + 1 : ℕ) : ℂ) - 1) / 2 = (m : ℂ) by push_cast; ring,
        Complex.cpow_natCast, mul_comm (rPoly y ^ m), ← mul_pow,
        ← qPoly_eq_one_sub_div_zeta_mul_rPoly]
    dsimp only [binomTerm]
    rw [mul_assoc ((1 - y) * (-1) ^ (2 * m + 1) * (k.choose (2 * m + 1) : ℂ) *
      aPoly y ^ (k - (2 * m + 1))), hrw]
    simp only [P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, ha, hq]; ring
  have hP_sum : ∀ y ∈ Metric.ball (0 : ℂ) zeta,
      HasSum (fun n : ℕ ↦ P.coeff n * y ^ n) (binomTerm k (2 * m + 1) y) := fun y _ ↦ by
    rw [← heval y, Polynomial.eval_eq_sum_range]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hcoeff : (fun n : ℕ ↦ binomTermCoeff k (2 * m + 1) n) = fun n ↦ P.coeff n :=
    eq_of_hasSum_pow_ball zeta_pos (fun y hy ↦ hasSum_binomTermCoeff k (2 * m + 1) hy) hP_sum
  rw [hcoeff, Filter.EventuallyEq, Filter.eventually_atTop]
  exact ⟨P.natDegree + 1, fun n hn ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩

/-- For positive even $j$, the $j$-th binomial summand has the form
$F_j(y) (1 - y / \zeta)^{1/2}$ with $F_j$ analytic on `Metric.ball 0 (1 / 2)`, so its
coefficients are $O(\zeta^{-n} n^{-3/2})$. -/
private lemma binomTermCoeff_even_pos_isBigO (k : ℕ) {j : ℕ} (hj_even : Even j) (hj_pos : 0 < j) :
    (fun n : ℕ ↦ binomTermCoeff k j n) =O[Filter.atTop]
      (fun n : ℕ ↦ zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
  obtain ⟨r, rfl⟩ := even_iff_two_dvd.1 hj_even
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  let F : ℂ → ℂ := fun y ↦
    (1 - y) * (-1) ^ (2 * (m + 1)) * (k.choose (2 * (m + 1)) : ℂ) *
      aPoly y ^ (k - 2 * (m + 1)) * rSqrt y ^ (2 * m + 1) * (1 - y / (zeta : ℂ)) ^ m
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 (1 / 2)) := fun z hz ↦ by
    have hpoly : DifferentiableAt ℂ
        (fun y : ℂ ↦ (1 - y) * (-1) ^ (2 * (m + 1)) * (k.choose (2 * (m + 1)) : ℂ) *
          aPoly y ^ (k - 2 * (m + 1))) z :=
      ((((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).mul
        (differentiableAt_const _)).mul (differentiableAt_const _)).mul
        ((differentiable_aPoly z).pow _)
    have hr : DifferentiableAt ℂ (fun y : ℂ ↦ rSqrt y ^ (2 * m + 1)) z :=
      (analyticOnNhd_rSqrt z hz).differentiableAt.pow (2 * m + 1)
    have h1z : DifferentiableAt ℂ (fun y : ℂ ↦ (1 - y / (zeta : ℂ)) ^ m) z :=
      ((differentiableAt_const (1 : ℂ)).sub
        (differentiableAt_id.div_const (zeta : ℂ))).pow m
    exact ((hpoly.mul hr).mul h1z).differentiableWithinAt
  have hsum : ∀ y ∈ Metric.ball (0 : ℂ) zeta,
      HasSum (fun n : ℕ ↦ binomTermCoeff k (2 * (m + 1)) n * y ^ n)
        (F y * (1 - y / (zeta : ℂ)) ^ (1 / 2 : ℂ)) := fun y hy ↦ by
    have hw0 := one_sub_div_zeta_ne_zero (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    have heq : binomTerm k (2 * (m + 1)) y = F y * (1 - y / (zeta : ℂ)) ^ (1 / 2 : ℂ) := by
      dsimp only [binomTerm, F]
      rw [show ((2 * (m + 1) : ℕ) : ℤ) - 1 = ((2 * m + 1 : ℕ) : ℤ) by omega, zpow_natCast,
        show (((2 * (m + 1) : ℕ) : ℂ) - 1) / 2 = (m : ℂ) + 1 / 2 by push_cast; ring,
        Complex.cpow_add _ _ hw0, Complex.cpow_natCast]; ring
    rw [← heq]; exact hasSum_binomTermCoeff k (2 * (m + 1)) hy
  exact isBigO_coeff_sqrt_one_sub_complex zeta_pos zeta_lt_half hF_diff hsum

/-- Asymptotic expansion of the $j = 0$ binomial summand coefficients. -/
private lemma binomTermCoeff_zero_isBigO (k : ℕ) :
    (fun n : ℕ ↦ binomTermCoeff k 0 n -
      (1 - (zeta : ℂ)) * aPoly (zeta : ℂ) ^ k * (rSqrt (zeta : ℂ))⁻¹ *
        (halfIntCoeff (-1) n : ℂ) * (zeta : ℂ) ^ (-(n : ℤ)))
      =O[Filter.atTop] (fun n : ℕ ↦ zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
  let F₀ : ℂ → ℂ := fun y ↦ diagG0Phi y * aPoly y ^ k
  have hF₀_diff : DifferentiableOn ℂ F₀ (Metric.ball 0 (1 / 2)) :=
    differentiableOn_diagG0Phi.mul ((differentiable_aPoly.pow k).differentiableOn)
  have hsum : ∀ y ∈ Metric.ball (0 : ℂ) zeta,
      HasSum (fun n : ℕ ↦ binomTermCoeff k 0 n * y ^ n)
        (F₀ y * (1 - y / (zeta : ℂ)) ^ (((-1 : ℤ) : ℂ) + 1 / 2)) := fun y hy ↦ by
    have heq : binomTerm k 0 y = F₀ y * (1 - y / (zeta : ℂ)) ^ (((-1 : ℤ) : ℂ) + 1 / 2) := by
      dsimp only [binomTerm, F₀]; rw [diagG0Phi_def]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
        CharP.cast_eq_zero, zero_sub, zpow_neg_one]
      rw [show (-(1 : ℂ)) / 2 = ((-1 : ℤ) : ℂ) + 1 / 2 by push_cast; ring, div_eq_mul_inv]; ring
    rw [← heq]; exact hasSum_binomTermCoeff k 0 hy
  have htrans := singularity_transfer_complex zeta_pos zeta_lt_half (-1) hF₀_diff hsum
  have hF₀_zeta : F₀ (zeta : ℂ) =
      (1 - (zeta : ℂ)) * aPoly (zeta : ℂ) ^ k * (rSqrt (zeta : ℂ))⁻¹ := by
    dsimp only [F₀]; rw [diagG0Phi_def, div_eq_mul_inv]; ring
  simpa only [hF₀_zeta, show -((-1 : ℤ) : ℝ) - 5 / 2 = -(3 : ℝ) / 2 by norm_num] using htrans

/-! ### Repaired Eq. (6.3), Theorem 6.3(a)–(b), and Remark 6.4 -/

private lemma finset_sum_isBigO {α : Type*} (s : Finset α) (f : α → ℕ → ℂ) (g : ℕ → ℝ)
    (hf : ∀ a ∈ s, f a =O[Filter.atTop] g) :
    (fun m : ℕ ↦ ∑ a ∈ s, f a m) =O[Filter.atTop] g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (Asymptotics.isBigO_zero g Filter.atTop :
      (fun _ : ℕ ↦ (0 : ℂ)) =O[Filter.atTop] g)
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Asymptotic expansion of $2^k g(k, n)$ for $k \ge 1$ in terms of $A(\zeta)^k$,
$(\sqrt{R(\zeta)})^{-1}$, and $c_{-1}(n + 2k + 1)$:
$$2^k g(k, n) = (1 - \zeta) A(\zeta)^k (\sqrt{R(\zeta)})^{-1} c_{-1}(n + 2k + 1)
  \zeta^{-n - 2k - 1} + O(\zeta^{-n - 2k - 1} n^{-3/2}).$$ -/
theorem two_pow_mul_gDiag_pos_isBigO {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (2 : ℂ) ^ k * (gDiag (k : ℤ) n : ℂ) -
      (1 - (zeta : ℂ)) * aPoly (zeta : ℂ) ^ k * (rSqrt (zeta : ℂ))⁻¹ *
        (halfIntCoeff (-1) (n + 2 * k + 1) : ℂ) * (zeta : ℂ) ^ (-(n : ℤ) - 2 * (k : ℤ) - 1))
      =O[Filter.atTop]
        (fun n : ℕ ↦ zeta ^ (-(n : ℤ) - 2 * (k : ℤ) - 1) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
  have hrest : (fun m : ℕ ↦ ∑ i ∈ Finset.range k, binomTermCoeff k (i + 1) m)
      =O[Filter.atTop] (fun m : ℕ ↦ zeta ^ (-(m : ℤ)) * (m : ℝ) ^ (-(3 : ℝ) / 2)) := by
    refine finset_sum_isBigO (Finset.range k) (fun i m ↦ binomTermCoeff k (i + 1) m) _ fun i _ ↦ ?_
    rcases Nat.even_or_odd (i + 1) with hev | hodd
    · exact binomTermCoeff_even_pos_isBigO k hev (Nat.succ_pos i)
    · refine Asymptotics.isBigO_iff.2 ⟨0, ?_⟩
      filter_upwards [binomTermCoeff_odd_eventuallyEq_zero k hodd] with m hm; simp [hm]
  have hfull : (fun m : ℕ ↦ shiftedDiagSeq k m -
      (1 - (zeta : ℂ)) * aPoly (zeta : ℂ) ^ k * (rSqrt (zeta : ℂ))⁻¹ *
        (halfIntCoeff (-1) m : ℂ) * (zeta : ℂ) ^ (-(m : ℤ)))
      =O[Filter.atTop] (fun m : ℕ ↦ zeta ^ (-(m : ℤ)) * (m : ℝ) ^ (-(3 : ℝ) / 2)) := by
    refine ((binomTermCoeff_zero_isBigO k).add hrest).congr'
      (Filter.Eventually.of_forall fun m ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only; rw [shiftedDiagSeq_eq_sum_binomTermCoeff hk m, Finset.sum_range_succ']; ring
  have hshift := hfull.comp_tendsto (Filter.tendsto_add_atTop_nat (2 * k + 1))
  have hlhs : ((fun m : ℕ ↦ shiftedDiagSeq k m -
      (1 - (zeta : ℂ)) * aPoly (zeta : ℂ) ^ k * (rSqrt (zeta : ℂ))⁻¹ *
        (halfIntCoeff (-1) m : ℂ) * (zeta : ℂ) ^ (-(m : ℤ))) ∘ fun n : ℕ ↦ n + (2 * k + 1)) =
      fun n : ℕ ↦ (2 : ℂ) ^ k * (gDiag (k : ℤ) n : ℂ) -
        (1 - (zeta : ℂ)) * aPoly (zeta : ℂ) ^ k * (rSqrt (zeta : ℂ))⁻¹ *
          (halfIntCoeff (-1) (n + 2 * k + 1) : ℂ) * (zeta : ℂ) ^ (-(n : ℤ) - 2 * (k : ℤ) - 1) := by
    ext n; dsimp only [Function.comp_apply, shiftedDiagSeq]
    rw [show n + (2 * k + 1) = n + 2 * k + 1 by omega,
      ite_eq_right (by omega : ¬(n + 2 * k + 1 < 2 * k + 1)),
      show n + 2 * k + 1 - (2 * k + 1) = n by omega,
      show -((n + 2 * k + 1 : ℕ) : ℤ) = -(n : ℤ) - 2 * (k : ℤ) - 1 by omega]
  rw [hlhs] at hshift
  refine hshift.trans (Asymptotics.isBigO_iff.2 ⟨1, Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩)
  dsimp only [Function.comp_apply]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hm_pos : (0 : ℝ) < (n + (2 * k + 1) : ℕ) := by positivity
  rw [one_mul, show -((n + (2 * k + 1) : ℕ) : ℤ) = -(n : ℤ) - 2 * (k : ℤ) - 1 by omega,
    Real.norm_of_nonneg (mul_nonneg (zpow_nonneg zeta_pos.le _) (Real.rpow_nonneg hm_pos.le _)),
    Real.norm_of_nonneg (mul_nonneg (zpow_nonneg zeta_pos.le _) (Real.rpow_nonneg hn_pos.le _))]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_add_right n (2 * k + 1))
      (by norm_num)) (zpow_nonneg zeta_pos.le _)

/-- Asymptotic expansion of the $k$-th diagonal $t$-numbers for fixed $k \ge 1$:
$$g(k, n) = C_1 \left|\binom{-1/2}{n + 2k + 1}\right| \zeta^{-n - k / 2}
  + O(\zeta^{-n} n^{-3/2})$$
as $n \to \infty$. -/
theorem gDiag_pos_isBigO {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (gDiag (k : ℤ) n : ℝ) -
      c1Const * |Ring.choose (-1 / 2 : ℝ) (n + 2 * k + 1)| * zeta ^ (-(n : ℝ) - (k : ℝ) / 2))
      =O[Filter.atTop] (fun n : ℕ ↦ zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.1 (two_pow_mul_gDiag_pos_isBigO hk)
  have hζ_pos : 0 < zeta := zeta_pos
  have hsq2_pos : 0 < Real.sqrt (2 + zeta) := Real.sqrt_pos.2 (by linarith)
  have hlhs_eq : ∀ n : ℕ,
      (2 : ℂ) ^ k * (gDiag (k : ℤ) n : ℂ) -
        (1 - (zeta : ℂ)) * aPoly (zeta : ℂ) ^ k * (rSqrt (zeta : ℂ))⁻¹ *
          (halfIntCoeff (-1) (n + 2 * k + 1) : ℂ) * (zeta : ℂ) ^ (-(n : ℤ) - 2 * (k : ℤ) - 1) =
        (((2 : ℝ) ^ k * ((gDiag (k : ℤ) n : ℝ) -
          c1Const * |Ring.choose (-1 / 2 : ℝ) (n + 2 * k + 1)| *
            zeta ^ (-(n : ℝ) - (k : ℝ) / 2)) : ℝ) : ℂ) := fun n ↦ by
    rw [aPoly_zeta, rSqrt_zeta, halfIntCoeff_neg_one_eq_abs_choose, c1Const_def]
    have hpow_a : (2 * zeta * Real.sqrt zeta) ^ k =
        (2 : ℝ) ^ k * zeta ^ (k : ℝ) * zeta ^ ((k : ℝ) / 2) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast zeta k, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (zeta ^ (1 / 2 : ℝ)) k, ← Real.rpow_mul hζ_pos.le]; ring_nf
    have hzpow : zeta ^ (-(n : ℤ) - 2 * (k : ℤ) - 1) = zeta ^ (-(n : ℝ) - 2 * (k : ℝ) - 1) := by
      rw [← Real.rpow_intCast]; congr 1; push_cast; ring
    have hζ_comb : zeta ^ (k : ℝ) * zeta ^ ((k : ℝ) / 2) * zeta ^ (-(n : ℝ) - 2 * (k : ℝ) - 1) =
        zeta ^ (-1 : ℝ) * zeta ^ (-(n : ℝ) - (k : ℝ) / 2) := by
      repeat rw [← Real.rpow_add hζ_pos]
      congr 1; ring
    have hpref : (1 - zeta) * (2 * zeta * Real.sqrt (2 + zeta))⁻¹ * zeta ^ (-1 : ℝ) =
        (1 - zeta) / (2 * zeta ^ 2 * Real.sqrt (2 + zeta)) := by
      rw [Real.rpow_neg_one]; field_simp [hζ_pos.ne', hsq2_pos.ne']
    have hreal : (2 : ℝ) ^ k * (gDiag (k : ℤ) n : ℝ) -
        (1 - zeta) * (2 * zeta * Real.sqrt zeta) ^ k * (2 * zeta * Real.sqrt (2 + zeta))⁻¹ *
          |Ring.choose (-1 / 2 : ℝ) (n + 2 * k + 1)| * zeta ^ (-(n : ℤ) - 2 * (k : ℤ) - 1) =
        (2 : ℝ) ^ k * ((gDiag (k : ℤ) n : ℝ) -
          (1 - zeta) / (2 * zeta ^ 2 * Real.sqrt (2 + zeta)) *
            |Ring.choose (-1 / 2 : ℝ) (n + 2 * k + 1)| * zeta ^ (-(n : ℝ) - (k : ℝ) / 2)) := by
      rw [hpow_a, hzpow]
      calc
        _ = (2 : ℝ) ^ k * (gDiag (k : ℤ) n : ℝ) -
              (2 : ℝ) ^ k * ((1 - zeta) * (2 * zeta * Real.sqrt (2 + zeta))⁻¹ *
                (zeta ^ (k : ℝ) * zeta ^ ((k : ℝ) / 2) * zeta ^ (-(n : ℝ) - 2 * (k : ℝ) - 1))) *
                |Ring.choose (-1 / 2 : ℝ) (n + 2 * k + 1)| := by ring
        _ = _ := by rw [hζ_comb, ← mul_assoc ((1 - zeta) * _), hpref]; ring
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_zpow] using
      congrArg Complex.ofReal hreal
  refine Asymptotics.isBigO_iff.2 ⟨(2 : ℝ)⁻¹ ^ k * |K| * zeta ^ (-2 * (k : ℤ) - 1), ?_⟩
  filter_upwards [hK] with n hn
  rw [hlhs_eq n, Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity),
    show zeta ^ (-(n : ℤ) - 2 * (k : ℤ) - 1) * (n : ℝ) ^ (-(3 : ℝ) / 2) =
      zeta ^ (-2 * (k : ℤ) - 1) * (zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) by
      rw [show -(n : ℤ) - 2 * (k : ℤ) - 1 = (-2 * (k : ℤ) - 1) + (-(n : ℤ)) by omega,
        zpow_add₀ hζ_pos.ne', mul_assoc],
    norm_mul, Real.norm_of_nonneg (zpow_nonneg hζ_pos.le _)] at hn
  have hmul := mul_le_mul_of_nonneg_left
    (hn.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)
  have hcancel : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  linarith [hmul]

private lemma gDiag_isEquivalent_of_isBigO (k : ℕ)
    (hO : (fun n : ℕ ↦ (gDiag (k : ℤ) n : ℝ) -
      c1Const * |Ring.choose (-1 / 2 : ℝ) (n + 2 * k + 1)| * zeta ^ (-(n : ℝ) - (k : ℝ) / 2))
      =O[Filter.atTop] (fun n : ℕ ↦ zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2))) :
    (fun n : ℕ ↦ (gDiag (k : ℤ) n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ c2Const * zeta ^ (-(n : ℝ) - (k : ℝ) / 2) /
        Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 1)) := by
  let u : ℕ → ℝ := fun n ↦ (gDiag (k : ℤ) n : ℝ)
  let m : ℕ → ℝ := fun n ↦
    c1Const * |Ring.choose (-1 / 2 : ℝ) (n + 2 * k + 1)| * zeta ^ (-(n : ℝ) - (k : ℝ) / 2)
  let v : ℕ → ℝ := fun n ↦
    c2Const * zeta ^ (-(n : ℝ) - (k : ℝ) / 2) / Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 1)
  have hv_pos : ∀ n : ℕ, 0 < v n := fun n ↦
    div_pos (mul_pos c2Const_pos (Real.rpow_pos_of_pos zeta_pos _))
      (Real.sqrt_pos.2 (by positivity))
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hm_div : Filter.Tendsto (fun n : ℕ ↦ m n / v n) Filter.atTop (𝓝 1) := by
    have hratio : ∀ n : ℕ, m n / v n =
        Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 1) *
          halfIntCoeff (-1) (n + 2 * k + 1) := fun n ↦ by
      dsimp only [m, v]; rw [← halfIntCoeff_neg_one_eq_abs_choose, c2Const_def]
      generalize hz : zeta ^ (-(n : ℝ) - (k : ℝ) / 2) = Z
      have hZ : Z ≠ 0 := by rw [← hz]; exact (Real.rpow_pos_of_pos zeta_pos _).ne'
      field_simp [c1Const_pos.ne', hZ, (Real.sqrt_pos.2 (by positivity :
        (0 : ℝ) < (n : ℝ) + 2 * (k : ℝ) + 1)).ne', hpi_pos.ne']
    have hlow_lim : Filter.Tendsto
        (fun n : ℕ ↦ Real.sqrt (((n : ℝ) + 2 * (k : ℝ) + 1) / ((n : ℝ) + 2 * (k : ℝ) + 2)))
        Filter.atTop (𝓝 1) := by
      have harg : Filter.Tendsto
          (fun n : ℕ ↦ ((n : ℝ) + 2 * (k : ℝ) + 1) / ((n : ℝ) + 2 * (k : ℝ) + 2))
          Filter.atTop (𝓝 1) := by
        have hsub : ∀ n : ℕ, ((n : ℝ) + 2 * (k : ℝ) + 1) / ((n : ℝ) + 2 * (k : ℝ) + 2) =
            1 - ((n : ℝ) + (2 * (k : ℝ) + 2))⁻¹ := fun n ↦ by
          field_simp [(by positivity : (n : ℝ) + 2 * (k : ℝ) + 2 ≠ 0),
            (by positivity : (n : ℝ) + (2 * (k : ℝ) + 2) ≠ 0)]; ring
        simp_rw [hsub]
        simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop (2 * (k : ℝ) + 2)
            tendsto_natCast_atTop_atTop))
      have hcomp : Filter.Tendsto
          (fun n : ℕ ↦ Real.sqrt (((n : ℝ) + 2 * (k : ℝ) + 1) / ((n : ℝ) + 2 * (k : ℝ) + 2)))
          Filter.atTop (𝓝 (Real.sqrt 1)) := (Real.continuous_sqrt.tendsto 1).comp harg
      rwa [Real.sqrt_one] at hcomp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds (fun n ↦ ?_)
      fun n ↦ ?_
    · dsimp only; rw [hratio n]
      obtain ⟨hlow, _⟩ := halfIntCoeff_neg_one_bounds (by omega : 1 ≤ n + 2 * k + 1)
      rw [show ((n + 2 * k + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 * (k : ℝ) + 2 by push_cast; ring,
        mul_comm _ Real.pi, Real.sqrt_mul Real.pi_pos.le] at hlow
      have hsq2 : 0 < Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
      calc
        Real.sqrt (((n : ℝ) + 2 * (k : ℝ) + 1) / ((n : ℝ) + 2 * (k : ℝ) + 2))
          = (Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 1)) *
              (1 / (Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 2))) := by
              rw [Real.sqrt_div (by positivity)]; field_simp [hpi_pos.ne', hsq2.ne']
        _ ≤ _ := by gcongr
    · dsimp only; rw [hratio n]
      obtain ⟨_, hupp⟩ := halfIntCoeff_neg_one_bounds (by omega : 1 ≤ n + 2 * k + 1)
      rw [show ((n + 2 * k + 1 : ℕ) : ℝ) = (n : ℝ) + 2 * (k : ℝ) + 1 by push_cast; ring,
        mul_comm _ Real.pi, Real.sqrt_mul Real.pi_pos.le] at hupp
      have hsq1 : 0 < Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      calc
        _ ≤ (Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 1)) *
              (1 / (Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 1))) := by gcongr
        _ = 1 := by field_simp [hpi_pos.ne', hsq1.ne']
  have hdiff_lim : Filter.Tendsto (fun n : ℕ ↦ (u n - m n) / v n) Filter.atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.1 hO
    let K₁ : ℝ := max K 1
    have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let Ck : ℝ := (K₁ / c2Const) * zeta ^ ((k : ℝ) / 2) * Real.sqrt (2 * (k : ℝ) + 2)
    have hbound_lim : Filter.Tendsto (fun n : ℕ ↦ Ck * (n : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul Ck
    refine tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hK
    refine Filter.eventually_atTop.2 ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hrhs_nn : 0 ≤ zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2) :=
      mul_nonneg (zpow_nonneg zeta_pos.le _) (Real.rpow_nonneg hn_pos.le _)
    have hrem : ‖u n - m n‖ ≤ K₁ * (zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
      have hraw := hN n ((le_max_left _ _).trans hn)
      rw [Real.norm_of_nonneg hrhs_nn] at hraw
      exact hraw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs_nn)
    have hrpow : (n : ℝ) ^ (-(3 : ℝ) / 2) = (n : ℝ)⁻¹ * (Real.sqrt (n : ℝ))⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = (-1 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hn_pos,
        Real.rpow_neg_one, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
    have hζ_split : zeta ^ (-(n : ℤ)) =
        zeta ^ ((k : ℝ) / 2) * zeta ^ (-(n : ℝ) - (k : ℝ) / 2) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add zeta_pos]; congr 1; push_cast; ring
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hsqk_pos : 0 < Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hdiv_le : Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 1) / Real.sqrt (n : ℝ) ≤
        Real.sqrt (2 * (k : ℝ) + 2) := by
      rw [div_le_iff₀ hsq_pos, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt
        (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
            have := Nat.cast_nonneg (α := ℝ) k; nlinarith)
    have hratio_eq :
        (K₁ * (zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2))) /
            (c2Const * zeta ^ (-(n : ℝ) - (k : ℝ) / 2) /
              Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 1)) =
          (K₁ / c2Const) * zeta ^ ((k : ℝ) / 2) * (n : ℝ)⁻¹ *
            (Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 1) / Real.sqrt (n : ℝ)) := by
      rw [hrpow, hζ_split]
      generalize hz : zeta ^ (-(n : ℝ) - (k : ℝ) / 2) = Z
      have hZ : Z ≠ 0 := by rw [← hz]; exact (Real.rpow_pos_of_pos zeta_pos _).ne'
      field_simp [c2Const_pos.ne', hZ, hn_pos.ne', hsq_pos.ne', hsqk_pos.ne']
    rw [norm_div, Real.norm_of_nonneg (hv_pos n).le]
    calc
      ‖u n - m n‖ / v n ≤ _ := div_le_div_of_nonneg_right hrem (hv_pos n).le
      _ = _ := hratio_eq
      _ ≤ (K₁ / c2Const) * zeta ^ ((k : ℝ) / 2) * (n : ℝ)⁻¹ * Real.sqrt (2 * (k : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hdiv_le
            (by have := Real.rpow_pos_of_pos zeta_pos ((k : ℝ) / 2)
                have := c2Const_pos; positivity)
      _ = Ck * (n : ℝ)⁻¹ := by dsimp only [Ck]; ring
  have hu_div : Filter.Tendsto (fun n : ℕ ↦ u n / v n) Filter.atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ u n / v n) = fun n ↦ (u n - m n) / v n + m n / v n := by
      ext n; field_simp [(hv_pos n).ne']; ring
    rw [heq]; simpa using hdiff_lim.add hm_div
  exact Asymptotics.isEquivalent_of_tendsto_one hu_div

/-- Leading asymptotic equivalence for the $k$-th diagonal $t$-numbers when $k \ge 1$:
$$g(k, n) \sim \frac{C_2 \, \zeta^{-n - k / 2}}{\sqrt{n + 2k + 1}}$$
as $n \to \infty$. -/
theorem gDiag_pos_isEquivalent {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (gDiag (k : ℤ) n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ c2Const * zeta ^ (-(n : ℝ) - (k : ℝ) / 2) /
        Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 1)) :=
  gDiag_isEquivalent_of_isBigO k (gDiag_pos_isBigO hk)

/-- Unified asymptotic expansion for the $k$-th diagonal $t$-numbers valid for every
$k \in \mathbb{N}$:
$$g(k, n) = C_1 \left|\binom{-1/2}{n + 2k + 1}\right| \zeta^{-n - k / 2}
  + O(\zeta^{-n} n^{-3/2})$$
as $n \to \infty$. -/
theorem gDiag_nat_isBigO (k : ℕ) :
    (fun n : ℕ ↦ (gDiag (k : ℤ) n : ℝ) -
      c1Const * |Ring.choose (-1 / 2 : ℝ) (n + 2 * k + 1)| * zeta ^ (-(n : ℝ) - (k : ℝ) / 2))
      =O[Filter.atTop] (fun n : ℕ ↦ zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hfn : (fun n : ℕ ↦ (gDiag (0 : ℕ) n : ℝ) -
        c1Const * |Ring.choose (-1 / 2 : ℝ) (n + 2 * 0 + 1)| *
          zeta ^ (-(n : ℝ) - ((0 : ℕ) : ℝ) / 2)) =
        fun n : ℕ ↦ (gDiag 0 n : ℝ) - c1Const * |Ring.choose (-1 / 2 : ℝ) (n + 1)| *
          zeta ^ (-(n : ℤ)) := by
      ext n; simp only [CharP.cast_eq_zero, mul_zero, add_zero, zero_div, sub_zero]
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    rw [hfn]; exact gDiag_zero_isBigO
  · exact gDiag_pos_isBigO hk

/-- Unified leading asymptotic equivalence for the $k$-th diagonal $t$-numbers valid for every
$k \in \mathbb{N}$:
$$g(k, n) \sim \frac{C_2 \, \zeta^{-n - k / 2}}{\sqrt{n + 2k + 1}}$$
as $n \to \infty$. -/
theorem gDiag_nat_isEquivalent (k : ℕ) :
    (fun n : ℕ ↦ (gDiag (k : ℤ) n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ c2Const * zeta ^ (-(n : ℝ) - (k : ℝ) / 2) /
        Real.sqrt ((n : ℝ) + 2 * (k : ℝ) + 1)) :=
  gDiag_isEquivalent_of_isBigO k (gDiag_nat_isBigO k)

/-! ### Section 7: Fixed-offset asymptotics (Theorem 7.1) -/

/-- For fixed non-negative offset $k = i - j \in \mathbb{N}$ (setting $i = j + k$),
$$t(j + k, j) = C_1 \left|\binom{-1/2}{2(j + k) - j + 1}\right| \zeta^{-((j + k) + j) / 2}
  + O(\zeta^{-j} j^{-3/2})$$
as $j \to \infty$. -/
theorem tNum_diag_isBigO (k : ℕ) :
    (fun j : ℕ ↦ (tNum (j + k) j : ℝ) -
      c1Const * |Ring.choose (-1 / 2 : ℝ) (2 * (j + k) - j + 1)| *
        zeta ^ (-(((j + k : ℕ) : ℝ) + j) / 2))
      =O[Filter.atTop] (fun j : ℕ ↦ zeta ^ (-(j : ℤ)) * (j : ℝ) ^ (-(3 : ℝ) / 2)) := by
  have hfn : (fun j : ℕ ↦ (tNum (j + k) j : ℝ) -
      c1Const * |Ring.choose (-1 / 2 : ℝ) (2 * (j + k) - j + 1)| *
        zeta ^ (-(((j + k : ℕ) : ℝ) + j) / 2)) =
      fun j : ℕ ↦ (gDiag (k : ℤ) j : ℝ) -
        c1Const * |Ring.choose (-1 / 2 : ℝ) (j + 2 * k + 1)| * zeta ^ (-(j : ℝ) - (k : ℝ) / 2) := by
    ext j
    have hg : tNum (j + k) j = gDiag (k : ℤ) j := by
      rw [← gDiag_sub_nat (j + k) j, show ((j + k : ℕ) : ℤ) - j = (k : ℤ) by omega]
    rw [hg, show 2 * (j + k) - j + 1 = j + 2 * k + 1 by omega,
      show -(((j + k : ℕ) : ℝ) + j) / 2 = -(j : ℝ) - (k : ℝ) / 2 by push_cast; ring]
  rw [hfn]; exact gDiag_nat_isBigO k

/-- For fixed non-negative offset $k = i - j \in \mathbb{N}$ (setting $i = j + k$),
$$t(j + k, j) \sim \frac{C_2 \, \zeta^{-((j + k) + j) / 2}}{\sqrt{2(j + k) - j + 1}}$$
as $j \to \infty$. -/
theorem tNum_diag_isEquivalent (k : ℕ) :
    (fun j : ℕ ↦ (tNum (j + k) j : ℝ)) ~[Filter.atTop]
      (fun j : ℕ ↦ c2Const * zeta ^ (-(((j + k : ℕ) : ℝ) + j) / 2) /
        Real.sqrt ((2 * (j + k) - j + 1 : ℕ) : ℝ)) := by
  have h1 : (fun j : ℕ ↦ (tNum (j + k) j : ℝ)) = fun j : ℕ ↦ (gDiag (k : ℤ) j : ℝ) := by
    ext j; rw [← gDiag_sub_nat (j + k) j, show ((j + k : ℕ) : ℤ) - j = (k : ℤ) by omega]
  have h2 : (fun j : ℕ ↦ c2Const * zeta ^ (-(((j + k : ℕ) : ℝ) + j) / 2) /
      Real.sqrt ((2 * (j + k) - j + 1 : ℕ) : ℝ)) =
      fun j : ℕ ↦ c2Const * zeta ^ (-(j : ℝ) - (k : ℝ) / 2) /
        Real.sqrt ((j : ℝ) + 2 * (k : ℝ) + 1) := by
    ext j
    rw [show 2 * (j + k) - j + 1 = j + 2 * k + 1 by omega,
      show -(((j + k : ℕ) : ℝ) + j) / 2 = -(j : ℝ) - (k : ℝ) / 2 by push_cast; ring]
    push_cast; rfl
  rw [h1, h2]; exact gDiag_nat_isEquivalent k

/-! ### Anti-diagonal sum $s(p)$, series $S(z) = T(z, z)$, and uniform bound (Theorem 7.2) -/

/-- Anti-diagonal sum $s(p) = \sum_{i + j = p} t(i, j)$. -/
def sDiag (p : ℕ) : ℕ := ∑ ij ∈ Finset.antidiagonal p, tNum ij.1 ij.2

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».sDiag`. -/
theorem sDiag_def (p : ℕ) : sDiag p = ∑ ij ∈ Finset.antidiagonal p, tNum ij.1 ij.2 := rfl

/-- Pointwise domination $t(i, j) \le s(i + j)$ for all $i, j \in \mathbb{N}$. -/
theorem tNum_le_sDiag (i j : ℕ) : tNum i j ≤ sDiag (i + j) := by
  rw [sDiag_def]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦ tNum ij.1 ij.2) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_antidiagonal.2 rfl : (i, j) ∈ Finset.antidiagonal (i + j))

/-- Generating series $S(z) = \sum_{p = 0}^{\infty} s(p) z^p$ of the anti-diagonal sums `sDiag`. -/
noncomputable def sDiagSeries (z : ℂ) : ℂ := ∑' p : ℕ, (sDiag p : ℂ) * z ^ p

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».sDiagSeries`. -/
theorem sDiagSeries_def (z : ℂ) : sDiagSeries z = ∑' p : ℕ, (sDiag p : ℂ) * z ^ p := rfl

private lemma one_add_norm_sq_mul_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    (1 + ‖z‖) ^ 2 * ‖z‖ < 1 := by
  have hnn : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith [show ‖z‖ ^ 2 < 1 / 9 by nlinarith]

/-- Convergence of $\sum_{p = 0}^{\infty} s(p) z^p$ to $T(z, z)$ on `‖z‖ < 1 / 3`. -/
theorem hasSum_sDiagSeries {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    HasSum (fun p : ℕ ↦ (sDiag p : ℂ) * z ^ p) (tComplex z z) := by
  have hs := summable_tComplex_prod (one_add_norm_sq_mul_norm_lt_one hz)
  have hrow : ∀ j : ℕ, HasSum (fun i : ℕ ↦ (tNum i j : ℂ) * z ^ i * z ^ j)
      ((∑ i ∈ Finset.range (2 * j + 2), (tNum i j : ℂ) * z ^ i) * z ^ j) := fun j ↦ by
    rw [Finset.sum_mul]
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [tNum_eq_zero_of_gt (by omega : 2 * j + 1 < i), Nat.cast_zero, zero_mul, zero_mul]
  have hs_swap : HasSum (fun q : ℕ × ℕ ↦ (tNum q.2 q.1 : ℂ) * z ^ q.2 * z ^ q.1)
      (∑' q : ℕ × ℕ, (tNum q.1 q.2 : ℂ) * z ^ q.1 * z ^ q.2) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hs.hasSum
  have hT : HasSum (fun q : ℕ × ℕ ↦ (tNum q.1 q.2 : ℂ) * z ^ q.1 * z ^ q.2) (tComplex z z) := by
    rw [tComplex_def, (hs_swap.prod_fiberwise hrow).tsum_eq]; exact hs.hasSum
  let g : ℕ × ℕ → ℕ × ℕ := fun q ↦ (q.1 + q.2, q.1)
  have hg_inj : Function.Injective g := fun a b h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 (by omega)
  let F : ℕ × ℕ → ℂ := fun r ↦ if r.2 ≤ r.1 then (tNum r.2 (r.1 - r.2) : ℂ) * z ^ r.1 else 0
  have hF_zero : ∀ r : ℕ × ℕ, r ∉ Set.range g → F r = 0 := fun ⟨p, i⟩ hr ↦ by
    simp [F, show ¬(i ≤ p) from fun hle ↦ hr ⟨(i, p - i), Prod.ext (Nat.add_sub_of_le hle) rfl⟩]
  have hcomp : (F ∘ g) = fun q : ℕ × ℕ ↦ (tNum q.1 q.2 : ℂ) * z ^ q.1 * z ^ q.2 := by
    ext ⟨i, j⟩
    simp only [Function.comp_apply, g, F, Nat.le_add_right i j, ↓reduceIte,
      Nat.add_sub_cancel_left, pow_add]; ring
  have hF_sum : HasSum F (tComplex z z) := by rw [← hg_inj.hasSum_iff hF_zero, hcomp]; exact hT
  refine hF_sum.prod_fiberwise fun p ↦ ?_
  rw [sDiag_def, Nat.cast_sum, Finset.sum_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (tNum i j : ℂ) * z ^ p) p,
    Finset.sum_congr rfl (fun i hi ↦ by
      simp [F, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)] :
        ∀ i ∈ Finset.range (p + 1), (tNum i (p - i) : ℂ) * z ^ p = F (p, i))]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi; simp [F, show ¬(i ≤ p) by omega]

/-- Diagonal specialization $S(z) = T(z, z)$ on `‖z‖ < 1 / 3`. -/
theorem sDiagSeries_eq_tComplex {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    sDiagSeries z = tComplex z z := (hasSum_sDiagSeries hz).tsum_eq

private lemma one_add_ne_zero_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1 / 3) : 1 + z ≠ 0 := by
  intro h0; rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hz; linarith

private lemma cubic_denom_ne_zero_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    1 - z - z ^ 2 - z ^ 3 ≠ 0 := by
  intro h0
  have hsum : z + z ^ 2 + z ^ 3 = 1 := by linear_combination -h0
  have h1 : (1 : ℝ) ≤ ‖z‖ + ‖z‖ ^ 2 + ‖z‖ ^ 3 := by
    calc
      (1 : ℝ) = ‖z + z ^ 2 + z ^ 3‖ := by rw [hsum, norm_one]
      _ ≤ ‖z + z ^ 2‖ + ‖z ^ 3‖ := norm_add_le _ _
      _ ≤ (‖z‖ + ‖z ^ 2‖) + ‖z ^ 3‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖z‖ + ‖z‖ ^ 2 + ‖z‖ ^ 3 := by simp [norm_pow]
  have hnn : 0 ≤ ‖z‖ := norm_nonneg z
  have hz2 : ‖z‖ ^ 2 < 1 / 9 := by nlinarith
  nlinarith [show ‖z‖ ^ 3 < 1 / 27 by nlinarith]

/-- Rational generating function formula for `sDiagSeries`: for `‖z‖ < 1 / 3`,
$$S(z) = \frac{(1 + z)^2}{1 - 2 z^2 - 2 z^3 - z^4}.$$ -/
theorem sDiagSeries_rational {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    sDiagSeries z = (1 + z) ^ 2 / (1 - 2 * z ^ 2 - 2 * z ^ 3 - z ^ 4) := by
  have hden : 1 - z * z * (2 + z + z + z * z) ≠ 0 := by
    rw [show 1 - z * z * (2 + z + z + z * z) = (1 + z) * (1 - z - z ^ 2 - z ^ 3) by ring]
    exact mul_ne_zero (one_add_ne_zero_of_norm_lt hz) (cubic_denom_ne_zero_of_norm_lt hz)
  rw [sDiagSeries_eq_tComplex hz, tComplex_rational (one_add_norm_sq_mul_norm_lt_one hz) hden]
  congr 1 <;> ring

/-- Reduced rational formula $S(z) = (1 + z) / (1 - z - z^2 - z^3)$ on `‖z‖ < 1 / 3`, obtained by
canceling the common factor $1 + z$. -/
theorem sDiagSeries_eq_div_cubic {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    sDiagSeries z = (1 + z) / (1 - z - z ^ 2 - z ^ 3) := by
  rw [sDiagSeries_rational hz,
    show 1 - 2 * z ^ 2 - 2 * z ^ 3 - z ^ 4 = (1 + z) * (1 - z - z ^ 2 - z ^ 3) by ring,
    sq, mul_div_mul_left _ _ (one_add_ne_zero_of_norm_lt hz)]

private lemma sqrt_zeta_cubic_real :
    1 - Real.sqrt zeta - Real.sqrt zeta ^ 2 - Real.sqrt zeta ^ 3 = 0 := by
  set ω : ℝ := Real.sqrt zeta
  have hω_pos : 0 < ω := Real.sqrt_pos.2 zeta_pos
  have hω_sq : ω ^ 2 = zeta := Real.sq_sqrt zeta_pos.le
  have hprod : (1 - ω - ω ^ 2 - ω ^ 3) * (1 + ω - ω ^ 2 + ω ^ 3) = 0 := by
    calc
      (1 - ω - ω ^ 2 - ω ^ 3) * (1 + ω - ω ^ 2 + ω ^ 3)
        = 1 - 3 * ω ^ 2 - (ω ^ 2) ^ 2 - (ω ^ 2) ^ 3 := by ring
      _ = 0 := by rw [hω_sq]; exact zeta_spec
  have hpos : 0 < 1 + ω - ω ^ 2 + ω ^ 3 := by
    rw [hω_sq]; linarith [sub_pos.2 zeta_lt_one, pow_pos hω_pos 3]
  exact (mul_eq_zero.1 hprod).resolve_right hpos.ne'

/-- Verification that $\sqrt{\zeta}$ is a root of the denominator $1 - 2z^2 - 2z^3 - z^4$ of
$S(z)$. -/
theorem sDiagDenom_sqrt_zeta :
    1 - 2 * ((Real.sqrt zeta : ℝ) : ℂ) ^ 2 - 2 * ((Real.sqrt zeta : ℝ) : ℂ) ^ 3 -
      ((Real.sqrt zeta : ℝ) : ℂ) ^ 4 = 0 := by
  set z : ℂ := ((Real.sqrt zeta : ℝ) : ℂ)
  have hcub : 1 - z - z ^ 2 - z ^ 3 = 0 := by dsimp only [z]; exact_mod_cast sqrt_zeta_cubic_real
  linear_combination (1 + z) * hcub

/-- Minimal-modulus characterization: $\sqrt{\zeta}$ is the unique root of smallest modulus of
$1 - 2z^2 - 2z^3 - z^4 = 0$. -/
theorem sqrt_zeta_smallest_root_sDiagDenom {z : ℂ}
    (hz : 1 - 2 * z ^ 2 - 2 * z ^ 3 - z ^ 4 = 0) :
    z = ((Real.sqrt zeta : ℝ) : ℂ) ∨ Real.sqrt zeta < ‖z‖ := by
  set ω : ℝ := Real.sqrt zeta
  have hω_lt_one : ω < 1 := by
    dsimp only [ω]; rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact zeta_lt_one
  have hω_sum : ω + ω ^ 2 + ω ^ 3 = 1 := by linarith [sqrt_zeta_cubic_real]
  have hfac : (1 + z) * (1 - z - z ^ 2 - z ^ 3) = 0 := by linear_combination hz
  rcases mul_eq_zero.1 hfac with h1 | hcub
  · right; rw [eq_neg_of_add_eq_zero_right h1, norm_neg, norm_one]; exact hω_lt_one
  · have hsum1 : z + z ^ 2 + z ^ 3 = 1 := by linear_combination -hcub
    have hnorm_ge : ω ≤ ‖z‖ := by
      by_contra hlt; push Not at hlt
      have hnn : 0 ≤ ‖z‖ := norm_nonneg z
      have h1 : (1 : ℝ) ≤ ‖z‖ + ‖z‖ ^ 2 + ‖z‖ ^ 3 := by
        calc
          (1 : ℝ) = ‖z + z ^ 2 + z ^ 3‖ := by rw [hsum1, norm_one]
          _ ≤ ‖z + z ^ 2‖ + ‖z ^ 3‖ := norm_add_le _ _
          _ ≤ (‖z‖ + ‖z ^ 2‖) + ‖z ^ 3‖ := add_le_add (norm_add_le _ _) le_rfl
          _ = ‖z‖ + ‖z‖ ^ 2 + ‖z‖ ^ 3 := by simp [norm_pow]
      linarith [pow_lt_pow_left₀ hlt hnn (by norm_num : 2 ≠ 0),
        pow_lt_pow_left₀ hlt hnn (by norm_num : 3 ≠ 0)]
    rcases lt_or_eq_of_le hnorm_ge with hgt | heq
    · exact Or.inr hgt
    · left
      have hre_sum : z.re + (z ^ 2).re + (z ^ 3).re = 1 := by
        simpa [Complex.add_re] using congrArg Complex.re hsum1
      have hle1 : z.re ≤ ω := by rw [heq]; exact Complex.re_le_norm z
      have hle2 : (z ^ 2).re ≤ ω ^ 2 := (Complex.re_le_norm _).trans_eq (by rw [norm_pow, ← heq])
      have hle3 : (z ^ 3).re ≤ ω ^ 3 := (Complex.re_le_norm _).trans_eq (by rw [norm_pow, ← heq])
      have hre_eq : z.re = ω := by linarith
      have hnormSq : z.re ^ 2 + z.im ^ 2 = ω ^ 2 := by
        have hsq := Complex.normSq_eq_norm_sq z
        rwa [Complex.normSq_apply, ← heq, ← sq, ← sq] at hsq
      exact Complex.ext hre_eq (sq_eq_zero_iff.1 (by rw [hre_eq] at hnormSq; linarith))

private def shiftSDiag (r n : ℕ) : ℂ := if n < r then 0 else (sDiag (n - r) : ℂ)

private lemma sDiag_linear_rel (n : ℕ) :
    shiftSDiag 0 n - shiftSDiag 1 n - shiftSDiag 2 n - shiftSDiag 3 n =
      if n = 0 then 1 else if n = 1 then 1 else 0 := by
  let lhsSeq : ℕ → ℂ := fun m ↦ shiftSDiag 0 m - shiftSDiag 1 m - shiftSDiag 2 m - shiftSDiag 3 m
  let rhsSeq : ℕ → ℂ := fun m ↦ if m = 0 then 1 else if m = 1 then 1 else 0
  have hlhs : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 3),
      HasSum (fun m : ℕ ↦ lhsSeq m * z ^ m) (1 + z) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hbase : HasSum (fun m : ℕ ↦ (sDiag m : ℂ) * z ^ m) (sDiagSeries z) := by
      rw [sDiagSeries_eq_tComplex hz]; exact hasSum_sDiagSeries hz
    have hshift : ∀ r : ℕ,
        HasSum (fun m : ℕ ↦ shiftSDiag r m * z ^ m) (sDiagSeries z * z ^ r) := fun r ↦ by
      rw [← hasSum_nat_add_iff' r,
        Finset.sum_eq_zero fun i hi ↦ by simp [shiftSDiag, Finset.mem_range.1 hi], sub_zero]
      refine (hbase.mul_right (z ^ r)).congr_fun fun m ↦ ?_
      simp only [shiftSDiag, show ¬(m + r < r) by omega, ↓reduceIte,
        Nat.add_sub_cancel, pow_add]; ring
    have hcomb := (((hshift 0).sub (hshift 1)).sub (hshift 2)).sub (hshift 3)
    have hmul : sDiagSeries z * (1 - z - z ^ 2 - z ^ 3) = 1 + z := by
      rw [sDiagSeries_eq_div_cubic hz, div_mul_cancel₀ _ (cubic_denom_ne_zero_of_norm_lt hz)]
    rw [show sDiagSeries z * z ^ 0 - sDiagSeries z * z ^ 1 - sDiagSeries z * z ^ 2 -
      sDiagSeries z * z ^ 3 = 1 + z by linear_combination hmul] at hcomb
    exact hcomb.congr_fun fun m ↦ by dsimp only [lhsSeq]; ring
  have hrhs : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 3),
      HasSum (fun m : ℕ ↦ rhsSeq m * z ^ m) (1 + z) := fun z _ ↦ by
    rw [show (1 : ℂ) + z = ∑ m ∈ Finset.range 2, rhsSeq m * z ^ m by
      simp [Finset.sum_range_succ, rhsSeq]]
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm; simp [rhsSeq, show m ≠ 0 by omega, show m ≠ 1 by omega]
  exact congrFun (eq_of_hasSum_pow_ball (by norm_num : (0 : ℝ) < 1 / 3) hlhs hrhs) n

@[simp] theorem sDiag_zero : sDiag 0 = 1 := by
  have h := sDiag_linear_rel 0
  simp only [shiftSDiag, not_lt_zero, ↓reduceIte, Nat.sub_zero, zero_lt_one,
    Nat.zero_lt_of_ne_zero (by decide : 2 ≠ 0), Nat.zero_lt_of_ne_zero (by decide : 3 ≠ 0),
    sub_zero] at h
  exact_mod_cast h

@[simp] theorem sDiag_one : sDiag 1 = 2 := by
  have h1 : (sDiag 1 : ℂ) - (sDiag 0 : ℂ) = 1 := by simpa [shiftSDiag] using sDiag_linear_rel 1
  rw [sDiag_zero, Nat.cast_one] at h1
  exact Nat.cast_injective (by linear_combination h1 : (sDiag 1 : ℂ) = ((2 : ℕ) : ℂ))

@[simp] theorem sDiag_two : sDiag 2 = 3 := by
  have h1 : (sDiag 2 : ℂ) - (sDiag 1 : ℂ) - (sDiag 0 : ℂ) = 0 := by
    simpa [shiftSDiag] using sDiag_linear_rel 2
  rw [sDiag_one, sDiag_zero] at h1
  exact Nat.cast_injective (by push_cast; linear_combination h1 : (sDiag 2 : ℂ) = ((3 : ℕ) : ℂ))

/-- Three-term Tribonacci recurrence $s(p + 3) = s(p + 2) + s(p + 1) + s(p)$ for the anti-diagonal
sums `sDiag`, induced by $S(z)(1 - z - z^2 - z^3) = 1 + z$. -/
theorem sDiag_add_three (p : ℕ) : sDiag (p + 3) = sDiag (p + 2) + sDiag (p + 1) + sDiag p := by
  have h := sDiag_linear_rel (p + 3)
  simp only [shiftSDiag, show ¬(p + 3 < 0) by omega, show ¬(p + 3 < 1) by omega,
    show ¬(p + 3 < 2) by omega, show ¬(p + 3 < 3) by omega, ↓reduceIte,
    show p + 3 ≠ 0 by omega, show p + 3 ≠ 1 by omega, Nat.sub_zero,
    show p + 3 - 1 = p + 2 by omega, show p + 3 - 2 = p + 1 by omega, Nat.add_sub_cancel] at h
  exact Nat.cast_injective
    (by push_cast; linear_combination h :
      (sDiag (p + 3) : ℂ) = ((sDiag (p + 2) + sDiag (p + 1) + sDiag p : ℕ) : ℂ))

/-- Explicit upper bound $s(p) \le 2 \zeta^{-p / 2}$ for all $p \in \mathbb{N}$. -/
theorem sDiag_le_two_mul_zeta_rpow (p : ℕ) :
    (sDiag p : ℝ) ≤ 2 * zeta ^ (-(p : ℝ) / 2) := by
  set ω : ℝ := Real.sqrt zeta
  set α : ℝ := ω⁻¹
  have hω_pos : 0 < ω := Real.sqrt_pos.2 zeta_pos
  have hωα : ω * α = 1 := mul_inv_cancel₀ hω_pos.ne'
  have hω_lt : ω < 3 / 5 := by dsimp only [ω]; rw [Real.sqrt_lt' (by norm_num)]; linarith [zeta_lt]
  have hα_gt_one : 1 < α := by dsimp only [α]; rw [← one_div, lt_div_iff₀ hω_pos]; linarith
  have hα_sq_gt : 3 < α ^ 2 := by
    have hsq : α ^ 2 = zeta⁻¹ := by dsimp only [α, ω]; rw [inv_pow, Real.sq_sqrt zeta_pos.le]
    linarith [zeta_inv_gt]
  have hα_rec : ∀ m : ℕ, α ^ (m + 3) = α ^ (m + 2) + α ^ (m + 1) + α ^ m := fun m ↦ by
    have hω_sum : ω + ω ^ 2 + ω ^ 3 = 1 := by dsimp only [ω]; linarith [sqrt_zeta_cubic_real]
    have hmul : α ^ (m + 3) * ω ^ 3 = (α ^ (m + 2) + α ^ (m + 1) + α ^ m) * ω ^ 3 := by
      calc
        α ^ (m + 3) * ω ^ 3 = α ^ m * (ω * α) ^ 3 := by ring
        _ = α ^ m * (ω + ω ^ 2 + ω ^ 3) := by rw [hωα, one_pow, hω_sum]
        _ = α ^ m * ((ω * α) ^ 2 * ω + (ω * α) * ω ^ 2 + ω ^ 3) := by rw [hωα]; ring
        _ = (α ^ (m + 2) + α ^ (m + 1) + α ^ m) * ω ^ 3 := by ring
    exact mul_right_cancel₀ (pow_ne_zero 3 hω_pos.ne') hmul
  have hbound : ∀ n : ℕ, (sDiag n : ℝ) ≤ 2 * α ^ n := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | _ | _ | m
      · simp
      · rw [sDiag_one, Nat.cast_ofNat, pow_one]; linarith
      · rw [sDiag_two, Nat.cast_ofNat, show 0 + 1 + 1 = 2 from rfl]; linarith
      · rw [sDiag_add_three m, Nat.cast_add, Nat.cast_add, hα_rec m]
        linarith [ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
  have hpow_eq : α ^ p = zeta ^ (-(p : ℝ) / 2) := by
    dsimp only [α, ω]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg zeta_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul zeta_pos.le]; congr 1; ring
  rw [← hpow_eq]; exact hbound p

/-- Big-O estimate $s(p) = O(\zeta^{-p / 2})$ as $p \to \infty$. -/
theorem sDiag_isBigO :
    (fun p : ℕ ↦ (sDiag p : ℝ)) =O[Filter.atTop] (fun p : ℕ ↦ zeta ^ (-(p : ℝ) / 2)) := by
  refine Asymptotics.isBigO_iff.2 ⟨2, Filter.Eventually.of_forall fun p ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg zeta_pos.le _)]
  exact sDiag_le_two_mul_zeta_rpow p

/-- Explicit uniform bound $t(i, j) \le 2 \, \zeta^{-(i + j) / 2}$ for all $i, j \in \mathbb{N}$. -/
theorem tNum_le_two_mul_zeta_rpow (i j : ℕ) :
    (tNum i j : ℝ) ≤ 2 * zeta ^ (-((i : ℝ) + j) / 2) := by
  have hle : (tNum i j : ℝ) ≤ (sDiag (i + j) : ℝ) := by exact_mod_cast tNum_le_sDiag i j
  have hs := sDiag_le_two_mul_zeta_rpow (i + j)
  rw [show -((i + j : ℕ) : ℝ) / 2 = -((i : ℝ) + j) / 2 by push_cast; rfl] at hs
  exact hle.trans hs

/-- Uniform `Asymptotics.IsBigO` bound $t(i, j) = O\bigl(\zeta^{-(i + j) / 2}\bigr)$ on `⊤` over all
$(i, j) \in \mathbb{N} \times \mathbb{N}$. -/
theorem tNum_isBigO_top :
    (fun p : ℕ × ℕ ↦ (tNum p.1 p.2 : ℝ)) =O[⊤]
      (fun p : ℕ × ℕ ↦ zeta ^ (-((p.1 : ℝ) + p.2) / 2)) := by
  refine Asymptotics.isBigO_iff.2 ⟨2, Filter.Eventually.of_forall fun p ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg zeta_pos.le _)]
  exact tNum_le_two_mul_zeta_rpow p.1 p.2

end Papers.arxiv_2607_17102
