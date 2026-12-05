module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2602_00967.OperatorRepresentations
public import Papers.arxiv_2602_00967.PolynomialLF

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Generators $A$ of Exponential Operators $T = e^A$ on $\mathbb{R}[x_1, \dots, x_n]$

This module formalizes Section 5 (, lines 601–690) of Philipp J. di Dio,
*"Linear Operators $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ and
$K$-Positivity Preserver: A Short Review"* (`arXiv:2602.00967v1`), proved under standard Lean
axioms:

1. **Exponential generator set $\mathfrak{g}$ and exponential semigroup**:
   `HasPolyExpAt`, `polyExpGenSet`, `polyExp`, `polyExpSemigroup`, group/semigroup laws
   $e^{(s+t)A} = e^{sA} \circ e^{tA}$, agreement with the Banach algebra exponential
   `NormedSpace.exp` on finite-dimensional $A$-invariant subspaces, and membership of all
   degree-preserving operators and constant-coefficient differential operators in $\mathfrak{g}$.
2. **Characterization of $\mathfrak{g}$**: the four-way equivalence (`mem_polyExpGenSet_iff_tfae`
   and pairwise `_iff` theorems) between $A \in \mathfrak{g}$, boundedness of monomial iterate
   degrees $\sup_{k \in \mathbb{N}} \deg(A^k x^\alpha) < \infty$, boundedness of polynomial iterate
   degrees $\sup_{k \in \mathbb{N}} \deg(A^k p) < \infty$, and exhaustion of
   $\mathbb{R}[x_1,\dots,x_n]$ by finite-dimensional $A$-invariant subspaces.
3. **Existence of complex eigenvalues**: complexification `complexifyPolyOp` on
   $\mathbb{C}[x_1,\dots,x_n]$ and `exists_hasEigenvalue_complexifyPolyOp` showing every
   $A \in \mathfrak{g}$ admits at least one complex eigenvalue.
4. **Power-series, Euler-limit, and resolvent-limit formulas**: unconditional LF-space power-series
   and Euler-limit representations for every $A \in \mathfrak{g}$, the Euler dilation operator
   `eulerVarOp` ($x_1 \partial_1 \in \mathfrak{g}$ for $n \ge 1$) witnessing global
   non-invertibility of $\mathbf{1} - k^{-1} A$ on $\mathbb{R}[x_1,\dots,x_n]$ for every integer
   $k \ge 1$, and the repaired resolvent-limit theorem on every finite-dimensional $A$-invariant
   subspace.

## Main declarations

* `Papers.arxiv_2602_00967.HasPolyExpAt`,
  `Papers.arxiv_2602_00967.polyExpGenSet`,
  `Papers.arxiv_2602_00967.polyExp`,
  `Papers.arxiv_2602_00967.polyExpSemigroup`,
  `Papers.arxiv_2602_00967.polyExpSemigroup_zero`,
  `Papers.arxiv_2602_00967.polyExpSemigroup_add`,
  `Papers.arxiv_2602_00967.polyExp_commute_self`,
  `Papers.arxiv_2602_00967.polyExp_eq_normedExp_on_invariant_submodule`,
  `Papers.arxiv_2602_00967.mem_polyExpGenSet_of_mapsTo_restrictTotalDegree`,
  `Papers.arxiv_2602_00967.diffSeriesOp_C_mem_polyExpGenSet`.
* `Papers.arxiv_2602_00967.mem_polyExpGenSet_iff_tfae`,
  `Papers.arxiv_2602_00967.mem_polyExpGenSet_iff_bddAbove_monomial`,
  `Papers.arxiv_2602_00967.mem_polyExpGenSet_iff_bddAbove_totalDegree`,
  `Papers.arxiv_2602_00967.mem_polyExpGenSet_iff_exists_invariant_subspaces`,
  `Papers.arxiv_2602_00967.mem_polyExpGenSet_iff_tendsto_range_sum`.
* `Papers.arxiv_2602_00967.complexifyPolyOp`,
  `Papers.arxiv_2602_00967.exists_hasEigenvalue_complexifyPolyOp`.
* `Papers.arxiv_2602_00967.hasSum_polyExp`,
  `Papers.arxiv_2602_00967.tendsto_euler_polyExp`,
  `Papers.arxiv_2602_00967.eulerVarOp`,
  `Papers.arxiv_2602_00967.eulerVarOp_mem_polyExpGenSet`,
  `Papers.arxiv_2602_00967.not_injective_one_sub_inv_smul_eulerVarOp`,
  `Papers.arxiv_2602_00967.not_isUnit_one_sub_inv_smul_eulerVarOp`,
  `Papers.arxiv_2602_00967.exists_isUnit_and_tendsto_resolvent_on_invariant_submodule`,
  `Papers.arxiv_2602_00967.exists_nondegenerate_polyExpGenSet_witness`.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`),
Section 5 (, lines 601–690):

* Definition 5.1 (, lines 622–630): `HasPolyExpAt`, `polyExpGenSet`, `polyExp`,
  `polyExpSemigroup`.
* Theorem 5.2 (, lines 636–661): `mem_polyExpGenSet_iff_tfae`,
  `mem_polyExpGenSet_iff_bddAbove_monomial`, `mem_polyExpGenSet_iff_bddAbove_totalDegree`,
  `mem_polyExpGenSet_iff_exists_invariant_subspaces`.
* Proposition 5.3 (, lines 667–678): `complexifyPolyOp`,
  `exists_hasEigenvalue_complexifyPolyOp`.
* Corollary 5.4 (lines 684–689): `hasSum_polyExp`, `tendsto_euler_polyExp`, `eulerVarOp`,
  `not_injective_one_sub_inv_smul_eulerVarOp`, `not_isUnit_one_sub_inv_smul_eulerVarOp`,
  `exists_isUnit_and_tendsto_resolvent_on_invariant_submodule`.

## Formalization notes

In Corollary 5.4 (lines 684–689 of `arXiv:2602.00967v1`), two statement discrepancies are noted:
1. The summation index in $\sum_{k \in \mathbb{N}_0^n} \frac{A^k}{k!}$ is a typographical slip for
   scalar iteration index $k \in \mathbb{N}_0$ (`hasSum_polyExp`).
2. In the global resolvent formula $\lim_{k \to \infty} (\mathbf{1} - A / k)^{-k}$ on the full
   infinite-dimensional space $\mathbb{R}[x_1,\dots,x_n]$, when $n \ge 1$ the Euler dilation
   operator $A = x_1 \partial_1$ (`eulerVarOp`) belongs to $\mathfrak{g}$
   (`eulerVarOp_mem_polyExpGenSet`), yet $(\mathbf{1} - k^{-1} A)(x_1^k) = 0$ for every integer
   $k \ge 1$, so $\mathbf{1} - k^{-1} A$ is neither injective nor invertible as a global linear
   endomorphism of $\mathbb{R}[x_1,\dots,x_n]$ (`not_injective_one_sub_inv_smul_eulerVarOp`,
   `not_isUnit_one_sub_inv_smul_eulerVarOp`). In line with line 681 of the source text, restricting
   to any finite-dimensional $A$-invariant subspace $V \le \mathbb{R}[x_1,\dots,x_n]$ restores
   invertibility of $\mathbf{1}_V - k^{-1} A|_V$ for all sufficiently large $k$ and convergence of
   $(\mathbf{1}_V - k^{-1} A|_V)^{-k} v \to e^A v$ in the LF-space topology
   (`exists_isUnit_and_tendsto_resolvent_on_invariant_submodule`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00967

open Filter Set Topology TopologicalSpace
open scoped BigOperators NNReal

/-! ### Banach-space operator exponential, Euler limit, and resolvent limit helpers -/

section BanachOperatorLimits

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace W] in
private lemma norm_pow_clm_le (x : W →L[ℝ] W) : ∀ m : ℕ, ‖x ^ m‖ ≤ ‖x‖ ^ m
  | 0 => by
      rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
  | m + 1 => by
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_clm_le x m)
        (norm_nonneg x))

omit [CompleteSpace W] in
private lemma norm_pow_sub_pow_clm_le {x y : W →L[ℝ] W} {M : ℝ} (hM : 0 ≤ M)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ∀ k : ℕ, ‖x ^ k - y ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖x - y‖
  | 0 => by simp
  | 1 => by simp
  | j + 2 => by
      have hdecomp : x ^ (j + 2) - y ^ (j + 2) =
          x * (x ^ (j + 1) - y ^ (j + 1)) + (x - y) * y ^ (j + 1) := by
        simp only [pow_succ' _ (j + 1), mul_sub, sub_mul, sub_add_sub_cancel]
      have h1 : ‖x * (x ^ (j + 1) - y ^ (j + 1))‖ ≤
          ((j + 1 : ℕ) : ℝ) * M ^ (j + 1) * ‖x - y‖ := by
        calc ‖x * (x ^ (j + 1) - y ^ (j + 1))‖
          _ ≤ ‖x‖ * ‖x ^ (j + 1) - y ^ (j + 1)‖ := norm_mul_le _ _
          _ ≤ M * (((j + 1 : ℕ) : ℝ) * M ^ j * ‖x - y‖) :=
              mul_le_mul hx (norm_pow_sub_pow_clm_le hM hx hy (j + 1)) (norm_nonneg _) hM
          _ = ((j + 1 : ℕ) : ℝ) * M ^ (j + 1) * ‖x - y‖ := by rw [pow_succ']; ring
      have h2 : ‖(x - y) * y ^ (j + 1)‖ ≤ M ^ (j + 1) * ‖x - y‖ := by
        calc ‖(x - y) * y ^ (j + 1)‖
          _ ≤ ‖x - y‖ * ‖y ^ (j + 1)‖ := norm_mul_le _ _
          _ ≤ ‖x - y‖ * ‖y‖ ^ (j + 1) :=
              mul_le_mul_of_nonneg_left (norm_pow_clm_le y (j + 1)) (norm_nonneg _)
          _ ≤ ‖x - y‖ * M ^ (j + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy (j + 1))
                (norm_nonneg _)
          _ = M ^ (j + 1) * ‖x - y‖ := mul_comm _ _
      rw [hdecomp]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      change ((j + 1 : ℕ) : ℝ) * M ^ (j + 1) * ‖x - y‖ + M ^ (j + 1) * ‖x - y‖ =
        ((j + 2 : ℕ) : ℝ) * M ^ (j + 1) * ‖x - y‖
      push_cast; ring

private lemma exp_pow_clm (x : W →L[ℝ] W) :
    ∀ k : ℕ, (NormedSpace.exp x) ^ k = NormedSpace.exp (k • x)
  | 0 => by rw [pow_zero, zero_smul, NormedSpace.exp_zero]
  | k + 1 => by
      have hcomm : Commute (k • x) x := by
        rw [← Nat.cast_smul_eq_nsmul ℝ]
        exact Commute.smul_left (Commute.refl x) (k : ℝ)
      have hadd : NormedSpace.exp (k • x + x) =
          NormedSpace.exp (k • x) * NormedSpace.exp x := by
        refine NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm ?_ ?_ <;>
          simp [NormedSpace.expSeries_radius_eq_top (𝕂 := ℝ)]
      rw [pow_succ, exp_pow_clm x k, succ_nsmul, hadd]

omit [CompleteSpace W] in
private lemma norm_exp_clm_le (x : W →L[ℝ] W) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have hexp : NormedSpace.exp x = ∑' m : ℕ, ((m.factorial : ℝ)⁻¹) • x ^ m := by
    simpa using congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := W →L[ℝ] W)) x
  have hreal : HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) * ‖x‖ ^ m) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖)
  rw [hexp, ← hreal.tsum_eq]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x)).trans
    (Summable.tsum_le_tsum (fun m ↦ ?_)
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x) hreal.summable)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (norm_pow_clm_le x m) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma norm_exp_sub_one_add_clm_le {x : W →L[ℝ] W} (hx : ‖x‖ ≤ 1 / 2) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ 2 * ‖x‖ ^ 2 := by
  have htail := (hasSum_nat_add_iff' 2).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
  have hinit : ∑ m ∈ Finset.range 2, ((m.factorial : ℝ)⁻¹) • x ^ m = 1 + x := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  rw [hinit] at htail
  have hgeom : HasSum (fun j : ℕ ↦ ‖x‖ ^ 2 * ‖x‖ ^ j) (‖x‖ ^ 2 * (1 - ‖x‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg x) (by linarith)).mul_left (‖x‖ ^ 2)
  have hterm : ∀ j : ℕ, ‖(((j + 2).factorial : ℝ)⁻¹) • x ^ (j + 2)‖ ≤ ‖x‖ ^ 2 * ‖x‖ ^ j := by
    intro j
    have hfac1 : (1 : ℝ) ≤ ((j + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 2)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc (((j + 2).factorial : ℝ)⁻¹) * ‖x ^ (j + 2)‖
      _ ≤ 1 * ‖x‖ ^ (j + 2) := mul_le_mul (inv_le_one_of_one_le₀ hfac1)
          (norm_pow_clm_le x (j + 2)) (norm_nonneg _) zero_le_one
      _ = ‖x‖ ^ 2 * ‖x‖ ^ j := by ring
  have hsumm_norm : Summable fun j : ℕ ↦ ‖(((j + 2).factorial : ℝ)⁻¹) • x ^ (j + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom.summable
  rw [← htail.tsum_eq]
  calc ‖∑' j : ℕ, (((j + 2).factorial : ℝ)⁻¹) • x ^ (j + 2)‖
    _ ≤ ∑' j : ℕ, ‖(((j + 2).factorial : ℝ)⁻¹) • x ^ (j + 2)‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' j : ℕ, ‖x‖ ^ 2 * ‖x‖ ^ j := hsumm_norm.tsum_le_tsum hterm hgeom.summable
    _ = ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ := hgeom.tsum_eq
    _ ≤ ‖x‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left
        ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)) (sq_nonneg _)
    _ = 2 * ‖x‖ ^ 2 := mul_comm _ _

private lemma tendsto_euler_clm (B : W →L[ℝ] W) :
    Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)⁻¹ • B) ^ k) atTop (𝓝 (NormedSpace.exp B)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := 2 * ‖B‖ ^ 2 * Real.exp ‖B‖
  have hzero : Tendsto (fun k : ℕ ↦ C * (k : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  let K₀ : ℕ := Nat.ceil (2 * ‖B‖) + 1
  filter_upwards [Filter.eventually_ge_atTop K₀] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.succ_pos _) hk)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let x : W →L[ℝ] W := (k : ℝ)⁻¹ • B
  have hx_norm : ‖x‖ = ‖B‖ / k := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), div_eq_inv_mul]
  have hx_half : ‖x‖ ≤ 1 / 2 := by
    rw [hx_norm, div_le_iff₀ hk_pos]
    have hceil : 2 * ‖B‖ ≤ K₀ :=
      (Nat.le_ceil (2 * ‖B‖)).trans (by exact_mod_cast Nat.le_succ _)
    have hkR : (K₀ : ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith
  have hexp_pow : (NormedSpace.exp x) ^ k = NormedSpace.exp B := by
    rw [exp_pow_clm, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk_ne, one_smul]
  let M : ℝ := Real.exp ‖x‖
  have h1x : ‖1 + x‖ ≤ M := by
    calc ‖1 + x‖ ≤ ‖(1 : W →L[ℝ] W)‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + ‖x‖ := by
          rw [ContinuousLinearMap.one_def]
          exact add_le_add_left ContinuousLinearMap.norm_id_le _
      _ ≤ M := by linarith [Real.add_one_le_exp ‖x‖]
  have hMk : M ^ (k - 1) ≤ Real.exp ‖B‖ := by
    calc M ^ (k - 1) ≤ M ^ k := pow_le_pow_right₀ (Real.one_le_exp (norm_nonneg x)) (Nat.sub_le k 1)
      _ = Real.exp (k * ‖x‖) := (Real.exp_nat_mul ‖x‖ k).symm
      _ = Real.exp ‖B‖ := by rw [hx_norm, mul_div_cancel₀ _ hk_ne]
  rw [← hexp_pow]
  calc ‖(1 + x) ^ k - (NormedSpace.exp x) ^ k‖
    _ ≤ (k : ℝ) * M ^ (k - 1) * ‖(1 + x) - NormedSpace.exp x‖ :=
        norm_pow_sub_pow_clm_le (Real.exp_nonneg _) h1x (norm_exp_clm_le x) k
    _ ≤ (k : ℝ) * Real.exp ‖B‖ * (2 * ‖x‖ ^ 2) := by
        rw [norm_sub_rev]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hMk (Nat.cast_nonneg k))
          (norm_exp_sub_one_add_clm_le hx_half) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg k) (Real.exp_nonneg _))
    _ = C * (k : ℝ)⁻¹ := by simp only [C, hx_norm]; field_simp [hk_ne]

private lemma exists_isUnit_and_tendsto_resolvent_clm (B : W →L[ℝ] W) :
    (∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k ≥ K₀, IsUnit (1 - (k : ℝ)⁻¹ • B)) ∧
      Tendsto (fun k : ℕ ↦ Ring.inverse (1 - (k : ℝ)⁻¹ • B) ^ k) atTop
        (𝓝 (NormedSpace.exp B)) := by
  let K₀ : ℕ := Nat.ceil (2 * ‖B‖) + 1
  have hK₀ : 1 ≤ K₀ := Nat.le_add_left 1 _
  have hhalf_of_ge : ∀ k ≥ K₀, ‖(k : ℝ)⁻¹ • B‖ ≤ 1 / 2 := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hK₀.trans hk))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), ← div_eq_inv_mul,
      div_le_iff₀ hk_pos]
    have hceil : 2 * ‖B‖ ≤ K₀ :=
      (Nat.le_ceil (2 * ‖B‖)).trans (by exact_mod_cast Nat.le_succ _)
    have hkR : (K₀ : ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith
  have hunit : ∀ k ≥ K₀, IsUnit (1 - (k : ℝ)⁻¹ • B) := fun k hk ↦
    ⟨Units.oneSub ((k : ℝ)⁻¹ • B) (lt_of_le_of_lt (hhalf_of_ge k hk) (by norm_num)), rfl⟩
  refine ⟨⟨K₀, hK₀, hunit⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := 4 * ‖B‖ ^ 2 * Real.exp (2 * ‖B‖)
  have hzero : Tendsto (fun k : ℕ ↦ C * (k : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop K₀] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hK₀.trans hk))
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let x : W →L[ℝ] W := (k : ℝ)⁻¹ • B
  have hx_norm : ‖x‖ = ‖B‖ / k := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), div_eq_inv_mul]
  have hx_half : ‖x‖ ≤ 1 / 2 := hhalf_of_ge k hk
  let u : (W →L[ℝ] W)ˣ := Units.oneSub x (lt_of_le_of_lt hx_half (by norm_num))
  have hu_coe : (u : W →L[ℝ] W) = 1 - x := rfl
  let U : W →L[ℝ] W := Ring.inverse (1 - x)
  have hU_eq : U = ↑(u⁻¹) := by simp [U, ← hu_coe]
  have hU_mul : U * (1 - x) = 1 := by rw [hU_eq, ← hu_coe, Units.inv_mul]
  have hU_one_add : U = 1 + U * x := by
    have hsub : U - U * x = 1 := by simpa [mul_sub, mul_one] using hU_mul
    calc U = U - U * x + U * x := (sub_add_cancel U (U * x)).symm
      _ = 1 + U * x := by rw [hsub]
  have h1_le : ‖(1 : W →L[ℝ] W)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
  have hU_step : ‖U‖ ≤ 1 + ‖U‖ * ‖x‖ := by
    calc ‖U‖ = ‖1 + U * x‖ := by rw [← hU_one_add]
      _ ≤ ‖(1 : W →L[ℝ] W)‖ + ‖U * x‖ := norm_add_le _ _
      _ ≤ 1 + ‖U‖ * ‖x‖ := add_le_add h1_le (norm_mul_le _ _)
  have hU_two : ‖U‖ ≤ 2 := by
    have : ‖U‖ * ‖x‖ ≤ ‖U‖ * (1 / 2) := mul_le_mul_of_nonneg_left hx_half (norm_nonneg U)
    linarith
  let M : ℝ := Real.exp (2 * ‖x‖)
  have hU_le_M : ‖U‖ ≤ M := by
    have h2x : ‖U‖ * ‖x‖ ≤ 2 * ‖x‖ := mul_le_mul_of_nonneg_right hU_two (norm_nonneg x)
    have hlin : 1 + 2 * ‖x‖ ≤ M := by linarith [Real.add_one_le_exp (2 * ‖x‖)]
    linarith
  have hexp_le_M : ‖NormedSpace.exp x‖ ≤ M :=
    (norm_exp_clm_le x).trans (Real.exp_le_exp.mpr (by linarith [norm_nonneg x]))
  have hU_diff_1x : ‖U - (1 + x)‖ ≤ 2 * ‖x‖ ^ 2 := by
    have hid : U - (1 + x) = U * x ^ 2 := by
      have hU_sub_one : U - 1 = U * x := by
        calc U - 1 = (1 + U * x) - 1 := by nth_rw 1 [hU_one_add]
          _ = U * x := add_sub_cancel_left 1 (U * x)
      calc U - (1 + x) = (U - 1) - x := sub_add_eq_sub_sub U 1 x
        _ = U * x - 1 * x := by rw [hU_sub_one, one_mul]
        _ = (U - 1) * x := (sub_mul U 1 x).symm
        _ = (U * x) * x := by rw [hU_sub_one]
        _ = U * x ^ 2 := by rw [sq, mul_assoc]
    rw [hid]
    calc ‖U * x ^ 2‖ ≤ ‖U‖ * ‖x ^ 2‖ := norm_mul_le _ _
      _ ≤ 2 * ‖x‖ ^ 2 := mul_le_mul hU_two (norm_pow_clm_le x 2) (norm_nonneg _) (by norm_num)
  have hU_diff_exp : ‖U - NormedSpace.exp x‖ ≤ 4 * ‖x‖ ^ 2 := by
    calc ‖U - NormedSpace.exp x‖
      _ = ‖(U - (1 + x)) - (NormedSpace.exp x - (1 + x))‖ := by abel_nf
      _ ≤ ‖U - (1 + x)‖ + ‖NormedSpace.exp x - (1 + x)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖x‖ ^ 2 + 2 * ‖x‖ ^ 2 := add_le_add hU_diff_1x (norm_exp_sub_one_add_clm_le hx_half)
      _ = 4 * ‖x‖ ^ 2 := by ring
  have hexp_pow : (NormedSpace.exp x) ^ k = NormedSpace.exp B := by
    rw [exp_pow_clm, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk_ne, one_smul]
  have hMk : M ^ (k - 1) ≤ Real.exp (2 * ‖B‖) := by
    calc M ^ (k - 1) ≤ M ^ k := pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (Nat.sub_le k 1)
      _ = Real.exp (k * (2 * ‖x‖)) := (Real.exp_nat_mul (2 * ‖x‖) k).symm
      _ = Real.exp (2 * ‖B‖) := by congr 1; rw [hx_norm]; field_simp [hk_ne]
  rw [← hexp_pow]
  calc ‖U ^ k - (NormedSpace.exp x) ^ k‖
    _ ≤ (k : ℝ) * M ^ (k - 1) * ‖U - NormedSpace.exp x‖ :=
        norm_pow_sub_pow_clm_le (Real.exp_nonneg _) hU_le_M hexp_le_M k
    _ ≤ (k : ℝ) * Real.exp (2 * ‖B‖) * (4 * ‖x‖ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMk (Nat.cast_nonneg k)) hU_diff_exp
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg k) (Real.exp_nonneg _))
    _ = C * (k : ℝ)⁻¹ := by simp only [C, hx_norm]; field_simp [hk_ne]

end BanachOperatorLimits

/-! ### Finite-dimensional invariant polynomial subspaces via normed degree stages -/

section InvariantStageSubspaces

/-- Every finite-dimensional subspace of `MvPolynomial (Fin n) ℝ` has uniformly bounded total
degree. -/
theorem exists_totalDegree_le_of_module_finite {n : ℕ}
    (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) [Module.Finite ℝ V] :
    ∃ D : ℕ, ∀ p ∈ V, p.totalDegree ≤ D := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℝ) (M := V)
  let D : ℕ := s.sup fun v : V ↦ v.1.totalDegree
  refine ⟨D, fun p hp ↦ ?_⟩
  let U : Submodule ℝ V := (MvPolynomial.restrictTotalDegree (Fin n) ℝ D).comap V.subtype
  have hle : Submodule.span ℝ (s : Set V) ≤ U := Submodule.span_le.mpr fun v hv ↦ by
    change v.1 ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ D
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact Finset.le_sup (f := fun w : V ↦ w.1.totalDegree) hv
  have hpU : (⟨p, hp⟩ : V) ∈ U := hle (by rw [hs]; trivial)
  exact (MvPolynomial.mem_restrictTotalDegree (Fin n) D p).mp hpU

/-- Realization of a polynomial submodule `V` inside the normed degree stage
`MvPolynomialLF.Stage n ℝ D`. -/
def stageSubmodule {n : ℕ} (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ) :
    Submodule ℝ (MvPolynomialLF.Stage n ℝ D) :=
  V.comap ((MvPolynomial.restrictTotalDegree (Fin n) ℝ D).subtype.comp
    (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ D).toLinearMap)

@[simp, grind =]
theorem mem_stageSubmodule_iff {n : ℕ} {V : Submodule ℝ (MvPolynomial (Fin n) ℝ)} {D : ℕ}
    {x : MvPolynomialLF.Stage n ℝ D} :
    x ∈ stageSubmodule V D ↔ x.val.1 ∈ V := by
  simp [stageSubmodule]

/-- Canonical linear equivalence between a degree-bounded subspace `V` of
`MvPolynomial (Fin n) ℝ` and `stageSubmodule V D`. -/
def stageSubmoduleEquiv {n : ℕ} (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hVD : ∀ p ∈ V, p.totalDegree ≤ D) :
    V ≃ₗ[ℝ] stageSubmodule V D where
  toFun v := ⟨⟨⟨v.1, (MvPolynomial.mem_restrictTotalDegree (Fin n) D v.1).mpr (hVD v.1 v.2)⟩⟩,
    mem_stageSubmodule_iff.mpr v.2⟩
  invFun w := ⟨w.1.val.1, mem_stageSubmodule_iff.mp w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem stageSubmoduleEquiv_apply_val {n : ℕ} (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hVD : ∀ p ∈ V, p.totalDegree ≤ D) (v : V) :
    (stageSubmoduleEquiv V D hVD v).1.val.1 = v.1 := by rfl

@[simp, grind =]
theorem stageSubmoduleEquiv_symm_coe {n : ℕ} (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hVD : ∀ p ∈ V, p.totalDegree ≤ D) (w : stageSubmodule V D) :
    ((stageSubmoduleEquiv V D hVD).symm w : MvPolynomial (Fin n) ℝ) = w.1.val.1 := by rfl

/-- Continuous linear inclusion of `stageSubmodule V D` into `MvPolynomialLF n ℝ`. -/
def inclStageSubmoduleCLM {n : ℕ} (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ) :
    stageSubmodule V D →L[ℝ] MvPolynomialLF n ℝ :=
  (MvPolynomialLF.stageInclCLM n ℝ D).comp (stageSubmodule V D).subtypeL

@[simp, grind =]
theorem inclStageSubmoduleCLM_apply {n : ℕ} (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (w : stageSubmodule V D) :
    inclStageSubmoduleCLM V D w = MvPolynomialLF.ofMvPolynomial w.1.val.1 := by
  simp [inclStageSubmoduleCLM]

private instance instCompleteSpaceStageSubmodule {n : ℕ}
    (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ) :
    CompleteSpace (stageSubmodule V D) :=
  FiniteDimensional.completeSpace ℝ (stageSubmodule V D)

/-- Continuous linear endomorphism on `stageSubmodule V D` induced by an $A$-invariant
degree-bounded subspace `V`. -/
def restrictStageCLM {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hVD : ∀ p ∈ V, p.totalDegree ≤ D) (hAV : ∀ p ∈ V, A p ∈ V) :
    stageSubmodule V D →L[ℝ] stageSubmodule V D :=
  LinearMap.toContinuousLinearMap
    ((stageSubmoduleEquiv V D hVD).toLinearMap.comp
      ((A.restrict hAV).comp (stageSubmoduleEquiv V D hVD).symm.toLinearMap))

private def endStageAlgEquiv {n : ℕ} (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hVD : ∀ p ∈ V, p.totalDegree ≤ D) :
    Module.End ℝ V ≃ₐ[ℝ] (stageSubmodule V D →L[ℝ] stageSubmodule V D) where
  toFun T := LinearMap.toContinuousLinearMap
    ((stageSubmoduleEquiv V D hVD).toLinearMap.comp
      (T.comp (stageSubmoduleEquiv V D hVD).symm.toLinearMap))
  invFun S := (stageSubmoduleEquiv V D hVD).symm.toLinearMap.comp
    (S.toLinearMap.comp (stageSubmoduleEquiv V D hVD).toLinearMap)
  left_inv T := by ext v; simp
  right_inv S := by ext w; simp
  map_mul' T₁ T₂ := by ext w; simp
  map_add' T₁ T₂ := by ext w; simp
  commutes' r := by ext w; simp [Algebra.algebraMap_eq_smul_one]

private lemma endStageAlgEquiv_restrict {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hVD : ∀ p ∈ V, p.totalDegree ≤ D) (hAV : ∀ p ∈ V, A p ∈ V) :
    endStageAlgEquiv V D hVD (A.restrict hAV) = restrictStageCLM A V D hVD hAV := rfl

private lemma restrict_pow_coe {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    {V : Submodule ℝ (MvPolynomial (Fin n) ℝ)} (hAV : ∀ p ∈ V, A p ∈ V) (v : V) :
    ∀ k : ℕ, (((A.restrict hAV) ^ k) v : MvPolynomial (Fin n) ℝ) = (A ^ k) v.1
  | 0 => rfl
  | k + 1 => by
      rw [pow_succ', pow_succ']
      change A (((A.restrict hAV ^ k) v : V).1) = A ((A ^ k) v.1)
      rw [restrict_pow_coe A hAV v k]

private lemma incl_restrictStageCLM_pow {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hVD : ∀ p ∈ V, p.totalDegree ≤ D) (hAV : ∀ p ∈ V, A p ∈ V) (t : ℝ) (v : V) (k : ℕ) :
    inclStageSubmoduleCLM V D
        ((((k.factorial : ℝ)⁻¹) • (t • restrictStageCLM A V D hVD hAV) ^ k)
          (stageSubmoduleEquiv V D hVD v)) =
      MvPolynomialLF.ofMvPolynomial (((t ^ k / (k.factorial : ℝ)) • (A ^ k) v.1)) := by
  rw [← endStageAlgEquiv_restrict, ← map_smul, ← map_pow, smul_apply,
    map_smul, inclStageSubmoduleCLM_apply, ← MvPolynomialLF.ofMvPolynomial_smul]
  congr 1
  have happly : (endStageAlgEquiv V D hVD ((t • A.restrict hAV) ^ k)
      (stageSubmoduleEquiv V D hVD v)).1.val.1 = (((t • A.restrict hAV) ^ k) v : V).1 := by
    simp [endStageAlgEquiv]
  rw [happly, smul_pow, LinearMap.smul_apply, Submodule.coe_smul_of_tower, restrict_pow_coe,
    smul_smul, div_eq_mul_inv, mul_comm]

private lemma hasSum_exp_on_invariant_submodule {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hVD : ∀ p ∈ V, p.totalDegree ≤ D) (hAV : ∀ p ∈ V, A p ∈ V) (t : ℝ) (v : V) :
    HasSum
      (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial (((t ^ k / (k.factorial : ℝ)) • (A ^ k) v.1)))
      (inclStageSubmoduleCLM V D
        (NormedSpace.exp (t • restrictStageCLM A V D hVD hAV)
          (stageSubmoduleEquiv V D hVD v))) := by
  let B := restrictStageCLM A V D hVD hAV
  let evalV : (stageSubmodule V D →L[ℝ] stageSubmodule V D) →L[ℝ] MvPolynomialLF n ℝ :=
    (inclStageSubmoduleCLM V D).comp
      (ContinuousLinearMap.apply ℝ (stageSubmodule V D) (stageSubmoduleEquiv V D hVD v))
  have hB := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)).map evalV evalV.continuous
  simpa only [Function.comp_def, evalV, B, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, incl_restrictStageCLM_pow] using hB

end InvariantStageSubspaces

/-! ### Definition 5.1: Exponential generator set $\mathfrak{g}$ and `polyExp` -/

section GeneratorSetAndExp

/-- Pointwise summability in `MvPolynomialLF n ℝ` of the scaled exponential series
$\sum_{k=0}^\infty \frac{t^k}{k!} A^k p$ for all polynomials $p \in \mathbb{R}[x_1,\dots,x_n]$. -/
def HasPolyExpAt {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (t : ℝ) : Prop :=
  ∀ p : MvPolynomial (Fin n) ℝ,
    Summable fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial (((t ^ k / (k.factorial : ℝ)) • (A ^ k) p))

/-- Definitional expansion of `HasPolyExpAt`. -/
theorem hasPolyExpAt_def {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (t : ℝ) :
    HasPolyExpAt A t = ∀ p : MvPolynomial (Fin n) ℝ,
      Summable fun k : ℕ ↦
        MvPolynomialLF.ofMvPolynomial (((t ^ k / (k.factorial : ℝ)) • (A ^ k) p)) := by rfl

@[simp, grind =]
theorem hasPolyExpAt_iff {n : ℕ} {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} {t : ℝ} :
    HasPolyExpAt A t ↔ ∀ p : MvPolynomial (Fin n) ℝ,
      Summable fun k : ℕ ↦
        MvPolynomialLF.ofMvPolynomial (((t ^ k / (k.factorial : ℝ)) • (A ^ k) p)) := Iff.rfl

/-- The generator set $\mathfrak{g}$ of linear operators
$A : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ for which the exponential series
$e^{tA} p = \sum_{k=0}^\infty \frac{t^k}{k!} A^k p$ converges in `MvPolynomialLF n ℝ` for all
$t \in \mathbb{R}$ and all $p \in \mathbb{R}[x_1,\dots,x_n]$. -/
def polyExpGenSet (n : ℕ) : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ)) :=
  {A | ∀ t : ℝ, HasPolyExpAt A t}

/-- Definitional expansion of `polyExpGenSet`. -/
theorem polyExpGenSet_def (n : ℕ) :
    polyExpGenSet n = {A | ∀ t : ℝ, HasPolyExpAt A t} := by rfl

@[simp, grind =]
theorem mem_polyExpGenSet_iff {n : ℕ} {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ polyExpGenSet n ↔ ∀ t : ℝ, HasPolyExpAt A t := Iff.rfl

/-- `polyExpGenSet n` is closed under real scalar multiplication. -/
theorem smul_mem_polyExpGenSet {n : ℕ} {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hA : A ∈ polyExpGenSet n) (t : ℝ) :
    t • A ∈ polyExpGenSet n := fun s p ↦ by
  have hterm : (fun k : ℕ ↦
      MvPolynomialLF.ofMvPolynomial (((s ^ k / (k.factorial : ℝ)) • ((t • A) ^ k) p))) =
      fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
        ((((s * t) ^ k / (k.factorial : ℝ)) • (A ^ k) p)) := by
    funext k
    rw [smul_pow, LinearMap.smul_apply, smul_smul, mul_pow]
    ring_nf
  rw [hterm]
  exact hA (s * t) p

/-- The zero operator belongs to `polyExpGenSet n`. -/
theorem zero_mem_polyExpGenSet (n : ℕ) :
    (0 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) ∈ polyExpGenSet n := fun t p ↦ by
  refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
  rw [zero_pow (Finset.notMem_singleton.mp hk), LinearMap.zero_apply, smul_zero,
    MvPolynomialLF.ofMvPolynomial_zero]

/-- The exponential linear operator $e^A : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$
of a generator $A \in \mathfrak{g}$, defined via the `MvPolynomialLF n ℝ` topological sum
$\sum_{k=0}^\infty \frac{1}{k!} A^k p$. -/
def polyExp {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (hA : A ∈ polyExpGenSet n) :
    Module.End ℝ (MvPolynomial (Fin n) ℝ) where
  toFun p :=
    (∑' k : ℕ, MvPolynomialLF.ofMvPolynomial (((1 / (k.factorial : ℝ)) • (A ^ k) p))).toMvPolynomial
  map_add' p q := by
    have hp := (hA 1 p).hasSum
    have hq := (hA 1 q).hasSum
    simp only [one_pow] at hp hq
    have hpq : (fun k : ℕ ↦
        MvPolynomialLF.ofMvPolynomial (((1 / (k.factorial : ℝ)) • (A ^ k) (p + q)))) =
        fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial (((1 / (k.factorial : ℝ)) • (A ^ k) p)) +
          MvPolynomialLF.ofMvPolynomial (((1 / (k.factorial : ℝ)) • (A ^ k) q)) := by
      funext k
      rw [map_add, smul_add, MvPolynomialLF.ofMvPolynomial_add]
    rw [hpq, (hp.add hq).tsum_eq, MvPolynomialLF.toMvPolynomial_add]
  map_smul' c p := by
    have hp := (hA 1 p).hasSum
    simp only [one_pow] at hp
    have hcp : (fun k : ℕ ↦
        MvPolynomialLF.ofMvPolynomial (((1 / (k.factorial : ℝ)) • (A ^ k) (c • p)))) =
        fun k : ℕ ↦ c • MvPolynomialLF.ofMvPolynomial (((1 / (k.factorial : ℝ)) • (A ^ k) p)) := by
      funext k
      rw [map_smul, smul_comm, MvPolynomialLF.ofMvPolynomial_smul]
    rw [RingHom.id_apply, hcp, (hp.const_smul c).tsum_eq, MvPolynomialLF.toMvPolynomial_smul]

/-- Unconditional `HasSum` power-series representation of `polyExp A hA p` in `MvPolynomialLF n ℝ`:
$\sum_{k=0}^\infty \frac{1}{k!} A^k p = e^A p$. -/
theorem hasSum_polyExp {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (hA : A ∈ polyExpGenSet n) (p : MvPolynomial (Fin n) ℝ) :
    HasSum
      (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial (((1 / (k.factorial : ℝ)) • (A ^ k) p)))
      (MvPolynomialLF.ofMvPolynomial (polyExp A hA p)) := by
  have hp := (hA 1 p).hasSum
  simp only [one_pow] at hp
  have heq : MvPolynomialLF.ofMvPolynomial (polyExp A hA p) =
      ∑' k : ℕ, MvPolynomialLF.ofMvPolynomial (((1 / (k.factorial : ℝ)) • (A ^ k) p)) :=
    MvPolynomialLF.ofMvPolynomial_toMvPolynomial _
  rwa [heq]

/-- Sequential partial-sum convergence of $\sum_{k=0}^{N-1} \frac{1}{k!} A^k p$ to `polyExp A hA p`
in `MvPolynomialLF n ℝ`. -/
theorem tendsto_range_sum_polyExp {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (hA : A ∈ polyExpGenSet n) (p : MvPolynomial (Fin n) ℝ) :
    Tendsto
      (fun N : ℕ ↦ MvPolynomialLF.ofMvPolynomial
        (∑ k ∈ Finset.range N, (1 / (k.factorial : ℝ)) • (A ^ k) p))
      atTop (𝓝 (MvPolynomialLF.ofMvPolynomial (polyExp A hA p))) := by
  simpa only [MvPolynomialLF.ofMvPolynomial_sum] using (hasSum_polyExp A hA p).tendsto_sum_nat

/-- The one-parameter exponential group $(e^{tA})_{t \in \mathbb{R}}$ generated by
$A \in \mathfrak{g}$. -/
def polyExpSemigroup {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (hA : A ∈ polyExpGenSet n) (t : ℝ) :
    Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  polyExp (t • A) (smul_mem_polyExpGenSet hA t)

/-- Definitional expansion of `polyExpSemigroup`. -/
theorem polyExpSemigroup_def {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (hA : A ∈ polyExpGenSet n) (t : ℝ) :
    polyExpSemigroup A hA t = polyExp (t • A) (smul_mem_polyExpGenSet hA t) := by rfl

/-- Power-series `HasSum` representation of `polyExpSemigroup A hA t p` in `MvPolynomialLF n ℝ`. -/
theorem hasSum_polyExpSemigroup {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (hA : A ∈ polyExpGenSet n) (t : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    HasSum
      (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial (((t ^ k / (k.factorial : ℝ)) • (A ^ k) p)))
      (MvPolynomialLF.ofMvPolynomial (polyExpSemigroup A hA t p)) := by
  have h := hasSum_polyExp (t • A) (smul_mem_polyExpGenSet hA t) p
  have hterm : (fun k : ℕ ↦
      MvPolynomialLF.ofMvPolynomial (((1 / (k.factorial : ℝ)) • ((t • A) ^ k) p))) =
      fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial (((t ^ k / (k.factorial : ℝ)) • (A ^ k) p)) := by
    funext k
    rw [smul_pow, LinearMap.smul_apply, smul_smul, one_div, div_eq_mul_inv, mul_comm]
  rwa [hterm] at h

/-- Agreement of `polyExp A hA` on any finite-dimensional $A$-invariant subspace `V` (bounded in
degree by `D`) with the Banach algebra exponential `NormedSpace.exp` on `stageSubmodule V D`. -/
theorem polyExp_eq_normedExp_on_invariant_submodule {n : ℕ}
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (hA : A ∈ polyExpGenSet n)
    (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hVD : ∀ p ∈ V, p.totalDegree ≤ D) (hAV : ∀ p ∈ V, A p ∈ V) (v : V) :
    polyExp A hA v.1 =
      ((stageSubmoduleEquiv V D hVD).symm
        (NormedSpace.exp (restrictStageCLM A V D hVD hAV)
          (stageSubmoduleEquiv V D hVD v)) : MvPolynomial (Fin n) ℝ) := by
  have h1 := hasSum_polyExp A hA v.1
  have h2 := hasSum_exp_on_invariant_submodule A V D hVD hAV 1 v
  simp only [one_pow, one_smul] at h2
  have heq := h1.unique h2
  rw [inclStageSubmoduleCLM_apply, MvPolynomialLF.ofMvPolynomial_inj] at heq
  exact heq

/-- Every finite-dimensional $A$-invariant subspace `V` is also invariant under `polyExp A hA`. -/
theorem polyExp_mem_of_invariant_submodule {n : ℕ}
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (hA : A ∈ polyExpGenSet n)
    (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) [Module.Finite ℝ V]
    (hAV : ∀ p ∈ V, A p ∈ V) {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ V) :
    polyExp A hA p ∈ V := by
  obtain ⟨D, hVD⟩ := exists_totalDegree_le_of_module_finite V
  rw [polyExp_eq_normedExp_on_invariant_submodule A hA V D hVD hAV ⟨p, hp⟩]
  exact ((stageSubmoduleEquiv V D hVD).symm _).2

@[simp]
theorem polyExp_zero (n : ℕ) :
    polyExp (0 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (zero_mem_polyExpGenSet n) = 1 := by
  refine LinearMap.ext fun p ↦ ?_
  have h1 := hasSum_polyExp (0 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (zero_mem_polyExpGenSet n) p
  have h2 : HasSum
      (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
        (((1 / (k.factorial : ℝ)) • ((0 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) ^ k) p)))
      (MvPolynomialLF.ofMvPolynomial p) := by
    convert hasSum_single 0 (fun k hk ↦ ?_)
    · simp
    · rw [zero_pow hk, LinearMap.zero_apply, smul_zero, MvPolynomialLF.ofMvPolynomial_zero]
  exact MvPolynomialLF.ofMvPolynomial_inj.mp (h1.unique h2)

@[simp]
theorem polyExpSemigroup_zero {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (hA : A ∈ polyExpGenSet n) :
    polyExpSemigroup A hA 0 = 1 := by
  refine LinearMap.ext fun p ↦ ?_
  have h1 := hasSum_polyExpSemigroup A hA 0 p
  have h2 : HasSum
      (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
        ((((0 : ℝ) ^ k / (k.factorial : ℝ)) • (A ^ k) p)))
      (MvPolynomialLF.ofMvPolynomial p) := by
    convert hasSum_single 0 (fun k hk ↦ ?_)
    · simp
    · rw [zero_pow hk, zero_div, zero_smul, MvPolynomialLF.ofMvPolynomial_zero]
  exact MvPolynomialLF.ofMvPolynomial_inj.mp (h1.unique h2)

@[simp]
theorem polyExpSemigroup_one {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (hA : A ∈ polyExpGenSet n) :
    polyExpSemigroup A hA 1 = polyExp A hA := by
  refine LinearMap.ext fun p ↦ ?_
  have h1 := hasSum_polyExpSemigroup A hA 1 p
  simp only [one_pow] at h1
  exact MvPolynomialLF.ofMvPolynomial_inj.mp (h1.unique (hasSum_polyExp A hA p))

end GeneratorSetAndExp

/-! ### Theorem 5.2: Four-way characterization of $\mathfrak{g}$ and group laws -/

section CharacterizationAndGroupLaws

private lemma totalDegree_smul_eq_of_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (p : MvPolynomial (Fin n) ℝ) :
    (c • p).totalDegree = p.totalDegree := by
  refine le_antisymm (MvPolynomial.totalDegree_smul_le c p) ?_
  calc p.totalDegree = (c⁻¹ • (c • p)).totalDegree := by rw [inv_smul_smul₀ hc]
    _ ≤ (c • p).totalDegree := MvPolynomial.totalDegree_smul_le c⁻¹ (c • p)

private lemma bddAbove_totalDegree_of_tendsto_range_sum {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} {p : MvPolynomial (Fin n) ℝ}
    {q : MvPolynomialLF n ℝ}
    (htend : Tendsto
      (fun N : ℕ ↦ MvPolynomialLF.ofMvPolynomial
        (∑ k ∈ Finset.range N, (1 / (k.factorial : ℝ)) • (A ^ k) p))
      atTop (𝓝 q)) :
    BddAbove (Set.range fun k : ℕ ↦ ((A ^ k) p).totalDegree) := by
  rw [← MvPolynomialLF.ofMvPolynomial_toMvPolynomial q,
    MvPolynomialLF.tendsto_ofMvPolynomial_atTop_nhds_iff] at htend
  obtain ⟨D, hD⟩ := htend.1
  refine ⟨D, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  let S : ℕ → MvPolynomial (Fin n) ℝ := fun N ↦
    ∑ j ∈ Finset.range N, (1 / (j.factorial : ℝ)) • (A ^ j) p
  have hdiff : (1 / (k.factorial : ℝ)) • (A ^ k) p = S (k + 1) + (-1 : ℝ) • S k := by
    simp [S, Finset.sum_range_succ]
  have hc : (1 : ℝ) / (k.factorial : ℝ) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [← totalDegree_smul_eq_of_ne_zero hc, hdiff]
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  rw [totalDegree_smul_eq_of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0)]
  exact max_le (hD (k + 1)) (hD k)

private lemma exists_invariant_subspaces_of_bddAbove_monomial {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hmon : ∀ α : Fin n →₀ ℕ,
      BddAbove (Set.range fun k : ℕ ↦ ((A ^ k) (MvPolynomial.monomial α 1)).totalDegree)) :
    ∃ V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ),
      (∀ i : ℕ, Module.Finite ℝ (V i)) ∧
        (⋃ i : ℕ, (V i : Set (MvPolynomial (Fin n) ℝ))) = Set.univ ∧
        (∀ i : ℕ, ∀ p ∈ V i, A p ∈ V i) := by
  classical
  have hcnt : Countable (Fin n →₀ ℕ) := Finsupp.equivFunOnFinite.injective.countable
  obtain ⟨e, he⟩ := @Countable.exists_injective_nat (Fin n →₀ ℕ) hcnt
  let enum : ℕ → (Fin n →₀ ℕ) := fun m ↦ if h : ∃ α : Fin n →₀ ℕ, e α = m then h.choose else 0
  have henum : ∀ α : Fin n →₀ ℕ, enum (e α) = α := fun α ↦ by
    dsimp only [enum]
    split_ifs with hex
    · exact he hex.choose_spec
    · exact (hex ⟨α, rfl⟩).elim
  let V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ) := fun i ↦
    Submodule.span ℝ {q | ∃ j ≤ i, ∃ k : ℕ, q = (A ^ k) (MvPolynomial.monomial (enum j) 1)}
  have hinv : ∀ i : ℕ, ∀ p ∈ V i, A p ∈ V i := fun i ↦ by
    intro p hp
    change p ∈ (V i).comap A
    refine Submodule.span_le.mpr ?_ hp
    rintro _ ⟨j, hj, k, rfl⟩
    refine Submodule.subset_span ⟨j, hj, k + 1, ?_⟩
    rw [pow_succ']; rfl
  have hfin : ∀ i : ℕ, Module.Finite ℝ (V i) := fun i ↦ by
    let D : (Fin n →₀ ℕ) → ℕ := fun α ↦ (hmon α).some
    have hD : ∀ (α : Fin n →₀ ℕ) (k : ℕ),
        ((A ^ k) (MvPolynomial.monomial α 1)).totalDegree ≤ D α :=
      fun α k ↦ (hmon α).some_mem ⟨k, rfl⟩
    let M : ℕ := (Finset.range (i + 1)).sup fun j ↦ D (enum j)
    have hle : V i ≤ MvPolynomial.restrictTotalDegree (Fin n) ℝ M := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, k, rfl⟩
      change (A ^ k) (MvPolynomial.monomial (enum j) 1) ∈
        MvPolynomial.restrictTotalDegree (Fin n) ℝ M
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact (hD (enum j) k).trans
        (Finset.le_sup (f := fun m ↦ D (enum m)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    have : FiniteDimensional ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ M) :=
      Module.Finite.equiv (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ M)
    let W : Submodule ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ M) :=
      (V i).comap (MvPolynomial.restrictTotalDegree (Fin n) ℝ M).subtype
    let equivW : V i ≃ₗ[ℝ] W :=
      { toFun v := ⟨⟨v.1, hle v.2⟩, v.2⟩
        invFun w := ⟨w.1.1, w.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    exact Module.Finite.equiv equivW.symm
  have huniv : (⋃ i : ℕ, (V i : Set (MvPolynomial (Fin n) ℝ))) = Set.univ := by
    refine Set.eq_univ_of_forall fun p ↦ ?_
    let I : ℕ := p.support.sup e
    refine Set.mem_iUnion.mpr ⟨I, ?_⟩
    rw [p.as_sum]
    refine (V I).sum_mem fun α hα ↦ ?_
    have hmon_eq : MvPolynomial.monomial α (p.coeff α) =
        p.coeff α • MvPolynomial.monomial α (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon_eq]
    refine (V I).smul_mem _ (Submodule.subset_span ⟨e α, Finset.le_sup hα, 0, ?_⟩)
    rw [henum α, pow_zero]; rfl
  exact ⟨V, hfin, huniv, hinv⟩

private lemma mem_polyExpGenSet_of_invariant_subspaces {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hsub : ∃ V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ),
      (∀ i : ℕ, Module.Finite ℝ (V i)) ∧
        (⋃ i : ℕ, (V i : Set (MvPolynomial (Fin n) ℝ))) = Set.univ ∧
        (∀ i : ℕ, ∀ p ∈ V i, A p ∈ V i)) :
    A ∈ polyExpGenSet n := by
  rintro t p
  obtain ⟨V, hfin, huniv, hinv⟩ := hsub
  have hp_mem : p ∈ ⋃ i : ℕ, (V i : Set (MvPolynomial (Fin n) ℝ)) := by rw [huniv]; trivial
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp_mem
  have := hfin i
  obtain ⟨D, hVD⟩ := exists_totalDegree_le_of_module_finite (V i)
  exact (hasSum_exp_on_invariant_submodule A (V i) D hVD (hinv i) t ⟨p, hi⟩).summable

/-- Characterization of $A \in \mathfrak{g}$ by boundedness of polynomial iterate degrees
$\sup_{k \in \mathbb{N}} \deg(A^k p) < \infty$. -/
theorem mem_polyExpGenSet_iff_bddAbove_totalDegree {n : ℕ}
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    A ∈ polyExpGenSet n ↔
      ∀ p : MvPolynomial (Fin n) ℝ,
        BddAbove (Set.range fun k : ℕ ↦ ((A ^ k) p).totalDegree) :=
  ⟨fun hA p ↦ bddAbove_totalDegree_of_tendsto_range_sum (tendsto_range_sum_polyExp A hA p),
    fun hdeg ↦ mem_polyExpGenSet_of_invariant_subspaces
      (exists_invariant_subspaces_of_bddAbove_monomial fun α ↦ hdeg (MvPolynomial.monomial α 1))⟩

/-- Characterization of $A \in \mathfrak{g}$ by boundedness of monomial iterate degrees
$\sup_{k \in \mathbb{N}} \deg(A^k x^\alpha) < \infty$. -/
theorem mem_polyExpGenSet_iff_bddAbove_monomial {n : ℕ}
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    A ∈ polyExpGenSet n ↔
      ∀ α : Fin n →₀ ℕ,
        BddAbove (Set.range fun k : ℕ ↦ ((A ^ k) (MvPolynomial.monomial α 1)).totalDegree) :=
  ⟨fun hA α ↦ (mem_polyExpGenSet_iff_bddAbove_totalDegree A).mp hA (MvPolynomial.monomial α 1),
    fun hmon ↦ mem_polyExpGenSet_of_invariant_subspaces
      (exists_invariant_subspaces_of_bddAbove_monomial hmon)⟩

/-- Characterization of $A \in \mathfrak{g}$ by countable exhaustion of
$\mathbb{R}[x_1,\dots,x_n]$ by finite-dimensional $A$-invariant subspaces. -/
theorem mem_polyExpGenSet_iff_exists_invariant_subspaces {n : ℕ}
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    A ∈ polyExpGenSet n ↔
      ∃ V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ),
        (∀ i : ℕ, Module.Finite ℝ (V i)) ∧
          (⋃ i : ℕ, (V i : Set (MvPolynomial (Fin n) ℝ))) = Set.univ ∧
          (∀ i : ℕ, ∀ p ∈ V i, A p ∈ V i) :=
  ⟨fun hA ↦ exists_invariant_subspaces_of_bddAbove_monomial
      ((mem_polyExpGenSet_iff_bddAbove_monomial A).mp hA),
    mem_polyExpGenSet_of_invariant_subspaces⟩

/-- **Four-Way Characterization of Exponential Generators $\mathfrak{g}$**: for any linear operator
$A : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$, the following are equivalent:
1. $A \in \mathfrak{g}$ (`A ∈ polyExpGenSet n`),
2. $\sup_{k \in \mathbb{N}} \deg(A^k x^\alpha) < \infty$ for every multi-index $\alpha$,
3. $\sup_{k \in \mathbb{N}} \deg(A^k p) < \infty$ for every polynomial $p$,
4. $\mathbb{R}[x_1,\dots,x_n]$ is the union of countably many finite-dimensional $A$-invariant
   subspaces $(V_i)_{i \in \mathbb{N}}$. -/
theorem mem_polyExpGenSet_iff_tfae {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    List.TFAE
      [A ∈ polyExpGenSet n,
       ∀ α : Fin n →₀ ℕ,
         BddAbove (Set.range fun k : ℕ ↦ ((A ^ k) (MvPolynomial.monomial α 1)).totalDegree),
       ∀ p : MvPolynomial (Fin n) ℝ,
         BddAbove (Set.range fun k : ℕ ↦ ((A ^ k) p).totalDegree),
       ∃ V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ),
         (∀ i : ℕ, Module.Finite ℝ (V i)) ∧
           (⋃ i : ℕ, (V i : Set (MvPolynomial (Fin n) ℝ))) = Set.univ ∧
           (∀ i : ℕ, ∀ p ∈ V i, A p ∈ V i)] := by
  tfae_have 1 ↔ 2 := mem_polyExpGenSet_iff_bddAbove_monomial A
  tfae_have 1 ↔ 3 := mem_polyExpGenSet_iff_bddAbove_totalDegree A
  tfae_have 1 ↔ 4 := mem_polyExpGenSet_iff_exists_invariant_subspaces A
  tfae_finish

/-- Equivalence between `A ∈ polyExpGenSet n` (unordered `Summable` in `MvPolynomialLF n ℝ`) and
sequential convergence of ordered partial sums $\sum_{k=0}^{N-1} \frac{t^k}{k!} A^k p$ in
`MvPolynomialLF n ℝ`. -/
theorem mem_polyExpGenSet_iff_tendsto_range_sum {n : ℕ}
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    A ∈ polyExpGenSet n ↔
      ∀ (t : ℝ) (p : MvPolynomial (Fin n) ℝ),
        ∃ q : MvPolynomialLF n ℝ,
          Tendsto
            (fun N : ℕ ↦ MvPolynomialLF.ofMvPolynomial
              (∑ k ∈ Finset.range N, (t ^ k / (k.factorial : ℝ)) • (A ^ k) p))
            atTop (𝓝 q) := by
  refine ⟨fun hA t p ↦ ⟨MvPolynomialLF.ofMvPolynomial (polyExpSemigroup A hA t p), ?_⟩, fun h ↦ ?_⟩
  · simpa only [MvPolynomialLF.ofMvPolynomial_sum] using
      (hasSum_polyExpSemigroup A hA t p).tendsto_sum_nat
  · rw [mem_polyExpGenSet_iff_bddAbove_totalDegree]
    intro p
    obtain ⟨q, hq⟩ := h 1 p
    simp only [one_pow] at hq
    exact bddAbove_totalDegree_of_tendsto_range_sum hq

/-- Every polynomial $p$ lies in some finite-dimensional $A$-invariant subspace when
$A \in \mathfrak{g}$. -/
theorem exists_finite_invariant_submodule_mem {n : ℕ}
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (hA : A ∈ polyExpGenSet n)
    (p : MvPolynomial (Fin n) ℝ) :
    ∃ V : Submodule ℝ (MvPolynomial (Fin n) ℝ),
      Module.Finite ℝ V ∧ (∀ q ∈ V, A q ∈ V) ∧ p ∈ V := by
  obtain ⟨V, hfin, huniv, hinv⟩ :=
    (mem_polyExpGenSet_iff_exists_invariant_subspaces A).mp hA
  have hp : p ∈ ⋃ i : ℕ, (V i : Set (MvPolynomial (Fin n) ℝ)) := by rw [huniv]; trivial
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  exact ⟨V i, hfin i, hinv i, hi⟩

/-- Group/semigroup law $e^{(s+t)A} = e^{sA} \circ e^{tA}$ for every $A \in \mathfrak{g}$ and
$s, t \in \mathbb{R}$. -/
theorem polyExpSemigroup_add {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (hA : A ∈ polyExpGenSet n) (s t : ℝ) :
    polyExpSemigroup A hA (s + t) = polyExpSemigroup A hA s * polyExpSemigroup A hA t := by
  refine LinearMap.ext fun p ↦ ?_
  obtain ⟨V, hfin, hAV, hp⟩ := exists_finite_invariant_submodule_mem A hA p
  have := hfin
  obtain ⟨D, hVD⟩ := exists_totalDegree_le_of_module_finite V
  have hinv_smul : ∀ (r : ℝ), ∀ q ∈ V, (r • A) q ∈ V := fun r q hq ↦ V.smul_mem r (hAV q hq)
  let B := restrictStageCLM A V D hVD hAV
  have hrestrict_smul : ∀ r : ℝ,
      restrictStageCLM (r • A) V D hVD (hinv_smul r) = r • B := fun r ↦ by ext w; rfl
  have hcomm : Commute (s • B) (t • B) :=
    Commute.smul_left (Commute.smul_right (Commute.refl B) t) s
  have ht_mem : polyExpSemigroup A hA t p ∈ V :=
    polyExp_mem_of_invariant_submodule (t • A) (smul_mem_polyExpGenSet hA t) V (hinv_smul t) hp
  change polyExpSemigroup A hA (s + t) p =
    polyExpSemigroup A hA s (polyExpSemigroup A hA t p)
  rw [polyExpSemigroup_def, polyExpSemigroup_def, polyExpSemigroup_def,
    polyExp_eq_normedExp_on_invariant_submodule ((s + t) • A) _ V D hVD (hinv_smul (s + t))
      ⟨p, hp⟩,
    polyExp_eq_normedExp_on_invariant_submodule (s • A) _ V D hVD (hinv_smul s)
      ⟨polyExp (t • A) (smul_mem_polyExpGenSet hA t) p, ht_mem⟩]
  have ht_eq : (⟨polyExp (t • A) (smul_mem_polyExpGenSet hA t) p, ht_mem⟩ : V) =
      (stageSubmoduleEquiv V D hVD).symm
        (NormedSpace.exp (restrictStageCLM (t • A) V D hVD (hinv_smul t))
          (stageSubmoduleEquiv V D hVD ⟨p, hp⟩)) := by
    apply Subtype.ext
    exact polyExp_eq_normedExp_on_invariant_submodule (t • A) _ V D hVD (hinv_smul t) ⟨p, hp⟩
  have hexp_add : NormedSpace.exp (s • B + t • B) =
      NormedSpace.exp (s • B) * NormedSpace.exp (t • B) := by
    refine NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm ?_ ?_ <;>
      simp [NormedSpace.expSeries_radius_eq_top (𝕂 := ℝ)]
  rw [ht_eq, LinearEquiv.apply_symm_apply, hrestrict_smul (s + t), hrestrict_smul s,
    hrestrict_smul t, add_smul, hexp_add]
  rfl

/-- Every $e^{tA}$ ($t \in \mathbb{R}$) is invertible with inverse $e^{-tA}$. -/
theorem polyExpSemigroup_mul_neg {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (hA : A ∈ polyExpGenSet n) (t : ℝ) :
    polyExpSemigroup A hA t * polyExpSemigroup A hA (-t) = 1 := by
  rw [← polyExpSemigroup_add, add_neg_cancel, polyExpSemigroup_zero]

/-- Commutativity of $e^{sA}$ and $e^{tA}$ for all $s, t \in \mathbb{R}$. -/
theorem polyExpSemigroup_commute {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (hA : A ∈ polyExpGenSet n) (s t : ℝ) :
    Commute (polyExpSemigroup A hA s) (polyExpSemigroup A hA t) := by
  change polyExpSemigroup A hA s * polyExpSemigroup A hA t =
    polyExpSemigroup A hA t * polyExpSemigroup A hA s
  rw [← polyExpSemigroup_add, ← polyExpSemigroup_add, add_comm]

/-- `polyExp A hA` commutes with its generator `A`. -/
theorem polyExp_commute_self {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (hA : A ∈ polyExpGenSet n) :
    Commute (polyExp A hA) A := by
  refine LinearMap.ext fun p ↦ ?_
  obtain ⟨V, hfin, hAV, hp⟩ := exists_finite_invariant_submodule_mem A hA p
  have := hfin
  obtain ⟨D, hVD⟩ := exists_totalDegree_le_of_module_finite V
  have hAp : A p ∈ V := hAV p hp
  have hexp_p : polyExp A hA p ∈ V := polyExp_mem_of_invariant_submodule A hA V hAV hp
  let B := restrictStageCLM A V D hVD hAV
  have hBcomm : Commute (NormedSpace.exp B) B := (Commute.refl B).exp_left
  change polyExp A hA (A p) = A (polyExp A hA p)
  rw [polyExp_eq_normedExp_on_invariant_submodule A hA V D hVD hAV ⟨A p, hAp⟩]
  have hA_eq : stageSubmoduleEquiv V D hVD ⟨A p, hAp⟩ = B (stageSubmoduleEquiv V D hVD ⟨p, hp⟩) :=
    rfl
  have hB_comm_apply : NormedSpace.exp B (B (stageSubmoduleEquiv V D hVD ⟨p, hp⟩)) =
      B (NormedSpace.exp B (stageSubmoduleEquiv V D hVD ⟨p, hp⟩)) :=
    DFunLike.congr_fun hBcomm.eq (stageSubmoduleEquiv V D hVD ⟨p, hp⟩)
  rw [hA_eq, hB_comm_apply]
  have hexp_eq : (⟨polyExp A hA p, hexp_p⟩ : V) =
      (stageSubmoduleEquiv V D hVD).symm
        (NormedSpace.exp B (stageSubmoduleEquiv V D hVD ⟨p, hp⟩)) := by
    apply Subtype.ext
    exact polyExp_eq_normedExp_on_invariant_submodule A hA V D hVD hAV ⟨p, hp⟩
  have hB_apply : ∀ w : stageSubmodule V D,
      ((stageSubmoduleEquiv V D hVD).symm (B w) : MvPolynomial (Fin n) ℝ) =
        A ((stageSubmoduleEquiv V D hVD).symm w : MvPolynomial (Fin n) ℝ) := fun _ ↦ rfl
  rw [hB_apply, ← hexp_eq]

/-- Every degree-preserving linear operator on `MvPolynomial (Fin n) ℝ` belongs to
`polyExpGenSet n`. -/
theorem mem_polyExpGenSet_of_mapsTo_restrictTotalDegree {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d) :
    A ∈ polyExpGenSet n := by
  rw [mem_polyExpGenSet_iff_bddAbove_totalDegree]
  intro p
  refine ⟨p.totalDegree, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [← MvPolynomial.mem_restrictTotalDegree (Fin n) p.totalDegree]
  induction k with
  | zero => rw [pow_zero]; exact (MvPolynomial.mem_restrictTotalDegree (Fin n) _ p).mpr le_rfl
  | succ k ih => rw [pow_succ']; exact hdeg p.totalDegree _ ih

/-- Every constant-coefficient differential series operator
$\sum_\alpha c_\alpha \partial^\alpha$ preserves every degree filtration stage
`MvPolynomial.restrictTotalDegree (Fin n) ℝ d`. -/
theorem mapsTo_restrictTotalDegree_diffSeriesOp_C {n : ℕ} (c : (Fin n →₀ ℕ) → ℝ) :
    ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      diffSeriesOp (fun α ↦ MvPolynomial.C (c α)) p ∈
        MvPolynomial.restrictTotalDegree (Fin n) ℝ d :=
  (mapsTo_restrictTotalDegree_diffSeriesOp_iff _).mpr fun α ↦ by
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _

/-- Every constant-coefficient differential series operator
$\sum_\alpha c_\alpha \partial^\alpha$ belongs to `polyExpGenSet n`. -/
theorem diffSeriesOp_C_mem_polyExpGenSet {n : ℕ} (c : (Fin n →₀ ℕ) → ℝ) :
    diffSeriesOp (fun α ↦ MvPolynomial.C (c α)) ∈ polyExpGenSet n :=
  mem_polyExpGenSet_of_mapsTo_restrictTotalDegree (mapsTo_restrictTotalDegree_diffSeriesOp_C c)

end CharacterizationAndGroupLaws

/-! ### Proposition 5.3: Complexification and existence of complex eigenvalues -/

section ComplexEigenvalue

/-- Canonical $\mathbb{C}$-linear extension $A_{\mathbb{C}} : \mathbb{C}[x_1,\dots,x_n] \to
\mathbb{C}[x_1,\dots,x_n]$ of an $\mathbb{R}$-linear operator
$A : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$, determined on monomials by
$x^\alpha \mapsto \mathrm{map}(\mathbb{R} \hookrightarrow \mathbb{C})(A x^\alpha)$. -/
def complexifyPolyOp {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    Module.End ℂ (MvPolynomial (Fin n) ℂ) :=
  (MvPolynomial.basisMonomials (Fin n) ℂ).constr ℂ fun α ↦
    MvPolynomial.map (algebraMap ℝ ℂ) (A (MvPolynomial.monomial α 1))

/-- Definitional expansion of `complexifyPolyOp`. -/
theorem complexifyPolyOp_def {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    complexifyPolyOp A =
      (MvPolynomial.basisMonomials (Fin n) ℂ).constr ℂ fun α ↦
        MvPolynomial.map (algebraMap ℝ ℂ) (A (MvPolynomial.monomial α 1)) := by rfl

@[simp, grind =]
theorem complexifyPolyOp_monomial {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (α : Fin n →₀ ℕ) (c : ℂ) :
    complexifyPolyOp A (MvPolynomial.monomial α c) =
      c • MvPolynomial.map (algebraMap ℝ ℂ) (A (MvPolynomial.monomial α 1)) := by
  have hmon : MvPolynomial.monomial α c = c • MvPolynomial.basisMonomials (Fin n) ℂ α := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, complexifyPolyOp_def, Module.Basis.constr_basis]

@[simp, grind =]
theorem complexifyPolyOp_map_real {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (p : MvPolynomial (Fin n) ℝ) :
    complexifyPolyOp A (MvPolynomial.map (algebraMap ℝ ℂ) p) =
      MvPolynomial.map (algebraMap ℝ ℂ) (A p) := by
  refine MvPolynomial.induction_on' p (fun α r ↦ ?_) (fun f g hf hg ↦ ?_)
  · have hmon : MvPolynomial.monomial α r = r • MvPolynomial.monomial α (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hmap_smul : MvPolynomial.map (algebraMap ℝ ℂ) (r • A (MvPolynomial.monomial α 1)) =
        (algebraMap ℝ ℂ r) • MvPolynomial.map (algebraMap ℝ ℂ) (A (MvPolynomial.monomial α 1)) := by
      rw [← MvPolynomial.C_mul', map_mul, MvPolynomial.map_C, MvPolynomial.C_mul']
    rw [MvPolynomial.map_monomial, complexifyPolyOp_monomial, hmon, map_smul, hmap_smul]
  · rw [map_add, map_add, hf, hg, ← map_add (MvPolynomial.map (algebraMap ℝ ℂ)), ← map_add]

/-- **Complex Eigenvalue Existence for Exponential Generators**: every $A \in \mathfrak{g}$ has at
least one complex eigenvalue on $\mathbb{C}[x_1,\dots,x_n]$. -/
theorem exists_hasEigenvalue_complexifyPolyOp {n : ℕ}
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (hA : A ∈ polyExpGenSet n) :
    ∃ μ : ℂ, Module.End.HasEigenvalue (complexifyPolyOp A) μ := by
  obtain ⟨V, hfin, hAV, h1⟩ := exists_finite_invariant_submodule_mem A hA 1
  have := hfin
  let W : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
    Submodule.span ℂ (MvPolynomial.map (algebraMap ℝ ℂ) '' (V : Set (MvPolynomial (Fin n) ℝ)))
  have hWinv : ∀ q ∈ W, complexifyPolyOp A q ∈ W := by
    intro q hq
    change q ∈ W.comap (complexifyPolyOp A)
    refine Submodule.span_le.mpr ?_ hq
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, complexifyPolyOp_map_real]
    exact Submodule.subset_span ⟨A p, hAV p hp, rfl⟩
  have hWnontriv : Nontrivial W := by
    have h1W : (1 : MvPolynomial (Fin n) ℂ) ∈ W :=
      Submodule.subset_span ⟨1, h1, map_one (MvPolynomial.map (algebraMap ℝ ℂ))⟩
    refine ⟨⟨0, ⟨1, h1W⟩, fun h01 ↦ one_ne_zero (congrArg Subtype.val h01).symm⟩⟩
  have hWfin : FiniteDimensional ℂ W := by
    classical
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℝ) (M := V)
    let sC : Finset (MvPolynomial (Fin n) ℂ) :=
      s.image fun v : V ↦ MvPolynomial.map (algebraMap ℝ ℂ) v.1
    let mapLin : V →ₗ[ℝ] MvPolynomial (Fin n) ℂ :=
      { toFun v := MvPolynomial.map (algebraMap ℝ ℂ) v.1
        map_add' x y := map_add (MvPolynomial.map (algebraMap ℝ ℂ)) x.1 y.1
        map_smul' r x := by
          simp only [RingHom.id_apply, Submodule.coe_smul_of_tower]
          rw [← MvPolynomial.C_mul', map_mul, MvPolynomial.map_C, MvPolynomial.C_mul',
            algebraMap_smul] }
    let U : Submodule ℝ V :=
      ((Submodule.span ℂ (sC : Set (MvPolynomial (Fin n) ℂ))).restrictScalars ℝ).comap mapLin
    have hU_top : Submodule.span ℝ (s : Set V) ≤ U := Submodule.span_le.mpr fun v hv ↦
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
    have hW_eq : W = Submodule.span ℂ (sC : Set (MvPolynomial (Fin n) ℂ)) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨p, hp, rfl⟩
        have hpU : (⟨p, hp⟩ : V) ∈ U := hU_top (by rw [hs]; trivial)
        exact hpU
      · rintro _ hq
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
        exact ⟨v.1, v.2, rfl⟩
    rw [hW_eq]
    exact Module.Finite.span_of_finite ℂ sC.finite_toSet
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((complexifyPolyOp A).restrict hWinv)
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hw
  refine ⟨μ, Module.End.hasEigenvalue_of_hasEigenvector (x := w.1) ?_⟩
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  exact ⟨by simpa using congrArg Subtype.val hw.1, fun h0 ↦ hw.2 (Subtype.ext h0)⟩

end ComplexEigenvalue

/-! ### Corollary 5.4: Euler limit, global resolvent counterexample, and subspace repair -/

section EulerAndResolventLimits

/-- **Euler Limit Formula for `polyExp`**: for every $A \in \mathfrak{g}$ and every polynomial
$p \in \mathbb{R}[x_1,\dots,x_n]$, $(1 + k^{-1} A)^k p \to e^A p$ in `MvPolynomialLF n ℝ` as
$k \to \infty$. -/
theorem tendsto_euler_polyExp {n : ℕ} (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (hA : A ∈ polyExpGenSet n) (p : MvPolynomial (Fin n) ℝ) :
    Tendsto
      (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial (((1 + (k : ℝ)⁻¹ • A) ^ k) p))
      atTop (𝓝 (MvPolynomialLF.ofMvPolynomial (polyExp A hA p))) := by
  obtain ⟨V, hfin, hAV, hp⟩ := exists_finite_invariant_submodule_mem A hA p
  have := hfin
  obtain ⟨D, hVD⟩ := exists_totalDegree_le_of_module_finite V
  let B := restrictStageCLM A V D hVD hAV
  let evalV : (stageSubmodule V D →L[ℝ] stageSubmodule V D) →L[ℝ] MvPolynomialLF n ℝ :=
    (inclStageSubmoduleCLM V D).comp
      (ContinuousLinearMap.apply ℝ (stageSubmodule V D) (stageSubmoduleEquiv V D hVD ⟨p, hp⟩))
  have heuler := (evalV.continuous.tendsto (NormedSpace.exp B)).comp (tendsto_euler_clm B)
  have hlim : evalV (NormedSpace.exp B) = MvPolynomialLF.ofMvPolynomial (polyExp A hA p) := by
    simp only [evalV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      inclStageSubmoduleCLM_apply]
    rw [polyExp_eq_normedExp_on_invariant_submodule A hA V D hVD hAV ⟨p, hp⟩,
      stageSubmoduleEquiv_symm_coe]
  have hseq : (evalV ∘ fun k : ℕ ↦ (1 + (k : ℝ)⁻¹ • B) ^ k) =
      fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial (((1 + (k : ℝ)⁻¹ • A) ^ k) p) := by
    funext k
    simp only [Function.comp_apply, evalV, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, inclStageSubmoduleCLM_apply]
    congr 1
    have hinv_k : ∀ q ∈ V, ((1 + (k : ℝ)⁻¹ • A) : Module.End ℝ _) q ∈ V :=
      fun q hq ↦ V.add_mem hq (V.smul_mem _ (hAV q hq))
    have hB_eq : (1 + (k : ℝ)⁻¹ • B) =
        endStageAlgEquiv V D hVD (1 + (k : ℝ)⁻¹ • A.restrict hAV) := by
      rw [map_add, map_one, map_smul, endStageAlgEquiv_restrict]
    have hrestr_eq : (1 + (k : ℝ)⁻¹ • A.restrict hAV) = (1 + (k : ℝ)⁻¹ • A).restrict hinv_k := by
      ext v; rfl
    rw [hB_eq, ← map_pow]
    have happly : ((endStageAlgEquiv V D hVD ((1 + (k : ℝ)⁻¹ • A.restrict hAV) ^ k))
        (stageSubmoduleEquiv V D hVD ⟨p, hp⟩)).1.val.1 =
        ((((1 + (k : ℝ)⁻¹ • A.restrict hAV) ^ k) ⟨p, hp⟩ : V) : MvPolynomial (Fin n) ℝ) := by
      simp [endStageAlgEquiv]
    rw [happly, hrestr_eq, restrict_pow_coe]
  rwa [hlim, hseq] at heuler

/-- The Euler first-coordinate dilation operator $x_0 \partial_0$ on
`MvPolynomial (Fin n) ℝ` for $n \ge 1$. -/
def eulerVarOp (n : ℕ) (hn : 0 < n) : Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  diffSeriesOp (Pi.single (Finsupp.single ⟨0, hn⟩ 1) (MvPolynomial.X ⟨0, hn⟩))

/-- Definitional expansion of `eulerVarOp`. -/
theorem eulerVarOp_def (n : ℕ) (hn : 0 < n) :
    eulerVarOp n hn =
      diffSeriesOp (Pi.single (Finsupp.single ⟨0, hn⟩ 1) (MvPolynomial.X ⟨0, hn⟩)) := by rfl

@[simp, grind =]
theorem eulerVarOp_apply {n : ℕ} (hn : 0 < n) (f : MvPolynomial (Fin n) ℝ) :
    eulerVarOp n hn f = MvPolynomial.X ⟨0, hn⟩ * MvPolynomial.pderiv ⟨0, hn⟩ f := by
  rw [eulerVarOp_def, diffSeriesOp_single_apply, MvPolynomial.multiPDeriv_single_one]

/-- Action of `eulerVarOp n hn` on monomials:
$(x_0 \partial_0)(c x^\alpha) = \alpha_0 c x^\alpha$. -/
@[grind =]
theorem eulerVarOp_monomial {n : ℕ} (hn : 0 < n) (α : Fin n →₀ ℕ) (c : ℝ) :
    eulerVarOp n hn (MvPolynomial.monomial α c) =
      (α ⟨0, hn⟩ : ℝ) • MvPolynomial.monomial α c := by
  let i₀ : Fin n := ⟨0, hn⟩
  rw [eulerVarOp_apply, MvPolynomial.pderiv_monomial]
  by_cases hα : α i₀ = 0
  · simp [i₀, hα]
  · have hle : Finsupp.single i₀ 1 ≤ α := by
      rw [Finsupp.single_le_iff]; omega
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]

/-- `eulerVarOp n hn` belongs to the exponential generator set `polyExpGenSet n`. -/
theorem eulerVarOp_mem_polyExpGenSet (n : ℕ) (hn : 0 < n) :
    eulerVarOp n hn ∈ polyExpGenSet n := by
  refine mem_polyExpGenSet_of_mapsTo_restrictTotalDegree ?_
  rw [eulerVarOp_def, mapsTo_restrictTotalDegree_diffSeriesOp_iff]
  intro α
  by_cases hα : α = Finsupp.single ⟨0, hn⟩ 1
  · subst hα
    rw [Pi.single_eq_same, MvPolynomial.totalDegree_X, Finsupp.sum_single_index rfl]
  · rw [Pi.single_eq_of_ne hα, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

/-- **Counterexample to Global Resolvent Invertibility**: for $n \ge 1$ and every positive integer
$k \ge 1$, the operator $\mathbf{1} - k^{-1} (x_0 \partial_0)$ annihilates the nonzero monomial
$x_0^k$ and is therefore not injective on `MvPolynomial (Fin n) ℝ`. -/
theorem not_injective_one_sub_inv_smul_eulerVarOp {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) :
    ¬ Function.Injective
      ((1 - (k : ℝ)⁻¹ • eulerVarOp n hn : Module.End ℝ (MvPolynomial (Fin n) ℝ))) := by
  intro hinj
  let p : MvPolynomial (Fin n) ℝ := MvPolynomial.monomial (Finsupp.single ⟨0, hn⟩ k) 1
  have hp_ne : p ≠ 0 := by simp [p]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  have hkill : (1 - (k : ℝ)⁻¹ • eulerVarOp n hn) p = 0 := by
    change p - (k : ℝ)⁻¹ • eulerVarOp n hn p = 0
    simp only [p, eulerVarOp_monomial, Finsupp.single_eq_same, smul_smul, inv_mul_cancel₀ hk_ne,
      one_smul, sub_self]
  exact hp_ne (hinj (hkill.trans (map_zero _).symm))

/-- For $n \ge 1$ and every integer $k \ge 1$, $\mathbf{1} - k^{-1} (x_0 \partial_0)$ is not
invertible (`¬ IsUnit`) in `Module.End ℝ (MvPolynomial (Fin n) ℝ)`. -/
theorem not_isUnit_one_sub_inv_smul_eulerVarOp {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsUnit (1 - (k : ℝ)⁻¹ • eulerVarOp n hn) := by
  rintro ⟨u, hu⟩
  refine not_injective_one_sub_inv_smul_eulerVarOp hn hk ?_
  rw [← hu]
  intro p q hpq
  have hmul := congrArg
    (fun r ↦ ((u⁻¹ : (Module.End ℝ (MvPolynomial (Fin n) ℝ))ˣ) :
      Module.End ℝ (MvPolynomial (Fin n) ℝ)) r) hpq
  change ((u⁻¹ * u : (Module.End ℝ (MvPolynomial (Fin n) ℝ))ˣ) :
      Module.End ℝ (MvPolynomial (Fin n) ℝ)) p =
    ((u⁻¹ * u : (Module.End ℝ (MvPolynomial (Fin n) ℝ))ˣ) :
      Module.End ℝ (MvPolynomial (Fin n) ℝ)) q at hmul
  rw [inv_mul_cancel, Units.val_one] at hmul
  exact hmul

/-- **Repaired Finite-Dimensional Subspace Resolvent Limit**: for any $A \in \mathfrak{g}$ and any
finite-dimensional $A$-invariant subspace $V \le \mathbb{R}[x_1,\dots,x_n]$, there exists
$K_0 \ge 1$ such that $\mathbf{1}_V - k^{-1} A|_V$ is invertible (`IsUnit` in `Module.End ℝ V`) for
all $k \ge K_0$, and $((\mathbf{1}_V - k^{-1} A|_V)^{-1})^k v \to e^A v$ in `MvPolynomialLF n ℝ`
for every $v \in V$. -/
theorem exists_isUnit_and_tendsto_resolvent_on_invariant_submodule {n : ℕ}
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (hA : A ∈ polyExpGenSet n)
    (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) [Module.Finite ℝ V]
    (hAV : ∀ p ∈ V, A p ∈ V) :
    (∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k ≥ K₀, IsUnit (1 - (k : ℝ)⁻¹ • A.restrict hAV)) ∧
      ∀ v : V, Tendsto
        (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
          ((((Ring.inverse (1 - (k : ℝ)⁻¹ • A.restrict hAV)) ^ k) v : V) :
            MvPolynomial (Fin n) ℝ))
        atTop (𝓝 (MvPolynomialLF.ofMvPolynomial (polyExp A hA v.1))) := by
  obtain ⟨D, hVD⟩ := exists_totalDegree_le_of_module_finite V
  let Φ := endStageAlgEquiv V D hVD
  let B := restrictStageCLM A V D hVD hAV
  obtain ⟨⟨K₀, hK₀, hunitB⟩, htendB⟩ := exists_isUnit_and_tendsto_resolvent_clm B
  have h1sub : ∀ k : ℕ, Φ (1 - (k : ℝ)⁻¹ • A.restrict hAV) = 1 - (k : ℝ)⁻¹ • B := fun k ↦ by
    rw [map_sub, map_one, map_smul, endStageAlgEquiv_restrict]
  have hunitV : ∀ k ≥ K₀, IsUnit (1 - (k : ℝ)⁻¹ • A.restrict hAV) := fun k hk ↦ by
    have hu : IsUnit (Φ (1 - (k : ℝ)⁻¹ • A.restrict hAV)) := by rw [h1sub]; exact hunitB k hk
    have hu' : IsUnit (Φ.symm (Φ (1 - (k : ℝ)⁻¹ • A.restrict hAV))) := hu.map Φ.symm.toRingHom
    rwa [AlgEquiv.symm_apply_apply] at hu'
  refine ⟨⟨K₀, hK₀, hunitV⟩, fun v ↦ ?_⟩
  let evalV : (stageSubmodule V D →L[ℝ] stageSubmodule V D) →L[ℝ] MvPolynomialLF n ℝ :=
    (inclStageSubmoduleCLM V D).comp
      (ContinuousLinearMap.apply ℝ (stageSubmodule V D) (stageSubmoduleEquiv V D hVD v))
  have hlim : evalV (NormedSpace.exp B) = MvPolynomialLF.ofMvPolynomial (polyExp A hA v.1) := by
    simp only [evalV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      inclStageSubmoduleCLM_apply]
    rw [polyExp_eq_normedExp_on_invariant_submodule A hA V D hVD hAV v,
      stageSubmoduleEquiv_symm_coe]
  have hpush := (evalV.continuous.tendsto (NormedSpace.exp B)).comp htendB
  rw [hlim] at hpush
  refine hpush.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop K₀] with k hk
  simp only [Function.comp_apply, evalV, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, inclStageSubmoduleCLM_apply]
  congr 1
  have hinv_map : Φ (Ring.inverse (1 - (k : ℝ)⁻¹ • A.restrict hAV)) =
      Ring.inverse (1 - (k : ℝ)⁻¹ • B) := by
    rcases hunitV k hk with ⟨u, hu⟩
    rw [← hu, Ring.inverse_unit]
    let u' : (stageSubmodule V D →L[ℝ] stageSubmodule V D)ˣ := Units.map Φ.toRingHom.toMonoidHom u
    have hu'_coe : (u' : stageSubmodule V D →L[ℝ] stageSubmodule V D) = 1 - (k : ℝ)⁻¹ • B := by
      change Φ u = _; rw [hu, h1sub]
    rw [← hu'_coe, Ring.inverse_unit]
    rfl
  rw [← hinv_map, ← map_pow]
  simp [Φ, endStageAlgEquiv]

/-- **Standing-hypothesis non-vacuity witness**: on `MvPolynomial (Fin 1) ℝ`, the Euler dilation
operator `eulerVarOp 1 zero_lt_one` is a nonzero generator in `polyExpGenSet 1`, the quadratic
total-degree stage `MvPolynomial.restrictTotalDegree (Fin 1) ℝ 2` is a nontrivial
finite-dimensional invariant subspace for `eulerVarOp 1 zero_lt_one`, and
$\mathbf{1} - k^{-1} (x_0 \partial_0)$ fails to be invertible on `MvPolynomial (Fin 1) ℝ` for every
integer $k \ge 1$. -/
theorem exists_nondegenerate_polyExpGenSet_witness :
    eulerVarOp 1 zero_lt_one ≠ 0 ∧
      eulerVarOp 1 zero_lt_one ∈ polyExpGenSet 1 ∧
      Module.Finite ℝ
        (MvPolynomial.restrictTotalDegree (Fin 1) ℝ 2 : Submodule ℝ (MvPolynomial (Fin 1) ℝ)) ∧
      Nontrivial
        (MvPolynomial.restrictTotalDegree (Fin 1) ℝ 2 : Submodule ℝ (MvPolynomial (Fin 1) ℝ)) ∧
      (∀ p ∈ (MvPolynomial.restrictTotalDegree (Fin 1) ℝ 2 :
          Submodule ℝ (MvPolynomial (Fin 1) ℝ)),
        eulerVarOp 1 zero_lt_one p ∈
          (MvPolynomial.restrictTotalDegree (Fin 1) ℝ 2 :
            Submodule ℝ (MvPolynomial (Fin 1) ℝ))) ∧
      ∀ k : ℕ, 1 ≤ k → ¬ IsUnit (1 - (k : ℝ)⁻¹ • eulerVarOp 1 zero_lt_one) := by
  have hne : eulerVarOp 1 zero_lt_one ≠ 0 := by
    intro h0
    let m : MvPolynomial (Fin 1) ℝ := MvPolynomial.monomial (Finsupp.single ⟨0, zero_lt_one⟩ 1) 1
    have hm : eulerVarOp 1 zero_lt_one m = m := by
      simp only [m, eulerVarOp_monomial, Finsupp.single_eq_same, Nat.cast_one, one_smul]
    have hm0 : eulerVarOp 1 zero_lt_one m = 0 := by
      rw [h0, LinearMap.zero_apply]
    have hm_ne : m ≠ 0 := by
      simp [m]
    exact hm_ne (hm.symm.trans hm0)
  have hfin : Module.Finite ℝ
      (MvPolynomial.restrictTotalDegree (Fin 1) ℝ 2 : Submodule ℝ (MvPolynomial (Fin 1) ℝ)) :=
    Module.Finite.equiv (MvPolynomialLF.Stage.equivRestrictTotalDegree 1 ℝ 2)
  have hnontriv : Nontrivial
      (MvPolynomial.restrictTotalDegree (Fin 1) ℝ 2 : Submodule ℝ (MvPolynomial (Fin 1) ℝ)) := by
    have h1 : (1 : MvPolynomial (Fin 1) ℝ) ∈
        (MvPolynomial.restrictTotalDegree (Fin 1) ℝ 2 : Submodule ℝ (MvPolynomial (Fin 1) ℝ)) :=
      (MvPolynomial.mem_restrictTotalDegree (Fin 1) 2 (1 : MvPolynomial (Fin 1) ℝ)).mpr (by simp)
    exact ⟨⟨0, ⟨1, h1⟩, fun h01 ↦ one_ne_zero (congrArg Subtype.val h01).symm⟩⟩
  have hinv : ∀ p ∈ (MvPolynomial.restrictTotalDegree (Fin 1) ℝ 2 :
      Submodule ℝ (MvPolynomial (Fin 1) ℝ)),
      eulerVarOp 1 zero_lt_one p ∈
        (MvPolynomial.restrictTotalDegree (Fin 1) ℝ 2 :
          Submodule ℝ (MvPolynomial (Fin 1) ℝ)) := by
    have hmaps : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℝ d,
        eulerVarOp 1 zero_lt_one p ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℝ d := by
      rw [eulerVarOp_def, mapsTo_restrictTotalDegree_diffSeriesOp_iff]
      intro α
      by_cases hα : α = Finsupp.single ⟨0, zero_lt_one⟩ 1
      · subst hα
        rw [Pi.single_eq_same, MvPolynomial.totalDegree_X, Finsupp.sum_single_index rfl]
      · rw [Pi.single_eq_of_ne hα, MvPolynomial.totalDegree_zero]
        exact Nat.zero_le _
    exact hmaps 2
  exact ⟨hne, eulerVarOp_mem_polyExpGenSet 1 zero_lt_one, hfin, hnontriv, hinv,
    fun _ hk ↦ not_isUnit_one_sub_inv_smul_eulerVarOp zero_lt_one hk⟩

end EulerAndResolventLimits

end Papers.arxiv_2602_00967
