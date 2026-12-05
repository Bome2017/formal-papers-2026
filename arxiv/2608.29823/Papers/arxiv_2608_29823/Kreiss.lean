/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen-Cung, Binh T. Nguyen,
   "Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices", arXiv:2608.29823 (v1),
   https://arxiv.org/abs/2608.29823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29823.HankelEffective
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices

Formalizes Section 4 and the basic Kreiss bounds from Section 2 of
`arXiv:2608.29823v1` (*Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices*):

- Elementary Kreiss bounds $\mathcal{K}(A) \ge 1$ (`discreteKreiss_ge_one`),
  $\mathcal{K}(A) \le \mathcal{M}(A)$ (`discreteKreiss_le_maxPowerGrowth`), asymptotic resolvent
  limit $\lim_{r \to \infty}(r-1)\|(rI - A)^{-1}\|_2 = 1$ (`tendsto_sub_one_mul_resolvent_atTop`),
  and unboundedness of $\mathcal{K}(A)$ on $\overline{\mathbb{D}}$ via a $2 \times 2$ Jordan
  block (`exists_spectrum_subset_closedBall_discreteKreiss_eq_top`).
- Classical time-index Kreiss estimate:
  $\|A^k\|_2 \le (k+1)(1 + 1/k)^k \mathcal{K}(A) < e(k+1)\mathcal{K}(A)$ (`time_index_bound`,
  `time_index_bound_of_lt_top`).
- Orbit-wise local cyclic bound:
  $|\langle u, J A^k u \rangle| \le \min\{d_u(A), 2q+1, 2(n-q)+1\}(1 + 1/k)^k \mathcal{K}(A)$
  (`local_cyclic_pointwise_bound`).
- Main inertia-sensitive Kreiss estimates:
  $\|A^k\|_2 \le \nu_J(A)(1 + 1/k)^k \mathcal{K}(A)$ (`kreiss_pointwise_bound`) and
  $\mathcal{M}(A) \le e \nu_J(A) \mathcal{K}(A)$ (`kreiss_uniform_bound`).
- Combined time-inertia bound:
  $\|A^k\|_2 \le e \min\{k+1, \nu_J(A)\} \mathcal{K}(A)$ (`time_inertia_pointwise_bound`,
  `time_inertia_uniform_bound`).
- Comparison with ambient dimension, one-sided inertia bounds, definite endpoints
  $q \in \{0, n\}$ where $\mathcal{M}(A) = \mathcal{K}(A) = 1$, and block-diagonal specialization
  $J = I_p \oplus (-I_q)$ (, `kreiss_one_sided_neg_bound`,
  `kreiss_one_sided_pos_bound`, `definite_endpoint_eq_one`, `kreiss_block_diag_symm_bound`).
- Non-vacuity witness (`kreiss_bounds_nonvacuity_witness`).

## Main declarations

- `Papers.arxiv_2608_29823.discreteKreiss_ge_one`
- `Papers.arxiv_2608_29823.discreteKreiss_le_maxPowerGrowth`
- `Papers.arxiv_2608_29823.tendsto_sub_one_mul_resolvent_atTop`
- `Papers.arxiv_2608_29823.exists_spectrum_subset_closedBall_discreteKreiss_eq_top`
- `Papers.arxiv_2608_29823.time_index_bound`
- `Papers.arxiv_2608_29823.local_cyclic_pointwise_bound`
- `Papers.arxiv_2608_29823.kreiss_pointwise_bound`
- `Papers.arxiv_2608_29823.kreiss_uniform_bound`
- `Papers.arxiv_2608_29823.time_inertia_pointwise_bound`
- `Papers.arxiv_2608_29823.definite_endpoint_eq_one`
- `Papers.arxiv_2608_29823.kreiss_block_diag_symm_bound`
- `Papers.arxiv_2608_29823.kreiss_bounds_nonvacuity_witness`

## Source correspondence

- `main.tex` (`arXiv:2608.29823v1`):
  - Section  (lines 203–207): `discreteKreiss_ge_one`,
    `discreteKreiss_le_maxPowerGrowth`, `tendsto_sub_one_mul_resolvent_atTop`,
    `exists_spectrum_subset_closedBall_discreteKreiss_eq_top`.
  - : `time_index_bound`, `time_index_bound_of_lt_top`.
  -  (`\eqref{eq:pointwise-main}`, `\eqref{eq:uniform-main}`):
    `kreiss_pointwise_bound`, `kreiss_uniform_bound`.
  - : `local_cyclic_pointwise_bound`.
  - : `time_inertia_pointwise_bound`, `time_inertia_uniform_bound`.
  - : `kreiss_one_sided_neg_bound`, `kreiss_one_sided_pos_bound`,
    `definite_endpoint_eq_one`, `kreiss_block_diag_symm_bound`.

## Formalization Notes

None.
-/

public section

open Complex Filter Matrix Metric Real
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2608_29823

section MatrixKreiss

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Part 1: Resolvent Expansion, Spectral Radius Growth, and Elementary Kreiss Bounds -/

/-- If $\sigma(A) \subseteq \overline{\mathbb{D}}$ and $|z| > 1$, then $zI - A$ is invertible. -/
theorem isUnit_smul_one_sub_of_spectrum_subset_closedBall {A : Matrix ι ι ℂ}
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) {z : ℂ} (hz : 1 < ‖z‖) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
  have hnotmem : z ∉ spectrum ℂ A := fun hmem ↦ not_lt.mpr (hspec z hmem) hz
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hnotmem
  exact hnotmem

/-- If $\sigma(A) \subseteq \overline{\mathbb{D}}$, then the spectral radius satisfies
$\rho(A) \le 1$. -/
theorem spectralRadius_le_one_of_spectrum_subset_closedBall {A : Matrix ι ι ℂ}
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) :
    spectralRadius ℂ A ≤ 1 := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz ↦ ?_
  exact ENNReal.coe_le_one_iff.mpr (by exact_mod_cast hspec z hz)

/-- Gelfand power-growth bound: if $\rho(A) < s$ with $s > 0$, there exists $C_s > 0$ such that
$\|A^m\|_2 \le C_s s^m$ for all $m \ge 0$. -/
theorem exists_pow_norm_le_of_spectralRadius_lt (A : Matrix ι ι ℂ) {s : ℝ}
    (hs0 : 0 < s) (hs : spectralRadius ℂ A < ENNReal.ofReal s) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ‖A ^ m‖ ≤ C * s ^ m := by
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨1, zero_lt_one, fun m ↦ ?_⟩
    have h0 : A ^ m = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    positivity
  · have htend := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius A
    have hev : ∀ᶠ m : ℕ in atTop,
        (‖A ^ m‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ)) < ENNReal.ofReal s ∧ 1 ≤ m :=
      (htend.eventually (gt_mem_nhds hs)).and (eventually_ge_atTop 1)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    have htail : ∀ m : ℕ, M ≤ m → ‖A ^ m‖ ≤ s ^ m := by
      intro m hm
      obtain ⟨hlt, hm1⟩ := hM m hm
      have hreal : ((‖A ^ m‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ))).toReal ≤ s := by
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
        rwa [ENNReal.toReal_ofReal hs0.le] at hle
      rw [← ENNReal.toReal_rpow, ENNReal.coe_toReal, coe_nnNorm] at hreal
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm1)
      have hrpow :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hreal (Nat.cast_nonneg m)
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hm_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hrpow
      exact hrpow
    let C : ℝ := 1 + ∑ m ∈ Finset.range M, ‖A ^ m‖ / s ^ m
    have hC0 : 0 < C := by
      have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range M, ‖A ^ m‖ / s ^ m :=
        Finset.sum_nonneg fun m _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hs0.le _)
      linarith
    refine ⟨C, hC0, fun m ↦ ?_⟩
    by_cases hm : M ≤ m
    · have h1 : 1 ≤ C := by
        have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range M, ‖A ^ m‖ / s ^ m :=
          Finset.sum_nonneg fun m _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hs0.le _)
        linarith
      calc ‖A ^ m‖ ≤ 1 * s ^ m := by simpa using htail m hm
        _ ≤ C * s ^ m := mul_le_mul_of_nonneg_right h1 (pow_nonneg hs0.le _)
    · push Not at hm
      have hmem : m ∈ Finset.range M := Finset.mem_range.mpr hm
      have hle_sum : ‖A ^ m‖ / s ^ m ≤ ∑ k ∈ Finset.range M, ‖A ^ k‖ / s ^ k :=
        Finset.single_le_sum (f := fun k : ℕ ↦ ‖A ^ k‖ / s ^ k)
          (fun k _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hs0.le _)) hmem
      have hle_C : ‖A ^ m‖ / s ^ m ≤ C := by linarith
      exact (div_le_iff₀ (pow_pos hs0 _)).mp hle_C

/-- Convergent resolvent Neumann series $(zI - A)^{-1} = \sum_{m \ge 0} z^{-(m+1)} A^m$ for
$|z| > 1$ when $\sigma(A) \subseteq \overline{\mathbb{D}}$. -/
theorem hasSum_inv_smul_one_sub_of_one_lt_norm {A : Matrix ι ι ℂ}
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) {z : ℂ} (hz : 1 < ‖z‖) :
    Summable (fun m : ℕ ↦ ‖z ^ (-(m + 1 : ℤ)) • A ^ m‖) ∧
      (z • (1 : Matrix ι ι ℂ) - A)⁻¹ = ∑' m : ℕ, z ^ (-(m + 1 : ℤ)) • A ^ m := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hrho : spectralRadius ℂ A ≤ 1 := spectralRadius_le_one_of_spectrum_subset_closedBall hspec
  let s : ℝ := (1 + ‖z‖) / 2
  have hs1 : 1 < s := by dsimp [s]; linarith
  have hsz : s < ‖z‖ := by dsimp [s]; linarith
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hrho_lt : spectralRadius ℂ A < ENNReal.ofReal s :=
    hrho.trans_lt (by simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hs1)
  obtain ⟨C, hC0, hC⟩ := exists_pow_norm_le_of_spectralRadius_lt A hs0 hrho_lt
  have hratio_nonneg : 0 ≤ s / ‖z‖ := div_nonneg hs0.le (norm_nonneg z)
  have hratio_lt : s / ‖z‖ < 1 := (div_lt_one (zero_lt_one.trans hz)).mpr hsz
  have hterm_le : ∀ m : ℕ, ‖z ^ (-(m + 1 : ℤ)) • A ^ m‖ ≤ (C * ‖z‖⁻¹) * (s / ‖z‖) ^ m := by
    intro m
    rw [norm_smul, norm_zpow, _root_.zpow_neg, ← Nat.cast_succ, zpow_natCast, pow_succ', mul_inv,
      div_pow]
    have h1 : ‖A ^ m‖ ≤ C * s ^ m := hC m
    calc ‖z‖⁻¹ * (‖z‖ ^ m)⁻¹ * ‖A ^ m‖
      _ ≤ ‖z‖⁻¹ * (‖z‖ ^ m)⁻¹ * (C * s ^ m) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * ‖z‖⁻¹ * (s ^ m / ‖z‖ ^ m) := by ring
  have hsumm_norm : Summable (fun m : ℕ ↦ ‖z ^ (-(m + 1 : ℤ)) • A ^ m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      ((summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left (C * ‖z‖⁻¹))
  have hsumm : Summable (fun m : ℕ ↦ z ^ (-(m + 1 : ℤ)) • A ^ m) := hsumm_norm.of_norm
  have htele : ∀ N : ℕ,
      (z • (1 : Matrix ι ι ℂ) - A) * ∑ m ∈ Finset.range N, z ^ (-(m + 1 : ℤ)) • A ^ m =
        1 - z ^ (-(N : ℤ)) • A ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Matrix.mul_add, ih]
      have hterm : (z • (1 : Matrix ι ι ℂ) - A) * (z ^ (-(N + 1 : ℤ)) • A ^ N) =
          z ^ (-(N : ℤ)) • A ^ N - z ^ (-(N + 1 : ℤ)) • A ^ (N + 1) := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_succ']
        have hpow_eq : z * z ^ (-(N + 1 : ℤ)) = z ^ (-(N : ℤ)) := by
          rw [_root_.zpow_neg, _root_.zpow_neg, ← Nat.cast_succ, zpow_natCast, zpow_natCast,
            pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
        rw [hpow_eq, Matrix.mul_smul]
      rw [hterm]
      abel
  have hlim_lhs : Tendsto (fun N : ℕ ↦
      (z • (1 : Matrix ι ι ℂ) - A) * ∑ m ∈ Finset.range N, z ^ (-(m + 1 : ℤ)) • A ^ m) atTop
      (𝓝 ((z • (1 : Matrix ι ι ℂ) - A) * ∑' m : ℕ, z ^ (-(m + 1 : ℤ)) • A ^ m)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp hsumm.hasSum.tendsto_sum_nat
  have hlim_rem : Tendsto (fun N : ℕ ↦ z ^ (-(N : ℤ)) • A ^ N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt).const_mul C)
    rw [norm_smul, norm_zpow, _root_.zpow_neg, zpow_natCast, div_pow]
    calc (‖z‖ ^ N)⁻¹ * ‖A ^ N‖
      _ ≤ (‖z‖ ^ N)⁻¹ * (C * s ^ N) := mul_le_mul_of_nonneg_left (hC N) (by positivity)
      _ = C * (s ^ N / ‖z‖ ^ N) := by ring
  have hlim_rhs : Tendsto (fun N : ℕ ↦ (1 : Matrix ι ι ℂ) - z ^ (-(N : ℤ)) • A ^ N)
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hlim_rem
  have hpart_eq : (fun N : ℕ ↦
      (z • (1 : Matrix ι ι ℂ) - A) * ∑ m ∈ Finset.range N, z ^ (-(m + 1 : ℤ)) • A ^ m) =
      fun N : ℕ ↦ (1 : Matrix ι ι ℂ) - z ^ (-(N : ℤ)) • A ^ N := funext htele
  rw [hpart_eq] at hlim_lhs
  have hprod1 : (z • (1 : Matrix ι ι ℂ) - A) * ∑' m : ℕ, z ^ (-(m + 1 : ℤ)) • A ^ m = 1 :=
    tendsto_nhds_unique hlim_lhs hlim_rhs
  have hu : IsUnit (z • (1 : Matrix ι ι ℂ) - A) :=
    isUnit_smul_one_sub_of_spectrum_subset_closedBall hspec hz
  have hinv_mul : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ * (z • (1 : Matrix ι ι ℂ) - A) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  refine ⟨hsumm_norm, ?_⟩
  calc (z • (1 : Matrix ι ι ℂ) - A)⁻¹
    _ = (z • (1 : Matrix ι ι ℂ) - A)⁻¹ *
          ((z • (1 : Matrix ι ι ℂ) - A) * ∑' m : ℕ, z ^ (-(m + 1 : ℤ)) • A ^ m) := by
        rw [hprod1, Matrix.mul_one]
    _ = ((z • (1 : Matrix ι ι ℂ) - A)⁻¹ * (z • (1 : Matrix ι ι ℂ) - A)) *
          ∑' m : ℕ, z ^ (-(m + 1 : ℤ)) • A ^ m := by
        rw [Matrix.mul_assoc]
    _ = ∑' m : ℕ, z ^ (-(m + 1 : ℤ)) • A ^ m := by
        rw [hinv_mul, Matrix.one_mul]

private lemma mul_resolvent_eq_one_of_norm_lt {A : Matrix ι ι ℂ} {r : ℝ}
    (hr0 : 0 < r) (hrA : ‖A‖ < r) :
    ((r : ℂ) • (1 : Matrix ι ι ℂ) - A) * ((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹ = 1 := by
  have hlt : ‖(r⁻¹ : ℂ) • A‖ < 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (inv_mul_lt_one₀ hr0).mpr hrA
  have hu : IsUnit ((r : ℂ) • (1 : Matrix ι ι ℂ) - A) := by
    rw [show (r : ℂ) • (1 : Matrix ι ι ℂ) - A =
        algebraMap ℂ (Matrix ι ι ℂ) (r : ℂ) * ((1 : Matrix ι ι ℂ) - (r⁻¹ : ℂ) • A) by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne'), one_smul]]
    exact (IsUnit.map _ (Ne.isUnit (Complex.ofReal_ne_zero.mpr hr0.ne'))).mul
      (isUnit_one_sub_of_norm_lt_one hlt)
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- Asymptotic resolvent limit $\lim_{r \to \infty} (r - 1)\|(rI - A)^{-1}\|_2 = 1$ for every
matrix $A \in \mathbb{C}^{\iota \times \iota}$ on a nonempty index set (,
`main.tex` line 205). -/
theorem tendsto_sub_one_mul_resolvent_atTop [Nonempty ι] (A : Matrix ι ι ℂ) :
    Tendsto (fun r : ℝ ↦ (r - 1) * ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖) atTop (𝓝 1) := by
  have hlim_sub : ∀ c : ℝ, Tendsto (fun r : ℝ ↦ (r - 1) / (r + c)) atTop (𝓝 1) := fun c ↦ by
    have hnum : Tendsto (fun r : ℝ ↦ 1 - r⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    have hden : Tendsto (fun r : ℝ ↦ 1 + c * r⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul c)
    have hdiv : Tendsto (fun r : ℝ ↦ (1 - r⁻¹) / (1 + c * r⁻¹)) atTop (𝓝 1) := by
      simpa [Pi.div_def] using hnum.div hden one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr0; field_simp [hr0.ne']
  have hbounds : ∀ r : ℝ, max 1 ‖A‖ < r →
      (r - 1) / (r + ‖A‖) ≤ (r - 1) * ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ∧
      (r - 1) * ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ (r - 1) / (r + -‖A‖) := by
    intro r hr
    have hr1 : 1 < r := (le_max_left _ _).trans_lt hr
    have hrA : ‖A‖ < r := (le_max_right _ _).trans_lt hr
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have hmul := mul_resolvent_eq_one_of_norm_lt hr0 hrA
    have hnorm_sub : ‖(r : ℂ) • (1 : Matrix ι ι ℂ) - A‖ ≤ r + ‖A‖ :=
      (norm_sub_le _ _).trans_eq (by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_one, mul_one])
    have h1 : 1 ≤ (r + ‖A‖) * ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
      calc (1 : ℝ) = ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A) *
            ((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by rw [hmul, norm_one]
        _ ≤ ‖(r : ℂ) • (1 : Matrix ι ι ℂ) - A‖ * ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ :=
            norm_mul_le _ _
        _ ≤ (r + ‖A‖) * ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ :=
            mul_le_mul_of_nonneg_right hnorm_sub (norm_nonneg _)
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hmul
    have hnorm_id : r * ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤
        1 + ‖A‖ * ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
      calc r * ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖
        _ = ‖(1 : Matrix ι ι ℂ) + A * ((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
            rw [← sub_eq_iff_eq_add.mp hmul, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg hr0.le]
        _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖A * ((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := norm_add_le _ _
        _ ≤ 1 + ‖A‖ * ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
            rw [norm_one]; gcongr; exact norm_mul_le _ _
    have hinv_le : ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ (r - ‖A‖)⁻¹ := by
      rw [← one_div (r - ‖A‖), le_div_iff₀' (sub_pos.mpr hrA)]; linarith
    refine ⟨?_, ?_⟩
    · rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀' (by positivity)).mpr h1)
        (by linarith)
    · rw [show r + -‖A‖ = r - ‖A‖ by ring, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv_le (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim_sub ‖A‖) (hlim_sub (-‖A‖))
    (eventually_gt_atTop (max 1 ‖A‖) |>.mono fun r hr ↦ (hbounds r hr).1)
    (eventually_gt_atTop (max 1 ‖A‖) |>.mono fun r hr ↦ (hbounds r hr).2)

/-- Lower bound $\mathcal{K}(A) \ge 1$ for every matrix on a nonempty index set (`main.tex` line
203). -/
theorem discreteKreiss_ge_one [Nonempty ι] (A : Matrix ι ι ℂ) :
    1 ≤ discreteKreiss A := by
  have hlim : Tendsto (fun r : ℝ ↦
      ENNReal.ofReal ((r - 1) * ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖)) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_sub_one_mul_resolvent_atTop A)
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
  have hr0 : 0 < r := zero_lt_one.trans hr1
  let z : {z : ℂ // 1 < ‖z‖} := ⟨(r : ℂ), by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1⟩
  have hzn : ‖z.1‖ = r := by
    change ‖(r : ℂ)‖ = r; rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  calc ENNReal.ofReal ((r - 1) * ‖((r : ℂ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖)
    _ = ENNReal.ofReal ((‖z.1‖ - 1) * ‖(z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖) := by rw [hzn]
    _ ≤ discreteKreiss A := le_iSup (fun w : {w : ℂ // 1 < ‖w‖} ↦
        ENNReal.ofReal ((‖w.1‖ - 1) * ‖(w.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖)) z

/-- Elementary upper bound $\mathcal{K}(A) \le \mathcal{M}(A)$ (`main.tex` line 203). -/
theorem discreteKreiss_le_maxPowerGrowth {A : Matrix ι ι ℂ}
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) :
    discreteKreiss A ≤ maxPowerGrowth A := by
  by_cases hM : maxPowerGrowth A = ⊤
  · rw [hM]; exact le_top
  let M : ℝ := (maxPowerGrowth A).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hpow_le : ∀ m : ℕ, ‖A ^ m‖ ≤ M := by
    intro m
    have h1 : ENNReal.ofReal ‖A ^ m‖ ≤ maxPowerGrowth A :=
      le_iSup (fun k : ℕ ↦ ENNReal.ofReal ‖A ^ k‖) m
    have h2 := ENNReal.toReal_mono hM h1
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at h2
  rw [discreteKreiss_def]
  refine iSup_le fun z ↦ ?_
  obtain ⟨hsumm, hinv⟩ := hasSum_inv_smul_one_sub_of_one_lt_norm hspec z.2
  have hz1 : 1 < ‖z.1‖ := z.2
  have hz0 : 0 < ‖z.1‖ := zero_lt_one.trans hz1
  have hinv_lt : ‖z.1‖⁻¹ < 1 := (inv_lt_one₀ hz0).mpr hz1
  have hinv_le : ‖(z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ M / (‖z.1‖ - 1) := by
    rw [hinv]
    have hgeom := (summable_geometric_of_lt_one (inv_nonneg.mpr hz0.le) hinv_lt).mul_left
      (M * ‖z.1‖⁻¹)
    calc ‖∑' m : ℕ, z.1 ^ (-(m + 1 : ℤ)) • A ^ m‖
      _ ≤ ∑' m : ℕ, ‖z.1 ^ (-(m + 1 : ℤ)) • A ^ m‖ := norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' m : ℕ, (M * ‖z.1‖⁻¹) * (‖z.1‖⁻¹) ^ m := by
          refine hsumm.tsum_le_tsum (fun m ↦ ?_) hgeom
          rw [norm_smul, norm_zpow, _root_.zpow_neg, ← Nat.cast_succ, zpow_natCast, pow_succ',
            mul_inv, inv_pow]
          calc ‖z.1‖⁻¹ * (‖z.1‖ ^ m)⁻¹ * ‖A ^ m‖
            _ ≤ ‖z.1‖⁻¹ * (‖z.1‖ ^ m)⁻¹ * M :=
                mul_le_mul_of_nonneg_left (hpow_le m) (by positivity)
            _ = (M * ‖z.1‖⁻¹) * (‖z.1‖ ^ m)⁻¹ := by ring
      _ = (M * ‖z.1‖⁻¹) * (1 - ‖z.1‖⁻¹)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hz0.le) hinv_lt]
      _ = M / (‖z.1‖ - 1) := by
          have hsub_ne : (1 : ℝ) - ‖z.1‖⁻¹ ≠ 0 := sub_ne_zero.mpr hinv_lt.ne'
          have hsub_z : ‖z.1‖ - 1 ≠ 0 := sub_ne_zero.mpr hz1.ne'
          field_simp [hz0.ne', hsub_ne, hsub_z]
  have hprod_le : (‖z.1‖ - 1) * ‖(z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ M := by
    calc (‖z.1‖ - 1) * ‖(z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖
      _ ≤ (‖z.1‖ - 1) * (M / (‖z.1‖ - 1)) :=
          mul_le_mul_of_nonneg_left hinv_le (by linarith)
      _ = M := mul_div_cancel₀ M (sub_ne_zero.mpr hz1.ne')
  calc ENNReal.ofReal ((‖z.1‖ - 1) * ‖(z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖)
    _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hprod_le
    _ = maxPowerGrowth A := ENNReal.ofReal_toReal hM

/-! ### Part 2: Classical Time-Index Estimate -/

/-- Elementary inequality $(1 + 1/k)^k < e$ for every $k \in \mathbb{N}$. -/
theorem one_add_inv_pow_lt_exp (k : ℕ) :
    (1 + 1 / (k : ℝ)) ^ k < Real.exp 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.one_lt_exp_iff]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlt : 1 + 1 / (k : ℝ) < Real.exp (1 / (k : ℝ)) := by
      have h1 := Real.add_one_lt_exp (x := 1 / (k : ℝ)) (by positivity)
      linarith
    have hpow := pow_lt_pow_left₀ hlt (by positivity) hk.ne'
    rwa [← Real.exp_nat_mul, mul_one_div_cancel hk_pos.ne'] at hpow

/-- Classical time-index Kreiss estimate (, extended `ℝ≥0∞` form):
for $A \in \mathbb{C}^{\iota \times \iota}$ with $\sigma(A) \subseteq \overline{\mathbb{D}}$
and every $k \ge 0$, $\|A^k\|_2 \le (k+1)(1 + 1/k)^k \mathcal{K}(A)$. -/
theorem time_index_bound {A : Matrix ι ι ℂ} (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) (k : ℕ) :
    ENNReal.ofReal ‖A ^ k‖ ≤
      ENNReal.ofReal ((k + 1 : ℝ) * (1 + 1 / (k : ℝ)) ^ k) * discreteKreiss A := by
  have hfac_pos : 0 < (k + 1 : ℝ) * (1 + 1 / (k : ℝ)) ^ k := by positivity
  by_cases hK : discreteKreiss A = ⊤
  · rw [hK, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hfac_pos).ne']
    exact le_top
  let K : ℝ := (discreteKreiss A).toReal
  have hkreiss_le : ∀ z : ℂ, 1 < ‖z‖ → (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ K := by
    intro z hz
    have h1 : ENNReal.ofReal ((‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) ≤ discreteKreiss A :=
      le_iSup (fun w : {w : ℂ // 1 < ‖w‖} ↦
        ENNReal.ofReal ((‖w.1‖ - 1) * ‖(w.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖)) ⟨z, hz⟩
    have h2 := ENNReal.toReal_mono hK h1
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (norm_nonneg _))] at h2
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases isEmpty_or_nonempty ι with _ | hne
    · have h0 : (A ^ 0 : Matrix ι ι ℂ) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero, ENNReal.ofReal_zero]
      exact zero_le
    · have : Nonempty ι := hne
      simp only [pow_zero, norm_one, ENNReal.ofReal_one, Nat.cast_zero, zero_add, mul_one,
        one_mul]
      exact discreteKreiss_ge_one A
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    let r : ℝ := 1 + 1 / (k : ℝ)
    have hr1 : 1 < r := by dsimp [r]; linarith [one_div_pos.mpr hk_pos]
    have hr0 : 0 < r := zero_lt_one.trans hr1
    let R : ℝ≥0 := ⟨r⁻¹, inv_nonneg.mpr hr0.le⟩
    have hR_pos : (0 : ℝ≥0) < R := inv_pos.mpr hr0
    have hR_lt_one : (R : ℝ) < 1 := (inv_lt_one₀ hr0).mpr hr1
    let p : FormalMultilinearSeries ℂ ℂ (Matrix ι ι ℂ) :=
      fun m ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin m) (A ^ m)
    have hp_rad : (1 : ℝ≥0∞) ≤ p.radius := by
      refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
      have hs_lt1 : (s : ℝ) < 1 := NNReal.coe_lt_one.mpr (ENNReal.coe_lt_one_iff.mp hs)
      by_cases hs0 : (s : ℝ) = 0
      · refine FormalMultilinearSeries.le_radius_of_bound p ‖(1 : Matrix ι ι ℂ)‖ fun m ↦ ?_
        cases m <;> simp [p, hs0, ContinuousMultilinearMap.norm_mkPiRing]
      · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2 (Ne.symm hs0)
        let s' : ℝ := ((s : ℝ)⁻¹ + 1) / 2
        have hinv1 : 1 < (s : ℝ)⁻¹ := (one_lt_inv₀ hspos).mpr hs_lt1
        have hs'1 : 1 < s' := by dsimp [s']; linarith
        have hs'0 : 0 < s' := zero_lt_one.trans hs'1
        have hrho_lt : spectralRadius ℂ A < ENNReal.ofReal s' :=
          (spectralRadius_le_one_of_spectrum_subset_closedBall hspec).trans_lt
            (by simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hs'1)
        obtain ⟨C, _, hC⟩ := exists_pow_norm_le_of_spectralRadius_lt A hs'0 hrho_lt
        have hss' : (s : ℝ) * s' ≤ 1 := by
          calc (s : ℝ) * (((s : ℝ)⁻¹ + 1) / 2) ≤ (s : ℝ) * (s : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left (by linarith) s.2
            _ = 1 := mul_inv_cancel₀ hs0
        refine FormalMultilinearSeries.le_radius_of_bound p C fun m ↦ ?_
        dsimp [p]; rw [ContinuousMultilinearMap.norm_mkPiRing]
        calc ‖A ^ m‖ * (s : ℝ) ^ m
          _ ≤ (C * s' ^ m) * (s : ℝ) ^ m := mul_le_mul_of_nonneg_right (hC m) (pow_nonneg s.2 _)
          _ = C * ((s : ℝ) * s') ^ m := by rw [mul_pow]; ring
          _ ≤ C * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := m) (by positivity) hss')
              (by linarith [hC 0, norm_nonneg (A ^ 0)])
          _ = C := mul_one C
    let G : ℂ → Matrix ι ι ℂ := fun w ↦ ∑' m : ℕ, w ^ m • A ^ m
    have hG_fps : HasFPowerSeriesOnBall G p 0 (1 : ℝ≥0∞) := by
      have h1 := p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hp_rad)
      have h2 := h1.mono zero_lt_one hp_rad
      refine h2.congr fun w _ ↦ ?_
      dsimp [G]
      rw [FormalMultilinearSeries.sum]
      refine tsum_congr fun m ↦ ?_
      change p m (fun _ ↦ w) = w ^ m • A ^ m
      simp [p]
    have hR_lt_enn : (R : ℝ≥0∞) < (1 : ℝ≥0∞) := ENNReal.coe_lt_one_iff.mpr hR_lt_one
    have hG_diff : DifferentiableOn ℂ G (closedBall (0 : ℂ) (R : ℝ)) := by
      have han := hG_fps.analyticOnNhd
      have hsub : closedBall (0 : ℂ) (R : ℝ) ⊆ Metric.eball (0 : ℂ) (1 : ℝ≥0∞) := by
        intro w hw
        rw [mem_closedBall, dist_zero_right] at hw
        rw [Metric.mem_eball, edist_dist, dist_zero_right]
        refine (ENNReal.ofReal_le_ofReal hw).trans_lt ?_
        rw [ENNReal.ofReal_coe_nnreal]
        exact hR_lt_enn
      exact fun w hw ↦ (han w (hsub hw)).differentiableAt.differentiableWithinAt
    have hG_cauchy := hG_diff.hasFPowerSeriesOnBall hR_pos
    have hser := hG_cauchy.hasFPowerSeriesAt.eq_formalMultilinearSeries hG_fps.hasFPowerSeriesAt
    have hcoeff : (cauchyPowerSeries G 0 (R : ℝ)).coeff k = A ^ k := by
      rw [hser]
      simp [p, FormalMultilinearSeries.coeff]
    rw [TauCeti.coeff_cauchyPowerSeries G 0 (NNReal.coe_ne_zero.mpr hR_pos.ne') k] at hcoeff
    have hG_circle : ∀ t : ℝ, ‖G (circleMap 0 (R : ℝ) t)‖ ≤ (r / (r - 1)) * K := by
      intro t
      let w : ℂ := circleMap 0 (R : ℝ) t
      have hw_norm : ‖w‖ = (R : ℝ) := by simp [w]
      have hw0 : w ≠ 0 := norm_pos_iff.mp (hw_norm ▸ hR_pos)
      let z : ℂ := w⁻¹
      have hz_norm : ‖z‖ = r := by
        dsimp [z]
        rw [norm_inv, hw_norm, show (R : ℝ) = r⁻¹ from rfl, inv_inv]
      have hz1 : 1 < ‖z‖ := hz_norm ▸ hr1
      obtain ⟨hsumm_res, hinv⟩ := hasSum_inv_smul_one_sub_of_one_lt_norm hspec hz1
      have hGw_eq : G w = z • (z • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
        dsimp [G]
        rw [hinv, ← (hsumm_res.of_norm.hasSum.const_smul z).tsum_eq]
        refine tsum_congr fun m ↦ ?_
        rw [smul_smul]
        congr 1
        dsimp [z]
        rw [_root_.zpow_neg, ← Nat.cast_succ, zpow_natCast, pow_succ', mul_inv, inv_pow, inv_inv,
          inv_inv, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
      rw [hGw_eq, norm_smul, hz_norm]
      have hres := hkreiss_le z hz1
      rw [hz_norm] at hres
      have hres' : ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ K / (r - 1) :=
        (le_div_iff₀' (sub_pos.mpr hr1)).mpr hres
      calc r * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖
        _ ≤ r * (K / (r - 1)) := mul_le_mul_of_nonneg_left hres' hr0.le
        _ = (r / (r - 1)) * K := by ring
    have hint_le : ‖∫ t in (0 : ℝ)..2 * π,
        circleMap 0 (R : ℝ) t ^ (-(k : ℤ)) • G (circleMap 0 (R : ℝ) t)‖ ≤
        2 * π * ((R : ℝ) ^ (-(k : ℤ)) * ((r / (r - 1)) * K)) := by
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * π),
          ‖circleMap 0 (R : ℝ) t ^ (-(k : ℤ)) • G (circleMap 0 (R : ℝ) t)‖ ≤
            (R : ℝ) ^ (-(k : ℤ)) * ((r / (r - 1)) * K) := by
        intro t _
        rw [norm_smul, norm_zpow]
        have hw_norm : ‖circleMap 0 (R : ℝ) t‖ = (R : ℝ) := by simp
        rw [hw_norm]
        exact mul_le_mul_of_nonneg_left (hG_circle t) (zpow_nonneg hR_pos.le _)
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
      linarith
    have hAk_norm : ‖A ^ k‖ ≤ (k + 1 : ℝ) * (1 + 1 / (k : ℝ)) ^ k * K := by
      rw [← hcoeff, norm_smul, norm_inv]
      have h2pi_norm : ‖(2 * (π : ℂ))‖ = 2 * π := by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [h2pi_norm]
      have halg : (2 * π)⁻¹ * (2 * π * ((R : ℝ) ^ (-(k : ℤ)) * ((r / (r - 1)) * K))) =
          (k + 1 : ℝ) * (1 + 1 / (k : ℝ)) ^ k * K := by
        have hR_zpow : (R : ℝ) ^ (-(k : ℤ)) = r ^ k := by
          rw [show (R : ℝ) = r⁻¹ from rfl, _root_.zpow_neg, zpow_natCast, inv_pow, inv_inv]
        rw [hR_zpow]
        have hsub_r : r - 1 = 1 / (k : ℝ) := by dsimp [r]; ring
        have hfac : (2 * π)⁻¹ * (2 * π) = 1 := inv_mul_cancel₀ Real.two_pi_pos.ne'
        have hrr : r / (r - 1) = (k + 1 : ℝ) := by
          rw [hsub_r]
          dsimp [r]
          have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
          field_simp
        calc (2 * π)⁻¹ * (2 * π * (r ^ k * ((r / (r - 1)) * K)))
          _ = ((2 * π)⁻¹ * (2 * π)) * r ^ k * (r / (r - 1)) * K := by ring
          _ = (k + 1 : ℝ) * (1 + 1 / (k : ℝ)) ^ k * K := by
              rw [hfac, hrr]; dsimp [r]; ring
      calc (2 * π)⁻¹ * ‖∫ t in (0 : ℝ)..2 * π,
              circleMap 0 (R : ℝ) t ^ (-(k : ℤ)) • G (circleMap 0 (R : ℝ) t)‖
        _ ≤ (2 * π)⁻¹ * (2 * π * ((R : ℝ) ^ (-(k : ℤ)) * ((r / (r - 1)) * K))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (k + 1 : ℝ) * (1 + 1 / (k : ℝ)) ^ k * K := halg
    calc ENNReal.ofReal ‖A ^ k‖
      _ ≤ ENNReal.ofReal ((k + 1 : ℝ) * (1 + 1 / (k : ℝ)) ^ k * K) :=
          ENNReal.ofReal_le_ofReal hAk_norm
      _ = ENNReal.ofReal ((k + 1 : ℝ) * (1 + 1 / (k : ℝ)) ^ k) * discreteKreiss A := by
          rw [ENNReal.ofReal_mul hfac_pos.le, ENNReal.ofReal_toReal hK]

/-- Classical time-index Kreiss estimate (, finite-Kreiss strict chain):
when $\mathcal{K}(A) < \infty$ on a nonempty index set,
$\|A^k\|_2 \le (k+1)(1 + 1/k)^k \mathcal{K}(A) < e(k+1)\mathcal{K}(A)$ for every $k \ge 0$. -/
theorem time_index_bound_of_lt_top [Nonempty ι] {A : Matrix ι ι ℂ}
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) (hK : discreteKreiss A ≠ ⊤) (k : ℕ) :
    ‖A ^ k‖ ≤ (k + 1 : ℝ) * (1 + 1 / (k : ℝ)) ^ k * (discreteKreiss A).toReal ∧
      (k + 1 : ℝ) * (1 + 1 / (k : ℝ)) ^ k * (discreteKreiss A).toReal <
        Real.exp 1 * (k + 1 : ℝ) * (discreteKreiss A).toReal := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)
    (time_index_bound hspec k)
  rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h1
  have hK_pos : 0 < (discreteKreiss A).toReal := by
    have hge1 := ENNReal.toReal_mono hK (discreteKreiss_ge_one A)
    simp only [ENNReal.toReal_one] at hge1
    linarith
  have hlt := one_add_inv_pow_lt_exp k
  refine ⟨h1, ?_⟩
  have hstrict : (k + 1 : ℝ) * (1 + 1 / (k : ℝ)) ^ k < Real.exp 1 * (k + 1 : ℝ) := by
    calc (k + 1 : ℝ) * (1 + 1 / (k : ℝ)) ^ k
      _ < (k + 1 : ℝ) * Real.exp 1 := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = Real.exp 1 * (k + 1 : ℝ) := mul_comm _ _
  exact mul_lt_mul_of_pos_right hstrict hK_pos

/-! ### Part 3: Orbit Hankel Pullback and Local Cyclic Estimate -/

private lemma orbitPullback_summable {A : Matrix ι ι ℂ}
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) (u : EuclideanSpace ℂ ι)
    {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ C s : ℝ, 0 < C ∧ 1 < s ∧ s < ρ ∧
      ∀ (x : Ell2) (j : ℕ),
        ‖(x j * (ρ : ℂ) ^ (-(j : ℤ))) • (A ^ j).toEuclideanLin u‖ ≤
          ‖x‖ * C * ‖u‖ * (s / ρ) ^ j := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  let s : ℝ := (1 + ρ) / 2
  have hs1 : 1 < s := by dsimp [s]; linarith
  have hsρ : s < ρ := by dsimp [s]; linarith
  have hrho_lt : spectralRadius ℂ A < ENNReal.ofReal s :=
    (spectralRadius_le_one_of_spectrum_subset_closedBall hspec).trans_lt
      (by simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hs1)
  obtain ⟨C, hC0, hC⟩ := exists_pow_norm_le_of_spectralRadius_lt A (zero_lt_one.trans hs1) hrho_lt
  refine ⟨C, s, hC0, hs1, hsρ, fun x j ↦ ?_⟩
  rw [norm_smul, norm_mul, norm_zpow, _root_.zpow_neg, zpow_natCast, Complex.norm_real,
    Real.norm_of_nonneg hρ0.le, div_pow]
  have hxj : ‖x j‖ ≤ ‖x‖ := lp.norm_apply_le_norm (p := 2) (by norm_num) x j
  have hAj : ‖(A ^ j).toEuclideanLin u‖ ≤ ‖A ^ j‖ * ‖u‖ :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ j)).le_opNorm u
  calc ‖x j‖ * (ρ ^ j)⁻¹ * ‖(A ^ j).toEuclideanLin u‖
    _ ≤ ‖x‖ * (ρ ^ j)⁻¹ * (C * s ^ j * ‖u‖) := by
        gcongr; exact hAj.trans (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg u))
    _ = ‖x‖ * C * ‖u‖ * (s ^ j / ρ ^ j) := by ring

private noncomputable def orbitPullbackOp {A : Matrix ι ι ℂ}
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) (u : EuclideanSpace ℂ ι)
    {ρ : ℝ} (hρ : 1 < ρ) :
    Ell2 →L[ℂ] EuclideanSpace ℂ ι := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hEx := orbitPullback_summable hspec u hρ
  let C : ℝ := Classical.choose hEx
  have hEx' := Classical.choose_spec hEx
  let s : ℝ := Classical.choose hEx'
  obtain ⟨_, hs1, hsρ, hbd⟩ := Classical.choose_spec hEx'
  have hratio_nonneg : 0 ≤ s / ρ := div_nonneg (zero_lt_one.trans hs1).le hρ0.le
  have hratio_lt : s / ρ < 1 := (div_lt_one hρ0).mpr hsρ
  have hsumm : ∀ x : Ell2,
      Summable (fun j : ℕ ↦ (x j * (ρ : ℂ) ^ (-(j : ℤ))) • (A ^ j).toEuclideanLin u) := fun x ↦
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left (‖x‖ * C * ‖u‖)) (hbd x)
  let Wlin : Ell2 →ₗ[ℂ] EuclideanSpace ℂ ι :=
    { toFun := fun x ↦ ∑' j : ℕ, (x j * (ρ : ℂ) ^ (-(j : ℤ))) • (A ^ j).toEuclideanLin u
      map_add' := fun x y ↦ by
        rw [← (hsumm x).tsum_add (hsumm y)]
        exact tsum_congr fun j ↦ by simp only [lp.coeFn_add, Pi.add_apply, add_mul, add_smul]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← ((hsumm x).hasSum.const_smul c).tsum_eq]
        exact tsum_congr fun j ↦ by
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_smul, mul_assoc] }
  refine Wlin.mkContinuous (C * ‖u‖ * (1 - s / ρ)⁻¹) fun x ↦ ?_
  have hgeom := (summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left (‖x‖ * C * ‖u‖)
  calc ‖Wlin x‖
    _ ≤ ∑' j : ℕ, ‖(x j * (ρ : ℂ) ^ (-(j : ℤ))) • (A ^ j).toEuclideanLin u‖ :=
        norm_tsum_le_tsum_norm (hsumm x).norm
    _ ≤ ∑' j : ℕ, ‖x‖ * C * ‖u‖ * (s / ρ) ^ j := (hsumm x).norm.tsum_le_tsum (hbd x) hgeom
    _ = ‖x‖ * C * ‖u‖ * (1 - s / ρ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hratio_nonneg hratio_lt]
    _ = C * ‖u‖ * (1 - s / ρ)⁻¹ * ‖x‖ := by ring

private lemma orbitPullbackOp_stdBasis {A : Matrix ι ι ℂ}
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) (u : EuclideanSpace ℂ ι)
    {ρ : ℝ} (hρ : 1 < ρ) (j : ℕ) :
    orbitPullbackOp hspec u hρ (stdBasis j) =
      (ρ : ℂ) ^ (-(j : ℤ)) • (A ^ j).toEuclideanLin u := by
  change ∑' m : ℕ, (stdBasis j m * (ρ : ℂ) ^ (-(m : ℤ))) • (A ^ m).toEuclideanLin u = _
  rw [tsum_eq_single j]
  · simp [stdBasis_apply]
  · intro m hm; simp [stdBasis_apply, Pi.single_eq_of_ne hm]

private lemma orbitPullbackOp_mem_cyclicSpan {A : Matrix ι ι ℂ}
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) (u : EuclideanSpace ℂ ι)
    {ρ : ℝ} (hρ : 1 < ρ) (x : Ell2) :
    orbitPullbackOp hspec u hρ x ∈
      Submodule.span ℂ (Set.range fun k : ℕ ↦ (A ^ k).toEuclideanLin u) := by
  let E : Submodule ℂ (EuclideanSpace ℂ ι) :=
    Submodule.span ℂ (Set.range fun k : ℕ ↦ (A ^ k).toEuclideanLin u)
  have hE_closed : IsClosed (E : Set (EuclideanSpace ℂ ι)) :=
    Submodule.isClosed_of_finiteDimensional E
  obtain ⟨C, s, _, hs1, hsρ, hbd⟩ := orbitPullback_summable hspec u hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hhas : HasSum (fun j : ℕ ↦
      (x j * (ρ : ℂ) ^ (-(j : ℤ))) • (A ^ j).toEuclideanLin u)
      (orbitPullbackOp hspec u hρ x) :=
    (Summable.of_norm_bounded ((summable_geometric_of_lt_one
      (div_nonneg (zero_lt_one.trans hs1).le hρ0.le) ((div_lt_one hρ0).mpr hsρ)).mul_left
      (‖x‖ * C * ‖u‖)) (hbd x)).hasSum
  refine hE_closed.mem_of_tendsto hhas.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  exact Submodule.sum_mem E fun j _ ↦ Submodule.smul_mem E _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Orbit-wise local cyclic Kreiss bound:
for a fundamental symmetry $J$, a $J$-selfadjoint matrix $A$ with
$\sigma(A) \subseteq \overline{\mathbb{D}}$, a unit vector $u \in \mathbb{C}^\iota$, and $k \ge 1$,
$$
|\langle u, J A^k u \rangle| \le \min\{d_u(A), 2q+1, 2(n-q)+1\}
\left(1 + \frac{1}{k}\right)^k \mathcal{K}(A).
$$ -/
theorem local_cyclic_pointwise_bound {J A : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (hA : IsJSelfadjoint J A)
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1)
    (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) {k : ℕ} (hk : 1 ≤ k) :
    ENNReal.ofReal ‖⟪u, Matrix.toEuclideanLin (J * A ^ k) u⟫_ℂ‖ ≤
      ENNReal.ofReal (((min (localCyclicDim A u)
        (min (2 * negInertia J + 1) (2 * (Fintype.card ι - negInertia J) + 1)) : ℕ) : ℝ) *
        (1 + 1 / (k : ℝ)) ^ k) * discreteKreiss A := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (hu ▸ zero_lt_one)
  have hdu_pos : 1 ≤ localCyclicDim A u := by
    rw [localCyclicDim_def]
    have hmem : u ∈ Submodule.span ℂ (Set.range fun m : ℕ ↦ (A ^ m).toEuclideanLin u) :=
      Submodule.subset_span ⟨0, by simp⟩
    have hnt : Nontrivial (Submodule.span ℂ (Set.range fun m : ℕ ↦ (A ^ m).toEuclideanLin u)) :=
      ⟨⟨⟨u, hmem⟩, 0, fun h ↦ hu_ne (congrArg Subtype.val h)⟩⟩
    exact Nat.succ_le_iff.mpr (Module.finrank_pos_iff.mpr hnt)
  set νu : ℕ := min (localCyclicDim A u)
    (min (2 * negInertia J + 1) (2 * (Fintype.card ι - negInertia J) + 1))
  have hνu_pos : 1 ≤ νu := by dsimp [νu]; omega
  have hmin_pos : 0 < (νu : ℝ) * (1 + 1 / (k : ℝ)) ^ k := by
    have hcast1 : (1 : ℝ) ≤ (νu : ℝ) := by exact_mod_cast hνu_pos
    positivity
  by_cases hK : discreteKreiss A = ⊤
  · rw [hK, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hmin_pos).ne']
    exact le_top
  let K : ℝ := (discreteKreiss A).toReal
  have hkreiss_le : ∀ z : ℂ, 1 < ‖z‖ → (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ K := by
    intro z hz
    have h1 : ENNReal.ofReal ((‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) ≤ discreteKreiss A :=
      le_iSup (fun w : {w : ℂ // 1 < ‖w‖} ↦
        ENNReal.ofReal ((‖w.1‖ - 1) * ‖(w.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖)) ⟨z, hz⟩
    have h2 := ENNReal.toReal_mono hK h1
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (norm_nonneg _))] at h2
  let ρ : ℝ := 1 + 1 / (k : ℝ)
  have hρ : 1 < ρ := by dsimp [ρ]; linarith [one_div_pos.mpr hk_pos]
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  let W : Ell2 →L[ℂ] EuclideanSpace ℂ ι := orbitPullbackOp hspec u hρ
  let Jop : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (𝕜 := ℂ) J
  let Hρ : Ell2 →L[ℂ] Ell2 := W.adjoint ∘L (Jop ∘L W)
  have hJop_sa : IsSelfAdjoint Jop := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', Matrix.adjoint_toEuclideanCLM, hJ.1.eq]
  have hHρ_sa : IsSelfAdjoint Hρ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    dsimp [Hρ]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.isSelfAdjoint_iff'.mp hJop_sa,
      ContinuousLinearMap.comp_assoc]
  let a : ℕ → ℂ := fun m ↦ ⟪u, Matrix.toEuclideanLin (J * A ^ m) u⟫_ℂ
  have hHρ_entry : ∀ i j : ℕ, ⟪stdBasis i, Hρ (stdBasis j)⟫_ℂ =
      (ρ : ℂ) ^ (-((i + j : ℕ) : ℤ)) * a (i + j) := by
    intro i j
    dsimp [Hρ, a]
    rw [ContinuousLinearMap.adjoint_inner_right, orbitPullbackOp_stdBasis, orbitPullbackOp_stdBasis,
      map_smul, inner_smul_left, inner_smul_right]
    have hpow_mul : (star ((ρ : ℂ) ^ (-(i : ℤ)))) * ((ρ : ℂ) ^ (-(j : ℤ))) =
        (ρ : ℂ) ^ (-((i + j : ℕ) : ℤ)) := by
      have hstar : star ((ρ : ℂ) ^ (-(i : ℤ))) = (ρ : ℂ) ^ (-(i : ℤ)) := by simp
      rw [hstar, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hρ0.ne')]
      congr 1
      omega
    have hinner_mat : ⟪(A ^ i).toEuclideanLin u, Jop ((A ^ j).toEuclideanLin u)⟫_ℂ =
        ⟪u, (J * A ^ (i + j)).toEuclideanLin u⟫_ℂ := by
      have h1 : ⟪(Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ i)) u,
            Jop ((Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ j)) u)⟫_ℂ =
          ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ i)).adjoint
            (Jop ((Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ j)) u))⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℂ) (A ^ i) u,
        ← Matrix.toEuclideanCLM_apply (𝕜 := ℂ) (A ^ j) u,
        ← Matrix.toEuclideanCLM_apply (𝕜 := ℂ) (J * A ^ (i + j)) u,
        h1, Matrix.adjoint_toEuclideanCLM]
      congr 1
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ i)ᴴ *
          (Matrix.toEuclideanCLM (𝕜 := ℂ) J * Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ j))) u =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (J * A ^ (i + j))) u
      rw [← map_mul, ← map_mul]
      congr 1
      congr 1
      have hAiJ : (A ^ i)ᴴ * J = J * A ^ i := by
        have hH := hermitian_mul_pow_of_isJSelfadjoint hJ hA i
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hJ.1.eq] at hH
        exact hH
      calc (A ^ i)ᴴ * (J * A ^ j)
        _ = ((A ^ i)ᴴ * J) * A ^ j := (Matrix.mul_assoc _ _ _).symm
        _ = (J * A ^ i) * A ^ j := by rw [hAiJ]
        _ = J * (A ^ i * A ^ j) := Matrix.mul_assoc _ _ _
        _ = J * A ^ (i + j) := by rw [← pow_add]
    calc (star ((ρ : ℂ) ^ (-(i : ℤ)))) * (((ρ : ℂ) ^ (-(j : ℤ))) *
            ⟪(A ^ i).toEuclideanLin u, Jop ((A ^ j).toEuclideanLin u)⟫_ℂ)
      _ = ((star ((ρ : ℂ) ^ (-(i : ℤ)))) * ((ρ : ℂ) ^ (-(j : ℤ)))) *
            ⟪(A ^ i).toEuclideanLin u, Jop ((A ^ j).toEuclideanLin u)⟫_ℂ := by ring
      _ = (ρ : ℂ) ^ (-((i + j : ℕ) : ℤ)) * ⟪u, (J * A ^ (i + j)).toEuclideanLin u⟫_ℂ := by
            rw [hpow_mul, hinner_mat]
  have hHρ_hankel : IsHankelOperator Hρ :=
    ⟨fun m ↦ (ρ : ℂ) ^ (-(m : ℤ)) * a m, hHρ_entry⟩
  have hHρ_seq : ∀ m : ℕ, hankelSeq Hρ m = (ρ : ℂ) ^ (-(m : ℤ)) * a m := by
    intro m
    rw [hankelSeq_def]
    simpa using hHρ_entry m 0
  have hHρ_fin : FiniteDimensional ℂ (LinearMap.range (Hρ : Ell2 →ₗ[ℂ] Ell2)) := by
    have hle : LinearMap.range (Hρ : Ell2 →ₗ[ℂ] Ell2) ≤
        LinearMap.range (W.adjoint : EuclideanSpace ℂ ι →ₗ[ℂ] Ell2) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨Jop (W x), rfl⟩
    exact Submodule.finiteDimensional_of_le hle
  have hHρ_rank : hankelRank Hρ ≤ localCyclicDim A u := by
    let E : Submodule ℂ (EuclideanSpace ℂ ι) :=
      Submodule.span ℂ (Set.range fun m : ℕ ↦ (A ^ m).toEuclideanLin u)
    let Φ : E →ₗ[ℂ] Ell2 :=
      { toFun := fun y ↦ W.adjoint (Jop y.1)
        map_add' := fun y z ↦ by simp [map_add]
        map_smul' := fun c y ↦ by simp [map_smul] }
    have hle : LinearMap.range (Hρ : Ell2 →ₗ[ℂ] Ell2) ≤ LinearMap.range Φ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨W x, orbitPullbackOp_mem_cyclicSpan hspec u hρ x⟩, rfl⟩
    rw [hankelRank_def, localCyclicDim_def]
    exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le Φ)
  have hpull : ∀ (L : Submodule ℂ Ell2)
      (hL : ∀ x ∈ L, x ≠ 0 → (⟪x, Hρ x⟫_ℂ).re ≠ 0),
      Module.finrank ℂ L = Module.finrank ℂ (Submodule.map (W : Ell2 →ₗ[ℂ] EuclideanSpace ℂ ι) L) ∧
        ∀ y ∈ Submodule.map (W : Ell2 →ₗ[ℂ] EuclideanSpace ℂ ι) L, y ≠ 0 →
          ∃ x ∈ L, x ≠ 0 ∧ ⟪y, Matrix.toEuclideanLin J y⟫_ℂ = ⟪x, Hρ x⟫_ℂ := by
    intro L hL
    have hinj : Function.Injective ((W : Ell2 →ₗ[ℂ] EuclideanSpace ℂ ι).domRestrict L) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      have hx0' : (x : Ell2) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
      have hWx : W (x : Ell2) = 0 := hx
      have hHρx : Hρ (x : Ell2) = 0 := by dsimp [Hρ]; rw [hWx, map_zero, map_zero]
      have hne := hL x x.2 hx0'
      rw [hHρx, inner_zero_right, Complex.zero_re] at hne
      exact hne rfl
    have hfr1 := (LinearEquiv.ofInjective _ hinj).finrank_eq
    have hrange_eq : LinearMap.range ((W : Ell2 →ₗ[ℂ] EuclideanSpace ℂ ι).domRestrict L) =
        Submodule.map (W : Ell2 →ₗ[ℂ] EuclideanSpace ℂ ι) L := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
        Submodule.mem_map]
      constructor <;> rintro ⟨a, ha, hmem, heq⟩ <;> exact ⟨a, ha, hmem, heq⟩
    refine ⟨by rwa [hrange_eq] at hfr1, fun y hy hy0 ↦ ?_⟩
    rcases Submodule.mem_map.mp hy with ⟨x, hxL, rfl⟩
    refine ⟨x, hxL, fun h ↦ hy0 (by simp [h]), ?_⟩
    change ⟪W x, Jop (W x)⟫_ℂ = ⟪x, W.adjoint (Jop (W x))⟫_ℂ
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  have hHρ_neg : negEigenCount Hρ ≤ negInertia J := by
    rw [negEigenCount_def]
    refine csSup_le ⟨0, ⟨⊥, inferInstance, finrank_bot ℂ Ell2, fun x hx hx0 ↦
      absurd ((Submodule.mem_bot ℂ).mp hx) hx0⟩⟩ ?_
    rintro d ⟨L, _, rfl, hnegL⟩
    obtain ⟨hdim_eq, hmap⟩ := hpull L fun x hx hx0 ↦ (hnegL x hx hx0).ne
    rw [hdim_eq]
    refine finrank_le_negInertia_of_isFundamentalSymmetry hJ _ fun y hy hy0 ↦ ?_
    obtain ⟨x, hxL, hx0, hinner⟩ := hmap y hy hy0
    rw [hinner]; exact hnegL x hxL hx0
  have hHρ_pos : posEigenCount Hρ ≤ Fintype.card ι - negInertia J := by
    rw [← posInertia_eq_card_sub_of_isFundamentalSymmetry hJ, posEigenCount_def]
    refine csSup_le ⟨0, ⟨⊥, inferInstance, finrank_bot ℂ Ell2, fun x hx hx0 ↦
      absurd ((Submodule.mem_bot ℂ).mp hx) hx0⟩⟩ ?_
    rintro d ⟨L, _, rfl, hposL⟩
    obtain ⟨hdim_eq, hmap⟩ := hpull L fun x hx hx0 ↦ (hposL x hx hx0).ne'
    rw [hdim_eq]
    refine finrank_le_posInertia_of_isFundamentalSymmetry hJ _ fun y hy hy0 ↦ ?_
    obtain ⟨x, hxL, hx0, hinner⟩ := hmap y hy hy0
    rw [hinner]; exact hposL x hxL hx0
  let s : ℝ := (1 + ρ) / 2
  have hs1 : 1 < s := by dsimp [s]; linarith
  have hsρ : s < ρ := by dsimp [s]; linarith
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hrho_lt : spectralRadius ℂ A < ENNReal.ofReal s :=
    (spectralRadius_le_one_of_spectrum_subset_closedBall hspec).trans_lt
      (by simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hs1)
  obtain ⟨C, _, hC⟩ := exists_pow_norm_le_of_spectralRadius_lt A hs0 hrho_lt
  have hratio_nonneg : 0 ≤ s / ρ := div_nonneg hs0.le hρ0.le
  have hratio_lt : s / ρ < 1 := (div_lt_one hρ0).mpr hsρ
  have ha_le : ∀ m : ℕ, ‖a m‖ ≤ C * s ^ m := by
    intro m
    dsimp [a]
    have hinner := norm_inner_le_norm (𝕜 := ℂ) u ((J * A ^ m).toEuclideanLin u)
    have hop : ‖(J * A ^ m).toEuclideanLin u‖ ≤ ‖J * A ^ m‖ * ‖u‖ :=
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (J * A ^ m)).le_opNorm u
    rw [l2_opNorm_mul_left_of_isFundamentalSymmetry hJ, hu, mul_one] at hop
    calc ‖⟪u, (J * A ^ m).toEuclideanLin u⟫_ℂ‖
      _ ≤ ‖u‖ * ‖(J * A ^ m).toEuclideanLin u‖ := hinner
      _ = ‖(J * A ^ m).toEuclideanLin u‖ := by rw [hu, one_mul]
      _ ≤ ‖A ^ m‖ := hop
      _ ≤ C * s ^ m := hC m
  have hcoeff_le : ∀ m : ℕ, ∀ w ∈ closedBall (0 : ℂ) 1,
      ‖hankelSeq Hρ m * w ^ m‖ ≤ C * (s / ρ) ^ m := by
    intro m w hw
    rw [mem_closedBall, dist_zero_right] at hw
    rw [hHρ_seq m, norm_mul, norm_mul, norm_pow, norm_zpow, _root_.zpow_neg, zpow_natCast,
      Complex.norm_real, Real.norm_of_nonneg hρ0.le, div_pow]
    calc (ρ ^ m)⁻¹ * ‖a m‖ * ‖w‖ ^ m
      _ ≤ (ρ ^ m)⁻¹ * (C * s ^ m) * 1 ^ m := by
          gcongr
          exact ha_le m
      _ = C * (s ^ m / ρ ^ m) := by ring
  let Fρ : ℂ → ℂ := hankelGenFun Hρ
  have hFρ_unif : TendstoUniformlyOn
      (fun (N : ℕ) (w : ℂ) ↦ ∑ m ∈ Finset.range N, hankelSeq Hρ m * w ^ m)
      Fρ atTop (closedBall (0 : ℂ) 1) := by
    refine tendstoUniformlyOn_tsum_nat
      ((summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left C) fun m w hw ↦ ?_
    exact hcoeff_le m w hw
  have hFρ_cont : ContinuousOn Fρ (closedBall (0 : ℂ) 1) := by
    refine hFρ_unif.continuousOn (Eventually.of_forall fun N ↦ ?_).frequently
    exact Continuous.continuousOn (by fun_prop)
  have hFρ_max : circleMaxNorm Fρ ≤ (ρ / (ρ - 1)) * K := by
    rw [circleMaxNorm_def]
    refine csSup_le ⟨‖Fρ 1‖, ⟨1, by simp, rfl⟩⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_sphere_iff_norm, sub_zero] at hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp (hw ▸ zero_lt_one)
    let z : ℂ := (ρ : ℂ) * w⁻¹
    have hz_norm : ‖z‖ = ρ := by
      dsimp [z]
      rw [norm_mul, norm_inv, hw, inv_one, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le]
    have hz1 : 1 < ‖z‖ := hz_norm ▸ hρ
    obtain ⟨hsumm_res, hinv⟩ := hasSum_inv_smul_one_sub_of_one_lt_norm hspec hz1
    have hFw_eq : Fρ w = z * ⟪u, (J * (z • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin u⟫_ℂ := by
      have hterm_eq : ∀ m : ℕ,
          hankelSeq Hρ m * w ^ m = z * (z ^ (-(m + 1 : ℤ)) * a m) := by
        intro m
        rw [hHρ_seq m]
        have hz_pow : z * z ^ (-(m + 1 : ℤ)) = (ρ : ℂ) ^ (-(m : ℤ)) * w ^ m := by
          dsimp [z]
          rw [_root_.zpow_neg, _root_.zpow_neg, ← Nat.cast_succ, zpow_natCast, zpow_natCast,
            pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero
              (Complex.ofReal_ne_zero.mpr hρ0.ne') (inv_ne_zero hw0)), one_mul, mul_pow, mul_inv,
            inv_pow, inv_inv]
        calc (ρ : ℂ) ^ (-(m : ℤ)) * a m * w ^ m
          _ = ((ρ : ℂ) ^ (-(m : ℤ)) * w ^ m) * a m := by ring
          _ = (z * z ^ (-(m + 1 : ℤ))) * a m := by rw [hz_pow]
          _ = z * (z ^ (-(m + 1 : ℤ)) * a m) := by ring
      have hsumm_F : Summable (fun m : ℕ ↦ hankelSeq Hρ m * w ^ m) := by
        refine Summable.of_norm_bounded
          ((summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left C) fun m ↦ ?_
        exact hcoeff_le m w (by simp [mem_closedBall, hw])
      have hpart : ∀ N : ℕ,
          (∑ m ∈ Finset.range N, hankelSeq Hρ m * w ^ m) =
            z * ⟪u, (J * ∑ m ∈ Finset.range N,
              z ^ (-(m + 1 : ℤ)) • A ^ m).toEuclideanLin u⟫_ℂ := by
        intro N
        simp_rw [hterm_eq, ← Finset.mul_sum]
        congr 1
        rw [Matrix.mul_sum, map_sum, LinearMap.sum_apply, inner_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Matrix.mul_smul, map_smul, LinearMap.smul_apply, inner_smul_right]
      have hcont_lin : Continuous fun M : Matrix ι ι ℂ ↦
          z * ⟪u, (J * M).toEuclideanLin u⟫_ℂ := by
        let Lmap : Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ ι :=
          { toFun := fun M : Matrix ι ι ℂ ↦ (J * M).toEuclideanLin u
            map_add' := fun M1 M2 ↦ by simp [Matrix.mul_add, map_add]
            map_smul' := fun c M ↦ by
              rw [mul_smul_comm, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
        have h1 : Continuous fun M : Matrix ι ι ℂ ↦ (J * M).toEuclideanLin u :=
          LinearMap.continuous_of_finiteDimensional Lmap
        exact continuous_const.mul (continuous_const.inner h1)
      have hlim_rhs : Tendsto (fun N : ℕ ↦
          z * ⟪u, (J * ∑ m ∈ Finset.range N,
            z ^ (-(m + 1 : ℤ)) • A ^ m).toEuclideanLin u⟫_ℂ) atTop
          (𝓝 (z * ⟪u, (J * (z • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin u⟫_ℂ)) := by
        have hlim_mat : Tendsto (fun N : ℕ ↦
            ∑ m ∈ Finset.range N, z ^ (-(m + 1 : ℤ)) • A ^ m) atTop
            (𝓝 (z • (1 : Matrix ι ι ℂ) - A)⁻¹) := by
          rw [hinv]
          exact hsumm_res.of_norm.hasSum.tendsto_sum_nat
        exact hcont_lin.continuousAt.tendsto.comp hlim_mat
      have hlim_lhs : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, hankelSeq Hρ m * w ^ m) atTop
          (𝓝 (Fρ w)) := hsumm_F.hasSum.tendsto_sum_nat
      have hfun_eq : (fun N : ℕ ↦ ∑ m ∈ Finset.range N, hankelSeq Hρ m * w ^ m) =
          fun N : ℕ ↦ z * ⟪u, (J * ∑ m ∈ Finset.range N,
            z ^ (-(m + 1 : ℤ)) • A ^ m).toEuclideanLin u⟫_ℂ := funext hpart
      rw [hfun_eq] at hlim_lhs
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
    dsimp only
    rw [hFw_eq, norm_mul, hz_norm]
    have hinner_le : ‖⟪u, (J * (z • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin u⟫_ℂ‖ ≤
        ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
      have h1 :=
        norm_inner_le_norm (𝕜 := ℂ) u ((J * (z • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin u)
      have h2 := (Matrix.toEuclideanCLM (𝕜 := ℂ) (J * (z • (1 : Matrix ι ι ℂ) - A)⁻¹)).le_opNorm u
      rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM,
        l2_opNorm_mul_left_of_isFundamentalSymmetry hJ, hu, mul_one] at h2
      calc ‖⟪u, (J * (z • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin u⟫_ℂ‖
        _ ≤ ‖u‖ * ‖(J * (z • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin u‖ := h1
        _ = ‖(J * (z • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin u‖ := by rw [hu, one_mul]
        _ ≤ ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := h2
    have hres := hkreiss_le z hz1
    rw [hz_norm] at hres
    have hres' : ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ K / (ρ - 1) :=
      (le_div_iff₀' (sub_pos.mpr hρ)).mpr hres
    calc ρ * ‖⟪u, (J * (z • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin u⟫_ℂ‖
      _ ≤ ρ * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := mul_le_mul_of_nonneg_left hinner_le hρ0.le
      _ ≤ ρ * (K / (ρ - 1)) := mul_le_mul_of_nonneg_left hres' hρ0.le
      _ = (ρ / (ρ - 1)) * K := by ring
  have hcoeff_bd := hankel_effective_coeff_bound hHρ_hankel hHρ_sa hHρ_fin hFρ_cont
    (fun _ _ ↦ rfl) k
  rw [hHρ_seq k, norm_mul, norm_zpow, _root_.zpow_neg, zpow_natCast, Complex.norm_real,
    Real.norm_of_nonneg hρ0.le] at hcoeff_bd
  have hmin_le : min (hankelRank Hρ) (min (2 * negEigenCount Hρ + 1) (2 * posEigenCount Hρ + 1)) ≤
      νu := by
    refine le_min ((min_le_left _ _).trans hHρ_rank) (le_min ?_ ?_)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by omega))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by omega))
  have hmin_real_le :
      (min (hankelRank Hρ) (min (2 * negEigenCount Hρ + 1) (2 * posEigenCount Hρ + 1)) : ℝ) ≤
        (νu : ℝ) := by exact_mod_cast hmin_le
  have hstep1 : (k + 1 : ℝ) * ((ρ ^ k)⁻¹ * ‖a k‖) ≤ (νu : ℝ) * ((ρ / (ρ - 1)) * K) := by
    calc (k + 1 : ℝ) * ((ρ ^ k)⁻¹ * ‖a k‖)
      _ ≤ (min (hankelRank Hρ) (min (2 * negEigenCount Hρ + 1) (2 * posEigenCount Hρ + 1)) : ℝ) *
            circleMaxNorm Fρ := hcoeff_bd
      _ ≤ (νu : ℝ) * ((ρ / (ρ - 1)) * K) :=
          mul_le_mul hmin_real_le hFρ_max
            (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)) (Nat.cast_nonneg _)
  have hak_real : ‖a k‖ ≤ (νu : ℝ) * (1 + 1 / (k : ℝ)) ^ k * K := by
    have hρk_pos : 0 < ρ ^ k := pow_pos hρ0 k
    have hsub_ρ : ρ - 1 = 1 / (k : ℝ) := by dsimp [ρ]; ring
    have h1 : ‖a k‖ ≤ (νu : ℝ) * (ρ ^ (k + 1) / ((k + 1 : ℝ) * (ρ - 1))) * K := by
      have hmul :=
        mul_le_mul_of_nonneg_left hstep1 (div_nonneg hρk_pos.le (by positivity : (0 : ℝ) ≤ k + 1))
      have hident_lhs : (ρ ^ k / (k + 1 : ℝ)) * ((k + 1 : ℝ) * ((ρ ^ k)⁻¹ * ‖a k‖)) = ‖a k‖ := by
        field_simp [hρk_pos.ne', (by positivity : (k + 1 : ℝ) ≠ 0)]
      have hident_rhs : (ρ ^ k / (k + 1 : ℝ)) * ((νu : ℝ) * ((ρ / (ρ - 1)) * K)) =
          (νu : ℝ) * (ρ ^ (k + 1) / ((k + 1 : ℝ) * (ρ - 1))) * K := by
        rw [pow_succ]
        field_simp [(by positivity : (k + 1 : ℝ) ≠ 0), (sub_ne_zero.mpr hρ.ne')]
      rwa [hident_lhs, hident_rhs] at hmul
    have hratio_eq : ρ ^ (k + 1) / ((k + 1 : ℝ) * (ρ - 1)) = (1 + 1 / (k : ℝ)) ^ k := by
      rw [hsub_ρ, pow_succ]
      have hfac : ρ / ((k + 1 : ℝ) * (1 / (k : ℝ))) = 1 := by
        dsimp [ρ]
        have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      calc (ρ ^ k * ρ) / ((k + 1 : ℝ) * (1 / (k : ℝ)))
        _ = ρ ^ k * (ρ / ((k + 1 : ℝ) * (1 / (k : ℝ)))) := by ring
        _ = (1 + 1 / (k : ℝ)) ^ k * 1 := by rw [hfac]
        _ = (1 + 1 / (k : ℝ)) ^ k := mul_one _
    rwa [hratio_eq] at h1
  calc ENNReal.ofReal ‖⟪u, Matrix.toEuclideanLin (J * A ^ k) u⟫_ℂ‖
    _ = ENNReal.ofReal ‖a k‖ := rfl
    _ ≤ ENNReal.ofReal ((νu : ℝ) * (1 + 1 / (k : ℝ)) ^ k * K) :=
        ENNReal.ofReal_le_ofReal hak_real
    _ = ENNReal.ofReal ((νu : ℝ) * (1 + 1 / (k : ℝ)) ^ k) * discreteKreiss A := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK]

/-! ### Part 4: Main Pointwise and Uniform Kreiss Bounds -/

/-- Main pointwise inertia-sensitive Kreiss bound (, `\eqref{eq:pointwise-main}`):
for a fundamental symmetry $J \in \mathbb{C}^{\iota \times \iota}$ and a $J$-selfadjoint matrix
$A \in \mathbb{C}^{\iota \times \iota}$ with $\sigma(A) \subseteq \overline{\mathbb{D}}$,
$$
\|A^k\|_2 \le \nu_J(A) \left(1 + \frac{1}{k}\right)^k \mathcal{K}(A) \qquad (k \ge 1).
$$ -/
theorem kreiss_pointwise_bound {J A : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (hA : IsJSelfadjoint J A)
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ENNReal.ofReal ‖A ^ k‖ ≤
      ENNReal.ofReal ((effectiveDim J A : ℝ) * (1 + 1 / (k : ℝ)) ^ k) * discreteKreiss A := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · have h0 : A ^ k = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, ENNReal.ofReal_zero]
    exact zero_le
  · have : Nonempty ι := hne
    have hd1 : 1 ≤ effectiveDim J A := by
      rw [effectiveDim_def, minpolyDeg_def]
      have hmp : 1 ≤ (minpoly ℂ A).natDegree :=
        minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral A)
      omega
    have hfac_pos : 0 < (effectiveDim J A : ℝ) * (1 + 1 / (k : ℝ)) ^ k := by
      have h1 : (1 : ℝ) ≤ (effectiveDim J A : ℝ) := by exact_mod_cast hd1
      positivity
    by_cases hK : discreteKreiss A = ⊤
    · rw [hK, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hfac_pos).ne']
      exact le_top
    have hJAk : (J * A ^ k).IsHermitian := hermitian_mul_pow_of_isJSelfadjoint hJ hA k
    have hnorm_eq : ‖A ^ k‖ = ‖hJAk.eigenvalues‖ := by
      rw [← l2_opNorm_mul_left_of_isFundamentalSymmetry hJ (A ^ k),
        Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hJAk]
    rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul hfac_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hnorm_eq, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    let ui : EuclideanSpace ℂ ι := hJAk.eigenvectorBasis i
    have hui_norm : ‖ui‖ = 1 := hJAk.eigenvectorBasis.orthonormal.1 i
    have heig_inner : ⟪ui, Matrix.toEuclideanLin (J * A ^ k) ui⟫_ℂ = (hJAk.eigenvalues i : ℂ) := by
      have hv := hJAk.mulVec_eigenvectorBasis i
      have hlin : Matrix.toEuclideanLin (J * A ^ k) ui = (hJAk.eigenvalues i : ℂ) • ui := by
        ext j
        change ((J * A ^ k) *ᵥ (hJAk.eigenvectorBasis i).ofLp) j =
          ((hJAk.eigenvalues i : ℂ) • (hJAk.eigenvectorBasis i).ofLp) j
        exact congr_fun hv j
      rw [hlin, inner_smul_right, inner_self_eq_norm_sq_to_K, hui_norm]
      simp
    have hnorm_eig : ‖hJAk.eigenvalues i‖ = ‖⟪ui, Matrix.toEuclideanLin (J * A ^ k) ui⟫_ℂ‖ := by
      rw [heig_inner, Complex.norm_real]
    rw [hnorm_eig]
    have hloc := local_cyclic_pointwise_bound hJ hA hspec ui hui_norm hk
    have hnu_le : min (localCyclicDim A ui)
        (min (2 * negInertia J + 1) (2 * (Fintype.card ι - negInertia J) + 1)) ≤
        effectiveDim J A := by
      rw [effectiveDim_def]
      exact min_le_min_right _ (localCyclicDim_le_minpolyDeg A ui)
    have hnu_real : ((min (localCyclicDim A ui)
        (min (2 * negInertia J + 1) (2 * (Fintype.card ι - negInertia J) + 1)) : ℕ) : ℝ) ≤
        (effectiveDim J A : ℝ) := by exact_mod_cast hnu_le
    have hloc_real := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) hloc
    rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at hloc_real
    refine hloc_real.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnu_real (by positivity)) ENNReal.toReal_nonneg

/-- Main uniform inertia-sensitive Kreiss bound (, `\eqref{eq:uniform-main}`):
for a fundamental symmetry $J \in \mathbb{C}^{\iota \times \iota}$ and a $J$-selfadjoint matrix
$A \in \mathbb{C}^{\iota \times \iota}$ with $\sigma(A) \subseteq \overline{\mathbb{D}}$,
$$
\mathcal{M}(A) \le e \, \nu_J(A) \, \mathcal{K}(A).
$$ -/
theorem kreiss_uniform_bound {J A : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (hA : IsJSelfadjoint J A)
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) :
    maxPowerGrowth A ≤
      ENNReal.ofReal (Real.exp 1 * (effectiveDim J A : ℝ)) * discreteKreiss A := by
  rw [maxPowerGrowth_def]
  refine iSup_le fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases isEmpty_or_nonempty ι with _ | hne
    · have h0 : (A ^ 0 : Matrix ι ι ℂ) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero, ENNReal.ofReal_zero]
      exact zero_le
    · have : Nonempty ι := hne
      have hd1 : 1 ≤ minpolyDeg A := by
        rw [minpolyDeg_def]
        exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral A)
      have hnu1 : (1 : ℝ) ≤ (effectiveDim J A : ℝ) := by
        have h1 : 1 ≤ effectiveDim J A := by
          rw [effectiveDim_def]
          omega
        exact_mod_cast h1
      have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have h1_le : (1 : ℝ) ≤ Real.exp 1 * (effectiveDim J A : ℝ) := by nlinarith
      calc ENNReal.ofReal ‖A ^ 0‖
        _ = 1 := by rw [pow_zero, norm_one, ENNReal.ofReal_one]
        _ = 1 * 1 := (one_mul 1).symm
        _ ≤ ENNReal.ofReal (Real.exp 1 * (effectiveDim J A : ℝ)) * discreteKreiss A :=
            mul_le_mul (by simpa using ENNReal.ofReal_le_ofReal h1_le) (discreteKreiss_ge_one A)
              zero_le_one zero_le
  · refine (kreiss_pointwise_bound hJ hA hspec hk).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    have hlt := (one_add_inv_pow_lt_exp k).le
    calc (effectiveDim J A : ℝ) * (1 + 1 / (k : ℝ)) ^ k
      _ ≤ (effectiveDim J A : ℝ) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg _)
      _ = Real.exp 1 * (effectiveDim J A : ℝ) := mul_comm _ _

/-! ### Part 5: Combined Time-Inertia Corollary and Comparison Remarks -/

/-- Combined pointwise time-inertia Kreiss bound (, first display):
for every $k \ge 1$,
$\|A^k\|_2 \le (1 + 1/k)^k \min\{k+1, \nu_J(A)\} \mathcal{K}(A)$. -/
theorem time_inertia_pointwise_bound {J A : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (hA : IsJSelfadjoint J A)
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ENNReal.ofReal ‖A ^ k‖ ≤
      ENNReal.ofReal ((1 + 1 / (k : ℝ)) ^ k * ((min (k + 1) (effectiveDim J A) : ℕ) : ℝ)) *
        discreteKreiss A := by
  rcases le_total (k + 1) (effectiveDim J A) with hle | hle
  · rw [min_eq_left hle, Nat.cast_add, Nat.cast_one, mul_comm ((1 + 1 / (k : ℝ)) ^ k)]
    exact time_index_bound hspec k
  · rw [min_eq_right hle, mul_comm ((1 + 1 / (k : ℝ)) ^ k)]
    exact kreiss_pointwise_bound hJ hA hspec hk

/-- Combined uniform-constant time-inertia Kreiss bound (, second
display): for every $k \ge 0$,
$\|A^k\|_2 \le e \min\{k+1, \nu_J(A)\} \mathcal{K}(A)$. -/
theorem time_inertia_uniform_bound {J A : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (hA : IsJSelfadjoint J A)
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) (k : ℕ) :
    ENNReal.ofReal ‖A ^ k‖ ≤
      ENNReal.ofReal (Real.exp 1 * ((min (k + 1) (effectiveDim J A) : ℕ) : ℝ)) *
        discreteKreiss A := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases isEmpty_or_nonempty ι with _ | hne
    · have h0 : (A ^ 0 : Matrix ι ι ℂ) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero, ENNReal.ofReal_zero]
      exact zero_le
    · have : Nonempty ι := hne
      have hd1 : 1 ≤ effectiveDim J A := by
        rw [effectiveDim_def, minpolyDeg_def]
        have hmp : 1 ≤ (minpoly ℂ A).natDegree :=
          minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral A)
        omega
      have hmin_eq : min ((0 : ℕ) + 1) (effectiveDim J A) = 1 := min_eq_left hd1
      have h1_le : (1 : ℝ) ≤ Real.exp 1 * ((min (0 + 1) (effectiveDim J A) : ℕ) : ℝ) := by
        rw [hmin_eq, Nat.cast_one, mul_one]
        exact Real.one_le_exp zero_le_one
      calc ENNReal.ofReal ‖A ^ 0‖
        _ = 1 := by rw [pow_zero, norm_one, ENNReal.ofReal_one]
        _ = 1 * 1 := (one_mul 1).symm
        _ ≤ ENNReal.ofReal (Real.exp 1 * ((min (0 + 1) (effectiveDim J A) : ℕ) : ℝ)) *
              discreteKreiss A :=
            mul_le_mul (by simpa using ENNReal.ofReal_le_ofReal h1_le) (discreteKreiss_ge_one A)
              zero_le_one zero_le
  · refine (time_inertia_pointwise_bound hJ hA hspec hk).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    exact mul_le_mul_of_nonneg_right (one_add_inv_pow_lt_exp k).le (Nat.cast_nonneg _)

/-- Re-indexing `effectiveDim` in terms of `negInertia` and `posInertia` (,
$p + q = n$ form). -/
theorem effectiveDim_eq_min_posInertia {J A : Matrix ι ι ℂ} (hJ : IsFundamentalSymmetry J) :
    effectiveDim J A =
      min (minpolyDeg A) (min (2 * posInertia J + 1) (2 * negInertia J + 1)) := by
  rw [effectiveDim_def, posInertia_eq_card_sub_of_isFundamentalSymmetry hJ,
    min_comm (2 * negInertia J + 1)]

/-- One-sided negative-inertia Kreiss bound:
$\mathcal{M}(A) \le e(2q + 1)\mathcal{K}(A)$ where $q = \mathrm{ind}_-(J)$. -/
theorem kreiss_one_sided_neg_bound {J A : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (hA : IsJSelfadjoint J A)
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) :
    maxPowerGrowth A ≤
      ENNReal.ofReal (Real.exp 1 * (2 * (negInertia J : ℝ) + 1)) * discreteKreiss A := by
  refine (kreiss_uniform_bound hJ hA hspec).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  have hle : (effectiveDim J A : ℝ) ≤ 2 * (negInertia J : ℝ) + 1 := by
    have h1 : effectiveDim J A ≤ 2 * negInertia J + 1 :=
      (min_le_right _ _).trans (min_le_left _ _)
    exact_mod_cast h1
  exact mul_le_mul_of_nonneg_left hle (Real.exp_nonneg 1)

/-- One-sided positive-inertia Kreiss bound:
$\mathcal{M}(A) \le e(2(n - q) + 1)\mathcal{K}(A)$ where $q = \mathrm{ind}_-(J)$. -/
theorem kreiss_one_sided_pos_bound {J A : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (hA : IsJSelfadjoint J A)
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) :
    maxPowerGrowth A ≤
      ENNReal.ofReal (Real.exp 1 * (2 * ((Fintype.card ι - negInertia J : ℕ) : ℝ) + 1)) *
        discreteKreiss A := by
  refine (kreiss_uniform_bound hJ hA hspec).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  have hle : (effectiveDim J A : ℝ) ≤ 2 * ((Fintype.card ι - negInertia J : ℕ) : ℝ) + 1 := by
    have h1 : effectiveDim J A ≤ 2 * (Fintype.card ι - negInertia J) + 1 :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact_mod_cast h1
  exact mul_le_mul_of_nonneg_left hle (Real.exp_nonneg 1)

/-- Definite-endpoint identity:
at the definite endpoints $q = 0$ and $q = n$ on a nonempty index set, $J = \pm I$, $A$ is
Hermitian, and $\mathcal{M}(A) = \mathcal{K}(A) = 1$. -/
theorem definite_endpoint_eq_one [Nonempty ι] {J A : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (hA : IsJSelfadjoint J A)
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1)
    (hdef : negInertia J = 0 ∨ negInertia J = Fintype.card ι) :
    (J = 1 ∨ J = -1) ∧ A.IsHermitian ∧ maxPowerGrowth A = 1 ∧ discreteKreiss A = 1 := by
  have hJ_pm : J = 1 ∨ J = -1 := by
    have hHerm := hJ.1
    have hconst : ∀ ε : ℝ, (∀ i, hHerm.eigenvalues i = ε) →
        J = (ε : ℂ) • (1 : Matrix ι ι ℂ) := fun ε hε ↦ by
      rw [hHerm.spectral_theorem]
      have hd : diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) = (ε : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij, hε]
      rw [hd, map_smul, map_one]
    rcases hdef with hq0 | hqn
    · left
      rw [negInertia_eq_card_filter_of_isFundamentalSymmetry hJ, Finset.card_eq_zero] at hq0
      have heig1 : ∀ i : ι, hHerm.eigenvalues i = 1 := fun i ↦
        (eigenvalue_eq_neg_one_or_one_of_isFundamentalSymmetry hJ i).resolve_left fun hlt ↦
          Finset.notMem_empty i (hq0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩)
      simpa using hconst 1 heig1
    · right
      rw [negInertia_eq_card_filter_of_isFundamentalSymmetry hJ, ← Finset.card_univ,
        Finset.card_filter_eq_iff] at hqn
      have heigm1 : ∀ i : ι, hHerm.eigenvalues i = -1 := fun i ↦
        (eigenvalue_eq_neg_one_or_one_of_isFundamentalSymmetry hJ i).resolve_right
          (by linarith [hqn i (Finset.mem_univ i)])
      simpa using hconst (-1) heigm1
  have hAherm : A.IsHermitian := by
    rw [isJSelfadjoint_def] at hA; rw [Matrix.IsHermitian]
    rcases hJ_pm with rfl | rfl
    · simpa using hA
    · simpa using congrArg Neg.neg hA
  have hA1 : ‖A‖ ≤ 1 := by
    rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hAherm,
      pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hnorm := hspec (hAherm.eigenvalues i : ℂ)
      (hAherm.spectrum_eq_image_range ▸ Set.mem_image_of_mem _ (Set.mem_range_self i))
    rwa [Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hM_eq1 : maxPowerGrowth A = 1 := by
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · calc ENNReal.ofReal ‖A ^ k‖
        _ ≤ ENNReal.ofReal (‖A‖ ^ k) := ENNReal.ofReal_le_ofReal (norm_pow_le A k)
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (pow_le_one₀ (norm_nonneg A) hA1)
        _ = 1 := ENNReal.ofReal_one
    · calc (1 : ℝ≥0∞) = ENNReal.ofReal ‖A ^ 0‖ := by rw [pow_zero, norm_one, ENNReal.ofReal_one]
        _ ≤ maxPowerGrowth A := le_iSup (fun k : ℕ ↦ ENNReal.ofReal ‖A ^ k‖) 0
  exact ⟨hJ_pm, hAherm, hM_eq1,
    le_antisymm ((discreteKreiss_le_maxPowerGrowth hspec).trans_eq hM_eq1)
      (discreteKreiss_ge_one A)⟩

private lemma isFundamentalSymmetry_diagonal_pm_one
    (d : ι → ℂ) (hd : ∀ i, d i = 1 ∨ d i = -1) :
    IsFundamentalSymmetry (Matrix.diagonal d) := by
  refine ⟨Matrix.isHermitian_diagonal_iff.mpr fun i ↦ ?_, ?_⟩
  · rcases hd i with h | h <;> simp [h, IsSelfAdjoint]
  · ext i j
    by_cases hij : i = j
    · subst hij; rcases hd i with h | h <;> simp [h]
    · simp [hij]

private lemma negInertia_diagonal_pm_one
    (d : ι → ℂ) (hd : ∀ i, d i = 1 ∨ d i = -1) :
    negInertia (Matrix.diagonal d) = (Finset.univ.filter fun i ↦ d i = -1).card := by
  rw [negInertia_def]
  let S := {i : ι // d i = -1}
  let e : LinearMap.ker (Matrix.toEuclideanLin (Matrix.diagonal d + 1)) ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun x i ↦ x.1.ofLp i.1, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, right_inv := fun y ↦ by ext i; simp [i.2],
      invFun := fun y ↦ ⟨WithLp.toLp 2 fun i ↦ if h : d i = -1 then y ⟨i, h⟩ else 0, by
        rw [LinearMap.mem_ker]; ext i
        change ((Matrix.diagonal d + 1) *ᵥ fun j ↦ if h : d j = -1 then y ⟨j, h⟩ else 0) i = 0
        simp only [Matrix.add_mulVec, Matrix.mulVec_diagonal, Matrix.one_mulVec, Pi.add_apply]
        split_ifs with h <;> simp [h]⟩,
      left_inv := fun x ↦ by
        ext i; by_cases h : d i = -1
        · simp [h]
        · have hi1 : d i = 1 := (hd i).resolve_right h
          have hx : ((Matrix.diagonal d + 1) *ᵥ x.1.ofLp) i = 0 :=
            congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i) x.2
          simp only [Matrix.add_mulVec, Matrix.mulVec_diagonal, Matrix.one_mulVec,
            Pi.add_apply, hi1, one_mul] at hx
          have h2 : (2 : ℂ) * x.1.ofLp i = 0 := by linear_combination hx
          simp only [h, ↓reduceDIte]
          exact ((mul_eq_zero.mp h2).resolve_left (by norm_num)).symm }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_subtype]

end MatrixKreiss

private lemma spectrum_subset_closedBall_of_det_eq_sq {A : Matrix (Fin 2) (Fin 2) ℂ}
    {lam : ℂ} (hlam : ‖lam‖ ≤ 1)
    (hdet : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = (z - lam) ^ 2) :
    ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1 := by
  intro z hz
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det, hdet] at hz
  have h0 : (z - lam) ^ 2 = 0 := by_contra fun hne ↦ hz (Ne.isUnit hne)
  rwa [sub_eq_zero.mp (sq_eq_zero_iff.mp h0)]

/-- Unboundedness of the discrete Kreiss constant on $\overline{\mathbb{D}}$
(, `main.tex` line 207): the Jordan block
$A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ satisfies $\sigma(A) \subseteq
\overline{\mathbb{D}}$ yet $\mathcal{K}(A) = \infty$. -/
theorem exists_spectrum_subset_closedBall_discreteKreiss_eq_top :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) ∧ discreteKreiss A = ⊤ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨A, spectrum_subset_closedBall_of_det_eq_sq (lam := 1) (by simp) fun z ↦ by
    rw [Matrix.det_fin_two]; simp [A]; ring, ?_⟩
  by_contra hne
  let b : ℝ := (discreteKreiss A).toReal
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  let r : ℝ := 1 + (b + 1)⁻¹
  have hr1 : 1 < r := by dsimp [r]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < b + 1)]
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hsub_ne : (r : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr1.ne')
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = j then ((r : ℂ) - 1)⁻¹ else if i = 0 ∧ j = 1 then (((r : ℂ) - 1) ^ 2)⁻¹ else 0
  have hR_inv : ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A)⁻¹ = R :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, R, Matrix.mul_apply, sq, mul_comm] <;> field_simp [hsub_ne]; ring
  let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single 1 (1 : ℂ))
  have he1 : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e1]
    nlinarith [norm_nonneg e1]
  have h01 : ((r - 1) ^ 2)⁻¹ ≤ ‖((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A)⁻¹‖ := by
    have h1 : ‖R 0 1‖ ≤ ‖R.toEuclideanLin e1‖ := by
      have h0 := PiLp.norm_apply_le (R.toEuclideanLin e1) 0
      simpa [e1, Matrix.toLpLin_apply, Matrix.mulVec_single] using h0
    have hR01 : ‖R 0 1‖ = ((r - 1) ^ 2)⁻¹ := by
      simp only [R, Matrix.of_apply, zero_ne_one, ↓reduceIte, and_self, norm_inv, norm_pow]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hr1.le)]
    rw [hR_inv, ← hR01, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact h1.trans
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) R).le_opNorm e1 |>.trans_eq (by rw [he1, mul_one]))
  have hzn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  let z : {z : ℂ // 1 < ‖z‖} := ⟨(r : ℂ), hzn.symm ▸ hr1⟩
  have hle : ENNReal.ofReal ((r - 1)⁻¹) ≤ discreteKreiss A :=
    (ENNReal.ofReal_le_ofReal (by
      change (r - 1)⁻¹ ≤ (‖(r : ℂ)‖ - 1) * _; rw [hzn]
      calc (r - 1)⁻¹ = (r - 1) * ((r - 1) ^ 2)⁻¹ := by field_simp [sub_ne_zero.mpr hr1.ne']
        _ ≤ (r - 1) * ‖((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A)⁻¹‖ :=
            mul_le_mul_of_nonneg_left h01 (sub_nonneg.mpr hr1.le))).trans
      (le_iSup (fun w : {w : ℂ // 1 < ‖w‖} ↦
        ENNReal.ofReal ((‖w.1‖ - 1) * ‖(w.1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A)⁻¹‖)) z)
  have hreal := ENNReal.toReal_mono hne hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have hinv_r : (r - 1)⁻¹ = b + 1 := by dsimp [r]; simp
  linarith

/-- Block-diagonal fundamental symmetry specialization (, `main.tex` line
596): for $J = I_p \oplus (-I_q)$ on $\mathbb{C}^p \oplus \mathbb{C}^q$, $\mathrm{ind}_-(J) = q$,
$\mathrm{ind}_+(J) = p$, and $\mathcal{M}(A) \le e \min\{d(A), 2p + 1, 2q + 1\} \mathcal{K}(A)$
for every $J$-selfadjoint matrix $A$ with $\sigma(A) \subseteq \overline{\mathbb{D}}$. -/
theorem kreiss_block_diag_symm_bound (p q : ℕ)
    (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (hA : IsJSelfadjoint
      (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-1 : Matrix (Fin q) (Fin q) ℂ)) A)
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) :
    let J := Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-1 : Matrix (Fin q) (Fin q) ℂ)
    IsFundamentalSymmetry J ∧ negInertia J = q ∧ posInertia J = p ∧
      maxPowerGrowth A ≤
        ENNReal.ofReal (Real.exp 1 * (min (minpolyDeg A) (min (2 * p + 1) (2 * q + 1)) : ℝ)) *
          discreteKreiss A := by
  intro J
  have hJ_diag : J = Matrix.diagonal (Sum.elim (fun _ : Fin p ↦ (1 : ℂ)) (fun _ : Fin q ↦ -1)) := by
    ext (i | i) (j | j)
    · simp [J, Matrix.one_apply, Matrix.diagonal_apply]
    · simp [J]
    · simp [J]
    · simp only [J, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Sum.inr.injEq, Sum.elim_inr]; split_ifs <;> simp
  have hd : ∀ x : Fin p ⊕ Fin q, Sum.elim (fun _ : Fin p ↦ (1 : ℂ)) (fun _ : Fin q ↦ -1) x = 1 ∨
      Sum.elim (fun _ : Fin p ↦ (1 : ℂ)) (fun _ : Fin q ↦ -1) x = -1 := fun x ↦ by cases x <;> simp
  have hJ : IsFundamentalSymmetry J := hJ_diag ▸ isFundamentalSymmetry_diagonal_pm_one _ hd
  have hneg : negInertia J = q := by
    rw [hJ_diag, negInertia_diagonal_pm_one _ hd,
      show (Finset.univ.filter fun x : Fin p ⊕ Fin q ↦
          Sum.elim (fun _ : Fin p ↦ (1 : ℂ)) (fun _ : Fin q ↦ -1) x = -1) =
        Finset.univ.image Sum.inr by
          ext (i | j) <;> simp [show (1 : ℂ) ≠ -1 by norm_num],
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
  have hpos : posInertia J = p := by
    rw [posInertia_eq_card_sub_of_isFundamentalSymmetry hJ, hneg]; simp
  have hdim : effectiveDim J A = min (minpolyDeg A) (min (2 * p + 1) (2 * q + 1)) := by
    rw [effectiveDim_def, hneg, min_comm (2 * q + 1)]
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_cancel]
  have hbd := kreiss_uniform_bound hJ hA hspec
  rw [hdim] at hbd; push_cast [Nat.cast_min] at hbd
  exact ⟨hJ, hneg, hpos, hbd⟩

/-- Unconditional non-degenerate joint-hypothesis witness on $\mathbb{C}^2$ with
$J = \mathrm{diag}(1, -1)$ and $A = \begin{pmatrix} 1/2 & -1/4 \\ 1/4 & 0 \end{pmatrix}$:
$J$ is a fundamental symmetry with $\mathrm{ind}_-(J) = \mathrm{ind}_+(J) = 1$, $A$ is
$J$-selfadjoint, non-normal ($A^* A \ne A A^*$), has $\sigma(A) \subseteq \overline{\mathbb{D}}$,
and satisfies both `kreiss_pointwise_bound` (at $k = 1$) and `kreiss_uniform_bound`. -/
theorem kreiss_bounds_nonvacuity_witness :
    ∃ (J A : Matrix (Fin 2) (Fin 2) ℂ),
      IsFundamentalSymmetry J ∧ IsJSelfadjoint J A ∧ Aᴴ * A ≠ A * Aᴴ ∧
        negInertia J = 1 ∧ posInertia J = 1 ∧ (∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) ∧
        (ENNReal.ofReal ‖A ^ 1‖ ≤
          ENNReal.ofReal ((effectiveDim J A : ℝ) * (1 + 1 / (1 : ℝ)) ^ 1) * discreteKreiss A) ∧
        (maxPowerGrowth A ≤
          ENNReal.ofReal (Real.exp 1 * (effectiveDim J A : ℝ)) * discreteKreiss A) := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else -1
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (1 / 2 : ℂ) else -(1 / 4 : ℂ))
    else (if j = 0 then (1 / 4 : ℂ) else 0)
  have hd : ∀ i : Fin 2, (if i = 0 then (1 : ℂ) else -1) = 1 ∨
      (if i = 0 then (1 : ℂ) else -1) = -1 := fun i ↦ by fin_cases i <;> simp
  have hJ : IsFundamentalSymmetry J := isFundamentalSymmetry_diagonal_pm_one _ hd
  have hA : IsJSelfadjoint J A := by
    rw [isJSelfadjoint_def]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, A, Matrix.mul_apply, map_ofNat]
  have hnonnorm : Aᴴ * A ≠ A * Aᴴ := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, A,
      Matrix.of_apply] at h01; norm_num at h01
  have hneg : negInertia J = 1 := by
    rw [negInertia_diagonal_pm_one _ hd,
      show (Finset.univ.filter fun i : Fin 2 ↦ (if i = 0 then (1 : ℂ) else -1) = -1) = {1} by
        ext i; fin_cases i <;> simp [show (1 : ℂ) ≠ -1 by norm_num], Finset.card_singleton]
  have hpos : posInertia J = 1 := by
    have h1 := posInertia_eq_card_sub_of_isFundamentalSymmetry hJ; rw [hneg] at h1; simpa using h1
  have hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1 :=
    spectrum_subset_closedBall_of_det_eq_sq (lam := (1 / 4 : ℂ)) (by norm_num) fun z ↦ by
      rw [Matrix.det_fin_two]; simp [A]; ring
  exact ⟨J, A, hJ, hA, hnonnorm, hneg, hpos, hspec,
    by simpa using kreiss_pointwise_bound hJ hA hspec (le_refl 1),
    kreiss_uniform_bound hJ hA hspec⟩

end Papers.arxiv_2608_29823
