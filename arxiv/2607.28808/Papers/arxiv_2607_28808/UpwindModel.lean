module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell, "Spectral Analysis and
   Redistribution Thresholds for Cut-Cell Finite-Volume Methods", arXiv:2607.28808,
   https://arxiv.org/abs/2607.28808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2607_28808.UpwindCharPoly

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# One-Dimensional One-Cut-Cell Upwind Model (`arXiv:2607.28808`, Section 2)

This module formalizes Theorems 2.1–2.3 and Corollary 2.2 of Justo E. Karell, *"Spectral Analysis
and Redistribution Thresholds for Cut-Cell Finite-Volume Methods"* (`arXiv:2607.28808`),
re-exporting the characteristic polynomial and localized root constructions from
`Papers.arxiv_2607_28808.UpwindCharPoly`, in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_28808.localizedEigenvalue`: unique unbounded eigenvalue `mu_u` satisfying
  `mu_u = 1 - lam / alpha + O(alpha ^ (N - 2))` while all other eigenvalues remain bounded.
* `Papers.arxiv_2607_28808.limiting_redistribution_boundary`: uniform small-`alpha` stability for
  `L <= 2 - eps` and instability for `L >= 2 + eps` over compact `K ⊆ (0, ∞)` (`lam = alpha * L`).
* `Papers.arxiv_2607_28808.finiteAlphaCutCellThreshold` and
  `Papers.arxiv_2607_28808.localizedEigenvector`: exact finite-`alpha` crossing `L_*(alpha, N)`
  and geometric decay `O(alpha ^ d_+(c, i))` and `‖v_u - e_c‖_2 = O(alpha)` of the localized mode.
* `Papers.arxiv_2607_28808.concrete_four_cell_unbounded_mode` and
  `Papers.arxiv_2607_28808.concrete_four_cell_threshold_regimes`: concrete `N = 4` benchmark
  instantiations.

## Source correspondence

* Theorem 2.1 (`thm:eigenvalue`, `\eqref{eq:muu}`): `localizedEigenvalue`,
  `localizedEigenvalue_mem_spectrum_and_rootMultiplicity`, `localizedEigenvalue_isBigO`,
  `exists_bound_other_eigenvalues`.
* Corollary 2.2 (`cor:threshold`, `\eqref{eq:muu-fixedL}`, `\eqref{eq:regular-fixedL}`):
  `localizedEigenvalue_fixedL_uniform_bound`, `one_mem_spectrum_cutCellUpwindMatrix`,
  `regular_branches_fixedL_asymptotics`, `limiting_redistribution_boundary`.
* Finite-`alpha` crossing (`\eqref{eq:Lstar-finite-alpha}`) and Theorem 2.3 (`thm:loc1d`,
  `\eqref{eq:loc1d}`): `finiteAlphaCutCellThreshold`,
  `localizedEigenvalue_at_finiteAlphaCutCellThreshold`,
  `finiteAlphaCutCellThreshold_sub_two_isBigO`, `forwardUpwindSteps`, `localizedEigenvector`,
  `cutCellUpwindMatrix_mulVec_localizedEigenvector`, `localizedEigenvector_component_isBigO`,
  `localizedEigenvector_sub_single_norm_isBigO`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix Metric Polynomial Topology
open scoped Asymptotics

namespace Papers.arxiv_2607_28808

private lemma sub_pow_eq {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (a - b) * ∑ j ∈ Finset.range n, a ^ j * b ^ (n - 1 - j) = a ^ n - b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hterm : ∀ j ∈ Finset.range n,
        a ^ j * b ^ (n - j) = b * (a ^ j * b ^ (n - 1 - j)) := fun j hj ↦ by
      have hjlt := Finset.mem_range.mp hj
      rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_left_comm, ih, pow_succ]; ring

/-! ### Section 2.2 (Theorem 2.1): Unique unbounded eigenvalue -/

/-- Localized real eigenvalue `mu_u(alpha, lam) = 1 - lam + lam / q_u(alpha)`. -/
@[expose] def localizedEigenvalue (N : ℕ) (alpha lam : ℝ) : ℝ :=
  1 - lam + lam / localizedRoot N alpha

/-- Definitional equation for `localizedEigenvalue`. -/
theorem localizedEigenvalue_def (N : ℕ) (alpha lam : ℝ) :
    localizedEigenvalue N alpha lam = 1 - lam + lam / localizedRoot N alpha :=
  rfl

@[simp]
theorem coe_localizedEigenvalue (N : ℕ) (alpha lam : ℝ) :
    (localizedEigenvalue N alpha lam : ℂ) =
      eigenvalueOfRoot (alpha : ℂ) (lam : ℂ) (localizedRoot N alpha : ℂ) := by
  simp [localizedEigenvalue_def]

private lemma eigenvalueOfRoot_injective {alpha lam : ℂ} (hlam : lam ≠ 0) :
    Function.Injective (eigenvalueOfRoot alpha lam) := fun q₁ q₂ h ↦ by
  simp only [eigenvalueOfRoot_def, div_eq_mul_inv] at h
  exact inv_injective (mul_left_cancel₀ hlam (by linear_combination h))

/-- For `N ≥ 3` and `0 < lam`, eventually as `alpha → 0+`,
`(localizedEigenvalue N alpha lam : ℂ)` belongs to
`spectrum ℂ ((cutCellUpwindMatrix N c alpha lam).map ofReal)` with characteristic polynomial
root multiplicity `1`. -/
theorem localizedEigenvalue_mem_spectrum_and_rootMultiplicity {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (c : Fin N) {lam : ℝ} (hlam0 : 0 < lam) :
    ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      (localizedEigenvalue N alpha lam : ℂ) ∈
        spectrum ℂ ((cutCellUpwindMatrix N c alpha lam).map Complex.ofReal) ∧
      ((cutCellUpwindMatrix N c alpha lam).map Complex.ofReal).charpoly.rootMultiplicity
        (localizedEigenvalue N alpha lam : ℂ) = 1 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with alpha hα
  have hα' : 0 < alpha ∧ alpha ≤ 1 / 5 := ⟨hα.1, hα.2.le⟩
  set A : Matrix (Fin N) (Fin N) ℂ := (cutCellUpwindMatrix N c alpha lam).map Complex.ofReal
  set P : Polynomial ℂ := upwindCharPoly N (alpha : ℂ)
  have hroots : A.charpoly.roots = P.roots.map (eigenvalueOfRoot alpha lam) :=
    charpoly_roots_cutCellUpwindMatrix (by omega : 2 ≤ N) c hα.1.ne' hlam0.ne'
  have hinj : Function.Injective (eigenvalueOfRoot alpha lam) :=
    eigenvalueOfRoot_injective (Complex.ofReal_ne_zero.mpr hlam0.ne')
  have hcount : A.charpoly.rootMultiplicity (localizedEigenvalue N alpha lam : ℂ) = 1 := by
    rw [← Polynomial.count_roots, hroots, coe_localizedEigenvalue,
      Multiset.count_map_eq_count' (eigenvalueOfRoot alpha lam) P.roots hinj
        (localizedRoot N alpha : ℂ),
      Polynomial.count_roots, (localizedRoot_simple_and_other_roots_away hN hα').1]
  have hrootA : A.charpoly.IsRoot (localizedEigenvalue N alpha lam : ℂ) :=
    (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic A).ne_zero).mp (by omega)
  exact ⟨Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootA, hcount⟩

private lemma localizedEigenvalue_sub_bound {N : ℕ} (hN : 3 ≤ N)
    {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 5) :
    |1 / localizedRoot N alpha + (1 - alpha) / alpha| ≤
      (64 / 27 : ℝ) * (5 / 4 : ℝ) ^ (N + 1) * alpha ^ (N - 2) := by
  obtain ⟨hbound, hneg, _⟩ := localizedRoot_bounds hN hα
  have hqu_ne : localizedRoot N alpha ≠ 0 := by linarith [hα.1]
  have h1a_ne : 1 - alpha ≠ 0 := by linarith
  have hid : 1 / localizedRoot N alpha + (1 - alpha) / alpha =
      (localizedRoot N alpha + alpha / (1 - alpha)) /
        (localizedRoot N alpha * (alpha / (1 - alpha))) := by
    have hα_ne : alpha ≠ 0 := hα.1.ne'; field_simp; ring
  rw [hid, abs_div, abs_mul]
  have hqu_abs : (27 / 32 : ℝ) * alpha ≤ |localizedRoot N alpha| := by
    rw [abs_of_neg (by linarith [hα.1])]; linarith
  have hqt_abs : alpha ≤ |alpha / (1 - alpha)| := by
    rw [abs_of_pos (div_pos hα.1 (by linarith)), le_div_iff₀ (by linarith)]; nlinarith [hα.1]
  have hden : (27 / 32 : ℝ) * alpha ^ 2 ≤ |localizedRoot N alpha| * |alpha / (1 - alpha)| := by
    calc (27 / 32 : ℝ) * alpha ^ 2 = ((27 / 32 : ℝ) * alpha) * alpha := by ring
      _ ≤ |localizedRoot N alpha| * |alpha / (1 - alpha)| :=
          mul_le_mul hqu_abs hqt_abs hα.1.le (abs_nonneg _)
  have hden_pos : 0 < (27 / 32 : ℝ) * alpha ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hα.1)
  calc |localizedRoot N alpha + alpha / (1 - alpha)| /
        (|localizedRoot N alpha| * |alpha / (1 - alpha)|)
      ≤ (2 * (5 / 4 : ℝ) ^ (N + 1) * alpha ^ N) /
          (|localizedRoot N alpha| * |alpha / (1 - alpha)|) :=
        div_le_div_of_nonneg_right hbound (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ (2 * (5 / 4 : ℝ) ^ (N + 1) * alpha ^ N) / ((27 / 32 : ℝ) * alpha ^ 2) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (pow_nonneg hα.1.le N))
          hden_pos hden
    _ = (64 / 27 : ℝ) * (5 / 4 : ℝ) ^ (N + 1) * alpha ^ (N - 2) := by
        have hpow : alpha ^ N = alpha ^ (N - 2) * alpha ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hα_ne : alpha ≠ 0 := hα.1.ne'
        rw [hpow]; field_simp; norm_num

/-- Asymptotic expansion `mu_u(alpha, lam) = 1 - lam / alpha + O(alpha ^ (N - 2))` as
`alpha → 0+`. -/
theorem localizedEigenvalue_isBigO {N : ℕ} (hN : 3 ≤ N) (lam : ℝ) :
    (fun alpha : ℝ ↦ localizedEigenvalue N alpha lam - (1 - lam / alpha)) =O[𝓝[>] 0]
      (fun alpha ↦ alpha ^ (N - 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|lam| * ((64 / 27 : ℝ) * (5 / 4 : ℝ) ^ (N + 1)), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with alpha hα
  have hid : localizedEigenvalue N alpha lam - (1 - lam / alpha) =
      lam * (1 / localizedRoot N alpha + (1 - alpha) / alpha) := by
    rw [localizedEigenvalue_def]; have hα_ne : alpha ≠ 0 := hα.1.ne'; field_simp; ring
  rw [Real.norm_eq_abs, hid, abs_mul, Real.norm_eq_abs, abs_pow, abs_of_pos hα.1, mul_assoc]
  exact mul_le_mul_of_nonneg_left (localizedEigenvalue_sub_bound hN ⟨hα.1, hα.2.le⟩) (abs_nonneg _)

/-- Boundedness of all eigenvalues other than `mu_u` as `alpha → 0+` for fixed `lam ∈ (0, 1]`. -/
theorem exists_bound_other_eigenvalues {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (c : Fin N) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ M > 0, ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      ∀ μ ∈ ((cutCellUpwindMatrix N c alpha lam).map Complex.ofReal).charpoly.roots,
        μ ≠ (localizedEigenvalue N alpha lam : ℂ) → ‖μ‖ ≤ M := by
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with alpha hα
  intro μ hμ hne
  have hroots := charpoly_roots_cutCellUpwindMatrix (by omega : 2 ≤ N) c hα.1.ne' hlam0.ne'
  rw [hroots, Multiset.mem_map] at hμ
  obtain ⟨q, hq, rfl⟩ := hμ
  have hq_ne : q ≠ (localizedRoot N alpha : ℂ) := by
    rintro rfl; exact hne (coe_localizedEigenvalue N alpha lam).symm
  have hq_gt : 1 / 2 < ‖q‖ :=
    norm_gt_half_of_isRoot_upwindCharPoly_ne_of_mem hN ⟨hα.1, hα.2.le⟩ hq hq_ne
  rw [eigenvalueOfRoot_def]
  calc ‖(1 : ℂ) - (lam : ℂ) + (lam : ℂ) / q‖
      ≤ ‖(1 : ℂ) - (lam : ℂ)‖ + ‖(lam : ℂ) / q‖ := norm_add_le _ _
    _ = |1 - lam| + lam / ‖q‖ := by
        rw [show (1 : ℂ) - (lam : ℂ) = ((1 - lam : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hlam0]
    _ ≤ (1 - lam) + lam / (1 / 2) :=
        add_le_add (le_of_eq (abs_of_nonneg (by linarith)))
          (div_le_div_of_nonneg_left hlam0.le (by norm_num) hq_gt.le)
    _ ≤ 2 := by linarith

/-! ### Section 2.2 (Corollary 2.2): Limiting redistribution boundary -/

/-- Uniform `O(alpha ^ (N - 1))` expansion of the localized branch `mu_u(alpha, alpha * L)`
when `L` ranges over a compact subset `K ⊆ (0, ∞)`. -/
theorem localizedEigenvalue_fixedL_uniform_bound {N : ℕ} (hN : 3 ≤ N)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C > 0, ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      ∀ L ∈ K, ‖localizedEigenvalue N alpha (alpha * L) - (1 - L)‖ ≤ C * alpha ^ (N - 1) := by
  obtain ⟨R, _, hKR⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨R * ((64 / 27 : ℝ) * (5 / 4 : ℝ) ^ (N + 1)), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with alpha hα
  intro L hL
  have hL_le : |L| ≤ R := by simpa [Real.norm_eq_abs] using hKR L hL
  have hid : localizedEigenvalue N alpha (alpha * L) - (1 - L) =
      alpha * L * (1 / localizedRoot N alpha + (1 - alpha) / alpha) := by
    rw [localizedEigenvalue_def]; have hα_ne : alpha ≠ 0 := hα.1.ne'; field_simp; ring
  rw [Real.norm_eq_abs, hid, abs_mul, abs_mul, abs_of_pos hα.1]
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  calc alpha * |L| * |1 / localizedRoot N alpha + (1 - alpha) / alpha|
      ≤ (alpha * R) * ((64 / 27 : ℝ) * (5 / 4 : ℝ) ^ (N + 1) * alpha ^ (N - 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL_le hα.1.le)
          (localizedEigenvalue_sub_bound hN ⟨hα.1, hα.2.le⟩) (abs_nonneg _)
          (mul_nonneg hα.1.le (by positivity))
    _ = R * ((64 / 27 : ℝ) * (5 / 4 : ℝ) ^ (N + 1)) * alpha ^ (N - 1) := by
        rw [hN1, pow_succ]; ring

/-- Conservation eigenvalue `1` is always in the spectrum of
`(cutCellUpwindMatrix N c alpha lam).map ofReal`. -/
theorem one_mem_spectrum_cutCellUpwindMatrix (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ) :
    (1 : ℂ) ∈ spectrum ℂ ((cutCellUpwindMatrix N c alpha lam).map Complex.ofReal) := by
  set A : Matrix (Fin N) (Fin N) ℂ := (cutCellUpwindMatrix N c alpha lam).map Complex.ofReal
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ ↦ 1, fun h ↦ by have h0 := congrFun h 0; simp at h0, funext fun i ↦ ?_⟩
  have hconst := congrArg (fun v : Fin N → ℝ ↦ (v i : ℂ))
    (cutCellUpwindMatrix_mulVec_const N c alpha lam 1)
  simp only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one, Complex.ofReal_sum]
    at hconst
  rw [Matrix.mulVec, dotProduct]
  simp only [mul_one, Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply, sub_eq_zero]
  simpa [A, Matrix.mulVec, dotProduct, ← Complex.ofReal_sum] using hconst.symm

private lemma norm_sq_one_add_mul_lt_one {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (hre : 2 * z.re + β * ‖z‖ ^ 2 < 0) :
    ‖(1 : ℂ) + (β : ℂ) * z‖ ^ 2 < 1 := by
  have hsq : ‖(1 : ℂ) + (β : ℂ) * z‖ ^ 2 = 1 + β * (2 * z.re + β * ‖z‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add]
    ring
  rw [hsq]; nlinarith

private lemma re_inv_sub_one_neg_of_pow_eq_one_ne_one {m : ℕ} (hm : 1 ≤ m) {q : ℂ}
    (hqpow : q ^ m = 1) (hq1 : q ≠ 1) :
    q ≠ 0 ∧ q.re < 1 ∧ (q⁻¹ - 1).re = q.re - 1 := by
  have hq0 : q ≠ 0 := by
    rintro rfl; rw [zero_pow (Nat.ne_of_gt hm)] at hqpow; exact zero_ne_one hqpow
  have hnorm : ‖q‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.ne_of_gt hm)).mp
      (by rw [← norm_pow, hqpow, norm_one])
  have hsq : q.re ^ 2 + q.im ^ 2 = 1 := by
    have h := Complex.sq_norm q; rw [hnorm, one_pow, Complex.normSq_apply] at h; nlinarith
  have hre_lt : q.re < 1 := by
    by_contra! hge
    have hre1 : q.re = 1 := le_antisymm (by nlinarith [sq_nonneg q.im]) hge
    have him0 : q.im = 0 := by nlinarith [hre1]
    exact hq1 (Complex.ext hre1 him0)
  have hinv : q⁻¹ = starRingEnd ℂ q := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp
  exact ⟨hq0, hre_lt, by rw [hinv]; simp⟩

private lemma regular_branch_local_bound {N : ℕ} (hN : 3 ≤ N) {q_k : ℂ}
    (hqpow : q_k ^ (N - 1) = 1) (hq1 : q_k ≠ 1) {K : Set ℝ} (hK : IsCompact K)
    (hKpos : K ⊆ Set.Ioi (0 : ℝ)) :
    ∃ δ > 0, δ ≤ 1 / 4 ∧ ∃ C > 0, ∃ α₀ > 0,
      ∀ alpha : ℝ, 0 < alpha → alpha < α₀ →
        ∀ q : ℂ, (upwindCharPoly N (alpha : ℂ)).IsRoot q → q ∈ ball q_k δ →
          (∀ L ∈ K,
            ‖eigenvalueOfRoot alpha (alpha * L) q - (1 + (alpha * L : ℂ) * (q_k⁻¹ - 1))‖ ≤
              C * alpha ^ 2 ∧
            ‖eigenvalueOfRoot alpha (alpha * L) q‖ ^ 2 < 1) := by
  have hN1_pos : 1 ≤ N - 1 := by omega
  have hN1_ne : N - 1 ≠ 0 := by omega
  obtain ⟨hq0, hre_lt, hre_inv⟩ := re_inv_sub_one_neg_of_pow_eq_one_ne_one hN1_pos hqpow hq1
  have hqnorm : ‖q_k‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg q_k) hN1_ne).mp (by rw [← norm_pow, hqpow, norm_one])
  let S : ℂ → ℂ := fun q ↦ ∑ j ∈ Finset.range (N - 1), q ^ j * q_k ^ (N - 2 - j)
  have hS_at : S q_k = ((N - 1 : ℕ) : ℂ) * q_k ^ (N - 2) := by
    simp only [S]
    have hterm : ∀ j ∈ Finset.range (N - 1), q_k ^ j * q_k ^ (N - 2 - j) = q_k ^ (N - 2) :=
      fun j hj ↦ by
        have hjlt := Finset.mem_range.mp hj
        have hsub : j + (N - 2 - j) = N - 2 := by omega
        rw [← pow_add, hsub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hS_norm : ‖S q_k‖ = (N - 1 : ℝ) := by
    rw [hS_at, norm_mul, norm_pow, hqnorm, one_pow, mul_one, Complex.norm_natCast]
    simp [Nat.cast_sub (by omega : 1 ≤ N)]
  have hS_cont_all : Continuous S := by
    suffices ∀ s : Finset ℕ, Continuous (fun q : ℂ ↦ ∑ j ∈ s, q ^ j * q_k ^ (N - 2 - j)) from
      this (Finset.range (N - 1))
    intro s
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_pow a).mul continuous_const).add ih
  have hS_gt : (1 : ℝ) < ‖S q_k‖ := by
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    rw [hS_norm]; linarith
  have hS_ev : ∀ᶠ q in 𝓝 q_k, (1 : ℝ) ≤ ‖S q‖ :=
    (continuousAt_const.eventually_lt hS_cont_all.continuousAt.norm hS_gt).mono fun _ h ↦ h.le
  let g : ℂ → ℂ := fun q ↦ q⁻¹ - 1
  have hg_cont : ContinuousAt g q_k := (continuousAt_id.inv₀ hq0).sub continuousAt_const
  have hg_re_lt : 2 * (g q_k).re < q_k.re - 1 := by
    rw [show (g q_k).re = q_k.re - 1 from hre_inv]; linarith
  have hcont_re : ContinuousAt (fun q : ℂ ↦ 2 * (g q).re) q_k :=
    continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hg_cont)
  have hg_re_ev : ∀ᶠ q in 𝓝 q_k, 2 * (g q).re ≤ q_k.re - 1 :=
    (hcont_re.eventually_lt continuousAt_const hg_re_lt).mono fun _ h ↦ h.le
  have hg_norm_ev : ∀ᶠ q in 𝓝 q_k, ‖g q‖ ≤ ‖g q_k‖ + 1 :=
    (hg_cont.norm.eventually_lt continuousAt_const (by linarith)).mono fun _ h ↦ h.le
  obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff.mp (hS_ev.and (hg_re_ev.and hg_norm_ev))
  let δ' : ℝ := min δ (1 / 4)
  obtain ⟨R, _, hKR⟩ := hK.isBounded.exists_pos_norm_le
  let M_g : ℝ := ‖g q_k‖ + 1
  let α₀ : ℝ := (1 - q_k.re) / (2 * R * M_g ^ 2)
  have hα₀_pos : 0 < α₀ := by have h1q : 0 < 1 - q_k.re := sub_pos.mpr hre_lt; positivity
  refine ⟨δ', lt_min hδpos (by norm_num), min_le_right _ _, 12 * R, by positivity, α₀, hα₀_pos, ?_⟩
  intro alpha hαpos hαlt q hqroot hqball L hL
  obtain ⟨hSq, hgre, hgnorm⟩ := hδball (Metric.mem_ball.mp
    ((ball_subset_ball (min_le_left _ _)) hqball))
  have hlt14 : ‖q - q_k‖ < 1 / 4 := (mem_ball_iff_norm.mp hqball).trans_le (min_le_right _ _)
  have hq_ge_half : 1 / 2 ≤ ‖q‖ := by
    have htri : ‖q_k‖ ≤ ‖q‖ + ‖q - q_k‖ := by
      calc ‖q_k‖ = ‖q - (q - q_k)‖ := by congr 1; ring
        _ ≤ ‖q‖ + ‖q - q_k‖ := norm_sub_le _ _
    linarith
  have hq_le_two : ‖q‖ ≤ 2 := by
    calc ‖q‖ = ‖q_k + (q - q_k)‖ := by congr 1; ring
      _ ≤ ‖q_k‖ + ‖q - q_k‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hfac : q * (q - q_k) * S q = (alpha : ℂ) * (1 - q) := by
    have hsub_pow : (q - q_k) * S q = q ^ (N - 1) - q_k ^ (N - 1) := sub_pow_eq q q_k (N - 1)
    have hqN : q ^ N = q * q ^ (N - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]
    have hroot : q ^ N - (1 - (alpha : ℂ)) * q - (alpha : ℂ) = 0 := by
      simpa [Polynomial.IsRoot.def] using hqroot
    rw [hqpow] at hsub_pow
    calc q * (q - q_k) * S q = q * ((q - q_k) * S q) := by ring
      _ = q * (q ^ (N - 1) - 1) := by rw [hsub_pow]
      _ = q ^ N - q := by rw [hqN]; ring
      _ = (alpha : ℂ) * (1 - q) := by linear_combination hroot
  have hq_sub_le : ‖q - q_k‖ ≤ 6 * alpha := by
    have hnorm_fac : ‖q‖ * ‖q - q_k‖ * ‖S q‖ = alpha * ‖1 - q‖ := by
      rw [← norm_mul, ← norm_mul, hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hαpos]
    have h1q : ‖1 - q‖ ≤ 3 := by
      calc ‖(1 : ℂ) - q‖ ≤ ‖(1 : ℂ)‖ + ‖q‖ := norm_sub_le _ _
        _ = 1 + ‖q‖ := by simp
        _ ≤ 3 := by linarith
    have hden_pos : 0 < ‖q‖ * ‖S q‖ := by positivity
    rw [show ‖q‖ * ‖q - q_k‖ * ‖S q‖ = ‖q - q_k‖ * (‖q‖ * ‖S q‖) by ring] at hnorm_fac
    calc ‖q - q_k‖ = (alpha * ‖1 - q‖) / (‖q‖ * ‖S q‖) := (eq_div_iff hden_pos.ne').mpr hnorm_fac
      _ ≤ (alpha * 3) / (‖q‖ * ‖S q‖) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1q hαpos.le) hden_pos.le
      _ ≤ (alpha * 3) / ((1 / 2 : ℝ) * 1) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num)
            (mul_le_mul hq_ge_half hSq (by positivity) (by positivity))
      _ = 6 * alpha := by ring
  have hLpos : 0 < L := hKpos hL
  have hLle : L ≤ R := by simpa [Real.norm_eq_abs, abs_of_pos hLpos] using hKR L hL
  have hq0' : q ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨?_, ?_⟩
  · have hid : eigenvalueOfRoot alpha (alpha * L) q - (1 + (alpha * L : ℂ) * (q_k⁻¹ - 1)) =
        (alpha * L : ℂ) * ((q_k - q) / (q * q_k)) := by
      simp only [eigenvalueOfRoot_def]; field_simp; ring
    rw [hid, norm_mul, norm_mul, norm_div, norm_mul, hqnorm, mul_one, norm_sub_rev,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hαpos, abs_of_pos hLpos]
    have hdiv_le : ‖q - q_k‖ / ‖q‖ ≤ (6 * alpha) / (1 / 2) :=
      (div_le_div_of_nonneg_right hq_sub_le (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hq_ge_half)
    calc alpha * L * (‖q - q_k‖ / ‖q‖)
        ≤ (alpha * R) * ((6 * alpha) / (1 / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLle hαpos.le) hdiv_le (by positivity)
            (by positivity)
      _ = 12 * R * alpha ^ 2 := by ring
  · have hrew : eigenvalueOfRoot alpha (alpha * L) q =
        (1 : ℂ) + ((alpha * L : ℝ) : ℂ) * g q := by
      simp only [eigenvalueOfRoot_def, g]; push_cast; ring
    rw [hrew]
    refine norm_sq_one_add_mul_lt_one (mul_pos hαpos hLpos) ?_
    have hprod_le : (alpha * L) * ‖g q‖ ^ 2 ≤ (alpha * R) * M_g ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hLle hαpos.le)
        (pow_le_pow_left₀ (norm_nonneg _) hgnorm 2) (by positivity) (by positivity)
    have hlt_half : (alpha * R) * M_g ^ 2 < (1 - q_k.re) / 2 := by
      have hpos_den : 0 < 2 * R * M_g ^ 2 := by positivity
      linarith [(lt_div_iff₀ hpos_den).mp hαlt]
    linarith

private lemma charpoly_limit_family_hypotheses {N : ℕ} (hN : 3 ≤ N) :
    (∀ i ≤ N, ContinuousAt (fun alpha : ℝ ↦ (upwindCharPoly N (alpha : ℂ)).coeff i) 0) ∧
      (∀ᶠ alpha : ℝ in 𝓝 0, (upwindCharPoly N (alpha : ℂ)).degree = N) := by
  refine ⟨fun i _ ↦ Continuous.continuousAt ?_, Eventually.of_forall fun alpha ↦ ?_⟩
  · simp only [upwindCharPoly_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    continuity
  · obtain ⟨hmon, hdeg⟩ := upwindCharPoly_monic_and_natDegree (by omega : 2 ≤ N) (alpha : ℂ)
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]

private lemma upwindCharPoly_zero_roots {N : ℕ} (hN : 3 ≤ N) :
    upwindCharPoly N 0 ≠ 0 ∧
      (∀ z : ℂ, z ∈ (upwindCharPoly N 0).roots ↔ z = 0 ∨ z ^ (N - 1) = 1) ∧
      (upwindCharPoly N 0).rootMultiplicity 1 = 1 := by
  obtain ⟨hmon, _⟩ := upwindCharPoly_monic_and_natDegree (by omega : 2 ≤ N) 0
  have hne : upwindCharPoly N 0 ≠ 0 := hmon.ne_zero
  refine ⟨hne, fun z ↦ ?_, ?_⟩
  · rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, upwindCharPoly_eval]
    have hpow : z ^ N = z * z ^ (N - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]
    rw [show z ^ N - (1 - (0 : ℂ)) * z - 0 = z * (z ^ (N - 1) - 1) by rw [hpow]; ring,
      mul_eq_zero, sub_eq_zero]
  · let q₀ : Polynomial ℂ := Polynomial.X * ∑ j ∈ Finset.range (N - 1), Polynomial.X ^ j
    have hfac : upwindCharPoly N 0 = (Polynomial.X - Polynomial.C 1) * q₀ := by
      have hgeom := sub_pow_eq Polynomial.X (1 : Polynomial ℂ) (N - 1)
      rw [one_pow] at hgeom
      have hX : (Polynomial.X : Polynomial ℂ) ^ N =
          Polynomial.X * (Polynomial.X : Polynomial ℂ) ^ (N - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]
      calc upwindCharPoly N 0 = Polynomial.X ^ N - Polynomial.X := by simp [upwindCharPoly_def]
        _ = Polynomial.X * (Polynomial.X ^ (N - 1) - 1) := by rw [hX]; ring
        _ = (Polynomial.X - Polynomial.C 1) * q₀ := by
            rw [← hgeom]; simp only [q₀, Polynomial.C_1, one_pow, mul_one]; ring
    have hq₀_eval : q₀.eval 1 ≠ 0 := by
      have hN1 : N - 1 ≠ 0 := by omega
      have hcast : ((N - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN1
      simpa [q₀] using hcast
    have hq₀_ne : q₀ ≠ 0 := fun h ↦ hq₀_eval (by simp [h])
    rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) hq₀_ne),
      Polynomial.rootMultiplicity_eq_zero hq₀_eval, add_zero, Polynomial.rootMultiplicity_X_sub_C]
    simp

private lemma exists_finset_half_min_dist (S : Finset ℂ) :
    ∃ r > 0, ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * r ≤ ‖z - w‖ := by
  classical
  let D : Finset ℝ := S.offDiag.image fun p ↦ ‖p.1 - p.2‖
  by_cases hD : D.Nonempty
  · refine ⟨D.min' hD / 2, ?_, fun z hz w hw hzw ↦ ?_⟩
    · obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
      rw [← hpeq]; exact half_pos (norm_sub_pos_iff.mpr (Finset.mem_offDiag.mp hp).2.2)
    · linarith [Finset.min'_le D _ (Finset.mem_image.mpr
        ⟨(z, w), Finset.mem_offDiag.mpr ⟨hz, hw, hzw⟩, rfl⟩)]
  · refine ⟨1, by norm_num, fun z hz w hw hzw ↦ ?_⟩
    exact False.elim (hD ⟨‖z - w‖, Finset.mem_image.mpr
      ⟨(z, w), Finset.mem_offDiag.mpr ⟨hz, hw, hzw⟩, rfl⟩⟩)

/-- Branchwise `O(alpha ^ 2)` asymptotics and unit-disc bound for each non-constant regular
branch `q_k ^ (N - 1) = 1`, `q_k ≠ 1`, uniformly for `L ∈ K` (`K ⊆ (0, ∞)` compact). -/
theorem regular_branches_fixedL_asymptotics {N : ℕ} (hN : 3 ≤ N)
    {K : Set ℝ} (hK : IsCompact K) (hKpos : K ⊆ Set.Ioi (0 : ℝ))
    {q_k : ℂ} (hqpow : q_k ^ (N - 1) = 1) (hq1 : q_k ≠ 1) :
    ∃ δ > 0, ∃ C > 0, ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      ∃! q ∈ (upwindCharPoly N (alpha : ℂ)).roots,
        q ∈ ball q_k δ ∧
          ∀ L ∈ K,
            ‖eigenvalueOfRoot alpha (alpha * L) q - (1 + (alpha * L : ℂ) * (q_k⁻¹ - 1))‖ ≤
              C * alpha ^ 2 ∧
            ‖eigenvalueOfRoot alpha (alpha * L) q‖ ^ 2 < 1 := by
  classical
  have hN1_ne : N - 1 ≠ 0 := by omega
  obtain ⟨hP0_ne, hP0_roots, _⟩ := upwindCharPoly_zero_roots hN
  obtain ⟨δ_loc, hδ_loc_pos, _, C, hCpos, α₀, hα₀_pos, hloc⟩ :=
    regular_branch_local_bound hN hqpow hq1 hK hKpos
  obtain ⟨r_sep, hr_sep_pos, hsep⟩ :=
    exists_finset_half_min_dist (upwindCharPoly N 0).roots.toFinset
  let δ := min δ_loc r_sep
  have hδpos : 0 < δ := lt_min hδ_loc_pos hr_sep_pos
  have hsep_δ : ∀ z ∈ (upwindCharPoly N 0).roots, ∀ w ∈ (upwindCharPoly N 0).roots,
      z ≠ w → 2 * δ ≤ ‖z - w‖ := fun z hz w hw hzw ↦ by
    linarith [hsep z (Multiset.mem_toFinset.mpr hz) w (Multiset.mem_toFinset.mpr hw) hzw,
      min_le_right δ_loc r_sep]
  obtain ⟨hF, hdeg⟩ := charpoly_limit_family_hypotheses hN
  have hrel : ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      (upwindCharPoly N 0).roots.Rel (fun z w ↦ ‖z - w‖ < δ)
        (upwindCharPoly N (alpha : ℂ)).roots :=
    (Polynomial.eventually_rel_roots_norm_sub_lt hF hdeg hδpos).filter_mono nhdsWithin_le_nhds
  refine ⟨δ, hδpos, C, hCpos, ?_⟩
  filter_upwards [hrel, Ioo_mem_nhdsGT hα₀_pos] with alpha hrel_α hα
  have hcount := ((Polynomial.rel_roots_iff_countP_roots_mem_ball hsep_δ).mp hrel_α).1
  have hqk_mem0 : q_k ∈ (upwindCharPoly N 0).roots := (hP0_roots q_k).2 (Or.inr hqpow)
  have hmult_qk : (upwindCharPoly N 0).rootMultiplicity q_k = 1 := by
    have hq_ne0 : q_k ≠ 0 := by
      rintro rfl; rw [zero_pow hN1_ne] at hqpow; exact zero_ne_one hqpow
    let S_poly : Polynomial ℂ :=
      ∑ j ∈ Finset.range (N - 1), Polynomial.X ^ j * Polynomial.C (q_k ^ (N - 2 - j))
    have hfac_qk :
        upwindCharPoly N 0 = (Polynomial.X - Polynomial.C q_k) * (Polynomial.X * S_poly) := by
      have hgeom := sub_pow_eq Polynomial.X (Polynomial.C q_k) (N - 1)
      have hCpow : Polynomial.C q_k ^ (N - 1) = 1 := by rw [← map_pow, hqpow, map_one]
      have hS_rew : (∑ j ∈ Finset.range (N - 1),
          Polynomial.X ^ j * Polynomial.C q_k ^ (N - 1 - 1 - j)) = S_poly := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show N - 1 - 1 - j = N - 2 - j by omega, map_pow]
      rw [hCpow, hS_rew] at hgeom
      have hX : (Polynomial.X : Polynomial ℂ) ^ N =
          Polynomial.X * (Polynomial.X : Polynomial ℂ) ^ (N - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]
      calc upwindCharPoly N 0 = Polynomial.X ^ N - Polynomial.X := by simp [upwindCharPoly_def]
        _ = Polynomial.X * (Polynomial.X ^ (N - 1) - 1) := by rw [hX]; ring
        _ = (Polynomial.X - Polynomial.C q_k) * (Polynomial.X * S_poly) := by
            rw [← hgeom]; ring
    have hS_eval : (Polynomial.X * S_poly).eval q_k ≠ 0 := by
      have hsum_qk : (∑ j ∈ Finset.range (N - 1), q_k ^ j * q_k ^ (N - 2 - j)) =
          ((N - 1 : ℕ) : ℂ) * q_k ^ (N - 2) := by
        have hterm : ∀ j ∈ Finset.range (N - 1), q_k ^ j * q_k ^ (N - 2 - j) = q_k ^ (N - 2) :=
          fun j hj ↦ by
            have hjlt := Finset.mem_range.mp hj
            rw [← pow_add, show j + (N - 2 - j) = N - 2 by omega]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hS_ev : S_poly.eval q_k = ((N - 1 : ℕ) : ℂ) * q_k ^ (N - 2) := by
        rw [← Polynomial.coe_evalRingHom]
        simpa [S_poly] using hsum_qk
      rw [Polynomial.eval_mul, Polynomial.eval_X, hS_ev]
      have hN1_cast : ((N - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN1_ne
      exact mul_ne_zero hq_ne0 (mul_ne_zero hN1_cast (pow_ne_zero _ hq_ne0))
    have hXS_ne : Polynomial.X * S_poly ≠ 0 := fun h ↦ hS_eval (by simp [h])
    rw [hfac_qk, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero q_k) hXS_ne),
      Polynomial.rootMultiplicity_eq_zero hS_eval, add_zero, Polynomial.rootMultiplicity_X_sub_C]
    simp
  have hfilt_card : ((upwindCharPoly N (alpha : ℂ)).roots.filter (· ∈ ball q_k δ)).card = 1 := by
    rw [← Multiset.countP_eq_card_filter]; exact (hcount q_k hqk_mem0).trans hmult_qk
  obtain ⟨q, hq_eq⟩ := Multiset.card_eq_one.mp hfilt_card
  have hq_mem_filt : q ∈ (upwindCharPoly N (alpha : ℂ)).roots.filter (· ∈ ball q_k δ) := by
    rw [hq_eq]; exact Multiset.mem_singleton_self q
  obtain ⟨hq_roots, hq_ball⟩ := Multiset.mem_filter.mp hq_mem_filt
  obtain ⟨hPmonic, _⟩ := upwindCharPoly_monic_and_natDegree (by omega : 2 ≤ N) (alpha : ℂ)
  have hq_isRoot : (upwindCharPoly N (alpha : ℂ)).IsRoot q :=
    (Polynomial.mem_roots hPmonic.ne_zero).mp hq_roots
  refine ⟨q, ⟨hq_roots, hq_ball, hloc alpha hα.1 hα.2 q hq_isRoot
    ((ball_subset_ball (min_le_left _ _)) hq_ball)⟩, fun q' ⟨hq'_roots, hq'_ball, _⟩ ↦ ?_⟩
  exact Multiset.mem_singleton.mp (hq_eq ▸ Multiset.mem_filter.mpr ⟨hq'_roots, hq'_ball⟩)

private lemma other_eigenvalues_norm_sq_lt_one_fixedL {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (c : Fin N) {K : Set ℝ} (hK : IsCompact K) (hKpos : K ⊆ Set.Ioi (0 : ℝ)) :
    ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      ∀ L ∈ K,
        ∀ μ ∈ ((cutCellUpwindMatrix N c alpha (alpha * L)).map Complex.ofReal).charpoly.roots,
          μ ≠ (localizedEigenvalue N alpha (alpha * L) : ℂ) →
          μ ≠ 1 → ‖μ‖ ^ 2 < 1 := by
  classical
  obtain ⟨hP0_ne, hP0_roots, hP0_mult1⟩ := upwindCharPoly_zero_roots hN
  let S₀ : Finset ℂ := (upwindCharPoly N 0).roots.toFinset
  have h1_mem0 : (1 : ℂ) ∈ S₀ :=
    Multiset.mem_toFinset.mpr ((hP0_roots 1).2 (Or.inr (one_pow _)))
  have hS₀_ne : S₀.Nonempty := ⟨1, h1_mem0⟩
  have hspec : ∀ z : ℂ, ∃ δ > 0, ∃ α₀ > 0,
      (z ≠ 0 → z ≠ 1 → z ∈ S₀ →
        ∀ alpha : ℝ, 0 < alpha → alpha < α₀ →
          ∀ q : ℂ, (upwindCharPoly N (alpha : ℂ)).IsRoot q → q ∈ ball z δ →
            ∀ L ∈ K, ‖eigenvalueOfRoot alpha (alpha * L) q‖ ^ 2 < 1) := by
    intro z
    by_cases hz0 : z = 0
    · exact ⟨1 / 4, by norm_num, 1 / 16, by norm_num, fun h ↦ absurd hz0 h⟩
    · by_cases hz1 : z = 1
      · exact ⟨1 / 4, by norm_num, 1 / 16, by norm_num, fun _ h ↦ absurd hz1 h⟩
      · by_cases hzS : z ∈ S₀
        · have hzpow : z ^ (N - 1) = 1 :=
            ((hP0_roots z).1 (Multiset.mem_toFinset.mp hzS)).resolve_left hz0
          obtain ⟨δ, hδpos, _, _, _, α₀, hα₀_pos, hloc⟩ :=
            regular_branch_local_bound hN hzpow hz1 hK hKpos
          exact ⟨δ, hδpos, α₀, hα₀_pos, fun _ _ _ alpha hα0 hαlt q hqroot hqball L hL ↦
            (hloc alpha hα0 hαlt q hqroot hqball L hL).2⟩
        · exact ⟨1 / 4, by norm_num, 1 / 16, by norm_num, fun _ _ h ↦ absurd h hzS⟩
  let r_fn : ℂ → ℝ := fun z ↦ min (1 / 4) (Classical.choose (hspec z))
  let α₀_fn : ℂ → ℝ := fun z ↦ Classical.choose (Classical.choose_spec (hspec z)).2
  have hr_pos : ∀ z ∈ S₀, 0 < r_fn z := fun z _ ↦
    lt_min (by norm_num) (Classical.choose_spec (hspec z)).1
  have hα₀_pos : ∀ z ∈ S₀, 0 < α₀_fn z := fun z _ ↦
    (Classical.choose_spec (Classical.choose_spec (hspec z)).2).1
  obtain ⟨r_sep, hr_sep_pos, hsep⟩ := exists_finset_half_min_dist S₀
  let ε : ℝ := min r_sep (S₀.inf' hS₀_ne r_fn)
  have hεpos : 0 < ε := lt_min hr_sep_pos ((Finset.lt_inf'_iff hS₀_ne).mpr hr_pos)
  let α_max : ℝ := min (1 / 16) (S₀.inf' hS₀_ne α₀_fn)
  have hα_max_pos : 0 < α_max := lt_min (by norm_num) ((Finset.lt_inf'_iff hS₀_ne).mpr hα₀_pos)
  have hsep_ε : ∀ z ∈ (upwindCharPoly N 0).roots, ∀ w ∈ (upwindCharPoly N 0).roots,
      z ≠ w → 2 * ε ≤ ‖z - w‖ := fun z hz w hw hzw ↦ by
    linarith [hsep z (Multiset.mem_toFinset.mpr hz) w (Multiset.mem_toFinset.mpr hw) hzw,
      min_le_right r_sep (S₀.inf' hS₀_ne r_fn), min_le_left r_sep (S₀.inf' hS₀_ne r_fn)]
  obtain ⟨hF, hdeg⟩ := charpoly_limit_family_hypotheses hN
  have hrel : ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      (upwindCharPoly N 0).roots.Rel (fun z w ↦ ‖z - w‖ < ε)
        (upwindCharPoly N (alpha : ℂ)).roots :=
    (Polynomial.eventually_rel_roots_norm_sub_lt hF hdeg hεpos).filter_mono nhdsWithin_le_nhds
  filter_upwards [hrel, Ioo_mem_nhdsGT hα_max_pos] with alpha hrel_α hα
  obtain ⟨hcount, hex⟩ := (Polynomial.rel_roots_iff_countP_roots_mem_ball hsep_ε).mp hrel_α
  intro L hL μ hμ hne_u hne_1
  have hLpos : 0 < L := hKpos hL
  have hα_16 : alpha ≤ 1 / 16 := hα.2.le.trans (min_le_left _ _)
  have hroots := charpoly_roots_cutCellUpwindMatrix (by omega : 2 ≤ N) c
    hα.1.ne' (mul_pos hα.1 hLpos).ne'
  rw [hroots, Multiset.mem_map] at hμ
  obtain ⟨q, hq_mem, rfl⟩ := hμ
  have hq_neu : q ≠ (localizedRoot N alpha : ℂ) := by
    rintro rfl; exact hne_u (coe_localizedEigenvalue N alpha (alpha * L)).symm
  have hq_ne1 : q ≠ 1 := by rintro rfl; exact hne_1 (eigenvalueOfRoot_one _ _)
  obtain ⟨z, hz_mem0, hqz⟩ := hex q hq_mem
  have hzS : z ∈ S₀ := Multiset.mem_toFinset.mpr hz_mem0
  have hε_le_r : ε ≤ r_fn z := (min_le_right _ _).trans (Finset.inf'_le _ hzS)
  by_cases hz0 : z = 0
  · subst hz0
    have hq_lt : ‖q‖ < 1 / 4 := by
      have h1 : ‖q - 0‖ < ε := hqz
      have h2 : r_fn 0 ≤ 1 / 4 := min_le_left _ _
      rw [sub_zero] at h1; linarith
    linarith [norm_gt_half_of_isRoot_upwindCharPoly_ne_of_mem hN ⟨hα.1, hα_16⟩ hq_mem hq_neu]
  · by_cases hz1 : z = 1
    · subst hz1
      obtain ⟨hPmonic, _⟩ := upwindCharPoly_monic_and_natDegree (by omega : 2 ≤ N) (alpha : ℂ)
      have h1_mem_α : (1 : ℂ) ∈ (upwindCharPoly N (alpha : ℂ)).roots :=
        (Polynomial.mem_roots hPmonic.ne_zero).mpr (isRoot_upwindCharPoly_one N (alpha : ℂ))
      have hfilt : ((upwindCharPoly N (alpha : ℂ)).roots.filter
          (· ∈ ball (1 : ℂ) ε)).card = 1 := by
        rw [← Multiset.countP_eq_card_filter]; exact (hcount 1 hz_mem0).trans hP0_mult1
      obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hfilt
      have h1w : (1 : ℂ) = w :=
        Multiset.mem_singleton.mp (hw ▸ Multiset.mem_filter.mpr ⟨h1_mem_α, mem_ball_self hεpos⟩)
      have hqw : q = w :=
        Multiset.mem_singleton.mp (hw ▸ Multiset.mem_filter.mpr ⟨hq_mem, mem_ball_iff_norm.mpr hqz⟩)
      exact False.elim (hq_ne1 (hqw.trans h1w.symm))
    · obtain ⟨hPmonic, _⟩ := upwindCharPoly_monic_and_natDegree (by omega : 2 ≤ N) (alpha : ℂ)
      have hq_isRoot : (upwindCharPoly N (alpha : ℂ)).IsRoot q :=
        (Polynomial.mem_roots hPmonic.ne_zero).mp hq_mem
      have hq_ball : q ∈ ball z (Classical.choose (hspec z)) :=
        mem_ball_iff_norm.mpr (hqz.trans_le (hε_le_r.trans (min_le_right _ _)))
      have hα_lt : alpha < α₀_fn z :=
        hα.2.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ hzS))
      simpa only [Complex.ofReal_mul] using
        (Classical.choose_spec (Classical.choose_spec (hspec z)).2).2
          hz0 hz1 hzS alpha hα.1 hα_lt q hq_isRoot hq_ball L hL

/-- Limiting redistribution boundary: for `N ≥ 3`, `c : Fin N`, a compact set `K ⊆ (0, ∞)`, and
`eps > 0`, for all sufficiently small `alpha > 0`:
1. whenever `L ∈ K` and `L ≤ 2 - eps`, every eigenvalue `mu` of
   `(cutCellUpwindMatrix N c alpha (alpha * L)).map ofReal` satisfies `‖mu‖ ≤ 1`;
2. whenever `L ∈ K` and `2 + eps ≤ L`, `(localizedEigenvalue N alpha (alpha * L) : ℂ)` belongs to
   `spectrum ℂ ((cutCellUpwindMatrix N c alpha (alpha * L)).map ofReal)` and satisfies
   `1 < ‖(localizedEigenvalue N alpha (alpha * L) : ℂ)‖`. -/
theorem limiting_redistribution_boundary {N : ℕ} [NeZero N] (hN : 3 ≤ N) (c : Fin N)
    {K : Set ℝ} (hK : IsCompact K) (hKpos : K ⊆ Set.Ioi (0 : ℝ))
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      (∀ L ∈ K, L ≤ 2 - eps →
        ∀ μ ∈ spectrum ℂ ((cutCellUpwindMatrix N c alpha (alpha * L)).map Complex.ofReal),
          ‖μ‖ ≤ 1) ∧
      (∀ L ∈ K, 2 + eps ≤ L →
        (localizedEigenvalue N alpha (alpha * L) : ℂ) ∈
          spectrum ℂ ((cutCellUpwindMatrix N c alpha (alpha * L)).map Complex.ofReal) ∧
        1 < ‖(localizedEigenvalue N alpha (alpha * L) : ℂ)‖) := by
  by_cases hKne : K.Nonempty
  · obtain ⟨L_min, hLmin_mem, hLmin_isMin⟩ := hK.exists_isMinOn hKne continuousOn_id
    have hLmin_pos : 0 < L_min := hKpos hLmin_mem
    let eta0 : ℝ := min eps L_min
    have heta0_pos : 0 < eta0 := lt_min heps hLmin_pos
    obtain ⟨C, hCpos, hloc_ev⟩ := localizedEigenvalue_fixedL_uniform_bound hN hK
    have hreg_ev := other_eigenvalues_norm_sq_lt_one_fixedL hN c hK hKpos
    have htend : Tendsto (fun alpha : ℝ ↦ C * alpha ^ (N - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun alpha : ℝ ↦ alpha ^ (N - 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa [zero_pow (by omega : N - 1 ≠ 0)] using (continuous_pow (N - 1)).tendsto (0 : ℝ)
      simpa using (tendsto_const_nhds.mul hpow).mono_left nhdsWithin_le_nhds
    have hsmall : ∀ᶠ alpha : ℝ in 𝓝[>] 0, C * alpha ^ (N - 1) < min eta0 eps :=
      htend.eventually (gt_mem_nhds (lt_min heta0_pos heps))
    filter_upwards [hloc_ev, hreg_ev, hsmall, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)]
      with alpha hloc hreg hCsmall hα
    refine ⟨fun L hL hLle μ hμ ↦ ?_, fun L hL hLge ↦ ?_⟩
    · have hL_min : L_min ≤ L := hLmin_isMin hL
      have h1L_abs : |1 - L| ≤ 1 - eta0 := by
        rw [abs_le]
        exact ⟨by linarith [min_le_left eps L_min], by linarith [min_le_right eps L_min]⟩
      have hmu_u_le : |localizedEigenvalue N alpha (alpha * L)| ≤ 1 := by
        have hlocL := hloc L hL
        rw [Real.norm_eq_abs] at hlocL
        have hCeta : C * alpha ^ (N - 1) ≤ eta0 := hCsmall.le.trans (min_le_left _ _)
        calc |localizedEigenvalue N alpha (alpha * L)|
            = |(1 - L) + (localizedEigenvalue N alpha (alpha * L) - (1 - L))| := by
                congr 1; ring
          _ ≤ |1 - L| + |localizedEigenvalue N alpha (alpha * L) - (1 - L)| := abs_add_le _ _
          _ ≤ (1 - eta0) + C * alpha ^ (N - 1) := add_le_add h1L_abs hlocL
          _ ≤ (1 - eta0) + eta0 := add_le_add_right hCeta (1 - eta0)
          _ = 1 := by ring
      set A : Matrix (Fin N) (Fin N) ℂ :=
        (cutCellUpwindMatrix N c alpha (alpha * L)).map Complex.ofReal
      have hμ_roots : μ ∈ A.charpoly.roots :=
        (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mpr
          (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ)
      by_cases h1 : μ = (localizedEigenvalue N alpha (alpha * L) : ℂ)
      · rw [h1, Complex.norm_real, Real.norm_eq_abs]; exact hmu_u_le
      · by_cases h2 : μ = 1
        · rw [h2, norm_one]
        · have hsq : ‖μ‖ ^ 2 < 1 := hreg L hL μ hμ_roots h1 h2
          nlinarith [norm_nonneg μ]
    · have hLpos : 0 < L := hKpos hL
      set A : Matrix (Fin N) (Fin N) ℂ :=
        (cutCellUpwindMatrix N c alpha (alpha * L)).map Complex.ofReal
      have hroots : A.charpoly.roots =
          (upwindCharPoly N (alpha : ℂ)).roots.map
            (eigenvalueOfRoot (alpha : ℂ) ((alpha * L : ℝ) : ℂ)) :=
        charpoly_roots_cutCellUpwindMatrix (by omega : 2 ≤ N) c hα.1.ne' (mul_pos hα.1 hLpos).ne'
      obtain ⟨hPmonic, _⟩ := upwindCharPoly_monic_and_natDegree (by omega : 2 ≤ N) (alpha : ℂ)
      have hqu_mem : (localizedRoot N alpha : ℂ) ∈ (upwindCharPoly N (alpha : ℂ)).roots :=
        (Polynomial.mem_roots hPmonic.ne_zero).mpr
          (isRoot_upwindCharPoly_localizedRoot_of_mem hN ⟨hα.1, hα.2.le⟩)
      have hmem_roots : (localizedEigenvalue N alpha (alpha * L) : ℂ) ∈ A.charpoly.roots := by
        rw [hroots, coe_localizedEigenvalue]
        exact Multiset.mem_map_of_mem _ hqu_mem
      have hmem_spec : (localizedEigenvalue N alpha (alpha * L) : ℂ) ∈ spectrum ℂ A :=
        Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
          ((Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp hmem_roots)
      have hlocL := hloc L hL
      rw [Real.norm_eq_abs] at hlocL
      have hCeps : C * alpha ^ (N - 1) < eps := hCsmall.trans_le (min_le_right _ _)
      have h1L_ge : 1 + eps ≤ |1 - L| := by rw [abs_of_nonpos (by linarith)]; linarith
      refine ⟨hmem_spec, ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h := abs_sub_le (1 - L) (localizedEigenvalue N alpha (alpha * L)) 0
      simp only [sub_zero] at h
      rw [abs_sub_comm (1 - L)] at h
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
    exact Eventually.of_forall fun _ ↦ ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

/-! ### Section 2.2 (Finite-`alpha` crossing & Theorem 2.3): Eigenvector localization -/

/-- Exact finite-`alpha` localized crossing threshold
`L_*(alpha, N) = 2 * q_u(alpha) / (alpha * (q_u(alpha) - 1))`. -/
@[expose] def finiteAlphaCutCellThreshold (N : ℕ) (alpha : ℝ) : ℝ :=
  2 * localizedRoot N alpha / (alpha * (localizedRoot N alpha - 1))

/-- Definitional equation for `finiteAlphaCutCellThreshold`. -/
theorem finiteAlphaCutCellThreshold_def (N : ℕ) (alpha : ℝ) :
    finiteAlphaCutCellThreshold N alpha =
      2 * localizedRoot N alpha / (alpha * (localizedRoot N alpha - 1)) :=
  rfl

/-- At `lam = alpha * finiteAlphaCutCellThreshold N alpha`, the localized eigenvalue equals `-1`
for `N ≥ 3` and sufficiently small `alpha > 0`. -/
theorem localizedEigenvalue_at_finiteAlphaCutCellThreshold {N : ℕ} (hN : 3 ≤ N) :
    ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      localizedEigenvalue N alpha (alpha * finiteAlphaCutCellThreshold N alpha) = -1 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with alpha hα
  obtain ⟨_, hneg, _⟩ := localizedRoot_bounds hN ⟨hα.1, hα.2.le⟩
  have hα_ne : alpha ≠ 0 := hα.1.ne'
  have hqu_ne : localizedRoot N alpha ≠ 0 := by linarith [hα.1]
  have hqu1_ne : localizedRoot N alpha - 1 ≠ 0 := by linarith [hα.1]
  rw [localizedEigenvalue_def, finiteAlphaCutCellThreshold_def]
  field_simp; ring

/-- Asymptotic expansion `L_*(alpha, N) = 2 + O(alpha ^ (N - 1))` as `alpha → 0+`. -/
theorem finiteAlphaCutCellThreshold_sub_two_isBigO {N : ℕ} (hN : 3 ≤ N) :
    (fun alpha : ℝ ↦ finiteAlphaCutCellThreshold N alpha - 2) =O[𝓝[>] 0]
      (fun alpha ↦ alpha ^ (N - 1)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 : ℝ) ^ (N + 1), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with alpha hα
  have hα' : 0 < alpha ∧ alpha ≤ 1 / 5 := ⟨hα.1, hα.2.le⟩
  obtain ⟨_, hneg, habs⟩ := localizedRoot_bounds hN hα'
  have hα_ne : alpha ≠ 0 := hα.1.ne'
  have hqu1_ne : localizedRoot N alpha - 1 ≠ 0 := by linarith [hα.1]
  have hroot : (localizedRoot N alpha) ^ N - (1 - alpha) * localizedRoot N alpha - alpha = 0 := by
    have h := congrArg Complex.re (isRoot_upwindCharPoly_localizedRoot_of_mem hN hα').eq_zero
    simpa [upwindCharPoly_eval, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul] using h
  have hnum : 2 * localizedRoot N alpha - 2 * (alpha * (localizedRoot N alpha - 1)) =
      2 * (localizedRoot N alpha) ^ N := by linear_combination -2 * hroot
  have hid : finiteAlphaCutCellThreshold N alpha - 2 =
      2 * (localizedRoot N alpha) ^ N / (alpha * (localizedRoot N alpha - 1)) := by
    rw [finiteAlphaCutCellThreshold_def, ← hnum, sub_div,
      mul_div_cancel_right₀ _ (mul_ne_zero hα_ne hqu1_ne)]
  rw [Real.norm_eq_abs, hid, abs_div, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hα.1, Real.norm_eq_abs, abs_pow,
    abs_of_pos hα.1]
  have hqu_le : |localizedRoot N alpha| ≤ 2 * alpha := habs.trans (by linarith [hα.1])
  have hden_ge : 1 ≤ |localizedRoot N alpha - 1| := by
    rw [abs_of_neg (by linarith [hα.1])]; linarith [hα.1]
  have hden1_pos : 0 < alpha * |localizedRoot N alpha - 1| :=
    mul_pos hα.1 (abs_pos.mpr hqu1_ne)
  have hden2_pos : 0 < alpha * 1 := mul_pos hα.1 zero_lt_one
  calc 2 * |localizedRoot N alpha| ^ N / (alpha * |localizedRoot N alpha - 1|)
      ≤ 2 * (2 * alpha) ^ N / (alpha * |localizedRoot N alpha - 1|) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hqu_le N) (by norm_num))
          hden1_pos.le
    _ ≤ 2 * (2 * alpha) ^ N / (alpha * 1) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (by norm_num) hα.1.le) N))
          hden2_pos (mul_le_mul_of_nonneg_left hden_ge hα.1.le)
    _ = (2 : ℝ) ^ (N + 1) * alpha ^ (N - 1) := by
        have hpow : alpha ^ N = alpha ^ (N - 1) * alpha := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
        rw [mul_pow, hpow, pow_succ]; field_simp

/-- Number of forward upwind-recurrence steps `d_+(c, i) = (i - c).val` from cut cell `c` to
cell `i` around the periodic mesh. -/
@[expose] def forwardUpwindSteps {N : ℕ} (c i : Fin N) : ℕ := (i - c).val

/-- Definitional equation for `forwardUpwindSteps`. -/
theorem forwardUpwindSteps_def {N : ℕ} (c i : Fin N) :
    forwardUpwindSteps c i = (i - c).val :=
  rfl

@[simp]
theorem forwardUpwindSteps_self {N : ℕ} (c : Fin N) :
    forwardUpwindSteps c c = 0 := by
  have : NeZero N := ⟨(Fin.pos c).ne'⟩
  simp [forwardUpwindSteps_def]

/-- Normalized localized eigenvector `(v_u)_i = q_u(alpha) ^ d_+(c, i)` with `(v_u)_c = 1`. -/
@[expose] def localizedEigenvector (N : ℕ) (c : Fin N) (alpha : ℝ) : Fin N → ℝ :=
  fun i ↦ localizedRoot N alpha ^ forwardUpwindSteps c i

/-- Definitional equation for `localizedEigenvector`. -/
theorem localizedEigenvector_def (N : ℕ) (c : Fin N) (alpha : ℝ) (i : Fin N) :
    localizedEigenvector N c alpha i = localizedRoot N alpha ^ forwardUpwindSteps c i :=
  rfl

@[simp]
theorem localizedEigenvector_self (N : ℕ) (c : Fin N) (alpha : ℝ) :
    localizedEigenvector N c alpha c = 1 := by
  simp [localizedEigenvector_def]

/-- Exact real eigenvector equation: for `N ≥ 3` and sufficiently small `alpha > 0`,
`cutCellUpwindMatrix N c alpha lam *ᵥ localizedEigenvector N c alpha` equals
`localizedEigenvalue N alpha lam • localizedEigenvector N c alpha`. -/
theorem cutCellUpwindMatrix_mulVec_localizedEigenvector {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (c : Fin N) (lam : ℝ) :
    ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      (cutCellUpwindMatrix N c alpha lam).mulVec (localizedEigenvector N c alpha) =
        localizedEigenvalue N alpha lam • localizedEigenvector N c alpha := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with alpha hα
  have hroot := isRoot_upwindCharPoly_localizedRoot_of_mem hN ⟨hα.1, hα.2.le⟩
  have hvec := cutCellUpwindMatrix_map_mulVec_pow c hα.1.ne' lam hroot
  ext i
  have hi := congrArg (fun v : Fin N → ℂ ↦ (v i).re) hvec
  have hpow : ∀ j : Fin N, ((localizedRoot N alpha : ℂ) ^ (j - c).val) =
      ((localizedEigenvector N c alpha j : ℝ) : ℂ) := fun j ↦ by
    simp [localizedEigenvector_def, forwardUpwindSteps_def]
  simp only [hpow, Matrix.mulVec, dotProduct, Matrix.map_apply, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re, Pi.smul_apply, smul_eq_mul] at hi
  rw [← coe_localizedEigenvalue, ← Complex.ofReal_mul, Complex.ofReal_re] at hi
  simpa [Matrix.mulVec, dotProduct] using hi

/-- Componentwise geometric decay: `(v_u)_i = O(alpha ^ d_+(c, i))` as `alpha → 0+`. -/
theorem localizedEigenvector_component_isBigO {N : ℕ} (hN : 3 ≤ N) (c i : Fin N) :
    (fun alpha : ℝ ↦ localizedEigenvector N c alpha i) =O[𝓝[>] 0]
      (fun alpha ↦ alpha ^ forwardUpwindSteps c i) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 ^ forwardUpwindSteps c i, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with alpha hα
  obtain ⟨_, _, habs⟩ := localizedRoot_bounds hN ⟨hα.1, hα.2.le⟩
  rw [localizedEigenvector_def, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, abs_pow,
    abs_of_pos hα.1, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (habs.trans (by linarith [hα.1])) _

/-- Euclidean `L²` localization: `‖v_u - e_c‖_2 = O(alpha)` as `alpha → 0+`. -/
theorem localizedEigenvector_sub_single_norm_isBigO {N : ℕ} (hN : 3 ≤ N) (c : Fin N) :
    (fun alpha : ℝ ↦ ‖WithLp.toLp 2 (localizedEigenvector N c alpha - Pi.single c 1)‖)
      =O[𝓝[>] 0] id := by
  have : NeZero N := ⟨by omega⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * Real.sqrt N, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with alpha hα
  obtain ⟨_, _, habs⟩ := localizedRoot_bounds hN ⟨hα.1, hα.2.le⟩
  have hqu_le1 : |localizedRoot N alpha| ≤ 1 := habs.trans (by linarith [hα.2])
  have hqu_le2 : |localizedRoot N alpha| ≤ 2 * alpha := habs.trans (by linarith [hα.1])
  have hcomp : ∀ i : Fin N,
      ‖WithLp.toLp 2 (localizedEigenvector N c alpha - Pi.single (M := fun _ ↦ ℝ) c 1) i‖ ^ 2 ≤
        (2 * alpha) ^ 2 := fun i ↦ by
    change |localizedEigenvector N c alpha i - Pi.single (M := fun _ ↦ ℝ) c 1 i| ^ 2 ≤
      (2 * alpha) ^ 2
    by_cases hi : i = c
    · subst hi
      simp only [localizedEigenvector_self, Pi.single_eq_same, sub_self, abs_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have hpos : 0 < forwardUpwindSteps c i :=
        Nat.pos_of_ne_zero fun h0 ↦ hi (sub_eq_zero.mp (Fin.ext h0))
      simp only [Pi.single_apply, hi, ↓reduceIte, sub_zero, localizedEigenvector_def, abs_pow]
      have hpow1 : |localizedRoot N alpha| ^ forwardUpwindSteps c i ≤ |localizedRoot N alpha| := by
        simpa using pow_le_pow_of_le_one (abs_nonneg _) hqu_le1 hpos
      exact pow_le_pow_left₀ (by positivity) (hpow1.trans hqu_le2) 2
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ i : Fin N,
      ‖WithLp.toLp 2 (localizedEigenvector N c alpha - Pi.single (M := fun _ ↦ ℝ) c 1) i‖ ^ 2 ≤
        (2 * Real.sqrt N * alpha) ^ 2 := by
    calc ∑ i : Fin N,
          ‖WithLp.toLp 2 (localizedEigenvector N c alpha - Pi.single (M := fun _ ↦ ℝ) c 1) i‖ ^ 2
        ≤ ∑ _i : Fin N, (2 * alpha) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = (N : ℝ) * (2 * alpha) ^ 2 := by simp [nsmul_eq_mul]
      _ = (2 * Real.sqrt N * alpha) ^ 2 := by
          simp_rw [mul_pow]; rw [Real.sq_sqrt (Nat.cast_nonneg N)]; ring
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), id, Real.norm_eq_abs, abs_of_pos hα.1]
  exact Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hα.1.le, hsum⟩

/-! ### Non-vacuity instantiations -/

/-- Non-vacuity instantiation of the unbounded-mode and eigenvector-localization theorems on `N = 4`
cells with cut cell `c = 0` and background CFL `lam = 1 / 2`. -/
theorem concrete_four_cell_unbounded_mode :
    (∀ᶠ alpha : ℝ in 𝓝[>] 0,
      (localizedEigenvalue 4 alpha (1 / 2) : ℂ) ∈
        spectrum ℂ ((cutCellUpwindMatrix 4 0 alpha (1 / 2)).map Complex.ofReal) ∧
      ((cutCellUpwindMatrix 4 0 alpha (1 / 2)).map Complex.ofReal).charpoly.rootMultiplicity
        (localizedEigenvalue 4 alpha (1 / 2) : ℂ) = 1) ∧
    ((fun alpha : ℝ ↦ ‖WithLp.toLp 2 (localizedEigenvector 4 0 alpha - Pi.single 0 1)‖)
      =O[𝓝[>] 0] id) :=
  ⟨localizedEigenvalue_mem_spectrum_and_rootMultiplicity (by omega) 0 (by norm_num),
    localizedEigenvector_sub_single_norm_isBigO (by omega) 0⟩

/-- Non-vacuity instantiation of the limiting redistribution boundary on `N = 4` cells, `c = 0`, and
compact interval `K = [1, 4] ⊆ (0, ∞)`, witnessing spectral stability at `L = 3 / 2` and spectral
instability at `L = 3`. -/
theorem concrete_four_cell_threshold_regimes :
    ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      (∀ μ ∈ spectrum ℂ ((cutCellUpwindMatrix 4 0 alpha (alpha * (3 / 2))).map Complex.ofReal),
        ‖μ‖ ≤ 1) ∧
      ((localizedEigenvalue 4 alpha (alpha * 3) : ℂ) ∈
        spectrum ℂ ((cutCellUpwindMatrix 4 0 alpha (alpha * 3)).map Complex.ofReal) ∧
        1 < ‖(localizedEigenvalue 4 alpha (alpha * 3) : ℂ)‖) := by
  have hK : IsCompact (Set.Icc (1 : ℝ) 4) := isCompact_Icc
  have hKpos : Set.Icc (1 : ℝ) 4 ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  filter_upwards [limiting_redistribution_boundary (N := 4) (by omega) 0 hK hKpos
    (eps := 1 / 2) (by norm_num)] with alpha ⟨hstab, hunstab⟩
  exact ⟨hstab (3 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num),
    hunstab 3 ⟨by norm_num, by norm_num⟩ (by norm_num)⟩

/-- Leading-order redistribution threshold `s_0(L) = (L - 2) / (L - 1)`. -/
@[expose] def leadingThreshold (L : ℝ) : ℝ := (L - 2) / (L - 1)

/-- Definitional equation for `leadingThreshold`. -/
theorem leadingThreshold_def (L : ℝ) :
    leadingThreshold L = (L - 2) / (L - 1) :=
  rfl

/-- For `L > 2`, `leadingThreshold L ∈ (0, 1)`. -/
theorem leadingThreshold_mem_Ioo {L : ℝ} (hL : 2 < L) :
    leadingThreshold L ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [leadingThreshold_def]
  have hL1 : 0 < L - 1 := by linarith
  exact ⟨div_pos (by linarith) hL1, (div_lt_one hL1).mpr (by linarith)⟩

end Papers.arxiv_2607_28808
