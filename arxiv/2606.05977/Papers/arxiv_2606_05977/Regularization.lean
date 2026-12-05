module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuutti Hyvönen, Lisa Schätzle, "Direct
   reconstruction for acoustic inverse Born scattering", arXiv:2606.05977 (v2),
   https://arxiv.org/abs/2606.05977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2606_05977.Reconstruction

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Truncated and Block-Diagonal Regularization of the Born Inversion Systems

Formalizes the continuous real-valued radial Gram–Schmidt basis functions, the `(N + 1)²` mode
count and submatrix determination for the Zernike comparison family, the far-field data truncation
geometry, the `4N + 1` finite-dimensional lower-triangular systems, the quadrature Gram–Schmidt
orthonormalization defect, the `(N + 1)(2N + 1)`-dimensional block-diagonal system, and the `L²`
convergence of the truncated contrast reconstruction as `N → ∞` under standard Lean axioms.

## Main declarations

- `radialBasisUnnormedFun`, `radialBasisNormedFun`, `radialBasisUnnormedFun_eq`,
  `continuous_radialBasisUnnormedFun`, `continuous_radialBasisNormedFun`,
  `coeFn_radialBasisUnnormed_eq_fun`, `coeFn_radialBasisNormed_eq_fun`,
  `integral_mul_radialBasisNormedFun`
- `zernikeComparisonModes`, `mem_zernikeComparisonModes_iff`, `card_zernikeComparisonModes`,
  `card_zernikeComparisonModes_three`, `forwardSubstCoeff_congr_of_submatrix`,
  `contrastCoeff_eq_forwardSubstCoeff_of_submatrix`
- `IsTruncatedDataMatrix`, `diag_outside_truncation_iff`, `IsTruncatedDataMatrix.diag_eq_zero`,
  `TruncatedAngularIndex`, `card_truncatedAngularIndex`, `radialTruncDim`, `radialTruncDim_pos`,
  `natCast_radialTruncDim`, `truncatedDataVec`, `truncatedForwardSubstVec`,
  `truncatedSystemMatrix`, `blockTriangular_truncatedSystemMatrix`, `det_truncatedSystemMatrix`,
  `isUnit_truncatedSystemMatrix`, `truncatedSystemMatrix_mulVec_eq_iff`
- `gsoEvalMatrix`, `gsoWeightMatrix`, `gsoGramDefect`, `gsoMeanError`,
  `sq_frobeniusNorm_gsoGramDefect`, `transpose_mul_gsoWeightMatrix_mul_gsoEvalMatrix_apply`,
  `gsoMeanError_nonneg`, `gsoGramDefect_eq_zero_of_exact_quadrature`,
  `gsoMeanError_eq_zero_of_exact_quadrature`
- `BlockSystemIndex`, `sum_radialTruncDim_eq_add_four_mul_sum`, `sum_radialTruncDim_eq_mul`,
  `card_blockSystemIndex`, `blockSystemMatrix`, `blockDataVec`, `blockForwardSubstVec`,
  `blockSystemMatrix_mulVec_apply`, `blockSystemMatrix_mulVec_eq_iff`,
  `blockSystemMatrix_mulVec_eq_iff_forwardSubst`, `det_blockSystemMatrix`,
  `isUnit_blockSystemMatrix`, `conjTranspose_mul_blockSystemMatrix`
- `truncatedContrastVec`, `truncatedContrastVec_eq_truncatedForwardSubstVec`,
  `truncatedSystemMatrix_mulVec_eq_bornDataMatrix_iff`, `blockContrastVec`,
  `blockContrastVec_eq_blockForwardSubstVec`, `blockSystemMatrix_mulVec_eq_bornDataMatrix_iff`,
  `truncatedReconstructedContrast`, `truncatedReconstructedContrast_congr_of_submatrix`,
  `tendsto_truncatedReconstructedContrast`

## Source correspondence

- `inverse_Born_scattering_revision.tex` (`arXiv:2606.05977v2`):
  - Example 2.6 (`\label{ex:Zernike}`): `zernikeComparisonModes`, `card_zernikeComparisonModes`,
    `card_zernikeComparisonModes_three`, `forwardSubstCoeff_congr_of_submatrix`,
    `contrastCoeff_eq_forwardSubstCoeff_of_submatrix`.
  - Section 3 (`\label{sec:Regularization}`, `\eqref{eq:truncation}`,
    `\eqref{eq:truncated_system}`, `\eqref{eq:block_system}`): `IsTruncatedDataMatrix`,
    `add_floor_half_eq_sub_ceil_abs_half`, `sub_ceil_half_eq_sub_ceil_abs_half`,
    `diag_outside_truncation_iff`, `IsTruncatedDataMatrix.diag_eq_zero`, `TruncatedAngularIndex`,
    `radialTruncDim`, `truncatedSystemMatrix`, `truncatedSystemMatrix_mulVec_eq_iff`,
    `truncatedContrastVec`, `truncatedSystemMatrix_mulVec_eq_bornDataMatrix_iff`,
    `BlockSystemIndex`, `sum_radialTruncDim_eq_add_four_mul_sum`, `sum_radialTruncDim_eq_mul`,
    `blockSystemMatrix`, `blockSystemMatrix_mulVec_eq_iff_forwardSubst`, `blockContrastVec`,
    `blockSystemMatrix_mulVec_eq_bornDataMatrix_iff`, `conjTranspose_mul_blockSystemMatrix`,
    `truncatedReconstructedContrast`, `truncatedReconstructedContrast_congr_of_submatrix`,
    `tendsto_truncatedReconstructedContrast`.
  - Remark 3.1 (`\label{rem:Choice_N}`, `\eqref{eq:GSO_error}`): `radialBasisUnnormedFun`,
    `radialBasisNormedFun`, `coeFn_radialBasisNormed_eq_fun`, `gsoEvalMatrix`, `gsoWeightMatrix`,
    `gsoGramDefect`, `gsoMeanError`, `gsoMeanError_eq_zero_of_exact_quadrature`.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_05977

open Complex Filter InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius Real Topology

/-! ### 1. Canonical continuous real-valued radial Gram–Schmidt functions -/

/-- Pointwise continuous real-valued unnormalized radial Gram–Schmidt function
`\widetilde{R}_k^{|j|}` defined directly from the Bessel-product recurrence on `ℝ`. -/
def radialBasisUnnormedFun (κ R : ℝ) (j : ℤ) (k : ℕ) : ℝ → ℝ :=
  Nat.strongRecOn k fun n ih r ↦
    radialBesselProdFun κ R |j| ((n : ℤ) + ⌈(|j| : ℝ) / 2⌉) r -
      ∑ m ∈ (Finset.range n).attach,
        Complex.re ⟪radialBasisNormed κ R j m.1, radialInitSeq κ R j n⟫_ℂ *
          (‖radialBasisUnnormed κ R j m.1‖⁻¹ * ih m.1 (Finset.mem_range.mp m.2) r)
/-- Pointwise continuous real-valued normalized radial Gram–Schmidt function `R_k^{|j|}` on `ℝ`. -/
def radialBasisNormedFun (κ R : ℝ) (j : ℤ) (k : ℕ) (r : ℝ) : ℝ :=
  ‖radialBasisUnnormed κ R j k‖⁻¹ * radialBasisUnnormedFun κ R j k r
/-- Unapplied definitional unfolding of `radialBasisNormedFun`. -/
theorem radialBasisNormedFun_def (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisNormedFun κ R j k =
      fun r : ℝ ↦ ‖radialBasisUnnormed κ R j k‖⁻¹ * radialBasisUnnormedFun κ R j k r := by rfl
/-- Pointwise evaluation of `radialBasisNormedFun`. -/
@[simp, grind =] theorem radialBasisNormedFun_apply (κ R : ℝ) (j : ℤ) (k : ℕ) (r : ℝ) :
    radialBasisNormedFun κ R j k r =
      ‖radialBasisUnnormed κ R j k‖⁻¹ * radialBasisUnnormedFun κ R j k r := by rfl
/-- Explicit Gram–Schmidt recurrence for `radialBasisUnnormedFun` in terms of
`radialBasisNormedFun`. -/
theorem radialBasisUnnormedFun_eq (κ R : ℝ) (j : ℤ) (k : ℕ) (r : ℝ) :
    radialBasisUnnormedFun κ R j k r =
      radialBesselProdFun κ R |j| ((k : ℤ) + ⌈(|j| : ℝ) / 2⌉) r -
        ∑ m ∈ Finset.range k,
          Complex.re ⟪radialBasisNormed κ R j m, radialInitSeq κ R j k⟫_ℂ *
            radialBasisNormedFun κ R j m r := by
  conv_lhs => unfold radialBasisUnnormedFun Nat.strongRecOn; rw [WellFounded.fix_eq]
  exact congrArg _ (Finset.sum_attach (Finset.range k) fun m ↦
    Complex.re ⟪radialBasisNormed κ R j m, radialInitSeq κ R j k⟫_ℂ *
      radialBasisNormedFun κ R j m r)
/-- Initial value `radialBasisUnnormedFun κ R j 0 r = P_{⌈(|j| : ℝ) / 2⌉}^{|j|}(r)`. -/
@[simp, grind =] theorem radialBasisUnnormedFun_zero (κ R : ℝ) (j : ℤ) (r : ℝ) :
    radialBasisUnnormedFun κ R j 0 r = radialBesselProdFun κ R |j| ⌈(|j| : ℝ) / 2⌉ r := by
  rw [radialBasisUnnormedFun_eq, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero,
    zero_add]
/-- `radialBasisUnnormedFun` depends on `j` only through `|j|`. -/
@[simp, grind =] theorem radialBasisUnnormedFun_abs (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisUnnormedFun κ R |j| k = radialBasisUnnormedFun κ R j k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    ext r
    rw [radialBasisUnnormedFun_eq, radialBasisUnnormedFun_eq, abs_abs, Int.cast_abs, abs_abs,
      radialInitSeq_abs]
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [radialBasisNormed_abs, radialBasisNormedFun_apply, radialBasisNormedFun_apply,
      radialBasisUnnormed_abs, ih m (Finset.mem_range.mp hm)]
/-- `radialBasisUnnormedFun` is invariant under `j ↦ -j`. -/
@[simp, grind =] theorem radialBasisUnnormedFun_neg (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisUnnormedFun κ R (-j) k = radialBasisUnnormedFun κ R j k := by
  rw [← radialBasisUnnormedFun_abs κ R (-j) k, abs_neg, radialBasisUnnormedFun_abs]
/-- `radialBasisNormedFun` depends on `j` only through `|j|`. -/
@[simp, grind =] theorem radialBasisNormedFun_abs (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisNormedFun κ R |j| k = radialBasisNormedFun κ R j k := by ext r; simp
/-- `radialBasisNormedFun` is invariant under `j ↦ -j`. -/
@[simp, grind =] theorem radialBasisNormedFun_neg (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisNormedFun κ R (-j) k = radialBasisNormedFun κ R j k := by ext r; simp

private lemma continuous_sum_real {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun r : ℝ ↦ ∑ i ∈ s, g i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Continuity of `radialBasisUnnormedFun κ R j k` on `ℝ`. -/
theorem continuous_radialBasisUnnormedFun (κ R : ℝ) (j : ℤ) (k : ℕ) :
    Continuous (radialBasisUnnormedFun κ R j k) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    rw [funext (radialBasisUnnormedFun_eq κ R j n)]
    exact (continuous_radialBesselProdFun κ R |j| ((n : ℤ) + ⌈(|j| : ℝ) / 2⌉)).sub
      (continuous_sum_real (Finset.range n) _ fun m hm ↦
        continuous_const.mul (continuous_const.mul (ih m (Finset.mem_range.mp hm))))
/-- Continuity of `radialBasisNormedFun κ R j k` on `ℝ`. -/
theorem continuous_radialBasisNormedFun (κ R : ℝ) (j : ℤ) (k : ℕ) :
    Continuous (radialBasisNormedFun κ R j k) :=
  continuous_const.mul (continuous_radialBasisUnnormedFun κ R j k)

private lemma coe_re_inner_radialBasisNormed_radialInitSeq (κ R : ℝ) (j : ℤ) (m k : ℕ) :
    ((Complex.re ⟪radialBasisNormed κ R j m, radialInitSeq κ R j k⟫_ℂ : ℝ) : ℂ) =
      ⟪radialBasisNormed κ R j m, radialInitSeq κ R j k⟫_ℂ :=
  Complex.conj_eq_iff_re.mp
    ((inner_conj_symm _ _).trans (inner_radialBasisNormed_radialInitSeq_comm κ R j m k).symm)

private lemma lp_coeFn_sum_radial {ι : Type*} (s : Finset ι) (u : ι → Lp ℂ 2 radialDiskMeasure) :
    (⇑(∑ i ∈ s, u i)) =ᵐ[radialDiskMeasure] fun r ↦ ∑ i ∈ s, u i r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 radialDiskMeasure] with r hr; rw [Finset.sum_empty, hr]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), ih] with r hadd hr
    rw [hadd, Pi.add_apply, hr, Finset.sum_insert ha]

/-- Almost-everywhere agreement of `radialBasisUnnormed κ R j k` with the continuous representative
`radialBasisUnnormedFun κ R j k` wrt `MeasureTheory.radialDiskMeasure`. -/
theorem coeFn_radialBasisUnnormed_eq_fun (κ R : ℝ) (j : ℤ) (k : ℕ) :
    ∀ᵐ r ∂radialDiskMeasure,
      radialBasisUnnormed κ R j k r = (radialBasisUnnormedFun κ R j k r : ℂ) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    have hterm : ∀ m ∈ Finset.range n,
        (⇑(⟪radialBasisNormed κ R j m, radialInitSeq κ R j n⟫_ℂ • radialBasisNormed κ R j m))
          =ᵐ[radialDiskMeasure] fun r ↦
            ((Complex.re ⟪radialBasisNormed κ R j m, radialInitSeq κ R j n⟫_ℂ *
              radialBasisNormedFun κ R j m r : ℝ) : ℂ) := fun m hm ↦ by
      have hnormed_m : ∀ᵐ r ∂radialDiskMeasure,
          radialBasisNormed κ R j m r = (radialBasisNormedFun κ R j m r : ℂ) := by
        rw [radialBasisNormed_eq_div_norm]
        filter_upwards [Lp.coeFn_smul ((‖radialBasisUnnormed κ R j m‖ : ℂ)⁻¹)
            (radialBasisUnnormed κ R j m), ih m (Finset.mem_range.mp hm)] with r hs hu
        rw [hs, Pi.smul_apply, hu, smul_eq_mul, radialBasisNormedFun_apply]; push_cast; rfl
      filter_upwards [Lp.coeFn_smul ⟪radialBasisNormed κ R j m, radialInitSeq κ R j n⟫_ℂ
          (radialBasisNormed κ R j m), hnormed_m] with r h₁ h₂
      rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, ← coe_re_inner_radialBasisNormed_radialInitSeq]
      push_cast; rfl
    rw [radialBasisUnnormed_eq_sub_sum]
    filter_upwards [Lp.coeFn_sub (radialInitSeq κ R j n) _,
      coeFn_radialBesselProdLp κ R |j| ((n : ℤ) + ⌈(|j| : ℝ) / 2⌉),
      lp_coeFn_sum_radial (Finset.range n)
        (fun m ↦ ⟪radialBasisNormed κ R j m, radialInitSeq κ R j n⟫_ℂ • radialBasisNormed κ R j m),
      (ae_ball_iff (Finset.range n).countable_toSet).mpr hterm] with r hsub hinit hsum hterms
    have hinit' : radialInitSeq κ R j n r =
        (radialBesselProdFun κ R |j| ((n : ℤ) + ⌈(|j| : ℝ) / 2⌉) r : ℂ) := by
      rw [radialInitSeq_def]; exact hinit
    rw [hsub, Pi.sub_apply, hinit', hsum, Finset.sum_congr rfl fun m hm ↦ hterms m hm,
      radialBasisUnnormedFun_eq]
    push_cast; rfl
/-- Almost-everywhere agreement of `radialBasisNormed κ R j k` with the continuous representative
`radialBasisNormedFun κ R j k` wrt `MeasureTheory.radialDiskMeasure`. -/
theorem coeFn_radialBasisNormed_eq_fun (κ R : ℝ) (j : ℤ) (k : ℕ) :
    ∀ᵐ r ∂radialDiskMeasure,
      radialBasisNormed κ R j k r = (radialBasisNormedFun κ R j k r : ℂ) := by
  rw [radialBasisNormed_eq_div_norm]
  filter_upwards [Lp.coeFn_smul ((‖radialBasisUnnormed κ R j k‖ : ℂ)⁻¹)
      (radialBasisUnnormed κ R j k),
    coeFn_radialBasisUnnormed_eq_fun κ R j k] with r hs hu
  rw [hs, Pi.smul_apply, hu, smul_eq_mul, radialBasisNormedFun_apply]; push_cast; rfl
/-- Weighted radial orthonormality integral `∫ x in (0, 1), x R_k^{|j|}(x) R_l^{|j|}(x) = δ_{k, l}`
for the continuous functions `radialBasisNormedFun` when `0 < κ` and `0 < R`. -/
theorem integral_mul_radialBasisNormedFun {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ) (k l : ℕ) :
    (∫ x in Ioo (0 : ℝ) 1,
        x * (radialBasisNormedFun κ R j k x * radialBasisNormedFun κ R j l x)) =
      if k = l then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp (orthonormal_radialBasisNormed hκ hR j) k l
  have hae : (fun x ↦ ⟪radialBasisNormed κ R j k x, radialBasisNormed κ R j l x⟫_ℂ)
      =ᵐ[radialDiskMeasure]
      fun x ↦ ((radialBasisNormedFun κ R j k x * radialBasisNormedFun κ R j l x : ℝ) : ℂ) := by
    filter_upwards [coeFn_radialBasisNormed_eq_fun κ R j k,
      coeFn_radialBasisNormed_eq_fun κ R j l] with x hk hl
    rw [hk, hl]; simp [RCLike.inner_apply, mul_comm]
  have hint : (∫ x,
      ((radialBasisNormedFun κ R j k x * radialBasisNormedFun κ R j l x : ℝ) : ℂ)
        ∂radialDiskMeasure) =
      ((∫ x, radialBasisNormedFun κ R j k x * radialBasisNormedFun κ R j l x
        ∂radialDiskMeasure : ℝ) : ℂ) := integral_ofReal
  rw [L2.inner_def, integral_congr_ae hae, hint] at horth
  have hre := congrArg Complex.re horth
  rw [Complex.ofReal_re, integral_radialDiskMeasure, apply_ite Complex.re, Complex.one_re,
    Complex.zero_re] at hre
  simp_rw [smul_eq_mul] at hre; exact hre

/-! ### 2. Zernike-type truncated mode count and submatrix determination -/

/-- Finite set of nonnegative angular-radial mode pairs `(j, k)` with `0 ≤ j ≤ 2N` and
`0 ≤ k ≤ N - ⌈(j : ℝ) / 2⌉`. -/
def zernikeComparisonModes (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Iic (2 * N)) ×ˢ (Finset.Iic N)).filter fun p ↦
    (p.2 : ℤ) ≤ (N : ℤ) - ⌈(p.1 : ℝ) / 2⌉
/-- Membership characterization for `zernikeComparisonModes N`. -/
@[simp, grind =] theorem mem_zernikeComparisonModes_iff (N : ℕ) (p : ℕ × ℕ) :
    p ∈ zernikeComparisonModes N ↔ p.1 ≤ 2 * N ∧ (p.2 : ℤ) ≤ (N : ℤ) - ⌈(p.1 : ℝ) / 2⌉ := by
  simp only [zernikeComparisonModes, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
  have hceil : 0 ≤ ⌈(p.1 : ℝ) / 2⌉ := Int.ceil_nonneg (by positivity)
  omega

private lemma ceil_nat_half_le {N j : ℕ} (hj : j ≤ 2 * N) : ⌈(j : ℝ) / 2⌉ ≤ (N : ℤ) :=
  Int.ceil_le.mpr (by
    have hjR : (j : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hj
    push_cast; linarith)

private lemma two_mul_sum_Icc_id (N : ℕ) : 2 * (∑ j ∈ Finset.Icc 1 N, j) = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]; ring

private lemma sum_Icc_one_two_mul_sub_ceil_aux (M K : ℕ) (hKM : K ≤ M) :
    (∑ j ∈ Finset.Icc 1 (2 * K), (M + 1 - ⌈(j : ℝ) / 2⌉.toNat)) =
      2 * ∑ q ∈ Finset.Icc 1 K, (M + 1 - q) := by
  induction K with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (2 * (n + 1)) =
        insert (2 * n + 2) (insert (2 * n + 1) (Finset.Icc 1 (2 * n))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 : 2 * n + 2 ∉ insert (2 * n + 1) (Finset.Icc 1 (2 * n)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : 2 * n + 1 ∉ Finset.Icc 1 (2 * n) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert h1, Finset.sum_insert h2, ih (by omega),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hc1 : ⌈((2 * n + 1 : ℕ) : ℝ) / 2⌉ = (n : ℤ) + 1 :=
      Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hc2 : ⌈((2 * n + 2 : ℕ) : ℝ) / 2⌉ = (n : ℤ) + 1 :=
      Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hc1, hc2, show ((n : ℤ) + 1).toNat = n + 1 by omega]; omega

private lemma sum_Icc_one_two_mul_sub_ceil (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 (2 * N), (N + 1 - ⌈(j : ℝ) / 2⌉.toNat)) = 2 * ∑ q ∈ Finset.Icc 1 N, q := by
  rw [sum_Icc_one_two_mul_sub_ceil_aux N N le_rfl]; congr 1
  refine Finset.sum_bij (fun q _ ↦ N + 1 - q)
    (fun q hq ↦ by rw [Finset.mem_Icc] at hq ⊢; omega)
    (fun q₁ hq₁ q₂ hq₂ h ↦ by rw [Finset.mem_Icc] at hq₁ hq₂; omega)
    (fun q hq ↦ ⟨N + 1 - q, by rw [Finset.mem_Icc] at hq ⊢; omega,
      by rw [Finset.mem_Icc] at hq; omega⟩)
    fun _ _ ↦ rfl

/-- The truncated nonnegative angular-radial family `zernikeComparisonModes N` has cardinality
`(N + 1) ^ 2`. -/
theorem card_zernikeComparisonModes (N : ℕ) :
    (zernikeComparisonModes N).card = (N + 1) ^ 2 := by
  have hbij : (zernikeComparisonModes N).card =
      ((Finset.Iic (2 * N)).sigma fun j ↦ Finset.Iic (N - ⌈(j : ℝ) / 2⌉.toNat)).card := by
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · rintro ⟨j, k⟩ hp
      obtain ⟨hj, hk⟩ := (mem_zernikeComparisonModes_iff N (j, k)).mp hp
      dsimp only at hj hk
      have hc0 : 0 ≤ ⌈(j : ℝ) / 2⌉ := Int.ceil_nonneg (by positivity)
      have hcN : ⌈(j : ℝ) / 2⌉ ≤ (N : ℤ) := ceil_nat_half_le hj
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Iic.mpr hj, Finset.mem_Iic.mpr (by dsimp; omega)⟩
    · rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ h; cases h; rfl
    · rintro ⟨j, k⟩ hjk
      obtain ⟨hj, hk⟩ := Finset.mem_sigma.mp hjk
      rw [Finset.mem_Iic] at hj hk
      have hc0 : 0 ≤ ⌈(j : ℝ) / 2⌉ := Int.ceil_nonneg (by positivity)
      have hcN : ⌈(j : ℝ) / 2⌉ ≤ (N : ℤ) := ceil_nat_half_le hj
      exact ⟨(j, k), (mem_zernikeComparisonModes_iff N (j, k)).mpr ⟨hj, by dsimp at *; omega⟩, rfl⟩
  rw [hbij, Finset.card_sigma]; simp only [Nat.card_Iic]
  have hsplit : Finset.Iic (2 * N) = insert 0 (Finset.Icc 1 (2 * N)) := by
    ext x; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  have hrewrite : ∀ j ∈ Finset.Icc 1 (2 * N),
      N - ⌈(j : ℝ) / 2⌉.toNat + 1 = N + 1 - ⌈(j : ℝ) / 2⌉.toNat := fun j hj ↦ by
    have hc0 : 0 ≤ ⌈(j : ℝ) / 2⌉ := Int.ceil_nonneg (by positivity)
    have hcN : ⌈(j : ℝ) / 2⌉ ≤ (N : ℤ) := ceil_nat_half_le (Finset.mem_Icc.mp hj).2
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_congr rfl hrewrite,
    sum_Icc_one_two_mul_sub_ceil, two_mul_sum_Icc_id]
  simp; ring
/-- For truncation parameter `N = 3`, `zernikeComparisonModes 3` contains `16` mode pairs. -/
@[simp, grind =] theorem card_zernikeComparisonModes_three :
    (zernikeComparisonModes 3).card = 16 := by
  rw [card_zernikeComparisonModes]; norm_num

private lemma ceil_abs_half_le {N : ℕ} {j : ℤ} (hj : |j| ≤ 2 * (N : ℤ)) :
    ⌈(|j| : ℝ) / 2⌉ ≤ (N : ℤ) :=
  Int.ceil_le.mpr (by
    have hjR : |(j : ℝ)| ≤ 2 * (N : ℝ) := by exact_mod_cast hj
    push_cast; linarith)

private lemma diag_within_truncation_iff (N m : ℕ) (j : ℤ) :
    (|(m : ℤ) + ⌈(j : ℝ) / 2⌉| ≤ (N : ℤ) ∧ |(m : ℤ) - ⌊(j : ℝ) / 2⌋| ≤ (N : ℤ)) ↔
      |j| ≤ 2 * (N : ℤ) ∧ (m : ℤ) ≤ (N : ℤ) - ⌈(|j| : ℝ) / 2⌉ := by
  constructor
  · rintro ⟨hm1, hm2⟩
    rw [abs_le] at hm1 hm2
    have hsum := ceil_half_add_floor_half j
    refine ⟨abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
    rcases le_or_gt 0 j with hj0 | hj0
    · rw [abs_of_nonneg (by exact_mod_cast hj0 : (0 : ℝ) ≤ j)]; omega
    · rw [abs_of_neg (by exact_mod_cast hj0 : (j : ℝ) < 0), neg_div, Int.ceil_neg]; omega
  · rintro ⟨hj, hm⟩
    have hc0 : 0 ≤ ⌈(|j| : ℝ) / 2⌉ := Int.ceil_nonneg (by positivity)
    have hcN : ⌈(|j| : ℝ) / 2⌉ ≤ (N : ℤ) := ceil_abs_half_le hj
    have hf0 : 0 ≤ ⌊(|j| : ℝ) / 2⌋ := Int.floor_nonneg.mpr (by positivity)
    have hfc : ⌊(|j| : ℝ) / 2⌋ ≤ ⌈(|j| : ℝ) / 2⌉ := Int.floor_le_ceil _
    rcases le_or_gt 0 j with hj0 | hj0
    · have hjR : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (by exact_mod_cast hj0)
      rw [hjR] at hc0 hcN hf0 hfc hm
      exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
    · have hjR : (j : ℝ) = -|(j : ℝ)| := by
        rw [abs_of_neg (by exact_mod_cast hj0 : (j : ℝ) < 0), neg_neg]
      rw [hjR, neg_div, Int.ceil_neg, Int.floor_neg]
      exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

/-- Forward-substitution coefficients for `|j| ≤ 2N` and `k ≤ N - ⌈(|j| : ℝ) / 2⌉` depend only on
the `(2N + 1) × (2N + 1)` central submatrix `(a m n)_{|m|, |n| ≤ N}`. -/
theorem forwardSubstCoeff_congr_of_submatrix (κ R : ℝ) {N : ℕ} {a₁ a₂ : ℤ → ℤ → ℂ}
    (ha : ∀ m n : ℤ, |m| ≤ (N : ℤ) → |n| ≤ (N : ℤ) → a₁ m n = a₂ m n) {j : ℤ}
    (hj : |j| ≤ 2 * (N : ℤ)) {k : ℕ} (hk : (k : ℤ) ≤ (N : ℤ) - ⌈(|j| : ℝ) / 2⌉) :
    forwardSubstCoeff κ R a₁ j k = forwardSubstCoeff κ R a₂ j k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    have hmn := (diag_within_truncation_iff N n j).mpr ⟨hj, hk⟩
    rw [forwardSubstCoeff_eq, forwardSubstCoeff_eq, ha _ _ hmn.1 hmn.2]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    rw [ih i hi_lt (by omega)]

/-! ### 3. Far-field data truncation and finite-dimensional lower-triangular systems -/

/-- Predicate asserting that the far-field data matrix `a : ℤ → ℤ → ℂ` vanishes outside the central
square `|m| ≤ N` and `|n| ≤ N`. -/
def IsTruncatedDataMatrix (N : ℕ) (a : ℤ → ℤ → ℂ) : Prop :=
  ∀ m n : ℤ, (N : ℤ) < |m| ∨ (N : ℤ) < |n| → a m n = 0
/-- Definitional characterization of `IsTruncatedDataMatrix`. -/
@[simp, grind =] theorem isTruncatedDataMatrix_iff (N : ℕ) (a : ℤ → ℤ → ℂ) :
    IsTruncatedDataMatrix N a ↔ ∀ m n : ℤ, (N : ℤ) < |m| ∨ (N : ℤ) < |n| → a m n = 0 :=
  Iff.rfl
/-- For negative angular index `j < 0`, `(N : ℤ) + ⌊(j : ℝ) / 2⌋ = (N : ℤ) - ⌈(|j| : ℝ) / 2⌉`. -/
theorem add_floor_half_eq_sub_ceil_abs_half {j : ℤ} (hj : j < 0) (N : ℕ) :
    (N : ℤ) + ⌊(j : ℝ) / 2⌋ = (N : ℤ) - ⌈(|j| : ℝ) / 2⌉ := by
  rw [abs_of_neg (by exact_mod_cast hj : (j : ℝ) < 0), neg_div, Int.ceil_neg]; omega
/-- For nonnegative angular index `0 ≤ j`, `(N : ℤ) - ⌈(j : ℝ) / 2⌉ = (N : ℤ) - ⌈(|j| : ℝ) / 2⌉`. -/
theorem sub_ceil_half_eq_sub_ceil_abs_half {j : ℤ} (hj : 0 ≤ j) (N : ℕ) :
    (N : ℤ) - ⌈(j : ℝ) / 2⌉ = (N : ℤ) - ⌈(|j| : ℝ) / 2⌉ := by
  rw [abs_of_nonneg (by exact_mod_cast hj : (0 : ℝ) ≤ j)]
/-- Diagonal index characterization of the exterior of the central `(2N + 1) × (2N + 1)` truncation
box for `(m + ⌈(j : ℝ) / 2⌉, m - ⌊(j : ℝ) / 2⌋)` with `m : ℕ`. -/
theorem diag_outside_truncation_iff (N m : ℕ) (j : ℤ) :
    ((N : ℤ) < |(m : ℤ) + ⌈(j : ℝ) / 2⌉| ∨ (N : ℤ) < |(m : ℤ) - ⌊(j : ℝ) / 2⌋|) ↔
      2 * (N : ℤ) < |j| ∨ (|j| ≤ 2 * (N : ℤ) ∧ (N : ℤ) - ⌈(|j| : ℝ) / 2⌉ < (m : ℤ)) := by
  have h := (diag_within_truncation_iff N m j).not; omega
/-- Under `IsTruncatedDataMatrix N a`, the shifted diagonal entry
`a (m + ⌈(j : ℝ) / 2⌉) (m - ⌊(j : ℝ) / 2⌋)` vanishes whenever `2N < |j|` or
`N - ⌈(|j| : ℝ) / 2⌉ < m`. -/
theorem IsTruncatedDataMatrix.diag_eq_zero {N : ℕ} {a : ℤ → ℤ → ℂ}
    (ha : IsTruncatedDataMatrix N a) (m : ℕ) (j : ℤ)
    (h : 2 * (N : ℤ) < |j| ∨ (N : ℤ) - ⌈(|j| : ℝ) / 2⌉ < (m : ℤ)) :
    a ((m : ℤ) + ⌈(j : ℝ) / 2⌉) ((m : ℤ) - ⌊(j : ℝ) / 2⌋) = 0 := by
  refine ha _ _ ((diag_outside_truncation_iff N m j).mpr ?_)
  rcases lt_or_ge (2 * (N : ℤ)) |j| with hj | hj
  · exact Or.inl hj
  · exact Or.inr ⟨hj, h.resolve_left (not_lt_of_ge hj)⟩

/-- Finite type of retained angular indices `j ∈ {-2N, …, 2N}` at truncation level `N`. -/
abbrev TruncatedAngularIndex (N : ℕ) : Type := ↥(Finset.Icc (-2 * (N : ℤ)) (2 * (N : ℤ)))
/-- There are `4N + 1` retained angular indices in `TruncatedAngularIndex N`. -/
theorem card_truncatedAngularIndex (N : ℕ) :
    Fintype.card (TruncatedAngularIndex N) = 4 * N + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]; omega
/-- Dimension `N + 1 - ⌈(|j| : ℝ) / 2⌉` of the truncated radial system at angular index `j`. -/
def radialTruncDim (N : ℕ) (j : ℤ) : ℕ := N + 1 - ⌈(|j| : ℝ) / 2⌉.toNat
/-- Definitional unfolding of `radialTruncDim`. -/
theorem radialTruncDim_def (N : ℕ) (j : ℤ) :
    radialTruncDim N j = N + 1 - ⌈(|j| : ℝ) / 2⌉.toNat := by rfl
/-- `radialTruncDim` is invariant under `j ↦ -j`. -/
@[simp, grind =] theorem radialTruncDim_neg (N : ℕ) (j : ℤ) :
    radialTruncDim N (-j) = radialTruncDim N j := by simp [radialTruncDim_def]
/-- At angular frequency `j = 0`, `radialTruncDim N 0 = N + 1`. -/
@[simp, grind =] theorem radialTruncDim_zero (N : ℕ) : radialTruncDim N 0 = N + 1 := by
  simp [radialTruncDim_def]
/-- Exact integer cast `(radialTruncDim N j : ℤ) = (N : ℤ) + 1 - ⌈(|j| : ℝ) / 2⌉` for
`|j| ≤ 2N`. -/
theorem natCast_radialTruncDim {N : ℕ} {j : ℤ} (hj : |j| ≤ 2 * (N : ℤ)) :
    (radialTruncDim N j : ℤ) = (N : ℤ) + 1 - ⌈(|j| : ℝ) / 2⌉ := by
  rw [radialTruncDim_def]
  have hc0 : 0 ≤ ⌈(|j| : ℝ) / 2⌉ := Int.ceil_nonneg (by positivity)
  have hcN : ⌈(|j| : ℝ) / 2⌉ ≤ (N : ℤ) := ceil_abs_half_le hj
  omega
/-- Strict positivity `0 < radialTruncDim N j` for every retained angular mode `|j| ≤ 2N`. -/
theorem radialTruncDim_pos {N : ℕ} {j : ℤ} (hj : |j| ≤ 2 * (N : ℤ)) :
    0 < radialTruncDim N j := by
  have hcast := natCast_radialTruncDim hj
  have hcN : ⌈(|j| : ℝ) / 2⌉ ≤ (N : ℤ) := ceil_abs_half_le hj
  omega

/-- Truncated right-hand side vector `a^{j, N} ∈ ℂ^{radialTruncDim N j}` along the `(-j)`-th
diagonal of `a`. -/
def truncatedDataVec (N : ℕ) (a : ℤ → ℤ → ℂ) (j : ℤ) (m : Fin (radialTruncDim N j)) : ℂ :=
  a ((m.1 : ℤ) + ⌈(j : ℝ) / 2⌉) ((m.1 : ℤ) - ⌊(j : ℝ) / 2⌋)
/-- Coordinate evaluation of `truncatedDataVec`. -/
@[simp, grind =] theorem truncatedDataVec_apply (N : ℕ) (a : ℤ → ℤ → ℂ) (j : ℤ)
    (m : Fin (radialTruncDim N j)) :
    truncatedDataVec N a j m =
      a ((m.1 : ℤ) + ⌈(j : ℝ) / 2⌉) ((m.1 : ℤ) - ⌊(j : ℝ) / 2⌋) := by rfl
/-- Truncated forward-substitution solution vector `c^{j, N} ∈ ℂ^{radialTruncDim N j}`. -/
def truncatedForwardSubstVec (κ R : ℝ) (N : ℕ) (a : ℤ → ℤ → ℂ) (j : ℤ)
    (k : Fin (radialTruncDim N j)) : ℂ :=
  forwardSubstCoeff κ R a j k.1
/-- Coordinate evaluation of `truncatedForwardSubstVec`. -/
@[simp, grind =] theorem truncatedForwardSubstVec_apply (κ R : ℝ) (N : ℕ) (a : ℤ → ℤ → ℂ) (j : ℤ)
    (k : Fin (radialTruncDim N j)) :
    truncatedForwardSubstVec κ R N a j k = forwardSubstCoeff κ R a j k.1 := by rfl
/-- Finite-dimensional lower-triangular system matrix `F^{j, N}` of size
`radialTruncDim N j × radialTruncDim N j`. -/
def truncatedSystemMatrix (κ R : ℝ) (N : ℕ) (j : ℤ) :
    Matrix (Fin (radialTruncDim N j)) (Fin (radialTruncDim N j)) ℂ :=
  Matrix.of fun m k ↦ triangularSystemEntry κ R j m.1 k.1
/-- Entrywise evaluation of `truncatedSystemMatrix`. -/
@[simp, grind =] theorem truncatedSystemMatrix_apply (κ R : ℝ) (N : ℕ) (j : ℤ)
    (m k : Fin (radialTruncDim N j)) :
    truncatedSystemMatrix κ R N j m k = triangularSystemEntry κ R j m.1 k.1 := by rfl
/-- Strict upper-triangular vanishing of `truncatedSystemMatrix` when `m < k`. -/
theorem truncatedSystemMatrix_of_lt (κ R : ℝ) (N : ℕ) (j : ℤ)
    {m k : Fin (radialTruncDim N j)} (hmk : m < k) :
    truncatedSystemMatrix κ R N j m k = 0 :=
  triangularSystemEntry_of_gt κ R j hmk
/-- `truncatedSystemMatrix κ R N j` is lower triangular (`BlockTriangular` wrt
`OrderDual.toDual`). -/
theorem blockTriangular_truncatedSystemMatrix (κ R : ℝ) (N : ℕ) (j : ℤ) :
    Matrix.BlockTriangular (truncatedSystemMatrix κ R N j) OrderDual.toDual :=
  fun _ _ hmk ↦ truncatedSystemMatrix_of_lt κ R N j hmk
/-- Determinant of `truncatedSystemMatrix κ R N j` as the product of its diagonal entries. -/
theorem det_truncatedSystemMatrix (κ R : ℝ) (N : ℕ) (j : ℤ) :
    (truncatedSystemMatrix κ R N j).det =
      ∏ k : Fin (radialTruncDim N j), triangularSystemEntry κ R j k.1 k.1 :=
  Matrix.det_of_isLowerTriangular (truncatedSystemMatrix κ R N j)
    (blockTriangular_truncatedSystemMatrix κ R N j)
/-- Non-vanishing of `(truncatedSystemMatrix κ R N j).det` for `0 < κ` and `0 < R`. -/
theorem det_truncatedSystemMatrix_ne_zero {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (N : ℕ) (j : ℤ) :
    (truncatedSystemMatrix κ R N j).det ≠ 0 := by
  rw [det_truncatedSystemMatrix]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ triangularSystemEntry_diag_ne_zero hκ hR j k.1
/-- Invertibility of `truncatedSystemMatrix κ R N j` for `0 < κ` and `0 < R`. -/
theorem isUnit_truncatedSystemMatrix {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (N : ℕ) (j : ℤ) :
    IsUnit (truncatedSystemMatrix κ R N j) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ (det_truncatedSystemMatrix_ne_zero hκ hR N j))

/-- Unique solvability of the finite-dimensional system `F^{j, N} c = a^{j, N}` via forward
substitution when `0 < κ` and `0 < R`. -/
theorem truncatedSystemMatrix_mulVec_eq_iff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (N : ℕ)
    (a : ℤ → ℤ → ℂ) (j : ℤ) (c : Fin (radialTruncDim N j) → ℂ) :
    truncatedSystemMatrix κ R N j *ᵥ c = truncatedDataVec N a j ↔
      c = truncatedForwardSubstVec κ R N a j := by
  let cExt : ℕ → ℂ := fun k ↦ if hk : k < radialTruncDim N j then c ⟨k, hk⟩ else 0
  have hrow : ∀ (m : ℕ) (hm : m < radialTruncDim N j),
      (truncatedSystemMatrix κ R N j *ᵥ c) ⟨m, hm⟩ =
        ∑ k ∈ Finset.range (m + 1), triangularSystemEntry κ R j m k * cExt k := fun m hm ↦ by
    rw [Matrix.mulVec, dotProduct]
    have huniv : (∑ k : Fin (radialTruncDim N j),
        truncatedSystemMatrix κ R N j ⟨m, hm⟩ k * c k) =
        ∑ k ∈ Finset.range (radialTruncDim N j),
          triangularSystemEntry κ R j m k * cExt k := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [cExt, k.2]
    rw [huniv]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hm)) fun k _ hnot ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at hnot
    rw [triangularSystemEntry_of_gt κ R j (by omega : m < k), zero_mul]
  rw [funext_iff, funext_iff]
  trans (∀ m < radialTruncDim N j,
      ∑ k ∈ Finset.range (m + 1), triangularSystemEntry κ R j m k * cExt k =
        a ((m : ℤ) + ⌈(j : ℝ) / 2⌉) ((m : ℤ) - ⌊(j : ℝ) / 2⌋))
  · exact ⟨fun h m hm ↦ (hrow m hm).symm.trans (h ⟨m, hm⟩),
      fun h ⟨m, hm⟩ ↦ (hrow m hm).trans (h m hm)⟩
  · rw [forall_lt_sum_triangularSystemEntry_eq_iff hκ hR a j cExt (radialTruncDim N j)]
    exact ⟨fun h ⟨k, hk⟩ ↦ by simpa [cExt, hk] using h k hk,
      fun h k hk ↦ by simpa [cExt, hk] using h ⟨k, hk⟩⟩

/-! ### 4. Quadrature Gram–Schmidt orthonormalization error -/

/-- Quadrature evaluation matrix `Q^{j, N} ∈ ℝ^{Nr × radialTruncDim N j}` with entries
`R_k^j(r_p)` at radial nodes `r : Fin Nr → ℝ`. -/
def gsoEvalMatrix (κ R : ℝ) (N Nr : ℕ) (r : Fin Nr → ℝ) (j : ℕ) :
    Matrix (Fin Nr) (Fin (radialTruncDim N (j : ℤ))) ℝ :=
  Matrix.of fun p k ↦ radialBasisNormedFun κ R (j : ℤ) k.1 (r p)
/-- Entrywise evaluation of `gsoEvalMatrix`. -/
@[simp, grind =] theorem gsoEvalMatrix_apply (κ R : ℝ) (N Nr : ℕ) (r : Fin Nr → ℝ) (j : ℕ)
    (p : Fin Nr) (k : Fin (radialTruncDim N (j : ℤ))) :
    gsoEvalMatrix κ R N Nr r j p k = radialBasisNormedFun κ R (j : ℤ) k.1 (r p) := by rfl
/-- Diagonal quadrature weight matrix `W = diag(ω_0 r_0, …, ω_{Nr - 1} r_{Nr - 1})`. -/
def gsoWeightMatrix {Nr : ℕ} (r ω : Fin Nr → ℝ) : Matrix (Fin Nr) (Fin Nr) ℝ :=
  Matrix.diagonal fun p ↦ ω p * r p
/-- Definitional unfolding of `gsoWeightMatrix`. -/
theorem gsoWeightMatrix_def {Nr : ℕ} (r ω : Fin Nr → ℝ) :
    gsoWeightMatrix r ω = Matrix.diagonal fun p ↦ ω p * r p := by rfl
/-- Diagonal entry of `gsoWeightMatrix`. -/
@[simp, grind =] theorem gsoWeightMatrix_apply_self {Nr : ℕ} (r ω : Fin Nr → ℝ) (p : Fin Nr) :
    gsoWeightMatrix r ω p p = ω p * r p :=
  Matrix.diagonal_apply_eq _ p
/-- Gram defect matrix `(Q^{j, N})ᵀ W Q^{j, N} - I` measuring deviation from weighted discrete
orthonormality at angular mode `j`. -/
def gsoGramDefect (κ R : ℝ) (N Nr : ℕ) (r ω : Fin Nr → ℝ) (j : ℕ) :
    Matrix (Fin (radialTruncDim N (j : ℤ))) (Fin (radialTruncDim N (j : ℤ))) ℝ :=
  (gsoEvalMatrix κ R N Nr r j).transpose * gsoWeightMatrix r ω * gsoEvalMatrix κ R N Nr r j - 1
/-- Definitional unfolding of `gsoGramDefect`. -/
theorem gsoGramDefect_def (κ R : ℝ) (N Nr : ℕ) (r ω : Fin Nr → ℝ) (j : ℕ) :
    gsoGramDefect κ R N Nr r ω j =
      (gsoEvalMatrix κ R N Nr r j).transpose * gsoWeightMatrix r ω *
        gsoEvalMatrix κ R N Nr r j - 1 := by rfl
/-- Mean Gram–Schmidt orthonormalization error `ε_GSO` across angular indices `j ∈ {0, …, 2N}`
measured in the Frobenius matrix norm. -/
def gsoMeanError (κ R : ℝ) (N Nr : ℕ) (r ω : Fin Nr → ℝ) : ℝ :=
  ((N : ℝ) + 1)⁻¹ *
    Real.sqrt (∑ j ∈ Finset.range (2 * N + 1), ‖gsoGramDefect κ R N Nr r ω j‖ ^ 2)
/-- Definitional unfolding of `gsoMeanError`. -/
theorem gsoMeanError_def (κ R : ℝ) (N Nr : ℕ) (r ω : Fin Nr → ℝ) :
    gsoMeanError κ R N Nr r ω =
      ((N : ℝ) + 1)⁻¹ *
        Real.sqrt (∑ j ∈ Finset.range (2 * N + 1), ‖gsoGramDefect κ R N Nr r ω j‖ ^ 2) := by rfl

/-- Explicit sum-of-squares expansion of the squared Frobenius norm `‖gsoGramDefect …‖ ^ 2`. -/
theorem sq_frobeniusNorm_gsoGramDefect (κ R : ℝ) (N Nr : ℕ) (r ω : Fin Nr → ℝ) (j : ℕ) :
    ‖gsoGramDefect κ R N Nr r ω j‖ ^ 2 =
      ∑ k : Fin (radialTruncDim N (j : ℤ)),
        ∑ l : Fin (radialTruncDim N (j : ℤ)), (gsoGramDefect κ R N Nr r ω j k l) ^ 2 := by
  have hnn : 0 ≤ ∑ k : Fin (radialTruncDim N (j : ℤ)),
      ∑ l : Fin (radialTruncDim N (j : ℤ)), ‖gsoGramDefect κ R N Nr r ω j k l‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
/-- Entrywise quadrature sum formula for `(Q^{j, N})ᵀ W Q^{j, N}`. -/
theorem transpose_mul_gsoWeightMatrix_mul_gsoEvalMatrix_apply (κ R : ℝ) (N Nr : ℕ)
    (r ω : Fin Nr → ℝ) (j : ℕ) (k l : Fin (radialTruncDim N (j : ℤ))) :
    ((gsoEvalMatrix κ R N Nr r j).transpose * gsoWeightMatrix r ω *
        gsoEvalMatrix κ R N Nr r j) k l =
      ∑ p : Fin Nr,
        ω p * r p * radialBasisNormedFun κ R (j : ℤ) k.1 (r p) *
          radialBasisNormedFun κ R (j : ℤ) l.1 (r p) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [gsoWeightMatrix_def, Matrix.diagonal_mul, Matrix.transpose_apply, gsoEvalMatrix_apply,
    gsoEvalMatrix_apply]; ring
/-- Nonnegativity of `gsoMeanError`. -/
theorem gsoMeanError_nonneg (κ R : ℝ) (N Nr : ℕ) (r ω : Fin Nr → ℝ) :
    0 ≤ gsoMeanError κ R N Nr r ω :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.sqrt_nonneg _)

/-- When the quadrature rule `(r, ω)` integrates the products `x R_k^j(x) R_l^j(x)` on `(0, 1)`
exactly at angular mode `j`, the Gram defect `gsoGramDefect κ R N Nr r ω j` vanishes. -/
theorem gsoGramDefect_eq_zero_of_exact_quadrature {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    {N Nr : ℕ} {r ω : Fin Nr → ℝ} {j : ℕ}
    (hquad : ∀ k l : Fin (radialTruncDim N (j : ℤ)),
      (∑ p : Fin Nr,
          ω p * r p * radialBasisNormedFun κ R (j : ℤ) k.1 (r p) *
            radialBasisNormedFun κ R (j : ℤ) l.1 (r p)) =
        ∫ x in Ioo (0 : ℝ) 1,
          x * (radialBasisNormedFun κ R (j : ℤ) k.1 x *
            radialBasisNormedFun κ R (j : ℤ) l.1 x)) :
    gsoGramDefect κ R N Nr r ω j = 0 := by
  rw [gsoGramDefect_def, sub_eq_zero]; ext k l
  rw [transpose_mul_gsoWeightMatrix_mul_gsoEvalMatrix_apply, hquad k l,
    integral_mul_radialBasisNormedFun hκ hR (j : ℤ) k.1 l.1, Matrix.one_apply]
  rcases eq_or_ne k l with rfl | hkl
  · simp
  · simp [hkl, Fin.ext_iff.not.mp hkl]
/-- When the quadrature rule `(r, ω)` integrates `x R_k^j(x) R_l^j(x)` on `(0, 1)` exactly for all
`j ≤ 2N` and `k, l < radialTruncDim N j`, the mean error `gsoMeanError κ R N Nr r ω` equals `0`. -/
theorem gsoMeanError_eq_zero_of_exact_quadrature {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    {N Nr : ℕ} {r ω : Fin Nr → ℝ}
    (hquad : ∀ j ≤ 2 * N, ∀ k l : Fin (radialTruncDim N (j : ℤ)),
      (∑ p : Fin Nr,
          ω p * r p * radialBasisNormedFun κ R (j : ℤ) k.1 (r p) *
            radialBasisNormedFun κ R (j : ℤ) l.1 (r p)) =
        ∫ x in Ioo (0 : ℝ) 1,
          x * (radialBasisNormedFun κ R (j : ℤ) k.1 x *
            radialBasisNormedFun κ R (j : ℤ) l.1 x)) :
    gsoMeanError κ R N Nr r ω = 0 := by
  rw [gsoMeanError_def]
  have hsum : (∑ j ∈ Finset.range (2 * N + 1), ‖gsoGramDefect κ R N Nr r ω j‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [gsoGramDefect_eq_zero_of_exact_quadrature hκ hR
        (hquad j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))), norm_zero, sq, mul_zero]
  rw [hsum, Real.sqrt_zero, mul_zero]

/-! ### 5. Block-diagonal system and SVD decoupling -/

/-- Dependent block index `(j, k)` ranging over `j : TruncatedAngularIndex N` and
`k : Fin (radialTruncDim N j.1)`. -/
abbrev BlockSystemIndex (N : ℕ) : Type :=
  Σ j : TruncatedAngularIndex N, Fin (radialTruncDim N j.1)

/-- Symmetric splitting of the total dimension sum `∑_{j = -2N}^{2N} radialTruncDim N j` into
`(N + 1) + 4 ∑_{j = 1}^N j`. -/
theorem sum_radialTruncDim_eq_add_four_mul_sum (N : ℕ) :
    (∑ j ∈ Finset.Icc (-2 * (N : ℤ)) (2 * (N : ℤ)), radialTruncDim N j) =
      (N + 1) + 4 * ∑ j ∈ Finset.Icc 1 N, j := by
  have hpos : (∑ j ∈ Finset.Icc (1 : ℤ) (2 * (N : ℤ)), radialTruncDim N j) =
      2 * ∑ q ∈ Finset.Icc 1 N, q := by
    rw [← sum_Icc_one_two_mul_sub_ceil N]
    refine Finset.sum_bij (fun (j : ℤ) _ ↦ j.toNat)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨(k : ℤ), by rw [Finset.mem_Icc] at hk ⊢; omega, Int.toNat_natCast k⟩) ?_
    intro j hj; rw [Finset.mem_Icc] at hj
    have hj0 : 0 ≤ j := by omega
    have hcast : ((j.toNat : ℕ) : ℝ) = |(j : ℝ)| := by
      rw [abs_of_nonneg (by exact_mod_cast hj0 : (0 : ℝ) ≤ j)]
      exact_mod_cast Int.toNat_of_nonneg hj0
    rw [radialTruncDim_def, hcast]
  have hneg : (∑ j ∈ Finset.Icc (-2 * (N : ℤ)) (-1), radialTruncDim N j) =
      ∑ j ∈ Finset.Icc (1 : ℤ) (2 * (N : ℤ)), radialTruncDim N j :=
    Finset.sum_bij (fun j _ ↦ -j) (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨-j, by rw [Finset.mem_Icc] at hj ⊢; omega, neg_neg j⟩)
      fun j _ ↦ (radialTruncDim_neg N j).symm
  have hpart : Finset.Icc (-2 * (N : ℤ)) (2 * (N : ℤ)) =
      Finset.Icc (-2 * (N : ℤ)) (-1) ∪ (insert (0 : ℤ) (Finset.Icc 1 (2 * (N : ℤ)))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  have hdisj : Disjoint (Finset.Icc (-2 * (N : ℤ)) (-1))
      (insert (0 : ℤ) (Finset.Icc 1 (2 * (N : ℤ)))) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hpart, Finset.sum_union hdisj, Finset.sum_insert (by simp), radialTruncDim_zero, hneg, hpos]
  omega
/-- Closed-form dimension identity
`∑_{j = -2N}^{2N} radialTruncDim N j = (N + 1) * (2N + 1)`. -/
theorem sum_radialTruncDim_eq_mul (N : ℕ) :
    (∑ j ∈ Finset.Icc (-2 * (N : ℤ)) (2 * (N : ℤ)), radialTruncDim N j) =
      (N + 1) * (2 * N + 1) := by
  rw [sum_radialTruncDim_eq_add_four_mul_sum,
    show 4 * ∑ j ∈ Finset.Icc 1 N, j = 2 * (2 * ∑ j ∈ Finset.Icc 1 N, j) by ring,
    two_mul_sum_Icc_id]; ring
/-- Total cardinality `Fintype.card (BlockSystemIndex N) = (N + 1) * (2N + 1)`. -/
theorem card_blockSystemIndex (N : ℕ) :
    Fintype.card (BlockSystemIndex N) = (N + 1) * (2 * N + 1) := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  rw [Finset.univ_eq_attach, Finset.sum_attach _ (fun j ↦ radialTruncDim N j),
    sum_radialTruncDim_eq_mul]

/-- Assembled `(N + 1)(2N + 1) × (N + 1)(2N + 1)` block-diagonal system matrix
`F^N = diag(F^{-2N, N}, …, F^{2N, N})`. -/
def blockSystemMatrix (κ R : ℝ) (N : ℕ) : Matrix (BlockSystemIndex N) (BlockSystemIndex N) ℂ :=
  Matrix.blockDiagonal' fun j : TruncatedAngularIndex N ↦ truncatedSystemMatrix κ R N j.1
/-- Definitional unfolding of `blockSystemMatrix`. -/
theorem blockSystemMatrix_def (κ R : ℝ) (N : ℕ) :
    blockSystemMatrix κ R N =
      Matrix.blockDiagonal' fun j : TruncatedAngularIndex N ↦
        truncatedSystemMatrix κ R N j.1 := by rfl
/-- Diagonal block evaluation of `blockSystemMatrix`. -/
@[simp, grind =] theorem blockSystemMatrix_apply_eq (κ R : ℝ) (N : ℕ)
    (j : TruncatedAngularIndex N) (m k : Fin (radialTruncDim N j.1)) :
    blockSystemMatrix κ R N ⟨j, m⟩ ⟨j, k⟩ = truncatedSystemMatrix κ R N j.1 m k :=
  Matrix.blockDiagonal'_apply_eq
    (m' := fun i : TruncatedAngularIndex N ↦ Fin (radialTruncDim N i.1))
    (n' := fun i : TruncatedAngularIndex N ↦ Fin (radialTruncDim N i.1))
    (fun i ↦ truncatedSystemMatrix κ R N i.1) j m k
/-- Off-diagonal block vanishing of `blockSystemMatrix` when `j₁ ≠ j₂`. -/
theorem blockSystemMatrix_apply_ne (κ R : ℝ) (N : ℕ) {j₁ j₂ : TruncatedAngularIndex N}
    (m : Fin (radialTruncDim N j₁.1)) (k : Fin (radialTruncDim N j₂.1)) (h : j₁ ≠ j₂) :
    blockSystemMatrix κ R N ⟨j₁, m⟩ ⟨j₂, k⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne
    (m' := fun i : TruncatedAngularIndex N ↦ Fin (radialTruncDim N i.1))
    (n' := fun i : TruncatedAngularIndex N ↦ Fin (radialTruncDim N i.1))
    (fun i ↦ truncatedSystemMatrix κ R N i.1) m k h
/-- Vertically concatenated data vector `a^N = [a^{-2N, N}; …; a^{2N, N}]`. -/
def blockDataVec (N : ℕ) (a : ℤ → ℤ → ℂ) (p : BlockSystemIndex N) : ℂ :=
  truncatedDataVec N a p.1.1 p.2
/-- Coordinate evaluation of `blockDataVec`. -/
@[simp, grind =] theorem blockDataVec_apply (N : ℕ) (a : ℤ → ℤ → ℂ) (p : BlockSystemIndex N) :
    blockDataVec N a p = truncatedDataVec N a p.1.1 p.2 := by rfl
/-- Vertically concatenated forward-substitution vector `c^N = [c^{-2N, N}; …; c^{2N, N}]`. -/
def blockForwardSubstVec (κ R : ℝ) (N : ℕ) (a : ℤ → ℤ → ℂ) (p : BlockSystemIndex N) : ℂ :=
  truncatedForwardSubstVec κ R N a p.1.1 p.2
/-- Coordinate evaluation of `blockForwardSubstVec`. -/
@[simp, grind =] theorem blockForwardSubstVec_apply (κ R : ℝ) (N : ℕ) (a : ℤ → ℤ → ℂ)
    (p : BlockSystemIndex N) :
    blockForwardSubstVec κ R N a p = truncatedForwardSubstVec κ R N a p.1.1 p.2 := by rfl

/-- Blockwise evaluation of `(F^N c)_{⟨j, k⟩}` as `(F^{j, N} c^j)_k`. -/
@[simp, grind =] theorem blockSystemMatrix_mulVec_apply (κ R : ℝ) (N : ℕ)
    (c : BlockSystemIndex N → ℂ) (j : TruncatedAngularIndex N)
    (k : Fin (radialTruncDim N j.1)) :
    (blockSystemMatrix κ R N *ᵥ c) ⟨j, k⟩ =
      (truncatedSystemMatrix κ R N j.1 *ᵥ fun l ↦ c ⟨j, l⟩) k := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single j]
  · exact Finset.sum_congr rfl fun l _ ↦ by rw [blockSystemMatrix_apply_eq]
  · intro j' hj'
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [blockSystemMatrix_apply_ne κ R N k l hj'.symm, zero_mul]
/-- Equivalence between the assembled block system `F^N c = a^N` and the `4N + 1` decoupled
systems `F^{j, N} c^j = a^{j, N}`. -/
theorem blockSystemMatrix_mulVec_eq_iff (κ R : ℝ) (N : ℕ) (a : ℤ → ℤ → ℂ)
    (c : BlockSystemIndex N → ℂ) :
    blockSystemMatrix κ R N *ᵥ c = blockDataVec N a ↔
      ∀ j : TruncatedAngularIndex N,
        truncatedSystemMatrix κ R N j.1 *ᵥ (fun l ↦ c ⟨j, l⟩) = truncatedDataVec N a j.1 := by
  rw [funext_iff, Sigma.forall]
  refine forall_congr' fun j ↦ ?_
  rw [funext_iff]
  exact forall_congr' fun k ↦ by rw [blockSystemMatrix_mulVec_apply, blockDataVec_apply]
/-- Unique solvability of the assembled block-diagonal system `F^N c = a^N` by
`blockForwardSubstVec` for `0 < κ` and `0 < R`. -/
theorem blockSystemMatrix_mulVec_eq_iff_forwardSubst {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (N : ℕ) (a : ℤ → ℤ → ℂ) (c : BlockSystemIndex N → ℂ) :
    blockSystemMatrix κ R N *ᵥ c = blockDataVec N a ↔
      c = blockForwardSubstVec κ R N a := by
  rw [blockSystemMatrix_mulVec_eq_iff, funext_iff, Sigma.forall]
  refine forall_congr' fun j ↦ ?_
  rw [truncatedSystemMatrix_mulVec_eq_iff hκ hR N a j.1, funext_iff]; rfl
/-- Determinant factorization `(blockSystemMatrix κ R N).det = ∏ j, det(F^{j, N})`. -/
theorem det_blockSystemMatrix (κ R : ℝ) (N : ℕ) :
    (blockSystemMatrix κ R N).det =
      ∏ j : TruncatedAngularIndex N, (truncatedSystemMatrix κ R N j.1).det :=
  Matrix.det_blockDiagonal' _
/-- Non-vanishing of `(blockSystemMatrix κ R N).det` for `0 < κ` and `0 < R`. -/
theorem det_blockSystemMatrix_ne_zero {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (N : ℕ) :
    (blockSystemMatrix κ R N).det ≠ 0 := by
  rw [det_blockSystemMatrix]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ det_truncatedSystemMatrix_ne_zero hκ hR N j.1
/-- Invertibility of `blockSystemMatrix κ R N` for `0 < κ` and `0 < R`. -/
theorem isUnit_blockSystemMatrix {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (N : ℕ) :
    IsUnit (blockSystemMatrix κ R N) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ (det_blockSystemMatrix_ne_zero hκ hR N))
/-- Block-diagonal decoupling of the normal matrix `(F^N)ᴴ F^N` into
`diag((F^{j, N})ᴴ F^{j, N})`. -/
theorem conjTranspose_mul_blockSystemMatrix (κ R : ℝ) (N : ℕ) :
    (blockSystemMatrix κ R N).conjTranspose * blockSystemMatrix κ R N =
      Matrix.blockDiagonal' fun j : TruncatedAngularIndex N ↦
        (truncatedSystemMatrix κ R N j.1).conjTranspose * truncatedSystemMatrix κ R N j.1 := by
  rw [blockSystemMatrix_def, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]

/-! ### 6. Contrast-coefficient bridge and `L²` convergence of truncated reconstructions -/

/-- Exact determination of `contrastCoeff R hR c κ q j k` from any data matrix `a` agreeing with
`bornDataMatrix R c κ q` on the central `(2N + 1) × (2N + 1)` square `|m|, |n| ≤ N` whenever
`|j| ≤ 2N` and `k ≤ N - ⌈(|j| : ℝ) / 2⌉`. -/
theorem contrastCoeff_eq_forwardSubstCoeff_of_submatrix {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) {N : ℕ}
    {a : ℤ → ℤ → ℂ}
    (ha : ∀ m n : ℤ, |m| ≤ (N : ℤ) → |n| ≤ (N : ℤ) → a m n = bornDataMatrix R c κ q m n)
    {j : ℤ} (hj : |j| ≤ 2 * (N : ℤ)) {k : ℕ} (hk : (k : ℤ) ≤ (N : ℤ) - ⌈(|j| : ℝ) / 2⌉) :
    contrastCoeff R hR c κ q j k = forwardSubstCoeff κ R a j k := by
  rw [contrastCoeff_eq_forwardSubstCoeff hκ hR c q j k]
  exact (forwardSubstCoeff_congr_of_submatrix κ R ha hj hk).symm

/-- Truncated contrast expansion vector `c^{j, N} ∈ ℂ^{radialTruncDim N j}` of the unknown
contrast `q ∈ L²(B_R(c))` at angular frequency `j`. -/
def truncatedContrastVec (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (N : ℕ) (j : ℤ)
    (k : Fin (radialTruncDim N j)) : ℂ :=
  contrastCoeff R hR c κ q j k.1

/-- Unapplied definitional unfolding of `truncatedContrastVec`. -/
theorem truncatedContrastVec_def (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (N : ℕ) (j : ℤ) :
    truncatedContrastVec R hR c κ q N j =
      fun k : Fin (radialTruncDim N j) ↦ contrastCoeff R hR c κ q j k.1 := by rfl

/-- Coordinate evaluation of `truncatedContrastVec`. -/
@[simp, grind =] theorem truncatedContrastVec_apply (R : ℝ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R)))
    (N : ℕ) (j : ℤ) (k : Fin (radialTruncDim N j)) :
    truncatedContrastVec R hR c κ q N j k = contrastCoeff R hR c κ q j k.1 := by rfl

/-- Identification of `truncatedContrastVec` with `truncatedForwardSubstVec` applied to
`bornDataMatrix R c κ q`. -/
theorem truncatedContrastVec_eq_truncatedForwardSubstVec {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R)))
    (N : ℕ) (j : ℤ) :
    truncatedContrastVec R hR c κ q N j =
      truncatedForwardSubstVec κ R N (bornDataMatrix R c κ q) j := by
  ext k; simp [contrastCoeff_eq_forwardSubstCoeff hκ hR c q j k.1]

/-- Direct characterization of `truncatedContrastVec` as the unique solution of the finite
lower-triangular Born system `F^{j, N} v = a^{j, N}` with `a = bornDataMatrix R c κ q`. -/
theorem truncatedSystemMatrix_mulVec_eq_bornDataMatrix_iff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R)))
    (N : ℕ) (j : ℤ) (v : Fin (radialTruncDim N j) → ℂ) :
    truncatedSystemMatrix κ R N j *ᵥ v =
        truncatedDataVec N (bornDataMatrix R c κ q) j ↔
      v = truncatedContrastVec R hR c κ q N j := by
  rw [truncatedSystemMatrix_mulVec_eq_iff hκ hR N (bornDataMatrix R c κ q) j v,
    truncatedContrastVec_eq_truncatedForwardSubstVec hκ hR c q N j]

/-- Vertically concatenated contrast coefficient vector `c^N = [c^{-2N, N}; …; c^{2N, N}]`
indexed by `BlockSystemIndex N`. -/
def blockContrastVec (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (N : ℕ) (p : BlockSystemIndex N) : ℂ :=
  truncatedContrastVec R hR c κ q N p.1.1 p.2

/-- Unapplied definitional unfolding of `blockContrastVec`. -/
theorem blockContrastVec_def (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (N : ℕ) :
    blockContrastVec R hR c κ q N =
      fun p : BlockSystemIndex N ↦ truncatedContrastVec R hR c κ q N p.1.1 p.2 := by rfl

/-- Coordinate evaluation of `blockContrastVec`. -/
@[simp, grind =] theorem blockContrastVec_apply (R : ℝ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R)))
    (N : ℕ) (p : BlockSystemIndex N) :
    blockContrastVec R hR c κ q N p = contrastCoeff R hR c κ q p.1.1 p.2.1 := by rfl

/-- Identification of `blockContrastVec` with `blockForwardSubstVec` applied to
`bornDataMatrix R c κ q`. -/
theorem blockContrastVec_eq_blockForwardSubstVec {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (N : ℕ) :
    blockContrastVec R hR c κ q N =
      blockForwardSubstVec κ R N (bornDataMatrix R c κ q) := by
  ext p; simp [contrastCoeff_eq_forwardSubstCoeff hκ hR c q p.1.1 p.2.1]

/-- Direct characterization of `blockContrastVec` as the unique solution of the assembled
block-diagonal Born system `F^N v = a^N` with `a = bornDataMatrix R c κ q`. -/
theorem blockSystemMatrix_mulVec_eq_bornDataMatrix_iff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R)))
    (N : ℕ) (v : BlockSystemIndex N → ℂ) :
    blockSystemMatrix κ R N *ᵥ v = blockDataVec N (bornDataMatrix R c κ q) ↔
      v = blockContrastVec R hR c κ q N := by
  rw [blockSystemMatrix_mulVec_eq_iff_forwardSubst hκ hR N (bornDataMatrix R c κ q) v,
    blockContrastVec_eq_blockForwardSubstVec hκ hR c q N]

/-- Finite-dimensional contrast reconstruction in `L²(B_R(c))` obtained at truncation index `N` by
summing `blockForwardSubstVec κ R N a` against the rescaled polar basis modes over
`BlockSystemIndex N`. -/
def truncatedReconstructedContrast (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2))
    (κ : ℝ) (N : ℕ) (a : ℤ → ℤ → ℂ) : Lp ℂ 2 (volume.restrict (Metric.ball c R)) :=
  ∑ p : BlockSystemIndex N,
    blockForwardSubstVec κ R N a p • unshiftScaleContrast R hR c (bornPolarMode κ R p.1.1 p.2.1)

/-- Unapplied definitional unfolding of `truncatedReconstructedContrast`. -/
theorem truncatedReconstructedContrast_def (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2))
    (κ : ℝ) (N : ℕ) (a : ℤ → ℤ → ℂ) :
    truncatedReconstructedContrast R hR c κ N a =
      ∑ p : BlockSystemIndex N,
        blockForwardSubstVec κ R N a p •
          unshiftScaleContrast R hR c (bornPolarMode κ R p.1.1 p.2.1) := by rfl

/-- `truncatedReconstructedContrast` at level `N` depends only on the central `(2N + 1) × (2N + 1)`
submatrix `(a m n)_{|m|, |n| ≤ N}`. -/
theorem truncatedReconstructedContrast_congr_of_submatrix (R : ℝ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) (N : ℕ) {a₁ a₂ : ℤ → ℤ → ℂ}
    (ha : ∀ m n : ℤ, |m| ≤ (N : ℤ) → |n| ≤ (N : ℤ) → a₁ m n = a₂ m n) :
    truncatedReconstructedContrast R hR c κ N a₁ =
      truncatedReconstructedContrast R hR c κ N a₂ := by
  rw [truncatedReconstructedContrast_def, truncatedReconstructedContrast_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hj : |p.1.1| ≤ 2 * (N : ℤ) := by
    have hp := Finset.mem_Icc.mp p.1.2
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hk : (p.2.1 : ℤ) ≤ (N : ℤ) - ⌈(|p.1.1| : ℝ) / 2⌉ := by
    have hlt : (p.2.1 : ℤ) < (radialTruncDim N p.1.1 : ℤ) := by exact_mod_cast p.2.2
    rw [natCast_radialTruncDim hj] at hlt; omega
  rw [blockForwardSubstVec_apply, truncatedForwardSubstVec_apply, blockForwardSubstVec_apply,
    truncatedForwardSubstVec_apply, forwardSubstCoeff_congr_of_submatrix κ R ha hj hk]

private def blockSystemIndexEmb (N : ℕ) : BlockSystemIndex N ↪ ℤ × ℕ where
  toFun p := (p.1.1, p.2.1)
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨⟨j₁, hj₁⟩, ⟨k₁, hk₁⟩⟩
    rcases p₂ with ⟨⟨j₂, hj₂⟩, ⟨k₂, hk₂⟩⟩
    have hj : j₁ = j₂ := (Prod.mk.inj h).1
    subst hj
    have hk : k₁ = k₂ := (Prod.mk.inj h).2
    subst hk
    rfl

private lemma tendsto_finset_blockSystemIndexEmb :
    Tendsto (fun N : ℕ ↦ Finset.univ.map (blockSystemIndexEmb N)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup (fun x ↦ x.1.natAbs + x.2 + ⌈(|x.1| : ℝ) / 2⌉.toNat), fun N hN x hx ↦ ?_⟩
  have hle : x.1.natAbs + x.2 + ⌈(|x.1| : ℝ) / 2⌉.toNat ≤ N := (Finset.le_sup hx).trans hN
  have hj_abs : |x.1| ≤ (N : ℤ) := by
    have hnat : (x.1.natAbs : ℤ) = |x.1| := Int.natCast_natAbs x.1
    omega
  have hj_mem : x.1 ∈ Finset.Icc (-2 * (N : ℤ)) (2 * (N : ℤ)) := by
    rw [Finset.mem_Icc]; rw [abs_le] at hj_abs; omega
  have hk_lt : x.2 < radialTruncDim N x.1 := by rw [radialTruncDim_def]; omega
  exact Finset.mem_map.mpr ⟨⟨⟨x.1, hj_mem⟩, ⟨x.2, hk_lt⟩⟩, Finset.mem_univ _, rfl⟩

/-- As the truncation index `N → ∞`, the finite-dimensional contrast reconstruction
`truncatedReconstructedContrast R hR c κ N (bornDataMatrix R c κ q)` converges in
`L²(B_R(c))` to the exact unknown contrast `q`. -/
theorem tendsto_truncatedReconstructedContrast {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) :
    Tendsto (fun N : ℕ ↦ truncatedReconstructedContrast R hR c κ N (bornDataMatrix R c κ q))
      atTop (𝓝 q) := by
  have hconv := (hasSum_forwardSubstCoeff_unshift_bornPolarMode hκ hR c q).comp
    tendsto_finset_blockSystemIndexEmb
  refine hconv.congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  rw [Finset.sum_map, truncatedReconstructedContrast_def]
  rfl

end Papers.arxiv_2606_05977

end
