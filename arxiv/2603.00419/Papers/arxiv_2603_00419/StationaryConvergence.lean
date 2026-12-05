module

public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Papers.arxiv_2603_00419.BlockSplittings

import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Stationary Iterative Convergence and Spectral Clustering of IBS Preconditioners

This module formalizes the stationary iterative convergence analysis and unit-disk spectral
clustering of the four inexact block-splitting (`IBS1`–`IBS4`) preconditioners for the
`3 × 3` block linear system arising from indefinite least squares problems:

1. **Jury's real quadratic root modulus criterion**: Vieta, factored-polynomial, and universal
   complex-root characterizations of `‖α‖ < 1 ∧ ‖β‖ < 1 ↔ |c| < 1 ∧ |b| < 1 + c` for the real
   quadratic `X ^ 2 - b X + c`.
2. **Global stationary convergence of `IBS1`–`IBS4`**: complexified Rayleigh-quotient identities,
   strict spectral-radius bounds `spectralRadius ℂ (Gᵢ.map Complex.ofReal) < 1`, and global
   convergence of `(splittingStep Mᵢ Nᵢ r)^[k] x₀` for `IBS1`/`IBS3` and `IBS2`/`IBS4`.
3. **Positive-semidefinite approximation corollary and zero-eigenvalue analysis**: automatic
   positive-definiteness inheritance under `(Phat - A₁ᵀ * A₁).PosSemidef`, global convergence of
   all four `IBS` methods, sharp real eigenvalue enclosures `(0, 1)` (nonzero eigenvalues) and
   `[0, 1)` (all eigenvalues) for `G₂` and `G₄`, unconditional presence of `0` in the spectra of
   `G₂` and `G₄` whenever `ι₁` or `ι₃` is nonempty, and a concrete `Fin 2 × Fin 2 × Fin 1`
   counterexample satisfying every standing and local positive-definiteness hypothesis.
4. **Unit-disk spectral clustering of preconditioned matrices**: spectrum reflection
   `μ ∈ spectrum ℂ (Mᵢ⁻¹ A) ↔ 1 - μ ∈ spectrum ℂ Gᵢ` and strict open-disk clustering `‖μ - 1‖ < 1`
   for all four preconditioned matrices `M₁⁻¹ A`–`M₄⁻¹ A`.

## Main declarations

- **Jury's real quadratic criterion**:
  `quadratic_roots_norm_lt_one_iff_of_vieta`,
  `quadratic_roots_norm_lt_one_iff`,
  `forall_quadratic_root_norm_lt_one_iff`.
- **Stationary convergence of `IBS1` and `IBS3`**:
  `spectralRadius_ibs1IterMatrix_lt_one`, `spectralRadius_ibs3IterMatrix_lt_one`,
  `tendsto_ibs1_splittingStep_iterate_rhs`, `tendsto_ibs1_splittingStep_iterate`,
  `tendsto_ibs3_splittingStep_iterate_rhs`, `tendsto_ibs3_splittingStep_iterate`,
  `ibs1_ibs3_convergence`.
- **Rayleigh quotient and stationary convergence of `IBS2` and `IBS4`**:
  `exists_rayleigh_eq_of_ibs2IterMatrix_mulVec_eq_smul`,
  `exists_rayleigh_eq_of_ibs4IterMatrix_mulVec_eq_smul`,
  `exists_rayleigh_eq_of_mem_spectrum_ibs2IterMatrix`,
  `exists_rayleigh_eq_of_mem_spectrum_ibs4IterMatrix`,
  `spectralRadius_ibs2IterMatrix_lt_one`, `spectralRadius_ibs4IterMatrix_lt_one`,
  `tendsto_ibs2_splittingStep_iterate_rhs`, `tendsto_ibs2_splittingStep_iterate`,
  `tendsto_ibs4_splittingStep_iterate_rhs`, `tendsto_ibs4_splittingStep_iterate`,
  `ibs2_ibs4_convergence`.
- **Positive-semidefinite approximation corollary and sharp `G₂`/`G₄` spectrum**:
  `posDef_of_ils_posDef_of_sub_posSemidef`,
  `posDef_sub_transpose_mul_self_of_ils_posDef_of_sub_posSemidef`,
  `posDef_two_smul_sub_sub_of_ils_posDef_of_sub_posSemidef`,
  `posDef_two_smul_sub_add_of_ils_posDef_of_sub_posSemidef`,
  `spectralRadius_ibs1IterMatrix_lt_one_of_sub_posSemidef`–
  `spectralRadius_ibs4IterMatrix_lt_one_of_sub_posSemidef`,
  `tendsto_ibs1_splittingStep_iterate_of_sub_posSemidef`–
  `tendsto_ibs4_splittingStep_iterate_of_sub_posSemidef`,
  `ibs_all_convergence_of_sub_posSemidef`,
  `eigenvalue_ibs2IterMatrix_mem_Ioo_of_ne_zero`,
  `eigenvalue_ibs4IterMatrix_mem_Ioo_of_ne_zero`,
  `eigenvalue_ibs2IterMatrix_mem_Ico`, `eigenvalue_ibs4IterMatrix_mem_Ico`,
  `zero_mem_spectrum_ibs2IterMatrix`, `zero_mem_spectrum_ibs4IterMatrix`,
  `coroll1_zero_eigenvalue_counterexample`.
- **Unit-disk spectral clustering around `(1, 0)`**:
  `mem_spectrum_ibs1PrecondMatrix_iff`–`mem_spectrum_ibs4PrecondMatrix_iff`,
  `norm_sub_one_lt_one_of_mem_spectrum_ibs1PrecondMatrix`–
  `norm_sub_one_lt_one_of_mem_spectrum_ibs4PrecondMatrix`,
  `norm_sub_one_lt_one_ibs1PrecondMatrix`–`norm_sub_one_lt_one_ibs4PrecondMatrix`,
  `norm_sub_one_lt_one_ibs1PrecondMatrix_of_sub_posSemidef`–
  `norm_sub_one_lt_one_ibs4PrecondMatrix_of_sub_posSemidef`.

## Source correspondence

Corresponds to Mohaddese Kaveh Shaldehi and Davod Khojasteh Salkuyeh, *"Inexact versions of
several block-splitting preconditioners for indefinite least squares problems"*
(`arXiv:2603.00419`, `Kaveh-Salkuyeh-Rev2.tex`):
- Section 2.1 (`\label{sec.2}`), Lemma 2.1 (`\label{Lem1}`, lines 269–272):
  `quadratic_roots_norm_lt_one_iff_of_vieta`,
  `quadratic_roots_norm_lt_one_iff`,
  `forall_quadratic_root_norm_lt_one_iff`.
- Section 2.1 (`\label{sec.2}`), Theorem 2.2 (`\label{Theo1}`, lines 274–340) and `\eqref{lambda}`:
  `spectralRadius_ibs1IterMatrix_lt_one`–`spectralRadius_ibs4IterMatrix_lt_one`,
  `tendsto_ibs1_splittingStep_iterate_rhs`–`tendsto_ibs4_splittingStep_iterate_rhs`,
  `tendsto_ibs1_splittingStep_iterate`–`tendsto_ibs4_splittingStep_iterate`,
  `ibs1_ibs3_convergence`, `ibs2_ibs4_convergence`,
  `exists_rayleigh_eq_of_ibs2IterMatrix_mulVec_eq_smul`,
  `exists_rayleigh_eq_of_ibs4IterMatrix_mulVec_eq_smul`,
  `exists_rayleigh_eq_of_mem_spectrum_ibs2IterMatrix`,
  `exists_rayleigh_eq_of_mem_spectrum_ibs4IterMatrix`.
- Section 2.1 (`\label{sec.2}`), Corollary 2.3 (`\label{coroll1}`, lines 342–358):
  `posDef_of_ils_posDef_of_sub_posSemidef`,
  `posDef_sub_transpose_mul_self_of_ils_posDef_of_sub_posSemidef`,
  `posDef_two_smul_sub_sub_of_ils_posDef_of_sub_posSemidef`,
  `posDef_two_smul_sub_add_of_ils_posDef_of_sub_posSemidef`,
  `spectralRadius_ibs1IterMatrix_lt_one_of_sub_posSemidef`–
  `spectralRadius_ibs4IterMatrix_lt_one_of_sub_posSemidef`,
  `tendsto_ibs1_splittingStep_iterate_of_sub_posSemidef`–
  `tendsto_ibs4_splittingStep_iterate_of_sub_posSemidef`,
  `ibs_all_convergence_of_sub_posSemidef`,
  `eigenvalue_ibs2IterMatrix_mem_Ioo_of_ne_zero`,
  `eigenvalue_ibs4IterMatrix_mem_Ioo_of_ne_zero`,
  `eigenvalue_ibs2IterMatrix_mem_Ico`, `eigenvalue_ibs4IterMatrix_mem_Ico`,
  `zero_mem_spectrum_ibs2IterMatrix`, `zero_mem_spectrum_ibs4IterMatrix`,
  `coroll1_zero_eigenvalue_counterexample`.
- Section 2.2, spectral clustering around `(1, 0)` (lines 360–364):
  `mem_spectrum_ibs1PrecondMatrix_iff`–`mem_spectrum_ibs4PrecondMatrix_iff`,
  `norm_sub_one_lt_one_of_mem_spectrum_ibs1PrecondMatrix`–
  `norm_sub_one_lt_one_of_mem_spectrum_ibs4PrecondMatrix`,
  `norm_sub_one_lt_one_ibs1PrecondMatrix`–`norm_sub_one_lt_one_ibs4PrecondMatrix`,
  `norm_sub_one_lt_one_ibs1PrecondMatrix_of_sub_posSemidef`–
  `norm_sub_one_lt_one_ibs4PrecondMatrix_of_sub_posSemidef`.
-/

public section

/-! ### 1. Jury's Real Quadratic Root Modulus Criterion -/

namespace Papers.arxiv_2603_00419

open Filter Polynomial
open scoped Topology

private lemma real_vieta_abs_lt_one_iff {b c r₁ r₂ : ℝ}
    (hsum : r₁ + r₂ = b) (hmul : r₁ * r₂ = c) :
    |r₁| < 1 ∧ |r₂| < 1 ↔ |c| < 1 ∧ |b| < 1 + c := by
  rw [abs_lt, abs_lt, abs_lt, abs_lt]
  refine ⟨fun ⟨⟨hr₁_lo, hr₁_hi⟩, ⟨hr₂_lo, hr₂_hi⟩⟩ ↦ ?_, fun ⟨⟨hc_lo, hc_hi⟩, ⟨hb_lo, hb_hi⟩⟩ ↦ ?_⟩
  · have hprod₁ : 0 < (1 - r₁) * (1 - r₂) := mul_pos (by linarith) (by linarith)
    have hprod₂ : 0 < (1 + r₁) * (1 + r₂) := mul_pos (by linarith) (by linarith)
    refine ⟨⟨?_, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    nlinarith [mul_pos (show 0 < 1 + r₁ by linarith) (show 0 < 1 - r₂ by linarith),
      mul_pos (show 0 < 1 - r₁ by linarith) (show 0 < 1 + r₂ by linarith)]
  · have hp₁ : 0 < (1 - r₁) * (1 - r₂) := by nlinarith
    have hs₁ : 0 < (1 - r₁) + (1 - r₂) := by linarith
    have hp₂ : 0 < (1 + r₁) * (1 + r₂) := by nlinarith
    have hs₂ : 0 < (1 + r₁) + (1 + r₂) := by linarith
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- **Jury's real quadratic root modulus criterion (Vieta form)**: for real coefficients `b, c : ℝ`
and complex roots `α, β : ℂ` satisfying `α + β = b` and `α * β = c`, both roots lie strictly inside
the complex unit disk (`‖α‖ < 1 ∧ ‖β‖ < 1`) if and only if `|c| < 1 ∧ |b| < 1 + c`. -/
theorem quadratic_roots_norm_lt_one_iff_of_vieta {b c : ℝ} {α β : ℂ}
    (hsum : α + β = b) (hmul : α * β = c) :
    ‖α‖ < 1 ∧ ‖β‖ < 1 ↔ |c| < 1 ∧ |b| < 1 + c := by
  have hdiff_sq : (α - β) ^ 2 = ((b ^ 2 - 4 * c : ℝ) : ℂ) := by
    push_cast; linear_combination (α + β + (b : ℂ)) * hsum - 4 * hmul
  by_cases hdisc : 0 ≤ b ^ 2 - 4 * c
  · set s : ℝ := Real.sqrt (b ^ 2 - 4 * c)
    have hs_sq : ((s : ℂ)) ^ 2 = (α - β) ^ 2 := by
      rw [hdiff_sq, ← Complex.ofReal_pow, Real.sq_sqrt hdisc]
    let r₁ : ℝ := (b + s) / 2
    let r₂ : ℝ := (b - s) / 2
    have hr_sum : r₁ + r₂ = b := by dsimp [r₁, r₂]; ring
    have hr_mul : r₁ * r₂ = c := by
      have hsq : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc
      dsimp [r₁, r₂]; linear_combination -hsq / 4
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq.symm with hsub | hsub
    · have hα : α = (r₁ : ℂ) := by dsimp [r₁]; push_cast; linear_combination (hsum + hsub) / 2
      have hβ : β = (r₂ : ℂ) := by dsimp [r₂]; push_cast; linear_combination (hsum - hsub) / 2
      rw [hα, hβ, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact real_vieta_abs_lt_one_iff hr_sum hr_mul
    · have hα : α = (r₂ : ℂ) := by dsimp [r₂]; push_cast; linear_combination (hsum + hsub) / 2
      have hβ : β = (r₁ : ℂ) := by dsimp [r₁]; push_cast; linear_combination (hsum - hsub) / 2
      rw [hα, hβ, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        and_comm]
      exact real_vieta_abs_lt_one_iff hr_sum hr_mul
  · push Not at hdisc
    set t : ℝ := Real.sqrt (4 * c - b ^ 2)
    have ht_nonneg : 0 ≤ 4 * c - b ^ 2 := by linarith
    have hc_pos : 0 < c := by nlinarith [sq_nonneg b]
    have ht_sq : (Complex.I * (t : ℂ)) ^ 2 = (α - β) ^ 2 := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt ht_nonneg, hdiff_sq]
      push_cast; ring
    have hconj : star α = β := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht_sq.symm with hsub | hsub
      · have hα : α = ((b : ℂ) + Complex.I * (t : ℂ)) / 2 := by linear_combination (hsum + hsub) / 2
        have hβ : β = ((b : ℂ) - Complex.I * (t : ℂ)) / 2 := by linear_combination (hsum - hsub) / 2
        rw [hα, hβ]; simp [sub_eq_add_neg]
      · have hα : α = ((b : ℂ) - Complex.I * (t : ℂ)) / 2 := by linear_combination (hsum + hsub) / 2
        have hβ : β = ((b : ℂ) + Complex.I * (t : ℂ)) / 2 := by linear_combination (hsum - hsub) / 2
        rw [hα, hβ]; simp [sub_eq_add_neg]
    have hnorm_eq : ‖β‖ = ‖α‖ := by rw [← hconj, norm_star]
    have hnorm_sq : ‖α‖ ^ 2 = c := by
      calc ‖α‖ ^ 2 = ‖α‖ * ‖β‖ := by rw [sq, hnorm_eq]
        _ = ‖α * β‖ := (norm_mul α β).symm
        _ = ‖(c : ℂ)‖ := by rw [hmul]
        _ = c := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
    have hb_lt : |b| < 1 + c := by
      have hsq_lt : |b| ^ 2 < (1 + c) ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (1 - c)]
      nlinarith [abs_nonneg b]
    rw [hnorm_eq, and_self, abs_of_pos hc_pos]
    exact ⟨fun _ ↦ ⟨by nlinarith [norm_nonneg α], hb_lt⟩,
      fun ⟨_, _⟩ ↦ by nlinarith [norm_nonneg α]⟩

/-- **Jury's real quadratic root modulus criterion (factored-polynomial form)**: if `α, β : ℂ`
factor the real quadratic polynomial `X ^ 2 - b X + c` over `ℂ`, then `‖α‖ < 1 ∧ ‖β‖ < 1` holds if
and only if `|c| < 1 ∧ |b| < 1 + c`. -/
theorem quadratic_roots_norm_lt_one_iff {b c : ℝ} {α β : ℂ}
    (hpoly : (X - C α) * (X - C β) = X ^ 2 - C (b : ℂ) * X + C (c : ℂ)) :
    ‖α‖ < 1 ∧ ‖β‖ < 1 ↔ |c| < 1 ∧ |b| < 1 + c := by
  have he0 := congr_arg (eval 0) hpoly
  have he1 := congr_arg (eval 1) hpoly
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C] at he0 he1
  have hmul : α * β = (c : ℂ) := by linear_combination he0
  have hsum : α + β = (b : ℂ) := by linear_combination -he1 + he0
  exact quadratic_roots_norm_lt_one_iff_of_vieta hsum hmul

/-- **Jury's real quadratic root modulus criterion (universal root form)**: for `b, c : ℝ`, every
complex root `z : ℂ` of `z ^ 2 - b * z + c = 0` satisfies `‖z‖ < 1` if and only if
`|c| < 1 ∧ |b| < 1 + c`. -/
theorem forall_quadratic_root_norm_lt_one_iff {b c : ℝ} :
    (∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔ |c| < 1 ∧ |b| < 1 + c := by
  let d : ℂ :=
    if 0 ≤ b ^ 2 - 4 * c then (Real.sqrt (b ^ 2 - 4 * c) : ℂ)
    else Complex.I * (Real.sqrt (4 * c - b ^ 2) : ℂ)
  have hd_sq : d ^ 2 = (b : ℂ) ^ 2 - 4 * (c : ℂ) := by
    dsimp only [d]; split_ifs with hdisc
    · rw [← Complex.ofReal_pow, Real.sq_sqrt hdisc]; push_cast; ring
    · have hneg : 0 ≤ 4 * c - b ^ 2 := by linarith
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hneg]; push_cast; ring
  let α : ℂ := ((b : ℂ) + d) / 2
  let β : ℂ := ((b : ℂ) - d) / 2
  have hsum : α + β = (b : ℂ) := by dsimp [α, β]; ring
  have hmul : α * β = (c : ℂ) := by
    calc α * β = ((b : ℂ) ^ 2 - d ^ 2) / 4 := by dsimp [α, β]; ring
      _ = (c : ℂ) := by rw [hd_sq]; ring
  have hfac : ∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = (z - α) * (z - β) := fun z ↦ by
    rw [← hsum, ← hmul]; ring
  rw [← quadratic_roots_norm_lt_one_iff_of_vieta hsum hmul]
  refine ⟨fun hall ↦ ⟨hall α (by rw [hfac, sub_self, zero_mul]),
      hall β (by rw [hfac, sub_self, mul_zero])⟩,
    fun ⟨hα, hβ⟩ z hz ↦ ?_⟩
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
  rcases hz with rfl | rfl <;> assumption

/-! ### 2. Convergence of the IBS Stationary Iterative Methods -/

open Matrix

section PrivateHelpers

private lemma complexQuadForm_add {I : Type*} [Fintype I] (M₁ M₂ : Matrix I I ℝ) (x : I → ℂ) :
    complexQuadForm (M₁ + M₂) x = complexQuadForm M₁ x + complexQuadForm M₂ x := by
  have hmap : (M₁ + M₂).map Complex.ofReal = M₁.map Complex.ofReal + M₂.map Complex.ofReal := by
    ext i j; simp
  rw [complexQuadForm_def, complexQuadForm_def, complexQuadForm_def, hmap, add_mulVec,
    dotProduct_add, Complex.add_re]

private lemma complexQuadForm_sub {I : Type*} [Fintype I] (M₁ M₂ : Matrix I I ℝ) (x : I → ℂ) :
    complexQuadForm (M₁ - M₂) x = complexQuadForm M₁ x - complexQuadForm M₂ x := by
  have hmap : (M₁ - M₂).map Complex.ofReal = M₁.map Complex.ofReal - M₂.map Complex.ofReal := by
    ext i j; simp
  rw [complexQuadForm_def, complexQuadForm_def, complexQuadForm_def, hmap, sub_mulVec,
    dotProduct_sub, Complex.sub_re]

private lemma isSymm_transpose_mul_self_real {m n : Type*} [Fintype m] (B : Matrix m n ℝ) :
    (Bᵀ * B).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

private lemma posSemidef_transpose_mul_self_real {m n : Type*} [Fintype m] [Finite n]
    (B : Matrix m n ℝ) : (Bᵀ * B).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B

private lemma map_ofReal_transpose_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (y : n → ℂ) :
    Bᵀ.map Complex.ofReal *ᵥ (B.map Complex.ofReal *ᵥ y) =
      (Bᵀ * B).map Complex.ofReal *ᵥ y := by
  have hmul : Bᵀ.map Complex.ofReal * B.map Complex.ofReal = (Bᵀ * B).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  rw [mulVec_mulVec, hmul]

private lemma splittingIterMatrix_map_ofReal_mulVec_eq_smul_iff
    {I : Type*} [Fintype I] [DecidableEq I] {M N : Matrix I I ℝ} (hM : IsUnit M)
    (μ : ℂ) (v : I → ℂ) :
    (splittingIterMatrix M N).map Complex.ofReal *ᵥ v = μ • v ↔
      N.map Complex.ofReal *ᵥ v = μ • (M.map Complex.ofReal *ᵥ v) := by
  rw [← splittingIterMatrix_map_ofReal hM, splittingIterMatrix_def]
  have hMC : IsUnit (M.map Complex.ofReal) := isUnit_map_ofReal_iff.mpr hM
  have hdet : IsUnit (M.map Complex.ofReal).det :=
    (M.map Complex.ofReal).isUnit_iff_isUnit_det.mp hMC
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congr_arg ((M.map Complex.ofReal) *ᵥ ·) h
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul,
      mulVec_smul] at hmul
  · have hmul := congr_arg ((M.map Complex.ofReal)⁻¹ *ᵥ ·) h
    rwa [mulVec_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at hmul

private lemma norm_lt_one_of_ibs_odd_blocks
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef)
    {μ : ℂ} {y : ι₂ → ℂ} {z : ι₃ → ℂ} (hy : y ≠ 0)
    (hmid : (Phat - A₁ᵀ * A₁).map Complex.ofReal *ᵥ y - A₂ᵀ.map Complex.ofReal *ᵥ z =
      μ • (Phat.map Complex.ofReal *ᵥ y))
    (hbot : -(A₂.map Complex.ofReal *ᵥ y) = μ • z) :
    ‖μ‖ < 1 := by
  have hscaled := congr_arg (μ • ·) hmid
  rw [smul_sub, ← mulVec_smul (A₂ᵀ.map Complex.ofReal) μ z, ← hbot, mulVec_neg,
    map_ofReal_transpose_mul_mulVec, sub_neg_eq_add, smul_smul, ← sq] at hscaled
  have hdot := congr_arg (star y ⬝ᵥ ·) hscaled
  have hsymP : Phat.IsSymm := hPhat.isHermitian.isSymm
  have hsymD : (Phat - A₁ᵀ * A₁).IsSymm := hsymP.sub (isSymm_transpose_mul_self_real A₁)
  have hsymA₂ : (A₂ᵀ * A₂).IsSymm := isSymm_transpose_mul_self_real A₂
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hsymD.star_dotProduct_map_ofReal_mulVec_eq_ofReal,
    hsymA₂.star_dotProduct_map_ofReal_mulVec_eq_ofReal,
    hsymP.star_dotProduct_map_ofReal_mulVec_eq_ofReal] at hdot
  set qP : ℝ := complexQuadForm Phat y
  set qD : ℝ := complexQuadForm (Phat - A₁ᵀ * A₁) y
  set qA₂ : ℝ := complexQuadForm (A₂ᵀ * A₂) y
  have hqP_pos : 0 < qP := hPhat.complexQuadForm_pos hy
  have hqP_ne : (qP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqP_pos.ne'
  have hroot : μ ^ 2 - ((qD / qP : ℝ) : ℂ) * μ + ((-qA₂ / qP : ℝ) : ℂ) = 0 := by
    push_cast; apply mul_right_cancel₀ hqP_ne; rw [zero_mul]
    calc (μ ^ 2 - (qD : ℂ) / (qP : ℂ) * μ + -(qA₂ : ℂ) / (qP : ℂ)) * (qP : ℂ)
        = μ ^ 2 * (qP : ℂ) - (μ * (qD : ℂ) + (qA₂ : ℂ)) := by field_simp [hqP_ne]; ring
      _ = 0 := sub_eq_zero.mpr hdot.symm
  have hqA₂_nn : 0 ≤ qA₂ := (posSemidef_transpose_mul_self_real A₂).complexQuadForm_nonneg y
  have hq2_pos : 0 < qP - qA₂ := by
    simpa [qP, qA₂, complexQuadForm_sub] using h2.complexQuadForm_pos hy
  have hspd_pos : 0 < qP - qD - qA₂ := by
    have heq : A₁ᵀ * A₁ - A₂ᵀ * A₂ = Phat - (Phat - A₁ᵀ * A₁) - A₂ᵀ * A₂ := by abel
    have hpos := hspd.complexQuadForm_pos hy
    rwa [heq, complexQuadForm_sub, complexQuadForm_sub] at hpos
  have hq1_pos : 0 < qP + qD - qA₂ := by
    have heq : (2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂ =
        Phat + (Phat - A₁ᵀ * A₁) - A₂ᵀ * A₂ := by rw [two_smul]; abel
    have hpos := h1.complexQuadForm_pos hy
    rwa [heq, complexQuadForm_sub, complexQuadForm_add] at hpos
  have hc_lt : |-qA₂ / qP| < 1 := by
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hqA₂_nn hqP_pos.le), div_lt_one hqP_pos]
    linarith
  have hb_lt : |qD / qP| < 1 + (-qA₂ / qP) := by
    have hrhs : 1 + (-qA₂ / qP) = (qP - qA₂) / qP := by field_simp [hqP_pos.ne']; ring
    rw [hrhs, abs_div, abs_of_pos hqP_pos, div_lt_div_iff_of_pos_right hqP_pos, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact forall_quadratic_root_norm_lt_one_iff.mpr ⟨hc_lt, hb_lt⟩ μ hroot

private lemma rayleigh_eq_of_ibs_even_blocks
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) {μ : ℂ} {y : ι₂ → ℂ} {z : ι₃ → ℂ} (hy : y ≠ 0)
    (hmid : (Phat - A₁ᵀ * A₁).map Complex.ofReal *ᵥ y =
      μ • (Phat.map Complex.ofReal *ᵥ y + A₂ᵀ.map Complex.ofReal *ᵥ z))
    (hbot : -(A₂.map Complex.ofReal *ᵥ y) = μ • z) :
    μ = ((complexQuadForm (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) y /
      complexQuadForm Phat y : ℝ) : ℂ) := by
  rw [smul_add, ← mulVec_smul (A₂ᵀ.map Complex.ofReal) μ z, ← hbot, mulVec_neg,
    map_ofReal_transpose_mul_mulVec] at hmid
  have hmap_add : (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).map Complex.ofReal =
      (Phat - A₁ᵀ * A₁).map Complex.ofReal + (A₂ᵀ * A₂).map Complex.ofReal := by
    ext i j; simp
  have hcomb :
      (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).map Complex.ofReal *ᵥ y =
        μ • (Phat.map Complex.ofReal *ᵥ y) := by
    rw [hmap_add, add_mulVec, hmid]; abel
  have hdot := congr_arg (star y ⬝ᵥ ·) hcomb
  have hsymP : Phat.IsSymm := hPhat.isHermitian.isSymm
  have hsymNum : (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).IsSymm :=
    (hsymP.sub (isSymm_transpose_mul_self_real A₁)).add (isSymm_transpose_mul_self_real A₂)
  rw [dotProduct_smul, smul_eq_mul,
    hsymNum.star_dotProduct_map_ofReal_mulVec_eq_ofReal,
    hsymP.star_dotProduct_map_ofReal_mulVec_eq_ofReal] at hdot
  have hqP_ne : (complexQuadForm Phat y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hPhat.complexQuadForm_pos hy).ne'
  push_cast
  exact eq_div_of_mul_eq hqP_ne hdot.symm

private lemma norm_lt_one_of_rayleigh_eq
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef)
    {μ : ℂ} {y : ι₂ → ℂ} (hy : y ≠ 0)
    (hμ : μ = ((complexQuadForm (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) y /
      complexQuadForm Phat y : ℝ) : ℂ)) :
    ‖μ‖ < 1 := by
  set qP : ℝ := complexQuadForm Phat y
  set qN : ℝ := complexQuadForm (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) y
  have hqP_pos : 0 < qP := hPhat.complexQuadForm_pos hy
  have hhi : qN < qP := by
    have heq : A₁ᵀ * A₁ - A₂ᵀ * A₂ = Phat - (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) := by abel
    have hpos := hspd.complexQuadForm_pos hy
    rw [heq, complexQuadForm_sub] at hpos; linarith
  have hlo : -qP < qN := by
    have heq : (2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂ =
        Phat + (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) := by rw [two_smul]; abel
    have hpos := h.complexQuadForm_pos hy
    rw [heq, complexQuadForm_add] at hpos; linarith
  rw [hμ, Complex.norm_real, Real.norm_eq_abs, abs_lt, lt_div_iff₀ hqP_pos, div_lt_iff₀ hqP_pos]
  exact ⟨by linarith, by linarith⟩

private lemma exists_vec3_middle_zero_ne_zero {ι₁ ι₂ ι₃ : Type*} (h : Nonempty ι₁ ∨ Nonempty ι₃) :
    ∃ (x : ι₁ → ℂ) (z : ι₃ → ℂ), vec3 x (0 : ι₂ → ℂ) z ≠ 0 := by
  rcases h with h₁ | h₃
  · obtain ⟨i₀⟩ := h₁
    exact ⟨fun _ ↦ 1, 0, fun h0 ↦ one_ne_zero (congr_fun (vec3_eq_zero_iff.mp h0).1 i₀)⟩
  · obtain ⟨k₀⟩ := h₃
    exact ⟨0, fun _ ↦ 1, fun h0 ↦ one_ne_zero (congr_fun (vec3_eq_zero_iff.mp h0).2.2 k₀)⟩

private lemma zero_mem_spectrum_splittingIterMatrix_of_mulVec_eq_zero
    {I : Type*} [Fintype I] [DecidableEq I] {M N : Matrix I I ℝ}
    {v : I → ℂ} (hv : v ≠ 0) (hNv : N.map Complex.ofReal *ᵥ v = 0) :
    (0 : ℂ) ∈ spectrum ℂ ((splittingIterMatrix M N).map Complex.ofReal) := by
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, ?_⟩
  rw [splittingIterMatrix_def,
    show (M⁻¹ * N).map Complex.ofReal = M⁻¹.map Complex.ofReal * N.map Complex.ofReal from
      Complex.ofRealHom.mapMatrix.map_mul M⁻¹ N,
    ← mulVec_mulVec, hNv, mulVec_zero, zero_smul]

end PrivateHelpers

section Theorem22Part1

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- Under positive-definiteness of `Phat`, `A₁ᵀ * A₁ - A₂ᵀ * A₂`,
`2 • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂`, and `Phat - A₂ᵀ * A₂`, the `IBS1` iteration matrix has complex
spectral radius strictly less than `1`. -/
theorem spectralRadius_ibs1IterMatrix_lt_one
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef) :
    spectralRadius ℂ ((ibs1IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 := by
  rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro μ v hv heig
  by_cases hμ : μ = 0
  · simp [hμ]
  · rw [ibs1IterMatrix_def,
      splittingIterMatrix_map_ofReal_mulVec_eq_smul_iff
        (isUnit_ibs1M_iff.mpr hPhat.isUnit)] at heig
    rw [← vec3_surjective v] at hv heig
    set x := fun i ↦ v (Sum.inl (Sum.inl i))
    set y := fun j ↦ v (Sum.inl (Sum.inr j))
    set z := fun k ↦ v (Sum.inr k)
    rw [ibs1N_map_ofReal_mulVec_vec3, ibs1M_map_ofReal_mulVec_vec3, vec3_smul,
      vec3_ext_iff] at heig
    rcases heig with ⟨htop, hmid, hbot⟩
    have hy : y ≠ 0 := fun hy0 ↦ hv <| by
      rw [hy0, mulVec_zero, neg_zero] at htop hbot
      exact vec3_eq_zero_iff.mpr ⟨(smul_eq_zero.mp htop.symm).resolve_left hμ, hy0,
        (smul_eq_zero.mp hbot.symm).resolve_left hμ⟩
    exact norm_lt_one_of_ibs_odd_blocks hPhat hspd h1 h2 hy hmid hbot

/-- Under positive-definiteness of `Phat`, `A₁ᵀ * A₁ - A₂ᵀ * A₂`,
`2 • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂`, and `Phat - A₂ᵀ * A₂`, the `IBS3` iteration matrix has complex
spectral radius strictly less than `1`. -/
theorem spectralRadius_ibs3IterMatrix_lt_one
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef) :
    spectralRadius ℂ ((ibs3IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 := by
  rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro μ v hv heig
  by_cases hμ : μ = 0
  · simp [hμ]
  · rw [ibs3IterMatrix_def,
      splittingIterMatrix_map_ofReal_mulVec_eq_smul_iff
        (isUnit_ibs3M_iff.mpr hPhat.isUnit)] at heig
    rw [← vec3_surjective v] at hv heig
    set x := fun i ↦ v (Sum.inl (Sum.inl i))
    set y := fun j ↦ v (Sum.inl (Sum.inr j))
    set z := fun k ↦ v (Sum.inr k)
    rw [ibs3N_map_ofReal_mulVec_vec3, ibs3M_map_ofReal_mulVec_vec3, vec3_smul,
      vec3_ext_iff] at heig
    rcases heig with ⟨htop, hmid, hbot⟩
    have hy : y ≠ 0 := fun hy0 ↦ hv <| by
      rw [hy0, mulVec_zero, add_zero] at htop
      rw [hy0, mulVec_zero, neg_zero] at hbot
      exact vec3_eq_zero_iff.mpr ⟨(smul_eq_zero.mp htop.symm).resolve_left hμ, hy0,
        (smul_eq_zero.mp hbot.symm).resolve_left hμ⟩
    exact norm_lt_one_of_ibs_odd_blocks hPhat hspd h1 h2 hy hmid hbot

/-- Global stationary convergence of the `IBS1` iteration for an arbitrary right-hand side `r` and
initial guess `x₀` under the `IBS1`/`IBS3` positive-definiteness conditions. -/
theorem tendsto_ibs1_splittingStep_iterate_rhs
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef) (r x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    Tendsto (fun k : ℕ ↦ (splittingStep (ibs1M ι₁ ι₃ Phat) (ibs1N A₁ A₂ Phat) r)^[k] x₀)
      atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ r)) := by
  have hrho := spectralRadius_ibs1IterMatrix_lt_one hPhat hspd h1 h2
  rw [ibs1IterMatrix_def] at hrho
  exact (forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one
    (isMatrixSplitting_ibs1_of_posDef A₁ A₂ hPhat)
    (isUnit_ilsBlockMatrix_of_posDef hspd)).mpr hrho r x₀

/-- Global stationary convergence of the `IBS1` iteration to the unique solution of the indefinite
least squares `3 × 3` block system for any `b₁`, `b₂`, and initial guess `x₀`. -/
theorem tendsto_ibs1_splittingStep_iterate
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    Tendsto (fun k : ℕ ↦
        (splittingStep (ibs1M ι₁ ι₃ Phat) (ibs1N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
      atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) :=
  tendsto_ibs1_splittingStep_iterate_rhs hPhat hspd h1 h2 (ilsBlockRhs A₁ b₁ b₂) x₀

/-- Global stationary convergence of the `IBS3` iteration for an arbitrary right-hand side `r` and
initial guess `x₀` under the `IBS1`/`IBS3` positive-definiteness conditions. -/
theorem tendsto_ibs3_splittingStep_iterate_rhs
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef) (r x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    Tendsto (fun k : ℕ ↦ (splittingStep (ibs3M ι₃ A₁ Phat) (ibs3N A₁ A₂ Phat) r)^[k] x₀)
      atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ r)) := by
  have hrho := spectralRadius_ibs3IterMatrix_lt_one hPhat hspd h1 h2
  rw [ibs3IterMatrix_def] at hrho
  exact (forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one
    (isMatrixSplitting_ibs3_of_posDef A₁ A₂ hPhat)
    (isUnit_ilsBlockMatrix_of_posDef hspd)).mpr hrho r x₀

/-- Global stationary convergence of the `IBS3` iteration to the unique solution of the indefinite
least squares `3 × 3` block system for any `b₁`, `b₂`, and initial guess `x₀`. -/
theorem tendsto_ibs3_splittingStep_iterate
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    Tendsto (fun k : ℕ ↦
        (splittingStep (ibs3M ι₃ A₁ Phat) (ibs3N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
      atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) :=
  tendsto_ibs3_splittingStep_iterate_rhs hPhat hspd h1 h2 (ilsBlockRhs A₁ b₁ b₂) x₀

/-- Combined spectral-radius and global stationary convergence theorem for the `IBS1` and `IBS3`
iterative methods. -/
theorem ibs1_ibs3_convergence
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef) :
    spectralRadius ℂ ((ibs1IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs3IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      (∀ (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ),
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs1M ι₁ ι₃ Phat) (ibs1N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂))) ∧
      (∀ (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ),
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs3M ι₃ A₁ Phat) (ibs3N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂))) :=
  ⟨spectralRadius_ibs1IterMatrix_lt_one hPhat hspd h1 h2,
    spectralRadius_ibs3IterMatrix_lt_one hPhat hspd h1 h2,
    tendsto_ibs1_splittingStep_iterate hPhat hspd h1 h2,
    tendsto_ibs3_splittingStep_iterate hPhat hspd h1 h2⟩

end Theorem22Part1

section Theorem22Part2

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- **Rayleigh-quotient representation for nonzero `IBS2` eigenpairs**: when `Phat` is symmetric
positive definite, every nonzero eigenpair `(μ, v)` of
`(ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal` with `μ ≠ 0` admits a nonzero middle-block vector
`y : ι₂ → ℂ` with `μ = complexQuadForm (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) y / complexQuadForm Phat y`. -/
theorem exists_rayleigh_eq_of_ibs2IterMatrix_mulVec_eq_smul
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) {μ : ℂ} {v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℂ}
    (hv : v ≠ 0) (heig : (ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal *ᵥ v = μ • v)
    (hμ : μ ≠ 0) :
    ∃ y : ι₂ → ℂ, y ≠ 0 ∧
      μ = ((complexQuadForm (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) y /
        complexQuadForm Phat y : ℝ) : ℂ) := by
  rw [ibs2IterMatrix_def,
    splittingIterMatrix_map_ofReal_mulVec_eq_smul_iff
      (isUnit_ibs2M_iff.mpr hPhat.isUnit)] at heig
  rw [← vec3_surjective v] at hv heig
  set x := fun i ↦ v (Sum.inl (Sum.inl i))
  set y := fun j ↦ v (Sum.inl (Sum.inr j))
  set z := fun k ↦ v (Sum.inr k)
  rw [ibs2N_map_ofReal_mulVec_vec3, ibs2M_map_ofReal_mulVec_vec3, vec3_smul,
    vec3_ext_iff] at heig
  rcases heig with ⟨htop, hmid, hbot⟩
  have hy : y ≠ 0 := fun hy0 ↦ hv <| by
    rw [hy0, mulVec_zero, neg_zero] at htop hbot
    exact vec3_eq_zero_iff.mpr ⟨(smul_eq_zero.mp htop.symm).resolve_left hμ, hy0,
      (smul_eq_zero.mp hbot.symm).resolve_left hμ⟩
  exact ⟨y, hy, rayleigh_eq_of_ibs_even_blocks hPhat hy hmid hbot⟩

/-- **Rayleigh-quotient representation for nonzero `IBS4` eigenpairs**: when `Phat` is symmetric
positive definite, every nonzero eigenpair `(μ, v)` of
`(ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal` with `μ ≠ 0` admits a nonzero middle-block vector
`y : ι₂ → ℂ` with `μ = complexQuadForm (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) y / complexQuadForm Phat y`. -/
theorem exists_rayleigh_eq_of_ibs4IterMatrix_mulVec_eq_smul
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) {μ : ℂ} {v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℂ}
    (hv : v ≠ 0) (heig : (ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal *ᵥ v = μ • v)
    (hμ : μ ≠ 0) :
    ∃ y : ι₂ → ℂ, y ≠ 0 ∧
      μ = ((complexQuadForm (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) y /
        complexQuadForm Phat y : ℝ) : ℂ) := by
  rw [ibs4IterMatrix_def,
    splittingIterMatrix_map_ofReal_mulVec_eq_smul_iff
      (isUnit_ibs4M_iff.mpr hPhat.isUnit)] at heig
  rw [← vec3_surjective v] at hv heig
  set x := fun i ↦ v (Sum.inl (Sum.inl i))
  set y := fun j ↦ v (Sum.inl (Sum.inr j))
  set z := fun k ↦ v (Sum.inr k)
  rw [ibs4N_map_ofReal_mulVec_vec3, ibs4M_map_ofReal_mulVec_vec3, vec3_smul,
    vec3_ext_iff] at heig
  rcases heig with ⟨htop, hmid, hbot⟩
  have hy : y ≠ 0 := fun hy0 ↦ hv <| by
    rw [hy0, mulVec_zero, add_zero] at htop
    rw [hy0, mulVec_zero, neg_zero] at hbot
    exact vec3_eq_zero_iff.mpr ⟨(smul_eq_zero.mp htop.symm).resolve_left hμ, hy0,
      (smul_eq_zero.mp hbot.symm).resolve_left hμ⟩
  exact ⟨y, hy, rayleigh_eq_of_ibs_even_blocks hPhat hy hmid hbot⟩

/-- Spectrum version of `exists_rayleigh_eq_of_ibs2IterMatrix_mulVec_eq_smul` for any
nonzero complex eigenvalue `μ` of `ibs2IterMatrix A₁ A₂ Phat`. -/
theorem exists_rayleigh_eq_of_mem_spectrum_ibs2IterMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) {μ : ℂ}
    (hmem : μ ∈ spectrum ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal)) (hμ : μ ≠ 0) :
    ∃ y : ι₂ → ℂ, y ≠ 0 ∧
      μ = ((complexQuadForm (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) y /
        complexQuadForm Phat y : ℝ) : ℂ) := by
  obtain ⟨v, hv, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem
  exact exists_rayleigh_eq_of_ibs2IterMatrix_mulVec_eq_smul hPhat hv heig hμ

/-- Spectrum version of `exists_rayleigh_eq_of_ibs4IterMatrix_mulVec_eq_smul` for any
nonzero complex eigenvalue `μ` of `ibs4IterMatrix A₁ A₂ Phat`. -/
theorem exists_rayleigh_eq_of_mem_spectrum_ibs4IterMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) {μ : ℂ}
    (hmem : μ ∈ spectrum ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal)) (hμ : μ ≠ 0) :
    ∃ y : ι₂ → ℂ, y ≠ 0 ∧
      μ = ((complexQuadForm (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) y /
        complexQuadForm Phat y : ℝ) : ℂ) := by
  obtain ⟨v, hv, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem
  exact exists_rayleigh_eq_of_ibs4IterMatrix_mulVec_eq_smul hPhat hv heig hμ

/-- Under positive-definiteness of `Phat`, `A₁ᵀ * A₁ - A₂ᵀ * A₂`, and
`2 • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂`, the `IBS2` iteration matrix has complex spectral radius strictly
less than `1`. -/
theorem spectralRadius_ibs2IterMatrix_lt_one
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef) :
    spectralRadius ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 := by
  rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro μ v hv heig
  by_cases hμ : μ = 0
  · simp [hμ]
  · obtain ⟨y, hy, hray⟩ := exists_rayleigh_eq_of_ibs2IterMatrix_mulVec_eq_smul hPhat hv heig hμ
    exact norm_lt_one_of_rayleigh_eq hPhat hspd h hy hray

/-- Under positive-definiteness of `Phat`, `A₁ᵀ * A₁ - A₂ᵀ * A₂`, and
`2 • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂`, the `IBS4` iteration matrix has complex spectral radius strictly
less than `1`. -/
theorem spectralRadius_ibs4IterMatrix_lt_one
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef) :
    spectralRadius ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 := by
  rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro μ v hv heig
  by_cases hμ : μ = 0
  · simp [hμ]
  · obtain ⟨y, hy, hray⟩ := exists_rayleigh_eq_of_ibs4IterMatrix_mulVec_eq_smul hPhat hv heig hμ
    exact norm_lt_one_of_rayleigh_eq hPhat hspd h hy hray

/-- Global stationary convergence of the `IBS2` iteration for an arbitrary right-hand side `r` and
initial guess `x₀` under `(2 • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef`. -/
theorem tendsto_ibs2_splittingStep_iterate_rhs
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef) (r x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    Tendsto (fun k : ℕ ↦ (splittingStep (ibs2M ι₁ A₂ Phat) (ibs2N A₁ A₂ Phat) r)^[k] x₀)
      atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ r)) := by
  have hrho := spectralRadius_ibs2IterMatrix_lt_one hPhat hspd h
  rw [ibs2IterMatrix_def] at hrho
  exact (forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one
    (isMatrixSplitting_ibs2_of_posDef A₁ A₂ hPhat)
    (isUnit_ilsBlockMatrix_of_posDef hspd)).mpr hrho r x₀

/-- Global stationary convergence of the `IBS2` iteration to the unique solution of the indefinite
least squares `3 × 3` block system for any `b₁`, `b₂`, and initial guess `x₀`. -/
theorem tendsto_ibs2_splittingStep_iterate
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    Tendsto (fun k : ℕ ↦
        (splittingStep (ibs2M ι₁ A₂ Phat) (ibs2N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
      atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) :=
  tendsto_ibs2_splittingStep_iterate_rhs hPhat hspd h (ilsBlockRhs A₁ b₁ b₂) x₀

/-- Global stationary convergence of the `IBS4` iteration for an arbitrary right-hand side `r` and
initial guess `x₀` under `(2 • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef`. -/
theorem tendsto_ibs4_splittingStep_iterate_rhs
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef) (r x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    Tendsto (fun k : ℕ ↦ (splittingStep (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat) r)^[k] x₀)
      atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ r)) := by
  have hrho := spectralRadius_ibs4IterMatrix_lt_one hPhat hspd h
  rw [ibs4IterMatrix_def] at hrho
  exact (forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one
    (isMatrixSplitting_ibs4_of_posDef A₁ A₂ hPhat)
    (isUnit_ilsBlockMatrix_of_posDef hspd)).mpr hrho r x₀

/-- Global stationary convergence of the `IBS4` iteration to the unique solution of the indefinite
least squares `3 × 3` block system for any `b₁`, `b₂`, and initial guess `x₀`. -/
theorem tendsto_ibs4_splittingStep_iterate
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    Tendsto (fun k : ℕ ↦
        (splittingStep (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
      atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) :=
  tendsto_ibs4_splittingStep_iterate_rhs hPhat hspd h (ilsBlockRhs A₁ b₁ b₂) x₀

/-- Combined spectral-radius and global stationary convergence theorem for the `IBS2` and `IBS4`
iterative methods. -/
theorem ibs2_ibs4_convergence
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef) :
    spectralRadius ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      (∀ (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ),
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs2M ι₁ A₂ Phat) (ibs2N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂))) ∧
      (∀ (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ),
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂))) :=
  ⟨spectralRadius_ibs2IterMatrix_lt_one hPhat hspd h,
    spectralRadius_ibs4IterMatrix_lt_one hPhat hspd h,
    tendsto_ibs2_splittingStep_iterate hPhat hspd h,
    tendsto_ibs4_splittingStep_iterate hPhat hspd h⟩

end Theorem22Part2

/-! ### 3. SPSD Approximation Corollary, Sharp Spectrum of `G₂`/`G₄`, and Counterexample -/

section SubPosSemidefInherited

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₃]

/-- If `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite and `Phat - A₁ᵀ * A₁` is positive semidefinite,
then `Phat` is positive definite. -/
theorem posDef_of_ils_posDef_of_sub_posSemidef [Finite ι₂]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef) :
    Phat.PosDef := by
  simpa only [add_sub_cancel] using
    (posDef_transpose_mul_self_of_ils_posDef hspd).add_posSemidef hdiff

/-- If `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite and `Phat - A₁ᵀ * A₁` is positive semidefinite,
then `Phat - A₂ᵀ * A₂` is positive definite. -/
theorem posDef_sub_transpose_mul_self_of_ils_posDef_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef) :
    (Phat - A₂ᵀ * A₂).PosDef := by
  have heq : (A₁ᵀ * A₁ - A₂ᵀ * A₂) + (Phat - A₁ᵀ * A₁) = Phat - A₂ᵀ * A₂ := by abel
  exact heq ▸ hspd.add_posSemidef hdiff

/-- If `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite and `Phat - A₁ᵀ * A₁` is positive semidefinite,
then `2 • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite. -/
theorem posDef_two_smul_sub_sub_of_ils_posDef_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef) :
    ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef := by
  have heq :
      (A₁ᵀ * A₁ - A₂ᵀ * A₂) + ((Phat - A₁ᵀ * A₁) + (Phat - A₁ᵀ * A₁)) =
        (2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂ := by rw [two_smul]; abel
  exact heq ▸ hspd.add_posSemidef (hdiff.add hdiff)

/-- If `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite and `Phat - A₁ᵀ * A₁` is positive semidefinite,
then `2 • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂` is positive definite. -/
theorem posDef_two_smul_sub_add_of_ils_posDef_of_sub_posSemidef [Finite ι₂]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef) :
    ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef := by
  have hA₂ : (A₂ᵀ * A₂).PosSemidef := posSemidef_transpose_mul_self_real A₂
  have heq :
      ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂) + (A₂ᵀ * A₂ + A₂ᵀ * A₂) =
        (2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂ := by abel
  exact heq ▸
    (posDef_two_smul_sub_sub_of_ils_posDef_of_sub_posSemidef hspd hdiff).add_posSemidef
      (hA₂.add hA₂)

end SubPosSemidefInherited

private lemma rayleigh_mem_Ioo_zero_one_of_sub_posSemidef
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    {μ : ℂ} (hne : μ ≠ 0) {y : ι₂ → ℂ} (hy : y ≠ 0)
    (hray : μ = ((complexQuadForm (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) y /
      complexQuadForm Phat y : ℝ) : ℂ)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 1 := by
  have hPhat : Phat.PosDef := posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff
  set qP : ℝ := complexQuadForm Phat y
  set qN : ℝ := complexQuadForm (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) y
  have hqP_pos : 0 < qP := hPhat.complexQuadForm_pos hy
  have hqN_nn : 0 ≤ qN :=
    (hdiff.add (posSemidef_transpose_mul_self_real A₂)).complexQuadForm_nonneg y
  have hdiv_nn : 0 ≤ qN / qP := div_nonneg hqN_nn hqP_pos.le
  have hdiv_ne : qN / qP ≠ 0 := fun h0 ↦ hne (by rw [hray, h0, Complex.ofReal_zero])
  have hdiv_lt : qN / qP < 1 := by
    rw [div_lt_one hqP_pos]
    have heq : A₁ᵀ * A₁ - A₂ᵀ * A₂ = Phat - (Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂) := by abel
    have hpos := hspd.complexQuadForm_pos hy
    rw [heq, complexQuadForm_sub] at hpos; linarith
  rw [hray, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, lt_of_le_of_ne hdiv_nn hdiv_ne.symm, hdiv_lt⟩

section Corollary23

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, the `IBS1` iteration
matrix has spectral radius strictly less than `1`. -/
theorem spectralRadius_ibs1IterMatrix_lt_one_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef) :
    spectralRadius ℂ ((ibs1IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 :=
  spectralRadius_ibs1IterMatrix_lt_one
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff) hspd
    (posDef_two_smul_sub_sub_of_ils_posDef_of_sub_posSemidef hspd hdiff)
    (posDef_sub_transpose_mul_self_of_ils_posDef_of_sub_posSemidef hspd hdiff)

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, the `IBS2` iteration
matrix has spectral radius strictly less than `1`. -/
theorem spectralRadius_ibs2IterMatrix_lt_one_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef) :
    spectralRadius ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 :=
  spectralRadius_ibs2IterMatrix_lt_one
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff) hspd
    (posDef_two_smul_sub_add_of_ils_posDef_of_sub_posSemidef hspd hdiff)

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, the `IBS3` iteration
matrix has spectral radius strictly less than `1`. -/
theorem spectralRadius_ibs3IterMatrix_lt_one_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef) :
    spectralRadius ℂ ((ibs3IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 :=
  spectralRadius_ibs3IterMatrix_lt_one
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff) hspd
    (posDef_two_smul_sub_sub_of_ils_posDef_of_sub_posSemidef hspd hdiff)
    (posDef_sub_transpose_mul_self_of_ils_posDef_of_sub_posSemidef hspd hdiff)

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, the `IBS4` iteration
matrix has spectral radius strictly less than `1`. -/
theorem spectralRadius_ibs4IterMatrix_lt_one_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef) :
    spectralRadius ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 :=
  spectralRadius_ibs4IterMatrix_lt_one
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff) hspd
    (posDef_two_smul_sub_add_of_ils_posDef_of_sub_posSemidef hspd hdiff)

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, the `IBS1` stationary
method converges globally for every `b₁`, `b₂`, and initial guess `x₀`. -/
theorem tendsto_ibs1_splittingStep_iterate_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    Tendsto (fun k : ℕ ↦
        (splittingStep (ibs1M ι₁ ι₃ Phat) (ibs1N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
      atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) :=
  tendsto_ibs1_splittingStep_iterate
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff) hspd
    (posDef_two_smul_sub_sub_of_ils_posDef_of_sub_posSemidef hspd hdiff)
    (posDef_sub_transpose_mul_self_of_ils_posDef_of_sub_posSemidef hspd hdiff) b₁ b₂ x₀

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, the `IBS2` stationary
method converges globally for every `b₁`, `b₂`, and initial guess `x₀`. -/
theorem tendsto_ibs2_splittingStep_iterate_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    Tendsto (fun k : ℕ ↦
        (splittingStep (ibs2M ι₁ A₂ Phat) (ibs2N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
      atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) :=
  tendsto_ibs2_splittingStep_iterate
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff) hspd
    (posDef_two_smul_sub_add_of_ils_posDef_of_sub_posSemidef hspd hdiff) b₁ b₂ x₀

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, the `IBS3` stationary
method converges globally for every `b₁`, `b₂`, and initial guess `x₀`. -/
theorem tendsto_ibs3_splittingStep_iterate_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    Tendsto (fun k : ℕ ↦
        (splittingStep (ibs3M ι₃ A₁ Phat) (ibs3N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
      atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) :=
  tendsto_ibs3_splittingStep_iterate
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff) hspd
    (posDef_two_smul_sub_sub_of_ils_posDef_of_sub_posSemidef hspd hdiff)
    (posDef_sub_transpose_mul_self_of_ils_posDef_of_sub_posSemidef hspd hdiff) b₁ b₂ x₀

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, the `IBS4` stationary
method converges globally for every `b₁`, `b₂`, and initial guess `x₀`. -/
theorem tendsto_ibs4_splittingStep_iterate_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    Tendsto (fun k : ℕ ↦
        (splittingStep (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
      atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) :=
  tendsto_ibs4_splittingStep_iterate
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff) hspd
    (posDef_two_smul_sub_add_of_ils_posDef_of_sub_posSemidef hspd hdiff) b₁ b₂ x₀

/-- Combined global convergence theorem for all four `IBS` stationary iterative methods (`IBS1`–
`IBS4`) whenever `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite and `Phat - A₁ᵀ * A₁` is positive
semidefinite. -/
theorem ibs_all_convergence_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef) :
    spectralRadius ℂ ((ibs1IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs3IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      (∀ (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ),
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs1M ι₁ ι₃ Phat) (ibs1N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs2M ι₁ A₂ Phat) (ibs2N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs3M ι₃ A₁ Phat) (ibs3N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂))) :=
  ⟨spectralRadius_ibs1IterMatrix_lt_one_of_sub_posSemidef hspd hdiff,
    spectralRadius_ibs2IterMatrix_lt_one_of_sub_posSemidef hspd hdiff,
    spectralRadius_ibs3IterMatrix_lt_one_of_sub_posSemidef hspd hdiff,
    spectralRadius_ibs4IterMatrix_lt_one_of_sub_posSemidef hspd hdiff,
    fun b₁ b₂ x₀ ↦
      ⟨tendsto_ibs1_splittingStep_iterate_of_sub_posSemidef hspd hdiff b₁ b₂ x₀,
        tendsto_ibs2_splittingStep_iterate_of_sub_posSemidef hspd hdiff b₁ b₂ x₀,
        tendsto_ibs3_splittingStep_iterate_of_sub_posSemidef hspd hdiff b₁ b₂ x₀,
        tendsto_ibs4_splittingStep_iterate_of_sub_posSemidef hspd hdiff b₁ b₂ x₀⟩⟩

/-- **Sharp nonzero-eigenvalue enclosure for `G₂`**: under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and
`(Phat - A₁ᵀ * A₁).PosSemidef`, every **nonzero** complex eigenvalue `μ` of
`ibs2IterMatrix A₁ A₂ Phat` is real and lies strictly in `(0, 1)`. -/
theorem eigenvalue_ibs2IterMatrix_mem_Ioo_of_ne_zero
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal))
    (hne : μ ≠ 0) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 1 := by
  obtain ⟨y, hy, hray⟩ := exists_rayleigh_eq_of_mem_spectrum_ibs2IterMatrix
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff) hμ hne
  exact rayleigh_mem_Ioo_zero_one_of_sub_posSemidef hspd hdiff hne hy hray

/-- **Sharp nonzero-eigenvalue enclosure for `G₄`**: under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and
`(Phat - A₁ᵀ * A₁).PosSemidef`, every **nonzero** complex eigenvalue `μ` of
`ibs4IterMatrix A₁ A₂ Phat` is real and lies strictly in `(0, 1)`. -/
theorem eigenvalue_ibs4IterMatrix_mem_Ioo_of_ne_zero
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal))
    (hne : μ ≠ 0) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 1 := by
  obtain ⟨y, hy, hray⟩ := exists_rayleigh_eq_of_mem_spectrum_ibs4IterMatrix
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff) hμ hne
  exact rayleigh_mem_Ioo_zero_one_of_sub_posSemidef hspd hdiff hne hy hray

/-- **Sharp full-spectrum enclosure for `G₂`**: under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and
`(Phat - A₁ᵀ * A₁).PosSemidef`, every complex eigenvalue `μ` of `ibs2IterMatrix A₁ A₂ Phat` is real
and lies in `[0, 1)`. -/
theorem eigenvalue_ibs2IterMatrix_mem_Ico
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ico 0 1 := by
  by_cases hne : μ = 0
  · subst hne; simp
  · obtain ⟨him, hlo, hhi⟩ := eigenvalue_ibs2IterMatrix_mem_Ioo_of_ne_zero hspd hdiff hμ hne
    exact ⟨him, hlo.le, hhi⟩

/-- **Sharp full-spectrum enclosure for `G₄`**: under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and
`(Phat - A₁ᵀ * A₁).PosSemidef`, every complex eigenvalue `μ` of `ibs4IterMatrix A₁ A₂ Phat` is real
and lies in `[0, 1)`. -/
theorem eigenvalue_ibs4IterMatrix_mem_Ico
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ico 0 1 := by
  by_cases hne : μ = 0
  · subst hne; simp
  · obtain ⟨him, hlo, hhi⟩ := eigenvalue_ibs4IterMatrix_mem_Ioo_of_ne_zero hspd hdiff hμ hne
    exact ⟨him, hlo.le, hhi⟩

/-- Whenever `ι₁` or `ι₃` is nonempty, `0` lies in the complex spectrum of
`ibs2IterMatrix A₁ A₂ Phat`. -/
theorem zero_mem_spectrum_ibs2IterMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (h : Nonempty ι₁ ∨ Nonempty ι₃) :
    (0 : ℂ) ∈ spectrum ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) := by
  obtain ⟨x, z, hv⟩ := exists_vec3_middle_zero_ne_zero (ι₂ := ι₂) h
  rw [ibs2IterMatrix_def]
  refine zero_mem_spectrum_splittingIterMatrix_of_mulVec_eq_zero hv ?_
  simp only [ibs2N_map_ofReal_mulVec_vec3, mulVec_zero, neg_zero, vec3_zero]

/-- Whenever `ι₁` or `ι₃` is nonempty, `0` lies in the complex spectrum of
`ibs4IterMatrix A₁ A₂ Phat`. -/
theorem zero_mem_spectrum_ibs4IterMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (h : Nonempty ι₁ ∨ Nonempty ι₃) :
    (0 : ℂ) ∈ spectrum ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) := by
  obtain ⟨x, z, hv⟩ := exists_vec3_middle_zero_ne_zero (ι₂ := ι₂) h
  rw [ibs4IterMatrix_def]
  refine zero_mem_spectrum_splittingIterMatrix_of_mulVec_eq_zero hv ?_
  simp only [ibs4N_map_ofReal_mulVec_vec3, mulVec_zero, neg_zero, vec3_zero]

end Corollary23

/-- **Non-degenerate counterexample to open-interval `(0, 1)` spectrum inclusion for `G₂` and
`G₄`**: on `ι₁ = Fin 2`, `ι₂ = Fin 2`, `ι₃ = Fin 1` with `A₁ = 1`, `A₂ = [[1 / 2, 0]]`, and
`Phat = 2 • 1`, all standing and local positive-definiteness assumptions hold
(`A₁ᵀ A₁ - A₂ᵀ A₂ ≻ 0`, `Phat ≻ 0`, `Phat - A₁ᵀ A₁ ≻ 0`, `A₂ ≠ 0`), yet `0` belongs to the spectra
of both `G₂` and `G₄` and `0 ∉ Set.Ioo (0 : ℝ) 1`. -/
theorem coroll1_zero_eigenvalue_counterexample :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0]]
    let Phat : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧
      Phat.PosDef ∧
      (Phat - A₁ᵀ * A₁).PosDef ∧
      (Phat - A₁ᵀ * A₁).PosSemidef ∧
      A₂ ≠ 0 ∧
      (0 : ℂ) ∈ spectrum ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) ∧
      (0 : ℂ) ∈ spectrum ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) ∧
      (0 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := by
  dsimp only
  set A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  set A₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0]]
  set Phat : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef := by
    have heq : A₁ᵀ * A₁ - A₂ᵀ * A₂ = diagonal ![3 / 4, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, A₂, Matrix.mul_apply]; norm_num
    rw [heq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hPhat : Phat.PosDef := by
    have heq : Phat = diagonal ![2, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Phat]
    rw [heq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdiff_pd : (Phat - A₁ᵀ * A₁).PosDef := by
    have heq : Phat - A₁ᵀ * A₁ = 1 := by simp [Phat, A₁, two_smul]
    rw [heq]; exact PosDef.one
  have hA₂_ne : A₂ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; simp [A₂] at h00
  exact ⟨hspd, hPhat, hdiff_pd, hdiff_pd.posSemidef, hA₂_ne,
    zero_mem_spectrum_ibs2IterMatrix (Or.inl inferInstance),
    zero_mem_spectrum_ibs4IterMatrix (Or.inl inferInstance), by simp⟩

/-! ### 4. Spectral Clustering of Preconditioned Matrices in the Open Unit Disk Around `(1, 0)` -/

section SpectralClustering

private lemma mem_spectrum_of_one_sub_eq {I : Type*} [Fintype I] [DecidableEq I]
    {G P : Matrix I I ℝ} (hGP : 1 - G = P) (μ : ℂ) :
    μ ∈ spectrum ℂ (P.map Complex.ofReal) ↔ 1 - μ ∈ spectrum ℂ (G.map Complex.ofReal) := by
  have hmap : P.map Complex.ofReal = 1 - G.map Complex.ofReal := by
    rw [← hGP]
    change Complex.ofRealHom.mapMatrix (1 - G) = 1 - Complex.ofRealHom.mapMatrix G
    rw [map_sub, map_one]
  rw [hmap, mem_spectrum_iff_exists_mulVec_eq_smul, mem_spectrum_iff_exists_mulVec_eq_smul]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [sub_mulVec, one_mulVec, sub_smul, one_smul]
  exact ⟨fun h ↦ by rw [← h, sub_sub_self], fun h ↦ by rw [h, sub_sub_self]⟩

private lemma norm_sub_one_lt_one_of_one_sub_eq {I : Type*} [Fintype I] [DecidableEq I]
    {G P : Matrix I I ℝ} (hGP : 1 - G = P)
    (hrho : spectralRadius ℂ (G.map Complex.ofReal) < 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (P.map Complex.ofReal)) :
    ‖μ - 1‖ < 1 := by
  have h1μ : 1 - μ ∈ spectrum ℂ (G.map Complex.ofReal) :=
    (mem_spectrum_of_one_sub_eq hGP μ).mp hμ
  obtain ⟨v, hv, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp h1μ
  rw [norm_sub_rev]
  exact spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one.mp hrho (1 - μ) v hv heig

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- When `Phat` is invertible, `μ` lies in the complex spectrum of `ibs1PrecondMatrix A₁ A₂ Phat`
if and only if `1 - μ` lies in the complex spectrum of `ibs1IterMatrix A₁ A₂ Phat`. -/
theorem mem_spectrum_ibs1PrecondMatrix_iff
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (μ : ℂ) :
    μ ∈ spectrum ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal) ↔
      1 - μ ∈ spectrum ℂ ((ibs1IterMatrix A₁ A₂ Phat).map Complex.ofReal) :=
  mem_spectrum_of_one_sub_eq (one_sub_ibs1IterMatrix A₁ A₂ hP) μ

/-- When `Phat` is invertible, `μ` lies in the complex spectrum of `ibs2PrecondMatrix A₁ A₂ Phat`
if and only if `1 - μ` lies in the complex spectrum of `ibs2IterMatrix A₁ A₂ Phat`. -/
theorem mem_spectrum_ibs2PrecondMatrix_iff
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (μ : ℂ) :
    μ ∈ spectrum ℂ ((ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal) ↔
      1 - μ ∈ spectrum ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) :=
  mem_spectrum_of_one_sub_eq (one_sub_ibs2IterMatrix A₁ A₂ hP) μ

/-- When `Phat` is invertible, `μ` lies in the complex spectrum of `ibs3PrecondMatrix A₁ A₂ Phat`
if and only if `1 - μ` lies in the complex spectrum of `ibs3IterMatrix A₁ A₂ Phat`. -/
theorem mem_spectrum_ibs3PrecondMatrix_iff
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (μ : ℂ) :
    μ ∈ spectrum ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal) ↔
      1 - μ ∈ spectrum ℂ ((ibs3IterMatrix A₁ A₂ Phat).map Complex.ofReal) :=
  mem_spectrum_of_one_sub_eq (one_sub_ibs3IterMatrix A₁ A₂ hP) μ

/-- When `Phat` is invertible, `μ` lies in the complex spectrum of `ibs4PrecondMatrix A₁ A₂ Phat`
if and only if `1 - μ` lies in the complex spectrum of `ibs4IterMatrix A₁ A₂ Phat`. -/
theorem mem_spectrum_ibs4PrecondMatrix_iff
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (μ : ℂ) :
    μ ∈ spectrum ℂ ((ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal) ↔
      1 - μ ∈ spectrum ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) :=
  mem_spectrum_of_one_sub_eq (one_sub_ibs4IterMatrix A₁ A₂ hP) μ

/-- Whenever `Phat` is invertible and `ibs1IterMatrix A₁ A₂ Phat` has spectral radius `< 1`, every
eigenvalue `μ` of `ibs1PrecondMatrix A₁ A₂ Phat` satisfies `‖μ - 1‖ < 1`. -/
theorem norm_sub_one_lt_one_of_mem_spectrum_ibs1PrecondMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (hrho : spectralRadius ℂ ((ibs1IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    ‖μ - 1‖ < 1 :=
  norm_sub_one_lt_one_of_one_sub_eq (one_sub_ibs1IterMatrix A₁ A₂ hP) hrho hμ

/-- Whenever `Phat` is invertible and `ibs2IterMatrix A₁ A₂ Phat` has spectral radius `< 1`, every
eigenvalue `μ` of `ibs2PrecondMatrix A₁ A₂ Phat` satisfies `‖μ - 1‖ < 1`. -/
theorem norm_sub_one_lt_one_of_mem_spectrum_ibs2PrecondMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (hrho : spectralRadius ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    ‖μ - 1‖ < 1 :=
  norm_sub_one_lt_one_of_one_sub_eq (one_sub_ibs2IterMatrix A₁ A₂ hP) hrho hμ

/-- Whenever `Phat` is invertible and `ibs3IterMatrix A₁ A₂ Phat` has spectral radius `< 1`, every
eigenvalue `μ` of `ibs3PrecondMatrix A₁ A₂ Phat` satisfies `‖μ - 1‖ < 1`. -/
theorem norm_sub_one_lt_one_of_mem_spectrum_ibs3PrecondMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (hrho : spectralRadius ℂ ((ibs3IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    ‖μ - 1‖ < 1 :=
  norm_sub_one_lt_one_of_one_sub_eq (one_sub_ibs3IterMatrix A₁ A₂ hP) hrho hμ

/-- Whenever `Phat` is invertible and `ibs4IterMatrix A₁ A₂ Phat` has spectral radius `< 1`, every
eigenvalue `μ` of `ibs4PrecondMatrix A₁ A₂ Phat` satisfies `‖μ - 1‖ < 1`. -/
theorem norm_sub_one_lt_one_of_mem_spectrum_ibs4PrecondMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (hrho : spectralRadius ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    ‖μ - 1‖ < 1 :=
  norm_sub_one_lt_one_of_one_sub_eq (one_sub_ibs4IterMatrix A₁ A₂ hP) hrho hμ

/-- Under the `IBS1`/`IBS3` positive-definiteness conditions, every eigenvalue `μ` of
`ibs1PrecondMatrix A₁ A₂ Phat` lies in the open unit disk `‖μ - 1‖ < 1` around `(1, 0)`. -/
theorem norm_sub_one_lt_one_ibs1PrecondMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    ‖μ - 1‖ < 1 :=
  norm_sub_one_lt_one_of_mem_spectrum_ibs1PrecondMatrix hPhat.isUnit
    (spectralRadius_ibs1IterMatrix_lt_one hPhat hspd h1 h2) hμ

/-- Under the `IBS1`/`IBS3` positive-definiteness conditions, every eigenvalue `μ` of
`ibs3PrecondMatrix A₁ A₂ Phat` lies in the open unit disk `‖μ - 1‖ < 1` around `(1, 0)`. -/
theorem norm_sub_one_lt_one_ibs3PrecondMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    ‖μ - 1‖ < 1 :=
  norm_sub_one_lt_one_of_mem_spectrum_ibs3PrecondMatrix hPhat.isUnit
    (spectralRadius_ibs3IterMatrix_lt_one hPhat hspd h1 h2) hμ

/-- Under `(2 • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef`, every eigenvalue `μ` of
`ibs2PrecondMatrix A₁ A₂ Phat` lies in the open unit disk `‖μ - 1‖ < 1` around `(1, 0)`. -/
theorem norm_sub_one_lt_one_ibs2PrecondMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    ‖μ - 1‖ < 1 :=
  norm_sub_one_lt_one_of_mem_spectrum_ibs2PrecondMatrix hPhat.isUnit
    (spectralRadius_ibs2IterMatrix_lt_one hPhat hspd h) hμ

/-- Under `(2 • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef`, every eigenvalue `μ` of
`ibs4PrecondMatrix A₁ A₂ Phat` lies in the open unit disk `‖μ - 1‖ < 1` around `(1, 0)`. -/
theorem norm_sub_one_lt_one_ibs4PrecondMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    ‖μ - 1‖ < 1 :=
  norm_sub_one_lt_one_of_mem_spectrum_ibs4PrecondMatrix hPhat.isUnit
    (spectralRadius_ibs4IterMatrix_lt_one hPhat hspd h) hμ

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, every eigenvalue `μ`
of `ibs1PrecondMatrix A₁ A₂ Phat` satisfies `‖μ - 1‖ < 1`. -/
theorem norm_sub_one_lt_one_ibs1PrecondMatrix_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    ‖μ - 1‖ < 1 :=
  norm_sub_one_lt_one_of_mem_spectrum_ibs1PrecondMatrix
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff).isUnit
    (spectralRadius_ibs1IterMatrix_lt_one_of_sub_posSemidef hspd hdiff) hμ

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, every eigenvalue `μ`
of `ibs2PrecondMatrix A₁ A₂ Phat` satisfies `‖μ - 1‖ < 1`. -/
theorem norm_sub_one_lt_one_ibs2PrecondMatrix_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    ‖μ - 1‖ < 1 :=
  norm_sub_one_lt_one_of_mem_spectrum_ibs2PrecondMatrix
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff).isUnit
    (spectralRadius_ibs2IterMatrix_lt_one_of_sub_posSemidef hspd hdiff) hμ

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, every eigenvalue `μ`
of `ibs3PrecondMatrix A₁ A₂ Phat` satisfies `‖μ - 1‖ < 1`. -/
theorem norm_sub_one_lt_one_ibs3PrecondMatrix_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    ‖μ - 1‖ < 1 :=
  norm_sub_one_lt_one_of_mem_spectrum_ibs3PrecondMatrix
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff).isUnit
    (spectralRadius_ibs3IterMatrix_lt_one_of_sub_posSemidef hspd hdiff) hμ

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, every eigenvalue `μ`
of `ibs4PrecondMatrix A₁ A₂ Phat` satisfies `‖μ - 1‖ < 1`. -/
theorem norm_sub_one_lt_one_ibs4PrecondMatrix_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    ‖μ - 1‖ < 1 :=
  norm_sub_one_lt_one_of_mem_spectrum_ibs4PrecondMatrix
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff).isUnit
    (spectralRadius_ibs4IterMatrix_lt_one_of_sub_posSemidef hspd hdiff) hμ

end SpectralClustering

end Papers.arxiv_2603_00419
