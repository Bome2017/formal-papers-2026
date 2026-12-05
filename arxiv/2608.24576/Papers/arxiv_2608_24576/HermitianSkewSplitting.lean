module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie, "Efficient
   Hermitian and skew-Hermitian splitting methods for linear systems in micromagnetic
   simulations", arXiv:2608.24576 (v1), https://arxiv.org/abs/2608.24576v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.SpectralSet
public import PaperLib.LinearAlgebra.Matrix.SkewSymmetric.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Algebra.Star.Module

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Hermitian and Skew-Hermitian Splitting (HSS) Theory

Formalization of Section 3.1 of Yingxi Miao and Changjian Xie, *Efficient Hermitian and
skew-Hermitian splitting methods for linear systems in micromagnetic simulations*
(`arXiv:2608.24576v1`), proved under standard Lean axioms on the canonical upstream carriers
`Matrix.hermitianPart`, `skewAdjointPart`, `Matrix.IsSkewHermitian`, `Matrix.symmetricPart`, and
`Matrix.IsStrictlyAccretive`.

## Source correspondence
`BDF3_Scheme_DE_no_tilde_algebra.tex`:
- Section 3.1, eqs. (3.1)–(3.2), lines 1115–1131:
  `hermitianPart_add_skewAdjointPart`, `isSkewHermitian_skewAdjointPart`,
  `skewAdjointPart_eq_I_smul_skewHermitianPart`, `eq_hermitianPart_and_skewAdjointPart_of_add_eq`,
  `re_eq_zero_of_mem_spectrum_of_conjTranspose_eq_neg`, `im_eq_zero_of_mem_spectrum_hermitianPart`,
  `isStrictlyAccretive_iff_posDef_hermitianPart`,
  `isStrictlyAccretive_map_ofReal_iff_posDef_symmetricPart`, `isStrictlyAccretive_map_ofReal_iff`.
- Section 3.1, Theorem 3.1 (`\label{thm:HSS-convergence}`, eqs. (3.3)–(3.5)): `hssHalfStep`,
  `hssStep`, `hssIterMatrix`, `hssSplitM`, `hssSplitN`, `hssSigma`, `isMatrixSplitting_hss`,
  `hssSigma_eq_sSup_spectrum`, `hssSigma_eq_sSup_spectrum_complex`, `l2_opNorm_conj_hssIterMatrix`,
  `hssStep_sub_sol_eq_hssIterMatrix_pow`, `hss_convergence`,
  `spectralRadius_hssIterMatrix_eq_of_isHermitian`, `hss_nonHermitian_witness`.
- Section 3.1, Corollary 3.2 (`\label{cor:HSS-opt-beta}`, eqs. (3.6)–(3.7)) and line 1170:
  `hssOptBeta`, `hssSigma_eq_max`, `hssSigma_eq_sSup_Icc`, `hss_optimal_beta`,
  `IsOptimalSpectralRadiusParam`, `isOptimalSpectralRadiusParam_hssOptBeta_of_isHermitian`.

## Formalization notes
Section 3.1 (lines 1124–1125) remarks that positive real parts of complex eigenvalues of `B`
yield positive eigenvalues of `H` (strict accretivity); the explicit non-Hermitian
counterexample to that implication and the valid converse direction (`B.IsStrictlyAccretive`
implies positive real parts for all complex eigenvalues of `B`) are proved in
`Papers/arxiv_2608_24576/SchemeConvergence.lean` and summarized in
`Papers/arxiv_2608_24576/README.md` (`## Formalization Notes`).
-/

public section
open Filter Matrix
open scoped ComplexOrder ENNReal Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2608_24576

section Decomposition
variable {I : Type*}

theorem hermitianPart_add_skewAdjointPart (B : Matrix I I ℂ) :
    B.hermitianPart + (skewAdjointPart ℝ B : Matrix I I ℂ) = B := by
  ext i j
  simp only [Matrix.add_apply, Matrix.hermitianPart_apply, skewAdjointPart_apply_coe,
    Matrix.smul_apply, Matrix.sub_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Complex.real_smul, invOf_eq_inv]
  push_cast; ring

theorem isSkewHermitian_skewAdjointPart (B : Matrix I I ℂ) :
    ((skewAdjointPart ℝ B : Matrix I I ℂ)).IsSkewHermitian :=
  Matrix.isSkewHermitian_iff_mem_skewAdjoint.mpr (skewAdjointPart ℝ B).2

theorem conjTranspose_skewAdjointPart (B : Matrix I I ℂ) :
    ((skewAdjointPart ℝ B : Matrix I I ℂ))ᴴ = -(skewAdjointPart ℝ B : Matrix I I ℂ) :=
  (isSkewHermitian_skewAdjointPart B).conjTranspose_eq

theorem skewAdjointPart_eq_I_smul_skewHermitianPart (B : Matrix I I ℂ) :
    (skewAdjointPart ℝ B : Matrix I I ℂ) = Complex.I • B.skewHermitianPart :=
  (Matrix.eq_hermitianPart_and_I_smul_skewHermitianPart_of_add
    (hermitianPart_add_skewAdjointPart B).symm B.isHermitian_hermitianPart
    (isSkewHermitian_skewAdjointPart B)).2

theorem skewAdjointPart_eq_zero_of_isHermitian {B : Matrix I I ℂ} (hB : B.IsHermitian) :
    (skewAdjointPart ℝ B : Matrix I I ℂ) = 0 := by
  ext i j
  simp only [skewAdjointPart_apply_coe, Matrix.smul_apply, star_eq_conjTranspose, hB.eq, sub_self,
    smul_zero, Matrix.zero_apply]

/-- Uniqueness of the Hermitian/skew-Hermitian decomposition `B = H + S`. -/
theorem eq_hermitianPart_and_skewAdjointPart_of_add_eq {B H S : Matrix I I ℂ}
    (hB : B = H + S) (hH : H.IsHermitian) (hS : Sᴴ = -S) :
    H = B.hermitianPart ∧ S = (skewAdjointPart ℝ B : Matrix I I ℂ) := by
  have h := Matrix.eq_hermitianPart_and_I_smul_skewHermitianPart_of_add
    hB hH ((Matrix.isSkewHermitian_def _).mpr hS)
  exact ⟨h.1, h.2.trans (skewAdjointPart_eq_I_smul_skewHermitianPart B).symm⟩
end Decomposition

section AccretiveAndSkewSpectrum
variable {I : Type*} [Fintype I]

theorem re_dotProduct_mulVec_eq_zero_of_conjTranspose_eq_neg {S : Matrix I I ℂ} (hS : Sᴴ = -S)
    (x : I → ℂ) : (star x ⬝ᵥ (S *ᵥ x)).re = 0 :=
  ((Matrix.isSkewHermitian_def _).mpr hS).re_dotProduct_mulVec_self x

private lemma re_dotProduct_self_pos {x : I → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ x).re ∧ (star x ⬝ᵥ x).im = 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hre : (star x ⬝ᵥ x).re = ∑ i : I, Complex.normSq (x i) := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    exact Finset.sum_congr rfl fun i _ ↦ (Complex.normSq_apply (x i)).symm
  refine ⟨hre ▸ Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩, ?_⟩
  simp only [dotProduct, Complex.im_sum, Pi.star_apply, RCLike.star_def, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]; exact Finset.sum_eq_zero fun _ _ ↦ by ring

private lemma exists_eigenvector_of_mem_spectrum [DecidableEq I] {T : Matrix I I ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ T) : ∃ v : I → ℂ, v ≠ 0 ∧ T *ᵥ v = μ • v := by
  have hroot : T.charpoly.eval μ = 0 := mem_spectrum_iff_isRoot_charpoly.mp hμ
  rw [eval_charpoly, show scalar I μ - T = -(T - μ • 1) by
    ext i j; by_cases hij : i = j <;> simp [hij], det_neg, mul_eq_zero] at hroot
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_mulVec_eq_zero_iff.mpr (hroot.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  exact ⟨v, hv_ne, sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)⟩

/-- Every eigenvalue in `spectrum ℂ S` of a skew-Hermitian matrix `Sᴴ = -S` has zero real part. -/
theorem re_eq_zero_of_mem_spectrum_of_conjTranspose_eq_neg [DecidableEq I] {S : Matrix I I ℂ}
    (hS : Sᴴ = -S) {μ : ℂ} (hμ : μ ∈ spectrum ℂ S) : μ.re = 0 := by
  obtain ⟨v, hv_ne, hSv⟩ := exists_eigenvector_of_mem_spectrum hμ
  exact ((Matrix.isSkewHermitian_def _).mpr hS).re_eigenvalue_eq_zero hv_ne hSv

/-- Every eigenvalue in `spectrum ℂ B.hermitianPart` of the Hermitian part of `B` is real. -/
theorem im_eq_zero_of_mem_spectrum_hermitianPart [DecidableEq I] (B : Matrix I I ℂ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ B.hermitianPart) : μ.im = 0 := by
  obtain ⟨v, hv_ne, hHv⟩ := exists_eigenvector_of_mem_spectrum hμ
  have hconj : star (star v ⬝ᵥ (B.hermitianPart *ᵥ v)) = star v ⬝ᵥ (B.hermitianPart *ᵥ v) := by
    conv_lhs =>
      rw [star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec,
        B.isHermitian_hermitianPart.eq]
  have him := congrArg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him
  have hq_im : (star v ⬝ᵥ (B.hermitianPart *ᵥ v)).im = 0 := by linarith
  obtain ⟨hvv_pos, hvv_im⟩ := re_dotProduct_self_pos hv_ne
  rw [hHv, dotProduct_smul, smul_eq_mul, Complex.mul_im, hvv_im, mul_zero, zero_add] at hq_im
  exact (mul_eq_zero.mp hq_im).resolve_right hvv_pos.ne'

/-- Strict accretivity of `B` is equivalent to Hermitian positive-definiteness of
`B.hermitianPart`. -/
theorem isStrictlyAccretive_iff_posDef_hermitianPart [DecidableEq I]
    {B : Matrix I I ℂ} : B.IsStrictlyAccretive ↔ B.hermitianPart.PosDef := by
  rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, Matrix.hermitianPart_def]
  constructor
  · intro h
    have hsmul : ((1 / 2 : ℝ) • (B + Bᴴ)).PosDef := h.smul (by norm_num)
    convert hsmul using 1; ext i j; simp [Complex.real_smul]; ring
  · intro h
    have hsmul : ((2 : ℝ) • ((1 / 2 : ℂ) • (B + Bᴴ))).PosDef := h.smul (by norm_num)
    convert hsmul using 1; ext i j; simp [Complex.real_smul]

/-- For a real matrix `A : Matrix I I ℝ`, `A.map Complex.ofReal` is strictly accretive iff its
symmetric part `A.symmetricPart` is positive definite. -/
theorem isStrictlyAccretive_map_ofReal_iff_posDef_symmetricPart [DecidableEq I]
    {A : Matrix I I ℝ} : (A.map Complex.ofReal).IsStrictlyAccretive ↔ A.symmetricPart.PosDef := by
  rw [isStrictlyAccretive_iff_posDef_hermitianPart, Matrix.hermitianPart_map_ofReal,
    Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  have hHerm : (A.symmetricPart.map Complex.ofReal).IsHermitian := by
    ext i j; simp [add_comm]
  have hquad : ∀ z : I → ℂ, (star z ⬝ᵥ ((A.symmetricPart.map Complex.ofReal) *ᵥ z)).re =
      (fun i ↦ (z i).re) ⬝ᵥ (A.symmetricPart *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (A.symmetricPart *ᵥ fun i ↦ (z i).im) := fun z ↦ by
    simp only [dotProduct, mulVec, map_apply, Finset.mul_sum, Complex.re_sum]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  refine ⟨fun ⟨_, hpos⟩ ↦ ⟨A.isSymm_symmetricPart, fun {u} hu ↦ ?_⟩,
      fun ⟨_, hpos⟩ ↦ ⟨hHerm, fun {z} hz ↦ ?_⟩⟩
  · rw [star_trivial]
    let z : I → ℂ := fun i ↦ (u i : ℂ)
    have hz_ne : z ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by simpa [z] using congrFun h0 i)
    have hpos_z := (RCLike.pos_iff.mp (hpos hz_ne)).1
    change 0 < (star z ⬝ᵥ ((A.symmetricPart.map Complex.ofReal) *ᵥ z)).re at hpos_z
    rw [hquad z] at hpos_z; simpa [z] using hpos_z
  · rw [RCLike.pos_iff]
    refine ⟨?_, hHerm.im_star_dotProduct_mulVec_self z⟩
    change 0 < (star z ⬝ᵥ ((A.symmetricPart.map Complex.ofReal) *ᵥ z)).re
    rw [hquad z]
    set u : I → ℝ := fun i ↦ (z i).re; set v : I → ℝ := fun i ↦ (z i).im
    have hnn : ∀ w : I → ℝ, 0 ≤ w ⬝ᵥ (A.symmetricPart *ᵥ w) := fun w ↦
      if hw : w = 0 then by simp [hw] else le_of_lt (by simpa using hpos hw)
    rcases (by by_contra h; push Not at h; exact hz (funext fun i ↦
        Complex.ext (congrFun h.1 i) (congrFun h.2 i)) : u ≠ 0 ∨ v ≠ 0) with hu | hv
    · linarith [show 0 < u ⬝ᵥ (A.symmetricPart *ᵥ u) by simpa using hpos hu, hnn v]
    · linarith [show 0 < v ⬝ᵥ (A.symmetricPart *ᵥ v) by simpa using hpos hv, hnn u]

/-- For a real matrix `A : Matrix I I ℝ`, `A.map Complex.ofReal` is strictly accretive iff its
symmetric part `(2⁻¹ : ℝ) • (A + Aᵀ)` is positive definite. -/
theorem isStrictlyAccretive_map_ofReal_iff [DecidableEq I] {A : Matrix I I ℝ} :
    (A.map Complex.ofReal).IsStrictlyAccretive ↔ ((2⁻¹ : ℝ) • (A + Aᵀ)).PosDef := by
  simpa [Matrix.symmetricPart_def] using
    (isStrictlyAccretive_map_ofReal_iff_posDef_symmetricPart (A := A))

theorem mulVec_injective_of_isStrictlyAccretive [DecidableEq I] {B : Matrix I I ℂ}
    (hB : B.IsStrictlyAccretive) : Function.Injective B.mulVec := fun x y hxy ↦ by
  by_contra hne
  have hpos := (Matrix.isStrictlyAccretive_iff_dotProduct.mp hB) (x - y) (sub_ne_zero.mpr hne)
  rw [mulVec_sub, hxy, sub_self, dotProduct_zero, map_zero] at hpos; exact lt_irrefl 0 hpos

theorem existsUnique_mulVec_eq_of_isStrictlyAccretive [DecidableEq I] {B : Matrix I I ℂ}
    (hB : B.IsStrictlyAccretive) (b : I → ℂ) : ∃! x : I → ℂ, B *ᵥ x = b := by
  have hsol : B *ᵥ (B⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp hB.isUnit), one_mulVec]
  exact ⟨B⁻¹ *ᵥ b, hsol, fun y hy ↦ mulVec_injective_of_isStrictlyAccretive hB (hy.trans hsol.symm)⟩
end AccretiveAndSkewSpectrum

section HSSIteration
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- First half-step `((β : ℂ) • 1 + H)⁻¹ *ᵥ (((β : ℂ) • 1 - S) *ᵥ x + b)` of the HSS iteration. -/
noncomputable def hssHalfStep (B : Matrix I I ℂ) (β : ℝ) (b x : I → ℂ) : I → ℂ :=
  ((β : ℂ) • 1 + B.hermitianPart)⁻¹ *ᵥ
    (((β : ℂ) • 1 - (skewAdjointPart ℝ B : Matrix I I ℂ)) *ᵥ x + b)
theorem hssHalfStep_def (B : Matrix I I ℂ) (β : ℝ) (b x : I → ℂ) : hssHalfStep B β b x =
    ((β : ℂ) • 1 + B.hermitianPart)⁻¹ *ᵥ
      (((β : ℂ) • 1 - (skewAdjointPart ℝ B : Matrix I I ℂ)) *ᵥ x + b) := by rfl

/-- Full step `((β : ℂ) • 1 + S)⁻¹ *ᵥ (((β : ℂ) • 1 - H) *ᵥ hssHalfStep B β b x + b)` of HSS. -/
noncomputable def hssStep (B : Matrix I I ℂ) (β : ℝ) (b x : I → ℂ) : I → ℂ :=
  ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ))⁻¹ *ᵥ
    (((β : ℂ) • 1 - B.hermitianPart) *ᵥ hssHalfStep B β b x + b)
theorem hssStep_def (B : Matrix I I ℂ) (β : ℝ) (b x : I → ℂ) : hssStep B β b x =
    ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ))⁻¹ *ᵥ
      (((β : ℂ) • 1 - B.hermitianPart) *ᵥ hssHalfStep B β b x + b) := by rfl

/-- The HSS iteration matrix `((β : ℂ) • 1 + S)⁻¹ * ((β : ℂ) • 1 - H) * ((β : ℂ) • 1 + H)⁻¹ *
((β : ℂ) • 1 - S)`. -/
noncomputable def hssIterMatrix (B : Matrix I I ℂ) (β : ℝ) : Matrix I I ℂ :=
  ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ))⁻¹ * ((β : ℂ) • 1 - B.hermitianPart) *
    ((β : ℂ) • 1 + B.hermitianPart)⁻¹ * ((β : ℂ) • 1 - (skewAdjointPart ℝ B : Matrix I I ℂ))
theorem hssIterMatrix_def (B : Matrix I I ℂ) (β : ℝ) : hssIterMatrix B β =
    ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ))⁻¹ * ((β : ℂ) • 1 - B.hermitianPart) *
      ((β : ℂ) • 1 + B.hermitianPart)⁻¹ * ((β : ℂ) • 1 - (skewAdjointPart ℝ B : Matrix I I ℂ)) := by
  rfl

/-- Stationary-splitting preconditioner `M(β) = (2β)⁻¹ (βI + H)(βI + S)` for HSS. -/
noncomputable def hssSplitM (B : Matrix I I ℂ) (β : ℝ) : Matrix I I ℂ :=
  ((2 * β : ℝ) : ℂ)⁻¹ • (((β : ℂ) • 1 + B.hermitianPart) *
    ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)))
theorem hssSplitM_def (B : Matrix I I ℂ) (β : ℝ) : hssSplitM B β = ((2 * β : ℝ) : ℂ)⁻¹ •
    (((β : ℂ) • 1 + B.hermitianPart) *
      ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ))) := by rfl

/-- Stationary-splitting remainder `N(β) = (2β)⁻¹ (βI - H)(βI - S)` for HSS. -/
noncomputable def hssSplitN (B : Matrix I I ℂ) (β : ℝ) : Matrix I I ℂ :=
  ((2 * β : ℝ) : ℂ)⁻¹ • (((β : ℂ) • 1 - B.hermitianPart) *
    ((β : ℂ) • 1 - (skewAdjointPart ℝ B : Matrix I I ℂ)))
theorem hssSplitN_def (B : Matrix I I ℂ) (β : ℝ) : hssSplitN B β = ((2 * β : ℝ) : ℂ)⁻¹ •
    (((β : ℂ) • 1 - B.hermitianPart) *
      ((β : ℂ) • 1 - (skewAdjointPart ℝ B : Matrix I I ℂ))) := by rfl

/-- Spectral contraction factor `σ(β) = max_i |β - λ_i(H)| / |β + λ_i(H)|` of the HSS iteration. -/
noncomputable def hssSigma [Nonempty I] (B : Matrix I I ℂ) (β : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : I ↦
    |β - B.isHermitian_hermitianPart.eigenvalues i| /
      |β + B.isHermitian_hermitianPart.eigenvalues i|)
theorem hssSigma_def [Nonempty I] (B : Matrix I I ℂ) (β : ℝ) : hssSigma B β =
    Finset.univ.sup' Finset.univ_nonempty (fun i : I ↦
      |β - B.isHermitian_hermitianPart.eigenvalues i| /
        |β + B.isHermitian_hermitianPart.eigenvalues i|) := by rfl

theorem isStrictlyAccretive_smul_one_add_of_conjTranspose_eq_neg {S : Matrix I I ℂ} (hS : Sᴴ = -S)
    {β : ℝ} (hβ : 0 < β) : ((β : ℂ) • 1 + S).IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff_dotProduct]; intro x hx
  obtain ⟨hpos, _⟩ := re_dotProduct_self_pos hx
  change 0 < (star x ⬝ᵥ (((β : ℂ) • 1 + S) *ᵥ x)).re
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.add_re, re_dotProduct_mulVec_eq_zero_of_conjTranspose_eq_neg hS x, add_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos hβ hpos

theorem isUnit_smul_one_add_of_conjTranspose_eq_neg {S : Matrix I I ℂ} (hS : Sᴴ = -S)
    {β : ℝ} (hβ : 0 < β) : IsUnit ((β : ℂ) • 1 + S) :=
  (isStrictlyAccretive_smul_one_add_of_conjTranspose_eq_neg hS hβ).isUnit

private lemma mul_inv_comm_of_comm {P Q : Matrix I I ℂ} (hP : IsUnit P) (h : P * Q = Q * P) :
    Q * P⁻¹ = P⁻¹ * Q := by
  have hdetP := P.isUnit_iff_isUnit_det.mp hP
  calc Q * P⁻¹ = (P⁻¹ * P) * Q * P⁻¹ := by rw [nonsing_inv_mul P hdetP, Matrix.one_mul]
    _ = P⁻¹ * (Q * P) * P⁻¹ := by rw [Matrix.mul_assoc P⁻¹ P Q, h]
    _ = P⁻¹ * Q := by simp only [Matrix.mul_assoc]; rw [mul_nonsing_inv P hdetP, Matrix.mul_one]

/-- Cayley transform unitarity: for `Sᴴ = -S` and `0 < β`, `((β : ℂ) • 1 - S) *
((β : ℂ) • 1 + S)⁻¹` belongs to `Matrix.unitaryGroup I ℂ`. -/
theorem cayley_mem_unitaryGroup_of_conjTranspose_eq_neg {S : Matrix I I ℂ} (hS : Sᴴ = -S)
    {β : ℝ} (hβ : 0 < β) : ((β : ℂ) • 1 - S) * ((β : ℂ) • 1 + S)⁻¹ ∈ Matrix.unitaryGroup I ℂ := by
  have hA : ((β⁻¹ : ℝ) • S).IsSkewHermitian := ((Matrix.isSkewHermitian_def _).mpr hS).smul_real
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hscale : (β : ℂ) • ((β⁻¹ : ℝ) • S) = S := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hβ_ne, one_mul]
  have hsub : (β : ℂ) • (1 : Matrix I I ℂ) - S = (β : ℂ) • (1 - (β⁻¹ : ℝ) • S) := by
    rw [smul_sub, hscale]
  have hadd : (β : ℂ) • (1 : Matrix I I ℂ) + S = (β : ℂ) • (1 + (β⁻¹ : ℝ) • S) := by
    rw [smul_add, hscale]
  have hadd_inv : ((β : ℂ) • (1 : Matrix I I ℂ) + S)⁻¹ = (β : ℂ)⁻¹ • (1 + (β⁻¹ : ℝ) • S)⁻¹ := by
    rw [hadd]
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hβ_ne, one_smul,
      mul_nonsing_inv _ hA.isUnit_det_one_add]
  rw [hsub, hadd_inv, smul_mul_smul_comm, mul_inv_cancel₀ hβ_ne, one_smul,
    ← Matrix.realCayley_def]
  exact hA.realCayley_mem_unitaryGroup

theorem posDef_smul_one_add_hermitianPart {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ}
    (hβ : 0 < β) : ((β : ℂ) • 1 + B.hermitianPart).PosDef := by
  have hI : ((β : ℂ) • (1 : Matrix I I ℂ)).PosDef := by
    rw [show (β : ℂ) • (1 : Matrix I I ℂ) = diagonal fun _ : I ↦ (β : ℂ) by
      ext i j; by_cases hij : i = j <;> simp [hij]]
    exact PosDef.diagonal fun _ ↦ by simpa using hβ
  exact hI.add (isStrictlyAccretive_iff_posDef_hermitianPart.mp hB)

theorem isUnit_smul_one_add_hermitianPart {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ}
    (hβ : 0 < β) : IsUnit ((β : ℂ) • 1 + B.hermitianPart) :=
  (posDef_smul_one_add_hermitianPart hB hβ).isUnit

theorem isUnit_smul_one_add_skewAdjointPart (B : Matrix I I ℂ) {β : ℝ} (hβ : 0 < β) :
    IsUnit ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)) :=
  isUnit_smul_one_add_of_conjTranspose_eq_neg (conjTranspose_skewAdjointPart B) hβ

theorem hssHalfStep_eq_iff {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ} (hβ : 0 < β)
    (b x xHalf : I → ℂ) : xHalf = hssHalfStep B β b x ↔
      ((β : ℂ) • 1 + B.hermitianPart) *ᵥ xHalf =
        ((β : ℂ) • 1 - (skewAdjointPart ℝ B : Matrix I I ℂ)) *ᵥ x + b := by
  have hdetH := Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_smul_one_add_hermitianPart hB hβ)
  exact ⟨fun h ↦ by rw [h, hssHalfStep_def, mulVec_mulVec, mul_nonsing_inv _ hdetH, one_mulVec],
    fun h ↦ by rw [hssHalfStep_def, ← h, mulVec_mulVec, nonsing_inv_mul _ hdetH, one_mulVec]⟩

/-- Two-step linear-system characterization of `(hssHalfStep, hssStep)`. -/
theorem hssStep_eq_iff {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ} (hβ : 0 < β)
    (b x xHalf xNext : I → ℂ) : (xHalf = hssHalfStep B β b x ∧ xNext = hssStep B β b x) ↔
      ((β : ℂ) • 1 + B.hermitianPart) *ᵥ xHalf =
          ((β : ℂ) • 1 - (skewAdjointPart ℝ B : Matrix I I ℂ)) *ᵥ x + b ∧
        ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)) *ᵥ xNext =
          ((β : ℂ) • 1 - B.hermitianPart) *ᵥ xHalf + b := by
  have hdetS := Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_smul_one_add_skewAdjointPart B hβ)
  rw [← hssHalfStep_eq_iff hB hβ b x xHalf]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by
      rw [h2, hssStep_def, ← h1, mulVec_mulVec, mul_nonsing_inv _ hdetS, one_mulVec]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by
      rw [hssStep_def, ← h1, ← h2, mulVec_mulVec, nonsing_inv_mul _ hdetS, one_mulVec]⟩⟩

private lemma inv_hssSplitM {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ} (hβ : 0 < β) :
    hssSplitM B β * (((2 * β : ℝ) : ℂ) •
      (((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ))⁻¹ *
        ((β : ℂ) • 1 + B.hermitianPart)⁻¹)) = 1 := by
  set PH := (β : ℂ) • 1 + B.hermitianPart
  set PS := (β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)
  have hc : ((2 * β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hdetH := PH.isUnit_iff_isUnit_det.mp (isUnit_smul_one_add_hermitianPart hB hβ)
  have hdetS := PS.isUnit_iff_isUnit_det.mp (isUnit_smul_one_add_skewAdjointPart B hβ)
  rw [hssSplitM_def, smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul]
  calc (PH * PS) * (PS⁻¹ * PH⁻¹) = PH * (PS * PS⁻¹) * PH⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv PS hdetS, Matrix.mul_one, mul_nonsing_inv PH hdetH]

/-- `(hssSplitM B β, hssSplitN B β)` forms a nonsingular `Matrix.IsMatrixSplitting` of `B`. -/
theorem isMatrixSplitting_hss {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ}
    (hβ : 0 < β) : B.IsMatrixSplitting (hssSplitM B β) (hssSplitN B β) := by
  have hc : ((2 * β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Matrix.isMatrixSplitting_iff]; refine ⟨isUnit_iff_exists_inv.mpr ⟨_, inv_hssSplitM hB hβ⟩, ?_⟩
  rw [hssSplitM_def, hssSplitN_def, ← smul_sub]
  have hdiff : ((β : ℂ) • 1 + B.hermitianPart) *
        ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)) -
      ((β : ℂ) • 1 - B.hermitianPart) *
        ((β : ℂ) • 1 - (skewAdjointPart ℝ B : Matrix I I ℂ)) =
      ((2 * β : ℝ) : ℂ) • (B.hermitianPart + (skewAdjointPart ℝ B : Matrix I I ℂ)) := by
    rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]; ext i j; simp; ring
  rw [hdiff, hermitianPart_add_skewAdjointPart, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem splittingIterMatrix_hss {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ}
    (hβ : 0 < β) : Matrix.splittingIterMatrix (hssSplitM B β) (hssSplitN B β) =
      hssIterMatrix B β := by
  set PH := (β : ℂ) • 1 + B.hermitianPart; set QH := (β : ℂ) • 1 - B.hermitianPart
  set PS := (β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)
  set QS := (β : ℂ) • 1 - (skewAdjointPart ℝ B : Matrix I I ℂ)
  have hc : ((2 * β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hcomm : PH⁻¹ * QH = QH * PH⁻¹ :=
    (mul_inv_comm_of_comm (isUnit_smul_one_add_hermitianPart hB hβ)
      (by dsimp only [PH, QH]; rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add]
          simp; abel)).symm
  rw [Matrix.splittingIterMatrix_def, Matrix.inv_eq_right_inv (inv_hssSplitM hB hβ),
    hssSplitN_def, smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul]
  calc (PS⁻¹ * PH⁻¹) * (QH * QS) = PS⁻¹ * (PH⁻¹ * QH) * QS := by simp only [Matrix.mul_assoc]
    _ = hssIterMatrix B β := by rw [hcomm, hssIterMatrix_def]; simp only [Matrix.mul_assoc]; rfl

theorem splittingStep_hss {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ} (hβ : 0 < β)
    (b x : I → ℂ) : Matrix.splittingStep (hssSplitM B β) (hssSplitN B β) b x = hssStep B β b x := by
  set PH := (β : ℂ) • 1 + B.hermitianPart; set QH := (β : ℂ) • 1 - B.hermitianPart
  set PS := (β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)
  have hdetH := PH.isUnit_iff_isUnit_det.mp (isUnit_smul_one_add_hermitianPart hB hβ)
  have hsum : ((2 * β : ℝ) : ℂ) • (PS⁻¹ * PH⁻¹) = PS⁻¹ * (QH * PH⁻¹) + PS⁻¹ := by
    have hQP : ((2 * β : ℝ) : ℂ) • PH⁻¹ = QH * PH⁻¹ + 1 := by
      conv_rhs => rw [show (1 : Matrix I I ℂ) = PH * PH⁻¹ from (mul_nonsing_inv PH hdetH).symm,
        ← add_mul]
      rw [show QH + PH = ((2 * β : ℝ) : ℂ) • 1 by dsimp only [QH, PH]; ext i j; simp; ring,
        smul_one_mul]
    rw [← mul_smul_comm, hQP, mul_add, Matrix.mul_one]
  rw [Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add, splittingIterMatrix_hss hB hβ,
    Matrix.inv_eq_right_inv (inv_hssSplitM hB hβ), hsum, hssStep_def, hssHalfStep_def,
    hssIterMatrix_def]
  simp only [add_mulVec, mulVec_add, mulVec_mulVec, Matrix.mul_assoc, add_assoc]; rfl

theorem hssSigma_eq_sSup_spectrum [Nonempty I] (B : Matrix I I ℂ) (β : ℝ) : hssSigma B β =
    sSup ((fun lam : ℝ ↦ |β - lam| / |β + lam|) '' spectrum ℝ B.hermitianPart) := by
  rw [hssSigma_def, Finset.sup'_eq_csSup_image, Finset.coe_univ, Set.image_univ,
    B.isHermitian_hermitianPart.spectrum_real_eq_range_eigenvalues, ← Set.range_comp]; rfl

/-- Spectral contraction factor `hssSigma B β` expressed as a supremum over the complex spectral
set `spectrum ℂ B.hermitianPart`. -/
theorem hssSigma_eq_sSup_spectrum_complex [Nonempty I] (B : Matrix I I ℂ) (β : ℝ) :
    hssSigma B β = sSup ((fun lam : ℂ ↦ ‖(β : ℂ) - lam‖ / ‖(β : ℂ) + lam‖) ''
      spectrum ℂ B.hermitianPart) := by
  rw [hssSigma_eq_sSup_spectrum]
  congr 1; ext y
  have hmem_iff : ∀ r : ℝ, r ∈ spectrum ℝ B.hermitianPart ↔ (r : ℂ) ∈ spectrum ℂ B.hermitianPart :=
    fun r ↦ by
      have hsmul_eq : r • (1 : Matrix I I ℂ) = (r : ℂ) • (1 : Matrix I I ℂ) := by
        ext i j; simp [Complex.real_smul]
      simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hsmul_eq]
  have hnorm_eq : ∀ r : ℝ,
      |β - r| / |β + r| = ‖(β : ℂ) - (r : ℂ)‖ / ‖(β : ℂ) + (r : ℂ)‖ := fun r ↦ by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨(r : ℂ), (hmem_iff r).mp hr, (hnorm_eq r).symm⟩
  · rintro ⟨lam, hlam, rfl⟩
    have hlam_eq : (lam.re : ℂ) = lam :=
      Complex.ext rfl (im_eq_zero_of_mem_spectrum_hermitianPart B hlam).symm
    refine ⟨lam.re, (hmem_iff lam.re).mpr (hlam_eq.symm ▸ hlam), ?_⟩
    dsimp only; rw [hnorm_eq, hlam_eq]

private lemma cayley_hermitianPart_eq_conjStarAlgAut_diagonal {B : Matrix I I ℂ}
    (hB : B.IsStrictlyAccretive) {β : ℝ} (hβ : 0 < β) :
    ((β : ℂ) • 1 - B.hermitianPart) * ((β : ℂ) • 1 + B.hermitianPart)⁻¹ =
      Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) B.isHermitian_hermitianPart.eigenvectorUnitary
        (diagonal fun i : I ↦ (((β - B.isHermitian_hermitianPart.eigenvalues i) /
          (β + B.isHermitian_hermitianPart.eigenvalues i) : ℝ) : ℂ)) := by
  set hH := B.isHermitian_hermitianPart
  have hHP := isStrictlyAccretive_iff_posDef_hermitianPart.mp hB
  let ϕ := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hH.eigenvectorUnitary
  have hlin : ∀ s : ℂ, (β : ℂ) • 1 + s • B.hermitianPart =
      ϕ (diagonal fun i : I ↦ (β : ℂ) + s * (hH.eigenvalues i : ℂ)) := fun s ↦ by
    conv_lhs => rw [hH.spectral_theorem]
    rw [← map_one ϕ, ← map_smul ϕ, ← map_smul ϕ, ← map_add ϕ]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hden_ne : ∀ i : I, (β : ℂ) + (hH.eigenvalues i : ℂ) ≠ 0 := fun i ↦ by
    exact_mod_cast (add_pos hβ (hHP.eigenvalues_pos i)).ne'
  have hPH_inv : ((β : ℂ) • 1 + B.hermitianPart)⁻¹ =
      ϕ (diagonal fun i : I ↦ ((β : ℂ) + (hH.eigenvalues i : ℂ))⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show (β : ℂ) • 1 + B.hermitianPart = _ from by simpa using hlin 1, ← map_mul ϕ,
      diagonal_mul_diagonal, show (diagonal fun i : I ↦ ((β : ℂ) + (hH.eigenvalues i : ℂ)) *
        ((β : ℂ) + (hH.eigenvalues i : ℂ))⁻¹) = 1 by
        rw [← diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (hden_ne i), map_one]
  rw [show (β : ℂ) • 1 - B.hermitianPart = _ from by simpa [sub_eq_add_neg] using hlin (-1),
    hPH_inv, ← map_mul ϕ, diagonal_mul_diagonal]
  congr 2; ext i; simp [div_eq_mul_inv, sub_eq_add_neg]

/-- Similarity Euclidean operator-norm identity: conjugating `hssIterMatrix B β` by
`(β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)` has exact `ℓ₂` operator norm
`hssSigma B β`. -/
theorem l2_opNorm_conj_hssIterMatrix [Nonempty I] {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive)
    {β : ℝ} (hβ : 0 < β) :
    ‖((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)) * hssIterMatrix B β *
      ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ))⁻¹‖ = hssSigma B β := by
  set PH := (β : ℂ) • 1 + B.hermitianPart; set QH := (β : ℂ) • 1 - B.hermitianPart
  set PS := (β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)
  set QS := (β : ℂ) • 1 - (skewAdjointPart ℝ B : Matrix I I ℂ)
  have hdetS := PS.isUnit_iff_isUnit_det.mp (isUnit_smul_one_add_skewAdjointPart B hβ)
  have hconj : PS * hssIterMatrix B β * PS⁻¹ = (QH * PH⁻¹) * (QS * PS⁻¹) := by
    rw [hssIterMatrix_def]
    calc PS * (PS⁻¹ * QH * PH⁻¹ * QS) * PS⁻¹ = (PS * PS⁻¹) * (QH * PH⁻¹) * (QS * PS⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = (QH * PH⁻¹) * (QS * PS⁻¹) := by rw [mul_nonsing_inv PS hdetS, Matrix.one_mul]
  let US : unitaryGroup I ℂ := ⟨QS * PS⁻¹, cayley_mem_unitaryGroup_of_conjTranspose_eq_neg
    (conjTranspose_skewAdjointPart B) hβ⟩
  rw [hconj, show QS * PS⁻¹ = (US : Matrix I I ℂ) from rfl, CStarRing.norm_mul_coe_unitary,
    cayley_hermitianPart_eq_conjStarAlgAut_diagonal hB hβ, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]
  set hH := B.isHermitian_hermitianPart
  set d : I → ℂ := fun i ↦ (((β - hH.eigenvalues i) / (β + hH.eigenvalues i) : ℝ) : ℂ)
  have hd : ∀ i, ‖d i‖ = |β - hH.eigenvalues i| / |β + hH.eigenvalues i| := fun i ↦ by
    dsimp only [d]; rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
  have hsig_nn : 0 ≤ hssSigma B β := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    exact le_trans (by positivity) (Finset.le_sup'
      (fun i : I ↦ |β - hH.eigenvalues i| / |β + hH.eigenvalues i|) (Finset.mem_univ i₀))
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hsig_nn).mpr fun i ↦ ?_) ?_
  · rw [hd i, hssSigma_def]; exact Finset.le_sup'
      (fun j : I ↦ |β - hH.eigenvalues j| / |β + hH.eigenvalues j|) (Finset.mem_univ i)
  · rw [hssSigma_def]; exact Finset.sup'_le _ _ fun i _ ↦ hd i ▸ norm_le_pi_norm d i

private lemma spectralRadius_le_ofReal_l2_opNorm_conj (T P : Matrix I I ℂ) (hP : IsUnit P) :
    spectralRadius ℂ T ≤ ENNReal.ofReal ‖P * T * P⁻¹‖ := by
  have hdetP := P.isUnit_iff_isUnit_det.mp hP
  rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun μ hμ ↦ ?_
  obtain ⟨v, hv_ne, hTv⟩ := exists_eigenvector_of_mem_spectrum hμ
  let w : I → ℂ := P *ᵥ v
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv_ne (by
    have hv_eq : v = P⁻¹ *ᵥ w := by
      dsimp only [w]; rw [mulVec_mulVec, nonsing_inv_mul P hdetP, one_mulVec]
    rw [hv_eq, hw0, mulVec_zero])
  set C : Matrix I I ℂ := P * T * P⁻¹
  have hconj_w : C *ᵥ w = μ • w := by
    calc (P * T * P⁻¹) *ᵥ (P *ᵥ v) = (P * T * (P⁻¹ * P)) *ᵥ v := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = μ • w := by
        rw [nonsing_inv_mul P hdetP, Matrix.mul_one, ← mulVec_mulVec, hTv, mulVec_smul]
  let wE : EuclideanSpace ℂ I := WithLp.toLp 2 w
  have hwE_pos : 0 < ‖wE‖ :=
    norm_pos_iff.mpr (fun h0 ↦ hw_ne (by simpa [wE] using congrArg WithLp.ofLp h0))
  let L : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I :=
    (Matrix.toEuclideanLin (𝕜 := ℂ) (m := I) (n := I)).trans LinearMap.toContinuousLinearMap C
  have hbound : ‖L wE‖ ≤ ‖L‖ * ‖wE‖ := L.le_opNorm wE
  rw [show L wE = μ • wE from WithLp.ofLp_injective 2 hconj_w, norm_smul,
    ← l2_opNorm_def C] at hbound
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right hbound hwE_pos)

theorem hssSigma_lt_one [Nonempty I] {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ}
    (hβ : 0 < β) : hssSigma B β < 1 := by
  have hHP := isStrictlyAccretive_iff_posDef_hermitianPart.mp hB
  rw [hssSigma_def, Finset.sup'_lt_iff]; intro i _
  have hlam : 0 < B.isHermitian_hermitianPart.eigenvalues i := hHP.eigenvalues_pos i
  rw [abs_of_pos (add_pos hβ hlam), div_lt_one (add_pos hβ hlam), abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Error propagation formula `(hssStep B β b)^[ℓ] x₀ - B⁻¹ *ᵥ b =
`(hssIterMatrix B β) ^ ℓ *ᵥ (x₀ - B⁻¹ *ᵥ b)` for exact HSS iterates. -/
theorem hssStep_sub_sol_eq_hssIterMatrix_pow {B : Matrix I I ℂ}
    (hB : B.IsStrictlyAccretive) {β : ℝ} (hβ : 0 < β) (b x₀ : I → ℂ) (ℓ : ℕ) :
    (hssStep B β b)^[ℓ] x₀ - B⁻¹ *ᵥ b = (hssIterMatrix B β) ^ ℓ *ᵥ (x₀ - B⁻¹ *ᵥ b) := by
  have hstep : hssStep B β b = Matrix.splittingStep (hssSplitM B β) (hssSplitN B β) b :=
    funext fun x ↦ (splittingStep_hss hB hβ b x).symm
  rw [hstep, ← splittingIterMatrix_hss hB hβ]
  exact Matrix.splittingStep_iterate_sub_inv_mulVec (isMatrixSplitting_hss hB hβ) hB.isUnit b x₀ ℓ

/-- Unconditional spectral convergence of the HSS iteration for strictly accretive `B` and every
parameter `β > 0`. -/
theorem hss_convergence [Nonempty I] {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ}
    (hβ : 0 < β) :
    IsUnit ((β : ℂ) • 1 + B.hermitianPart) ∧
      IsUnit ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)) ∧
      Matrix.splittingIterMatrix (hssSplitM B β) (hssSplitN B β) = hssIterMatrix B β ∧
      spectralRadius ℂ (hssIterMatrix B β) ≤ ENNReal.ofReal (hssSigma B β) ∧ hssSigma B β < 1 ∧
      ∀ b : I → ℂ, (∃! xStar : I → ℂ, B *ᵥ xStar = b) ∧
        ∀ x₀ : I → ℂ, Tendsto (fun ℓ : ℕ ↦ (hssStep B β b)^[ℓ] x₀) atTop (nhds (B⁻¹ *ᵥ b)) := by
  have hunitS := isUnit_smul_one_add_skewAdjointPart B hβ
  have hiter := splittingIterMatrix_hss hB hβ
  have hrho_le : spectralRadius ℂ (hssIterMatrix B β) ≤ ENNReal.ofReal (hssSigma B β) :=
    l2_opNorm_conj_hssIterMatrix hB hβ ▸
      spectralRadius_le_ofReal_l2_opNorm_conj (hssIterMatrix B β) _ hunitS
  have hsig_lt := hssSigma_lt_one hB hβ
  have hconv_all := (Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
    (isMatrixSplitting_hss hB hβ) hB.isUnit).mpr
    (hiter.symm ▸ lt_of_le_of_lt hrho_le (ENNReal.ofReal_lt_one.mpr hsig_lt))
  refine ⟨isUnit_smul_one_add_hermitianPart hB hβ, hunitS, hiter, hrho_le, hsig_lt,
    fun b ↦ ⟨existsUnique_mulVec_eq_of_isStrictlyAccretive hB b, fun x₀ ↦ ?_⟩⟩
  simpa [funext (splittingStep_hss hB hβ b)] using hconv_all b x₀

/-- Sharpness of `hssSigma B β`: when `B` is Hermitian and strictly accretive, the spectral radius
of `hssIterMatrix B β` equals `ENNReal.ofReal (hssSigma B β)`. -/
theorem spectralRadius_hssIterMatrix_eq_of_isHermitian [Nonempty I] {B : Matrix I I ℂ}
    (hB : B.IsStrictlyAccretive) (hHerm : B.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    spectralRadius ℂ (hssIterMatrix B β) = ENNReal.ofReal (hssSigma B β) := by
  refine le_antisymm (hss_convergence hB hβ).2.2.2.1 ?_
  set hH := B.isHermitian_hermitianPart
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : I ↦ |β - hH.eigenvalues i| / |β + hH.eigenvalues i|)
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hinv_βI : (((β : ℂ) • (1 : Matrix I I ℂ)))⁻¹ = (β : ℂ)⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hβ_ne, one_smul, mul_one])
  set d : I → ℂ := fun i ↦ (((β - hH.eigenvalues i) / (β + hH.eigenvalues i) : ℝ) : ℂ)
  let ϕ := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hH.eigenvectorUnitary
  have hM_eq : hssIterMatrix B β = ϕ.toAlgEquiv (diagonal d) := by
    change hssIterMatrix B β = ϕ (diagonal d)
    rw [hssIterMatrix_def, skewAdjointPart_eq_zero_of_isHermitian hHerm, add_zero, sub_zero,
      hinv_βI, smul_one_mul, mul_smul_comm, Matrix.mul_one, smul_mul_assoc, smul_smul,
      mul_inv_cancel₀ hβ_ne, one_smul, cayley_hermitianPart_eq_conjStarAlgAut_diagonal hB hβ]
  have hmem : d i₀ ∈ spectrum ℂ (hssIterMatrix B β) := by
    rw [hM_eq, AlgEquiv.spectrum_eq ϕ.toAlgEquiv (diagonal d), spectrum.mem_iff,
      show algebraMap ℂ (Matrix I I ℂ) (d i₀) - diagonal d = diagonal fun i ↦ d i₀ - d i by
        ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij],
      Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, not_not]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
  have hle : (‖d i₀‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (hssIterMatrix B β) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (hssIterMatrix B β)) ↦ (‖k‖₊ : ℝ≥0∞)) _ hmem
  refine (?_ : ENNReal.ofReal (hssSigma B β) = (‖d i₀‖₊ : ℝ≥0∞)).trans_le hle
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hssSigma_def, hi₀_eq]
  dsimp only [d]; rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
end HSSIteration

section OptimalBeta
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Predicate asserting that `βStar > 0` minimizes the spectral radius `ρ(M(β))` over `β > 0`. -/
def IsOptimalSpectralRadiusParam (B : Matrix I I ℂ) (βStar : ℝ) : Prop :=
  0 < βStar ∧
    ∀ β : ℝ, 0 < β → spectralRadius ℂ (hssIterMatrix B βStar) ≤ spectralRadius ℂ (hssIterMatrix B β)

theorem isOptimalSpectralRadiusParam_def (B : Matrix I I ℂ) (βStar : ℝ) :
    IsOptimalSpectralRadiusParam B βStar ↔
      0 < βStar ∧
        ∀ β : ℝ, 0 < β →
          spectralRadius ℂ (hssIterMatrix B βStar) ≤ spectralRadius ℂ (hssIterMatrix B β) := by
  rfl

@[simp, grind =]
theorem isOptimalSpectralRadiusParam_iff (B : Matrix I I ℂ) (βStar : ℝ) :
    IsOptimalSpectralRadiusParam B βStar ↔
      0 < βStar ∧
        ∀ β : ℝ, 0 < β →
          spectralRadius ℂ (hssIterMatrix B βStar) ≤ spectralRadius ℂ (hssIterMatrix B β) := by
  rfl

variable [Nonempty I]

/-- Optimal HSS parameter `β* = √(λ_min(H) * λ_max(H))`. -/
noncomputable def hssOptBeta (B : Matrix I I ℂ) : ℝ :=
  Real.sqrt (B.isHermitian_hermitianPart.minEigenvalue *
    B.isHermitian_hermitianPart.maxEigenvalue)
theorem hssOptBeta_def (B : Matrix I I ℂ) : hssOptBeta B =
    Real.sqrt (B.isHermitian_hermitianPart.minEigenvalue *
      B.isHermitian_hermitianPart.maxEigenvalue) := by rfl

private lemma mobius_abs_le_max_endpoints {a b β lam : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hlam : lam ∈ Set.Icc a b) :
    |β - lam| / |β + lam| ≤ max (|β - a| / |β + a|) (|β - b| / |β + b|) := by
  have hb : 0 < b := lt_of_lt_of_le ha (hlam.1.trans hlam.2)
  have hden_a := add_pos hβ ha; have hden_b := add_pos hβ hb
  have hden_l := add_pos hβ (lt_of_lt_of_le ha hlam.1)
  rw [← abs_div, ← abs_div, ← abs_div, abs_le]
  have hleft : (β - b) / (β + b) ≤ (β - lam) / (β + lam) :=
    (div_le_div_iff₀ hden_b hden_l).mpr (by nlinarith [hlam.2])
  have hright : (β - lam) / (β + lam) ≤ (β - a) / (β + a) :=
    (div_le_div_iff₀ hden_l hden_a).mpr (by nlinarith [hlam.1])
  exact ⟨by linarith [neg_abs_le ((β - b) / (β + b)),
      le_max_right |(β - a) / (β + a)| |(β - b) / (β + b)|],
    by linarith [le_abs_self ((β - a) / (β + a)),
      le_max_left |(β - a) / (β + a)| |(β - b) / (β + b)|]⟩

theorem hssSigma_eq_max {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ} (hβ : 0 < β) :
    hssSigma B β = max (|β - B.isHermitian_hermitianPart.minEigenvalue| /
        |β + B.isHermitian_hermitianPart.minEigenvalue|)
      (|β - B.isHermitian_hermitianPart.maxEigenvalue| /
        |β + B.isHermitian_hermitianPart.maxEigenvalue|) := by
  set hH := B.isHermitian_hermitianPart
  have ha : 0 < hH.minEigenvalue :=
    (isStrictlyAccretive_iff_posDef_hermitianPart.mp hB).minEigenvalue_pos
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [hssSigma_def]; refine Finset.sup'_le _ _ fun i _ ↦ mobius_abs_le_max_endpoints ha hβ
      ⟨hH.minEigenvalue_le_eigenvalues i, hH.eigenvalues_le_maxEigenvalue i⟩
  · obtain ⟨i_min, hi_min⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    rw [← hi_min, hssSigma_def]; exact Finset.le_sup'
      (fun i : I ↦ |β - hH.eigenvalues i| / |β + hH.eigenvalues i|) (Finset.mem_univ i_min)
  · obtain ⟨i_max, hi_max⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hi_max, hssSigma_def]; exact Finset.le_sup'
      (fun i : I ↦ |β - hH.eigenvalues i| / |β + hH.eigenvalues i|) (Finset.mem_univ i_max)

theorem hssSigma_eq_sSup_Icc {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ} (hβ : 0 < β) :
    hssSigma B β = sSup ((fun lam : ℝ ↦ |β - lam| / |β + lam|) ''
      Set.Icc B.isHermitian_hermitianPart.minEigenvalue
        B.isHermitian_hermitianPart.maxEigenvalue) := by
  set hH := B.isHermitian_hermitianPart; set a := hH.minEigenvalue; set b := hH.maxEigenvalue
  have ha : 0 < a := (isStrictlyAccretive_iff_posDef_hermitianPart.mp hB).minEigenvalue_pos
  have hab : a ≤ b := hH.minEigenvalue_le_maxEigenvalue
  let f : ℝ → ℝ := fun lam ↦ |β - lam| / |β + lam|
  rw [hssSigma_eq_max hB hβ]
  have hbdd : BddAbove (f '' Set.Icc a b) :=
    ⟨max (f a) (f b), by rintro _ ⟨lam, hlam, rfl⟩; exact mobius_abs_le_max_endpoints ha hβ hlam⟩
  exact le_antisymm (max_le (le_csSup hbdd ⟨a, ⟨le_rfl, hab⟩, rfl⟩)
    (le_csSup hbdd ⟨b, ⟨hab, le_rfl⟩, rfl⟩)) (csSup_le ⟨f a, a, ⟨le_rfl, hab⟩, rfl⟩
      (by rintro _ ⟨lam, hlam, rfl⟩; exact mobius_abs_le_max_endpoints ha hβ hlam))

/-- Unique minimax-optimal HSS parameter `hssOptBeta B = √(γ_min γ_max)` and spectral
condition-number contraction formula `(√κ(H) - 1) / (√κ(H) + 1)`. -/
theorem hss_optimal_beta {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) :
    let γmin := B.isHermitian_hermitianPart.minEigenvalue
    let γmax := B.isHermitian_hermitianPart.maxEigenvalue
    0 < hssOptBeta B ∧
      (∀ β : ℝ, 0 < β →
        sSup ((fun lam : ℝ ↦ |hssOptBeta B - lam| / |hssOptBeta B + lam|) '' Set.Icc γmin γmax) ≤
          sSup ((fun lam : ℝ ↦ |β - lam| / |β + lam|) '' Set.Icc γmin γmax)) ∧
      (∀ β : ℝ, 0 < β → (hssSigma B β = hssSigma B (hssOptBeta B) ↔ β = hssOptBeta B)) ∧
      hssSigma B (hssOptBeta B) =
        (Real.sqrt γmax - Real.sqrt γmin) / (Real.sqrt γmax + Real.sqrt γmin) ∧
      hssSigma B (hssOptBeta B) =
        (Real.sqrt B.hermitianPart.l2CondNumber - 1) /
          (Real.sqrt B.hermitianPart.l2CondNumber + 1) := by
  set hH := B.isHermitian_hermitianPart; set a := hH.minEigenvalue; set b := hH.maxEigenvalue
  have hHP := isStrictlyAccretive_iff_posDef_hermitianPart.mp hB
  have ha : 0 < a := hHP.minEigenvalue_pos; have hab : a ≤ b := hH.minEigenvalue_le_maxEigenvalue
  have hb : 0 < b := lt_of_lt_of_le ha hab; set ua := Real.sqrt a; set ub := Real.sqrt b
  have hua_pos : 0 < ua := Real.sqrt_pos.mpr ha; have hub_pos : 0 < ub := Real.sqrt_pos.mpr hb
  have huab : ua ≤ ub := Real.sqrt_le_sqrt hab
  have hua_sq : ua ^ 2 = a := Real.sq_sqrt ha.le; have hub_sq : ub ^ 2 = b := Real.sq_sqrt hb.le
  have hopt_eq : hssOptBeta B = ua * ub := by rw [hssOptBeta_def, Real.sqrt_mul ha.le b]
  have hopt_pos : 0 < hssOptBeta B := by rw [hopt_eq]; positivity
  have hval_opt : hssSigma B (hssOptBeta B) = (ub - ua) / (ub + ua) := by
    rw [hssSigma_eq_max hB hopt_pos, hopt_eq]
    have hterm_a : |ua * ub - a| / |ua * ub + a| = (ub - ua) / (ub + ua) := by
      rw [abs_of_nonneg (by rw [← hua_sq]; nlinarith), abs_of_pos (by positivity), ← hua_sq,
        show ua * ub - ua ^ 2 = ua * (ub - ua) by ring,
        show ua * ub + ua ^ 2 = ua * (ub + ua) by ring, mul_div_mul_left _ _ hua_pos.ne']
    have hterm_b : |ua * ub - b| / |ua * ub + b| = (ub - ua) / (ub + ua) := by
      rw [abs_of_nonpos (by rw [← hub_sq]; nlinarith), abs_of_pos (by positivity), ← hub_sq,
        show -(ua * ub - ub ^ 2) = ub * (ub - ua) by ring,
        show ua * ub + ub ^ 2 = ub * (ub + ua) by ring, mul_div_mul_left _ _ hub_pos.ne']
    rw [hterm_a, hterm_b, max_self]
  have hstrict : ∀ β : ℝ, 0 < β → β ≠ hssOptBeta B →
      hssSigma B (hssOptBeta B) < hssSigma B β := fun β hβ hne ↦ by
    rw [hval_opt, hssSigma_eq_max hB hβ]; rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hopt_eq] at hlt; have hβ_lt_b : β < b := by rw [← hub_sq]; nlinarith
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      rw [abs_of_neg (sub_neg.mpr hβ_lt_b), neg_sub, abs_of_pos (add_pos hβ hb),
        div_lt_div_iff₀ (add_pos hub_pos hua_pos) (add_pos hβ hb)]
      nlinarith [show (b - β) * (ub + ua) - (ub - ua) * (β + b) = 2 * ub * (ua * ub - β) by
        rw [← hub_sq]; ring]
    · rw [hopt_eq] at hgt; have ha_lt_β : a < β := by rw [← hua_sq]; nlinarith
      refine lt_of_lt_of_le ?_ (le_max_left _ _)
      rw [abs_of_pos (sub_pos.mpr ha_lt_β), abs_of_pos (add_pos hβ ha),
        div_lt_div_iff₀ (add_pos hub_pos hua_pos) (add_pos hβ ha)]
      nlinarith [show (β - a) * (ub + ua) - (ub - ua) * (β + a) = 2 * ua * (β - ua * ub) by
        rw [← hua_sq]; ring]
  have hcond_eq : hssSigma B (hssOptBeta B) =
      (Real.sqrt B.hermitianPart.l2CondNumber - 1) /
        (Real.sqrt B.hermitianPart.l2CondNumber + 1) := by
    rw [hval_opt, Matrix.l2CondNumber_def, hHP.l2_opNorm_mul_l2_opNorm_inv, Real.sqrt_div hb.le a]
    change (ub - ua) / (ub + ua) = (ub / ua - 1) / (ub / ua + 1)
    have hua_ne : ua ≠ 0 := hua_pos.ne'; field_simp [hua_ne]
  refine ⟨hopt_pos, fun β hβ ↦ ?_, fun β hβ ↦ ?_, hval_opt, hcond_eq⟩
  · rw [← hssSigma_eq_sSup_Icc hB hopt_pos, ← hssSigma_eq_sSup_Icc hB hβ]
    exact if h : β = hssOptBeta B then by rw [h] else (hstrict β hβ h).le
  · exact ⟨fun heq ↦ by by_contra hne; exact (hstrict β hβ hne).ne heq.symm, fun h ↦ by rw [h]⟩

/-- When `B` is Hermitian and strictly accretive, `hssOptBeta B` achieves the global minimum of
the HSS spectral radius `spectralRadius ℂ (hssIterMatrix B β)` over `β > 0`. -/
theorem isOptimalSpectralRadiusParam_hssOptBeta_of_isHermitian {B : Matrix I I ℂ}
    (hB : B.IsStrictlyAccretive) (hHerm : B.IsHermitian) :
    IsOptimalSpectralRadiusParam B (hssOptBeta B) := by
  have hopt := hss_optimal_beta hB
  refine ⟨hopt.1, fun β hβ ↦ ?_⟩
  rw [spectralRadius_hssIterMatrix_eq_of_isHermitian hB hHerm hopt.1,
    spectralRadius_hssIterMatrix_eq_of_isHermitian hB hHerm hβ]
  have hle := hopt.2.1 β hβ
  rw [← hssSigma_eq_sSup_Icc hB hopt.1, ← hssSigma_eq_sSup_Icc hB hβ] at hle
  exact ENNReal.ofReal_le_ofReal hle

/-- Explicit `2 × 2` non-Hermitian strictly accretive witness `B = ![![2, 1], ![-1, 3]]`
satisfying the HSS spectral convergence bound and positive optimal parameter `hssOptBeta B`. -/
theorem hss_nonHermitian_witness :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
      ¬B.IsHermitian ∧ B.IsStrictlyAccretive ∧
        (∀ β : ℝ, 0 < β →
          spectralRadius ℂ (hssIterMatrix B β) ≤ ENNReal.ofReal (hssSigma B β) ∧
            hssSigma B β < 1) ∧
        0 < hssOptBeta B := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := ![![2, 1], ![-1, 3]]
  have hnotHerm : ¬B.IsHermitian := by
    intro h
    have h01 : Bᴴ 0 1 = B 0 1 := congrFun (congrFun h.eq 0) 1
    rw [Matrix.conjTranspose_apply] at h01
    simp [B] at h01
    norm_num at h01
  have hHermPart : B.hermitianPart = Matrix.diagonal ![(2 : ℂ), (3 : ℂ)] := by
    rw [Matrix.hermitianPart_def]
    ext i j
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [B] <;> norm_num
  have hB : B.IsStrictlyAccretive := by
    rw [isStrictlyAccretive_iff_posDef_hermitianPart, hHermPart]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> rw [RCLike.pos_iff] <;> norm_num
  refine ⟨B, hnotHerm, hB, fun β hβ ↦ ?_, (hss_optimal_beta hB).1⟩
  have hconv := hss_convergence hB hβ
  exact ⟨hconv.2.2.2.1, hconv.2.2.2.2.1⟩
end OptimalBeta

end Papers.arxiv_2608_24576
