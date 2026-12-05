module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Bernoulli cylinder frame
   operators: filtration, Haar structure, and self-similarity", arXiv:2604.04257,
   https://arxiv.org/abs/2604.04257. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2604_04257.WeightedHaar

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Limit Cylinder Frame Operator, Infinite Haar Matrix, and Root Compression (`arxiv-2604.04257`)

Formalization of Section 5 of `arXiv:2604.04257` under standard Lean axioms for Bernoulli Cantor
parameters `0 < p < 1`: the maximum branch parameter `cantorMaxBranchParam p = max p (1 - p)`,
the norm-convergent limit operator `cantorLimitOp p = ∑' n, D_n E_n`, quantitative operator-norm
and top-eigenvalue error bounds for `K_∞ - K_m`, compactness, positivity, and self-adjointness of
`K_∞`, extension of the weighted Haar system to a complete `HilbertBasis` of `CantorL2 p`, the
explicit real symmetric tree-banded infinite matrix of `K_∞` in the weighted Haar basis, and the
two-dimensional root compression `M(p)` together with its closed-form top eigenvalue and Rayleigh
variational lower bound `rootCompressionTopEigenvalue p ≤ topEigenvalue (cantorLimitOp p)`.

## Main declarations

* `Papers.arxiv_2604_04257.cantorMaxBranchParam`: maximum branch weight `α = max p (1 - p)`.
* `Papers.arxiv_2604_04257.cantorLimitOp`: limit cylinder frame operator
  `K_∞ = ∑' n : ℕ, (cantorMassOp p n).comp (cantorCondExp p n)` on `CantorL2 p`.
* `Papers.arxiv_2604_04257.topEigenvalue`,
  `Papers.arxiv_2604_04257.topEigenvalue_eq_norm`,
  `Papers.arxiv_2604_04257.hasEigenvalue_topEigenvalue`,
  `Papers.arxiv_2604_04257.re_inner_le_topEigenvalue_mul_norm_sq`: top eigenvalue `λ_max(T)` of
  a compact positive operator `T : E →L[ℂ] E`, identification with `‖T‖`, and Rayleigh bound.
* `Papers.arxiv_2604_04257.norm_cantorMassOp`,
  `Papers.arxiv_2604_04257.hasSum_cantorLimitOp`,
  `Papers.arxiv_2604_04257.tendsto_cantorFrameOp_cantorLimitOp`,
  `Papers.arxiv_2604_04257.norm_cantorLimitOp_sub_cantorFrameOp_le`,
  `Papers.arxiv_2604_04257.isCompactOperator_cantorLimitOp`,
  `Papers.arxiv_2604_04257.isPositive_cantorLimitOp`,
  `Papers.arxiv_2604_04257.isSelfAdjoint_cantorLimitOp`,
  `Papers.arxiv_2604_04257.abs_topEigenvalue_cantorLimitOp_sub_cantorFrameOp_le`,
  `Papers.arxiv_2604_04257.tendsto_topEigenvalue_cantorFrameOp`: operator-norm and
  top-eigenvalue convergence of `K_m` to `K_∞`.
* `Papers.arxiv_2604_04257.weightedHaarHilbertBasis`,
  `Papers.arxiv_2604_04257.weightedHaarLimitMatrix`,
  `Papers.arxiv_2604_04257.inner_rootVector_cantorLimitOp_rootVector`,
  `Papers.arxiv_2604_04257.inner_weightedHaarUnit_cantorLimitOp_rootVector`,
  `Papers.arxiv_2604_04257.inner_weightedHaarUnit_cantorLimitOp_self`,
  `Papers.arxiv_2604_04257.inner_weightedHaarUnit_cantorLimitOp_of_incomparable`,
  `Papers.arxiv_2604_04257.inner_weightedHaarUnit_cantorLimitOp_of_append_false_prefix`,
  `Papers.arxiv_2604_04257.inner_weightedHaarUnit_cantorLimitOp_of_append_true_prefix`:
  weighted Haar `HilbertBasis` of `L²(μ_p)` and explicit tree-banded matrix entries of `K_∞`.
* `Papers.arxiv_2604_04257.rootCompressionBasis`,
  `Papers.arxiv_2604_04257.rootCompressionMatrix`,
  `Papers.arxiv_2604_04257.rootCompressionTopEigenvalue`,
  `Papers.arxiv_2604_04257.isGreatest_eigenvalues_rootCompressionMatrix`,
  `Papers.arxiv_2604_04257.rootCompressionTopEigenvalue_le_topEigenvalue_cantorLimitOp`:
  two-dimensional root compression `M(p)` and variational lower bound for `λ_max(K_∞)`.

## Source correspondence

* Source: `cantor.tex` (`arXiv:2604.04257`), Section 5:
  `prop:5-1`, `prop:5-2`, and `cor:5-3`.

## Formalization Notes

None.
-/

public section

open MeasureTheory InnerProductSpace Filter
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2604_04257

section BranchParamAndDefs

/-- Maximum Bernoulli branch weight `α = max p (1 - p)`. -/
noncomputable def cantorMaxBranchParam (p : ℝ) : ℝ :=
  max p (1 - p)

/-- Definitional formula for `cantorMaxBranchParam`. -/
lemma cantorMaxBranchParam_def (p : ℝ) :
    cantorMaxBranchParam p = max p (1 - p) := by rfl

/-- For every real `p`, `1 / 2 ≤ cantorMaxBranchParam p`. -/
theorem half_le_cantorMaxBranchParam (p : ℝ) :
    1 / 2 ≤ cantorMaxBranchParam p := by
  rw [cantorMaxBranchParam_def]
  by_cases h : p ≤ 1 / 2
  · exact le_trans (by linarith) (le_max_right p (1 - p))
  · exact le_trans (by linarith) (le_max_left p (1 - p))

/-- `cantorMaxBranchParam p` is strictly positive for every real `p`. -/
theorem cantorMaxBranchParam_pos (p : ℝ) : 0 < cantorMaxBranchParam p := by
  linarith [half_le_cantorMaxBranchParam p]

/-- `cantorMaxBranchParam p` is nonnegative for every real `p`. -/
theorem cantorMaxBranchParam_nonneg (p : ℝ) : 0 ≤ cantorMaxBranchParam p :=
  (cantorMaxBranchParam_pos p).le

/-- Left branch bound `p ≤ cantorMaxBranchParam p`. -/
lemma le_cantorMaxBranchParam_left (p : ℝ) : p ≤ cantorMaxBranchParam p :=
  le_max_left p (1 - p)

/-- Right branch bound `1 - p ≤ cantorMaxBranchParam p`. -/
lemma le_cantorMaxBranchParam_right (p : ℝ) : 1 - p ≤ cantorMaxBranchParam p :=
  le_max_right p (1 - p)

/-- For `0 < p < 1`, `cantorMaxBranchParam p < 1`. -/
theorem cantorMaxBranchParam_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorMaxBranchParam p < 1 := by
  rw [cantorMaxBranchParam_def]
  exact max_lt hp1 (by linarith)

/-- For `0 < p < 1`, `0 < 1 - cantorMaxBranchParam p`. -/
theorem one_sub_cantorMaxBranchParam_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < 1 - cantorMaxBranchParam p := by
  linarith [cantorMaxBranchParam_lt_one hp0 hp1]

/-- At `p = 2⁻¹`, `cantorMaxBranchParam 2⁻¹ = 2⁻¹`. -/
@[simp]
lemma cantorMaxBranchParam_inv_two : cantorMaxBranchParam 2⁻¹ = 2⁻¹ := by
  rw [cantorMaxBranchParam_def]; norm_num

/-- At the symmetric parameter `p = 1 / 2`, `cantorMaxBranchParam (1 / 2) = 1 / 2`. -/
lemma cantorMaxBranchParam_half : cantorMaxBranchParam (1 / 2) = 1 / 2 := by
  rw [cantorMaxBranchParam_def]; norm_num

/-- `CantorL2 p` is a nontrivial Hilbert space for every `p : ℝ`. -/
instance instNontrivialCantorL2 (p : ℝ) : Nontrivial (CantorL2 p) :=
  ⟨⟨rootVector p, 0, fun h ↦ by
    have hn := norm_rootVector p
    rw [h, norm_zero] at hn
    norm_num at hn⟩⟩

/-- The limit cylinder frame operator `K_∞ = ∑_{n=0}^∞ D_n E_n` on `CantorL2 p`. -/
noncomputable def cantorLimitOp (p : ℝ) : CantorL2 p →L[ℂ] CantorL2 p :=
  ∑' n : ℕ, (cantorMassOp p n).comp (cantorCondExp p n)

/-- Definitional formula for `cantorLimitOp`. -/
lemma cantorLimitOp_def (p : ℝ) :
    cantorLimitOp p = ∑' n : ℕ, (cantorMassOp p n).comp (cantorCondExp p n) := by rfl

/-- The top real eigenvalue `λ_max(T)` of a bounded operator `T` on a complex inner product
space, defined as the supremum of its real eigenvalues. -/
noncomputable def topEigenvalue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) : ℝ :=
  sSup {μ : ℝ | Module.End.HasEigenvalue (T : Module.End ℂ E) (μ : ℂ)}

/-- Definitional formula for `topEigenvalue`. -/
lemma topEigenvalue_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) :
    topEigenvalue T = sSup {μ : ℝ | Module.End.HasEigenvalue (T : Module.End ℂ E) (μ : ℂ)} := by
  rfl

end BranchParamAndDefs

section TopEigenvalue

/-- Every complex eigenvalue `μ` of a positive bounded operator `T : E →L[ℂ] E` is real and
belongs to `[0, ‖T‖]`. -/
theorem eq_ofReal_and_mem_Icc_norm_of_isPositive_hasEigenvalue
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →L[ℂ] E}
    (hP : T.IsPositive) {μ : ℂ} (hμ : Module.End.HasEigenvalue (T : Module.End ℂ E) μ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ ‖T‖ ∧ μ = (r : ℂ) := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.2
  have hv_eq : T v = μ • v := hv.apply_eq_smul
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
  obtain ⟨hre_eq, hre_nonneg⟩ := (ContinuousLinearMap.isPositive_iff_complex T).mp hP v
  have hinner1 : ⟪v, T v⟫_ℂ = (RCLike.re ⟪T v, v⟫_ℂ : ℂ) :=
    calc ⟪v, T v⟫_ℂ = starRingEnd ℂ ⟪T v, v⟫_ℂ := (inner_conj_symm v (T v)).symm
      _ = starRingEnd ℂ (RCLike.re ⟪T v, v⟫_ℂ : ℂ) := congrArg (starRingEnd ℂ) hre_eq.symm
      _ = (RCLike.re ⟪T v, v⟫_ℂ : ℂ) := Complex.conj_ofReal _
  have hinner2 : ⟪v, T v⟫_ℂ = μ * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [hv_eq, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  let r : ℝ := RCLike.re ⟪T v, v⟫_ℂ / ‖v‖ ^ 2
  have hr0 : 0 ≤ r := div_nonneg hre_nonneg hv_sq_pos.le
  have hμr : μ = (r : ℂ) := by
    have hneR : ‖v‖ ^ 2 ≠ 0 := hv_sq_pos.ne'
    have hneC : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hneR
    apply mul_right_cancel₀ hneC
    rw [← hinner2, hinner1]
    have hdiv : (RCLike.re ⟪T v, v⟫_ℂ : ℝ) = r * ‖v‖ ^ 2 := by
      dsimp only [r]
      exact (div_mul_cancel₀ _ hneR).symm
    exact_mod_cast hdiv
  have hr_le : r ≤ ‖T‖ := by
    have hnorm : r * ‖v‖ ≤ ‖T‖ * ‖v‖ := by
      calc r * ‖v‖
          = ‖(r : ℂ) • v‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
        _ = ‖T v‖ := by rw [← hμr, ← hv_eq]
        _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
    exact le_of_mul_le_mul_right hnorm hv_pos
  exact ⟨r, hr0, hr_le, hμr⟩

/-- Every real eigenvalue `μ` of a positive bounded operator `T : E →L[ℂ] E` satisfies
`0 ≤ μ ≤ ‖T‖`. -/
theorem eigenvalue_mem_Icc_norm_of_isPositive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →L[ℂ] E}
    (hP : T.IsPositive) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (T : Module.End ℂ E) (μ : ℂ)) :
    0 ≤ μ ∧ μ ≤ ‖T‖ := by
  obtain ⟨r, hr0, hr_le, hμr⟩ := eq_ofReal_and_mem_Icc_norm_of_isPositive_hasEigenvalue hP hμ
  have heq : μ = r := Complex.ofReal_injective hμr
  exact ⟨heq ▸ hr0, heq ▸ hr_le⟩

/-- For a compact positive operator `T` on a nontrivial complex Hilbert space `E`, `‖T‖` is an
eigenvalue of `T`. -/
theorem hasEigenvalue_norm_of_isCompactOperator_isPositive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {T : E →L[ℂ] E} (hK : IsCompactOperator T) (hP : T.IsPositive) :
    Module.End.HasEigenvalue (T : Module.End ℂ E) (‖T‖ : ℂ) := by
  by_cases hT : T = 0
  · subst hT
    rw [norm_zero, Complex.ofReal_zero]
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv⟩
    rw [Module.End.mem_eigenspace_iff]
    simp
  · have hnorm_ne : (‖T‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr hT
    have hnonneg : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hP
    have hspecR : ‖T‖ ∈ spectrum ℝ T :=
      CStarAlgebra.norm_mem_spectrum_of_nonneg T (ha := hnonneg)
    have hspecC : (‖T‖ : ℂ) ∈ spectrum ℂ T := (spectrum.algebraMap_mem_iff ℂ).mpr hspecR
    exact (hK.hasEigenvalue_iff_mem_spectrum hnorm_ne).mpr hspecC

/-- For a compact positive operator `T` on a nontrivial complex Hilbert space `E`, `‖T‖` is the
greatest real eigenvalue of `T`. -/
theorem isGreatest_eigenvalues_norm_of_isCompactOperator_isPositive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {T : E →L[ℂ] E} (hK : IsCompactOperator T) (hP : T.IsPositive) :
    IsGreatest {μ : ℝ | Module.End.HasEigenvalue (T : Module.End ℂ E) (μ : ℂ)} ‖T‖ :=
  ⟨hasEigenvalue_norm_of_isCompactOperator_isPositive hK hP,
    fun _ hμ ↦ (eigenvalue_mem_Icc_norm_of_isPositive hP hμ).2⟩

/-- For a compact positive operator `T` on a nontrivial complex Hilbert space `E`,
`topEigenvalue T = ‖T‖`. -/
theorem topEigenvalue_eq_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {T : E →L[ℂ] E} (hK : IsCompactOperator T) (hP : T.IsPositive) :
    topEigenvalue T = ‖T‖ := by
  rw [topEigenvalue_def]
  exact (isGreatest_eigenvalues_norm_of_isCompactOperator_isPositive hK hP).csSup_eq

/-- For a compact positive operator `T` on a nontrivial complex Hilbert space `E`,
`topEigenvalue T` is an eigenvalue of `T`. -/
theorem hasEigenvalue_topEigenvalue
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {T : E →L[ℂ] E} (hK : IsCompactOperator T) (hP : T.IsPositive) :
    Module.End.HasEigenvalue (T : Module.End ℂ E) (topEigenvalue T : ℂ) := by
  rw [topEigenvalue_eq_norm hK hP]
  exact hasEigenvalue_norm_of_isCompactOperator_isPositive hK hP

/-- For a compact positive operator `T` on a nontrivial complex Hilbert space `E`,
`0 ≤ topEigenvalue T`. -/
theorem topEigenvalue_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {T : E →L[ℂ] E} (hK : IsCompactOperator T) (hP : T.IsPositive) :
    0 ≤ topEigenvalue T := by
  rw [topEigenvalue_eq_norm hK hP]
  exact norm_nonneg T

/-- Every real eigenvalue `μ` of a compact positive operator `T` on a nontrivial complex Hilbert
space satisfies `μ ≤ topEigenvalue T`. -/
theorem le_topEigenvalue_of_hasEigenvalue
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {T : E →L[ℂ] E} (hK : IsCompactOperator T) (hP : T.IsPositive) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (T : Module.End ℂ E) (μ : ℂ)) :
    μ ≤ topEigenvalue T := by
  rw [topEigenvalue_eq_norm hK hP]
  exact (eigenvalue_mem_Icc_norm_of_isPositive hP hμ).2

/-- Rayleigh variational upper bound `re ⟪x, T x⟫ ≤ topEigenvalue T * ‖x‖ ^ 2` for any compact
positive operator `T` on a nontrivial complex Hilbert space. -/
theorem re_inner_le_topEigenvalue_mul_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {T : E →L[ℂ] E} (hK : IsCompactOperator T) (hP : T.IsPositive) (x : E) :
    RCLike.re ⟪x, T x⟫_ℂ ≤ topEigenvalue T * ‖x‖ ^ 2 := by
  rw [topEigenvalue_eq_norm hK hP]
  calc RCLike.re ⟪x, T x⟫_ℂ
      ≤ ‖⟪x, T x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm x (T x)
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

/-- Unit-vector Rayleigh bound `re ⟪x, T x⟫ ≤ topEigenvalue T` when `‖x‖ = 1`. -/
theorem re_inner_le_topEigenvalue_of_norm_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {T : E →L[ℂ] E} (hK : IsCompactOperator T) (hP : T.IsPositive) {x : E} (hx : ‖x‖ = 1) :
    RCLike.re ⟪x, T x⟫_ℂ ≤ topEigenvalue T := by
  simpa [hx] using re_inner_le_topEigenvalue_mul_norm_sq hK hP x

/-- Perturbation bound `|topEigenvalue T - topEigenvalue S| ≤ ‖T - S‖` for compact positive
operators `T, S` on a nontrivial complex Hilbert space. -/
theorem abs_topEigenvalue_sub_le_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {T S : E →L[ℂ] E} (hKT : IsCompactOperator T) (hPT : T.IsPositive)
    (hKS : IsCompactOperator S) (hPS : S.IsPositive) :
    |topEigenvalue T - topEigenvalue S| ≤ ‖T - S‖ := by
  rw [topEigenvalue_eq_norm hKT hPT, topEigenvalue_eq_norm hKS hPS]
  exact abs_norm_sub_norm_le T S

/-- For any positive operator `T` on a nontrivial complex Hilbert space, its complex spectrum is
contained in the image of `[0, ‖T‖]` under `Complex.ofReal`. -/
theorem spectrum_subset_ofReal_Icc_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {T : E →L[ℂ] E} (hP : T.IsPositive) :
    spectrum ℂ T ⊆ Complex.ofReal '' Set.Icc 0 ‖T‖ := by
  intro z hz
  have hsa : IsSelfAdjoint T := hP.isSelfAdjoint
  have hz_eq : z = (z.re : ℂ) := hsa.mem_spectrum_eq_re hz
  have hzR : z.re ∈ spectrum ℝ T := (spectrum.algebraMap_mem_iff ℂ).mp (hz_eq ▸ hz)
  have hz0 : 0 ≤ z.re := by
    rw [← hP.spectrumRestricts.rightInvOn hzR]
    exact NNReal.coe_nonneg _
  have hznorm : z.re ≤ ‖T‖ :=
    (Complex.re_le_norm z).trans (spectrum.norm_le_norm_of_mem hz)
  exact ⟨z.re, ⟨hz0, hznorm⟩, hz_eq.symm⟩

/-- For a compact positive operator `T` on a nontrivial complex Hilbert space, `spectrum ℂ T` is
contained in `Complex.ofReal '' Set.Icc 0 (topEigenvalue T)`. -/
theorem spectrum_subset_ofReal_Icc_topEigenvalue
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {T : E →L[ℂ] E} (hK : IsCompactOperator T) (hP : T.IsPositive) :
    spectrum ℂ T ⊆ Complex.ofReal '' Set.Icc 0 (topEigenvalue T) := by
  rw [topEigenvalue_eq_norm hK hP]
  exact spectrum_subset_ofReal_Icc_norm hP

end TopEigenvalue

section LimitOperatorConvergence

private lemma cantorWordWeight_replicate_maxBranch (p : ℝ) (n : ℕ) :
    cantorWordWeight p (List.replicate n (decide (p ≤ 1 - p))) =
      (cantorMaxBranchParam p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, cantorWordWeight_cons, ih, cantorMaxBranchParam_def, pow_succ']
    by_cases hp : p ≤ 1 - p
    · simp [hp]
    · have hp' : 1 - p ≤ p := le_of_not_ge hp
      simp [hp, max_eq_left hp']

/-- Norm upper bound `‖cantorMassOp p n‖ ≤ (cantorMaxBranchParam p) ^ n` (`0 ≤ p ≤ 1`). -/
theorem norm_cantorMassOp_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ‖cantorMassOp p n‖ ≤ (cantorMaxBranchParam p) ^ n := by
  rw [cantorMaxBranchParam_def]
  exact opNorm_cantorMassOp_le hp0 hp1 n

/-- Norm bound `‖(cantorMassOp p n).comp (cantorCondExp p n)‖ ≤ (cantorMaxBranchParam p) ^ n`
for `0 ≤ p ≤ 1`. -/
theorem norm_cantorMassOp_comp_cantorCondExp_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ‖(cantorMassOp p n).comp (cantorCondExp p n)‖ ≤ (cantorMaxBranchParam p) ^ n := by
  calc ‖(cantorMassOp p n).comp (cantorCondExp p n)‖
      ≤ ‖cantorMassOp p n‖ * ‖cantorCondExp p n‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖cantorMassOp p n‖ := by rw [norm_cantorCondExp, mul_one]
    _ ≤ (cantorMaxBranchParam p) ^ n := norm_cantorMassOp_le hp0 hp1 n

/-- Exact norm `‖(cantorMassOp p n).comp (cantorCondExp p n)‖ = (cantorMaxBranchParam p) ^ n`
for `0 < p < 1`. -/
theorem norm_cantorMassOp_comp_cantorCondExp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ‖(cantorMassOp p n).comp (cantorCondExp p n)‖ = (cantorMaxBranchParam p) ^ n := by
  refine le_antisymm (norm_cantorMassOp_comp_cantorCondExp_le hp0.le hp1.le n) ?_
  let w : List Bool := List.replicate n (decide (p ≤ 1 - p))
  have hwlen : w.length = n := List.length_replicate
  let v : CantorL2 p := cantorIndicator p w
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (cantorIndicator_ne_zero hp0 hp1 w)
  have hact : ((cantorMassOp p n).comp (cantorCondExp p n)) v =
      (((cantorMaxBranchParam p) ^ n : ℝ) : ℂ) • v := by
    rw [ContinuousLinearMap.comp_apply, cantorCondExp_cantorIndicator_of_len_le p hwlen.le,
      cantorMassOp_cantorIndicator_of_len p hwlen, cantorWordWeight_replicate_maxBranch]
  refine le_of_mul_le_mul_right ?_ hv_pos
  calc (cantorMaxBranchParam p) ^ n * ‖v‖
      = ‖(((cantorMaxBranchParam p) ^ n : ℝ) : ℂ) • v‖ := by
        rw [norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (cantorMaxBranchParam_nonneg p) n)]
    _ = ‖((cantorMassOp p n).comp (cantorCondExp p n)) v‖ := by rw [hact]
    _ ≤ ‖(cantorMassOp p n).comp (cantorCondExp p n)‖ * ‖v‖ :=
        ((cantorMassOp p n).comp (cantorCondExp p n)).le_opNorm v

/-- Exact operator norm `‖cantorMassOp p n‖ = (cantorMaxBranchParam p) ^ n` for `0 < p < 1`. -/
theorem norm_cantorMassOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ‖cantorMassOp p n‖ = (cantorMaxBranchParam p) ^ n := by
  refine le_antisymm (norm_cantorMassOp_le hp0.le hp1.le n) ?_
  calc (cantorMaxBranchParam p) ^ n
      = ‖(cantorMassOp p n).comp (cantorCondExp p n)‖ :=
        (norm_cantorMassOp_comp_cantorCondExp hp0 hp1 n).symm
    _ ≤ ‖cantorMassOp p n‖ * ‖cantorCondExp p n‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖cantorMassOp p n‖ := by rw [norm_cantorCondExp, mul_one]

/-- Geometric series `HasSum (fun n ↦ α ^ n) (1 / (1 - α))` for `0 < p < 1`. -/
theorem hasSum_cantorMaxBranchParam_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun n : ℕ ↦ (cantorMaxBranchParam p) ^ n) (1 / (1 - cantorMaxBranchParam p)) := by
  rw [one_div]
  exact hasSum_geometric_of_lt_one (cantorMaxBranchParam_nonneg p)
    (cantorMaxBranchParam_lt_one hp0 hp1)

/-- Summability of operator norms `∑_{n=0}^∞ ‖D_n E_n‖ < ∞` for `0 < p < 1`. -/
theorem summable_norm_cantorMassOp_comp_cantorCondExp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Summable (fun n : ℕ ↦ ‖(cantorMassOp p n).comp (cantorCondExp p n)‖) := by
  simp_rw [norm_cantorMassOp_comp_cantorCondExp hp0 hp1]
  exact (hasSum_cantorMaxBranchParam_pow hp0 hp1).summable

/-- Norm-summability of the series `∑_{n=0}^∞ D_n E_n` in `CantorL2 p →L[ℂ] CantorL2 p`
for `0 < p < 1`. -/
theorem summable_cantorMassOp_comp_cantorCondExp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Summable (fun n : ℕ ↦ (cantorMassOp p n).comp (cantorCondExp p n)) :=
  (summable_norm_cantorMassOp_comp_cantorCondExp hp0 hp1).of_norm

/-- Operator-norm series convergence `HasSum (fun n ↦ D_n E_n) K_∞` for `0 < p < 1`. -/
theorem hasSum_cantorLimitOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun n : ℕ ↦ (cantorMassOp p n).comp (cantorCondExp p n)) (cantorLimitOp p) := by
  rw [cantorLimitOp_def]
  exact (summable_cantorMassOp_comp_cantorCondExp hp0 hp1).hasSum

/-- Operator-norm convergence `K_m → K_∞` as `m → ∞` for `0 < p < 1`. -/
theorem tendsto_cantorFrameOp_cantorLimitOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (cantorFrameOp p) atTop (nhds (cantorLimitOp p)) :=
  ((hasSum_cantorLimitOp hp0 hp1).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦
    (cantorFrameOp_eq_sum_massOp_comp_condExp hp0 hp1 m).symm

/-- Explicit tail series `HasSum` for `K_∞ - K_m = ∑_{k=0}^∞ D_{m + 1 + k} E_{m + 1 + k}`
(`0 < p < 1`). -/
theorem hasSum_cantorLimitOp_sub_cantorFrameOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    HasSum (fun k : ℕ ↦ (cantorMassOp p (m + 1 + k)).comp (cantorCondExp p (m + 1 + k)))
      (cantorLimitOp p - cantorFrameOp p m) := by
  rw [cantorFrameOp_eq_sum_massOp_comp_condExp hp0 hp1 m]
  simpa [Nat.add_comm] using (hasSum_nat_add_iff' (m + 1)).mpr (hasSum_cantorLimitOp hp0 hp1)

/-- Geometric tail identity `∑_{k=0}^∞ α^{m + 1 + k} = α^{m + 1} / (1 - α)` for `0 < p < 1`. -/
theorem tsum_cantorMaxBranchParam_pow_shift {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    (∑' k : ℕ, (cantorMaxBranchParam p) ^ (m + 1 + k)) =
      (cantorMaxBranchParam p) ^ (m + 1) / (1 - cantorMaxBranchParam p) := by
  simp_rw [pow_add, tsum_mul_left, (hasSum_cantorMaxBranchParam_pow hp0 hp1).tsum_eq]; ring

/-- Series tail bound `‖K_∞ - K_m‖ ≤ ∑_{k=0}^∞ α^{m + 1 + k}` for `0 < p < 1` and `m ≥ 0`. -/
theorem norm_cantorLimitOp_sub_cantorFrameOp_le_tsum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) :
    ‖cantorLimitOp p - cantorFrameOp p m‖ ≤
      ∑' k : ℕ, (cantorMaxBranchParam p) ^ (m + 1 + k) := by
  have hs : Summable (fun k : ℕ ↦ (cantorMaxBranchParam p) ^ (m + 1 + k)) := by
    simp_rw [pow_add]; exact (hasSum_cantorMaxBranchParam_pow hp0 hp1).summable.mul_left _
  refine le_of_tendsto_of_tendsto
    (hasSum_cantorLimitOp_sub_cantorFrameOp hp0 hp1 m).tendsto_sum_nat.norm
    hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
    norm_cantorMassOp_comp_cantorCondExp_le hp0.le hp1.le (m + 1 + k))

/-- Closed-form operator-norm tail error bound `‖K_∞ - K_m‖ ≤ α^{m + 1} / (1 - α)` for
`0 < p < 1` and `m ≥ 0`. -/
theorem norm_cantorLimitOp_sub_cantorFrameOp_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    ‖cantorLimitOp p - cantorFrameOp p m‖ ≤
      (cantorMaxBranchParam p) ^ (m + 1) / (1 - cantorMaxBranchParam p) :=
  (norm_cantorLimitOp_sub_cantorFrameOp_le_tsum hp0 hp1 m).trans_eq
    (tsum_cantorMaxBranchParam_pow_shift hp0 hp1 m)

/-- `cantorLimitOp p` is a compact operator on `CantorL2 p` for `0 < p < 1`. -/
theorem isCompactOperator_cantorLimitOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsCompactOperator (cantorLimitOp p) :=
  isCompactOperator_of_tendsto (tendsto_cantorFrameOp_cantorLimitOp hp0 hp1)
    (Eventually.of_forall (isCompactOperator_cantorFrameOp p))

/-- Pointwise convergence `K_m f → K_∞ f` in `CantorL2 p` as `m → ∞` for `0 < p < 1`. -/
theorem tendsto_cantorFrameOp_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : CantorL2 p) :
    Tendsto (fun m ↦ cantorFrameOp p m f) atTop (nhds (cantorLimitOp p f)) :=
  ((ContinuousLinearMap.apply ℂ (CantorL2 p) f).continuous.tendsto (cantorLimitOp p)).comp
    (tendsto_cantorFrameOp_cantorLimitOp hp0 hp1)

/-- Sesquilinear-form convergence `⟪f, K_m g⟫ → ⟪f, K_∞ g⟫` as `m → ∞` for `0 < p < 1`. -/
theorem tendsto_inner_cantorFrameOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f g : CantorL2 p) :
    Tendsto (fun m ↦ ⟪f, cantorFrameOp p m g⟫_ℂ) atTop (nhds ⟪f, cantorLimitOp p g⟫_ℂ) :=
  tendsto_const_nhds.inner (tendsto_cantorFrameOp_apply hp0 hp1 g)

/-- `cantorLimitOp p` is self-adjoint on `CantorL2 p` for `0 < p < 1`. -/
theorem isSelfAdjoint_cantorLimitOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsSelfAdjoint (cantorLimitOp p) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g; dsimp only [ContinuousLinearMap.coe_coe]
  have h1 := (tendsto_cantorFrameOp_apply hp0 hp1 f).inner (𝕜 := ℂ) (tendsto_const_nhds (x := g))
  have heq : (fun m ↦ ⟪cantorFrameOp p m f, g⟫_ℂ) = (fun m ↦ ⟪f, cantorFrameOp p m g⟫_ℂ) := by
    ext m
    simpa only [ContinuousLinearMap.coe_coe] using
      (isSelfAdjoint_cantorFrameOp p m).isSymmetric f g
  exact tendsto_nhds_unique (heq ▸ h1) (tendsto_inner_cantorFrameOp hp0 hp1 f g)

/-- `cantorLimitOp p` is a positive operator on `CantorL2 p` for `0 < p < 1`. -/
theorem isPositive_cantorLimitOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (cantorLimitOp p).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro x
  have htend :=
    (tendsto_cantorFrameOp_apply hp0 hp1 x).inner (𝕜 := ℂ) (tendsto_const_nhds (x := x))
  have hre := Complex.continuous_re.continuousAt.tendsto.comp htend
  have him := Complex.continuous_ofReal.continuousAt.tendsto.comp hre
  have hpos_m := fun m ↦
    (ContinuousLinearMap.isPositive_iff_complex (cantorFrameOp p m)).mp
      (isPositive_cantorFrameOp p m) x
  have heq_fn : (fun m ↦ (RCLike.re ⟪cantorFrameOp p m x, x⟫_ℂ : ℂ)) =
      (fun m ↦ ⟪cantorFrameOp p m x, x⟫_ℂ) := funext fun m ↦ (hpos_m m).1
  exact ⟨tendsto_nhds_unique (heq_fn ▸ him) htend,
    ge_of_tendsto hre (Eventually.of_forall fun m ↦ (hpos_m m).2)⟩

/-- Levelwise vector series `HasSum (fun n ↦ ∑_{|u| = n} ⟪1_{C_u}, f⟫ 1_{C_u}) (K_∞ f)`
for `0 < p < 1`. -/
theorem hasSum_cantorLimitOp_apply_level {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : CantorL2 p) :
    HasSum
      (fun n : ℕ ↦ ∑ u ∈ cantorWordsOfLen n, ⟪cantorIndicator p u, f⟫_ℂ • cantorIndicator p u)
      (cantorLimitOp p f) := by
  refine ((ContinuousLinearMap.apply ℂ (CantorL2 p) f).hasSum
    (hasSum_cantorLimitOp hp0 hp1)).congr_fun fun n ↦ ?_
  symm; change ((cantorMassOp p n).comp (cantorCondExp p n)) f = _
  rw [ContinuousLinearMap.comp_apply, cantorMassOp_cantorCondExp_apply hp0 hp1 n f]

/-- Levelwise `tsum` expansion `K_∞ f = ∑' n, ∑_{|u| = n} ⟪1_{C_u}, f⟫ 1_{C_u}` (`0 < p < 1`). -/
theorem cantorLimitOp_apply_eq_tsum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : CantorL2 p) :
    cantorLimitOp p f =
      ∑' n : ℕ, ∑ u ∈ cantorWordsOfLen n, ⟪cantorIndicator p u, f⟫_ℂ • cantorIndicator p u :=
  (hasSum_cantorLimitOp_apply_level hp0 hp1 f).tsum_eq.symm

private lemma norm_sum_sq_of_pairwise_orthogonal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι) (g : ι → E)
    (hpair : (s : Set ι).Pairwise fun u v ↦ ⟪g u, g v⟫_ℂ = 0) :
    ‖∑ u ∈ s, g u‖ ^ 2 = ∑ u ∈ s, ‖g u‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ← ih (hpair.mono (Finset.subset_insert a s))]
    have horth : ⟪g a, ∑ u ∈ s, g u⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun u hu ↦ hpair (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hu) (fun h ↦ ha (h ▸ hu))
    rw [norm_add_sq (𝕜 := ℂ), horth]; simp

private lemma norm_sum_level_subset_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ)
    (f : CantorL2 p) {t : Finset (List Bool)} (ht : t ⊆ cantorWordsOfLen n) :
    ‖∑ u ∈ t, ⟪cantorIndicator p u, f⟫_ℂ • cantorIndicator p u‖ ≤
      (cantorMaxBranchParam p) ^ n * ‖f‖ := by
  let g : List Bool → CantorL2 p := fun u ↦ ⟪cantorIndicator p u, f⟫_ℂ • cantorIndicator p u
  have horth : ∀ {s : Finset (List Bool)}, s ⊆ cantorWordsOfLen n →
      ‖∑ u ∈ s, g u‖ ^ 2 = ∑ u ∈ s, ‖g u‖ ^ 2 := fun hs ↦
    norm_sum_sq_of_pairwise_orthogonal _ g fun u hu v hv huv ↦ by
      dsimp only [g]
      rw [inner_smul_left, inner_smul_right,
        pairwise_orthogonal_cantorIndicator_len p n (hs hu) (hs hv) huv, mul_zero, mul_zero]
  have hsq : ‖∑ u ∈ t, g u‖ ^ 2 ≤ ((cantorMaxBranchParam p) ^ n * ‖f‖) ^ 2 :=
    calc ‖∑ u ∈ t, g u‖ ^ 2 = ∑ u ∈ t, ‖g u‖ ^ 2 := horth ht
      _ ≤ ∑ u ∈ cantorWordsOfLen n, ‖g u‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ ↦ sq_nonneg _)
      _ = ‖∑ u ∈ cantorWordsOfLen n, g u‖ ^ 2 := (horth Finset.Subset.rfl).symm
      _ = ‖((cantorMassOp p n).comp (cantorCondExp p n)) f‖ ^ 2 := by
          rw [ContinuousLinearMap.comp_apply, cantorMassOp_cantorCondExp_apply hp0 hp1 n f]
      _ ≤ (‖(cantorMassOp p n).comp (cantorCondExp p n)‖ * ‖f‖) ^ 2 := by
          gcongr; exact ((cantorMassOp p n).comp (cantorCondExp p n)).le_opNorm f
      _ ≤ ((cantorMaxBranchParam p) ^ n * ‖f‖) ^ 2 := by
          gcongr; exact norm_cantorMassOp_comp_cantorCondExp_le hp0.le hp1.le n
  have hnonneg : 0 ≤ (cantorMaxBranchParam p) ^ n * ‖f‖ :=
    mul_nonneg (pow_nonneg (cantorMaxBranchParam_nonneg p) n) (norm_nonneg f)
  nlinarith [norm_nonneg (∑ u ∈ t, g u)]

/-- Unconditional vector series `HasSum (fun u : List Bool ↦ ⟪1_{C_u}, f⟫ 1_{C_u}) (K_∞ f)` in
`CantorL2 p` for `0 < p < 1`. -/
theorem hasSum_cantorLimitOp_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : CantorL2 p) :
    HasSum (fun u : List Bool ↦ ⟪cantorIndicator p u, f⟫_ℂ • cantorIndicator p u)
      (cantorLimitOp p f) := by
  classical
  let g : List Bool → CantorL2 p := fun u ↦ ⟪cantorIndicator p u, f⟫_ℂ • cantorIndicator p u
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have htail_tendsto : Tendsto
      (fun m : ℕ ↦ (cantorMaxBranchParam p) ^ (m + 1) / (1 - cantorMaxBranchParam p) * ‖f‖ +
        ‖cantorFrameOp p m f - cantorLimitOp p f‖) atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (cantorMaxBranchParam_nonneg p)
      (cantorMaxBranchParam_lt_one hp0 hp1)).comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto
        (fun m : ℕ ↦ (cantorMaxBranchParam p) ^ (m + 1) / (1 - cantorMaxBranchParam p) * ‖f‖)
        atTop (nhds 0) := by
      simpa using (hpow.div_const (1 - cantorMaxBranchParam p)).mul_const ‖f‖
    simpa using h1.add
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_cantorFrameOp_apply hp0 hp1 f))
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htail_tendsto ε hε
  have hm_lt : (cantorMaxBranchParam p) ^ (m + 1) / (1 - cantorMaxBranchParam p) * ‖f‖ +
      ‖cantorFrameOp p m f - cantorLimitOp p f‖ < ε := by
    have h0 := hm m le_rfl
    have hpos := one_sub_cantorMaxBranchParam_pos hp0 hp1
    have hα := cantorMaxBranchParam_nonneg p
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
  refine ⟨cantorWordsUpTo m, fun s hs ↦ ?_⟩
  rw [dist_eq_norm]
  have hsplit : ∑ u ∈ s, g u - cantorLimitOp p f =
      ∑ u ∈ s \ cantorWordsUpTo m, g u + (cantorFrameOp p m f - cantorLimitOp p f) := by
    have hunion : ∑ u ∈ s, g u =
        ∑ u ∈ cantorWordsUpTo m, g u + ∑ u ∈ s \ cantorWordsUpTo m, g u := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs]
    rw [hunion, cantorFrameOp_apply]; dsimp only [g]; abel
  let r : Finset (List Bool) := s \ cantorWordsUpTo m
  let M : ℕ := r.sup List.length
  have hr_part : ∑ u ∈ r, g u =
      ∑ k ∈ Finset.range (M + 1 - (m + 1)),
        ∑ u ∈ r.filter (fun u ↦ u.length = m + 1 + k), g u := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext u; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun hu ↦ ?_, by rintro ⟨_, _, hu, _⟩; exact hu⟩
      have hum : ¬ u.length ≤ m := by simpa using (Finset.mem_sdiff.mp hu).2
      have huM : u.length ≤ M := Finset.le_sup (f := List.length) hu
      exact ⟨u.length - (m + 1), by omega, hu, by omega⟩
    · intro i _ j _ hij; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro u hui huj; rw [Finset.mem_filter] at hui huj; omega
  have hr_norm : ‖∑ u ∈ r, g u‖ ≤
      (cantorMaxBranchParam p) ^ (m + 1) / (1 - cantorMaxBranchParam p) * ‖f‖ := by
    rw [hr_part]
    calc ‖∑ k ∈ Finset.range (M + 1 - (m + 1)),
            ∑ u ∈ r.filter (fun u ↦ u.length = m + 1 + k), g u‖
        ≤ ∑ k ∈ Finset.range (M + 1 - (m + 1)),
            ‖∑ u ∈ r.filter (fun u ↦ u.length = m + 1 + k), g u‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (M + 1 - (m + 1)),
            (cantorMaxBranchParam p) ^ (m + 1 + k) * ‖f‖ :=
          Finset.sum_le_sum fun k _ ↦ norm_sum_level_subset_le hp0 hp1 (m + 1 + k) f
            (fun u hu ↦ mem_cantorWordsOfLen.mpr (Finset.mem_filter.mp hu).2)
      _ = (∑ k ∈ Finset.range (M + 1 - (m + 1)),
            (cantorMaxBranchParam p) ^ (m + 1 + k)) * ‖f‖ := by rw [Finset.sum_mul]
      _ ≤ (∑' k : ℕ, (cantorMaxBranchParam p) ^ (m + 1 + k)) * ‖f‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
          have hsum_tail : Summable (fun k : ℕ ↦ (cantorMaxBranchParam p) ^ (m + 1 + k)) := by
            simp_rw [pow_add]; exact (hasSum_cantorMaxBranchParam_pow hp0 hp1).summable.mul_left _
          exact hsum_tail.sum_le_tsum _ (fun k _ ↦ pow_nonneg (cantorMaxBranchParam_nonneg p) _)
      _ = (cantorMaxBranchParam p) ^ (m + 1) / (1 - cantorMaxBranchParam p) * ‖f‖ := by
          rw [tsum_cantorMaxBranchParam_pow_shift hp0 hp1 m]
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add hr_norm le_rfl) hm_lt)

/-- Quadratic-form series `HasSum (fun u : List Bool ↦ ‖⟪1_{C_u}, f⟫‖ ^ 2) (re ⟪f, K_∞ f⟫)` for
`0 < p < 1`. -/
theorem hasSum_norm_sq_inner_cantorIndicator {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : CantorL2 p) :
    HasSum (fun u : List Bool ↦ ‖⟪cantorIndicator p u, f⟫_ℂ‖ ^ 2)
      (RCLike.re ⟪f, cantorLimitOp p f⟫_ℂ) := by
  refine (Complex.reCLM.hasSum
    ((hasSum_cantorLimitOp_apply hp0 hp1 f).mapL (innerSL ℂ f))).congr_fun fun u ↦ ?_
  dsimp; rw [inner_smul_right, ← inner_conj_symm f (cantorIndicator p u),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Quantitative top-eigenvalue error bound
`|topEigenvalue (cantorLimitOp p) - topEigenvalue (cantorFrameOp p m)| ≤ α^{m + 1} / (1 - α)`
for `0 < p < 1` and `m ≥ 0`. -/
theorem abs_topEigenvalue_cantorLimitOp_sub_cantorFrameOp_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) :
    |topEigenvalue (cantorLimitOp p) - topEigenvalue (cantorFrameOp p m)| ≤
      (cantorMaxBranchParam p) ^ (m + 1) / (1 - cantorMaxBranchParam p) :=
  (abs_topEigenvalue_sub_le_norm (isCompactOperator_cantorLimitOp hp0 hp1)
    (isPositive_cantorLimitOp hp0 hp1) (isCompactOperator_cantorFrameOp p m)
    (isPositive_cantorFrameOp p m)).trans (norm_cantorLimitOp_sub_cantorFrameOp_le hp0 hp1 m)

/-- Convergence of top eigenvalues `topEigenvalue (K_m) → topEigenvalue (K_∞)` as `m → ∞`
for `0 < p < 1`. -/
theorem tendsto_topEigenvalue_cantorFrameOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun m ↦ topEigenvalue (cantorFrameOp p m)) atTop
      (nhds (topEigenvalue (cantorLimitOp p))) := by
  rw [topEigenvalue_eq_norm (isCompactOperator_cantorLimitOp hp0 hp1)
    (isPositive_cantorLimitOp hp0 hp1)]
  have hfn : (fun m ↦ topEigenvalue (cantorFrameOp p m)) = (fun m ↦ ‖cantorFrameOp p m‖) :=
    funext fun m ↦ topEigenvalue_eq_norm (isCompactOperator_cantorFrameOp p m)
      (isPositive_cantorFrameOp p m)
  rw [hfn]; exact (tendsto_cantorFrameOp_cantorLimitOp hp0 hp1).norm

end LimitOperatorConvergence

section WeightedHaarLimitMatrix

/-- Complete orthonormal `HilbertBasis` `{e_φ} ∪ {e_w : w ∈ {0, 2}^{< ∞}}` of `CantorL2 p`
indexed by `Option (List Bool)` for `0 < p < 1`. -/
noncomputable def weightedHaarHilbertBasis {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HilbertBasis (Option (List Bool)) ℂ (CantorL2 p) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_weightedHaarSystem hp0 hp1) <| by
    rw [← Submodule.topologicalClosure_eq_top_iff, eq_top_iff, ← dense_span_cantorIndicators p]
    refine Submodule.topologicalClosure_mono ?_
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact cantorIndicator_mem_span_weightedHaarSystem hp0 hp1 w

/-- Coercion of `weightedHaarHilbertBasis` to `weightedHaarSystem p`. -/
@[simp]
theorem coe_weightedHaarHilbertBasis {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ⇑(weightedHaarHilbertBasis hp0 hp1) = weightedHaarSystem p := by
  rw [weightedHaarHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Infinite matrix `(i, j) ↦ ⟪e_i, K_∞ e_j⟫` of `cantorLimitOp p` in the weighted Haar basis
`weightedHaarSystem p`. -/
noncomputable def weightedHaarLimitMatrix (p : ℝ) (i j : Option (List Bool)) : ℂ :=
  ⟪weightedHaarSystem p i, cantorLimitOp p (weightedHaarSystem p j)⟫_ℂ

/-- Definitional formula for `weightedHaarLimitMatrix`. -/
lemma weightedHaarLimitMatrix_def (p : ℝ) (i j : Option (List Bool)) :
    weightedHaarLimitMatrix p i j =
      ⟪weightedHaarSystem p i, cantorLimitOp p (weightedHaarSystem p j)⟫_ℂ := by rfl

/-- Geometric series `HasSum (fun n ↦ q ^ n) (1 / (1 - q))` for `q = cantorSqWeightParam p`
(`0 < p < 1`). -/
theorem hasSum_cantorSqWeightParam_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun n : ℕ ↦ (cantorSqWeightParam p) ^ n) (1 / (1 - cantorSqWeightParam p)) := by
  rw [one_div]
  exact hasSum_geometric_of_lt_one (cantorSqWeightParam_nonneg p)
    (cantorSqWeightParam_lt_one hp0 hp1)

/-- `tsum` formula `∑' n, q ^ n = 1 / (1 - q)` for `0 < p < 1`. -/
theorem tsum_cantorSqWeightParam_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑' n : ℕ, (cantorSqWeightParam p) ^ n) = 1 / (1 - cantorSqWeightParam p) :=
  (hasSum_cantorSqWeightParam_pow hp0 hp1).tsum_eq

private lemma tendsto_geom_sum_succ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun r : ℕ ↦ ∑ j ∈ Finset.range (r + 1), (cantorSqWeightParam p) ^ j) atTop
      (nhds (1 / (1 - cantorSqWeightParam p))) :=
  (hasSum_cantorSqWeightParam_pow hp0 hp1).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private lemma inner_cantorLimitOp_eq_of_geom_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x y : CantorL2 p) (k : ℕ) (c : ℝ)
    (hfin : ∀ {m : ℕ}, k < m →
      ⟪x, cantorFrameOp p m y⟫_ℂ =
        ((c * ∑ j ∈ Finset.range (m - k), (cantorSqWeightParam p) ^ j : ℝ) : ℂ)) :
    ⟪x, cantorLimitOp p y⟫_ℂ = ((c / (1 - cantorSqWeightParam p) : ℝ) : ℂ) := by
  have hlim1 := (tendsto_inner_cantorFrameOp hp0 hp1 x y).comp (tendsto_add_atTop_nat (k + 1))
  have hlim2 : Tendsto
      (fun r : ℕ ↦ ((c * ∑ j ∈ Finset.range (r + 1), (cantorSqWeightParam p) ^ j : ℝ) : ℂ))
      atTop (nhds ((c * (1 / (1 - cantorSqWeightParam p)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_geom_sum_succ hp0 hp1).const_mul c)
  have heq : (fun r : ℕ ↦ ⟪x, cantorFrameOp p (r + (k + 1)) y⟫_ℂ) =
      (fun r : ℕ ↦ ((c * ∑ j ∈ Finset.range (r + 1), (cantorSqWeightParam p) ^ j : ℝ) : ℂ)) := by
    ext r
    have hk : k < r + (k + 1) := by omega
    have hsub : r + (k + 1) - k = r + 1 := by omega
    rw [hfin hk, hsub]
  rw [tendsto_nhds_unique hlim1 (heq ▸ hlim2), mul_one_div]

private lemma sqrt_pow_three_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x) ^ 3 = x ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

/-- Root-root matrix entry as a geometric series `⟪φ, K_∞ φ⟫ = ∑' n, q ^ n` (`0 < p < 1`). -/
theorem inner_rootVector_cantorLimitOp_rootVector_eq_tsum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ⟪rootVector p, cantorLimitOp p (rootVector p)⟫_ℂ =
      ((∑' n : ℕ, (cantorSqWeightParam p) ^ n : ℝ) : ℂ) := by
  have hlim1 := tendsto_inner_cantorFrameOp hp0 hp1 (rootVector p) (rootVector p)
  have hlim2 : Tendsto
      (fun m : ℕ ↦ ((∑ n ∈ Finset.range (m + 1), (cantorSqWeightParam p) ^ n : ℝ) : ℂ))
      atTop (nhds ((1 / (1 - cantorSqWeightParam p) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_geom_sum_succ hp0 hp1)
  have heq : (fun m : ℕ ↦ ⟪rootVector p, cantorFrameOp p m (rootVector p)⟫_ℂ) =
      (fun m : ℕ ↦ ((∑ n ∈ Finset.range (m + 1), (cantorSqWeightParam p) ^ n : ℝ) : ℂ)) :=
    funext fun m ↦ inner_rootVector_cantorFrameOp_rootVector hp0.le hp1.le m
  rw [tsum_cantorSqWeightParam_pow hp0 hp1]
  exact tendsto_nhds_unique hlim1 (heq ▸ hlim2)

/-- Root diagonal matrix entry `⟪φ, K_∞ φ⟫ = 1 / (1 - q)` for `0 < p < 1`. -/
theorem inner_rootVector_cantorLimitOp_rootVector {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ⟪rootVector p, cantorLimitOp p (rootVector p)⟫_ℂ =
      ((1 / (1 - cantorSqWeightParam p) : ℝ) : ℂ) := by
  rw [inner_rootVector_cantorLimitOp_rootVector_eq_tsum hp0 hp1,
    tsum_cantorSqWeightParam_pow hp0 hp1]

/-- Unnormalized root-difference limit entry
`⟪h_w^{(p)}, K_∞ φ⟫ = p (1 - p) (2 p - 1) μ_p(C_w)^2 / (1 - q)` for `0 < p < 1`. -/
theorem inner_weightedHaarVec_cantorLimitOp_rootVector {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : List Bool) :
    ⟪weightedHaarVec p w, cantorLimitOp p (rootVector p)⟫_ℂ =
      ((p * (1 - p) * (2 * p - 1) * (cantorWordWeight p w) ^ 2 /
        (1 - cantorSqWeightParam p) : ℝ) : ℂ) :=
  inner_cantorLimitOp_eq_of_geom_sum hp0 hp1 (weightedHaarVec p w) (rootVector p) w.length
    (p * (1 - p) * (2 * p - 1) * (cantorWordWeight p w) ^ 2)
    fun hw ↦ inner_weightedHaarVec_cantorFrameOp_rootVector hp0.le hp1.le hw

/-- Unnormalized diagonal Haar limit entry
`⟪h_w^{(p)}, K_∞ h_w^{(p)}⟫ = 2 p^2 (1 - p)^2 μ_p(C_w)^2 / (1 - q)` for `0 < p < 1`. -/
theorem inner_weightedHaarVec_cantorLimitOp_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : List Bool) :
    ⟪weightedHaarVec p w, cantorLimitOp p (weightedHaarVec p w)⟫_ℂ =
      ((2 * p ^ 2 * (1 - p) ^ 2 * (cantorWordWeight p w) ^ 2 /
        (1 - cantorSqWeightParam p) : ℝ) : ℂ) :=
  inner_cantorLimitOp_eq_of_geom_sum hp0 hp1 (weightedHaarVec p w) (weightedHaarVec p w) w.length
    (2 * p ^ 2 * (1 - p) ^ 2 * (cantorWordWeight p w) ^ 2)
    fun hw ↦ inner_weightedHaarVec_cantorFrameOp_self hp0.le hp1.le hw

/-- Normalized root-Haar matrix entry `⟪e_w, K_∞ e_φ⟫` in square-root form for `0 < p < 1`. -/
theorem inner_weightedHaarUnit_cantorLimitOp_rootVector_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : List Bool) :
    ⟪weightedHaarUnit p w, cantorLimitOp p (rootVector p)⟫_ℂ =
      (((2 * p - 1) / (2 * Real.sqrt (p * (1 - p))) *
        (Real.sqrt (cantorWordWeight p w)) ^ 3 : ℝ) : ℂ) := by
  rw [inner_cantorLimitOp_eq_of_geom_sum hp0 hp1 (weightedHaarUnit p w) (rootVector p) w.length
    ((2 * p - 1) * Real.sqrt (p * (1 - p)) * (Real.sqrt (cantorWordWeight p w)) ^ 3)
    fun hw ↦ inner_weightedHaarUnit_cantorFrameOp_rootVector hp0 hp1 hw]
  congr 1
  rw [one_sub_cantorSqWeightParam]
  set a : ℝ := p * (1 - p)
  have ha : 0 < a := mul_pos hp0 (sub_pos.mpr hp1)
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have ha_eq : 2 * p * (1 - p) = 2 * (Real.sqrt a) ^ 2 := by
    rw [Real.sq_sqrt ha.le]
    dsimp only [a]
    ring
  rw [ha_eq]
  field_simp

/-- Normalized root-Haar matrix entry
`⟪e_w, K_∞ e_φ⟫ = ((2 p - 1) / (2 √(p (1 - p)))) μ_p(C_w)^{3/2}` for `0 < p < 1`. -/
theorem inner_weightedHaarUnit_cantorLimitOp_rootVector {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : List Bool) :
    ⟪weightedHaarUnit p w, cantorLimitOp p (rootVector p)⟫_ℂ =
      (((2 * p - 1) / (2 * Real.sqrt (p * (1 - p))) *
        (cantorWordWeight p w) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
  rw [inner_weightedHaarUnit_cantorLimitOp_rootVector_sqrt hp0 hp1 w,
    sqrt_pow_three_eq_rpow (cantorWordWeight_nonneg hp0.le hp1.le w)]

/-- Symmetric root-Haar matrix entry
`⟪e_φ, K_∞ e_w⟫ = ((2 p - 1) / (2 √(p (1 - p)))) μ_p(C_w)^{3/2}` for `0 < p < 1`. -/
theorem inner_rootVector_cantorLimitOp_weightedHaarUnit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : List Bool) :
    ⟪rootVector p, cantorLimitOp p (weightedHaarUnit p w)⟫_ℂ =
      (((2 * p - 1) / (2 * Real.sqrt (p * (1 - p))) *
        (cantorWordWeight p w) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
  have hs := (isSelfAdjoint_cantorLimitOp hp0 hp1).isSymmetric
    (weightedHaarUnit p w) (rootVector p)
  dsimp only [ContinuousLinearMap.coe_coe] at hs
  rw [← inner_conj_symm, hs, inner_weightedHaarUnit_cantorLimitOp_rootVector hp0 hp1 w,
    Complex.conj_ofReal]

/-- Diagonal weighted Haar matrix entry `⟪e_w, K_∞ e_w⟫ = μ_p(C_w)` for `0 < p < 1`. -/
theorem inner_weightedHaarUnit_cantorLimitOp_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : List Bool) :
    ⟪weightedHaarUnit p w, cantorLimitOp p (weightedHaarUnit p w)⟫_ℂ =
      (cantorWordWeight p w : ℂ) := by
  rw [inner_cantorLimitOp_eq_of_geom_sum hp0 hp1 (weightedHaarUnit p w) (weightedHaarUnit p w)
    w.length (2 * p * (1 - p) * cantorWordWeight p w)
    fun hw ↦ inner_weightedHaarUnit_cantorFrameOp_self_eq hp0 hp1 hw]
  congr 1
  rw [one_sub_cantorSqWeightParam]
  have hp_ne : p ≠ 0 := hp0.ne'
  have hp1_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  field_simp

/-- Incomparable vanishing `⟪e_u, K_∞ e_v⟫ = 0` when neither `u` nor `v` is a prefix of the
other (`0 < p < 1`). -/
theorem inner_weightedHaarUnit_cantorLimitOp_of_incomparable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {u v : List Bool} (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    ⟪weightedHaarUnit p u, cantorLimitOp p (weightedHaarUnit p v)⟫_ℂ = 0 := by
  have hlim1 := tendsto_inner_cantorFrameOp hp0 hp1 (weightedHaarUnit p u) (weightedHaarUnit p v)
  have heq : (fun m : ℕ ↦ ⟪weightedHaarUnit p u, cantorFrameOp p m (weightedHaarUnit p v)⟫_ℂ) =
      fun _ ↦ (0 : ℂ) :=
    funext fun m ↦ inner_weightedHaarUnit_cantorFrameOp_of_incomparable hp0 hp1 m h1 h2
  exact tendsto_nhds_unique hlim1 (heq ▸ tendsto_const_nhds)

/-- Tree-bandedness of `K_∞` in the weighted Haar basis: `⟪e_u, K_∞ e_v⟫ = 0` unless `u` and `v`
are comparable (`u <+: v ∨ v <+: u`). -/
theorem inner_weightedHaarUnit_cantorLimitOp_eq_zero_of_not_comparable {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {u v : List Bool} (h : ¬ (u <+: v ∨ v <+: u)) :
    ⟪weightedHaarUnit p u, cantorLimitOp p (weightedHaarUnit p v)⟫_ℂ = 0 := by
  push Not at h
  exact inner_weightedHaarUnit_cantorLimitOp_of_incomparable hp0 hp1 h.1 h.2

/-- Off-diagonal weighted Haar matrix entry `⟪e_u, K_∞ e_v⟫` when `v` begins with `u ++ [false]`
(`0 < p < 1`). -/
theorem inner_weightedHaarUnit_cantorLimitOp_of_append_false_prefix {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {u v : List Bool} (huv : u ++ [false] <+: v) :
    ⟪weightedHaarUnit p u, cantorLimitOp p (weightedHaarUnit p v)⟫_ℂ =
      (((2 * p - 1) / (2 * p) *
        ((cantorWordWeight p v) ^ ((3 : ℝ) / 2) /
          (cantorWordWeight p u) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) := by
  rw [inner_cantorLimitOp_eq_of_geom_sum hp0 hp1 (weightedHaarUnit p u) (weightedHaarUnit p v)
    v.length ((1 - p) * (2 * p - 1) *
      ((Real.sqrt (cantorWordWeight p v)) ^ 3 / Real.sqrt (cantorWordWeight p u)))
    fun hv ↦ inner_weightedHaarUnit_cantorFrameOp_of_append_false_prefix hp0 hp1 huv hv]
  congr 1
  rw [one_sub_cantorSqWeightParam,
    sqrt_pow_three_eq_rpow (cantorWordWeight_nonneg hp0.le hp1.le v), Real.sqrt_eq_rpow]
  have hp_ne : p ≠ 0 := hp0.ne'
  have hp1_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  field_simp

/-- Off-diagonal weighted Haar matrix entry `⟪e_u, K_∞ e_v⟫` when `v` begins with `u ++ [true]`
(`0 < p < 1`). -/
theorem inner_weightedHaarUnit_cantorLimitOp_of_append_true_prefix {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {u v : List Bool} (huv : u ++ [true] <+: v) :
    ⟪weightedHaarUnit p u, cantorLimitOp p (weightedHaarUnit p v)⟫_ℂ =
      ((-((2 * p - 1) / (2 * (1 - p))) *
        ((cantorWordWeight p v) ^ ((3 : ℝ) / 2) /
          (cantorWordWeight p u) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) := by
  rw [inner_cantorLimitOp_eq_of_geom_sum hp0 hp1 (weightedHaarUnit p u) (weightedHaarUnit p v)
    v.length (-p * (2 * p - 1) *
      ((Real.sqrt (cantorWordWeight p v)) ^ 3 / Real.sqrt (cantorWordWeight p u)))
    fun hv ↦ inner_weightedHaarUnit_cantorFrameOp_of_append_true_prefix hp0 hp1 huv hv]
  congr 1
  rw [one_sub_cantorSqWeightParam,
    sqrt_pow_three_eq_rpow (cantorWordWeight_nonneg hp0.le hp1.le v), Real.sqrt_eq_rpow]
  have hp_ne : p ≠ 0 := hp0.ne'
  have hp1_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  field_simp

/-- Unified proper-prefix formula for `⟪e_u, K_∞ e_v⟫` (`u <+: v`, `u ≠ v`, `0 < p < 1`). -/
theorem inner_weightedHaarUnit_cantorLimitOp_of_prefix_ne {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {u v : List Bool} (huv : u <+: v) (hne : u ≠ v) :
    ⟪weightedHaarUnit p u, cantorLimitOp p (weightedHaarUnit p v)⟫_ℂ =
      if u ++ [false] <+: v then
        (((2 * p - 1) / (2 * p) *
          ((cantorWordWeight p v) ^ ((3 : ℝ) / 2) /
            (cantorWordWeight p u) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ)
      else
        ((-((2 * p - 1) / (2 * (1 - p))) *
          ((cantorWordWeight p v) ^ ((3 : ℝ) / 2) /
            (cantorWordWeight p u) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) := by
  rcases append_false_prefix_or_append_true_prefix_of_prefix_ne huv hne with hf | ht
  · simp [hf, inner_weightedHaarUnit_cantorLimitOp_of_append_false_prefix hp0 hp1 hf]
  · have hnf : ¬ u ++ [false] <+: v :=
      fun hf ↦ not_append_false_prefix_and_append_true_prefix u v ⟨hf, ht⟩
    simp [hnf, inner_weightedHaarUnit_cantorLimitOp_of_append_true_prefix hp0 hp1 ht]

/-- Reverse proper-prefix formula for `⟪e_u, K_∞ e_v⟫` (`v <+: u`, `v ≠ u`, `0 < p < 1`),
derived by self-adjointness of `cantorLimitOp p`. -/
theorem inner_weightedHaarUnit_cantorLimitOp_of_prefix_ne_symm {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {u v : List Bool} (hvu : v <+: u) (hne : v ≠ u) :
    ⟪weightedHaarUnit p u, cantorLimitOp p (weightedHaarUnit p v)⟫_ℂ =
      if v ++ [false] <+: u then
        (((2 * p - 1) / (2 * p) *
          ((cantorWordWeight p u) ^ ((3 : ℝ) / 2) /
            (cantorWordWeight p v) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ)
      else
        ((-((2 * p - 1) / (2 * (1 - p))) *
          ((cantorWordWeight p u) ^ ((3 : ℝ) / 2) /
            (cantorWordWeight p v) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) := by
  have hs := (isSelfAdjoint_cantorLimitOp hp0 hp1).isSymmetric
    (weightedHaarUnit p v) (weightedHaarUnit p u)
  dsimp only [ContinuousLinearMap.coe_coe] at hs
  rw [← inner_conj_symm, hs, inner_weightedHaarUnit_cantorLimitOp_of_prefix_ne hp0 hp1 hvu hne]
  split_ifs <;> exact Complex.conj_ofReal _

/-- Every entry of `weightedHaarLimitMatrix p` is real (fixed by `star`) for `0 < p < 1`. -/
theorem star_weightedHaarLimitMatrix {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i j : Option (List Bool)) :
    star (weightedHaarLimitMatrix p i j) = weightedHaarLimitMatrix p i j := by
  rw [weightedHaarLimitMatrix_def]
  cases i with
  | none =>
    cases j with
    | none =>
      rw [weightedHaarSystem_none, inner_rootVector_cantorLimitOp_rootVector hp0 hp1]
      exact Complex.conj_ofReal _
    | some v =>
      rw [weightedHaarSystem_none, weightedHaarSystem_some,
        inner_rootVector_cantorLimitOp_weightedHaarUnit hp0 hp1 v]
      exact Complex.conj_ofReal _
  | some u =>
    cases j with
    | none =>
      rw [weightedHaarSystem_some, weightedHaarSystem_none,
        inner_weightedHaarUnit_cantorLimitOp_rootVector hp0 hp1 u]
      exact Complex.conj_ofReal _
    | some v =>
      rw [weightedHaarSystem_some, weightedHaarSystem_some]
      by_cases huv : u = v
      · rw [huv, inner_weightedHaarUnit_cantorLimitOp_self hp0 hp1 v]; exact Complex.conj_ofReal _
      · by_cases h1 : u <+: v
        · rw [inner_weightedHaarUnit_cantorLimitOp_of_prefix_ne hp0 hp1 h1 huv]
          split_ifs <;> exact Complex.conj_ofReal _
        · by_cases h2 : v <+: u
          · rw [inner_weightedHaarUnit_cantorLimitOp_of_prefix_ne_symm hp0 hp1 h2 (Ne.symm huv)]
            split_ifs <;> exact Complex.conj_ofReal _
          · rw [inner_weightedHaarUnit_cantorLimitOp_of_incomparable hp0 hp1 h1 h2]; simp

/-- Every entry of `weightedHaarLimitMatrix p` has zero imaginary part for `0 < p < 1`. -/
theorem weightedHaarLimitMatrix_im {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i j : Option (List Bool)) :
    (weightedHaarLimitMatrix p i j).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_weightedHaarLimitMatrix hp0 hp1 i j)

/-- Symmetry `weightedHaarLimitMatrix p i j = weightedHaarLimitMatrix p j i` of the infinite
weighted Haar matrix of `K_∞` for `0 < p < 1`. -/
theorem weightedHaarLimitMatrix_symm {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i j : Option (List Bool)) :
    weightedHaarLimitMatrix p i j = weightedHaarLimitMatrix p j i := by
  have hs := (isSelfAdjoint_cantorLimitOp hp0 hp1).isSymmetric
    (weightedHaarSystem p j) (weightedHaarSystem p i)
  dsimp only [ContinuousLinearMap.coe_coe] at hs
  calc weightedHaarLimitMatrix p i j
      = star (weightedHaarLimitMatrix p i j) := (star_weightedHaarLimitMatrix hp0 hp1 i j).symm
    _ = ⟪cantorLimitOp p (weightedHaarSystem p j), weightedHaarSystem p i⟫_ℂ := by
          rw [weightedHaarLimitMatrix_def, RCLike.star_def, inner_conj_symm]
    _ = weightedHaarLimitMatrix p j i := by rw [hs, ← weightedHaarLimitMatrix_def]

end WeightedHaarLimitMatrix

section RootCompression

/-- Explicit root-level sibling difference `h_∅^{(p)} = (1 - p) 1_{C_0} - p 1_{C_2}`. -/
lemma weightedHaarVec_nil (p : ℝ) :
    weightedHaarVec p [] =
      ((1 - p : ℝ) : ℂ) • cantorIndicator p [false] - (p : ℂ) • cantorIndicator p [true] := by
  rw [weightedHaarVec_def]; simp

/-- Explicit normalized root-level Haar vector `e_∅ = (√(p (1 - p)))⁻¹ • h_∅^{(p)}`. -/
lemma weightedHaarUnit_nil (p : ℝ) :
    weightedHaarUnit p [] =
      (((Real.sqrt (p * (1 - p)))⁻¹ : ℝ) : ℂ) • weightedHaarVec p [] := by
  rw [weightedHaarUnit_def, cantorWordWeight_nil, mul_one]

/-- Two-element root-compression basis `![φ, e_∅]` in `CantorL2 p`. -/
noncomputable def rootCompressionBasis (p : ℝ) : Fin 2 → CantorL2 p :=
  ![rootVector p, weightedHaarUnit p []]

/-- Definitional formula for `rootCompressionBasis`. -/
lemma rootCompressionBasis_def (p : ℝ) :
    rootCompressionBasis p = ![rootVector p, weightedHaarUnit p []] := by rfl

/-- First root-compression basis vector `rootCompressionBasis p 0 = rootVector p`. -/
@[simp]
lemma rootCompressionBasis_zero (p : ℝ) : rootCompressionBasis p 0 = rootVector p := by rfl

/-- Second root-compression basis vector `rootCompressionBasis p 1 = weightedHaarUnit p []`. -/
@[simp]
lemma rootCompressionBasis_one (p : ℝ) : rootCompressionBasis p 1 = weightedHaarUnit p [] := by
  rfl

/-- For `0 < p < 1`, `rootCompressionBasis p = ![φ, e_∅]` is orthonormal in `CantorL2 p`. -/
theorem orthonormal_rootCompressionBasis {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Orthonormal ℂ (rootCompressionBasis p) := by
  let idx : Fin 2 → Option (List Bool) := ![none, some []]
  have hinj : Function.Injective idx := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢
  have heq : rootCompressionBasis p = weightedHaarSystem p ∘ idx := by
    funext i; fin_cases i <;> simp [idx]
  rw [heq]; exact (orthonormal_weightedHaarSystem hp0 hp1).comp idx hinj

/-- The `2 × 2` real symmetric matrix `M(p)` representing the compression of `K_∞` to
`span {φ, e_∅}` in the orthonormal basis `{φ, e_∅}`. -/
noncomputable def rootCompressionMatrix (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 1 / (1 - cantorSqWeightParam p)
      else (2 * p - 1) * Real.sqrt (p * (1 - p)) / (1 - cantorSqWeightParam p)
    else
      if j = 0 then (2 * p - 1) * Real.sqrt (p * (1 - p)) / (1 - cantorSqWeightParam p)
      else 1

/-- Definitional formula for `rootCompressionMatrix`. -/
lemma rootCompressionMatrix_def (p : ℝ) :
    rootCompressionMatrix p =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then 1 / (1 - cantorSqWeightParam p)
          else (2 * p - 1) * Real.sqrt (p * (1 - p)) / (1 - cantorSqWeightParam p)
        else
          if j = 0 then (2 * p - 1) * Real.sqrt (p * (1 - p)) / (1 - cantorSqWeightParam p)
          else 1 := by rfl

/-- `(0, 0)` entry of `rootCompressionMatrix p`. -/
@[simp]
lemma rootCompressionMatrix_zero_zero (p : ℝ) :
    rootCompressionMatrix p 0 0 = 1 / (1 - cantorSqWeightParam p) := by rfl

/-- `(0, 1)` entry of `rootCompressionMatrix p`. -/
@[simp]
lemma rootCompressionMatrix_zero_one (p : ℝ) :
    rootCompressionMatrix p 0 1 =
      (2 * p - 1) * Real.sqrt (p * (1 - p)) / (1 - cantorSqWeightParam p) := by rfl

/-- `(1, 0)` entry of `rootCompressionMatrix p`. -/
@[simp]
lemma rootCompressionMatrix_one_zero (p : ℝ) :
    rootCompressionMatrix p 1 0 =
      (2 * p - 1) * Real.sqrt (p * (1 - p)) / (1 - cantorSqWeightParam p) := by rfl

/-- `(1, 1)` entry of `rootCompressionMatrix p`. -/
@[simp]
lemma rootCompressionMatrix_one_one (p : ℝ) : rootCompressionMatrix p 1 1 = 1 := by rfl

/-- `rootCompressionMatrix p` is symmetric (`M(p)ᵀ = M(p)`). -/
theorem isSymm_rootCompressionMatrix (p : ℝ) : (rootCompressionMatrix p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- In the orthonormal basis `rootCompressionBasis p = ![φ, e_∅]`, the compression entries
`⟪v_i, K_∞ v_j⟫` match `rootCompressionMatrix p i j` (`0 < p < 1`). -/
theorem inner_rootCompressionBasis_cantorLimitOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i j : Fin 2) :
    ⟪rootCompressionBasis p i, cantorLimitOp p (rootCompressionBasis p j)⟫_ℂ =
      (rootCompressionMatrix p i j : ℂ) := by
  have hoff : (2 * p - 1) / (2 * Real.sqrt (p * (1 - p))) =
      (2 * p - 1) * Real.sqrt (p * (1 - p)) / (1 - cantorSqWeightParam p) := by
    have ha : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
    have hsa : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsq : 1 - cantorSqWeightParam p = 2 * (Real.sqrt (p * (1 - p))) ^ 2 := by
      rw [one_sub_cantorSqWeightParam, Real.sq_sqrt ha.le]; ring
    rw [hsq]; field_simp
  fin_cases i <;> fin_cases j
  · exact inner_rootVector_cantorLimitOp_rootVector hp0 hp1
  · simp only [Fin.zero_eta, Fin.mk_one, rootCompressionBasis_zero, rootCompressionBasis_one,
      rootCompressionMatrix_zero_one]
    rw [inner_rootVector_cantorLimitOp_weightedHaarUnit hp0 hp1 [], cantorWordWeight_nil,
      Real.one_rpow, mul_one, hoff]
  · simp only [Fin.mk_one, Fin.zero_eta, rootCompressionBasis_one, rootCompressionBasis_zero,
      rootCompressionMatrix_one_zero]
    rw [inner_weightedHaarUnit_cantorLimitOp_rootVector hp0 hp1 [], cantorWordWeight_nil,
      Real.one_rpow, mul_one, hoff]
  · simp only [Fin.mk_one, rootCompressionBasis_one, rootCompressionMatrix_one_one]
    rw [inner_weightedHaarUnit_cantorLimitOp_self hp0 hp1 [], cantorWordWeight_nil,
      Complex.ofReal_one]

/-- Two-dimensional subspace `span {φ, e_∅}` of `CantorL2 p`. -/
noncomputable def rootCompressionSubspace (p : ℝ) : Submodule ℂ (CantorL2 p) :=
  Submodule.span ℂ (Set.range (rootCompressionBasis p))

/-- Definitional formula for `rootCompressionSubspace`. -/
lemma rootCompressionSubspace_def (p : ℝ) :
    rootCompressionSubspace p = Submodule.span ℂ (Set.range (rootCompressionBasis p)) := by rfl

/-- `rootCompressionSubspace p` is finite-dimensional over `ℂ`. -/
instance finiteDimensional_rootCompressionSubspace (p : ℝ) :
    FiniteDimensional ℂ (rootCompressionSubspace p) := by
  rw [rootCompressionSubspace_def]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Orthonormal basis `{φ, e_∅}` of `rootCompressionSubspace p` (`0 < p < 1`). -/
noncomputable def rootCompressionOrthonormalBasis {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    OrthonormalBasis (Fin 2) ℂ (rootCompressionSubspace p) :=
  let v : Fin 2 → rootCompressionSubspace p :=
    fun i ↦ ⟨rootCompressionBasis p i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hon : Orthonormal ℂ v := by
    rw [← (rootCompressionSubspace p).subtypeₗᵢ.orthonormal_comp_iff]
    exact orthonormal_rootCompressionBasis hp0 hp1
  OrthonormalBasis.mk hon <| by
    intro x _
    have hx : x.1 ∈ (Submodule.span ℂ (Set.range v)).map (rootCompressionSubspace p).subtype := by
      rw [Submodule.map_span, ← Set.range_comp]; exact x.2
    rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy

/-- Ambient coercion of `rootCompressionOrthonormalBasis` into `CantorL2 p`. -/
@[simp]
theorem coe_rootCompressionOrthonormalBasis_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : Fin 2) :
    (rootCompressionOrthonormalBasis hp0 hp1 i : CantorL2 p) = rootCompressionBasis p i := by
  rw [rootCompressionOrthonormalBasis, OrthonormalBasis.coe_mk]

/-- Compression `ι^* K_∞ ι` of `cantorLimitOp p` to `rootCompressionSubspace p`. -/
noncomputable def rootCompressionOp (p : ℝ) :
    rootCompressionSubspace p →L[ℂ] rootCompressionSubspace p :=
  (rootCompressionSubspace p).subtypeL.adjoint.comp
    ((cantorLimitOp p).comp (rootCompressionSubspace p).subtypeL)

/-- Definitional formula for `rootCompressionOp`. -/
lemma rootCompressionOp_def (p : ℝ) :
    rootCompressionOp p =
      (rootCompressionSubspace p).subtypeL.adjoint.comp
        ((cantorLimitOp p).comp (rootCompressionSubspace p).subtypeL) := by rfl

/-- The matrix of `rootCompressionOp p` in `rootCompressionOrthonormalBasis hp0 hp1` equals
`(rootCompressionMatrix p).map Complex.ofReal`. -/
theorem toMatrixOrthonormal_rootCompressionOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    LinearMap.toMatrixOrthonormal (rootCompressionOrthonormalBasis hp0 hp1)
      (rootCompressionOp p).toLinearMap =
      (rootCompressionMatrix p).map Complex.ofReal := by
  ext i j
  rw [LinearMap.toMatrixOrthonormal_apply_apply, ContinuousLinearMap.coe_coe,
    rootCompressionOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, Submodule.subtypeL_apply, Submodule.subtypeL_apply,
    coe_rootCompressionOrthonormalBasis_apply, coe_rootCompressionOrthonormalBasis_apply,
    inner_rootCompressionBasis_cantorLimitOp hp0 hp1 i j, Matrix.map_apply]

/-- Closed-form top eigenvalue `λ_max(M(p))` of the `2 × 2` root compression matrix `M(p)`. -/
noncomputable def rootCompressionTopEigenvalue (p : ℝ) : ℝ :=
  (1 / 2) * (1 / (1 - cantorSqWeightParam p) + 1) +
    (1 / 2) * Real.sqrt ((1 / (1 - cantorSqWeightParam p) - 1) ^ 2 +
      4 * (2 * p - 1) ^ 2 * p * (1 - p) / (1 - cantorSqWeightParam p) ^ 2)

/-- Definitional formula for `rootCompressionTopEigenvalue`. -/
lemma rootCompressionTopEigenvalue_def (p : ℝ) :
    rootCompressionTopEigenvalue p =
      (1 / 2) * (1 / (1 - cantorSqWeightParam p) + 1) +
        (1 / 2) * Real.sqrt ((1 / (1 - cantorSqWeightParam p) - 1) ^ 2 +
          4 * (2 * p - 1) ^ 2 * p * (1 - p) / (1 - cantorSqWeightParam p) ^ 2) := by rfl

/-- Lower bound `2 ≤ 1 / (1 - q)` for `0 < p < 1`. -/
theorem two_le_one_div_one_sub_cantorSqWeightParam {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    2 ≤ 1 / (1 - cantorSqWeightParam p) := by
  have hpos : 0 < 1 - cantorSqWeightParam p := by linarith [cantorSqWeightParam_lt_one hp0 hp1]
  rw [le_div_iff₀ hpos, one_sub_cantorSqWeightParam]
  have hsq : 2 * (2 * p * (1 - p)) = 1 - 4 * (p - 1 / 2) ^ 2 := by ring
  nlinarith [sq_nonneg (p - 1 / 2)]

private lemma rootCompression_discriminant_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / (1 - cantorSqWeightParam p) - 1) ^ 2 +
      4 * (2 * p - 1) ^ 2 * p * (1 - p) / (1 - cantorSqWeightParam p) ^ 2 =
      (rootCompressionMatrix p 0 0 - 1) ^ 2 + 4 * (rootCompressionMatrix p 0 1) ^ 2 := by
  rw [rootCompressionMatrix_zero_zero, rootCompressionMatrix_zero_one]
  have hpos : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)
  have hne : 1 - cantorSqWeightParam p ≠ 0 := by linarith [cantorSqWeightParam_lt_one hp0 hp1]
  field_simp; rw [Real.sq_sqrt hpos]; ring

/-- Lower bound `1 / (1 - q) ≤ rootCompressionTopEigenvalue p` for `0 < p < 1`. -/
theorem one_div_one_sub_cantorSqWeightParam_le_rootCompressionTopEigenvalue {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    1 / (1 - cantorSqWeightParam p) ≤ rootCompressionTopEigenvalue p := by
  rw [rootCompressionTopEigenvalue_def, rootCompression_discriminant_eq hp0 hp1,
    rootCompressionMatrix_zero_zero]
  set a : ℝ := 1 / (1 - cantorSqWeightParam p)
  set b : ℝ := rootCompressionMatrix p 0 1
  have ha1 : 0 ≤ a - 1 := by linarith [two_le_one_div_one_sub_cantorSqWeightParam hp0 hp1]
  have hsqrt : a - 1 ≤ Real.sqrt ((a - 1) ^ 2 + 4 * b ^ 2) :=
    calc a - 1 = Real.sqrt ((a - 1) ^ 2) := (Real.sqrt_sq ha1).symm
      _ ≤ Real.sqrt ((a - 1) ^ 2 + 4 * b ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  linarith

/-- Lower bound `2 ≤ rootCompressionTopEigenvalue p` for `0 < p < 1`. -/
theorem two_le_rootCompressionTopEigenvalue {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    2 ≤ rootCompressionTopEigenvalue p :=
  (two_le_one_div_one_sub_cantorSqWeightParam hp0 hp1).trans
    (one_div_one_sub_cantorSqWeightParam_le_rootCompressionTopEigenvalue hp0 hp1)

private lemma rootCompression_char_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (rootCompressionTopEigenvalue p - rootCompressionMatrix p 0 0) *
      (rootCompressionTopEigenvalue p - 1) = (rootCompressionMatrix p 0 1) ^ 2 := by
  have hdisc := rootCompression_discriminant_eq hp0 hp1
  set a : ℝ := rootCompressionMatrix p 0 0
  set b : ℝ := rootCompressionMatrix p 0 1
  set Δ : ℝ := Real.sqrt ((a - 1) ^ 2 + 4 * b ^ 2)
  have hlam : rootCompressionTopEigenvalue p = (1 / 2) * (a + 1) + (1 / 2) * Δ := by
    rw [rootCompressionTopEigenvalue_def, hdisc]; rfl
  have hΔ_sq : Δ ^ 2 = (a - 1) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  rw [hlam]
  calc ((1 / 2) * (a + 1) + (1 / 2) * Δ - a) * ((1 / 2) * (a + 1) + (1 / 2) * Δ - 1)
      = (Δ ^ 2 - (a - 1) ^ 2) / 4 := by ring
    _ = b ^ 2 := by rw [hΔ_sq]; ring

private noncomputable def rootCompressionEigenvector (p : ℝ) : Fin 2 → ℝ :=
  ![rootCompressionTopEigenvalue p - 1, rootCompressionMatrix p 0 1]

private lemma rootCompressionEigenvector_ne_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    rootCompressionEigenvector p ≠ 0 := by
  intro h0
  have h00 : rootCompressionEigenvector p 0 = 0 := congrFun h0 0
  dsimp [rootCompressionEigenvector] at h00
  linarith [two_le_rootCompressionTopEigenvalue hp0 hp1]

private lemma rootCompressionMatrix_mulVec_eigenvector {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    rootCompressionMatrix p *ᵥ rootCompressionEigenvector p =
      rootCompressionTopEigenvalue p • rootCompressionEigenvector p := by
  have hchar := rootCompression_char_eq hp0 hp1
  ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      rootCompressionMatrix_zero_zero, rootCompressionMatrix_zero_one, rootCompressionEigenvector,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    rw [← rootCompressionMatrix_zero_zero p, ← rootCompressionMatrix_zero_one p]
    linarith [hchar]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
      rootCompressionMatrix_one_zero, rootCompressionMatrix_one_one, rootCompressionEigenvector,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    rw [← rootCompressionMatrix_zero_one p]; ring

/-- Characteristic determinant identity
`det (rootCompressionTopEigenvalue p • 1 - rootCompressionMatrix p) = 0` for `0 < p < 1`. -/
theorem det_rootCompressionTopEigenvalue_sub_eq_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Matrix.det (rootCompressionTopEigenvalue p • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      rootCompressionMatrix p) = 0 := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_sub,
    rootCompressionMatrix_one_one, rootCompressionMatrix_one_zero,
    ← rootCompressionMatrix_zero_one p]
  linarith [rootCompression_char_eq hp0 hp1]

/-- `rootCompressionTopEigenvalue p` is an eigenvalue of `rootCompressionMatrix p`
for `0 < p < 1`. -/
theorem hasEigenvalue_rootCompressionMatrix_topEigenvalue {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Module.End.HasEigenvalue (rootCompressionMatrix p).toLin'
      (rootCompressionTopEigenvalue p) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨?_, rootCompressionEigenvector_ne_zero hp0 hp1⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact rootCompressionMatrix_mulVec_eigenvector hp0 hp1

/-- Every real eigenvalue `μ` of `rootCompressionMatrix p` satisfies
`μ ≤ rootCompressionTopEigenvalue p` (`0 < p < 1`). -/
theorem le_rootCompressionTopEigenvalue_of_hasEigenvalue {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (rootCompressionMatrix p).toLin' μ) :
    μ ≤ rootCompressionTopEigenvalue p := by
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have hw_eq : rootCompressionMatrix p *ᵥ w = μ • w := by
    simpa [Matrix.toLin'_apply] using hw.apply_eq_smul
  have hw0 : rootCompressionMatrix p 0 0 * w 0 + rootCompressionMatrix p 0 1 * w 1 = μ * w 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hw_eq 0
  have hw1 : rootCompressionMatrix p 0 1 * w 0 + w 1 = μ * w 1 := by
    have h1 := congrFun hw_eq 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      rootCompressionMatrix_one_zero, rootCompressionMatrix_one_one, one_mul, Pi.smul_apply,
      smul_eq_mul, ← rootCompressionMatrix_zero_one p] at h1; exact h1
  have hw_norm_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    by_contra hle
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    exact hw.2 (funext fun i ↦ by fin_cases i <;> assumption)
  set lam : ℝ := rootCompressionTopEigenvalue p
  set a : ℝ := rootCompressionMatrix p 0 0
  set b : ℝ := rootCompressionMatrix p 0 1
  have hchar : (lam - a) * (lam - 1) = b ^ 2 := rootCompression_char_eq hp0 hp1
  have hlam1 : 0 < lam - 1 := by linarith [two_le_rootCompressionTopEigenvalue hp0 hp1]
  have hquad : (lam - 1) * ((lam - μ) * (w 0 ^ 2 + w 1 ^ 2)) =
      (b * w 0 - (lam - 1) * w 1) ^ 2 :=
    calc (lam - 1) * ((lam - μ) * (w 0 ^ 2 + w 1 ^ 2))
        = (lam - 1) * (lam * (w 0 ^ 2 + w 1 ^ 2) - (μ * w 0) * w 0 - (μ * w 1) * w 1) := by ring
      _ = (lam - 1) * (lam * (w 0 ^ 2 + w 1 ^ 2) - (a * w 0 + b * w 1) * w 0 -
            (b * w 0 + w 1) * w 1) := by rw [← hw0, ← hw1]
      _ = ((lam - a) * (lam - 1)) * w 0 ^ 2 - 2 * b * (lam - 1) * w 0 * w 1 +
            (lam - 1) ^ 2 * w 1 ^ 2 := by ring
      _ = (b * w 0 - (lam - 1) * w 1) ^ 2 := by rw [hchar]; ring
  have hprod : 0 ≤ (lam - μ) * (w 0 ^ 2 + w 1 ^ 2) :=
    nonneg_of_mul_nonneg_right (hquad ▸ sq_nonneg (b * w 0 - (lam - 1) * w 1)) hlam1
  linarith [nonneg_of_mul_nonneg_left hprod hw_norm_pos]

/-- `rootCompressionTopEigenvalue p` is the greatest real eigenvalue of `rootCompressionMatrix p`
for `0 < p < 1`. -/
theorem isGreatest_eigenvalues_rootCompressionMatrix {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsGreatest {μ : ℝ | Module.End.HasEigenvalue (rootCompressionMatrix p).toLin' μ}
      (rootCompressionTopEigenvalue p) :=
  ⟨hasEigenvalue_rootCompressionMatrix_topEigenvalue hp0 hp1,
    fun _ hμ ↦ le_rootCompressionTopEigenvalue_of_hasEigenvalue hp0 hp1 hμ⟩

/-- Viewed as a bounded operator on `EuclideanSpace ℂ (Fin 2)`, the top eigenvalue of
`rootCompressionMatrix p` equals `rootCompressionTopEigenvalue p` (`0 < p < 1`). -/
theorem topEigenvalue_rootCompressionMatrix {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    topEigenvalue (Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((rootCompressionMatrix p).map Complex.ofReal)) =
      rootCompressionTopEigenvalue p := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := (rootCompressionMatrix p).map Complex.ofReal
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) A
  let S : Set ℝ :=
    {μ : ℝ | Module.End.HasEigenvalue (T : Module.End ℂ (EuclideanSpace ℂ (Fin 2))) (μ : ℂ)}
  have hmem : rootCompressionTopEigenvalue p ∈ S := by
    let vC : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (fun i ↦ (rootCompressionEigenvector p i : ℂ))
    have hvC_ne : vC ≠ 0 := fun h0 ↦ rootCompressionEigenvector_ne_zero hp0 hp1
      (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun (congrArg WithLp.ofLp h0) i))
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hvC_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    change T vC = (rootCompressionTopEigenvalue p : ℂ) • vC
    dsimp only [T, vC]; rw [Matrix.toEuclideanCLM_toLp]
    apply WithLp.ofLp_injective 2; ext i
    have hreal := congrFun (rootCompressionMatrix_mulVec_eigenvector hp0 hp1) i
    simp only [WithLp.ofLp_smul, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hreal ⊢
    exact_mod_cast hreal
  have hub : ∀ μ ∈ S, μ ≤ rootCompressionTopEigenvalue p := by
    intro μ hμ; obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
    have hz_eq : A *ᵥ z.ofLp = (μ : ℂ) • z.ofLp := by
      simpa [T, Matrix.ofLp_toEuclideanCLM] using
        congrArg WithLp.ofLp (hz.apply_eq_smul : T z = (μ : ℂ) • z)
    have hne_re_im : (fun i ↦ (z.ofLp i).re) ≠ 0 ∨ (fun i ↦ (z.ofLp i).im) ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hz.2 (WithLp.ofLp_injective 2 (funext fun i ↦
        Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i)))
    have heig_part : ∀ w : Fin 2 → ℝ, w ≠ 0 →
        (w = (fun i ↦ (z.ofLp i).re) ∨ w = (fun i ↦ (z.ofLp i).im)) →
        Module.End.HasEigenvalue (rootCompressionMatrix p).toLin' μ := by
      intro w hw hchoice; refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hw⟩
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; ext i
      have hi := congrFun hz_eq i
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul] at hi ⊢
      rcases hchoice with rfl | rfl
      · simpa using congrArg Complex.re hi
      · simpa using congrArg Complex.im hi
    rcases hne_re_im with hre | him
    · exact le_rootCompressionTopEigenvalue_of_hasEigenvalue hp0 hp1
        (heig_part _ hre (Or.inl rfl))
    · exact le_rootCompressionTopEigenvalue_of_hasEigenvalue hp0 hp1
        (heig_part _ him (Or.inr rfl))
  rw [topEigenvalue_def]; exact IsGreatest.csSup_eq ⟨hmem, hub⟩

/-- Variational lower bound `rootCompressionTopEigenvalue p ≤ topEigenvalue (cantorLimitOp p)`
for `0 < p < 1`. -/
theorem rootCompressionTopEigenvalue_le_topEigenvalue_cantorLimitOp {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    rootCompressionTopEigenvalue p ≤ topEigenvalue (cantorLimitOp p) := by
  let c : Fin 2 → ℝ := rootCompressionEigenvector p
  let c0 : ℂ := (c 0 : ℂ); let c1 : ℂ := (c 1 : ℂ)
  let u : CantorL2 p := c0 • rootCompressionBasis p 0 + c1 • rootCompressionBasis p 1
  have hu_def : u = c0 • rootCompressionBasis p 0 + c1 • rootCompressionBasis p 1 := rfl
  have hon := orthonormal_rootCompressionBasis hp0 hp1
  have horth01 : ⟪rootCompressionBasis p 0, rootCompressionBasis p 1⟫_ℂ = 0 := hon.2 (by decide)
  have horth10 : ⟪rootCompressionBasis p 1, rootCompressionBasis p 0⟫_ℂ = 0 := hon.2 (by decide)
  have hnorm0 : ⟪rootCompressionBasis p 0, rootCompressionBasis p 0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hon.1 0]; simp
  have hnorm1 : ⟪rootCompressionBasis p 1, rootCompressionBasis p 1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hon.1 1]; simp
  have hu_norm_sq : ‖u‖ ^ 2 = c 0 ^ 2 + c 1 ^ 2 := by
    have hinner_u : ⟪u, u⟫_ℂ = ((c 0 ^ 2 + c 1 ^ 2 : ℝ) : ℂ) := by
      rw [hu_def, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        hnorm0, hnorm1, horth01, horth10]
      dsimp only [c0, c1]; simp only [Complex.conj_ofReal]; push_cast; ring
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner_u]; exact RCLike.ofReal_re _
  have hc0_pos : 0 < c 0 := by
    dsimp [c, rootCompressionEigenvector]; linarith [two_le_rootCompressionTopEigenvalue hp0 hp1]
  have hu_pos : 0 < ‖u‖ ^ 2 := by
    rw [hu_norm_sq]; nlinarith [sq_pos_of_pos hc0_pos, sq_nonneg (c 1)]
  have hmul := rootCompressionMatrix_mulVec_eigenvector hp0 hp1
  have hm0 : rootCompressionMatrix p 0 0 * c 0 + rootCompressionMatrix p 0 1 * c 1 =
      rootCompressionTopEigenvalue p * c 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c] using congrFun hmul 0
  have hm1 : rootCompressionMatrix p 1 0 * c 0 + rootCompressionMatrix p 1 1 * c 1 =
      rootCompressionTopEigenvalue p * c 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c] using congrFun hmul 1
  have hquad : ⟪u, cantorLimitOp p u⟫_ℂ =
      ((rootCompressionTopEigenvalue p * (c 0 ^ 2 + c 1 ^ 2) : ℝ) : ℂ) := by
    rw [hu_def, map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_rootCompressionBasis_cantorLimitOp hp0 hp1 0 0,
      inner_rootCompressionBasis_cantorLimitOp hp0 hp1 0 1,
      inner_rootCompressionBasis_cantorLimitOp hp0 hp1 1 0,
      inner_rootCompressionBasis_cantorLimitOp hp0 hp1 1 1]
    dsimp only [c0, c1]; simp only [Complex.conj_ofReal]
    have hR : c 0 * (c 0 * rootCompressionMatrix p 0 0) +
          c 0 * (c 1 * rootCompressionMatrix p 0 1) +
          (c 1 * (c 0 * rootCompressionMatrix p 1 0) +
            c 1 * (c 1 * rootCompressionMatrix p 1 1)) =
        rootCompressionTopEigenvalue p * (c 0 ^ 2 + c 1 ^ 2) := by
      linarith [congrArg (c 0 * ·) hm0, congrArg (c 1 * ·) hm1]
    exact_mod_cast hR
  have hre : RCLike.re ⟪u, cantorLimitOp p u⟫_ℂ = rootCompressionTopEigenvalue p * ‖u‖ ^ 2 := by
    rw [hquad, hu_norm_sq]; exact RCLike.ofReal_re _
  have hray := re_inner_le_topEigenvalue_mul_norm_sq
    (isCompactOperator_cantorLimitOp hp0 hp1) (isPositive_cantorLimitOp hp0 hp1) u
  rw [hre] at hray
  exact le_of_mul_le_mul_right hray hu_pos

/-- Lower bound `2 ≤ topEigenvalue (cantorLimitOp p)` for `0 < p < 1`. -/
theorem two_le_topEigenvalue_cantorLimitOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    2 ≤ topEigenvalue (cantorLimitOp p) :=
  (two_le_rootCompressionTopEigenvalue hp0 hp1).trans
    (rootCompressionTopEigenvalue_le_topEigenvalue_cantorLimitOp hp0 hp1)

/-- Strict positivity `0 < topEigenvalue (cantorLimitOp p)` for `0 < p < 1`. -/
theorem topEigenvalue_cantorLimitOp_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < topEigenvalue (cantorLimitOp p) := by
  linarith [two_le_topEigenvalue_cantorLimitOp hp0 hp1]

end RootCompression

end Papers.arxiv_2604_04257
