module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Makhdomi, Davod Khojasteh Salkuyeh,
   "A variant of the block preconditioner for indefinite complex symmetric linear systems",
   arXiv:2608.29985, https://arxiv.org/abs/2608.29985. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_29985/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Papers.arxiv_2608_29985.VBPSplitting

/-!
# Complex Euclidean Norm and Quadratic-Form Spectral Bounds

This module establishes the complex Euclidean norm identities, inverse-matrix extremal eigenvalue
identities, and unit-vector Rayleigh and singular-value enclosures for the Hermitian quadratic
forms `c = x^* T x` and `b = x^* W T⁻¹ W x` from Mehdi Makhdomi and Davod Khojasteh Salkuyeh,
*A variant of the block preconditioner for indefinite complex symmetric linear systems*
(`arXiv:2608.29985v1`, https://arxiv.org/abs/2608.29985), under standard Lean axioms.

## Main declarations

- `complexNormSq_ofLp_eq_norm_sq`, `complexQuadForm_pos_of_norm_eq_one`,
  `complexQuadForm_mul_inv_mul_nonneg`.
- `minEigenvalue_mul_norm_sq_le_complexQuadForm`, `complexQuadForm_le_maxEigenvalue_mul_norm_sq`,
  `minEigenvalue_le_complexQuadForm_of_norm_eq_one`,
  `complexQuadForm_le_maxEigenvalue_of_norm_eq_one`,
  `complexQuadForm_mem_Icc_of_norm_eq_one`.
- `posDef_minEigenvalue_pos`, `posDef_maxEigenvalue_pos`, `posDef_minEigenvalue_inv`,
  `posDef_maxEigenvalue_inv`.
- `sq_minSingularValue_div_maxEigenvalue_mul_norm_sq_le_complexQuadForm`,
  `complexQuadForm_le_sq_maxSingularValue_div_minEigenvalue_mul_norm_sq`,
  `sq_minSingularValue_div_maxEigenvalue_le_complexQuadForm_of_norm_eq_one`,
  `complexQuadForm_le_sq_maxSingularValue_div_minEigenvalue_of_norm_eq_one`,
  `complexQuadForm_mul_inv_mul_mem_Icc_of_norm_eq_one`.

## Source correspondence

Corresponds to `VBP.tex`:
- Section 2, Equation `\label{amu}` and Remark 1 (lines 329--331, 385--389):
  `complexQuadForm_pos_of_norm_eq_one`, `complexQuadForm_mul_inv_mul_nonneg`,
  `posDef_maxEigenvalue_inv`,
  `complexQuadForm_le_sq_maxSingularValue_div_minEigenvalue_of_norm_eq_one`.
- Section 3, Equation `\label{eq:bounds_cb}` (lines 429--432):
  `complexQuadForm_mem_Icc_of_norm_eq_one`, `posDef_minEigenvalue_inv`,
  `complexQuadForm_mul_inv_mul_mem_Icc_of_norm_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Matrix
export PaperLib.Matrix (maxSingularValue frobNorm)
end Matrix

namespace Papers.arxiv_2608_29985

open Matrix PaperLib.Matrix

section NormAndRayleighT
variable {I : Type*} [Fintype I]

/-- The squared complex coordinate norm `complexNormSq x.ofLp` equals `‖x‖ ^ 2` on
`EuclideanSpace ℂ I`. -/
theorem complexNormSq_ofLp_eq_norm_sq (x : EuclideanSpace ℂ I) :
    complexNormSq x.ofLp = ‖x‖ ^ 2 := by
  rw [complexNormSq_def, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.normSq_eq_norm_sq (x.ofLp i)

private lemma norm_sq_re_im_add (x : EuclideanSpace ℂ I) :
    ‖(WithLp.toLp 2 fun i ↦ (x.ofLp i).re : EuclideanSpace ℝ I)‖ ^ 2 +
      ‖(WithLp.toLp 2 fun i ↦ (x.ofLp i).im : EuclideanSpace ℝ I)‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← complexNormSq_ofLp_eq_norm_sq, complexNormSq_eq_re_im_sum,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- Strict positivity `0 < complexQuadForm T x.ofLp` when `T` is symmetric positive definite and
`‖x‖ = 1`. -/
theorem complexQuadForm_pos_of_norm_eq_one {T : Matrix I I ℝ} (hT : T.PosDef)
    {x : EuclideanSpace ℂ I} (hx : ‖x‖ = 1) :
    0 < complexQuadForm T x.ofLp := by
  refine hT.complexQuadForm_pos fun h0 ↦ ?_
  have hx0 : x = 0 := WithLp.ofLp_injective 2 h0
  simp [hx0] at hx

/-- Rayleigh lower bound `hT.minEigenvalue * ‖x‖ ^ 2 ≤ complexQuadForm T x.ofLp` for any real
symmetric matrix `T` and `x : EuclideanSpace ℂ I`. -/
theorem minEigenvalue_mul_norm_sq_le_complexQuadForm {T : Matrix I I ℝ}
    (hT : T.IsSymm) (x : EuclideanSpace ℂ I) :
    hT.minEigenvalue * ‖x‖ ^ 2 ≤ complexQuadForm T x.ofLp := by
  rw [← complexNormSq_ofLp_eq_norm_sq]
  exact hT.minEigenvalue_mul_complexNormSq_le_complexQuadForm x.ofLp

/-- Rayleigh upper bound `complexQuadForm T x.ofLp ≤ hT.maxEigenvalue * ‖x‖ ^ 2` for any real
symmetric matrix `T` and `x : EuclideanSpace ℂ I`. -/
theorem complexQuadForm_le_maxEigenvalue_mul_norm_sq {T : Matrix I I ℝ}
    (hT : T.IsSymm) (x : EuclideanSpace ℂ I) :
    complexQuadForm T x.ofLp ≤ hT.maxEigenvalue * ‖x‖ ^ 2 := by
  rw [← complexNormSq_ofLp_eq_norm_sq]
  exact hT.complexQuadForm_le_maxEigenvalue_mul_complexNormSq x.ofLp

/-- Unit-vector Rayleigh lower bound `hT.minEigenvalue ≤ complexQuadForm T x.ofLp` when
`‖x‖ = 1`. -/
theorem minEigenvalue_le_complexQuadForm_of_norm_eq_one {T : Matrix I I ℝ}
    (hT : T.IsSymm) {x : EuclideanSpace ℂ I} (hx : ‖x‖ = 1) :
    hT.minEigenvalue ≤ complexQuadForm T x.ofLp := by
  simpa [hx] using minEigenvalue_mul_norm_sq_le_complexQuadForm hT x

/-- Unit-vector Rayleigh upper bound `complexQuadForm T x.ofLp ≤ hT.maxEigenvalue` when
`‖x‖ = 1`. -/
theorem complexQuadForm_le_maxEigenvalue_of_norm_eq_one {T : Matrix I I ℝ}
    (hT : T.IsSymm) {x : EuclideanSpace ℂ I} (hx : ‖x‖ = 1) :
    complexQuadForm T x.ofLp ≤ hT.maxEigenvalue := by
  simpa [hx] using complexQuadForm_le_maxEigenvalue_mul_norm_sq hT x

/-- Unit-vector two-sided Rayleigh enclosure `complexQuadForm T x.ofLp ∈
Set.Icc hT.minEigenvalue hT.maxEigenvalue` when `‖x‖ = 1`. -/
theorem complexQuadForm_mem_Icc_of_norm_eq_one {T : Matrix I I ℝ}
    (hT : T.IsSymm) {x : EuclideanSpace ℂ I} (hx : ‖x‖ = 1) :
    complexQuadForm T x.ofLp ∈ Set.Icc hT.minEigenvalue hT.maxEigenvalue :=
  ⟨minEigenvalue_le_complexQuadForm_of_norm_eq_one hT hx,
    complexQuadForm_le_maxEigenvalue_of_norm_eq_one hT hx⟩

end NormAndRayleighT

section PosDefEigenvaluesNonempty
variable {I : Type*} [Fintype I] [Nonempty I]

/-- For symmetric positive definite `T` on a nonempty finite index type,
`0 < hT.isHermitian.isSymm.minEigenvalue`. -/
theorem posDef_minEigenvalue_pos {T : Matrix I I ℝ} (hT : T.PosDef) :
    0 < hT.isHermitian.isSymm.minEigenvalue :=
  hT.isSymm_minEigenvalue_pos

/-- For symmetric positive definite `T` on a nonempty finite index type,
`0 < hT.isHermitian.isSymm.maxEigenvalue`. -/
theorem posDef_maxEigenvalue_pos {T : Matrix I I ℝ} (hT : T.PosDef) :
    0 < hT.isHermitian.isSymm.maxEigenvalue :=
  hT.maxEigenvalue_pos

end PosDefEigenvaluesNonempty

section SchurNonneg
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Nonnegativity `0 ≤ complexQuadForm (W * T⁻¹ * W) x` for symmetric `W`, symmetric positive
definite `T`, and any complex vector `x : I → ℂ`. -/
theorem complexQuadForm_mul_inv_mul_nonneg {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef)
    (x : I → ℂ) :
    0 ≤ complexQuadForm (W * T⁻¹ * W) x :=
  (posSemidef_mul_inv_mul_of_isSymm hW hT).complexQuadForm_nonneg x

private lemma inv_mulVec_eq_inv_smul_of_mulVec_eq_smul {A : Matrix I I ℝ} (hA : IsUnit A)
    {μ : ℝ} (hμ : μ ≠ 0) {v : I → ℝ} (heig : A *ᵥ v = μ • v) :
    A⁻¹ *ᵥ v = μ⁻¹ • v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hmul := congr_arg (A⁻¹ *ᵥ ·) heig
  rw [mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec, mulVec_smul] at hmul
  have hsmul := congr_arg (μ⁻¹ • ·) hmul
  rw [smul_smul, inv_mul_cancel₀ hμ, one_smul] at hsmul
  exact hsmul.symm

end SchurNonneg

section InverseAndSchurBounds
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- For symmetric positive definite `T` on a nonempty finite index type, the smallest eigenvalue
of `T⁻¹` equals `(λ_max(T))⁻¹`. -/
theorem posDef_minEigenvalue_inv {T : Matrix I I ℝ} (hT : T.PosDef) :
    (hT.inv.isHermitian.isSymm).minEigenvalue = (hT.isHermitian.isSymm.maxEigenvalue)⁻¹ := by
  set hTs : T.IsSymm := hT.isHermitian.isSymm
  set hTinv_s : T⁻¹.IsSymm := hT.inv.isHermitian.isSymm
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hTs.exists_unit_eigenvector_maxEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have heig_inv : T⁻¹ *ᵥ v = (hTs.maxEigenvalue)⁻¹ • v :=
      inv_mulVec_eq_inv_smul_of_mulVec_eq_smul hT.isUnit hT.maxEigenvalue_pos.ne' heig
    exact (hTinv_s.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig_inv).1
  · obtain ⟨w, hw1, heig⟩ := hTinv_s.exists_unit_eigenvector_minEigenvalue
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    have heig_T : T *ᵥ w = (hTinv_s.minEigenvalue)⁻¹ • w := by
      have hinv2 := inv_mulVec_eq_inv_smul_of_mulVec_eq_smul hT.inv.isUnit
        hT.inv.isSymm_minEigenvalue_pos.ne' heig
      rwa [nonsing_inv_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT.isUnit)] at hinv2
    have hle : (hTinv_s.minEigenvalue)⁻¹ ≤ hTs.maxEigenvalue :=
      (hTs.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne heig_T).2
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hT.inv.isSymm_minEigenvalue_pos) hle

/-- For symmetric positive definite `T` on a nonempty finite index type, the largest eigenvalue
of `T⁻¹` equals `(λ_min(T))⁻¹`. -/
theorem posDef_maxEigenvalue_inv {T : Matrix I I ℝ} (hT : T.PosDef) :
    (hT.inv.isHermitian.isSymm).maxEigenvalue = (hT.isHermitian.isSymm.minEigenvalue)⁻¹ := by
  set hTs : T.IsSymm := hT.isHermitian.isSymm
  set hTinv_s : T⁻¹.IsSymm := hT.inv.isHermitian.isSymm
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw1, heig⟩ := hTinv_s.exists_unit_eigenvector_maxEigenvalue
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    have heig_T : T *ᵥ w = (hTinv_s.maxEigenvalue)⁻¹ • w := by
      have hinv2 := inv_mulVec_eq_inv_smul_of_mulVec_eq_smul hT.inv.isUnit
        hT.inv.maxEigenvalue_pos.ne' heig
      rwa [nonsing_inv_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT.isUnit)] at hinv2
    have hge : hTs.minEigenvalue ≤ (hTinv_s.maxEigenvalue)⁻¹ :=
      (hTs.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne heig_T).1
    simpa only [inv_inv] using inv_anti₀ hT.isSymm_minEigenvalue_pos hge
  · obtain ⟨v, hv1, heig⟩ := hTs.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have heig_inv : T⁻¹ *ᵥ v = (hTs.minEigenvalue)⁻¹ • v :=
      inv_mulVec_eq_inv_smul_of_mulVec_eq_smul hT.isUnit hT.isSymm_minEigenvalue_pos.ne' heig
    exact (hTinv_s.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig_inv).2

private lemma real_quadForm_mul_inv_mul_bounds {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) (u : EuclideanSpace ℝ I) :
    (W.minSingularValue ^ 2 / hT.isHermitian.isSymm.maxEigenvalue) * ‖u‖ ^ 2 ≤
        u.ofLp ⬝ᵥ ((W * T⁻¹ * W) *ᵥ u.ofLp) ∧
      u.ofLp ⬝ᵥ ((W * T⁻¹ * W) *ᵥ u.ofLp) ≤
        (W.maxSingularValue ^ 2 / hT.isHermitian.isSymm.minEigenvalue) * ‖u‖ ^ 2 := by
  set hTs : T.IsSymm := hT.isHermitian.isSymm
  set hTinv_s : T⁻¹.IsSymm := hT.inv.isHermitian.isSymm
  have hquad : u.ofLp ⬝ᵥ ((W * T⁻¹ * W) *ᵥ u.ofLp) =
      (W *ᵥ u.ofLp) ⬝ᵥ (T⁻¹ *ᵥ (W *ᵥ u.ofLp)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hW.dotProduct_mulVec_comm,
      dotProduct_comm]
  have hWu_norm : (W *ᵥ u.ofLp) ⬝ᵥ (W *ᵥ u.ofLp) = ‖W.toEuclideanLin u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq, Matrix.toLpLin_apply]
  have hWu_lo : W.minSingularValue ^ 2 * ‖u‖ ^ 2 ≤ (W *ᵥ u.ofLp) ⬝ᵥ (W *ᵥ u.ofLp) := by
    rw [hWu_norm]
    exact W.sq_minSingularValue_mul_norm_sq_le u
  have hWu_hi : (W *ᵥ u.ofLp) ⬝ᵥ (W *ᵥ u.ofLp) ≤ W.maxSingularValue ^ 2 * ‖u‖ ^ 2 := by
    rw [hWu_norm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_maxSingularValue W u) 2
  rw [hquad]
  refine ⟨?_, ?_⟩
  · calc
      (W.minSingularValue ^ 2 / hTs.maxEigenvalue) * ‖u‖ ^ 2
          = (hTs.maxEigenvalue)⁻¹ * (W.minSingularValue ^ 2 * ‖u‖ ^ 2) := by ring
      _ ≤ (hTs.maxEigenvalue)⁻¹ * ((W *ᵥ u.ofLp) ⬝ᵥ (W *ᵥ u.ofLp)) :=
          mul_le_mul_of_nonneg_left hWu_lo (inv_nonneg.mpr hT.maxEigenvalue_pos.le)
      _ = hTinv_s.minEigenvalue * ((W *ᵥ u.ofLp) ⬝ᵥ (W *ᵥ u.ofLp)) := by
          rw [posDef_minEigenvalue_inv hT]
      _ ≤ (W *ᵥ u.ofLp) ⬝ᵥ (T⁻¹ *ᵥ (W *ᵥ u.ofLp)) :=
          hTinv_s.minEigenvalue_mul_dotProduct_le (W *ᵥ u.ofLp)
  · calc
      (W *ᵥ u.ofLp) ⬝ᵥ (T⁻¹ *ᵥ (W *ᵥ u.ofLp))
          ≤ hTinv_s.maxEigenvalue * ((W *ᵥ u.ofLp) ⬝ᵥ (W *ᵥ u.ofLp)) :=
          hTinv_s.dotProduct_mulVec_le_maxEigenvalue_mul (W *ᵥ u.ofLp)
      _ = (hTs.minEigenvalue)⁻¹ * ((W *ᵥ u.ofLp) ⬝ᵥ (W *ᵥ u.ofLp)) := by
          rw [posDef_maxEigenvalue_inv hT]
      _ ≤ (hTs.minEigenvalue)⁻¹ * (W.maxSingularValue ^ 2 * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hWu_hi (inv_nonneg.mpr hT.isSymm_minEigenvalue_pos.le)
      _ = (W.maxSingularValue ^ 2 / hTs.minEigenvalue) * ‖u‖ ^ 2 := by ring

/-- Lower bound `(σ_min(W)² / λ_max(T)) * ‖x‖² ≤ complexQuadForm (W * T⁻¹ * W) x.ofLp` for
symmetric `W`, symmetric positive definite `T`, and any `x : EuclideanSpace ℂ I`. -/
theorem sq_minSingularValue_div_maxEigenvalue_mul_norm_sq_le_complexQuadForm
    {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef) (x : EuclideanSpace ℂ I) :
    (W.minSingularValue ^ 2 / hT.isHermitian.isSymm.maxEigenvalue) * ‖x‖ ^ 2 ≤
      complexQuadForm (W * T⁻¹ * W) x.ofLp := by
  let u : EuclideanSpace ℝ I := WithLp.toLp 2 fun i ↦ (x.ofLp i).re
  let v : EuclideanSpace ℝ I := WithLp.toLp 2 fun i ↦ (x.ofLp i).im
  rw [(isSymm_mul_inv_mul_of_isSymm hW hT).complexQuadForm_eq_re_im_sum x.ofLp,
    ← norm_sq_re_im_add x, mul_add]
  exact add_le_add (real_quadForm_mul_inv_mul_bounds hW hT u).1
    (real_quadForm_mul_inv_mul_bounds hW hT v).1

/-- Upper bound `complexQuadForm (W * T⁻¹ * W) x.ofLp ≤ (σ_max(W)² / λ_min(T)) * ‖x‖²` for
symmetric `W`, symmetric positive definite `T`, and any `x : EuclideanSpace ℂ I`. -/
theorem complexQuadForm_le_sq_maxSingularValue_div_minEigenvalue_mul_norm_sq
    {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef) (x : EuclideanSpace ℂ I) :
    complexQuadForm (W * T⁻¹ * W) x.ofLp ≤
      (W.maxSingularValue ^ 2 / hT.isHermitian.isSymm.minEigenvalue) * ‖x‖ ^ 2 := by
  let u : EuclideanSpace ℝ I := WithLp.toLp 2 fun i ↦ (x.ofLp i).re
  let v : EuclideanSpace ℝ I := WithLp.toLp 2 fun i ↦ (x.ofLp i).im
  rw [(isSymm_mul_inv_mul_of_isSymm hW hT).complexQuadForm_eq_re_im_sum x.ofLp,
    ← norm_sq_re_im_add x, mul_add]
  exact add_le_add (real_quadForm_mul_inv_mul_bounds hW hT u).2
    (real_quadForm_mul_inv_mul_bounds hW hT v).2

/-- Unit-vector lower bound `σ_min(W)² / λ_max(T) ≤ complexQuadForm (W * T⁻¹ * W) x.ofLp` when
`‖x‖ = 1`. -/
theorem sq_minSingularValue_div_maxEigenvalue_le_complexQuadForm_of_norm_eq_one
    {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef)
    {x : EuclideanSpace ℂ I} (hx : ‖x‖ = 1) :
    W.minSingularValue ^ 2 / hT.isHermitian.isSymm.maxEigenvalue ≤
      complexQuadForm (W * T⁻¹ * W) x.ofLp := by
  simpa [hx] using sq_minSingularValue_div_maxEigenvalue_mul_norm_sq_le_complexQuadForm hW hT x

/-- Unit-vector upper bound `complexQuadForm (W * T⁻¹ * W) x.ofLp ≤ σ_max(W)² / λ_min(T)` when
`‖x‖ = 1`. -/
theorem complexQuadForm_le_sq_maxSingularValue_div_minEigenvalue_of_norm_eq_one
    {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef)
    {x : EuclideanSpace ℂ I} (hx : ‖x‖ = 1) :
    complexQuadForm (W * T⁻¹ * W) x.ofLp ≤
      W.maxSingularValue ^ 2 / hT.isHermitian.isSymm.minEigenvalue := by
  simpa [hx] using complexQuadForm_le_sq_maxSingularValue_div_minEigenvalue_mul_norm_sq hW hT x

/-- Unit-vector two-sided singular-value and eigenvalue enclosure for
`complexQuadForm (W * T⁻¹ * W) x.ofLp` when `‖x‖ = 1`. -/
theorem complexQuadForm_mul_inv_mul_mem_Icc_of_norm_eq_one
    {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef)
    {x : EuclideanSpace ℂ I} (hx : ‖x‖ = 1) :
    complexQuadForm (W * T⁻¹ * W) x.ofLp ∈
      Set.Icc (W.minSingularValue ^ 2 / hT.isHermitian.isSymm.maxEigenvalue)
        (W.maxSingularValue ^ 2 / hT.isHermitian.isSymm.minEigenvalue) :=
  ⟨sq_minSingularValue_div_maxEigenvalue_le_complexQuadForm_of_norm_eq_one hW hT hx,
    complexQuadForm_le_sq_maxSingularValue_div_minEigenvalue_of_norm_eq_one hW hT hx⟩

end InverseAndSchurBounds

end Papers.arxiv_2608_29985
