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

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

/-!
# Complex Symmetric Systems, Real Block Reformulation, and Comparison Preconditioners

This module formalizes symmetric indefinite real matrices, the equivalence between the complex
symmetric linear system `(W + i T)(u + i v) = f + i g` and its real `2 × 2` block reformulation,
Schur-complement nonsingularity, and the HSS, BS, VHSS, and MBP comparison block preconditioners
from Section 1 of Mehdi Makhdomi and Davod Khojasteh Salkuyeh, *A variant of the block
preconditioner for indefinite complex symmetric linear systems* (`arXiv:2608.29985v1`,
https://arxiv.org/abs/2608.29985), under standard Lean axioms.

## Main declarations

- **Symmetric indefinite matrices**: `IsSymmIndefinite`, `isSymmIndefinite_def`,
  `isSymmIndefinite_iff`, `IsSymmIndefinite.isSymm`, `IsSymmIndefinite.not_posSemidef`,
  `IsSymmIndefinite.not_negSemidef`, `IsSymmIndefinite.ne_zero`, `IsSymmIndefinite.nonempty`,
  `isSymmIndefinite_iff_minEigenvalue_lt_zero_and_pos_maxEigenvalue`,
  `isSymmIndefinite_diagonal_iff`, `isSymmIndefinite_diagonal_one_neg_one`.
- **Complex symmetric system and real `2 × 2` block reformulation**:
  `cslComplexMatrix`, `cslComplexMatrix_def`, `cslComplexMatrix_apply`, `isSymm_cslComplexMatrix`,
  `cslBlockMatrix`, `cslBlockMatrix_def`, `cslBlockMatrix_mulVec_sumElim`,
  `cslComplexMatrix_mulVec_eq_iff_cslBlockMatrix`, `isSymm_mul_inv_mul_of_isSymm`,
  `posSemidef_mul_inv_mul_of_isSymm`, `posDef_add_mul_inv_mul_of_isSymm`,
  `det_cslBlockMatrix_of_isUnit`, `det_cslBlockMatrix`, `isUnit_cslBlockMatrix`,
  `isUnit_cslComplexMatrix`.
- **Comparison block preconditioners**:
  `hssPrecond`, `hssPrecond_eq_mul`, `bsPrecond`, `bsPrecond_eq_mul`, `vhssPrecond`,
  `vhssPrecond_eq_mul`, `mbpPrecond`, `mbpPrecond_eq_mul`,
  `hss_raw_factor_ne_hssPrecond_fin_two`, `vhss_raw_factor_ne_vhssPrecond_fin_two`.

## Source correspondence

Corresponds to `VBP.tex`, Section 1:
- Standing indefiniteness assumption (line 123): `IsSymmIndefinite`,
  `isSymmIndefinite_iff_minEigenvalue_lt_zero_and_pos_maxEigenvalue`.
- Equations (1)--(2): `cslComplexMatrix`, `cslBlockMatrix`,
  `cslComplexMatrix_mulVec_eq_iff_cslBlockMatrix`, `isUnit_cslBlockMatrix`,
  `isUnit_cslComplexMatrix`.
- Equations (3)--(6):
  `hssPrecond`, `bsPrecond`, `vhssPrecond`, `mbpPrecond`, and their product factorizations.

## Formalization Notes

- In Section 1, the intermediate two-factor displays in Equations (3) and (5) write `\alpha I -
  W` in the `(1, 1)` block of
  the right factor; replacing that `(1, 1)` block by `\alpha I` yields the expanded `2 × 2` block
  matrices stated on the right-hand sides (`hssPrecond_eq_mul`, `vhssPrecond_eq_mul`,
  `hss_raw_factor_ne_hssPrecond_fin_two`, `vhss_raw_factor_ne_vhssPrecond_fin_two`).
-/

public section

namespace Papers.arxiv_2608_29985

open Matrix

/-! ### 1. Symmetric indefinite real matrices -/

section SymmIndefinite

section Fintype
variable {I : Type*} [Fintype I]

/-- A real square matrix `W` is symmetric indefinite if `W` is symmetric and its real quadratic
form `x ⬝ᵥ (W *ᵥ x)` takes both strictly positive and strictly negative values. -/
def IsSymmIndefinite (W : Matrix I I ℝ) : Prop :=
  W.IsSymm ∧ (∃ x : I → ℝ, 0 < x ⬝ᵥ (W *ᵥ x)) ∧ (∃ y : I → ℝ, y ⬝ᵥ (W *ᵥ y) < 0)

/-- Definitional expansion of `IsSymmIndefinite`. -/
theorem isSymmIndefinite_def (W : Matrix I I ℝ) :
    IsSymmIndefinite W ↔
      W.IsSymm ∧ (∃ x : I → ℝ, 0 < x ⬝ᵥ (W *ᵥ x)) ∧ (∃ y : I → ℝ, y ⬝ᵥ (W *ᵥ y) < 0) := by rfl

@[simp, grind =]
theorem isSymmIndefinite_iff {W : Matrix I I ℝ} :
    IsSymmIndefinite W ↔
      W.IsSymm ∧ (∃ x : I → ℝ, 0 < x ⬝ᵥ (W *ᵥ x)) ∧ (∃ y : I → ℝ, y ⬝ᵥ (W *ᵥ y) < 0) := by rfl

/-- Every symmetric indefinite matrix is symmetric. -/
theorem IsSymmIndefinite.isSymm {W : Matrix I I ℝ} (hW : IsSymmIndefinite W) : W.IsSymm :=
  hW.1

/-- A symmetric indefinite matrix is not positive semidefinite. -/
theorem IsSymmIndefinite.not_posSemidef {W : Matrix I I ℝ} (hW : IsSymmIndefinite W) :
    ¬ W.PosSemidef := by
  intro hpsd
  obtain ⟨y, hy⟩ := hW.2.2
  have hnn : 0 ≤ y ⬝ᵥ (W *ᵥ y) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg y
  exact not_lt_of_ge hnn hy

/-- A symmetric indefinite matrix is not negative semidefinite (`¬ (-W).PosSemidef`). -/
theorem IsSymmIndefinite.not_negSemidef {W : Matrix I I ℝ} (hW : IsSymmIndefinite W) :
    ¬ (-W).PosSemidef := by
  intro hnsd
  obtain ⟨x, hx⟩ := hW.2.1
  have hnn : 0 ≤ x ⬝ᵥ ((-W) *ᵥ x) := by
    simpa only [star_trivial] using hnsd.dotProduct_mulVec_nonneg x
  rw [neg_mulVec, dotProduct_neg, neg_nonneg] at hnn
  exact not_lt_of_ge hnn hx

/-- Every symmetric indefinite matrix is nonzero. -/
theorem IsSymmIndefinite.ne_zero {W : Matrix I I ℝ} (hW : IsSymmIndefinite W) : W ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := hW.2.1
  rw [h0, zero_mulVec, dotProduct_zero] at hx
  exact lt_irrefl 0 hx

/-- The index type of any symmetric indefinite matrix is nonempty. -/
theorem IsSymmIndefinite.nonempty {W : Matrix I I ℝ} (hW : IsSymmIndefinite W) : Nonempty I := by
  by_contra hEmpty
  have : IsEmpty I := not_nonempty_iff.mp hEmpty
  obtain ⟨x, hx⟩ := hW.2.1
  simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, lt_self_iff_false] at hx

/-- Spectral characterization of symmetric indefiniteness: on a nonempty finite index type, a real
symmetric matrix `W` is symmetric indefinite if and only if `hW.minEigenvalue < 0` and
`0 < hW.maxEigenvalue`. -/
theorem isSymmIndefinite_iff_minEigenvalue_lt_zero_and_pos_maxEigenvalue [Nonempty I]
    {W : Matrix I I ℝ} (hW : W.IsSymm) :
    IsSymmIndefinite W ↔ hW.minEigenvalue < 0 ∧ 0 < hW.maxEigenvalue := by
  rw [isSymmIndefinite_iff]
  refine ⟨fun ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨?_, ?_⟩, fun ⟨hmin, hmax⟩ ↦ ⟨hW, ?_, ?_⟩⟩
  · have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
    have hy_pos : 0 < y ⬝ᵥ y := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := y)).mpr hy_ne
    have hlo := hW.minEigenvalue_mul_dotProduct_le y
    exact ((mul_neg_iff.mp (hlo.trans_lt hy)).resolve_left fun ⟨_, hnp⟩ ↦ hy_pos.not_gt hnp).1
  · have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
    have hx_pos : 0 < x ⬝ᵥ x := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := x)).mpr hx_ne
    have hhi := hW.dotProduct_mulVec_le_maxEigenvalue_mul x
    exact pos_of_mul_pos_left (hx.trans_le hhi) hx_pos.le
  · obtain ⟨u, hu1, heig⟩ := hW.exists_unit_eigenvector_maxEigenvalue
    exact ⟨u, by rw [heig, dotProduct_smul, smul_eq_mul, hu1, mul_one]; exact hmax⟩
  · obtain ⟨v, hv1, heig⟩ := hW.exists_unit_eigenvector_minEigenvalue
    exact ⟨v, by rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]; exact hmin⟩

end Fintype

section Diagonal
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A real diagonal matrix `diagonal d` is symmetric indefinite if and only if `d` has at least one
strictly positive entry and at least one strictly negative entry. -/
theorem isSymmIndefinite_diagonal_iff {d : I → ℝ} :
    IsSymmIndefinite (diagonal d) ↔ (∃ i : I, 0 < d i) ∧ (∃ j : I, d j < 0) := by
  have hquad : ∀ x : I → ℝ, x ⬝ᵥ (diagonal d *ᵥ x) = ∑ i : I, d i * x i ^ 2 := fun x ↦ by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_diagonal]
    ring
  rw [isSymmIndefinite_iff]
  refine ⟨fun ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨?_, ?_⟩,
    fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨isSymm_diagonal d, ?_, ?_⟩⟩
  · rw [hquad x] at hx
    by_contra! hle
    have hnp : ∑ i : I, d i * x i ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hle i) (sq_nonneg _)
    exact not_lt_of_ge hnp hx
  · rw [hquad y] at hy
    by_contra! hge
    have hnn : 0 ≤ ∑ i : I, d i * y i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hge i) (sq_nonneg _)
    exact not_lt_of_ge hnn hy
  · refine ⟨Pi.single i 1, ?_⟩
    rw [hquad, Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
  · refine ⟨Pi.single j 1, ?_⟩
    rw [hquad, Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem

/-- Concrete `2 × 2` witness: `diagonal ![1, -1]` is symmetric indefinite. -/
theorem isSymmIndefinite_diagonal_one_neg_one : IsSymmIndefinite (diagonal ![1, (-1 : ℝ)]) :=
  isSymmIndefinite_diagonal_iff.mpr ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩

end Diagonal

end SymmIndefinite

/-! ### 2. Complex symmetric system and real `2 × 2` block reformulation -/

section CSLSystem

section Basic
variable {I : Type*}

/-- The complex coefficient matrix `W + i T` associated with real matrices `W, T : Matrix I I ℝ`. -/
def cslComplexMatrix (W T : Matrix I I ℝ) : Matrix I I ℂ :=
  W.map Complex.ofReal + Complex.I • T.map Complex.ofReal

/-- Definitional expansion of `cslComplexMatrix`. -/
theorem cslComplexMatrix_def (W T : Matrix I I ℝ) :
    cslComplexMatrix W T = W.map Complex.ofReal + Complex.I • T.map Complex.ofReal := by rfl

@[simp, grind =]
theorem cslComplexMatrix_apply (W T : Matrix I I ℝ) (i j : I) :
    cslComplexMatrix W T i j = (W i j : ℂ) + Complex.I * (T i j : ℂ) := by
  simp [cslComplexMatrix_def]

/-- If `W` and `T` are real symmetric matrices, then `cslComplexMatrix W T` is complex symmetric
(`(W + i T)ᵀ = W + i T`). -/
theorem isSymm_cslComplexMatrix {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm) :
    (cslComplexMatrix W T).IsSymm :=
  IsSymm.ext fun i j ↦ by simp [hW.apply i j, hT.apply i j]

/-- The real `2 × 2` block matrix `[[T, -W], [W, T]]` corresponding to the complex system
`(W + i T)(u + i v) = f + i g` in the block unknowns `(u; -v)` and right-hand side `(g; f)`. -/
def cslBlockMatrix (W T : Matrix I I ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  fromBlocks T (-W) W T

/-- Definitional expansion of `cslBlockMatrix`. -/
theorem cslBlockMatrix_def (W T : Matrix I I ℝ) :
    cslBlockMatrix W T = fromBlocks T (-W) W T := by rfl

end Basic

section Reformulation
variable {I : Type*} [Fintype I]

@[simp, grind =]
theorem cslBlockMatrix_mulVec_sumElim (W T : Matrix I I ℝ) (x y : I → ℝ) :
    cslBlockMatrix W T *ᵥ Sum.elim x y = Sum.elim (T *ᵥ x - W *ᵥ y) (W *ᵥ x + T *ᵥ y) := by
  rw [cslBlockMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec,
    sub_eq_add_neg]

private lemma cslComplexMatrix_mulVec_apply (W T : Matrix I I ℝ) (u v : I → ℝ) (i : I) :
    (cslComplexMatrix W T *ᵥ fun j ↦ (u j : ℂ) + Complex.I * (v j : ℂ)) i =
      (((W *ᵥ u) i - (T *ᵥ v) i : ℝ) : ℂ) +
        Complex.I * (((T *ᵥ u) i + (W *ᵥ v) i : ℝ) : ℂ) := by
  simp only [mulVec, dotProduct, cslComplexMatrix_apply, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination ((T i j : ℂ) * (v j : ℂ)) * Complex.I_mul_I

/-- Exact equivalence between the complex linear system `(W + i T)(u + i v) = f + i g` and the
real `2 × 2` block linear system `[[T, -W], [W, T]] *ᵥ [u; -v] = [g; f]`. -/
theorem cslComplexMatrix_mulVec_eq_iff_cslBlockMatrix (W T : Matrix I I ℝ) (u v f g : I → ℝ) :
    (cslComplexMatrix W T *ᵥ fun i ↦ (u i : ℂ) + Complex.I * (v i : ℂ)) =
        (fun i ↦ (f i : ℂ) + Complex.I * (g i : ℂ)) ↔
      cslBlockMatrix W T *ᵥ Sum.elim u (-v) = Sum.elim g f := by
  simp only [cslBlockMatrix_mulVec_sumElim, mulVec_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  constructor
  · intro h
    ext (i | i)
    · have hi := congr_arg Complex.im (congr_fun h i)
      rw [cslComplexMatrix_mulVec_apply] at hi
      simpa using hi
    · have hr := congr_arg Complex.re (congr_fun h i)
      rw [cslComplexMatrix_mulVec_apply] at hr
      simpa using hr
  · intro h
    funext i
    rw [cslComplexMatrix_mulVec_apply]
    have hg : (T *ᵥ u + W *ᵥ v) i = g i := congr_fun h (Sum.inl i)
    have hf : (W *ᵥ u - T *ᵥ v) i = f i := congr_fun h (Sum.inr i)
    simp only [Pi.add_apply, Pi.sub_apply] at hg hf
    rw [hf, hg]

end Reformulation

section SchurAndNonsingularity
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For symmetric `W` and symmetric positive definite `T`, the matrix `W * T⁻¹ * W` is symmetric. -/
theorem isSymm_mul_inv_mul_of_isSymm {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef) :
    (W * T⁻¹ * W).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_nonsing_inv, hW.eq,
    hT.isHermitian.isSymm.eq, Matrix.mul_assoc]

/-- For symmetric `W` and symmetric positive definite `T`, the matrix `W * T⁻¹ * W` is positive
semidefinite. -/
theorem posSemidef_mul_inv_mul_of_isSymm {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef) :
    (W * T⁻¹ * W).PosSemidef := by
  have hpsd : (Wᴴ * T⁻¹ * W).PosSemidef := hT.inv.posSemidef.conjTranspose_mul_mul_same W
  rwa [conjTranspose_eq_transpose_of_trivial, hW.eq] at hpsd

/-- For symmetric `W` and symmetric positive definite `T`, the Schur complement
`T + W * T⁻¹ * W` is symmetric positive definite. -/
theorem posDef_add_mul_inv_mul_of_isSymm {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef) :
    (T + W * T⁻¹ * W).PosDef :=
  hT.add_posSemidef (posSemidef_mul_inv_mul_of_isSymm hW hT)

/-- Schur determinant formula for `cslBlockMatrix W T` whenever `T` is invertible:
`(cslBlockMatrix W T).det = T.det * (T + W * T⁻¹ * W).det`. -/
theorem det_cslBlockMatrix_of_isUnit {W T : Matrix I I ℝ} (hT : IsUnit T) :
    (cslBlockMatrix W T).det = T.det * (T + W * T⁻¹ * W).det := by
  let _ : Invertible T := hT.invertible
  rw [cslBlockMatrix_def, det_fromBlocks₁₁, invOf_eq_nonsing_inv, Matrix.mul_neg, sub_neg_eq_add]

/-- Schur determinant formula for `cslBlockMatrix W T` when `T` is symmetric positive definite. -/
theorem det_cslBlockMatrix {W T : Matrix I I ℝ} (hT : T.PosDef) :
    (cslBlockMatrix W T).det = T.det * (T + W * T⁻¹ * W).det :=
  det_cslBlockMatrix_of_isUnit hT.isUnit

/-- When `W` is symmetric and `T` is symmetric positive definite, the `2 × 2` real block system
matrix `cslBlockMatrix W T` is nonsingular (`IsUnit`). -/
theorem isUnit_cslBlockMatrix {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef) :
    IsUnit (cslBlockMatrix W T) := by
  rw [isUnit_iff_isUnit_det, det_cslBlockMatrix hT]
  exact (T.isUnit_iff_isUnit_det.mp hT.isUnit).mul
    ((T + W * T⁻¹ * W).isUnit_iff_isUnit_det.mp (posDef_add_mul_inv_mul_of_isSymm hW hT).isUnit)

/-- When `W` is symmetric and `T` is symmetric positive definite, the complex symmetric system
matrix `cslComplexMatrix W T = W + i T` is nonsingular (`IsUnit`). -/
theorem isUnit_cslComplexMatrix {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef) :
    IsUnit (cslComplexMatrix W T) := by
  refine mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  have h0 : cslComplexMatrix W T *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  let u : I → ℝ := fun i ↦ ((x - y) i).re
  let v : I → ℝ := fun i ↦ ((x - y) i).im
  have hxy_eq : x - y = fun i ↦ (u i : ℂ) + Complex.I * (v i : ℂ) := by
    funext i; apply Complex.ext <;> simp [u, v]
  have hzero_eq : (0 : I → ℂ) = fun _ ↦ ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
    funext _; simp
  rw [hxy_eq, hzero_eq, cslComplexMatrix_mulVec_eq_iff_cslBlockMatrix] at h0
  have hsum0 : Sum.elim u (-v) = 0 :=
    (mulVec_injective_iff_isUnit.mpr (isUnit_cslBlockMatrix hW hT))
      (by rw [h0, mulVec_zero]; ext (i | i) <;> rfl)
  have hu : u = 0 := funext fun i ↦ congr_fun hsum0 (Sum.inl i)
  have hv : v = 0 := funext fun i ↦ neg_eq_zero.mp (congr_fun hsum0 (Sum.inr i))
  exact sub_eq_zero.mp (by rw [hxy_eq, hu, hv]; funext _; simp)

end SchurAndNonsingularity

end CSLSystem

/-! ### 3. Comparison block preconditioners (HSS, BS, VHSS, MBP) -/

section ComparisonPreconditioners
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Adapted Hermitian and skew-Hermitian splitting (HSS) block preconditioner for
`cslBlockMatrix W T`: `(1 / 2) * [[α I + T, (I + α⁻¹ T) W], [(I + α⁻¹ T) W, α I + T]]`. -/
noncomputable def hssPrecond (W T : Matrix I I ℝ) (α : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  (2 : ℝ)⁻¹ • fromBlocks (α • 1 + T) ((1 + α⁻¹ • T) * W) ((1 + α⁻¹ • T) * W) (α • 1 + T)

/-- Definitional expansion of `hssPrecond`. -/
theorem hssPrecond_def (W T : Matrix I I ℝ) (α : ℝ) :
    hssPrecond W T α =
      (2 : ℝ)⁻¹ • fromBlocks (α • 1 + T) ((1 + α⁻¹ • T) * W) ((1 + α⁻¹ • T) * W) (α • 1 + T) := by
  rfl

/-- Exact two-factor representation of `hssPrecond` for `α ≠ 0`, with `(1, 1)` entry `α • 1` in the
right factor. -/
theorem hssPrecond_eq_mul (W T : Matrix I I ℝ) {α : ℝ} (hα : α ≠ 0) :
    hssPrecond W T α =
      (2 * α)⁻¹ •
        (fromBlocks (α • 1 + T) 0 0 (α • 1 + T) * fromBlocks (α • 1) W W (α • 1)) := by
  have hc : (2 * α)⁻¹ * α = (2 : ℝ)⁻¹ := by field_simp
  have h1 : (2 * α)⁻¹ • ((α • (1 : Matrix I I ℝ) + T) * W) =
      (2 : ℝ)⁻¹ • ((1 + α⁻¹ • T) * W) := by
    rw [mul_inv, ← smul_smul, ← Matrix.smul_mul, smul_add, smul_smul, inv_mul_cancel₀ hα,
      one_smul]
  rw [hssPrecond_def, fromBlocks_multiply, fromBlocks_smul, fromBlocks_smul]
  simp only [Matrix.zero_mul, smul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, hc]
  rw [h1]

/-- Zhang–Dai block splitting (BS) preconditioner `[[α I + T, -W], [W (I + α⁻¹ T), T]]`. -/
noncomputable def bsPrecond (W T : Matrix I I ℝ) (α : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  fromBlocks (α • 1 + T) (-W) (W * (1 + α⁻¹ • T)) T

/-- Definitional expansion of `bsPrecond`. -/
theorem bsPrecond_def (W T : Matrix I I ℝ) (α : ℝ) :
    bsPrecond W T α = fromBlocks (α • 1 + T) (-W) (W * (1 + α⁻¹ • T)) T := by rfl

/-- Exact two-factor representation of `bsPrecond` for `α ≠ 0`. -/
theorem bsPrecond_eq_mul (W T : Matrix I I ℝ) {α : ℝ} (hα : α ≠ 0) :
    bsPrecond W T α =
      fromBlocks 1 (-W) (α⁻¹ • W) T * fromBlocks (α • 1 + T) 0 0 1 := by
  have h1 : α⁻¹ • (α • (1 : Matrix I I ℝ) + T) = 1 + α⁻¹ • T := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hα, one_smul]
  rw [bsPrecond_def, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul,
    ← Matrix.mul_smul, h1]

/-- Shen–Shi variant HSS (VHSS) block preconditioner
`(1 / 2) * [[α I + T, (I + α⁻¹ T) W], [2 W, 2 T]]`. -/
noncomputable def vhssPrecond (W T : Matrix I I ℝ) (α : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  (2 : ℝ)⁻¹ • fromBlocks (α • 1 + T) ((1 + α⁻¹ • T) * W) ((2 : ℝ) • W) ((2 : ℝ) • T)

/-- Definitional expansion of `vhssPrecond`. -/
theorem vhssPrecond_def (W T : Matrix I I ℝ) (α : ℝ) :
    vhssPrecond W T α =
      (2 : ℝ)⁻¹ • fromBlocks (α • 1 + T) ((1 + α⁻¹ • T) * W) ((2 : ℝ) • W) ((2 : ℝ) • T) := by
  rfl

/-- Exact two-factor representation of `vhssPrecond` for `α ≠ 0`, with `(1, 1)` entry `α • 1` in
the right factor. -/
theorem vhssPrecond_eq_mul (W T : Matrix I I ℝ) {α : ℝ} (hα : α ≠ 0) :
    vhssPrecond W T α =
      (2 * α)⁻¹ •
        (fromBlocks (α • 1 + T) 0 0 ((2 * α) • 1) * fromBlocks (α • 1) W W T) := by
  have hc1 : (2 * α)⁻¹ * α = (2 : ℝ)⁻¹ := by field_simp
  have hc2 : (2 * α)⁻¹ * (2 * α) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero hα)
  have hc3 : (2 : ℝ)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
  have h1 : (2 * α)⁻¹ • ((α • (1 : Matrix I I ℝ) + T) * W) =
      (2 : ℝ)⁻¹ • ((1 + α⁻¹ • T) * W) := by
    rw [mul_inv, ← smul_smul, ← Matrix.smul_mul, smul_add, smul_smul, inv_mul_cancel₀ hα,
      one_smul]
  rw [vhssPrecond_def, fromBlocks_multiply, fromBlocks_smul, fromBlocks_smul]
  simp only [Matrix.zero_mul, smul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.one_mul, smul_smul, hc1, hc2, hc3, one_smul]
  rw [h1]

/-- Balani–Hajarian modified block product (MBP) preconditioner
`[[T, -α⁻¹ T W], [W, α T - α⁻¹ W²]]`. -/
noncomputable def mbpPrecond (W T : Matrix I I ℝ) (α : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  fromBlocks T (-(α⁻¹ • (T * W))) W (α • T - α⁻¹ • W ^ 2)

/-- Definitional expansion of `mbpPrecond`. -/
theorem mbpPrecond_def (W T : Matrix I I ℝ) (α : ℝ) :
    mbpPrecond W T α = fromBlocks T (-(α⁻¹ • (T * W))) W (α • T - α⁻¹ • W ^ 2) := by rfl

/-- Exact lower-upper block product factorization of `mbpPrecond`. -/
theorem mbpPrecond_eq_mul (W T : Matrix I I ℝ) (α : ℝ) :
    mbpPrecond W T α = fromBlocks T 0 W (α • T) * fromBlocks 1 (-(α⁻¹ • W)) 0 1 := by
  rw [mbpPrecond_def, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.mul_smul, sq,
    sub_eq_neg_add]

end ComparisonPreconditioners

/-! ### 4. Display-formula discrepancy witnesses for HSS and VHSS factorizations -/

section DiscrepancyWitnesses

/-- Concrete `Fin 2` witness under all standing hypotheses (`IsSymmIndefinite W`, `T.PosDef`,
`0 < α`) showing that placing `α • 1 - W` in the `(1, 1)` block of the right factor in the HSS
product display differs from `hssPrecond W T α`. -/
theorem hss_raw_factor_ne_hssPrecond_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (-1 : ℝ)]
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : ℝ := 3
    IsSymmIndefinite W ∧ T.PosDef ∧ 0 < α ∧
      (2 * α)⁻¹ •
          (fromBlocks (α • 1 + T) 0 0 (α • 1 + T) * fromBlocks (α • 1 - W) W W (α • 1)) ≠
        hssPrecond W T α := by
  refine ⟨isSymmIndefinite_diagonal_one_neg_one, PosDef.one, by norm_num, fun h ↦ ?_⟩
  have h00 := congr_arg (fun M ↦ M (Sum.inl 0) (Sum.inl 0)) h
  simp [hssPrecond_def, fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

/-- Concrete `Fin 2` witness under all standing hypotheses (`IsSymmIndefinite W`, `T.PosDef`,
`0 < α`) showing that placing `α • 1 - W` in the `(1, 1)` block of the right factor in the VHSS
product display differs from `vhssPrecond W T α`. -/
theorem vhss_raw_factor_ne_vhssPrecond_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (-1 : ℝ)]
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : ℝ := 3
    IsSymmIndefinite W ∧ T.PosDef ∧ 0 < α ∧
      (2 * α)⁻¹ •
          (fromBlocks (α • 1 + T) 0 0 ((2 * α) • 1) * fromBlocks (α • 1 - W) W W T) ≠
        vhssPrecond W T α := by
  refine ⟨isSymmIndefinite_diagonal_one_neg_one, PosDef.one, by norm_num, fun h ↦ ?_⟩
  have h00 := congr_arg (fun M ↦ M (Sum.inl 0) (Sum.inl 0)) h
  simp [vhssPrecond_def, fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

end DiscrepancyWitnesses

end Papers.arxiv_2608_29985
