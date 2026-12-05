module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import Papers.arxiv_2604_23104.PartiallyObservedMatrix

/-!
# Observed Matrix Seminorm, Minor-System Spectral Bounds, and Mode Least Squares

This module develops the Hilbert-seminorm calculus, `2 × 2` minor-system spectral perturbation
bounds, and exact closed-form right-factor linear least-squares theory for partially observed real
matrices `(A, Ω)` inside `namespace Papers.arxiv_2604_23104`:

1. **Observed matrix seminorm and `2 × 2` minor system spectral perturbation**:
   the observed Euclidean seminorm `matObsNorm A Ω = √(∑ p ∈ Ω, (A p.1 p.2) ^ 2)` with full
   Hilbert-seminorm algebra, linearity and observation-set locality of `extractableSysMatrix`, and
   the explicit spectral/Frobenius perturbation bound
   `maxSingularValue (extractableSysMatrix (A + δA) Ω - extractableSysMatrix A Ω) ≤
   extractableSysPerturbConst Ω * matObsNorm δA Ω`.
2. **Zero-extension and right-factor linear least squares on partially observed matrices**:
   zero-extension `extendObsRows` from `obsRows Ω → ℝ` to `R_idx → ℝ`, the least-squares optimality
   predicate `IsColLeastSquaresMinimizer`, the closed-form normal-equation estimator
   `colLeastSquaresVec`, unconditional global optimality via an exact column-slice Pythagorean
   identity, uniqueness, and exact rank-one factor recovery on column-full observation sets.

## Main declarations

* `Papers.arxiv_2604_23104.matObsNorm`, `Papers.arxiv_2604_23104.matObsNorm_sq`,
  `Papers.arxiv_2604_23104.matObsNorm_eq_zero_iff`,
  `Papers.arxiv_2604_23104.matObsNorm_add_le`, `Papers.arxiv_2604_23104.matObsNorm_sub_le`,
  `Papers.arxiv_2604_23104.matObsNorm_sq_eq_sum_obsCols`.
* `Papers.arxiv_2604_23104.extractableSysMatrix_add`,
  `Papers.arxiv_2604_23104.extractableSysMatrix_sub`,
  `Papers.arxiv_2604_23104.extractableSysMatrix_neg`,
  `Papers.arxiv_2604_23104.extractableSysMatrix_smul`,
  `Papers.arxiv_2604_23104.extractableSysMatrix_eq_of_eqOn`,
  `Papers.arxiv_2604_23104.extractableSysPerturbConst`,
  `Papers.arxiv_2604_23104.extractableSysMatrix_sub_maxSingularValue_le`,
  `Papers.arxiv_2604_23104.maxSingularValue_extractableSysMatrix_sub_le`,
  `Papers.arxiv_2604_23104.exists_maxSingularValue_extractableSysMatrix_sub_le`.
* `Papers.arxiv_2604_23104.extendObsRows`, `Papers.arxiv_2604_23104.norm_toLp_extendObsRows`,
  `Papers.arxiv_2604_23104.IsColLeastSquaresMinimizer`,
  `Papers.arxiv_2604_23104.colLeastSquaresVec`,
  `Papers.arxiv_2604_23104.matObsNorm_sub_vecMulVec_sq_eq`,
  `Papers.arxiv_2604_23104.isColLeastSquaresMinimizer_colLeastSquaresVec`,
  `Papers.arxiv_2604_23104.isColLeastSquaresMinimizer_iff_eq_colLeastSquaresVec`,
  `Papers.arxiv_2604_23104.colLeastSquaresVec_eq_of_completion`,
  `Papers.arxiv_2604_23104.eq_of_isColLeastSquaresMinimizer_of_completion`,
  `Papers.arxiv_2604_23104.isColLeastSquaresMinimizer_iff_eq_of_completion`.

## Source correspondence

Formalizes the matrix seminorm, minor-system perturbation, and mode least-squares recovery steps of
Sections 4 and 5 of `arXiv:2604.23104v1`:
* Notation (lines 440–445): `matObsNorm`.
* Algorithm 4.1, Steps 4–5, Equations `\label{LS_induct}` and
  `\label{LS_mx}` (lines 1464–1474, 1620–1632, 1683–1687): `extendObsRows`,
  `IsColLeastSquaresMinimizer`, `colLeastSquaresVec`,
  `isColLeastSquaresMinimizer_colLeastSquaresVec`,
  `isColLeastSquaresMinimizer_iff_eq_colLeastSquaresVec`,
  `colLeastSquaresVec_eq_of_completion`, `eq_of_isColLeastSquaresMinimizer_of_completion`,
  `isColLeastSquaresMinimizer_iff_eq_of_completion`.
* Equation `\label{dB0<=dA0}` (lines 1814–1827): `extractableSysMatrix_sub`,
  `extractableSysPerturbConst`, `extractableSysMatrix_sub_maxSingularValue_le`,
  `maxSingularValue_extractableSysMatrix_sub_le`,
  `exists_maxSingularValue_extractableSysMatrix_sub_le`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2604_23104

open Matrix PaperLib.Matrix

/-! ### 1. Finite-Slice Euclidean Helpers and Observed Matrix Seminorm -/

section FinsetEuclideanHelpers

private lemma norm_toLp_finset_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    ‖WithLp.toLp 2 (fun p : S ↦ f p.1)‖ ^ 2 = ∑ p ∈ S, (f p) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simpa [Real.norm_eq_abs, sq_abs] using S.sum_attach (fun p ↦ (f p) ^ 2)

private lemma norm_toLp_finset_eq {α : Type*} (S : Finset α) (f : α → ℝ) :
    ‖WithLp.toLp 2 (fun p : S ↦ f p.1)‖ = Real.sqrt (∑ p ∈ S, (f p) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_finset_sq]

end FinsetEuclideanHelpers

section MatObsNorm

variable {R_idx C_idx : Type*}

/-- Observed Euclidean seminorm `‖A‖_Ω = √(∑ p ∈ Ω, (A p.1 p.2) ^ 2)` of a matrix `A` restricted to
a finite observation set `Ω`. -/
noncomputable def matObsNorm (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) : ℝ :=
  Real.sqrt (∑ p ∈ Ω, (A p.1 p.2) ^ 2)

theorem matObsNorm_def (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    matObsNorm A Ω = Real.sqrt (∑ p ∈ Ω, (A p.1 p.2) ^ 2) := by rfl

/-- `matObsNorm` coincides with the `EuclideanSpace` norm of `A` restricted to `Ω`. -/
theorem matObsNorm_eq_norm_toLp (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    matObsNorm A Ω = ‖WithLp.toLp 2 (fun p : Ω ↦ A p.1.1 p.1.2)‖ :=
  (norm_toLp_finset_eq Ω (fun p ↦ A p.1 p.2)).symm

/-- `matObsNorm` is nonnegative. -/
theorem matObsNorm_nonneg (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    0 ≤ matObsNorm A Ω :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem matObsNorm_zero (Ω : Finset (R_idx × C_idx)) :
    matObsNorm (0 : Matrix R_idx C_idx ℝ) Ω = 0 := by
  simp [matObsNorm_def]

@[simp, grind =]
theorem matObsNorm_empty (A : Matrix R_idx C_idx ℝ) :
    matObsNorm A ∅ = 0 := by
  simp [matObsNorm_def]

/-- The squared observed seminorm equals the sum of squared entries over `Ω`. -/
@[simp, grind =]
theorem matObsNorm_sq (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    matObsNorm A Ω ^ 2 = ∑ p ∈ Ω, (A p.1 p.2) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =]
theorem matObsNorm_neg (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    matObsNorm (-A) Ω = matObsNorm A Ω := by
  simp [matObsNorm_def]

/-- Positive homogeneity of `matObsNorm` under real scalar multiplication. -/
@[simp]
theorem matObsNorm_smul (c : ℝ) (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    matObsNorm (c • A) Ω = |c| * matObsNorm A Ω := by
  rw [matObsNorm_eq_norm_toLp, matObsNorm_eq_norm_toLp]
  have hsmul :
      WithLp.toLp 2 (fun p : Ω ↦ (c • A) p.1.1 p.1.2) =
        c • WithLp.toLp 2 (fun p : Ω ↦ A p.1.1 p.1.2) := by
    ext p; simp
  rw [hsmul, norm_smul, Real.norm_eq_abs]

/-- Symmetry of `matObsNorm` on matrix differences. -/
theorem matObsNorm_sub_comm (A B : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    matObsNorm (A - B) Ω = matObsNorm (B - A) Ω := by
  rw [← neg_sub, matObsNorm_neg]

/-- `matObsNorm A Ω` depends only on the entries of `A` on `Ω`. -/
theorem matObsNorm_eq_of_eqOn {A B : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (h : ∀ p ∈ Ω, A p.1 p.2 = B p.1 p.2) :
    matObsNorm A Ω = matObsNorm B Ω := by
  rw [matObsNorm_def, matObsNorm_def]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun p hp ↦ by rw [h p hp])

/-- `matObsNorm A Ω` vanishes if and only if `A` vanishes on every entry of `Ω`. -/
@[simp, grind =]
theorem matObsNorm_eq_zero_iff (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    matObsNorm A Ω = 0 ↔ ∀ p ∈ Ω, A p.1 p.2 = 0 := by
  rw [matObsNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact forall₂_congr fun _ _ ↦ sq_eq_zero_iff

/-- `matObsNorm A Ω` is strictly positive if and only if `A` has a nonzero entry on `Ω`. -/
theorem matObsNorm_pos_iff (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    0 < matObsNorm A Ω ↔ ∃ p ∈ Ω, A p.1 p.2 ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (matObsNorm_nonneg A Ω), ne_comm,
    ← not_iff_not]
  push Not
  exact matObsNorm_eq_zero_iff A Ω

/-- Monotonicity of `matObsNorm` in the observation set `Ω`. -/
theorem matObsNorm_mono (A : Matrix R_idx C_idx ℝ) {Ω₁ Ω₂ : Finset (R_idx × C_idx)}
    (h : Ω₁ ⊆ Ω₂) : matObsNorm A Ω₁ ≤ matObsNorm A Ω₂ := by
  rw [matObsNorm_def, matObsNorm_def]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sq_nonneg _)

/-- Every observed entry is bounded in absolute value by `matObsNorm A Ω`. -/
theorem abs_apply_le_matObsNorm {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    {p : R_idx × C_idx} (hp : p ∈ Ω) :
    |A p.1 p.2| ≤ matObsNorm A Ω := by
  rw [← Real.sqrt_sq_eq_abs, matObsNorm_def]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun q : R_idx × C_idx ↦ (A q.1 q.2) ^ 2)
      (fun _ _ ↦ sq_nonneg _) hp)

/-- Triangle inequality `matObsNorm (A + B) Ω ≤ matObsNorm A Ω + matObsNorm B Ω`. -/
theorem matObsNorm_add_le (A B : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    matObsNorm (A + B) Ω ≤ matObsNorm A Ω + matObsNorm B Ω := by
  rw [matObsNorm_eq_norm_toLp, matObsNorm_eq_norm_toLp, matObsNorm_eq_norm_toLp]
  have hadd :
      WithLp.toLp 2 (fun p : Ω ↦ (A + B) p.1.1 p.1.2) =
        WithLp.toLp 2 (fun p : Ω ↦ A p.1.1 p.1.2) +
          WithLp.toLp 2 (fun p : Ω ↦ B p.1.1 p.1.2) := by
    ext p; simp
  rw [hadd]
  exact norm_add_le _ _

/-- Difference triangle inequality `matObsNorm (A - B) Ω ≤ matObsNorm A Ω + matObsNorm B Ω`. -/
theorem matObsNorm_sub_le (A B : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    matObsNorm (A - B) Ω ≤ matObsNorm A Ω + matObsNorm B Ω := by
  simpa [sub_eq_add_neg] using matObsNorm_add_le A (-B) Ω

/-- Metric triangle inequality `matObsNorm (A - C) Ω ≤ matObsNorm (A - B) Ω + matObsNorm (B - C) Ω`.
-/
theorem matObsNorm_sub_le_add (A B C : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    matObsNorm (A - C) Ω ≤ matObsNorm (A - B) Ω + matObsNorm (B - C) Ω := by
  have hsub : A - C = (A - B) + (B - C) := by abel
  rw [hsub]
  exact matObsNorm_add_le (A - B) (B - C) Ω

/-- Reverse triangle inequality `|matObsNorm A Ω - matObsNorm B Ω| ≤ matObsNorm (A - B) Ω`. -/
theorem abs_matObsNorm_sub_le (A B : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    |matObsNorm A Ω - matObsNorm B Ω| ≤ matObsNorm (A - B) Ω := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 := matObsNorm_add_le (A - B) B Ω
    rw [sub_add_cancel] at h1
    linarith
  · have h2 := matObsNorm_add_le (B - A) A Ω
    rw [sub_add_cancel, matObsNorm_sub_comm B A Ω] at h2
    linarith

/-- `matObsNorm` is bounded above by the full matrix Frobenius norm `Matrix.frobNorm`. -/
theorem matObsNorm_le_frobNorm [Fintype R_idx] [Fintype C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    matObsNorm A Ω ≤ frobNorm A := by
  rw [matObsNorm_def, frobNorm_def, ← Fintype.sum_prod_type']
  exact Real.sqrt_le_sqrt
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω) fun _ _ _ ↦ sq_nonneg _)

@[simp]
theorem matObsNorm_univ [Fintype R_idx] [Fintype C_idx] (A : Matrix R_idx C_idx ℝ) :
    matObsNorm A Finset.univ = frobNorm A := by
  rw [matObsNorm_def, frobNorm_def, ← Fintype.sum_prod_type']

/-- Transposing both `A` and `Ω` preserves `matObsNorm`. -/
@[simp]
theorem matObsNorm_transpose_transposeObs [DecidableEq R_idx] [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    matObsNorm Aᵀ (transposeObs Ω) = matObsNorm A Ω := by
  rw [matObsNorm_def, matObsNorm_def, transposeObs_def,
    Finset.sum_image fun _ _ _ _ h ↦ Prod.swap_injective h]
  rfl

/-- Column-slice decomposition of the squared observed seminorm along `obsCols` and `obsColSlice`.
-/
theorem matObsNorm_sq_eq_sum_obsCols [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    matObsNorm A Ω ^ 2 = ∑ j ∈ obsCols Ω, ∑ p ∈ obsColSlice Ω j, (A p.1 j) ^ 2 := by
  rw [matObsNorm_sq, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
    (fun p hp ↦ mem_obsCols.mpr ⟨p.1, hp⟩)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← obsColSlice_def]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [(mem_obsColSlice.mp hp).2]

end MatObsNorm

/-! ### 2. Linearity and Spectral Perturbation of `extractableSysMatrix` -/

section ExtractableSysPerturbation

variable {R_idx C_idx : Type*}

@[simp, grind =]
theorem extractableSysMatrix_zero [DecidableEq R_idx] [LinearOrder R_idx]
    (Ω : Finset (R_idx × C_idx)) :
    extractableSysMatrix (0 : Matrix R_idx C_idx ℝ) Ω = 0 := by
  ext r s
  simp [extractableSysMatrix_apply]

/-- Additivity of `extractableSysMatrix` in the matrix argument `A`. -/
theorem extractableSysMatrix_add [DecidableEq R_idx] [LinearOrder R_idx]
    (A B : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    extractableSysMatrix (A + B) Ω = extractableSysMatrix A Ω + extractableSysMatrix B Ω := by
  ext r s
  simp only [extractableSysMatrix_apply, Matrix.add_apply]
  split_ifs <;> ring

@[simp, grind =]
theorem extractableSysMatrix_neg [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    extractableSysMatrix (-A) Ω = -extractableSysMatrix A Ω := by
  ext r s
  simp only [extractableSysMatrix_apply, Matrix.neg_apply]
  split_ifs <;> ring

/-- Subtraction linearity of `extractableSysMatrix` in the matrix argument `A`. -/
theorem extractableSysMatrix_sub [DecidableEq R_idx] [LinearOrder R_idx]
    (A B : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    extractableSysMatrix (A - B) Ω = extractableSysMatrix A Ω - extractableSysMatrix B Ω := by
  rw [sub_eq_add_neg, extractableSysMatrix_add, extractableSysMatrix_neg, sub_eq_add_neg]

/-- Scalar linearity of `extractableSysMatrix` in the matrix argument `A`. -/
@[simp, grind =]
theorem extractableSysMatrix_smul [DecidableEq R_idx] [LinearOrder R_idx]
    (c : ℝ) (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    extractableSysMatrix (c • A) Ω = c • extractableSysMatrix A Ω := by
  ext r s
  simp only [extractableSysMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `extractableSysMatrix A Ω` depends only on the entries of `A` on `Ω`. -/
theorem extractableSysMatrix_eq_of_eqOn [DecidableEq R_idx] [LinearOrder R_idx]
    {A B : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (h : ∀ p ∈ Ω, A p.1 p.2 = B p.1 p.2) :
    extractableSysMatrix A Ω = extractableSysMatrix B Ω := by
  ext r s
  simp only [extractableSysMatrix_apply, h (r.1.2.2, r.1.1) r.2.2.1, h (r.1.2.1, r.1.1) r.2.1]

/-- Exact squared Euclidean norm of row `r` of `extractableSysMatrix A Ω`. -/
theorem row_sum_sq_extractableSysMatrix [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) (r : ExtractableRowIdx Ω) :
    (∑ s : obsRows Ω, (extractableSysMatrix A Ω r s) ^ 2) =
      (A r.1.2.1 r.1.1) ^ 2 + (A r.1.2.2 r.1.1) ^ 2 := by
  have hne : r.fstObsRow ≠ r.sndObsRow := r.fstObsRow_ne_sndObsRow
  have hlt_ne : r.1.2.2 ≠ r.1.2.1 := r.2.2.2.ne'
  have hsupp : ∀ s : obsRows Ω, s ∉ ({r.fstObsRow, r.sndObsRow} : Finset (obsRows Ω)) →
      (extractableSysMatrix A Ω r s) ^ 2 = 0 := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have h1 : s.1 ≠ r.1.2.1 := fun h ↦ hs.1 (Subtype.ext (h.trans r.val_fstObsRow.symm))
    have h2 : s.1 ≠ r.1.2.2 := fun h ↦ hs.2 (Subtype.ext (h.trans r.val_sndObsRow.symm))
    simp [extractableSysMatrix_apply, h1, h2]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun s _ hs ↦ hsupp s hs), Finset.sum_pair hne]
  simp only [extractableSysMatrix_apply, ExtractableRowIdx.val_fstObsRow,
    ExtractableRowIdx.val_sndObsRow, ↓reduceIte, hlt_ne]
  ring

/-- Explicit positive constant `√(2 |ExtractableRowIdx Ω| + 1)` governing the Frobenius and spectral
perturbation of `extractableSysMatrix`. -/
noncomputable def extractableSysPerturbConst [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx]
    [Fintype C_idx] [DecidableEq C_idx] (Ω : Finset (R_idx × C_idx)) : ℝ :=
  Real.sqrt (2 * (Fintype.card (ExtractableRowIdx Ω) : ℝ) + 1)

theorem extractableSysPerturbConst_def [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx]
    [Fintype C_idx] [DecidableEq C_idx] (Ω : Finset (R_idx × C_idx)) :
    extractableSysPerturbConst Ω =
      Real.sqrt (2 * (Fintype.card (ExtractableRowIdx Ω) : ℝ) + 1) := by rfl

/-- `extractableSysPerturbConst Ω` is strictly positive for every observation set `Ω`. -/
theorem extractableSysPerturbConst_pos [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx]
    [Fintype C_idx] [DecidableEq C_idx] (Ω : Finset (R_idx × C_idx)) :
    0 < extractableSysPerturbConst Ω := by
  rw [extractableSysPerturbConst_def]
  positivity

/-- Squared Frobenius norm bound on `extractableSysMatrix` in terms of `matObsNorm`. -/
theorem frobNorm_sq_extractableSysMatrix_le [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx]
    [Fintype C_idx] [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    frobNorm (extractableSysMatrix A Ω) ^ 2 ≤
      2 * (Fintype.card (ExtractableRowIdx Ω) : ℝ) * matObsNorm A Ω ^ 2 := by
  rw [frobNorm_sq_eq_sum_sq]
  have hrow : ∀ r : ExtractableRowIdx Ω,
      (∑ s : obsRows Ω, (extractableSysMatrix A Ω r s) ^ 2) ≤ 2 * matObsNorm A Ω ^ 2 := by
    intro r
    rw [row_sum_sq_extractableSysMatrix]
    have h1 : (A r.1.2.1 r.1.1) ^ 2 ≤ matObsNorm A Ω ^ 2 := by
      rw [matObsNorm_sq]
      exact Finset.single_le_sum (f := fun q : R_idx × C_idx ↦ (A q.1 q.2) ^ 2)
        (fun _ _ ↦ sq_nonneg _) r.2.1
    have h2 : (A r.1.2.2 r.1.1) ^ 2 ≤ matObsNorm A Ω ^ 2 := by
      rw [matObsNorm_sq]
      exact Finset.single_le_sum (f := fun q : R_idx × C_idx ↦ (A q.1 q.2) ^ 2)
        (fun _ _ ↦ sq_nonneg _) r.2.2.1
    linarith
  calc ∑ r : ExtractableRowIdx Ω, ∑ s : obsRows Ω, (extractableSysMatrix A Ω r s) ^ 2
      ≤ ∑ _r : ExtractableRowIdx Ω, 2 * matObsNorm A Ω ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ hrow r
    _ = 2 * (Fintype.card (ExtractableRowIdx Ω) : ℝ) * matObsNorm A Ω ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Frobenius norm bound `frobNorm (extractableSysMatrix δA Ω) ≤ extractableSysPerturbConst Ω *
matObsNorm δA Ω`. -/
theorem frobNorm_extractableSysMatrix_le [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx]
    [Fintype C_idx] [DecidableEq C_idx]
    (δA : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    frobNorm (extractableSysMatrix δA Ω) ≤
      extractableSysPerturbConst Ω * matObsNorm δA Ω := by
  have hsq : frobNorm (extractableSysMatrix δA Ω) ^ 2 ≤
      (extractableSysPerturbConst Ω * matObsNorm δA Ω) ^ 2 := by
    rw [mul_pow, extractableSysPerturbConst_def, Real.sq_sqrt (by positivity)]
    nlinarith [frobNorm_sq_extractableSysMatrix_le δA Ω, sq_nonneg (matObsNorm δA Ω)]
  exact (sq_le_sq₀ (frobNorm_nonneg _)
    (mul_nonneg (extractableSysPerturbConst_pos Ω).le (matObsNorm_nonneg δA Ω))).mp hsq

/-- Spectral norm bound `maxSingularValue (extractableSysMatrix δA Ω) ≤
extractableSysPerturbConst Ω * matObsNorm δA Ω`. -/
theorem maxSingularValue_extractableSysMatrix_le [Fintype R_idx] [DecidableEq R_idx]
    [LinearOrder R_idx] [Fintype C_idx] [DecidableEq C_idx]
    (δA : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    maxSingularValue (extractableSysMatrix δA Ω) ≤
      extractableSysPerturbConst Ω * matObsNorm δA Ω :=
  (maxSingularValue_le_frobNorm _).trans (frobNorm_extractableSysMatrix_le δA Ω)

/-- Explicit spectral perturbation bound for `extractableSysMatrix` under an additive matrix
perturbation `δA`. -/
theorem extractableSysMatrix_sub_maxSingularValue_le [Fintype R_idx] [DecidableEq R_idx]
    [LinearOrder R_idx] [Fintype C_idx] [DecidableEq C_idx]
    (A δA : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    maxSingularValue (extractableSysMatrix (A + δA) Ω - extractableSysMatrix A Ω) ≤
      extractableSysPerturbConst Ω * matObsNorm δA Ω := by
  rw [← extractableSysMatrix_sub, add_sub_cancel_left]
  exact maxSingularValue_extractableSysMatrix_le δA Ω

/-- Explicit spectral perturbation bound for `extractableSysMatrix A' Ω - extractableSysMatrix A Ω`
in terms of `matObsNorm (A' - A) Ω`. -/
theorem maxSingularValue_extractableSysMatrix_sub_le [Fintype R_idx] [DecidableEq R_idx]
    [LinearOrder R_idx] [Fintype C_idx] [DecidableEq C_idx]
    (A' A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    maxSingularValue (extractableSysMatrix A' Ω - extractableSysMatrix A Ω) ≤
      extractableSysPerturbConst Ω * matObsNorm (A' - A) Ω := by
  rw [← extractableSysMatrix_sub]
  exact maxSingularValue_extractableSysMatrix_le (A' - A) Ω

/-- For every observation set `Ω`, there exists a positive constant `D > 0` depending only on `Ω`
such that `maxSingularValue (extractableSysMatrix (A + δA) Ω - extractableSysMatrix A Ω) ≤
D * matObsNorm δA Ω` for all `A` and `δA`. -/
theorem exists_maxSingularValue_extractableSysMatrix_sub_le [Fintype R_idx] [DecidableEq R_idx]
    [LinearOrder R_idx] [Fintype C_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) :
    ∃ D > 0, ∀ A δA : Matrix R_idx C_idx ℝ,
      maxSingularValue (extractableSysMatrix (A + δA) Ω - extractableSysMatrix A Ω) ≤
        D * matObsNorm δA Ω :=
  ⟨extractableSysPerturbConst Ω, extractableSysPerturbConst_pos Ω,
    fun A δA ↦ extractableSysMatrix_sub_maxSingularValue_le A δA Ω⟩

end ExtractableSysPerturbation

/-! ### 3. Zero-Extension from `obsRows` and Right-Factor Linear Least Squares -/

section ExtendObsRows

variable {R_idx C_idx : Type*}

/-- Zero-extension of a vector `x : obsRows Ω → ℝ` defined on observed rows to the full row index
type `R_idx → ℝ`. -/
def extendObsRows [DecidableEq R_idx] {Ω : Finset (R_idx × C_idx)}
    (x : obsRows Ω → ℝ) : R_idx → ℝ :=
  fun i ↦ if hi : i ∈ obsRows Ω then x ⟨i, hi⟩ else 0

theorem extendObsRows_def [DecidableEq R_idx] {Ω : Finset (R_idx × C_idx)}
    (x : obsRows Ω → ℝ) :
    extendObsRows x = fun i ↦ if hi : i ∈ obsRows Ω then x ⟨i, hi⟩ else 0 := by rfl

theorem extendObsRows_apply [DecidableEq R_idx] {Ω : Finset (R_idx × C_idx)}
    (x : obsRows Ω → ℝ) (i : R_idx) :
    extendObsRows x i = if hi : i ∈ obsRows Ω then x ⟨i, hi⟩ else 0 := by rfl

@[simp, grind =]
theorem extendObsRows_coe [DecidableEq R_idx] {Ω : Finset (R_idx × C_idx)}
    (x : obsRows Ω → ℝ) (s : obsRows Ω) :
    extendObsRows x s.1 = x s := by
  simp [extendObsRows_apply, s.2]

theorem extendObsRows_of_mem [DecidableEq R_idx] {Ω : Finset (R_idx × C_idx)}
    (x : obsRows Ω → ℝ) {i : R_idx} (hi : i ∈ obsRows Ω) :
    extendObsRows x i = x ⟨i, hi⟩ := by
  simp [extendObsRows_apply, hi]

@[simp, grind =]
theorem extendObsRows_of_notMem [DecidableEq R_idx] {Ω : Finset (R_idx × C_idx)}
    (x : obsRows Ω → ℝ) {i : R_idx} (hi : i ∉ obsRows Ω) :
    extendObsRows x i = 0 := by
  simp [extendObsRows_apply, hi]

@[simp, grind =]
theorem extendObsRows_zero [DecidableEq R_idx] {Ω : Finset (R_idx × C_idx)} :
    extendObsRows (0 : obsRows Ω → ℝ) = 0 := by
  ext i; simp [extendObsRows_apply]

/-- Additivity of `extendObsRows`. -/
theorem extendObsRows_add [DecidableEq R_idx] {Ω : Finset (R_idx × C_idx)}
    (x y : obsRows Ω → ℝ) :
    extendObsRows (x + y) = extendObsRows x + extendObsRows y := by
  ext i; by_cases hi : i ∈ obsRows Ω <;> simp [extendObsRows_apply, hi]

/-- Subtraction linearity of `extendObsRows`. -/
theorem extendObsRows_sub [DecidableEq R_idx] {Ω : Finset (R_idx × C_idx)}
    (x y : obsRows Ω → ℝ) :
    extendObsRows (x - y) = extendObsRows x - extendObsRows y := by
  ext i; by_cases hi : i ∈ obsRows Ω <;> simp [extendObsRows_apply, hi]

/-- Scalar linearity of `extendObsRows`. -/
@[simp, grind =]
theorem extendObsRows_smul [DecidableEq R_idx] {Ω : Finset (R_idx × C_idx)}
    (c : ℝ) (x : obsRows Ω → ℝ) :
    extendObsRows (c • x) = c • extendObsRows x := by
  ext i; by_cases hi : i ∈ obsRows Ω <;> simp [extendObsRows_apply, hi]

/-- Evaluating `extendObsRows x` at any observed entry `p ∈ Ω` agrees with `x` on `obsRows Ω`. -/
theorem extendObsRows_apply_of_mem_obs [DecidableEq R_idx] {Ω : Finset (R_idx × C_idx)}
    (x : obsRows Ω → ℝ) {p : R_idx × C_idx} (hp : p ∈ Ω) :
    extendObsRows x p.1 = x ⟨p.1, mem_obsRows.mpr ⟨p.2, hp⟩⟩ :=
  extendObsRows_of_mem x (mem_obsRows.mpr ⟨p.2, hp⟩)

/-- Zero-extension `extendObsRows` is an `ℓ²` norm isometry. -/
@[simp]
theorem norm_toLp_extendObsRows [Fintype R_idx] [DecidableEq R_idx]
    {Ω : Finset (R_idx × C_idx)} (x : obsRows Ω → ℝ) :
    ‖WithLp.toLp 2 (extendObsRows x)‖ = ‖WithLp.toLp 2 x‖ := by
  have hsq : ‖WithLp.toLp 2 (extendObsRows x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hsupp : ∀ i : R_idx, i ∉ obsRows Ω → ‖extendObsRows x i‖ ^ 2 = 0 := by
      intro i hi
      simp [extendObsRows_of_notMem x hi]
    rw [← Finset.sum_subset (Finset.subset_univ (obsRows Ω)) (fun i _ hi ↦ hsupp i hi),
      ← (obsRows Ω).sum_attach (fun i ↦ ‖extendObsRows x i‖ ^ 2)]
    exact Finset.sum_congr rfl fun s _ ↦ by simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `extendObsRows` preserves `ℓ²` distances. -/
theorem norm_toLp_extendObsRows_sub [Fintype R_idx] [DecidableEq R_idx]
    {Ω : Finset (R_idx × C_idx)} (x y : obsRows Ω → ℝ) :
    ‖WithLp.toLp 2 (extendObsRows x - extendObsRows y)‖ = ‖WithLp.toLp 2 (x - y)‖ := by
  rw [← extendObsRows_sub, norm_toLp_extendObsRows]

end ExtendObsRows

section ColLeastSquares

variable {R_idx C_idx : Type*}

/-- Optimality predicate stating that `u : C_idx → ℝ` minimizes the observed rank-one residual
`v ↦ matObsNorm (A - vecMulVec w v) Ω` over `C_idx → ℝ`. -/
def IsColLeastSquaresMinimizer (A : Matrix R_idx C_idx ℝ)
    (Ω : Finset (R_idx × C_idx)) (w : R_idx → ℝ) (u : C_idx → ℝ) : Prop :=
  IsLeast (Set.range fun v : C_idx → ℝ ↦ matObsNorm (A - Matrix.vecMulVec w v) Ω)
    (matObsNorm (A - Matrix.vecMulVec w u) Ω)

theorem isColLeastSquaresMinimizer_def (A : Matrix R_idx C_idx ℝ)
    (Ω : Finset (R_idx × C_idx)) (w : R_idx → ℝ) (u : C_idx → ℝ) :
    IsColLeastSquaresMinimizer A Ω w u ↔
      IsLeast (Set.range fun v : C_idx → ℝ ↦ matObsNorm (A - Matrix.vecMulVec w v) Ω)
        (matObsNorm (A - Matrix.vecMulVec w u) Ω) := Iff.rfl

@[simp, grind =]
theorem isColLeastSquaresMinimizer_iff {A : Matrix R_idx C_idx ℝ}
    {Ω : Finset (R_idx × C_idx)} {w : R_idx → ℝ} {u : C_idx → ℝ} :
    IsColLeastSquaresMinimizer A Ω w u ↔
      ∀ v : C_idx → ℝ,
        matObsNorm (A - Matrix.vecMulVec w u) Ω ≤ matObsNorm (A - Matrix.vecMulVec w v) Ω := by
  rw [isColLeastSquaresMinimizer_def, IsLeast, lowerBounds]
  refine ⟨fun h v ↦ h.2 ⟨v, rfl⟩, fun h ↦ ⟨⟨u, rfl⟩, ?_⟩⟩
  rintro _ ⟨v, rfl⟩
  exact h v

/-- Squared-seminorm characterization of `IsColLeastSquaresMinimizer`. -/
theorem isColLeastSquaresMinimizer_iff_sq {A : Matrix R_idx C_idx ℝ}
    {Ω : Finset (R_idx × C_idx)} {w : R_idx → ℝ} {u : C_idx → ℝ} :
    IsColLeastSquaresMinimizer A Ω w u ↔
      ∀ v : C_idx → ℝ,
        matObsNorm (A - Matrix.vecMulVec w u) Ω ^ 2 ≤
          matObsNorm (A - Matrix.vecMulVec w v) Ω ^ 2 := by
  rw [isColLeastSquaresMinimizer_iff]
  exact forall_congr' fun v ↦
    (sq_le_sq₀ (matObsNorm_nonneg _ Ω) (matObsNorm_nonneg _ Ω)).symm

/-- Any exact rank-one completion right factor `u` is a least-squares minimizer with zero observed
residual. -/
theorem isColLeastSquaresMinimizer_of_completion {A : Matrix R_idx C_idx ℝ}
    {Ω : Finset (R_idx × C_idx)} {w : R_idx → ℝ} {u : C_idx → ℝ}
    (hcomp : IsMatrixRankOneCompletion A Ω w u) :
    IsColLeastSquaresMinimizer A Ω w u := by
  have hzero : matObsNorm (A - Matrix.vecMulVec w u) Ω = 0 := by
    rw [matObsNorm_eq_zero_iff]
    intro p hp
    simp [Matrix.vecMulVec_apply, isMatrixRankOneCompletion_iff.mp hcomp p hp]
  rw [isColLeastSquaresMinimizer_iff, hzero]
  exact fun v ↦ matObsNorm_nonneg _ Ω

/-- Closed-form columnwise normal-equation least-squares solution
`j ↦ (∑ p ∈ obsColSlice Ω j, w p.1 * A p.1 j) / (∑ p ∈ obsColSlice Ω j, (w p.1) ^ 2)` for the
right factor `u : C_idx → ℝ` given `(A, Ω)` and left factor `w : R_idx → ℝ`. -/
noncomputable def colLeastSquaresVec [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) (w : R_idx → ℝ) : C_idx → ℝ :=
  fun j ↦ (∑ p ∈ obsColSlice Ω j, w p.1 * A p.1 j) / (∑ p ∈ obsColSlice Ω j, (w p.1) ^ 2)

theorem colLeastSquaresVec_def [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) (w : R_idx → ℝ) :
    colLeastSquaresVec A Ω w =
      fun j ↦ (∑ p ∈ obsColSlice Ω j, w p.1 * A p.1 j) /
        (∑ p ∈ obsColSlice Ω j, (w p.1) ^ 2) := by rfl

@[simp, grind =]
theorem colLeastSquaresVec_apply [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) (w : R_idx → ℝ) (j : C_idx) :
    colLeastSquaresVec A Ω w j =
      (∑ p ∈ obsColSlice Ω j, w p.1 * A p.1 j) / (∑ p ∈ obsColSlice Ω j, (w p.1) ^ 2) := by rfl

/-- `colLeastSquaresVec A Ω w` depends only on the values of `A` and `w` on observed indices
`p ∈ Ω`. -/
theorem colLeastSquaresVec_eq_of_eqOn [DecidableEq C_idx]
    {A A' : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} {w w' : R_idx → ℝ}
    (hA : ∀ p ∈ Ω, A' p.1 p.2 = A p.1 p.2) (hw : ∀ p ∈ Ω, w' p.1 = w p.1) :
    colLeastSquaresVec A' Ω w' = colLeastSquaresVec A Ω w := by
  ext j
  simp only [colLeastSquaresVec_apply]
  congr 1
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpΩ, hpj⟩ := mem_obsColSlice.mp hp
    rw [hw p hpΩ, ← hpj, hA p hpΩ]
  · exact Finset.sum_congr rfl fun p hp ↦ by rw [hw p (mem_obsColSlice.mp hp).1]

/-- Unconditional column-slice Pythagorean residual identity around `colLeastSquaresVec A Ω w j`
(valid both when the slice denominator is positive and when it vanishes). -/
theorem sum_obsColSlice_sub_sq_eq [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx))
    (w : R_idx → ℝ) (j : C_idx) (θ : ℝ) :
    (∑ p ∈ obsColSlice Ω j, (A p.1 j - w p.1 * θ) ^ 2) =
      (∑ p ∈ obsColSlice Ω j, (A p.1 j - w p.1 * colLeastSquaresVec A Ω w j) ^ 2) +
        (∑ p ∈ obsColSlice Ω j, (w p.1) ^ 2) * (θ - colLeastSquaresVec A Ω w j) ^ 2 := by
  set S := obsColSlice Ω j
  set D := ∑ p ∈ S, (w p.1) ^ 2
  set N := ∑ p ∈ S, w p.1 * A p.1 j
  set θ₀ := colLeastSquaresVec A Ω w j
  have hcross : N - D * θ₀ = 0 := by
    by_cases hD : D = 0
    · have hw0 : ∀ p ∈ S, w p.1 = 0 := fun p hp ↦
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hD p hp)
      have hN : N = 0 := Finset.sum_eq_zero fun p hp ↦ by simp [hw0 p hp]
      simp [hD, hN]
    · simp [θ₀, colLeastSquaresVec_apply, S, N, D, mul_div_cancel₀ _ hD]
  have hexpand :
      (∑ p ∈ S, (A p.1 j - w p.1 * θ) ^ 2) =
        (∑ p ∈ S, (A p.1 j - w p.1 * θ₀) ^ 2) -
          2 * (θ - θ₀) * (N - D * θ₀) + D * (θ - θ₀) ^ 2 := by
    have hpt : ∀ p ∈ S,
        (A p.1 j - w p.1 * θ) ^ 2 =
          (A p.1 j - w p.1 * θ₀) ^ 2 -
            2 * (θ - θ₀) * (w p.1 * A p.1 j - (w p.1) ^ 2 * θ₀) +
            (w p.1) ^ 2 * (θ - θ₀) ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hexpand, hcross]
  ring

/-- Global Pythagorean decomposition of `matObsNorm (A - vecMulVec w v) Ω ^ 2` around
`colLeastSquaresVec A Ω w`. -/
theorem matObsNorm_sub_vecMulVec_sq_eq [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx))
    (w : R_idx → ℝ) (v : C_idx → ℝ) :
    matObsNorm (A - Matrix.vecMulVec w v) Ω ^ 2 =
      matObsNorm (A - Matrix.vecMulVec w (colLeastSquaresVec A Ω w)) Ω ^ 2 +
        ∑ j ∈ obsCols Ω,
          (∑ p ∈ obsColSlice Ω j, (w p.1) ^ 2) * (v j - colLeastSquaresVec A Ω w j) ^ 2 := by
  rw [matObsNorm_sq_eq_sum_obsCols, matObsNorm_sq_eq_sum_obsCols, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
  exact sum_obsColSlice_sub_sq_eq A Ω w j (v j)

/-- Unconditional global optimality: for every matrix `A`, observation set `Ω`, and left factor
`w`, `colLeastSquaresVec A Ω w` is a global minimizer of `v ↦ matObsNorm (A - vecMulVec w v) Ω`. -/
theorem isColLeastSquaresMinimizer_colLeastSquaresVec [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) (w : R_idx → ℝ) :
    IsColLeastSquaresMinimizer A Ω w (colLeastSquaresVec A Ω w) := by
  rw [isColLeastSquaresMinimizer_iff_sq]
  intro v
  rw [matObsNorm_sub_vecMulVec_sq_eq A Ω w v]
  have hnn : 0 ≤ ∑ j ∈ obsCols Ω,
      (∑ p ∈ obsColSlice Ω j, (w p.1) ^ 2) * (v j - colLeastSquaresVec A Ω w j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  linarith

/-- Characterization of all least-squares minimizers: `u` minimizes the observed residual if and
only if `u j = colLeastSquaresVec A Ω w j` on every observed column `j` where `w` has nonzero
slice weight. -/
theorem isColLeastSquaresMinimizer_iff_forall_obsCols [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx))
    (w : R_idx → ℝ) (u : C_idx → ℝ) :
    IsColLeastSquaresMinimizer A Ω w u ↔
      ∀ j ∈ obsCols Ω, (∑ p ∈ obsColSlice Ω j, (w p.1) ^ 2) ≠ 0 →
        u j = colLeastSquaresVec A Ω w j := by
  have hopt := isColLeastSquaresMinimizer_iff_sq.mp
    (isColLeastSquaresMinimizer_colLeastSquaresVec A Ω w)
  rw [isColLeastSquaresMinimizer_iff_sq]
  have hiff_eq :
      (∀ v : C_idx → ℝ,
        matObsNorm (A - Matrix.vecMulVec w u) Ω ^ 2 ≤
          matObsNorm (A - Matrix.vecMulVec w v) Ω ^ 2) ↔
      matObsNorm (A - Matrix.vecMulVec w u) Ω ^ 2 =
        matObsNorm (A - Matrix.vecMulVec w (colLeastSquaresVec A Ω w)) Ω ^ 2 :=
    ⟨fun hu ↦ le_antisymm (hu _) (hopt u), fun heq v ↦ heq ▸ hopt v⟩
  rw [hiff_eq, matObsNorm_sub_vecMulVec_sq_eq A Ω w u, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)]
  refine forall₂_congr fun j _ ↦ ?_
  rw [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  exact Classical.or_iff_not_imp_left

/-- Unique least-squares minimizer theorem: whenever every column `j : C_idx` contains at least one
observed entry `(i, j) ∈ Ω` with `w i ≠ 0`, `colLeastSquaresVec A Ω w` is the unique minimizer
satisfying `IsColLeastSquaresMinimizer A Ω w u`. -/
theorem isColLeastSquaresMinimizer_iff_eq_colLeastSquaresVec [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} {w : R_idx → ℝ}
    (hw : ∀ j : C_idx, ∃ i : R_idx, (i, j) ∈ Ω ∧ w i ≠ 0) (u : C_idx → ℝ) :
    IsColLeastSquaresMinimizer A Ω w u ↔ u = colLeastSquaresVec A Ω w := by
  rw [isColLeastSquaresMinimizer_iff_forall_obsCols]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h j _ _ ↦ congrFun h j⟩
  obtain ⟨i, hij, hwi⟩ := hw j
  have hj : j ∈ obsCols Ω := mem_obsCols.mpr ⟨i, hij⟩
  have hpos : 0 < ∑ p ∈ obsColSlice Ω j, (w p.1) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hwi)
      (Finset.single_le_sum (f := fun p : R_idx × C_idx ↦ (w p.1) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_obsColSlice.mpr ⟨hij, rfl⟩))
  exact h j hj hpos.ne'

/-- Unique least-squares minimizer criterion on a column-full observation set `Ω` when `w` is
nonzero at every observed row of `Ω`. -/
theorem isColLeastSquaresMinimizer_iff_eq_colLeastSquaresVec_of_isColFull
    [Fintype C_idx] [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} {w : R_idx → ℝ}
    (hfull : IsColFull Ω) (hw : ∀ p ∈ Ω, w p.1 ≠ 0) (u : C_idx → ℝ) :
    IsColLeastSquaresMinimizer A Ω w u ↔ u = colLeastSquaresVec A Ω w :=
  isColLeastSquaresMinimizer_iff_eq_colLeastSquaresVec
    (fun j ↦ by obtain ⟨i, hij⟩ := isColFull_iff.mp hfull j; exact ⟨i, hij, hw (i, j) hij⟩) u

/-- Exact recovery of `u_star` by `colLeastSquaresVec`: if `(w, u_star)` is a rank-one completion of
`(A, Ω)`, `Ω` is column-full, and all observed entries of `A` are nonzero, then
`colLeastSquaresVec A Ω w = u_star`. -/
theorem colLeastSquaresVec_eq_of_completion [Fintype C_idx] [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    {w : R_idx → ℝ} {u_star : C_idx → ℝ}
    (hcomp : IsMatrixRankOneCompletion A Ω w u_star) (hfull : IsColFull Ω)
    (hne : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) :
    colLeastSquaresVec A Ω w = u_star := by
  have hw : ∀ p ∈ Ω, w p.1 ≠ 0 := fun p hp h0 ↦
    hne p hp (by rw [isMatrixRankOneCompletion_iff.mp hcomp p hp, h0, zero_mul])
  exact ((isColLeastSquaresMinimizer_iff_eq_colLeastSquaresVec_of_isColFull hfull hw u_star).mp
    (isColLeastSquaresMinimizer_of_completion hcomp)).symm

/-- Exact recovery for arbitrary least-squares minimizers: if `(w, u_star)` is a rank-one
completion of `(A, Ω)`, `Ω` is column-full, and all observed entries of `A` are nonzero, then any
`u` satisfying `IsColLeastSquaresMinimizer A Ω w u` equals `u_star`. -/
theorem eq_of_isColLeastSquaresMinimizer_of_completion [Fintype C_idx] [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    {w : R_idx → ℝ} {u_star u : C_idx → ℝ}
    (hcomp : IsMatrixRankOneCompletion A Ω w u_star) (hfull : IsColFull Ω)
    (hne : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) (hu : IsColLeastSquaresMinimizer A Ω w u) :
    u = u_star := by
  have hw : ∀ p ∈ Ω, w p.1 ≠ 0 := fun p hp h0 ↦
    hne p hp (by rw [isMatrixRankOneCompletion_iff.mp hcomp p hp, h0, zero_mul])
  rw [(isColLeastSquaresMinimizer_iff_eq_colLeastSquaresVec_of_isColFull hfull hw u).mp hu,
    colLeastSquaresVec_eq_of_completion hcomp hfull hne]

/-- Exact characterization of `IsColLeastSquaresMinimizer A Ω w u` for a column-full nonzero
rank-one completable matrix `(A, Ω)`. -/
theorem isColLeastSquaresMinimizer_iff_eq_of_completion [Fintype C_idx] [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    {w : R_idx → ℝ} {u_star u : C_idx → ℝ}
    (hcomp : IsMatrixRankOneCompletion A Ω w u_star) (hfull : IsColFull Ω)
    (hne : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) :
    IsColLeastSquaresMinimizer A Ω w u ↔ u = u_star :=
  ⟨eq_of_isColLeastSquaresMinimizer_of_completion hcomp hfull hne,
    fun h ↦ h ▸ isColLeastSquaresMinimizer_of_completion hcomp⟩

end ColLeastSquares

end Papers.arxiv_2604_23104
