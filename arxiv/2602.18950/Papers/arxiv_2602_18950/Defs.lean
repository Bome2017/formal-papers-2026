module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Maly, Korbinian Neuner, Samarth
   Vadia, "Efficient computation of the singular value decomposition with linear photonic
   circuits", arXiv:2602.18950 (v2), https://arxiv.org/abs/2602.18950. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LQFactorization
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Notation, Givens Parameterizations, SVD Predicates, and Photonic Cascades

This module formalizes the foundational notation, Givens rotation parameterizations, singular
value decomposition representations, Moore–Penrose pseudoinverse identities, algorithm iterate
carriers, and single-diagonal optical-chip Mach–Zehnder interferometer (MZI) cascades of Maly,
Neuner, and Vadia (`arXiv:2602.18950v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18950.spectralNorm_eq_sSup_unit_sphere`: characterization of the matrix
  operator norm `Matrix.spectralNorm A` as the supremum of `‖A z‖₂` over unit Euclidean vectors.
* `Papers.arxiv_2602_18950.givensRot`, `Papers.arxiv_2602_18950.givensHat`: planar Givens
  rotations `G_{i,j}^n(θ)` and tangent-parameterized Givens rotations `Ĝ_{i,j}^n(r)` built on
  `Matrix.givensMatrix`, together with orthogonality, determinant, `2 × 2` block, and coordinate
  annihilation theorems.
* `Papers.arxiv_2602_18950.IsRectDiagonal`, `isLowerTrapezoidal_transpose_iff`,
  `Papers.arxiv_2602_18950.diagPart`, `Papers.arxiv_2602_18950.absDiagPart`,
  `Papers.arxiv_2602_18950.signFlipDiag`, `Papers.arxiv_2602_18950.offDiagMaxNorm`,
  `Papers.arxiv_2602_18950.IsSVDRep`,
  `Papers.arxiv_2602_18950.isMoorePenroseInverse_unitaryFullSVD`: rectangular
  trapezoidal/diagonal predicates (using canonical `Matrix.IsLowerTrapezoidal` and the real
  transpose bridge `isLowerTrapezoidal_transpose_iff`), sign-normalized diagonal projections,
  off-diagonal supremum norm, unordered orthogonal SVD representations, conversion from and to
  ordered `Matrix.FullSVD.IsFullSVD`, and the real and complex (`[RCLike 𝕜]`) Moore–Penrose
  pseudoinverse identities `A† = V Σ† U*`.
* `Papers.arxiv_2602_18950.reckClementsMZICount`, `Papers.arxiv_2602_18950.ocDescendingDiag`,
  `Papers.arxiv_2602_18950.ocFlippedCascade`, `Papers.arxiv_2602_18950.ocPassTranspose`,
  `Papers.arxiv_2602_18950.QRSVDIterate`, `Papers.arxiv_2602_18950.BidiagResult`: MZI count
  `n(n-1)/2` for Reck/Clements meshes, descending and flipped single-diagonal photonic cascades,
  the transpose-passthrough identity `(C * Qᵀ)ᵀ = Q * Cᵀ`, and shared SVD/bidiagonalization
  iterate carriers.

## Source correspondence

* `main.tex` (`arXiv:2602.18950v2`):
  - Introduction (lines 236–240) and Section 1.2 (lines 272–276): `IsSVDRep`, `IsSVDRep.pinv_eq`,
    `IsSVDRep.pinv_eq_rectDiagMatrix`, `isMoorePenroseInverse_of_unitary_mul`,
    `isMoorePenroseInverse_unitaryFullSVD`, `reckClementsMZICount`, `reckClementsMZICount_eq`.
  - Section 1.3 (Notation, lines 307–336): `spectralNorm_eq_sSup_unit_sphere`, `givensRot`,
    `givensRot_submatrix_pair`, `givensHat`, `givensHat_submatrix_pair`,
    `givensHat_mulVec_annihilate`, `givensHat_mulVec_ne_zero_of_pivot_zero`.
  - Section 2.1 (SVD via alternating QR decomposition, lines 359, 387–393, 406–407, 426–429):
    `diagPart`, `absDiagPart`, `signFlipDiag`, `offDiagMaxNorm`,
    `isRectDiagonal_iff_upper_and_lower`, `isLowerTrapezoidal_transpose_iff`, `QRSVDIterate`,
    `ocDescendingDiag`, `ocFlippedCascade`, `ocPassTranspose`.
  - Section 2.2 (Optimizing GRK-SVD for our hybrid system, lines 455–462): `BidiagResult`.
-/

public section

open scoped Matrix NNReal

namespace Papers.arxiv_2602_18950

/-! ### 1. Matrix operator norm on the Euclidean unit sphere -/

/-- The Euclidean operator norm `A.spectralNorm` of a matrix `A : Matrix (Fin m) (Fin d) ℝ`
equals `sup_{‖z‖₂ = 1} ‖A z‖₂` (totalized cleanly as `0` when `d = 0` via `Real.sSup_empty`). -/
theorem spectralNorm_eq_sSup_unit_sphere {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    A.spectralNorm =
      sSup ((fun z : EuclideanSpace ℝ (Fin d) ↦ ‖A.toEuclideanLin z‖) '' Metric.sphere 0 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ := by
      ext z
      rw [Subsingleton.elim z 0]
      simp
    rw [hsphere, Set.image_empty, Real.sSup_empty, Matrix.spectralNorm_def]
    exact le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun z ↦ by
        rw [Subsingleton.elim z 0]
        simp)
      (norm_nonneg _)
  · let T := LinearMap.toContinuousLinearMap A.toEuclideanLin
    rw [Matrix.spectralNorm_def]
    let z₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hz₀ : z₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simp [z₀]
    have hne : ((fun z : EuclideanSpace ℝ (Fin d) ↦ ‖T z‖) '' Metric.sphere 0 1).Nonempty :=
      ⟨‖T z₀‖, z₀, hz₀, rfl⟩
    have hbdd : BddAbove ((fun z : EuclideanSpace ℝ (Fin d) ↦ ‖T z‖) '' Metric.sphere 0 1) := by
      refine ⟨‖T‖, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hzn : ‖z‖ = 1 := by simpa using hz
      have hle := T.le_opNorm z
      rwa [hzn, mul_one] at hle
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound T
        (le_trans (norm_nonneg (T z₀)) (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)) fun z ↦ ?_
      by_cases hz : z = 0
      · simp [hz]
      · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        let u : EuclideanSpace ℝ (Fin d) := (‖z‖⁻¹ : ℝ) • z
        have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hzn.ne']
        have hle : ‖T u‖ ≤
            sSup ((fun w : EuclideanSpace ℝ (Fin d) ↦ ‖T w‖) '' Metric.sphere 0 1) :=
          le_csSup hbdd ⟨u, hu, rfl⟩
        have hTu : ‖T u‖ = ‖z‖⁻¹ * ‖T z‖ := by simp [u, map_smul, norm_smul]
        rw [hTu] at hle
        have hmul := mul_le_mul_of_nonneg_right hle hzn.le
        have hcancel : ‖z‖⁻¹ * ‖T z‖ * ‖z‖ = ‖T z‖ := by field_simp
        rwa [hcancel] at hmul
    · refine csSup_le hne ?_
      rintro _ ⟨z, hz, rfl⟩
      have hzn : ‖z‖ = 1 := by simpa using hz
      have hle := T.le_opNorm z
      rwa [hzn, mul_one] at hle

/-! ### 2. Planar Givens rotations and tangent parameterization -/

/-- Planar Givens rotation matrix `G_{i,j}^n(θ)` in `ℝ^{n × n}` acting on coordinates `(i, j)` by
`[[cos θ, -sin θ], [sin θ, cos θ]]` and as the identity elsewhere, constructed directly via
`Matrix.givensMatrix`. -/
noncomputable def givensRot (n : ℕ) (i j : Fin n) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.givensMatrix i j (Real.cos θ) (-Real.sin θ)

/-- Definitional formula for `givensRot`. -/
theorem givensRot_def (n : ℕ) (i j : Fin n) (θ : ℝ) :
    givensRot n i j θ = Matrix.givensMatrix i j (Real.cos θ) (-Real.sin θ) := by rfl

@[simp, grind =]
theorem givensRot_apply_ii (n : ℕ) (i j : Fin n) (θ : ℝ) :
    givensRot n i j θ i i = Real.cos θ := by
  simp [givensRot]

@[simp, grind =]
theorem givensRot_apply_ij {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    givensRot n i j θ i j = -Real.sin θ := by
  simp [givensRot, hij]

@[simp, grind =]
theorem givensRot_apply_ji {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    givensRot n i j θ j i = Real.sin θ := by
  simp [givensRot, hij]

@[simp, grind =]
theorem givensRot_apply_jj {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    givensRot n i j θ j j = Real.cos θ := by
  simp [givensRot, hij]

@[simp, grind =]
theorem givensRot_apply_of_ne_row {n : ℕ} {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j)
    (θ : ℝ) (l : Fin n) :
    givensRot n i j θ k l = if k = l then 1 else 0 := by
  simp [givensRot, hki, hkj]

@[simp, grind =]
theorem givensRot_apply_of_ne_col {n : ℕ} {i j l : Fin n} (hli : l ≠ i) (hlj : l ≠ j)
    (θ : ℝ) (k : Fin n) :
    givensRot n i j θ k l = if k = l then 1 else 0 := by
  simp [givensRot, hli, hlj]

@[simp]
theorem givensRot_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    givensRot n i j 0 = 1 := by
  ext a b
  simp only [givensRot, Matrix.givensMatrix_def, Matrix.of_apply, Real.cos_zero, Real.sin_zero,
    neg_zero, star_trivial, Matrix.one_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j
  all_goals subst_vars; simp_all [eq_comm]

/-- Transposing a planar Givens rotation negates its rotation angle. -/
@[simp]
theorem givensRot_transpose {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    (givensRot n i j θ)ᵀ = givensRot n i j (-θ) := by
  ext a b
  simp only [Matrix.transpose_apply, givensRot, Matrix.givensMatrix_def, Matrix.of_apply,
    Real.cos_neg, Real.sin_neg, star_trivial, neg_neg]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j
  all_goals subst_vars; simp_all [eq_comm]

/-- Every planar Givens rotation with `i ≠ j` lies in the real orthogonal group. -/
theorem givensRot_mem_orthogonalGroup {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    givensRot n i j θ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  have hcs : ‖Real.cos θ‖ ^ 2 + ‖-Real.sin θ‖ ^ 2 = 1 := by
    simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  exact Matrix.givensMatrix_mem_unitaryGroup hij hcs

/-- Every planar Givens rotation with `i ≠ j` has determinant `1`. -/
@[simp]
theorem det_givensRot {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    (givensRot n i j θ).det = 1 := by
  have hcs : ‖Real.cos θ‖ ^ 2 + ‖-Real.sin θ‖ ^ 2 = 1 := by
    simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  exact Matrix.det_givensMatrix hij hcs

/-- Algebraic `2 × 2` principal submatrix identity for `G_{i,j}^n(θ)`: restricting to `(i, j)`
yields `[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
theorem givensRot_submatrix_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    (givensRot n i j θ).submatrix ![i, j] ![i, j] =
      Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hij]

/-- Tangent-parameterized Givens rotation `Ĝ_{i,j}^n(r) := G_{i,j}^n(arctan r)`. -/
noncomputable def givensHat (n : ℕ) (i j : Fin n) (r : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  givensRot n i j (Real.arctan r)

/-- Definitional formula for `givensHat`. -/
theorem givensHat_def (n : ℕ) (i j : Fin n) (r : ℝ) :
    givensHat n i j r = givensRot n i j (Real.arctan r) := by rfl

@[simp, grind =]
theorem givensHat_apply_ii (n : ℕ) (i j : Fin n) (r : ℝ) :
    givensHat n i j r i i = 1 / Real.sqrt (1 + r ^ 2) := by
  simp [givensHat, Real.cos_arctan]

@[simp, grind =]
theorem givensHat_apply_ij {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) :
    givensHat n i j r i j = -(r / Real.sqrt (1 + r ^ 2)) := by
  simp [givensHat, hij, Real.sin_arctan]

@[simp, grind =]
theorem givensHat_apply_ji {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) :
    givensHat n i j r j i = r / Real.sqrt (1 + r ^ 2) := by
  simp [givensHat, hij, Real.sin_arctan]

@[simp, grind =]
theorem givensHat_apply_jj {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) :
    givensHat n i j r j j = 1 / Real.sqrt (1 + r ^ 2) := by
  simp [givensHat, hij, Real.cos_arctan]

@[simp, grind =]
theorem givensHat_apply_of_ne_row {n : ℕ} {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j)
    (r : ℝ) (l : Fin n) :
    givensHat n i j r k l = if k = l then 1 else 0 := by
  simp [givensHat, hki, hkj]

@[simp, grind =]
theorem givensHat_apply_of_ne_col {n : ℕ} {i j l : Fin n} (hli : l ≠ i) (hlj : l ≠ j)
    (r : ℝ) (k : Fin n) :
    givensHat n i j r k l = if k = l then 1 else 0 := by
  simp [givensHat, hli, hlj]

@[simp]
theorem givensHat_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    givensHat n i j 0 = 1 := by
  simp [givensHat, hij]

/-- Transposing `Ĝ_{i,j}^n(r)` negates the tangent parameter `r`. -/
@[simp]
theorem givensHat_transpose {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) :
    (givensHat n i j r)ᵀ = givensHat n i j (-r) := by
  rw [givensHat, givensRot_transpose hij, ← Real.arctan_neg, ← givensHat]

/-- Every tangent-parameterized Givens rotation with `i ≠ j` lies in `orthogonalGroup`. -/
theorem givensHat_mem_orthogonalGroup {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) :
    givensHat n i j r ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  givensRot_mem_orthogonalGroup hij (Real.arctan r)

/-- Left orthogonality `(Ĝ_{i,j}^n(r))ᵀ * Ĝ_{i,j}^n(r) = 1` for `i ≠ j`. -/
theorem givensHat_transpose_mul_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) :
    (givensHat n i j r)ᵀ * givensHat n i j r = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff'.mp (givensHat_mem_orthogonalGroup hij r))

/-- Right orthogonality `Ĝ_{i,j}^n(r) * (Ĝ_{i,j}^n(r))ᵀ = 1` for `i ≠ j`. -/
theorem givensHat_mul_transpose_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) :
    givensHat n i j r * (givensHat n i j r)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff.mp (givensHat_mem_orthogonalGroup hij r))

@[simp]
theorem givensHat_neg_mul_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) :
    givensHat n i j (-r) * givensHat n i j r = 1 := by
  rw [← givensHat_transpose hij, givensHat_transpose_mul_self hij]

@[simp]
theorem givensHat_mul_neg_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) :
    givensHat n i j r * givensHat n i j (-r) = 1 := by
  rw [← givensHat_transpose hij, givensHat_mul_transpose_self hij]

@[simp]
theorem det_givensHat {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) :
    (givensHat n i j r).det = 1 :=
  det_givensRot hij (Real.arctan r)

/-- Algebraic `2 × 2` principal submatrix identity for `Ĝ_{i,j}^n(r)`: restricting to `(i, j)`
yields `(1 / √(1 + r²)) • [[1, -r], [r, 1]]` without evaluating trigonometric functions. -/
theorem givensHat_submatrix_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) :
    (givensHat n i j r).submatrix ![i, j] ![i, j] =
      (1 / Real.sqrt (1 + r ^ 2)) • Matrix.of ![![1, -r], ![r, 1]] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hij, div_eq_inv_mul, mul_comm]

/-- Explicit action of `givensHat n i j r` on any vector `x : Fin n → ℝ`. -/
theorem givensHat_mulVec_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) (x : Fin n → ℝ)
    (k : Fin n) :
    (givensHat n i j r *ᵥ x) k =
      if k = i then (x i - r * x j) / Real.sqrt (1 + r ^ 2)
      else if k = j then (r * x i + x j) / Real.sqrt (1 + r ^ 2)
      else x k := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hki : k = i
  · subst hki
    have hsum : ∑ l : Fin n, givensHat n k j r k l * x l =
        givensHat n k j r k k * x k + givensHat n k j r k j * x j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ l ∈ (Finset.univ.erase k).erase j, givensHat n k j r k l * x l = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hlk : l ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [givensHat_apply_of_ne_col hlk hlj, hlk.symm]
      rw [hrest, add_zero]
    rw [hsum, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, givensHat_apply_ii,
      givensHat_apply_ij hij]
    ring
  · by_cases hkj : k = j
    · subst hkj
      have hsum : ∑ l : Fin n, givensHat n i k r k l * x l =
          givensHat n i k r k i * x i + givensHat n i k r k k * x k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ k⟩)]
        have hrest : ∑ l ∈ (Finset.univ.erase i).erase k, givensHat n i k r k l * x l = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
          have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [givensHat_apply_of_ne_col hli hlk, hlk.symm]
        rw [hrest, add_zero]
      rw [hsum, ite_eq_right_iff.mpr fun h ↦ absurd h hij.symm,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, givensHat_apply_ji hij,
        givensHat_apply_jj hij]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hki,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkj, Finset.sum_eq_single k]
      · simp [givensHat_apply_of_ne_row hki hkj]
      · intro l _ hlk; simp [givensHat_apply_of_ne_row hki hkj, hlk.symm]
      · intro h; exact absurd (Finset.mem_univ k) h

/-- Choosing the tangent ratio `r = -x j / x i` when `x i ≠ 0` annihilates coordinate `j` and
updates coordinate `i` to `(x i - r * x j) / √(1 + r²)`. -/
theorem givensHat_mulVec_annihilate {n : ℕ} {i j : Fin n} (hij : i ≠ j) {x : Fin n → ℝ}
    (hxi : x i ≠ 0) :
    let r := -x j / x i
    (givensHat n i j r *ᵥ x) j = 0 ∧
      (givensHat n i j r *ᵥ x) i = (x i - r * x j) / Real.sqrt (1 + r ^ 2) := by
  intro r
  refine ⟨?_, ?_⟩
  · rw [givensHat_mulVec_apply hij, ite_eq_right_iff.mpr fun h ↦ absurd h hij.symm,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hnum : r * x i + x j = 0 := by
      dsimp [r]; field_simp
      ring
    rw [hnum, zero_div]
  · rw [givensHat_mulVec_apply hij, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- When `x i = 0` and `x j ≠ 0`, no finite tangent parameter `r : ℝ` can annihilate `x j` via
`givensHat n i j r`, whereas `givensRot n i j (-π / 2)` annihilates `x j`. -/
theorem givensHat_mulVec_ne_zero_of_pivot_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {x : Fin n → ℝ} (hxi : x i = 0) (hxj : x j ≠ 0) :
    (∀ r : ℝ, (givensHat n i j r *ᵥ x) j ≠ 0) ∧
      (givensRot n i j (-Real.pi / 2) *ᵥ x) j = 0 := by
  refine ⟨fun r ↦ ?_, ?_⟩
  · rw [givensHat_mulVec_apply hij, ite_eq_right_iff.mpr fun h ↦ absurd h hij.symm,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hxi, mul_zero, zero_add]
    have hpos : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact div_ne_zero hxj hpos.ne'
  · rw [Matrix.mulVec, dotProduct]
    have hsum : ∑ l : Fin n, givensRot n i j (-Real.pi / 2) j l * x l =
        givensRot n i j (-Real.pi / 2) j i * x i +
          givensRot n i j (-Real.pi / 2) j j * x j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ l ∈ (Finset.univ.erase i).erase j,
          givensRot n i j (-Real.pi / 2) j l * x l = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [givensRot_apply_of_ne_col hli hlj, hlj.symm]
      rw [hrest, add_zero]
    rw [hsum, hxi, mul_zero, zero_add, givensRot_apply_jj hij, neg_div, Real.cos_neg,
      Real.cos_pi_div_two, zero_mul]

/-! ### 3. Rectangular trapezoidal and diagonal matrices, SVD representations, and pseudoinverse -/

/-- Real transpose characterization of lower trapezoidality: `Aᵀ` is lower trapezoidal iff `A` is
upper trapezoidal. -/
theorem isLowerTrapezoidal_transpose_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    Aᵀ.IsLowerTrapezoidal ↔ A.IsUpperTrapezoidal := by
  simpa using (Matrix.isLowerTrapezoidal_conjTranspose_iff (A := A))

/-- A rectangular matrix `S : Matrix (Fin m) (Fin n) ℝ` is *rectangularly diagonal* if all
off-diagonal entries `(i : ℕ) ≠ (j : ℕ)` vanish. -/
def IsRectDiagonal {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ ⦃i : Fin m⦄ ⦃j : Fin n⦄, (i : ℕ) ≠ (j : ℕ) → S i j = 0

/-- Definitional characterization of `IsRectDiagonal`. -/
theorem isRectDiagonal_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    IsRectDiagonal S ↔ ∀ ⦃i : Fin m⦄ ⦃j : Fin n⦄, (i : ℕ) ≠ (j : ℕ) → S i j = 0 := by rfl

@[grind =]
theorem isRectDiagonal_iff {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} :
    IsRectDiagonal S ↔ ∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) → S i j = 0 := by rfl

/-- A rectangular matrix is diagonal if and only if it is simultaneously upper trapezoidal and
lower trapezoidal. -/
theorem isRectDiagonal_iff_upper_and_lower {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} :
    IsRectDiagonal S ↔ S.IsUpperTrapezoidal ∧ S.IsLowerTrapezoidal := by
  rw [isRectDiagonal_iff, Matrix.isUpperTrapezoidal_iff, Matrix.isLowerTrapezoidal_iff]
  refine ⟨fun h ↦ ⟨fun i j hij ↦ h i j (Nat.ne_of_gt hij), fun i j hij ↦ h i j (Nat.ne_of_lt hij)⟩,
    fun ⟨hu, hl⟩ i j hij ↦ ?_⟩
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact hl i j hlt
  · exact hu i j hgt

@[simp]
theorem isRectDiagonal_rectDiagMatrix {m n : ℕ} (σ : Fin (min m n) → ℝ) :
    IsRectDiagonal (Matrix.rectDiagMatrix σ) := by
  intro i j hij
  simp [Matrix.rectDiagMatrix_apply, hij]

/-- Every rectangularly diagonal matrix `S` equals `Matrix.rectDiagMatrix` applied to its main
diagonal vector. -/
theorem IsRectDiagonal.eq_rectDiagMatrix {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hS : IsRectDiagonal S) :
    S = Matrix.rectDiagMatrix (fun k : Fin (min m n) ↦
      S ⟨k, lt_of_lt_of_le k.2 (min_le_left m n)⟩ ⟨k, lt_of_lt_of_le k.2 (min_le_right m n)⟩) := by
  ext i j
  rw [Matrix.rectDiagMatrix_apply]
  split_ifs with hij
  · exact congrArg₂ S rfl (Fin.ext hij.symm)
  · exact hS hij

/-- Diagonal projection retaining main-diagonal entries `(i : ℕ) = (j : ℕ)` and zeroing
off-diagonal entries. -/
def diagPart {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = (j : ℕ) then A i j else 0

/-- Definitional formula for `diagPart`. -/
theorem diagPart_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    diagPart A =
      Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = (j : ℕ) then A i j else 0 := by rfl

@[simp, grind =]
theorem diagPart_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    diagPart A i j = if (i : ℕ) = (j : ℕ) then A i j else 0 := by rfl

@[simp]
theorem isRectDiagonal_diagPart {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsRectDiagonal (diagPart A) := by
  rw [isRectDiagonal_iff]
  intro i j hij
  simp [hij]

/-- Diagonal projection retaining `|B i j|` on main-diagonal entries `(i : ℕ) = (j : ℕ)` and
zeroing off-diagonal entries. -/
noncomputable def absDiagPart {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = (j : ℕ) then |B i j| else 0

/-- Definitional formula for `absDiagPart`. -/
theorem absDiagPart_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    absDiagPart B =
      Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = (j : ℕ) then |B i j| else 0 := by
  rfl

@[simp, grind =]
theorem absDiagPart_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    absDiagPart B i j = if (i : ℕ) = (j : ℕ) then |B i j| else 0 := by rfl

@[simp]
theorem isRectDiagonal_absDiagPart {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    IsRectDiagonal (absDiagPart B) := by
  rw [isRectDiagonal_iff]
  intro i j hij
  simp [hij]

/-- Every main-diagonal entry `(i : ℕ) = (j : ℕ)` of `absDiagPart B` is nonnegative. -/
theorem absDiagPart_diag_nonneg {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) (hij : (i : ℕ) = (j : ℕ)) :
    0 ≤ absDiagPart B i j := by
  simp [hij]

/-- Diagonal sign-normalization matrix in `O(m)` with `(i, i)` entry `-1` when `(i : ℕ) < n`
and `B i ⟨i, _⟩ < 0`, and `1` otherwise, satisfying
`signFlipDiag B * absDiagPart B = diagPart B`. -/
noncomputable def signFlipDiag {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i : Fin m ↦
    if h : (i : ℕ) < n then (if B i ⟨i, h⟩ < 0 then -1 else 1) else 1

/-- Definitional formula for `signFlipDiag`. -/
theorem signFlipDiag_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    signFlipDiag B = Matrix.diagonal fun i : Fin m ↦
      if h : (i : ℕ) < n then (if B i ⟨i, h⟩ < 0 then -1 else 1) else 1 := by rfl

@[simp, grind =]
theorem signFlipDiag_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (i j : Fin m) :
    signFlipDiag B i j =
      if i = j then
        (if h : (i : ℕ) < n then (if B i ⟨i, h⟩ < 0 then -1 else 1) else 1)
      else 0 := by
  simp [signFlipDiag, Matrix.diagonal_apply]

/-- Every sign-normalization matrix `signFlipDiag B` lies in `Matrix.orthogonalGroup (Fin m) ℝ`.
-/
theorem signFlipDiag_mem_orthogonalGroup {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    signFlipDiag B ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, signFlipDiag_def, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  split_ifs <;> norm_num

/-- Left-multiplying `absDiagPart B` by `signFlipDiag B` recovers `diagPart B`. -/
@[simp]
theorem signFlipDiag_mul_absDiagPart_eq_diagPart {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    signFlipDiag B * absDiagPart B = diagPart B := by
  ext i j
  rw [signFlipDiag_def, Matrix.diagonal_mul, absDiagPart_apply, diagPart_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · have hin : (i : ℕ) < n := hij ▸ j.2
    rw [ite_eq_left hij, ite_eq_left hij, dite_eq_left hin]
    have hBij : B i ⟨i, hin⟩ = B i j := congrArg (B i) (Fin.ext hij)
    rw [hBij]
    by_cases hneg : B i j < 0
    · rw [ite_eq_left hneg, abs_of_neg hneg]; ring
    · rw [ite_eq_right hneg, abs_of_nonneg (not_lt.mp hneg), one_mul]
  · simp [hij]

/-- Entrywise maximum off-diagonal magnitude `‖A - diagPart A‖_∞`, totalized cleanly as `0` when
`m = 0` or `n = 0` via `ℝ≥0` supremum. -/
noncomputable def offDiagMaxNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  NNReal.toReal ((Finset.univ : Finset (Fin m × Fin n)).sup
    (fun p ↦ ‖A p.1 p.2 - diagPart A p.1 p.2‖₊))

/-- Definitional formula for `offDiagMaxNorm`. -/
theorem offDiagMaxNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    offDiagMaxNorm A =
      NNReal.toReal ((Finset.univ : Finset (Fin m × Fin n)).sup
        (fun p ↦ ‖A p.1 p.2 - diagPart A p.1 p.2‖₊)) := by rfl

/-- Nonnegativity of `offDiagMaxNorm A`. -/
theorem offDiagMaxNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ offDiagMaxNorm A := by
  rw [offDiagMaxNorm_def]
  exact NNReal.coe_nonneg _

/-- Entrywise bound `|A i j - diagPart A i j| ≤ offDiagMaxNorm A`. -/
theorem abs_sub_diagPart_le_offDiagMaxNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    |A i j - diagPart A i j| ≤ offDiagMaxNorm A := by
  rw [offDiagMaxNorm_def]
  have hle : (‖A i j - diagPart A i j‖₊ : ℝ≥0) ≤
      (Finset.univ : Finset (Fin m × Fin n)).sup fun p ↦
        (‖A p.1 p.2 - diagPart A p.1 p.2‖₊ : ℝ≥0) :=
    Finset.le_sup (f := fun p : Fin m × Fin n ↦ (‖A p.1 p.2 - diagPart A p.1 p.2‖₊ : ℝ≥0))
      (Finset.mem_univ (i, j))
  exact_mod_cast hle

/-- Characterization of `offDiagMaxNorm A ≤ δ` for `0 ≤ δ` as a uniform bound on off-diagonal
entries. -/
theorem offDiagMaxNorm_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {δ : ℝ} (hδ : 0 ≤ δ) :
    offDiagMaxNorm A ≤ δ ↔
      ∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) → |A i j| ≤ δ := by
  lift δ to ℝ≥0 using hδ
  rw [offDiagMaxNorm_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h ⟨i, j⟩ _ ↦ ?_⟩
  · have hp := h (i, j) (Finset.mem_univ _)
    have hpR : |A i j - diagPart A i j| ≤ (δ : ℝ) := by exact_mod_cast hp
    simpa [diagPart, hij] using hpR
  · by_cases hij : (i : ℕ) = (j : ℕ)
    · simp [diagPart, hij]
    · have hpR : |A i j - diagPart A i j| ≤ (δ : ℝ) := by simpa [diagPart, hij] using h i j hij
      exact_mod_cast hpR

@[simp]
theorem offDiagMaxNorm_eq_zero_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    offDiagMaxNorm A = 0 ↔ IsRectDiagonal A := by
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ?_⟩
  · have hle := (offDiagMaxNorm_le_iff (le_refl 0)).mp h.le i j hij
    exact abs_nonpos_iff.mp hle
  · exact le_antisymm ((offDiagMaxNorm_le_iff (le_refl 0)).mpr fun i j hij ↦ by simp [h hij])
       (offDiagMaxNorm_nonneg A)

/-- Spectral-norm approximation bound for truncating off-diagonal entries of `A`. -/
theorem spectralNorm_sub_diagPart_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A - diagPart A).spectralNorm ≤ Real.sqrt (m * n) * offDiagMaxNorm A := by
  calc (A - diagPart A).spectralNorm
      ≤ Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A - diagPart A) i j ^ 2) := by
        rw [Matrix.spectralNorm_def]; exact Matrix.l2_opNorm_le_sqrt_sum_sq_entries (A - diagPart A)
    _ ≤ Real.sqrt (∑ _i : Fin m, ∑ _j : Fin n, offDiagMaxNorm A ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
        have habs := abs_sub_diagPart_le_offDiagMaxNorm A i j
        have hsq : |A i j - diagPart A i j| ^ 2 ≤ offDiagMaxNorm A ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa [Matrix.sub_apply, sq_abs] using hsq
    _ = Real.sqrt ((m : ℝ) * (n : ℝ) * offDiagMaxNorm A ^ 2) := by simp [mul_assoc]
    _ = Real.sqrt (m * n) * offDiagMaxNorm A := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (offDiagMaxNorm_nonneg A)]

/-- Unordered orthogonal singular value decomposition representation `A = U * S * Vᵀ` with
`U ∈ O(m)`, `V ∈ O(n)`, `S` rectangularly diagonal, and nonnegative main diagonal. -/
def IsSVDRep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (S : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
    IsRectDiagonal S ∧
    (∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ S i j) ∧
    A = U * S * Vᵀ

/-- Definitional characterization of `IsSVDRep`. -/
theorem isSVDRep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (S : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    IsSVDRep A U S V ↔
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        IsRectDiagonal S ∧
        (∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ S i j) ∧
        A = U * S * Vᵀ := by rfl

@[grind =]
theorem isSVDRep_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} :
    IsSVDRep A U S V ↔
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        IsRectDiagonal S ∧
        (∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ S i j) ∧
        A = U * S * Vᵀ := by rfl

/-- Every ordered `Matrix.FullSVD.IsFullSVD` induces an `IsSVDRep`. -/
theorem IsSVDRep.of_isFullSVD {m n : ℕ} {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsFullSVD A) :
    IsSVDRep A D.U D.sigmaMatrix D.V := by
  rw [Matrix.FullSVD.isFullSVD_iff] at hD
  rcases hD with ⟨hU, hV, hs, _, hA⟩
  rw [Matrix.FullSVD.eval_def] at hA
  refine ⟨hU, hV, fun i j hij ↦ ?_, fun i j hij ↦ ?_, hA⟩
  · simp [Matrix.FullSVD.sigmaMatrix_apply, hij]
  · simp [Matrix.FullSVD.sigmaMatrix_apply, hij, hs]

/-- Moore–Penrose pseudoinverse formula `A† = V * S† * Uᵀ` for any orthogonal SVD representation
`A = U * S * Vᵀ`, proved on canonical `Matrix.pinv`. -/
theorem IsSVDRep.pinv_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVDRep A U S V) :
    A.pinv = V * S.pinv * Uᵀ := by
  rcases h with ⟨hU, hV, _, _, rfl⟩
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hVtV : Vᵀ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  symm
  refine Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (U * S * Vᵀ) * (V * S.pinv * Uᵀ) * (U * S * Vᵀ)
        = U * (S * (Vᵀ * V) * S.pinv * (Uᵀ * U) * S) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (S * S.pinv * S) * Vᵀ := by rw [hVtV, hUtU, Matrix.mul_one, Matrix.mul_one]
      _ = U * S * Vᵀ := by rw [Matrix.mul_pinv_mul_self, Matrix.mul_assoc]
  · calc (V * S.pinv * Uᵀ) * (U * S * Vᵀ) * (V * S.pinv * Uᵀ)
        = V * (S.pinv * (Uᵀ * U) * S * (Vᵀ * V) * S.pinv) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (S.pinv * S * S.pinv) * Uᵀ := by rw [hUtU, hVtV, Matrix.mul_one, Matrix.mul_one]
      _ = V * S.pinv * Uᵀ := by rw [Matrix.pinv_mul_self_mul_pinv, Matrix.mul_assoc]
  · have hsimp : (U * S * Vᵀ) * (V * S.pinv * Uᵀ) = U * (S * S.pinv) * Uᵀ := by
      calc (U * S * Vᵀ) * (V * S.pinv * Uᵀ)
          = U * (S * (Vᵀ * V) * S.pinv) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (S * S.pinv) * Uᵀ := by rw [hVtV, Matrix.mul_one]
    rw [hsimp, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hH : (S * S.pinv)ᵀ = S * S.pinv := by
      simpa [Matrix.IsHermitian] using Matrix.isHermitian_mul_pinv S
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH,
      ← Matrix.mul_assoc]
  · have hsimp : (V * S.pinv * Uᵀ) * (U * S * Vᵀ) = V * (S.pinv * S) * Vᵀ := by
      calc (V * S.pinv * Uᵀ) * (U * S * Vᵀ)
          = V * (S.pinv * (Uᵀ * U) * S) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * (S.pinv * S) * Vᵀ := by rw [hUtU, Matrix.mul_one]
    rw [hsimp, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hH : (S.pinv * S)ᵀ = S.pinv * S := by
      simpa [Matrix.IsHermitian] using Matrix.isHermitian_pinv_mul S
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH,
      ← Matrix.mul_assoc]

/-- Closed-form Moore–Penrose pseudoinverse of a real rectangular diagonal matrix
`Matrix.rectDiagMatrix σ`. -/
@[simp]
theorem pinv_rectDiagMatrix {m n : ℕ} (σ : Fin (min m n) → ℝ) :
    (Matrix.rectDiagMatrix σ).pinv =
      Matrix.rectDiagMatrix (fun k ↦ (σ (Fin.cast (min_comm n m) k))⁻¹) := by
  let S : Matrix (Fin m) (Fin n) ℝ := Matrix.rectDiagMatrix σ
  let G : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.rectDiagMatrix (fun k ↦ (σ (Fin.cast (min_comm n m) k))⁻¹)
  have hSG : S * G = Matrix.diagonal (fun i : Fin m ↦
      if h : (i : ℕ) < min m n then σ ⟨i, h⟩ * (σ ⟨i, h⟩)⁻¹ else 0) := by
    ext i k
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl]
      by_cases h : (i : ℕ) < min m n
      · rw [dite_eq_left h]
        let j₀ : Fin n := ⟨i, lt_of_lt_of_le h (min_le_right m n)⟩
        rw [Finset.sum_eq_single j₀]
        · dsimp [S, G, j₀]
          rw [dite_eq_left rfl, dite_eq_left rfl]
        · intro j _ hj
          have hne : (i : ℕ) ≠ (j : ℕ) := fun heq ↦ hj (Fin.ext heq.symm)
          simp [S, Matrix.rectDiagMatrix_apply, hne]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
      · rw [dite_eq_right h, Finset.sum_eq_zero]
        intro j _
        have hn : ¬ (i : ℕ) < n := fun hn' ↦ h (lt_min i.2 hn')
        have hne : (i : ℕ) ≠ (j : ℕ) := fun heq ↦ hn (heq ▸ j.2)
        simp [S, Matrix.rectDiagMatrix_apply, hne]
    · rw [ite_eq_right hik, Finset.sum_eq_zero]
      intro j _
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hjk : (j : ℕ) ≠ (k : ℕ) := fun heq ↦ hik (Fin.ext (hij.trans heq))
        simp [G, Matrix.rectDiagMatrix_apply, hjk]
      · simp [S, Matrix.rectDiagMatrix_apply, hij]
  have hGS : G * S = Matrix.diagonal (fun j : Fin n ↦
      if h : (j : ℕ) < min m n then (σ ⟨j, h⟩)⁻¹ * σ ⟨j, h⟩ else 0) := by
    ext j l
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hjl : j = l
    · subst hjl
      rw [ite_eq_left rfl]
      by_cases h : (j : ℕ) < min m n
      · rw [dite_eq_left h]
        let i₀ : Fin m := ⟨j, lt_of_lt_of_le h (min_le_left m n)⟩
        rw [Finset.sum_eq_single i₀]
        · dsimp [S, G, i₀]
          rw [dite_eq_left rfl, dite_eq_left rfl]
        · intro i _ hi
          have hne : (j : ℕ) ≠ (i : ℕ) := fun heq ↦ hi (Fin.ext heq.symm)
          simp [G, Matrix.rectDiagMatrix_apply, hne]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      · rw [dite_eq_right h, Finset.sum_eq_zero]
        intro i _
        have hm : ¬ (j : ℕ) < m := fun hm' ↦ h (lt_min hm' j.2)
        have hne : (j : ℕ) ≠ (i : ℕ) := fun heq ↦ hm (heq ▸ i.2)
        simp [G, Matrix.rectDiagMatrix_apply, hne]
    · rw [ite_eq_right hjl, Finset.sum_eq_zero]
      intro i _
      by_cases hji : (j : ℕ) = (i : ℕ)
      · have hil : (i : ℕ) ≠ (l : ℕ) := fun heq ↦ hjl (Fin.ext (hji.trans heq))
        simp [S, Matrix.rectDiagMatrix_apply, hil]
      · simp [G, Matrix.rectDiagMatrix_apply, hji]
  symm
  refine Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hSG]
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hmin : (i : ℕ) < min m n := Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩
      rw [dite_eq_left hmin]
      dsimp [S]
      rw [dite_eq_left hij]
      by_cases h0 : σ ⟨i, hmin⟩ = 0 <;> simp [h0]
    · rw [Matrix.rectDiagMatrix_apply, dite_eq_right hij, mul_zero]
  · rw [hGS]
    ext j i
    rw [Matrix.diagonal_mul]
    by_cases hji : (j : ℕ) = (i : ℕ)
    · have hmin : (j : ℕ) < min m n := Nat.lt_min.2 ⟨hji ▸ i.2, j.2⟩
      rw [dite_eq_left hmin]
      dsimp [G]
      rw [dite_eq_left hji]
      change (σ ⟨j, hmin⟩)⁻¹ * σ ⟨j, hmin⟩ * (σ ⟨j, hmin⟩)⁻¹ = (σ ⟨j, hmin⟩)⁻¹
      by_cases h0 : σ ⟨j, hmin⟩ = 0 <;> simp [h0]
    · rw [Matrix.rectDiagMatrix_apply, dite_eq_right hji, mul_zero]
  · rw [hSG]
    simp [Matrix.IsHermitian]
  · rw [hGS]
    simp [Matrix.IsHermitian]

/-- Closed-form Moore–Penrose pseudoinverse formula `A† = V * rectDiagMatrix (σ⁻¹) * Uᵀ` for any
`IsSVDRep A U S V`. -/
theorem IsSVDRep.pinv_eq_rectDiagMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVDRep A U S V) :
    A.pinv = V * Matrix.rectDiagMatrix (fun k : Fin (min n m) ↦
      (S ⟨k, lt_of_lt_of_le k.2 (min_le_right n m)⟩
        ⟨k, lt_of_lt_of_le k.2 (min_le_left n m)⟩)⁻¹) * Uᵀ := by
  rw [h.pinv_eq]
  conv_lhs => rw [h.2.2.1.eq_rectDiagMatrix, pinv_rectDiagMatrix]
  rfl

private def extendPerm {r d : ℕ} (hrd : r ≤ d) (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin d) where
  toFun i := if h : (i : ℕ) < r then ⟨σ ⟨i, h⟩, lt_of_lt_of_le (σ ⟨i, h⟩).2 hrd⟩ else i
  invFun i := if h : (i : ℕ) < r then ⟨σ.symm ⟨i, h⟩, lt_of_lt_of_le (σ.symm ⟨i, h⟩).2 hrd⟩ else i
  left_inv i := by
    by_cases h : (i : ℕ) < r
    · simp [h]
    · simp [h]
  right_inv i := by
    by_cases h : (i : ℕ) < r
    · simp [h]
    · simp [h]

private lemma extendPerm_apply_lt {r d : ℕ} (hrd : r ≤ d) (σ : Equiv.Perm (Fin r))
    {i : Fin d} (hi : (i : ℕ) < r) :
    extendPerm hrd σ i = ⟨σ ⟨i, hi⟩, lt_of_lt_of_le (σ ⟨i, hi⟩).2 hrd⟩ :=
  dite_eq_left hi

private lemma extendPerm_apply_not_lt {r d : ℕ} (hrd : r ≤ d) (σ : Equiv.Perm (Fin r))
    {i : Fin d} (hi : ¬ (i : ℕ) < r) :
    extendPerm hrd σ i = i :=
  dite_eq_right hi

private lemma extendPerm_lt_iff {r d : ℕ} (hrd : r ≤ d) (σ : Equiv.Perm (Fin r)) (i : Fin d) :
    (extendPerm hrd σ i : ℕ) < r ↔ (i : ℕ) < r := by
  by_cases h : (i : ℕ) < r
  · rw [extendPerm_apply_lt hrd σ h]
    exact iff_of_true (σ ⟨i, h⟩).2 h
  · rw [extendPerm_apply_not_lt hrd σ h]

private lemma submatrix_id_perm_mem_orthogonalGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (p : Equiv.Perm (Fin d)) :
    U.submatrix id p ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hU ⊢
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hdot : ∑ x : Fin d, (U.submatrix id p)ᵀ i x * (U.submatrix id p) x j =
      (Uᵀ * U) (p i) (p j) := by
    rw [Matrix.mul_apply]
    rfl
  rw [hdot, hU, Matrix.one_apply]
  simp [p.apply_eq_iff_eq]

/-- Every unordered `IsSVDRep` induces an ordered `Matrix.FullSVD` by sorting the main diagonal
of `S` in nonincreasing order and applying the corresponding column permutation to `U` and `V`. -/
theorem IsSVDRep.exists_isFullSVD {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVDRep A U S V) :
    ∃ D : Matrix.FullSVD m n, D.IsFullSVD A := by
  rcases h with ⟨hU, hV, hS_diag, hS_nonneg, hA⟩
  let r := min m n
  let s₀ : Fin r → ℝ := fun k ↦
    S ⟨k, lt_of_lt_of_le k.2 (min_le_left m n)⟩ ⟨k, lt_of_lt_of_le k.2 (min_le_right m n)⟩
  let σ : Equiv.Perm (Fin r) := Tuple.sortDesc s₀
  let pU : Equiv.Perm (Fin m) := extendPerm (min_le_left m n) σ
  let pV : Equiv.Perm (Fin n) := extendPerm (min_le_right m n) σ
  let D : Matrix.FullSVD m n := ⟨U.submatrix id pU, s₀ ∘ σ, V.submatrix id pV⟩
  refine ⟨D, ?_⟩
  rw [Matrix.FullSVD.isFullSVD_iff]
  refine ⟨submatrix_id_perm_mem_orthogonalGroup hU pU,
    submatrix_id_perm_mem_orthogonalGroup hV pV,
    fun k ↦ hS_nonneg _ _ rfl, Tuple.antitone_sortDesc s₀, ?_⟩
  have hsigma : ∀ (i : Fin m) (j : Fin n), D.sigmaMatrix i j = S (pU i) (pV j) := by
    intro i j
    rw [Matrix.FullSVD.sigmaMatrix_apply]
    by_cases hij_lt : (i : ℕ) < r ∧ (j : ℕ) < r
    · rcases hij_lt with ⟨hi, hj⟩
      have hpU := extendPerm_apply_lt (min_le_left m n) σ hi
      have hpV := extendPerm_apply_lt (min_le_right m n) σ hj
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hfin : (⟨i, hi⟩ : Fin r) = ⟨j, hj⟩ := Fin.ext hij
        rw [dite_eq_left hij]
        dsimp [D, s₀]
        rw [hpU, hpV, hfin]
      · rw [dite_eq_right hij]
        symm
        refine hS_diag ?_
        intro heq
        have hval : (pU i : ℕ) = (pV j : ℕ) := heq
        rw [hpU, hpV] at hval
        exact hij (congrArg Fin.val (σ.injective (Fin.ext hval)))
    · have hij : (i : ℕ) ≠ (j : ℕ) := fun heq ↦
        hij_lt ⟨Nat.lt_min.mpr ⟨i.2, heq ▸ j.2⟩, Nat.lt_min.mpr ⟨heq ▸ i.2, j.2⟩⟩
      rw [dite_eq_right hij]
      symm
      refine hS_diag ?_
      intro heq
      have hi_not : ¬ (i : ℕ) < r := by
        intro hi
        have hpV_lt : (pV j : ℕ) < r := by
          rw [← heq]
          exact (extendPerm_lt_iff (min_le_left m n) σ i).mpr hi
        exact hij_lt ⟨hi, (extendPerm_lt_iff (min_le_right m n) σ j).mp hpV_lt⟩
      have hj_not : ¬ (j : ℕ) < r := by
        intro hj
        have hpU_lt : (pU i : ℕ) < r := by
          rw [heq]
          exact (extendPerm_lt_iff (min_le_right m n) σ j).mpr hj
        exact hij_lt ⟨(extendPerm_lt_iff (min_le_left m n) σ i).mp hpU_lt, hj⟩
      have hpU := extendPerm_apply_not_lt (min_le_left m n) σ hi_not
      have hpV := extendPerm_apply_not_lt (min_le_right m n) σ hj_not
      rw [hpU, hpV] at heq
      exact hij heq
  rw [hA, Matrix.FullSVD.eval_def]
  symm
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  change ∑ x : Fin n, (∑ y : Fin m, U a (pU y) * D.sigmaMatrix y x) * V b (pV x) =
    ∑ x : Fin n, (∑ y : Fin m, U a y * S y x) * V b x
  calc ∑ x : Fin n, (∑ y : Fin m, U a (pU y) * D.sigmaMatrix y x) * V b (pV x)
      = ∑ x : Fin n, (∑ y : Fin m, U a (pU y) * S (pU y) (pV x)) * V b (pV x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hsigma y x]
    _ = ∑ x : Fin n, (∑ y : Fin m, U a y * S y (pV x)) * V b (pV x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 1
          exact Equiv.sum_comp pU (fun y ↦ U a y * S y (pV x))
    _ = ∑ x : Fin n, (∑ y : Fin m, U a y * S y x) * V b x :=
          Equiv.sum_comp pV (fun x ↦ (∑ y : Fin m, U a y * S y x) * V b x)

/-- Moore–Penrose pseudoinverse propagation `IsMoorePenroseInverse A (V * G * Uᴴ)` under two-sided
unitary multiplication `A = U * S * Vᴴ` over `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`). -/
theorem isMoorePenroseInverse_of_unitary_mul {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {A S : Matrix (Fin m) (Fin n) 𝕜} {G : Matrix (Fin n) (Fin m) 𝕜}
    {U : Matrix.unitaryGroup (Fin m) 𝕜} {V : Matrix.unitaryGroup (Fin n) 𝕜}
    (hG : Matrix.IsMoorePenroseInverse S G)
    (hA : A = (U : Matrix (Fin m) (Fin m) 𝕜) * S * (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ) :
    Matrix.IsMoorePenroseInverse A
      ((V : Matrix (Fin n) (Fin n) 𝕜) * G * (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ) := by
  rw [hA]
  set Um : Matrix (Fin m) (Fin m) 𝕜 := U.1
  set Vm : Matrix (Fin n) (Fin n) 𝕜 := V.1
  have hUhU : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hVhV : Vmᴴ * Vm = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
  rcases Matrix.isMoorePenroseInverse_iff.mp hG with ⟨h1, h2, h3, h4⟩
  refine Matrix.isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (Um * S * Vmᴴ) * (Vm * G * Umᴴ) * (Um * S * Vmᴴ)
        = Um * (S * (Vmᴴ * Vm) * G * (Umᴴ * Um) * S) * Vmᴴ := by simp only [Matrix.mul_assoc]
      _ = Um * (S * G * S) * Vmᴴ := by rw [hVhV, hUhU, Matrix.mul_one, Matrix.mul_one]
      _ = Um * S * Vmᴴ := by rw [h1]
  · calc (Vm * G * Umᴴ) * (Um * S * Vmᴴ) * (Vm * G * Umᴴ)
        = Vm * (G * (Umᴴ * Um) * S * (Vmᴴ * Vm) * G) * Umᴴ := by simp only [Matrix.mul_assoc]
      _ = Vm * (G * S * G) * Umᴴ := by rw [hUhU, hVhV, Matrix.mul_one, Matrix.mul_one]
      _ = Vm * G * Umᴴ := by rw [h2]
  · have hsimp : (Um * S * Vmᴴ) * (Vm * G * Umᴴ) = Um * (S * G) * Umᴴ := by
      calc (Um * S * Vmᴴ) * (Vm * G * Umᴴ)
          = Um * (S * (Vmᴴ * Vm) * G) * Umᴴ := by simp only [Matrix.mul_assoc]
        _ = Um * (S * G) * Umᴴ := by rw [hVhV, Matrix.mul_one]
    rw [hsimp, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h3.eq, ← Matrix.mul_assoc]
  · have hsimp : (Vm * G * Umᴴ) * (Um * S * Vmᴴ) = Vm * (G * S) * Vmᴴ := by
      calc (Vm * G * Umᴴ) * (Um * S * Vmᴴ)
          = Vm * (G * (Umᴴ * Um) * S) * Vmᴴ := by simp only [Matrix.mul_assoc]
        _ = Vm * (G * S) * Vmᴴ := by rw [hUhU, Matrix.mul_one]
    rw [hsimp, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h4.eq, ← Matrix.mul_assoc]

/-- Closed-form Moore–Penrose pseudoinverse of a real-spectrum rectangular diagonal matrix over
`[RCLike 𝕜]`. -/
theorem isMoorePenroseInverse_rectDiagMatrix_rclike {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (σ : Fin (min m n) → ℝ) :
    Matrix.IsMoorePenroseInverse
      (Matrix.rectDiagMatrix fun k ↦ (σ k : 𝕜))
      (Matrix.rectDiagMatrix fun k : Fin (min n m) ↦
        ((σ (Fin.cast (min_comm n m) k))⁻¹ : 𝕜)) := by
  let S : Matrix (Fin m) (Fin n) 𝕜 := Matrix.rectDiagMatrix fun k ↦ (σ k : 𝕜)
  let G : Matrix (Fin n) (Fin m) 𝕜 :=
    Matrix.rectDiagMatrix fun k : Fin (min n m) ↦ ((σ (Fin.cast (min_comm n m) k))⁻¹ : 𝕜)
  have hSG : S * G = Matrix.diagonal (fun i : Fin m ↦
      if h : (i : ℕ) < min m n then ((σ ⟨i, h⟩ * (σ ⟨i, h⟩)⁻¹ : ℝ) : 𝕜) else 0) := by
    ext i k
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl]
      by_cases h : (i : ℕ) < min m n
      · rw [dite_eq_left h]
        let j₀ : Fin n := ⟨i, lt_of_lt_of_le h (min_le_right m n)⟩
        rw [Finset.sum_eq_single j₀]
        · dsimp [S, G, j₀]
          rw [dite_eq_left rfl, dite_eq_left rfl]
          push_cast
          rfl
        · intro j _ hj
          have hne : (i : ℕ) ≠ (j : ℕ) := fun heq ↦ hj (Fin.ext heq.symm)
          simp [S, Matrix.rectDiagMatrix_apply, hne]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
      · rw [dite_eq_right h, Finset.sum_eq_zero]
        intro j _
        have hn : ¬ (i : ℕ) < n := fun hn' ↦ h (lt_min i.2 hn')
        have hne : (i : ℕ) ≠ (j : ℕ) := fun heq ↦ hn (heq ▸ j.2)
        simp [S, Matrix.rectDiagMatrix_apply, hne]
    · rw [ite_eq_right hik, Finset.sum_eq_zero]
      intro j _
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hjk : (j : ℕ) ≠ (k : ℕ) := fun heq ↦ hik (Fin.ext (hij.trans heq))
        simp [G, Matrix.rectDiagMatrix_apply, hjk]
      · simp [S, Matrix.rectDiagMatrix_apply, hij]
  have hGS : G * S = Matrix.diagonal (fun j : Fin n ↦
      if h : (j : ℕ) < min m n then (((σ ⟨j, h⟩)⁻¹ * σ ⟨j, h⟩ : ℝ) : 𝕜) else 0) := by
    ext j l
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hjl : j = l
    · subst hjl
      rw [ite_eq_left rfl]
      by_cases h : (j : ℕ) < min m n
      · rw [dite_eq_left h]
        let i₀ : Fin m := ⟨j, lt_of_lt_of_le h (min_le_left m n)⟩
        rw [Finset.sum_eq_single i₀]
        · dsimp [S, G, i₀]
          rw [dite_eq_left rfl, dite_eq_left rfl]
          push_cast
          rfl
        · intro i _ hi
          have hne : (j : ℕ) ≠ (i : ℕ) := fun heq ↦ hi (Fin.ext heq.symm)
          simp [G, Matrix.rectDiagMatrix_apply, hne]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      · rw [dite_eq_right h, Finset.sum_eq_zero]
        intro i _
        have hm : ¬ (j : ℕ) < m := fun hm' ↦ h (lt_min hm' j.2)
        have hne : (j : ℕ) ≠ (i : ℕ) := fun heq ↦ hm (heq ▸ i.2)
        simp [G, Matrix.rectDiagMatrix_apply, hne]
    · rw [ite_eq_right hjl, Finset.sum_eq_zero]
      intro i _
      by_cases hji : (j : ℕ) = (i : ℕ)
      · have hil : (i : ℕ) ≠ (l : ℕ) := fun heq ↦ hjl (Fin.ext (hji.trans heq))
        simp [S, Matrix.rectDiagMatrix_apply, hil]
      · simp [G, Matrix.rectDiagMatrix_apply, hji]
  refine Matrix.isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hSG]
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hmin : (i : ℕ) < min m n := Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩
      rw [dite_eq_left hmin]
      dsimp [S]
      rw [dite_eq_left hij]
      by_cases h0 : σ ⟨i, hmin⟩ = 0 <;> simp [h0]
    · rw [Matrix.rectDiagMatrix_apply, dite_eq_right hij, mul_zero]
  · rw [hGS]
    ext j i
    rw [Matrix.diagonal_mul]
    by_cases hji : (j : ℕ) = (i : ℕ)
    · have hmin : (j : ℕ) < min m n := Nat.lt_min.2 ⟨hji ▸ i.2, j.2⟩
      rw [dite_eq_left hmin]
      dsimp [G]
      rw [dite_eq_left hji]
      change (((σ ⟨j, hmin⟩)⁻¹ * σ ⟨j, hmin⟩ : ℝ) : 𝕜) * ((σ ⟨j, hmin⟩)⁻¹ : 𝕜) =
        ((σ ⟨j, hmin⟩)⁻¹ : 𝕜)
      by_cases h0 : σ ⟨j, hmin⟩ = 0 <;> simp [h0]
    · rw [Matrix.rectDiagMatrix_apply, dite_eq_right hji, mul_zero]
  · rw [hSG, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; ext i
    dsimp
    split_ifs
    · exact RCLike.conj_ofReal _
    · exact map_zero (starRingEnd 𝕜)
  · rw [hGS, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; ext j
    dsimp
    split_ifs
    · exact RCLike.conj_ofReal _
    · exact map_zero (starRingEnd 𝕜)

/-- Closed-form Moore–Penrose pseudoinverse formula `A† = V * Σ† * Uᴴ` for any full unitary SVD
`Matrix.IsUnitaryFullSVD A U σ V` over `[RCLike 𝕜]` (covering `A ∈ ℂ^{m × n}`). -/
theorem isMoorePenroseInverse_unitaryFullSVD {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U : Matrix.unitaryGroup (Fin m) 𝕜}
    {σ : Fin (min m n) → ℝ} {V : Matrix.unitaryGroup (Fin n) 𝕜}
    (h : Matrix.IsUnitaryFullSVD A U σ V) :
    Matrix.IsMoorePenroseInverse A
      ((V : Matrix (Fin n) (Fin n) 𝕜) *
        Matrix.rectDiagMatrix (fun k : Fin (min n m) ↦
          ((σ (Fin.cast (min_comm n m) k))⁻¹ : 𝕜)) *
        (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ) := by
  rcases (Matrix.isUnitaryFullSVD_iff.mp h) with ⟨_, _, hA⟩
  exact isMoorePenroseInverse_of_unitary_mul (isMoorePenroseInverse_rectDiagMatrix_rclike σ) hA

/-! ### 4. Optical chip MZI count and single-diagonal cascades -/

/-- Number of `2 × 2` Mach–Zehnder interferometers in an `n`-channel Reck or Clements mesh. -/
def reckClementsMZICount (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, k

/-- Definitional formula for `reckClementsMZICount`. -/
theorem reckClementsMZICount_def (n : ℕ) :
    reckClementsMZICount n = ∑ k ∈ Finset.range n, k := by rfl

/-- Closed-form MZI count `n(n - 1) / 2` for an `n`-channel Reck or Clements photonic chip. -/
@[simp]
theorem reckClementsMZICount_eq (n : ℕ) :
    reckClementsMZICount n = n * (n - 1) / 2 :=
  Finset.sum_range_id n

/-- Descending Reck-diagonal cascade of `len` adjacent tangent-parameterized Givens rotations
starting from channel `k`: multiplies `Ĝ_{k, k+1}(r 0) * ⋯ * Ĝ_{k+len-1, k+len}(r (len - 1))`. -/
noncomputable def ocDescendingDiag (m k : ℕ) (r : ℕ → ℝ) : ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => 1
  | len + 1 =>
      if h : k + len + 1 < m then
        ocDescendingDiag m k r len *
          givensHat m ⟨k + len, Nat.lt_of_succ_lt h⟩ ⟨k + len + 1, h⟩ (r len)
      else
        ocDescendingDiag m k r len

@[simp]
theorem ocDescendingDiag_zero (m k : ℕ) (r : ℕ → ℝ) :
    ocDescendingDiag m k r 0 = 1 := by rfl

/-- Step equation for `ocDescendingDiag`. -/
theorem ocDescendingDiag_succ (m k : ℕ) (r : ℕ → ℝ) (len : ℕ) :
    ocDescendingDiag m k r (len + 1) =
      if h : k + len + 1 < m then
        ocDescendingDiag m k r len *
          givensHat m ⟨k + len, Nat.lt_of_succ_lt h⟩ ⟨k + len + 1, h⟩ (r len)
      else
        ocDescendingDiag m k r len := by rfl

/-- In-bounds step equation for `ocDescendingDiag` when `k + len + 1 < m`. -/
theorem ocDescendingDiag_succ_of_lt {m k len : ℕ} (h : k + len + 1 < m) (r : ℕ → ℝ) :
    ocDescendingDiag m k r (len + 1) =
      ocDescendingDiag m k r len *
        givensHat m ⟨k + len, Nat.lt_of_succ_lt h⟩ ⟨k + len + 1, h⟩ (r len) := by
  simp [ocDescendingDiag, h]

/-- Every descending Reck-diagonal Givens cascade belongs to `Matrix.orthogonalGroup`. -/
theorem ocDescendingDiag_mem_orthogonalGroup (m k : ℕ) (r : ℕ → ℝ) (len : ℕ) :
    ocDescendingDiag m k r len ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  induction len with
  | zero => exact Submonoid.one_mem _
  | succ len ih =>
    simp only [ocDescendingDiag]
    split_ifs with h
    · refine Submonoid.mul_mem _ ih (givensHat_mem_orthogonalGroup ?_ _)
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval; omega
    · exact ih

/-- Flipped single-diagonal cascade of `len` adjacent Givens blocks `M_t` where channel pair
`(0, 1)` interacts first on input vectors: `M_{len-1} * ⋯ * M_0`. -/
def ocFlippedCascade {m : ℕ} (M : ℕ → Matrix (Fin m) (Fin m) ℝ) : ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => 1
  | len + 1 => M len * ocFlippedCascade M len

@[simp]
theorem ocFlippedCascade_zero {m : ℕ} (M : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    ocFlippedCascade M 0 = 1 := by rfl

@[simp]
theorem ocFlippedCascade_succ {m : ℕ} (M : ℕ → Matrix (Fin m) (Fin m) ℝ) (len : ℕ) :
    ocFlippedCascade M (len + 1) = M len * ocFlippedCascade M len := by rfl

/-- A flipped cascade of orthogonal matrices belongs to `Matrix.orthogonalGroup`. -/
theorem ocFlippedCascade_mem_orthogonalGroup {m : ℕ} {M : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (len : ℕ) (hM : ∀ t < len, M t ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    ocFlippedCascade M len ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  induction len with
  | zero => exact Submonoid.one_mem _
  | succ len ih =>
    exact Submonoid.mul_mem _ (hM len (Nat.lt_succ_self len))
      (ih fun t ht ↦ hM t (Nat.lt_succ_of_lt ht))

/-- Photonic chip transpose-passthrough identity: passing `Qᵀ` column-wise through a chip realizing
left-multiplication by `C` and transposing the output computes `Q * Cᵀ`. -/
theorem ocPassTranspose {m p : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin m) ℝ) :
    (C * Qᵀ)ᵀ = Q * Cᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-! ### 5. Shared algorithm iterate and bidiagonalization carriers -/

/-- Half-step iterate `(U, sigma, V)` of the alternating QR-SVD iteration on `ℝ^{m × n}`, where `V`
stores the right singular factor so that `U * sigma * Vᵀ = A` holds at every half-step. -/
@[ext] structure QRSVDIterate (m n : ℕ) where
  /-- Accumulated left orthogonal factor in `ℝ^{m × m}`. -/
  U : Matrix (Fin m) (Fin m) ℝ
  /-- Current rectangular iterate alternating between lower- and upper-trapezoidal form. -/
  sigma : Matrix (Fin m) (Fin n) ℝ
  /-- Accumulated right orthogonal factor in `ℝ^{n × n}`. -/
  V : Matrix (Fin n) (Fin n) ℝ

/-- Transposed right orthogonal factor `Vᵀ`, updated by `Q̃ᵀ * vAlg` during the LQ half-step. -/
def QRSVDIterate.vAlg {m n : ℕ} (st : QRSVDIterate m n) : Matrix (Fin n) (Fin n) ℝ := st.Vᵀ

/-- Definitional formula for `QRSVDIterate.vAlg`. -/
theorem QRSVDIterate.vAlg_def {m n : ℕ} (st : QRSVDIterate m n) : st.vAlg = st.Vᵀ := by rfl

@[simp]
theorem QRSVDIterate.vAlg_transpose {m n : ℕ} (st : QRSVDIterate m n) : st.vAlgᵀ = st.V :=
  Matrix.transpose_transpose st.V

/-- Orthogonal equivalence triple `(P, B, Q)` on an `m × n` real matrix (`A = P * B * Q`). -/
@[ext] structure BidiagResult (m n : ℕ) where
  /-- Left orthogonal factor `P ∈ ℝ^{m × m}`. -/
  P : Matrix (Fin m) (Fin m) ℝ
  /-- Intermediate or final bidiagonal matrix `B ∈ ℝ^{m × n}`. -/
  B : Matrix (Fin m) (Fin n) ℝ
  /-- Right orthogonal factor `Q ∈ ℝ^{n × n}`. -/
  Q : Matrix (Fin n) (Fin n) ℝ

end Papers.arxiv_2602_18950
