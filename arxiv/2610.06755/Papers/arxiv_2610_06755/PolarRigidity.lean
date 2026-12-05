module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2610_06755.QuantitativeConcavity

/-!
# Polar Decomposition Rigidity for Normalized Spherical Moment Matrices

This module formalizes the Hilbert–Schmidt inner product and norm on real $N \times n$ matrices,
the squared singular value vector and positive semidefinite square root $|S| = (S^{\mathsf{T}}
S)^{1/2}$, isometric polar decomposition for $N \ge n$, the spherical moment operator $T_v$ and
its normalization $S_v = T_v / \|T_v\|_{\mathrm{HS}}$, and the polar-decomposition proximity
bound from Section 4.3 of *The Grothendieck Game and Self-Testing Continuous Groups*
(`arXiv:2610.06755v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_06755.hsInner`, `Papers.arxiv_2610_06755.hsNormSq`,
  `Papers.arxiv_2610_06755.hsNorm`:
  the Hilbert–Schmidt inner product $\langle A, B \rangle_{\mathrm{HS}} = \mathrm{Tr}(A^{\mathsf{T}}
  B)$, squared norm, and norm on $\mathbb{R}^{N \times n}$.
* `Papers.arxiv_2610_06755.IsMatrixIsometry`:
  real isometric matrices $V \in \mathbb{R}^{N \times n}$ satisfying $V^{\mathsf{T}} V = I_n$.
* `Papers.arxiv_2610_06755.sqSingularValues`,
  `Papers.arxiv_2610_06755.integral_norm_toEuclideanLin_eq_sphereSqrtObj`:
  squared singular values of $S \in \mathbb{R}^{N \times n}$ and the identity
  $\mathbb{E}_{x \sim \sigma_n}[\|S x\|_2] = F_n(\mathrm{sqSingularValues}(S))$.
* `Papers.arxiv_2610_06755.absMatrix`,
  `Papers.arxiv_2610_06755.exists_isometry_mul_absMatrix`:
  the symmetric positive semidefinite modulus $|S| = (S^{\mathsf{T}} S)^{1/2}$ and isometric polar
  decomposition $S = V |S|$ for $n \le N$.
* `Papers.arxiv_2610_06755.momentMatrix`, `Papers.arxiv_2610_06755.normedMomentMatrix`,
  `Papers.arxiv_2610_06755.hsInner_momentMatrix_eq_integral`:
  the spherical moment matrix $T_v = \mathbb{E}_{x \sim \sigma_n}[v(x) x^{\mathsf{T}}]$ and its
  Hilbert–Schmidt normalization $S_v = T_v / \|T_v\|_{\mathrm{HS}}$.
* `Papers.arxiv_2610_06755.exists_isometry_normedMomentMatrix_sub_le`,
  `Papers.arxiv_2610_06755.polarIsometryConst_le`:
  quantitative polar-decomposition proximity between $S_v$ and $\frac{1}{\sqrt{n}} V$, and the
  explicit upper bound $K_n \le 20 \sqrt{5} n$ on the leading constant.

## Source correspondence

* Section 4.2 (`main.tex` lines 313–317): `sqSingularValues`, `sqSingularValues_mem_simplex`,
  `integral_norm_toEuclideanLin_eq_sphereSqrtObj`.
* Lemma 4.7 (, `main.tex` lines 433–473):
  `absMatrix`, `exists_isometry_mul_absMatrix`, `momentMatrix`, `normedMomentMatrix`,
  `exists_isometry_normedMomentMatrix_sub_le`.
* Section 4.3 (`main.tex` line 504): `polarIsometryConst_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Matrix
open scoped Topology ENNReal RealInnerProductSpace Pointwise

namespace Papers.arxiv_2610_06755

/-! ### Hilbert–Schmidt inner product, norm, and matrix isometries -/

/-- The Hilbert–Schmidt inner product
$\langle A, B \rangle_{\mathrm{HS}} = \mathrm{Tr}(A^{\mathsf{T}} B)$ of two $N \times n$ real
matrices. -/
def hsInner {n N : ℕ} (A B : Matrix (Fin N) (Fin n) ℝ) : ℝ :=
  (Aᵀ * B).trace

/-- Definitional expansion of `hsInner`. -/
theorem hsInner_def {n N : ℕ} (A B : Matrix (Fin N) (Fin n) ℝ) :
    hsInner A B = (Aᵀ * B).trace :=
  rfl

/-- Explicit entrywise sum formula for `hsInner`. -/
theorem hsInner_eq_sum {n N : ℕ} (A B : Matrix (Fin N) (Fin n) ℝ) :
    hsInner A B = ∑ i : Fin N, ∑ j : Fin n, A i j * B i j := by
  simp only [hsInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The squared Hilbert–Schmidt norm $\|M\|_{\mathrm{HS}}^2 = \mathrm{Tr}(M^{\mathsf{T}} M)$. -/
def hsNormSq {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) : ℝ :=
  (Mᵀ * M).trace

/-- Definitional expansion of `hsNormSq`. -/
theorem hsNormSq_def {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) :
    hsNormSq M = (Mᵀ * M).trace :=
  rfl

/-- Entrywise sum of squares formula for `hsNormSq`. -/
theorem hsNormSq_eq_sum {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) :
    hsNormSq M = ∑ i : Fin N, ∑ j : Fin n, M i j ^ 2 := by
  rw [hsNormSq_def, ← hsInner_def, hsInner_eq_sum]
  simp_rw [sq]

/-- `hsNormSq M` is nonnegative. -/
theorem hsNormSq_nonneg {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) :
    0 ≤ hsNormSq M := by
  rw [hsNormSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Hilbert–Schmidt norm $\|M\|_{\mathrm{HS}} = \sqrt{\mathrm{Tr}(M^{\mathsf{T}} M)}$. -/
def hsNorm {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) : ℝ :=
  Real.sqrt (hsNormSq M)

/-- Definitional expansion of `hsNorm`. -/
theorem hsNorm_def {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) :
    hsNorm M = Real.sqrt (hsNormSq M) :=
  rfl

/-- `hsNorm M` is nonnegative. -/
theorem hsNorm_nonneg {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) :
    0 ≤ hsNorm M :=
  Real.sqrt_nonneg _

/-- Square of `hsNorm M` equals `hsNormSq M`. -/
@[simp, grind =]
theorem hsNorm_sq {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) :
    hsNorm M ^ 2 = hsNormSq M :=
  Real.sq_sqrt (hsNormSq_nonneg M)

/-- A matrix $V \in \mathbb{R}^{N \times n}$ is an isometry if $V^{\mathsf{T}} V = I_n$. -/
def IsMatrixIsometry {n N : ℕ} (V : Matrix (Fin N) (Fin n) ℝ) : Prop :=
  Vᵀ * V = 1

/-- Definitional expansion of `IsMatrixIsometry`. -/
theorem isMatrixIsometry_def {n N : ℕ} (V : Matrix (Fin N) (Fin n) ℝ) :
    IsMatrixIsometry V = (Vᵀ * V = 1) :=
  rfl

/-- Characterization of `IsMatrixIsometry`. -/
@[simp, grind =]
theorem isMatrixIsometry_iff {n N : ℕ} {V : Matrix (Fin N) (Fin n) ℝ} :
    IsMatrixIsometry V ↔ Vᵀ * V = 1 :=
  Iff.rfl

/-! ### Singular values, spherical norm expectation, and polar decomposition -/

/-- The vector of squared singular values of $S \in \mathbb{R}^{N \times n}$, i.e., the eigenvalues
of the positive semidefinite matrix $S^{\mathsf{T}} S \in \mathbb{R}^{n \times n}$. -/
def sqSingularValues {n N : ℕ} (S : Matrix (Fin N) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Matrix.isHermitian_conjTranspose_mul_self S).eigenvalues

/-- Definitional expansion of `sqSingularValues`. -/
theorem sqSingularValues_def {n N : ℕ} (S : Matrix (Fin N) (Fin n) ℝ) :
    sqSingularValues S =
      WithLp.toLp 2 (Matrix.isHermitian_conjTranspose_mul_self S).eigenvalues :=
  rfl

/-- Coordinate evaluation of `sqSingularValues`. -/
@[simp, grind =]
theorem sqSingularValues_apply {n N : ℕ} (S : Matrix (Fin N) (Fin n) ℝ) (i : Fin n) :
    sqSingularValues S i = (Matrix.isHermitian_conjTranspose_mul_self S).eigenvalues i :=
  rfl

/-- If $\|S\|_{\mathrm{HS}} = 1$, then its squared singular values form a probability distribution
in $\Delta_{n-1}$. -/
theorem sqSingularValues_mem_simplex {n N : ℕ} {S : Matrix (Fin N) (Fin n) ℝ}
    (hS : hsNorm S = 1) :
    sqSingularValues S ∈ simplex n := by
  rw [mem_simplex_iff]
  refine ⟨fun i ↦ Matrix.eigenvalues_conjTranspose_mul_self_nonneg S i, ?_⟩
  have htr := (Matrix.isHermitian_conjTranspose_mul_self S).trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  simp_rw [sqSingularValues_apply]
  rw [← htr, Matrix.conjTranspose_eq_transpose_of_trivial, ← hsNormSq_def, ← hsNorm_sq, hS, one_pow]

/-- The expected Euclidean norm $\mathbb{E}_{x \sim \sigma_n}[\|S x\|_2]$ equals
$F_n(\mathrm{sqSingularValues}(S))$. -/
theorem integral_norm_toEuclideanLin_eq_sphereSqrtObj {n N : ℕ}
    (S : Matrix (Fin N) (Fin n) ℝ) :
    (∫ x, ‖Matrix.toEuclideanLin S (x : EuclideanSpace ℝ (Fin n))‖
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      sphereSqrtObj n (sqSingularValues S) := by
  have hH : (Sᵀ * S).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self S
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hH.eigenvectorBasis
  let f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr.symm
  let fs : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    Subtype.map f (fun x hx ↦ by simpa using hx)
  have hfs : Measurable fs := f.continuous.measurable.subtype_map _
  have hmap := f.map_uniformSphereMeasure
  rw [sphereSqrtObj_def]
  conv_lhs => rw [← hmap]
  rw [integral_map hfs.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hnorm_sq : ‖Matrix.toEuclideanLin S (fs y : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      ∑ i : Fin n, sqSingularValues S i * (y : EuclideanSpace ℝ (Fin n)) i ^ 2 := by
    let x : EuclideanSpace ℝ (Fin n) := f (y : EuclideanSpace ℝ (Fin n))
    change ‖Matrix.toEuclideanLin S x‖ ^ 2 = _
    have h1 : ‖Matrix.toEuclideanLin S x‖ ^ 2 =
        ⟪x, Matrix.toEuclideanLin (Sᵀ * S) x⟫ := by
      rw [← real_inner_self_eq_norm_sq, Matrix.toLpLin_apply, Matrix.toLpLin_apply,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    rw [h1]
    have h2 : ⟪x, Matrix.toEuclideanLin (Sᵀ * S) x⟫ =
        ∑ i : Fin n, ⟪x, b i⟫ * ⟪b i, Matrix.toEuclideanLin (Sᵀ * S) x⟫ :=
      (b.sum_inner_mul_inner x (Matrix.toEuclideanLin (Sᵀ * S) x)).symm
    rw [h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : Matrix.toEuclideanLin (Sᵀ * S) (b i) = sqSingularValues S i • b i := by
      ext j
      simpa [Matrix.toLpLin_apply, sqSingularValues_apply,
        Matrix.conjTranspose_eq_transpose_of_trivial] using
        congr_fun (hH.mulVec_eigenvectorBasis i) j
    have hsymm : ⟪b i, Matrix.toEuclideanLin (Sᵀ * S) x⟫ =
        ⟪Matrix.toEuclideanLin (Sᵀ * S) (b i), x⟫ :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH (b i) x).symm
    rw [hsymm, hbi, real_inner_smul_left, real_inner_comm (b i) x]
    have hrepr : ⟪b i, x⟫ = (y : EuclideanSpace ℝ (Fin n)) i := by
      rw [← b.repr_apply_apply x i]
      simp [x, f]
    rw [hrepr]
    ring
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem unitary_transpose_mul_self {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_star_mul_self U

private theorem unitary_mul_transpose_self {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self U

/-- The positive semidefinite square root
$|S| = (S^{\mathsf{T}} S)^{1/2} \in \mathbb{R}^{n \times n}$ of $S^{\mathsf{T}} S$. -/
def absMatrix {n N : ℕ} (S : Matrix (Fin N) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let hH := Matrix.isHermitian_conjTranspose_mul_self S
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  U * Matrix.diagonal (fun i ↦ Real.sqrt (sqSingularValues S i)) * Uᵀ

/-- Definitional expansion of `absMatrix`. -/
theorem absMatrix_def {n N : ℕ} (S : Matrix (Fin N) (Fin n) ℝ) :
    absMatrix S =
      (Matrix.isHermitian_conjTranspose_mul_self S).eigenvectorUnitary.val *
        Matrix.diagonal (fun i ↦ Real.sqrt (sqSingularValues S i)) *
        (Matrix.isHermitian_conjTranspose_mul_self S).eigenvectorUnitary.valᵀ :=
  rfl

/-- $|S|$ is symmetric: $|S|^{\mathsf{T}} = |S|$. -/
theorem absMatrix_transpose {n N : ℕ} (S : Matrix (Fin N) (Fin n) ℝ) :
    (absMatrix S)ᵀ = absMatrix S := by
  simp [absMatrix_def, Matrix.mul_assoc]

/-- $|S|^{\mathsf{T}} |S| = S^{\mathsf{T}} S$. -/
theorem absMatrix_transpose_mul_self {n N : ℕ} (S : Matrix (Fin N) (Fin n) ℝ) :
    (absMatrix S)ᵀ * absMatrix S = Sᵀ * S := by
  let hH := Matrix.isHermitian_conjTranspose_mul_self S
  let U := hH.eigenvectorUnitary
  have hUTU := unitary_transpose_mul_self U
  have hdiag_sq :
      Matrix.diagonal (fun i ↦ Real.sqrt (sqSingularValues S i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (sqSingularValues S i)) =
      Matrix.diagonal hH.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congr_arg Matrix.diagonal (funext fun i ↦ ?_)
    rw [sqSingularValues_apply, ← sq,
      Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg S i)]
  calc
    (absMatrix S)ᵀ * absMatrix S =
        (U : Matrix (Fin n) (Fin n) ℝ) *
          (Matrix.diagonal (fun i ↦ Real.sqrt (sqSingularValues S i)) *
            (((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ)) *
              Matrix.diagonal (fun i ↦ Real.sqrt (sqSingularValues S i)))) *
          (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      rw [absMatrix_transpose, absMatrix_def]
      noncomm_ring
    _ = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hH.eigenvalues *
          (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      rw [hUTU, Matrix.one_mul, hdiag_sq]
    _ = Sᵀ * S := by
      have hspec := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial (U : Matrix (Fin n) (Fin n) ℝ)] at hspec
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial S]
      simpa [hH, U] using hspec.symm

/-- For $n \ge 1$, the Hilbert–Schmidt distance from $|S|$ to $\frac{1}{\sqrt{n}} I_n$ satisfies
$\bigl\||S| - \frac{1}{\sqrt{n}} I_n\bigr\|_{\mathrm{HS}}^2
\le n \|\mathrm{sqSingularValues}(S) - p_\star\|_2^2$. -/
theorem hsNormSq_absMatrix_sub_le {n N : ℕ} (hn : 1 ≤ n)
    (S : Matrix (Fin N) (Fin n) ℝ) :
    hsNormSq (absMatrix S - (1 / Real.sqrt n) • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤
      (n : ℝ) * ‖sqSingularValues S - simplexCenter n‖ ^ 2 := by
  let hH := Matrix.isHermitian_conjTranspose_mul_self S
  let U := hH.eigenvectorUnitary
  have hUTU := unitary_transpose_mul_self U
  have hUUT := unitary_mul_transpose_self U
  let d : Fin n → ℝ := fun i ↦ Real.sqrt (sqSingularValues S i) - 1 / Real.sqrt n
  have hsub : absMatrix S - (1 / Real.sqrt n) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    have hone : (1 / Real.sqrt n) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (U : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.diagonal (fun _ : Fin n ↦ 1 / Real.sqrt n) *
          (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      have hdiag : Matrix.diagonal (fun _ : Fin n ↦ 1 / Real.sqrt n) =
          (1 / Real.sqrt n) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j
        simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUT]
    rw [absMatrix_def, hone, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have htr : hsNormSq (absMatrix S - (1 / Real.sqrt n) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      ∑ i : Fin n, (Real.sqrt (sqSingularValues S i) - 1 / Real.sqrt n) ^ 2 := by
    rw [hsNormSq_def, hsub]
    have hsym : ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
        (U : Matrix (Fin n) (Fin n) ℝ)ᵀ)ᵀ =
        (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
        (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      simp [Matrix.mul_assoc]
    rw [hsym]
    have hmul : ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
        (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
        ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
        (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) =
        (U : Matrix (Fin n) (Fin n) ℝ) * (Matrix.diagonal d * Matrix.diagonal d) *
        (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      calc
        _ = (U : Matrix (Fin n) (Fin n) ℝ) *
            (Matrix.diagonal d * (((U : Matrix (Fin n) (Fin n) ℝ)ᵀ *
              (U : Matrix (Fin n) (Fin n) ℝ)) * Matrix.diagonal d)) *
            (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by noncomm_ring
        _ = _ := by rw [hUTU, Matrix.one_mul]
    rw [hmul, Matrix.trace_mul_cycle, hUTU, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    simp [d, sq]
  rw [htr, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, simplexCenter_apply, Real.norm_eq_abs, sq_abs]
  have hlam : 0 ≤ sqSingularValues S i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg S i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hdiff : sqSingularValues S i - (n : ℝ)⁻¹ =
      (Real.sqrt (sqSingularValues S i) - 1 / Real.sqrt n) *
        (Real.sqrt (sqSingularValues S i) + 1 / Real.sqrt n) := by
    symm
    calc
      (Real.sqrt (sqSingularValues S i) - 1 / Real.sqrt n) *
          (Real.sqrt (sqSingularValues S i) + 1 / Real.sqrt n) =
          (Real.sqrt (sqSingularValues S i)) ^ 2 - (1 / Real.sqrt n) ^ 2 := by ring
      _ = sqSingularValues S i - (n : ℝ)⁻¹ := by
        rw [Real.sq_sqrt hlam, div_pow, one_pow, Real.sq_sqrt hn_pos.le, one_div]
  have hsum_ge : 1 / Real.sqrt n ≤ Real.sqrt (sqSingularValues S i) + 1 / Real.sqrt n :=
    le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hsq_le : (1 / Real.sqrt n) ^ 2 ≤
      (Real.sqrt (sqSingularValues S i) + 1 / Real.sqrt n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum_ge 2
  have hmul := mul_le_mul_of_nonneg_left hsq_le
    (sq_nonneg (Real.sqrt (sqSingularValues S i) - 1 / Real.sqrt n))
  rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le, ← mul_pow, ← hdiff] at hmul
  have hmul' := mul_le_mul_of_nonneg_left hmul hn_pos.le
  have hcancel : (n : ℝ) * ((Real.sqrt (sqSingularValues S i) - 1 / Real.sqrt n) ^ 2 *
      (1 / (n : ℝ))) = (Real.sqrt (sqSingularValues S i) - 1 / Real.sqrt n) ^ 2 := by
    field_simp
  linarith

/-- Polar decomposition for $N \times n$ matrices with $n \le N$: for any
$S \in \mathbb{R}^{N \times n}$, there exists an isometry $V \in \mathbb{R}^{N \times n}$
($V^{\mathsf{T}} V = I_n$) such that $S = V |S|$. -/
theorem exists_isometry_mul_absMatrix {n N : ℕ} (hN : n ≤ N)
    (S : Matrix (Fin N) (Fin n) ℝ) :
    ∃ V : Matrix (Fin N) (Fin n) ℝ, IsMatrixIsometry V ∧ S = V * absMatrix S := by
  let hH := Matrix.isHermitian_conjTranspose_mul_self S
  let U := hH.eigenvectorUnitary
  have hUTU := unitary_transpose_mul_self U
  have hUUT := unitary_mul_transpose_self U
  let σ : Fin n → ℝ := fun j ↦ Real.sqrt (sqSingularValues S j)
  let B : Matrix (Fin N) (Fin n) ℝ := S * (U : Matrix (Fin n) (Fin n) ℝ)
  have hBTB : Bᵀ * B = Matrix.diagonal (fun j ↦ σ j ^ 2) := by
    have hdiag : Matrix.diagonal (fun j ↦ σ j ^ 2) = Matrix.diagonal hH.eigenvalues := by
      refine congr_arg Matrix.diagonal (funext fun j ↦ ?_)
      exact Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg S j)
    rw [hdiag]
    have hconj := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hconj
    have hB : Bᵀ * B = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Sᴴ * S) *
        (U : Matrix (Fin n) (Fin n) ℝ) := by
      simp only [B, Matrix.transpose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.mul_assoc]
    rw [hB]
    simpa [hH, U] using hconj
  let w : Fin n → EuclideanSpace ℝ (Fin N) := fun j ↦ WithLp.toLp 2 (fun i ↦ B i j)
  have hw_inner : ∀ j k : Fin n, ⟪w j, w k⟫ = (if j = k then σ j ^ 2 else 0) := by
    intro j k
    have hentry := congr_fun (congr_fun hBTB j) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] at hentry
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [w, star_trivial, dotProduct, mul_comm] using hentry
  let emb : Fin n ↪ Fin N := Fin.castLEEmb hN
  let s : Set (Fin N) := emb '' {j : Fin n | σ j ≠ 0}
  let v : Fin N → EuclideanSpace ℝ (Fin N) := fun k ↦
    if hk : k.val < n then
      let j : Fin n := ⟨k.val, hk⟩
      (σ j)⁻¹ • w j
    else 0
  have hv_emb : ∀ j : Fin n, v (emb j) = (σ j)⁻¹ • w j := by
    intro j
    simp [v, emb, j.isLt]
  have hv_orthonorm : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨k₁, j₁, hj₁, rfl⟩ ⟨k₂, j₂, hj₂, rfl⟩
    simp only [Set.domRestrict_apply, hv_emb, real_inner_smul_left, real_inner_smul_right,
      hw_inner]
    by_cases h12 : j₁ = j₂
    · subst h12
      have hσ : σ j₁ ≠ 0 := hj₁
      simp only [↓reduceIte]
      field_simp
    · have hne : (⟨emb j₁, ⟨j₁, hj₁, rfl⟩⟩ : s) ≠ ⟨emb j₂, ⟨j₂, hj₂, rfl⟩⟩ := fun heq ↦
        h12 (emb.injective (congr_arg Subtype.val heq))
      simp [h12, hne]
  obtain ⟨b, hb⟩ := hv_orthonorm.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  let W : Matrix (Fin N) (Fin n) ℝ := Matrix.of (fun i j ↦ b (emb j) i)
  have hWTW : Wᵀ * W = 1 := by
    ext j k
    have horth := orthonormal_iff_ite.mp b.orthonormal (emb j) (emb k)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa [W, Matrix.mul_apply, Matrix.one_apply, star_trivial, dotProduct, mul_comm,
      emb.injective.eq_iff] using horth
  have hB_eq : B = W * Matrix.diagonal σ := by
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hσ : σ j = 0
    · have hw_norm : ‖w j‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, hw_inner j j]
        simp [hσ]
      have hw_zero : w j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw_norm)
      have hBij : B i j = 0 := congr_fun (congr_arg WithLp.ofLp hw_zero) i
      rw [hBij, hσ, mul_zero]
    · have hmem : emb j ∈ s := ⟨j, hσ, rfl⟩
      have hbj := hb (emb j) hmem
      rw [hv_emb] at hbj
      have hbi : b (emb j) i = (σ j)⁻¹ * B i j :=
        congr_fun (congr_arg WithLp.ofLp hbj) i
      change B i j = b (emb j) i * σ j
      rw [hbi, mul_comm ((σ j)⁻¹), mul_assoc, inv_mul_cancel₀ hσ, mul_one]
  let V : Matrix (Fin N) (Fin n) ℝ := W * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ
  refine ⟨V, ?_, ?_⟩
  · rw [isMatrixIsometry_iff]
    calc
      Vᵀ * V = (U : Matrix (Fin n) (Fin n) ℝ) * (Wᵀ * W) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
        dsimp [V]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc Wᵀ]
      _ = 1 := by rw [hWTW, Matrix.mul_one, hUUT]
  · calc
      S = B * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
        dsimp [B]
        rw [Matrix.mul_assoc, hUUT, Matrix.mul_one]
      _ = W * Matrix.diagonal σ * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by rw [hB_eq]
      _ = V * absMatrix S := by
        dsimp [V, absMatrix, U, σ, hH]
        calc
          W * Matrix.diagonal σ * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ =
              W * (((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ)) *
                Matrix.diagonal σ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            rw [hUTU, Matrix.one_mul]
          _ = (W * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
              ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σ *
                (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            simp only [Matrix.mul_assoc]

/-- If $V^{\mathsf{T}} V = I_n$ and $S = V |S|$, then
$\bigl\|S - c V\bigr\|_{\mathrm{HS}}^2 = \bigl\||S| - c I_n\bigr\|_{\mathrm{HS}}^2$. -/
theorem hsNormSq_sub_smul_isometry_eq {n N : ℕ} {S V : Matrix (Fin N) (Fin n) ℝ}
    (hV : IsMatrixIsometry V) (hS : S = V * absMatrix S) (c : ℝ) :
    hsNormSq (S - c • V) =
      hsNormSq (absMatrix S - c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hsub : S - c • V = V * (absMatrix S - c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    conv_lhs => rw [hS]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  rw [hsNormSq_def, hsNormSq_def, hsub, Matrix.transpose_mul]
  have hmul :
      (absMatrix S - c • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ * Vᵀ *
        (V * (absMatrix S - c • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      (absMatrix S - c • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ *
        (absMatrix S - c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, isMatrixIsometry_iff.mp hV, Matrix.one_mul]
  rw [hmul]

/-! ### Spherical moment matrices and polar-decomposition proximity -/

/-- The moment matrix
$T_v = \mathbb{E}_{x \sim \sigma_n}[v(x) x^{\mathsf{T}}] \in \mathbb{R}^{N \times n}$ associated
to a map $v \colon S^{n-1} \to \mathbb{R}^N$. -/
def momentMatrix {n N : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∫ x, v x i * (x : EuclideanSpace ℝ (Fin n)) j
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Definitional expansion of `momentMatrix`. -/
theorem momentMatrix_def {n N : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin N)) :
    momentMatrix v =
      Matrix.of fun i j ↦
        ∫ x, v x i * (x : EuclideanSpace ℝ (Fin n)) j
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
  rfl

/-- Entrywise evaluation of `momentMatrix`. -/
@[simp, grind =]
theorem momentMatrix_apply {n N : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin N))
    (i : Fin N) (j : Fin n) :
    momentMatrix v i j =
      ∫ x, v x i * (x : EuclideanSpace ℝ (Fin n)) j
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
  rfl

/-- The normalized moment matrix $S_v = T_v / \|T_v\|_{\mathrm{HS}}$. -/
def normedMomentMatrix {n N : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin n) ℝ :=
  (hsNorm (momentMatrix v))⁻¹ • momentMatrix v

/-- Definitional expansion of `normedMomentMatrix`. -/
theorem normedMomentMatrix_def {n N : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin N)) :
    normedMomentMatrix v = (hsNorm (momentMatrix v))⁻¹ • momentMatrix v :=
  rfl

/-- If $\|T_v\|_{\mathrm{HS}} > 0$, then $\|S_v\|_{\mathrm{HS}} = 1$. -/
theorem hsNorm_normedMomentMatrix {n N : ℕ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin N)}
    (hpos : 0 < hsNorm (momentMatrix v)) :
    hsNorm (normedMomentMatrix v) = 1 := by
  have hsq : hsNormSq (normedMomentMatrix v) = 1 := by
    rw [normedMomentMatrix_def, hsNormSq_eq_sum]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [← hsNormSq_eq_sum, ← hsNorm_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
  rw [hsNorm_def, hsq, Real.sqrt_one]

private theorem integrable_entry_mul_const {n N : ℕ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin N)}
    (hv_meas : Measurable v) (hv_le : ∀ x, ‖v x‖ ≤ 1)
    (i : Fin N) (j : Fin n) (c : ℝ) :
    Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (v x i * (x : EuclideanSpace ℝ (Fin n)) j) * c)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  refine Integrable.of_bound
    (((((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).measurable.comp hv_meas).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).measurable.comp
        measurable_subtype_coe)).mul_const c).aestronglyMeasurable)
    |c| (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hvi : |v x i| ≤ 1 :=
    have h1 : |v x i| ≤ ‖v x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v x) i
    h1.trans (hv_le x)
  have hxj : |(x : EuclideanSpace ℝ (Fin n)) j| ≤ 1 :=
    have h1 : |(x : EuclideanSpace ℝ (Fin n)) j| ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin n)) j
    h1.trans (by simp)
  calc
    |v x i| * |(x : EuclideanSpace ℝ (Fin n)) j| * |c| ≤ 1 * 1 * |c| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hvi hxj (abs_nonneg _) zero_le_one) (abs_nonneg _)
    _ = |c| := by ring

/-- For a bounded measurable map $v \colon S^{n-1} \to \mathbb{R}^N$ ($\|v(x)\|_2 \le 1$) and any
matrix $A \in \mathbb{R}^{N \times n}$,
$\langle T_v, A \rangle_{\mathrm{HS}} = \mathbb{E}_{x \sim \sigma_n}[\langle v(x), A x \rangle]$. -/
theorem hsInner_momentMatrix_eq_integral {n N : ℕ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin N)}
    (hv_meas : Measurable v) (hv_le : ∀ x, ‖v x‖ ≤ 1)
    (A : Matrix (Fin N) (Fin n) ℝ) :
    hsInner (momentMatrix v) A =
      ∫ x, ⟪v x, Matrix.toEuclideanLin A (x : EuclideanSpace ℝ (Fin n))⟫
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rw [hsInner_eq_sum]
  simp_rw [momentMatrix_apply, ← integral_mul_const,
    ← integral_finsetSum _ (fun j _ ↦ integrable_entry_mul_const hv_meas hv_le _ j (A _ j))]
  rw [← integral_finsetSum _ (fun i _ ↦
    integrable_finsetSum _ (fun j _ ↦ integrable_entry_mul_const hv_meas hv_le i j (A i j)))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Polar-decomposition proximity for normalized spherical moment matrices: for $1 \le n \le N$
and a measurable map $v \colon S^{n-1} \to \mathbb{R}^N$ with $\|v(x)\|_2 \le 1$ for all
$x \in S^{n-1}$ and $\|T_v\|_{\mathrm{HS}} > 0$, there exists a matrix isometry
$V \in \mathbb{R}^{N \times n}$ ($V^{\mathsf{T}} V = I_n$) such that $S_v = V |S_v|$ and
$\bigl\|S_v - \frac{1}{\sqrt{n}} V\bigr\|_{\mathrm{HS}}^2
\le \frac{4 \cdot 5^{3/2} n^{3/2}(n+2)}{(n+4)^{3/2}}
\bigl(1 - \sqrt{n}\|T_v\|_{\mathrm{HS}}\bigr)$. -/
theorem exists_isometry_normedMomentMatrix_sub_le {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N)
    {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin N)}
    (hv_meas : Measurable v) (hv_le : ∀ x, ‖v x‖ ≤ 1)
    (hT_pos : 0 < hsNorm (momentMatrix v)) :
    ∃ V : Matrix (Fin N) (Fin n) ℝ,
      IsMatrixIsometry V ∧
      normedMomentMatrix v = V * absMatrix (normedMomentMatrix v) ∧
      hsNormSq (normedMomentMatrix v - (1 / Real.sqrt n) • V) ≤
        (4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 2) /
          ((n : ℝ) + 4) ^ ((3 : ℝ) / 2)) *
          (1 - Real.sqrt n * hsNorm (momentMatrix v)) := by
  let T := momentMatrix v
  let S := normedMomentMatrix v
  obtain ⟨V, hV_iso, hS_polar⟩ := exists_isometry_mul_absMatrix hN S
  refine ⟨V, hV_iso, hS_polar, ?_⟩
  have hS_norm : hsNorm S = 1 := hsNorm_normedMomentMatrix hT_pos
  have hp_mem : sqSingularValues S ∈ simplex n := sqSingularValues_mem_simplex hS_norm
  have hT_eq_inner : hsNorm T = hsInner T S := by
    rw [hsInner_eq_sum]
    simp only [S, normedMomentMatrix_def, T, Matrix.smul_apply, smul_eq_mul]
    calc
      hsNorm T = (hsNorm T)⁻¹ * hsNorm T ^ 2 := by
        have : hsNorm T ≠ 0 := hT_pos.ne'
        field_simp
      _ = (hsNorm T)⁻¹ * ∑ i : Fin N, ∑ j : Fin n, T i j ^ 2 := by
        rw [hsNorm_sq, hsNormSq_eq_sum]
      _ = ∑ i : Fin N, ∑ j : Fin n, T i j * ((hsNorm T)⁻¹ * T i j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hinner_int : hsInner T S =
      ∫ x, ⟪v x, Matrix.toEuclideanLin S (x : EuclideanSpace ℝ (Fin n))⟫
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
    hsInner_momentMatrix_eq_integral hv_meas hv_le S
  have hT_le_obj : hsNorm T ≤ sphereSqrtObj n (sqSingularValues S) := by
    rw [hT_eq_inner, hinner_int, ← integral_norm_toEuclideanLin_eq_sphereSqrtObj S]
    have hint_lhs : Integrable
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ⟪v x, Matrix.toEuclideanLin S (x : EuclideanSpace ℝ (Fin n))⟫)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
      have heq : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ⟪v x, Matrix.toEuclideanLin S (x : EuclideanSpace ℝ (Fin n))⟫) =
          fun x ↦ ∑ i : Fin N, ∑ j : Fin n,
            (v x i * (x : EuclideanSpace ℝ (Fin n)) j) * S i j := by
        ext x
        simp only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct, Matrix.mulVec, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ integrable_entry_mul_const hv_meas hv_le i j (S i j)
    refine integral_mono_ae hint_lhs (integrable_continuous_sphere (by fun_prop))
      (ae_of_all _ fun x ↦ ?_)
    exact (real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hv_le x))
  have hF_bound := sphereSqrtObj_le_sub_norm_sq hn hp_mem
  have hT_bound : hsNorm T ≤
      1 / Real.sqrt n -
        (((n : ℝ) + 4) ^ ((3 : ℝ) / 2) /
          (4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * ((n : ℝ) + 2))) *
          ‖sqSingularValues S - simplexCenter n‖ ^ 2 :=
    hT_le_obj.trans hF_bound
  have hstep1 : hsNormSq (S - (1 / Real.sqrt n) • V) ≤
      (n : ℝ) * ‖sqSingularValues S - simplexCenter n‖ ^ 2 := by
    rw [hsNormSq_sub_smul_isometry_eq hV_iso hS_polar]
    exact hsNormSq_absMatrix_sub_le hn S
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
    norm_num
  have hD_pos : 0 < ((n : ℝ) + 4) ^ ((3 : ℝ) / 2) := by positivity
  have hN_pos : 0 < 4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * ((n : ℝ) + 2) := by positivity
  have hrearr : (n : ℝ) * ‖sqSingularValues S - simplexCenter n‖ ^ 2 ≤
      (4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 2) /
        ((n : ℝ) + 4) ^ ((3 : ℝ) / 2)) *
        (1 - Real.sqrt n * hsNorm T) := by
    have h1 : (((n : ℝ) + 4) ^ ((3 : ℝ) / 2) /
        (4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * ((n : ℝ) + 2))) *
        ‖sqSingularValues S - simplexCenter n‖ ^ 2 ≤
        1 / Real.sqrt n - hsNorm T := by linarith
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hdiff_eq : 1 / Real.sqrt n - hsNorm T =
        (1 - Real.sqrt n * hsNorm T) / Real.sqrt n := by
      field_simp
    rw [hdiff_eq] at h1
    have h2 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ (n : ℝ) * (4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * ((n : ℝ) + 2)) /
        ((n : ℝ) + 4) ^ ((3 : ℝ) / 2))
    have h3 : ((n : ℝ) * (4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * ((n : ℝ) + 2)) /
        ((n : ℝ) + 4) ^ ((3 : ℝ) / 2)) *
        ((((n : ℝ) + 4) ^ ((3 : ℝ) / 2) /
          (4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * ((n : ℝ) + 2))) *
          ‖sqSingularValues S - simplexCenter n‖ ^ 2) =
        (n : ℝ) * ‖sqSingularValues S - simplexCenter n‖ ^ 2 := by
      field_simp
    have h4 : ((n : ℝ) * (4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * ((n : ℝ) + 2)) /
        ((n : ℝ) + 4) ^ ((3 : ℝ) / 2)) *
        ((1 - Real.sqrt n * hsNorm T) / Real.sqrt n) =
        (4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 2) /
          ((n : ℝ) + 4) ^ ((3 : ℝ) / 2)) *
          (1 - Real.sqrt n * hsNorm T) := by
      have hn_sq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
      rw [hnrpow]
      conv_lhs =>
        enter [1, 1, 2]
        rw [hn_sq]
      field_simp
      rw [Real.sq_sqrt hn_pos.le]
      ring
    rwa [h3, h4] at h2
  exact hstep1.trans hrearr

/-- Elementary upper bound on the polar-rigidity constant:
$\frac{4 \cdot 5^{3/2} n^{3/2}(n+2)}{(n+4)^{3/2}} \le 20 \sqrt{5} n$ for all $n \in \mathbb{N}$. -/
theorem polarIsometryConst_le (n : ℕ) :
    4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 2) /
      ((n : ℝ) + 4) ^ ((3 : ℝ) / 2) ≤
      20 * Real.sqrt 5 * (n : ℝ) := by
  have hrpow : ∀ {x : ℝ}, 0 ≤ x → x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
    intro x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx (by norm_num)]
    norm_num
  rw [hrpow (by norm_num : (0 : ℝ) ≤ 5), hrpow (Nat.cast_nonneg n),
    hrpow (by positivity : (0 : ℝ) ≤ (n : ℝ) + 4)]
  have hdenom : 0 < ((n : ℝ) + 4) * Real.sqrt ((n : ℝ) + 4) := by positivity
  rw [div_le_iff₀ hdenom]
  have hle : Real.sqrt n * ((n : ℝ) + 2) ≤ ((n : ℝ) + 4) * Real.sqrt ((n : ℝ) + 4) := by
    have h1 : Real.sqrt n ≤ Real.sqrt ((n : ℝ) + 4) :=
      Real.sqrt_le_sqrt (by linarith)
    have h2 : (n : ℝ) + 2 ≤ (n : ℝ) + 4 := by linarith
    calc
      Real.sqrt n * ((n : ℝ) + 2) ≤ Real.sqrt ((n : ℝ) + 4) * ((n : ℝ) + 4) :=
        mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)
      _ = ((n : ℝ) + 4) * Real.sqrt ((n : ℝ) + 4) := mul_comm _ _
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 20 * Real.sqrt 5 * (n : ℝ))
  linarith

end Papers.arxiv_2610_06755
