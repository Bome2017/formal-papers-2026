module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Yesypenko, "Quasi-Optimal Randomized
   Recovery of $\mathcal{H}^2$ Matrices", arXiv:2610.04574, https://arxiv.org/abs/2610.04574.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Probability.RandomMatrix.ComplexWishartMoments
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Papers.arxiv_2610_04574.MultilevelBase

import PaperLib.Probability.RandomMatrix.WishartInverseTrace
import PaperLib.Probability.RandomMatrix.WishartSpectralTail
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Unified Real/Complex Gaussian Matrix Ensembles and Pseudoinverse Moments

Unified real and complex Gaussian matrix probability infrastructure (`stdGaussianFieldMatrix`) over
`[RCLike 𝕜]` (`𝕜 ∈ {ℝ, ℂ}`), proving bi-unitary invariance, row-block splitting, orthogonal
right-projection independence, exact fixed-matrix Frobenius second moments, almost-sure full row
rank, and Frobenius and Euclidean operator-norm pseudoinverse second-moment bounds in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2610_04574.stdGaussianFieldMatrix`: unified standard Gaussian matrix law on
  `Matrix m n 𝕜` over `[RCLike 𝕜]`, specializing to `stdGaussianMatrix` over `ℝ` and
  `stdProperComplexGaussianMatrix` over `ℂ`.
* `Papers.arxiv_2610_04574.measurePreserving_mul_left_stdGaussianFieldMatrix`,
  `Papers.arxiv_2610_04574.measurePreserving_mul_right_stdGaussianFieldMatrix`,
  `Papers.arxiv_2610_04574.measurePreserving_sumRows_stdGaussianFieldMatrix`,
  `indepFun_mul_right_stdGaussianFieldMatrix_of_conjTranspose_mul_eq_zero` (in
  `Papers.arxiv_2610_04574`): bi-unitary / isometric invariance, row splitting, and orthogonal
  right-projection independence.
* `Papers.arxiv_2610_04574.integral_frobenius_norm_mul_mul_stdGaussianFieldMatrix_sq`:
  exact fixed-matrix Frobenius second moment `𝔼[‖S * G * T‖_F ^ 2] = ‖S‖_F ^ 2 * ‖T‖_F ^ 2`.
* `Papers.arxiv_2610_04574.ae_posDef_mul_conjTranspose_stdGaussianFieldMatrix`,
  `Papers.arxiv_2610_04574.integral_frobenius_norm_pinv_sq_stdGaussianFieldMatrix_le`,
  `Papers.arxiv_2610_04574.integral_l2OpNorm_pinv_sq_stdGaussianFieldMatrix_le`:
  almost-sure full row rank and Frobenius / spectral pseudoinverse second-moment bounds.

## Source correspondence

Corresponds to `main_flat.tex`, Appendix A.1, providing the `[RCLike 𝕜]` Gaussian sketch
infrastructure
used in the proof of `\label{lem:gaussian-range-estimate}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix
  MatrixOrder Matrix.Norms.Frobenius ProbabilityTheory Topology

namespace Papers.arxiv_2610_04574

/-! ### 1. RCLike Real/Complex Classification and Matrix Transport Helpers -/

section FieldEquivs

private def rclikeComplexRingEquiv (𝕜 : Type*) [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0) : 𝕜 ≃+* ℂ where
  toFun z := ⟨RCLike.re z, RCLike.im z⟩
  invFun w := (w.re : 𝕜) + (w.im : 𝕜) * RCLike.I
  left_inv z := RCLike.re_add_im z
  right_inv w := by
    have himI : RCLike.im (RCLike.I : 𝕜) = 1 :=
      (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI
    apply Complex.ext
    · simp
    · simp [himI]
  map_add' _ _ := by apply Complex.ext <;> simp
  map_mul' _ _ := by apply Complex.ext <;> simp

private lemma rclikeComplexRingEquiv_norm {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) (z : 𝕜) : ‖rclikeComplexRingEquiv 𝕜 hI z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
    RCLike.norm_sq_eq_def]; rfl

private lemma rclikeComplexRingEquiv_star {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) (z : 𝕜) :
    rclikeComplexRingEquiv 𝕜 hI (star z) = star (rclikeComplexRingEquiv 𝕜 hI z) := by
  apply Complex.ext <;> simp [rclikeComplexRingEquiv]

private lemma rclikeComplexRingEquiv_symm_star {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) (w : ℂ) :
    (rclikeComplexRingEquiv 𝕜 hI).symm (star w) = star ((rclikeComplexRingEquiv 𝕜 hI).symm w) := by
  apply (rclikeComplexRingEquiv 𝕜 hI).injective
  rw [RingEquiv.apply_symm_apply, rclikeComplexRingEquiv_star, RingEquiv.apply_symm_apply]

private def rclikeComplexLIE (𝕜 : Type*) [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0) : 𝕜 ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    { (rclikeComplexRingEquiv 𝕜 hI).toAddEquiv with
      map_smul' := fun r z ↦ by
        apply Complex.ext <;> simp [rclikeComplexRingEquiv, RCLike.smul_re, RCLike.smul_im] }
  norm_map' := rclikeComplexRingEquiv_norm hI

private lemma rclikeRealRingEquiv_star {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) = 0) (z : 𝕜) :
    RCLike.realRingEquiv hI (star z) = star (RCLike.realRingEquiv hI z) := by
  simp [RCLike.realRingEquiv]

private lemma rclikeRealRingEquiv_symm_star {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) = 0) (r : ℝ) :
    (RCLike.realRingEquiv hI).symm (star r) = star ((RCLike.realRingEquiv hI).symm r) := by
  simp [RCLike.realRingEquiv]

private lemma map_matrix_mul_ringEquiv {l m n R S : Type*} [Fintype m] [Semiring R] [Semiring S]
    (e : R ≃+* S) (A : Matrix l m R) (B : Matrix m n R) :
    (A * B).map e = A.map e * B.map e := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_matrix_conjTranspose_of_star {m n R S : Type*} [Star R] [Star S]
    {f : R → S} (hf : ∀ x, f (star x) = star (f x)) (A : Matrix m n R) :
    Aᴴ.map f = (A.map f)ᴴ := by ext i j; simp [hf]

private lemma map_matrix_one_ringEquiv {m R S : Type*} [DecidableEq m] [Semiring R] [Semiring S]
    (e : R ≃+* S) : (1 : Matrix m m R).map e = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_matrix_zero_ringEquiv {m n R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) : (0 : Matrix m n R).map e = 0 := by ext i j; simp

private lemma map_matrix_frobenius_norm {m n α β : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    {f : α → β} (hf : ∀ x, ‖f x‖ = ‖x‖) (A : Matrix m n α) : ‖A.map f‖ = ‖A‖ := by
  simp only [Matrix.frobenius_norm_def, Matrix.map_apply, hf]

private lemma map_matrix_pinv_of_starRingEquiv {m n R S : Type*} [Fintype m] [Fintype n]
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Field S] [PartialOrder S] [StarRing S] [StarOrderedRing S]
    (e : R ≃+* S) (hstar : ∀ x, e (star x) = star (e x)) (A : Matrix m n R) :
    A.pinv.map e = (A.map e).pinv := by
  refine Matrix.IsMoorePenroseInverse.eq_pinv ?_
  have hmp := Matrix.isMoorePenroseInverse_pinv A
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_matrix_mul_ringEquiv e, ← map_matrix_mul_ringEquiv e, hmp.1]
  · rw [← map_matrix_mul_ringEquiv e, ← map_matrix_mul_ringEquiv e, hmp.2.1]
  · rw [Matrix.IsHermitian, ← map_matrix_mul_ringEquiv e,
      ← map_matrix_conjTranspose_of_star hstar, hmp.2.2.1.eq]
  · rw [Matrix.IsHermitian, ← map_matrix_mul_ringEquiv e,
      ← map_matrix_conjTranspose_of_star hstar, hmp.2.2.2.eq]

private lemma posDef_submatrix_equiv_iff {m n R : Type*} [Finite m] [Finite n]
    [CommRing R] [PartialOrder R] [StarRing R] (e : m ≃ n) (A : Matrix n n R) :
    (A.submatrix e e).PosDef ↔ A.PosDef := by
  classical
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  have hHerm : (A.submatrix e e).IsHermitian ↔ A.IsHermitian :=
    ⟨fun h ↦ Matrix.ext fun i j ↦ by simpa using congrFun (congrFun h.eq (e.symm i)) (e.symm j),
     fun h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h.eq (e i)) (e j)⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  refine and_congr hHerm ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · let y : m → R := x ∘ e
    have hy : y ≠ 0 := fun h0 ↦ hx <| funext fun i ↦ by simpa [y] using congrFun h0 (e.symm i)
    have hq := h hy
    have heq : star y ⬝ᵥ (A.submatrix e e) *ᵥ y = star x ⬝ᵥ A *ᵥ x := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply, y,
        Function.comp_apply]
      rw [e.sum_comp (fun i ↦ star (x i) * ∑ j : m, A i (e j) * x (e j))]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [e.sum_comp (fun j ↦ A i j * x j)]
    rwa [← heq]
  · let x : n → R := y ∘ e.symm
    have hx : x ≠ 0 := fun h0 ↦ hy <| funext fun i ↦ by simpa [x] using congrFun h0 (e i)
    have hq := h hx
    have heq : star y ⬝ᵥ (A.submatrix e e) *ᵥ y = star x ⬝ᵥ A *ᵥ x := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply, x,
        Function.comp_apply]
      rw [← e.symm.sum_comp (fun i ↦ star (y i) * ∑ j : m, A (e i) (e j) * y j)]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (star (y (e.symm i)) * ·) ?_
      rw [e.apply_symm_apply, ← e.symm.sum_comp (fun j ↦ A i (e j) * y j)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [e.apply_symm_apply]
    rwa [heq]

private lemma hermitian_quad_im_eq_zero {m 𝕜' : Type*} [Fintype m] [RCLike 𝕜']
    {M : Matrix m m 𝕜'} (hM : M.IsHermitian) (v : m → 𝕜') :
    RCLike.im (star v ⬝ᵥ M *ᵥ v) = 0 := by
  have hsa : star (star v ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ M *ᵥ v := by
    calc star (star v ⬝ᵥ M *ᵥ v)
        = ∑ i : m, star (star (v i) * (M *ᵥ v) i) := by simp [dotProduct]
      _ = ∑ i : m, star ((M *ᵥ v) i) * v i := Finset.sum_congr rfl fun _ _ ↦ by
            rw [star_mul, star_star, mul_comm]
      _ = (star v ᵥ* Mᴴ) ⬝ᵥ v := by rw [← Matrix.star_mulVec]; rfl
      _ = star v ⬝ᵥ M *ᵥ v := by rw [hM.eq, Matrix.dotProduct_mulVec]
  exact RCLike.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hsa)

private lemma map_matrix_posDef_iff_of_isometry {m 𝕜₁ 𝕜₂ : Type*} [Finite m]
    [RCLike 𝕜₁] [RCLike 𝕜₂]
    (e : 𝕜₁ ≃+* 𝕜₂) (hstar : ∀ x, e (star x) = star (e x))
    (hre : ∀ x, RCLike.re (e x) = RCLike.re x) (A : Matrix m m 𝕜₁) :
    (A.map e).PosDef ↔ A.PosDef := by
  classical
  let _ := Fintype.ofFinite m
  have hHerm : (A.map e).IsHermitian ↔ A.IsHermitian := by
    refine ⟨fun h ↦ Matrix.ext fun i j ↦ e.injective ?_, fun h ↦ ?_⟩
    · have h1 := congrFun (congrFun h.eq i) j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply] at h1 ⊢
      rwa [hstar]
    · rw [Matrix.IsHermitian, ← map_matrix_conjTranspose_of_star hstar, h.eq]
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hH2, h2⟩ ↦ ⟨hHerm.mp hH2, fun x hx ↦ ?_⟩,
    fun ⟨hH1, h1⟩ ↦ ⟨hHerm.mpr hH1, fun y hy ↦ ?_⟩⟩
  · have hex : (fun i ↦ e (x i)) ≠ 0 := fun h0 ↦ hx <| funext fun i ↦
      e.injective (by simpa using congrFun h0 i)
    have hq := h2 hex
    have heq : star (fun i ↦ e (x i)) ⬝ᵥ (A.map e) *ᵥ (fun i ↦ e (x i)) =
        e (star x ⬝ᵥ A *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply, map_sum, map_mul,
        hstar]
    rw [heq, RCLike.pos_iff, hre] at hq
    exact RCLike.pos_iff.mpr ⟨hq.1, hermitian_quad_im_eq_zero (hHerm.mp hH2) x⟩
  · let x : m → 𝕜₁ := fun i ↦ e.symm (y i)
    have hx : x ≠ 0 := fun h0 ↦ hy <| funext fun i ↦
      e.symm.injective (by simpa [x] using congrFun h0 i)
    have hq := h1 hx
    have heq : star y ⬝ᵥ (A.map e) *ᵥ y = e (star x ⬝ᵥ A *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply, map_sum, map_mul,
        hstar, x, RingEquiv.apply_symm_apply]
    rw [RCLike.pos_iff] at hq
    exact RCLike.pos_iff.mpr ⟨by rw [heq, hre]; exact hq.1,
      hermitian_quad_im_eq_zero (hHerm.mpr hH1) y⟩

open scoped Matrix.Norms.L2Operator in
private lemma map_matrix_l2_opNorm {m n 𝕜₁ 𝕜₂ : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [RCLike 𝕜₁] [RCLike 𝕜₂] (e : 𝕜₁ ≃+* 𝕜₂) (hnorm : ∀ x, ‖e x‖ = ‖x‖) (A : Matrix m n 𝕜₁) :
    ‖A.map e‖ = ‖A‖ := by
  have hvec (v : EuclideanSpace 𝕜₁ n) :
      ‖WithLp.toLp 2 (fun i : m ↦ e ((A *ᵥ v.ofLp) i))‖ = ‖A.toEuclideanLin v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [hnorm, Matrix.toEuclideanLin]
  have hvec_n (v : EuclideanSpace 𝕜₁ n) : ‖WithLp.toLp 2 (fun j : n ↦ e (v.ofLp j))‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [hnorm]
  have hmul (v : EuclideanSpace 𝕜₁ n) :
      (A.map e).toEuclideanLin (WithLp.toLp 2 (fun j : n ↦ e (v.ofLp j))) =
        WithLp.toLp 2 (fun i : m ↦ e ((A *ᵥ v.ofLp) i)) := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
  · let v : EuclideanSpace 𝕜₁ n := WithLp.toLp 2 (fun j : n ↦ e.symm (w.ofLp j))
    have hw : WithLp.toLp 2 (fun j : n ↦ e (v.ofLp j)) = w := by ext j; simp [v]
    calc ‖(A.map e).toEuclideanLin.toContinuousLinearMap w‖
        = ‖(A.map e).toEuclideanLin (WithLp.toLp 2 (fun j : n ↦ e (v.ofLp j)))‖ := by rw [hw]; rfl
      _ = ‖A.toEuclideanLin v‖ := by rw [hmul, hvec]
      _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ :=
          A.toEuclideanLin.toContinuousLinearMap.le_opNorm v
      _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖w‖ := by rw [← hvec_n v, hw]
  · let w : EuclideanSpace 𝕜₂ n := WithLp.toLp 2 (fun j : n ↦ e (v.ofLp j))
    calc ‖A.toEuclideanLin.toContinuousLinearMap v‖
        = ‖(A.map e).toEuclideanLin.toContinuousLinearMap w‖ := by
          change ‖A.toEuclideanLin v‖ = ‖(A.map e).toEuclideanLin w‖; rw [hmul, hvec]
      _ ≤ ‖(A.map e).toEuclideanLin.toContinuousLinearMap‖ * ‖w‖ :=
          (A.map e).toEuclideanLin.toContinuousLinearMap.le_opNorm w
      _ = ‖(A.map e).toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ := by rw [hvec_n]

private lemma euclidean_norm_reidx {α β 𝕜 : Type*} [RCLike 𝕜] [Fintype α] [Fintype β]
    (e : α ≃ β) (v : EuclideanSpace 𝕜 β) :
    ‖WithLp.toLp 2 (fun i : α ↦ v.ofLp (e i))‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact e.sum_comp (fun j ↦ ‖v.ofLp j‖ ^ 2)

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_submatrix_equiv {m₁ m₂ n₁ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (em : m₁ ≃ m₂) (en : n₁ ≃ n₂) (A : Matrix m₂ n₂ 𝕜) : ‖A.submatrix em en‖ = ‖A‖ := by
  have hmul (v : EuclideanSpace 𝕜 n₁) :
      (A.submatrix em en).toEuclideanLin v =
        WithLp.toLp 2 (fun i : m₁ ↦ (A.toEuclideanLin
          (WithLp.toLp 2 (fun j : n₂ ↦ v.ofLp (en.symm j)))).ofLp (em i)) := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply]
    simpa only [Equiv.symm_apply_apply] using
      en.sum_comp (fun j : n₂ ↦ A (em i) j * v.ofLp (en.symm j))
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_)
  · let w : EuclideanSpace 𝕜 n₂ := WithLp.toLp 2 (fun j : n₂ ↦ v.ofLp (en.symm j))
    calc ‖(A.submatrix em en).toEuclideanLin.toContinuousLinearMap v‖
        = ‖A.toEuclideanLin w‖ := by
          change ‖(A.submatrix em en).toEuclideanLin v‖ = _; rw [hmul v, euclidean_norm_reidx em]
      _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖w‖ :=
          A.toEuclideanLin.toContinuousLinearMap.le_opNorm w
      _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ := by rw [euclidean_norm_reidx en.symm v]
  · let v : EuclideanSpace 𝕜 n₁ := WithLp.toLp 2 (fun j : n₁ ↦ w.ofLp (en j))
    have hw_eq : WithLp.toLp 2 (fun j : n₂ ↦ v.ofLp (en.symm j)) = w := by ext j; simp [v]
    calc ‖A.toEuclideanLin.toContinuousLinearMap w‖
        = ‖(A.submatrix em en).toEuclideanLin.toContinuousLinearMap v‖ := by
          change ‖A.toEuclideanLin w‖ = ‖(A.submatrix em en).toEuclideanLin v‖
          rw [hmul v, hw_eq, euclidean_norm_reidx em]
      _ ≤ ‖(A.submatrix em en).toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ :=
          (A.submatrix em en).toEuclideanLin.toContinuousLinearMap.le_opNorm v
      _ = ‖(A.submatrix em en).toEuclideanLin.toContinuousLinearMap‖ * ‖w‖ := by
          rw [euclidean_norm_reidx en w]

private lemma frobenius_norm_submatrix_equiv {m₁ m₂ n₁ n₂ α : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [SeminormedAddCommGroup α]
    (em : m₁ ≃ m₂) (en : n₁ ≃ n₂) (A : Matrix m₂ n₂ α) : ‖A.submatrix em en‖ = ‖A‖ := by
  simp only [Matrix.frobenius_norm_def, Matrix.submatrix_apply]
  congr 1
  calc ∑ i : m₁, ∑ j : n₁, ‖A (em i) (en j)‖ ^ (2 : ℝ)
      = ∑ i : m₁, ∑ j : n₂, ‖A (em i) j‖ ^ (2 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ en.sum_comp (fun j ↦ ‖A (em i) j‖ ^ (2 : ℝ))
    _ = ∑ i : m₂, ∑ j : n₂, ‖A i j‖ ^ (2 : ℝ) :=
        em.sum_comp (fun i ↦ ∑ j : n₂, ‖A i j‖ ^ (2 : ℝ))

private lemma pinv_submatrix_equiv {m₁ m₂ n₁ n₂ R : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    (em : m₁ ≃ m₂) (en : n₁ ≃ n₂) (A : Matrix m₂ n₂ R) :
    (A.submatrix em en).pinv = A.pinv.submatrix en em := by
  refine Matrix.IsMoorePenroseInverse.eq_pinv ?_ |>.symm
  have hmp := Matrix.isMoorePenroseInverse_pinv A
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hmp.1]
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hmp.2.1]
  · rw [Matrix.IsHermitian, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix,
      hmp.2.2.1.eq]
  · rw [Matrix.IsHermitian, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix,
      hmp.2.2.2.eq]

/-- Borel measurability of `Matrix.pinv` over any `[RCLike 𝕜]` and finite index types `m, n`. -/
@[fun_prop]
theorem measurable_matrix_pinv_field {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] :
    Measurable (Matrix.pinv : Matrix m n 𝕜 → Matrix n m 𝕜) := by
  classical
  have hconj : Measurable (Matrix.conjTranspose : Matrix m n 𝕜 → Matrix n m 𝕜) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ continuous_star.measurable.comp Matrix.measurable_apply
  have htikh (lam : ℝ) : Measurable (fun A : Matrix m n 𝕜 ↦ A.tikhonovMatrix lam) := by
    have hfun : (fun A : Matrix m n 𝕜 ↦ A.tikhonovMatrix lam) =
        fun A ↦ (Aᴴ * A + (lam : 𝕜) • (1 : Matrix n n 𝕜))⁻¹ * Aᴴ :=
      funext fun A ↦ A.tikhonovMatrix_def lam
    rw [hfun]
    have hgram : Measurable fun A : Matrix m n 𝕜 ↦ Aᴴ * A :=
      TauCeti.measurable_matrix_mul.comp (hconj.prodMk measurable_id)
    have hshift : Measurable fun A : Matrix m n 𝕜 ↦ Aᴴ * A + (lam : 𝕜) • (1 : Matrix n n 𝕜) :=
      Measurable.of_eval_matrix _ fun _ _ ↦
        (Matrix.measurable_apply.comp hgram).add measurable_const
    exact TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_inv.comp hshift).prodMk hconj)
  refine Measurable.of_eval_matrix _ fun i j ↦ measurable_of_tendsto_metrizable
    (f := fun (t : ℕ) (A : Matrix m n 𝕜) ↦ A.tikhonovMatrix (1 / ((t : ℝ) + 1)) i j)
    (fun t ↦ Matrix.measurable_apply.comp (htikh (1 / ((t : ℝ) + 1))))
    (tendsto_pi_nhds.mpr fun A ↦ ?_)
  have hseq : Tendsto (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun t ↦ Set.mem_Ioi.mpr (by positivity))
  exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp
    (A.tendsto_tikhonovMatrix_nhdsWithin_zero.comp hseq)

/-- Borel measurability of the Frobenius norm on `Matrix m n 𝕜`. -/
@[fun_prop]
theorem measurable_frobenius_norm_field {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] :
    Measurable (fun A : Matrix m n 𝕜 ↦ ‖A‖) := by
  have hfun : (fun A : Matrix m n 𝕜 ↦ ‖A‖) =
      fun A ↦ Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) := funext fun A ↦ by
    simp [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  rw [hfun]
  exact Real.continuous_sqrt.measurable.comp <|
    Finset.measurable_sum Finset.univ fun _ _ ↦ Finset.measurable_sum Finset.univ fun _ _ ↦
      (continuous_norm.measurable.comp Matrix.measurable_apply).pow_const 2

open scoped Matrix.Norms.L2Operator in
/-- Borel measurability of the Euclidean operator norm on `Matrix m n 𝕜`. -/
@[fun_prop]
theorem measurable_l2_opNorm_field {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] :
    Measurable (fun A : Matrix m n 𝕜 ↦ ‖A‖) := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := n) (𝕜 := 𝕜)
  have hcont : Continuous (fun A : Matrix m n 𝕜 ↦
      ‖A.toEuclideanLin.toContinuousLinearMap‖) :=
    Continuous.norm (Matrix.toEuclideanLin (m := m) (n := n) (𝕜 := 𝕜) ≪≫ₗ
      LinearMap.toContinuousLinearMap).toContinuousLinearMap.continuous
  have heq : (fun A : Matrix m n 𝕜 ↦ ‖A‖) = fun A ↦ ‖A.toEuclideanLin.toContinuousLinearMap‖ :=
    funext fun A ↦ Matrix.l2_opNorm_def A
  rw [heq]; exact hcont.measurable

end FieldEquivs

/-! ### 2. Unified Standard Gaussian Matrix Law over `[RCLike 𝕜]` -/

section StdGaussianFieldMatrix

/-- Standard real Gaussian matrix law on arbitrary finite index types `m, n`. -/
def stdRealGaussianMatrixGen (m n : Type*) [Fintype m] [Fintype n] :
    Measure (Matrix m n ℝ) :=
  (stdGaussianMatrix (Fintype.card m) (Fintype.card n)).map
    (fun G ↦ G.submatrix (Fintype.equivFin m) (Fintype.equivFin n))

private lemma measurable_submatrix_fin {m n α : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace α] :
    Measurable fun G : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) α ↦
      G.submatrix (Fintype.equivFin m) (Fintype.equivFin n) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply

private lemma map_stdRealGaussianMatrixGen_entry (m n : Type*) [Fintype m] [Fintype n] :
    (stdRealGaussianMatrixGen m n).map (fun G : Matrix m n ℝ ↦ fun p : m × n ↦ G p.1 p.2) =
      Measure.pi fun _ : m × n ↦ gaussianReal 0 1 := by
  let e : m × n ≃ Fin (Fintype.card m) × Fin (Fintype.card n) :=
    (Fintype.equivFin m).prodCongr (Fintype.equivFin n)
  have h1 := measurePreserving_entry_stdGaussianMatrix (Fintype.card m) (Fintype.card n)
  have h2 := (MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin (Fintype.card m) × Fin (Fintype.card n) ↦ gaussianReal 0 1) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
  have hcomp := h2.comp h1
  rw [stdRealGaussianMatrixGen,
    Measure.map_map (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
      measurable_submatrix_fin]
  refine (?_ : _ = _).trans hcomp.map_eq
  congr 1

private lemma stdRealGaussianMatrixGen_fin (m n : ℕ) :
    stdRealGaussianMatrixGen (Fin m) (Fin n) = stdGaussianMatrix m n := by
  have h1 := map_stdRealGaussianMatrixGen_entry (Fin m) (Fin n)
  have h2 := (measurePreserving_entry_stdGaussianMatrix m n).map_eq
  let e : Matrix (Fin m) (Fin n) ℝ ≃ᵐ (Fin m × Fin n → ℝ) :=
    { toFun := fun G p ↦ G p.1 p.2, invFun := fun x ↦ Matrix.of fun i j ↦ x (i, j)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
      measurable_invFun := Measurable.of_eval_matrix _ fun _ _ ↦ measurable_pi_apply _ }
  have heq := congrArg (Measure.map e.symm) (h1.trans h2.symm)
  change Measure.map e.symm (Measure.map e (stdRealGaussianMatrixGen (Fin m) (Fin n))) =
    Measure.map e.symm (Measure.map e (stdGaussianMatrix m n)) at heq
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at heq
  simpa [Function.comp_def] using heq

private lemma stdProperComplexGaussianMatrix_decEq_irrel {m n : Type*} [Fintype m] [Fintype n]
    (d₁ d₂ : DecidableEq m) (e₁ e₂ : DecidableEq n) :
    @stdProperComplexGaussianMatrix m n _ _ d₁ e₁ =
      @stdProperComplexGaussianMatrix m n _ _ d₂ e₂ := by
  congr 1 <;> exact Subsingleton.elim _ _

/-- Unified standard Gaussian matrix law on `Matrix m n 𝕜` over `[RCLike 𝕜]` (`𝕜 ∈ {ℝ, ℂ}`). -/
def stdGaussianFieldMatrix (𝕜 : Type*) [RCLike 𝕜] (m n : Type*)
    [Fintype m] [Fintype n] : Measure (Matrix m n 𝕜) :=
  if hI : (RCLike.I : 𝕜) = 0 then
    (stdRealGaussianMatrixGen m n).map (Matrix.map · (RCLike.realRingEquiv hI).symm)
  else
    let _ := Classical.decEq m
    let _ := Classical.decEq n
    (stdProperComplexGaussianMatrix m n).map (Matrix.map · (rclikeComplexRingEquiv 𝕜 hI).symm)

theorem stdGaussianFieldMatrix_real (m n : Type*) [Fintype m] [Fintype n] :
    stdGaussianFieldMatrix ℝ m n = stdRealGaussianMatrixGen m n := by
  simp only [stdGaussianFieldMatrix, RCLike.I_to_real, ↓reduceDIte]
  have hid : (fun G : Matrix m n ℝ ↦ G.map (RCLike.realRingEquiv rfl).symm) = id := by
    funext G; ext i j; rfl
  rw [hid, Measure.map_id]

theorem stdGaussianFieldMatrix_real_fin (m n : ℕ) :
    stdGaussianFieldMatrix ℝ (Fin m) (Fin n) = stdGaussianMatrix m n := by
  rw [stdGaussianFieldMatrix_real, stdRealGaussianMatrixGen_fin]

theorem stdGaussianFieldMatrix_complex (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    stdGaussianFieldMatrix ℂ m n = stdProperComplexGaussianMatrix m n := by
  have hI : (RCLike.I : ℂ) ≠ 0 := Complex.I_ne_zero
  simp only [stdGaussianFieldMatrix, hI, ↓reduceDIte]
  have hid : (fun G : Matrix m n ℂ ↦ G.map (rclikeComplexRingEquiv ℂ hI).symm) = id := by
    funext G; ext i j; exact Complex.re_add_im (G i j)
  rw [hid, Measure.map_id]
  exact stdProperComplexGaussianMatrix_decEq_irrel _ _ _ _

private lemma measurable_realMap_symm {𝕜 m n : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) = 0) :
    Measurable fun G : Matrix m n ℝ ↦ G.map (RCLike.realRingEquiv hI).symm :=
  Measurable.of_eval_matrix _ fun _ _ ↦
    (RCLike.realLinearIsometryEquiv hI).symm.continuous.measurable.comp Matrix.measurable_apply

private lemma measurable_complexMap_symm {𝕜 m n : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0) :
    Measurable fun G : Matrix m n ℂ ↦ G.map (rclikeComplexRingEquiv 𝕜 hI).symm :=
  Measurable.of_eval_matrix _ fun _ _ ↦
    (rclikeComplexLIE 𝕜 hI).symm.continuous.measurable.comp Matrix.measurable_apply

private lemma measurePreserving_realMap_symm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (hI : (RCLike.I : 𝕜) = 0) :
    MeasurePreserving (fun G : Matrix m n ℝ ↦ G.map (RCLike.realRingEquiv hI).symm)
      (stdRealGaussianMatrixGen m n) (stdGaussianFieldMatrix 𝕜 m n) :=
  ⟨measurable_realMap_symm hI, by simp [stdGaussianFieldMatrix, hI]⟩

private lemma measurePreserving_complexMap_symm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (hI : (RCLike.I : 𝕜) ≠ 0) :
    MeasurePreserving (fun G : Matrix m n ℂ ↦ G.map (rclikeComplexRingEquiv 𝕜 hI).symm)
      (stdProperComplexGaussianMatrix m n) (stdGaussianFieldMatrix 𝕜 m n) := by
  refine ⟨measurable_complexMap_symm hI, ?_⟩
  simp only [stdGaussianFieldMatrix, hI, ↓reduceDIte]
  rw [stdProperComplexGaussianMatrix_decEq_irrel _ (Classical.decEq m) _ (Classical.decEq n)]

instance isProbabilityMeasure_stdRealGaussianMatrixGen (m n : Type*) [Fintype m] [Fintype n] :
    IsProbabilityMeasure (stdRealGaussianMatrixGen m n) :=
  ⟨by rw [stdRealGaussianMatrixGen,
    Measure.map_apply measurable_submatrix_fin MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

instance isProbabilityMeasure_stdGaussianFieldMatrix (𝕜 : Type*) [RCLike 𝕜] (m n : Type*)
    [Fintype m] [Fintype n] : IsProbabilityMeasure (stdGaussianFieldMatrix 𝕜 m n) := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · exact ⟨by rw [← (measurePreserving_realMap_symm hI).map_eq,
      Measure.map_apply (measurable_realMap_symm hI) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  · classical
    exact ⟨by rw [← (measurePreserving_complexMap_symm hI).map_eq,
      Measure.map_apply (measurable_complexMap_symm hI) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Left co-isometric invariance**: if `U * Uᴴ = 1`, left multiplication `G ↦ U * G` pushes
`stdGaussianFieldMatrix 𝕜 m n` to `stdGaussianFieldMatrix 𝕜 k n`. -/
theorem measurePreserving_mul_left_stdGaussianFieldMatrix
    {k m n : Type*} [Fintype k] [Fintype m] [Fintype n] [DecidableEq k]
    {U : Matrix k m 𝕜} (hU : U * Uᴴ = 1) :
    MeasurePreserving (fun G : Matrix m n 𝕜 ↦ U * G)
      (stdGaussianFieldMatrix 𝕜 m n) (stdGaussianFieldMatrix 𝕜 k n) := by
  have hm : Measurable (fun G : Matrix m n 𝕜 ↦ U * G) :=
    TauCeti.measurable_matrix_mul.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  by_cases hI : (RCLike.I : 𝕜) = 0
  · let e := RCLike.realRingEquiv hI
    let Ur : Matrix k m ℝ := U.map e
    have hUr : Ur * Urᵀ = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← map_matrix_conjTranspose_of_star
        (rclikeRealRingEquiv_star hI), ← map_matrix_mul_ringEquiv e, hU,
        map_matrix_one_ringEquiv e]
    let UrFin : Matrix (Fin (Fintype.card k)) (Fin (Fintype.card m)) ℝ :=
      Ur.submatrix (Fintype.equivFin k).symm (Fintype.equivFin m).symm
    have hUrFin : (UrFinᵀ)ᵀ * UrFinᵀ = 1 := by
      rw [Matrix.transpose_transpose]
      have : UrFin * UrFinᵀ = (Ur * Urᵀ).submatrix (Fintype.equivFin k).symm
          (Fintype.equivFin k).symm := by
        rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
      rw [this, hUr, Matrix.submatrix_one_equiv]
    have hmpFin := measurePreserving_transpose_mul_stdGaussianMatrix
      (n := Fintype.card n) (Q := UrFinᵀ) hUrFin
    have hmUr : Measurable (fun G : Matrix m n ℝ ↦ Ur * G) :=
      TauCeti.measurable_matrix_mul.comp (measurable_const.prodMk measurable_id)
    rw [← (measurePreserving_realMap_symm hI).map_eq, ← (measurePreserving_realMap_symm hI).map_eq,
      Measure.map_map hm (measurable_realMap_symm hI)]
    have hcomp : ((fun G : Matrix m n 𝕜 ↦ U * G) ∘ fun G : Matrix m n ℝ ↦ G.map e.symm) =
        (fun G : Matrix k n ℝ ↦ G.map e.symm) ∘ fun G : Matrix m n ℝ ↦ Ur * G := by
      funext G; have hU_eq : Ur.map e.symm = U := by ext i j; simp [Ur]
      simp only [Function.comp_apply, map_matrix_mul_ringEquiv e.symm, hU_eq]
    rw [hcomp, ← Measure.map_map (measurable_realMap_symm hI) hmUr]
    congr 1
    rw [stdRealGaussianMatrixGen, stdRealGaussianMatrixGen,
      Measure.map_map hmUr measurable_submatrix_fin]
    have hcomp2 : ((fun G : Matrix m n ℝ ↦ Ur * G) ∘
        fun G : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ ↦
          G.submatrix (Fintype.equivFin m) (Fintype.equivFin n)) =
        (fun G : Matrix (Fin (Fintype.card k)) (Fin (Fintype.card n)) ℝ ↦
          G.submatrix (Fintype.equivFin k) (Fintype.equivFin n)) ∘ fun G ↦ UrFinᵀᵀ * G := by
      funext G; ext i j
      simp only [Function.comp_apply, Matrix.transpose_transpose, Matrix.submatrix_apply,
        Matrix.mul_apply, UrFin]
      rw [← (Fintype.equivFin m).sum_comp]; simp
    rw [hcomp2, ← Measure.map_map measurable_submatrix_fin hmpFin.measurable, hmpFin.map_eq]
  · classical
    let e := rclikeComplexRingEquiv 𝕜 hI
    let Uc : Matrix k m ℂ := U.map e
    have hUc : Uc * Ucᴴ = 1 := by
      rw [← map_matrix_conjTranspose_of_star (rclikeComplexRingEquiv_star hI),
        ← map_matrix_mul_ringEquiv e, hU, map_matrix_one_ringEquiv e]
    have hmp := measurePreserving_mul_left_stdProperComplexGaussianMatrix (n := n) hUc
    rw [← (measurePreserving_complexMap_symm hI).map_eq,
      ← (measurePreserving_complexMap_symm hI).map_eq,
      Measure.map_map hm (measurable_complexMap_symm hI)]
    have hcomp : ((fun G : Matrix m n 𝕜 ↦ U * G) ∘ fun G : Matrix m n ℂ ↦ G.map e.symm) =
        (fun G : Matrix k n ℂ ↦ G.map e.symm) ∘ fun G : Matrix m n ℂ ↦ Uc * G := by
      funext G; have hU_eq : Uc.map e.symm = U := by ext i j; simp [Uc]
      simp only [Function.comp_apply, map_matrix_mul_ringEquiv e.symm, hU_eq]
    rw [hcomp, ← Measure.map_map (measurable_complexMap_symm hI) hmp.measurable, hmp.map_eq]

/-- **Right isometric invariance**: if `Vᴴ * V = 1`, right multiplication `G ↦ G * V` pushes
`stdGaussianFieldMatrix 𝕜 m n` to `stdGaussianFieldMatrix 𝕜 m l`. -/
theorem measurePreserving_mul_right_stdGaussianFieldMatrix
    {m n l : Type*} [Fintype m] [Fintype n] [Fintype l] [DecidableEq l]
    {V : Matrix n l 𝕜} (hV : Vᴴ * V = 1) :
    MeasurePreserving (fun G : Matrix m n 𝕜 ↦ G * V)
      (stdGaussianFieldMatrix 𝕜 m n) (stdGaussianFieldMatrix 𝕜 m l) := by
  have hm : Measurable (fun G : Matrix m n 𝕜 ↦ G * V) :=
    TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_const)
  refine ⟨hm, ?_⟩
  by_cases hI : (RCLike.I : 𝕜) = 0
  · let e := RCLike.realRingEquiv hI
    let Vr : Matrix n l ℝ := V.map e
    have hVr : Vrᵀ * Vr = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← map_matrix_conjTranspose_of_star
        (rclikeRealRingEquiv_star hI), ← map_matrix_mul_ringEquiv e, hV,
        map_matrix_one_ringEquiv e]
    let VrFin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card l)) ℝ :=
      Vr.submatrix (Fintype.equivFin n).symm (Fintype.equivFin l).symm
    have hVrFin : VrFinᵀ * VrFin = 1 := by
      have : VrFinᵀ * VrFin = (Vrᵀ * Vr).submatrix (Fintype.equivFin l).symm
          (Fintype.equivFin l).symm := by
        rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
      rw [this, hVr, Matrix.submatrix_one_equiv]
    have hmpFin := measurePreserving_mul_right_stdGaussianMatrix (m := Fintype.card m) hVrFin
    have hmVr : Measurable (fun G : Matrix m n ℝ ↦ G * Vr) :=
      TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_const)
    rw [← (measurePreserving_realMap_symm hI).map_eq, ← (measurePreserving_realMap_symm hI).map_eq,
      Measure.map_map hm (measurable_realMap_symm hI)]
    have hcomp : ((fun G : Matrix m n 𝕜 ↦ G * V) ∘ fun G : Matrix m n ℝ ↦ G.map e.symm) =
        (fun G : Matrix m l ℝ ↦ G.map e.symm) ∘ fun G : Matrix m n ℝ ↦ G * Vr := by
      funext G; have hV_eq : Vr.map e.symm = V := by ext i j; simp [Vr]
      simp only [Function.comp_apply, map_matrix_mul_ringEquiv e.symm, hV_eq]
    rw [hcomp, ← Measure.map_map (measurable_realMap_symm hI) hmVr]
    congr 1
    rw [stdRealGaussianMatrixGen, stdRealGaussianMatrixGen,
      Measure.map_map hmVr measurable_submatrix_fin]
    have hcomp2 : ((fun G : Matrix m n ℝ ↦ G * Vr) ∘
        fun G : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ ↦
          G.submatrix (Fintype.equivFin m) (Fintype.equivFin n)) =
        (fun G : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card l)) ℝ ↦
          G.submatrix (Fintype.equivFin m) (Fintype.equivFin l)) ∘ fun G ↦ G * VrFin := by
      funext G; ext i j
      simp only [Function.comp_apply, Matrix.submatrix_apply, Matrix.mul_apply, VrFin]
      rw [← (Fintype.equivFin n).sum_comp]; simp
    rw [hcomp2, ← Measure.map_map measurable_submatrix_fin hmpFin.measurable, hmpFin.map_eq]
  · classical
    let e := rclikeComplexRingEquiv 𝕜 hI
    let Vc : Matrix n l ℂ := V.map e
    have hVc : Vcᴴ * Vc = 1 := by
      rw [← map_matrix_conjTranspose_of_star (rclikeComplexRingEquiv_star hI),
        ← map_matrix_mul_ringEquiv e, hV, map_matrix_one_ringEquiv e]
    have hmp := measurePreserving_mul_right_stdProperComplexGaussianMatrix (m := m) hVc
    rw [← (measurePreserving_complexMap_symm hI).map_eq,
      ← (measurePreserving_complexMap_symm hI).map_eq,
      Measure.map_map hm (measurable_complexMap_symm hI)]
    have hcomp : ((fun G : Matrix m n 𝕜 ↦ G * V) ∘ fun G : Matrix m n ℂ ↦ G.map e.symm) =
        (fun G : Matrix m l ℂ ↦ G.map e.symm) ∘ fun G : Matrix m n ℂ ↦ G * Vc := by
      funext G; have hV_eq : Vc.map e.symm = V := by ext i j; simp [Vc]
      simp only [Function.comp_apply, map_matrix_mul_ringEquiv e.symm, hV_eq]
    rw [hcomp, ← Measure.map_map (measurable_complexMap_symm hI) hmp.measurable, hmp.map_eq]

/-- Reindexing rows and columns by equivalences preserves `stdGaussianFieldMatrix`. -/
theorem measurePreserving_submatrix_equiv_stdGaussianFieldMatrix
    {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (em : m₁ ≃ m₂) (en : n₁ ≃ n₂) :
    MeasurePreserving (fun G : Matrix m₂ n₂ 𝕜 ↦ G.submatrix em en)
      (stdGaussianFieldMatrix 𝕜 m₂ n₂) (stdGaussianFieldMatrix 𝕜 m₁ n₁) := by
  classical
  let U : Matrix m₁ m₂ 𝕜 := (1 : Matrix m₂ m₂ 𝕜).submatrix em id
  let V : Matrix n₂ n₁ 𝕜 := (1 : Matrix n₂ n₂ 𝕜).submatrix id en
  have hU : U * Uᴴ = 1 := by
    ext i j; simp [U, Matrix.mul_apply, Matrix.one_apply, em.injective.eq_iff]
  have hV : Vᴴ * V = 1 := by
    ext i j; simp [V, Matrix.mul_apply, Matrix.one_apply, en.injective.eq_iff]
  have hmp := (measurePreserving_mul_right_stdGaussianFieldMatrix (m := m₁) hV).comp
    (measurePreserving_mul_left_stdGaussianFieldMatrix (n := n₂) hU)
  refine hmp.congr (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply)
    (ae_of_all _ fun G ↦ Matrix.ext fun i j ↦ ?_)
  simp only [Function.comp_apply, Matrix.mul_apply, U, V, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (en j) (fun b _ hb ↦ by simp [hb]) (by simp),
    Finset.sum_eq_single (em i) (fun a _ ha ↦ by simp [ha.symm]) (by simp)]
  simp

private lemma measurePreserving_realFin_to_field_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {k l : ℕ} (eι : ι ≃ Fin k) (eκ : κ ≃ Fin l) (hI : (RCLike.I : 𝕜) = 0) :
    MeasurePreserving
      (fun G : Matrix (Fin k) (Fin l) ℝ ↦ (G.submatrix eι eκ).map (RCLike.realRingEquiv hI).symm)
      (stdGaussianMatrix k l) (stdGaussianFieldMatrix 𝕜 ι κ) := by
  have h1 := measurePreserving_submatrix_equiv_stdGaussianFieldMatrix (𝕜 := 𝕜) eι eκ
  have h2 := measurePreserving_realMap_symm (𝕜 := 𝕜) (m := Fin k) (n := Fin l) hI
  rw [stdRealGaussianMatrixGen_fin] at h2
  exact (h1.comp h2).congr
    ((measurable_realMap_symm hI).comp
      (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply))
    (ae_of_all _ fun G ↦ by ext i j; simp)

private lemma measurePreserving_complexFin_to_field_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {k l : ℕ} (eι : ι ≃ Fin k) (eκ : κ ≃ Fin l) (hI : (RCLike.I : 𝕜) ≠ 0) :
    MeasurePreserving
      (fun G : Matrix (Fin k) (Fin l) ℂ ↦
        (G.submatrix eι eκ).map (rclikeComplexRingEquiv 𝕜 hI).symm)
      (stdProperComplexGaussianMatrix (Fin k) (Fin l)) (stdGaussianFieldMatrix 𝕜 ι κ) := by
  have h1 := measurePreserving_submatrix_equiv_stdGaussianFieldMatrix (𝕜 := 𝕜) eι eκ
  have h2 := measurePreserving_complexMap_symm (𝕜 := 𝕜) (m := Fin k) (n := Fin l) hI
  exact (h1.comp h2).congr
    ((measurable_complexMap_symm hI).comp
      (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply))
    (ae_of_all _ fun G ↦ by ext i j; simp)

/-- **Row-block splitting on `m₁ ⊕ m₂`**: restricting rows to `Sum.inl` and `Sum.inr` pushes
`stdGaussianFieldMatrix 𝕜 (m₁ ⊕ m₂) n` to the product law. -/
theorem measurePreserving_sumRows_stdGaussianFieldMatrix
    (m₁ m₂ n : Type*) [Fintype m₁] [Fintype m₂] [Fintype n] :
    MeasurePreserving
      (fun G : Matrix (m₁ ⊕ m₂) n 𝕜 ↦ (G.submatrix Sum.inl id, G.submatrix Sum.inr id))
      (stdGaussianFieldMatrix 𝕜 (m₁ ⊕ m₂) n)
      ((stdGaussianFieldMatrix 𝕜 m₁ n).prod (stdGaussianFieldMatrix 𝕜 m₂ n)) := by
  have hm : Measurable (fun G : Matrix (m₁ ⊕ m₂) n 𝕜 ↦
      (G.submatrix Sum.inl id, G.submatrix Sum.inr id)) :=
    (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply).prodMk
      (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply)
  by_cases hI : (RCLike.I : 𝕜) = 0
  · let k₁ := Fintype.card m₁; let k₂ := Fintype.card m₂; let l := Fintype.card n
    let eSum : m₁ ⊕ m₂ ≃ Fin (k₁ + k₂) :=
      (Equiv.sumCongr (Fintype.equivFin m₁) (Fintype.equivFin m₂)).trans finSumFinEquiv
    have h0 := measurePreserving_realFin_to_field_equiv (𝕜 := 𝕜) eSum (Fintype.equivFin n) hI
    have h1 := measurePreserving_realFin_to_field_equiv (𝕜 := 𝕜)
      (Fintype.equivFin m₁) (Fintype.equivFin n) hI
    have h2 := measurePreserving_realFin_to_field_equiv (𝕜 := 𝕜)
      (Fintype.equivFin m₂) (Fintype.equivFin n) hI
    have hprod : MeasurePreserving
        (fun p : Matrix (Fin k₁) (Fin l) ℝ × Matrix (Fin k₂) (Fin l) ℝ ↦
          ((p.1.submatrix (Fintype.equivFin m₁) (Fintype.equivFin n)).map
              (RCLike.realRingEquiv hI).symm,
           (p.2.submatrix (Fintype.equivFin m₂) (Fintype.equivFin n)).map
              (RCLike.realRingEquiv hI).symm))
        ((stdGaussianMatrix k₁ l).prod (stdGaussianMatrix k₂ l))
        ((stdGaussianFieldMatrix 𝕜 m₁ n).prod (stdGaussianFieldMatrix 𝕜 m₂ n)) :=
      h1.prod h2
    have hrhs := (hprod.comp (measurePreserving_splitRows_stdGaussianMatrix k₁ k₂ l)).map_eq
    refine ⟨hm, ?_⟩
    rw [← h0.map_eq, ← hrhs, Measure.map_map hm h0.measurable]
    congr 1
  · classical
    let e := rclikeComplexRingEquiv 𝕜 hI
    have h0 := measurePreserving_complexMap_symm (m := m₁ ⊕ m₂) (n := n) hI
    have h1 := measurePreserving_complexMap_symm (m := m₁) (n := n) hI
    have h2 := measurePreserving_complexMap_symm (m := m₂) (n := n) hI
    have hprod : MeasurePreserving
        (fun p : Matrix m₁ n ℂ × Matrix m₂ n ℂ ↦ (p.1.map e.symm, p.2.map e.symm))
        ((stdProperComplexGaussianMatrix m₁ n).prod (stdProperComplexGaussianMatrix m₂ n))
        ((stdGaussianFieldMatrix 𝕜 m₁ n).prod (stdGaussianFieldMatrix 𝕜 m₂ n)) :=
      h1.prod h2
    have hmp := measurePreserving_sumRows_stdProperComplexGaussianMatrix m₁ m₂ n
    refine ⟨hm, ?_⟩
    rw [← h0.map_eq, ← (hprod.comp hmp).map_eq, Measure.map_map hm h0.measurable]
    rfl

/-- **Orthogonal right-projection independence**: if `H₁ᴴ * H₂ = 0`, then `G ↦ G * H₁` and
`G ↦ G * H₂` are independent under `stdGaussianFieldMatrix 𝕜 m n`. -/
theorem indepFun_mul_right_stdGaussianFieldMatrix_of_conjTranspose_mul_eq_zero
    {m n l₁ l₂ : Type*} [Fintype m] [Fintype n] [Finite l₁] [Finite l₂]
    {H₁ : Matrix n l₁ 𝕜} {H₂ : Matrix n l₂ 𝕜} (horth : H₁ᴴ * H₂ = 0) :
    IndepFun (fun G : Matrix m n 𝕜 ↦ G * H₁) (fun G : Matrix m n 𝕜 ↦ G * H₂)
      (stdGaussianFieldMatrix 𝕜 m n) := by
  classical
  let _ := Fintype.ofFinite l₁; let _ := Fintype.ofFinite l₂
  have hm1 : Measurable (fun G : Matrix m n 𝕜 ↦ G * H₁) :=
    TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_const)
  have hm2 : Measurable (fun G : Matrix m n 𝕜 ↦ G * H₂) :=
    TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_const)
  by_cases hI : (RCLike.I : 𝕜) = 0
  · let e := RCLike.realRingEquiv hI
    let H₁r : Matrix n l₁ ℝ := H₁.map e; let H₂r : Matrix n l₂ ℝ := H₂.map e
    have hH21 : H₂rᵀ * H₁r = 0 := by
      have h21 : H₂ᴴ * H₁ = 0 := by
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
          congrArg Matrix.conjTranspose horth
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        ← map_matrix_conjTranspose_of_star (rclikeRealRingEquiv_star hI),
        ← map_matrix_mul_ringEquiv e, h21, map_matrix_zero_ringEquiv e]
    let R₁ : Matrix (m × l₁) (m × n) ℝ :=
      Matrix.of fun q p ↦ if q.1 = p.1 then H₁r p.2 q.2 else 0
    let R₂ : Matrix (m × l₂) (m × n) ℝ :=
      Matrix.of fun q p ↦ if q.1 = p.1 then H₂r p.2 q.2 else 0
    have hR12 : R₁ * (1 : Matrix (m × n) (m × n) ℝ) * R₂ᵀ = 0 := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      rw [Matrix.mul_one, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [R₁, R₂, Matrix.of_apply, Matrix.transpose_apply, Matrix.zero_apply]
      by_cases hi : i₁ = i₂
      · subst hi
        rw [Fintype.sum_eq_single i₁ fun a ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm]]
        simpa [Matrix.mul_apply, mul_comm] using congrFun (congrFun hH21 j₂) j₁
      · refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
        by_cases ha : i₁ = a
        · subst ha; simp [Ne.symm hi]
        · simp [ha]
    have hind_real := (indepFun_matrix_multivariateGaussian_iff (0 : EuclideanSpace ℝ (m × n))
      Matrix.PosSemidef.one R₁ R₂).2 hR12
    let φ : EuclideanSpace ℝ (m × n) → Matrix m n 𝕜 :=
      fun x ↦ Matrix.of fun i j ↦ e.symm (x.ofLp (i, j))
    have hφ_meas : Measurable φ := Measurable.of_eval_matrix _ fun i j ↦
      (RCLike.realLinearIsometryEquiv hI).symm.continuous.measurable.comp
        ((measurable_pi_apply (i, j)).comp (WithLp.measurable_ofLp 2 _))
    have hφ_mp : MeasurePreserving φ (multivariateGaussian 0 (1 : Matrix (m × n) (m × n) ℝ))
        (stdGaussianFieldMatrix 𝕜 m n) := by
      refine ⟨hφ_meas, ?_⟩
      rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
        ← map_stdRealGaussianMatrixGen_entry m n, ← (measurePreserving_realMap_symm hI).map_eq,
        Measure.map_map hφ_meas (WithLp.measurable_toLp 2 _),
        Measure.map_map (hφ_meas.comp (WithLp.measurable_toLp 2 _))
          (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)]
      rfl
    let g₁ : EuclideanSpace ℝ (m × l₁) → Matrix m l₁ 𝕜 :=
      fun x ↦ Matrix.of fun i j ↦ e.symm (x.ofLp (i, j))
    let g₂ : EuclideanSpace ℝ (m × l₂) → Matrix m l₂ 𝕜 :=
      fun x ↦ Matrix.of fun i j ↦ e.symm (x.ofLp (i, j))
    have hg1 : Measurable g₁ := Measurable.of_eval_matrix _ fun i j ↦
      (RCLike.realLinearIsometryEquiv hI).symm.continuous.measurable.comp
        ((measurable_pi_apply (i, j)).comp (WithLp.measurable_ofLp 2 _))
    have hg2 : Measurable g₂ := Measurable.of_eval_matrix _ fun i j ↦
      (RCLike.realLinearIsometryEquiv hI).symm.continuous.measurable.comp
        ((measurable_pi_apply (i, j)).comp (WithLp.measurable_ofLp 2 _))
    have hind_comp := hind_real.comp hg1 hg2
    have h1_eq : (g₁ ∘ fun x ↦ R₁.toEuclideanLin x) = (fun G ↦ G * H₁) ∘ φ := by
      funext x; ext i j
      simp only [g₁, φ, Function.comp_apply, Matrix.of_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, R₁, ite_mul,
        zero_mul, Matrix.mul_apply, map_sum]
      rw [Fintype.sum_eq_single i fun a ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm]]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [H₁r, mul_comm]
    have h2_eq : (g₂ ∘ fun x ↦ R₂.toEuclideanLin x) = (fun G ↦ G * H₂) ∘ φ := by
      funext x; ext i j
      simp only [g₂, φ, Function.comp_apply, Matrix.of_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, R₂, ite_mul,
        zero_mul, Matrix.mul_apply, map_sum]
      rw [Fintype.sum_eq_single i fun a ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm]]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [H₂r, mul_comm]
    rw [h1_eq, h2_eq] at hind_comp
    rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable, ← hφ_mp.map_eq,
      Measure.map_map (hm1.prodMk hm2) hφ_mp.measurable,
      Measure.map_map hm1 hφ_mp.measurable, Measure.map_map hm2 hφ_mp.measurable]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (hm1.comp hφ_mp.measurable).aemeasurable (hm2.comp hφ_mp.measurable).aemeasurable).mp
      hind_comp
  · let e := rclikeComplexRingEquiv 𝕜 hI
    let H₁c : Matrix n l₁ ℂ := H₁.map e; let H₂c : Matrix n l₂ ℂ := H₂.map e
    have horthc : H₁cᴴ * H₂c = 0 := by
      rw [← map_matrix_conjTranspose_of_star (rclikeComplexRingEquiv_star hI),
        ← map_matrix_mul_ringEquiv e, horth, map_matrix_zero_ringEquiv e]
    have hind := (indepFun_mul_right_stdProperComplexGaussianMatrix_of_conjTranspose_mul_eq_zero
      (m := m) horthc).comp (measurable_complexMap_symm (m := m) (n := l₁) hI)
      (measurable_complexMap_symm (m := m) (n := l₂) hI)
    have hmp := measurePreserving_complexMap_symm (m := m) (n := n) hI
    have h1 : ((fun G : Matrix m l₁ ℂ ↦ G.map e.symm) ∘ fun G : Matrix m n ℂ ↦ G * H₁c) =
        (fun G : Matrix m n 𝕜 ↦ G * H₁) ∘ fun G : Matrix m n ℂ ↦ G.map e.symm := by
      funext G; have hH1 : H₁c.map e.symm = H₁ := by ext i j; simp [H₁c]
      simp only [Function.comp_apply, map_matrix_mul_ringEquiv e.symm, hH1]
    have h2 : ((fun G : Matrix m l₂ ℂ ↦ G.map e.symm) ∘ fun G : Matrix m n ℂ ↦ G * H₂c) =
        (fun G : Matrix m n 𝕜 ↦ G * H₂) ∘ fun G : Matrix m n ℂ ↦ G.map e.symm := by
      funext G; have hH2 : H₂c.map e.symm = H₂ := by ext i j; simp [H₂c]
      simp only [Function.comp_apply, map_matrix_mul_ringEquiv e.symm, hH2]
    rw [h1, h2] at hind
    rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable, ← hmp.map_eq,
      Measure.map_map (hm1.prodMk hm2) hmp.measurable,
      Measure.map_map hm1 hmp.measurable, Measure.map_map hm2 hmp.measurable]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (hm1.comp hmp.measurable).aemeasurable (hm2.comp hmp.measurable).aemeasurable).mp hind

private lemma transfer_moment_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {k l : ℕ} (eι : ι ≃ Fin k) (eκ : κ ≃ Fin l) {f : Matrix ι κ 𝕜 → ℝ} (hf : Measurable f)
    {fR : Matrix (Fin k) (Fin l) ℝ → ℝ} {fC : Matrix (Fin k) (Fin l) ℂ → ℝ} {V : ℝ}
    (hR_eq : ∀ hI G, f ((G.submatrix eι eκ).map (RCLike.realRingEquiv hI).symm) = fR G)
    (hC_eq : ∀ hI G, f ((G.submatrix eι eκ).map (rclikeComplexRingEquiv 𝕜 hI).symm) = fC G)
    (hR : Integrable fR (stdGaussianMatrix k l) ∧ ∫ G, fR G ∂(stdGaussianMatrix k l) = V)
    (hC : Integrable fC (stdProperComplexGaussianMatrix (Fin k) (Fin l)) ∧
      ∫ G, fC G ∂(stdProperComplexGaussianMatrix (Fin k) (Fin l)) = V) :
    Integrable f (stdGaussianFieldMatrix 𝕜 ι κ) ∧ ∫ G, f G ∂(stdGaussianFieldMatrix 𝕜 ι κ) = V := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · have hmp := measurePreserving_realFin_to_field_equiv (𝕜 := 𝕜) eι eκ hI
    refine ⟨?_, ?_⟩
    · rw [← hmp.map_eq, integrable_map_measure hf.aestronglyMeasurable hmp.measurable.aemeasurable]
      exact hR.1.congr (ae_of_all _ fun G ↦ (hR_eq hI G).symm)
    · rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
      exact (integral_congr_ae (ae_of_all _ (hR_eq hI))).trans hR.2
  · have hmp := measurePreserving_complexFin_to_field_equiv (𝕜 := 𝕜) eι eκ hI
    refine ⟨?_, ?_⟩
    · rw [← hmp.map_eq, integrable_map_measure hf.aestronglyMeasurable hmp.measurable.aemeasurable]
      exact hC.1.congr (ae_of_all _ fun G ↦ (hC_eq hI G).symm)
    · rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
      exact (integral_congr_ae (ae_of_all _ (hC_eq hI))).trans hC.2

private lemma transfer_moment_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {k l : ℕ} (eι : ι ≃ Fin k) (eκ : κ ≃ Fin l) {f : Matrix ι κ 𝕜 → ℝ} (hf : Measurable f)
    {fR : Matrix (Fin k) (Fin l) ℝ → ℝ} {fC : Matrix (Fin k) (Fin l) ℂ → ℝ} {B : ℝ}
    (hR_eq : ∀ hI G, f ((G.submatrix eι eκ).map (RCLike.realRingEquiv hI).symm) = fR G)
    (hC_eq : ∀ hI G, f ((G.submatrix eι eκ).map (rclikeComplexRingEquiv 𝕜 hI).symm) = fC G)
    (hR : Integrable fR (stdGaussianMatrix k l) ∧ ∫ G, fR G ∂(stdGaussianMatrix k l) ≤ B)
    (hC : Integrable fC (stdProperComplexGaussianMatrix (Fin k) (Fin l)) ∧
      ∫ G, fC G ∂(stdProperComplexGaussianMatrix (Fin k) (Fin l)) ≤ B) :
    Integrable f (stdGaussianFieldMatrix 𝕜 ι κ) ∧ ∫ G, f G ∂(stdGaussianFieldMatrix 𝕜 ι κ) ≤ B := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · have hmp := measurePreserving_realFin_to_field_equiv (𝕜 := 𝕜) eι eκ hI
    refine ⟨?_, ?_⟩
    · rw [← hmp.map_eq, integrable_map_measure hf.aestronglyMeasurable hmp.measurable.aemeasurable]
      exact hR.1.congr (ae_of_all _ fun G ↦ (hR_eq hI G).symm)
    · rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
      exact (integral_congr_ae (ae_of_all _ (hR_eq hI))).trans_le hR.2
  · have hmp := measurePreserving_complexFin_to_field_equiv (𝕜 := 𝕜) eι eκ hI
    refine ⟨?_, ?_⟩
    · rw [← hmp.map_eq, integrable_map_measure hf.aestronglyMeasurable hmp.measurable.aemeasurable]
      exact hC.1.congr (ae_of_all _ fun G ↦ (hC_eq hI G).symm)
    · rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
      exact (integral_congr_ae (ae_of_all _ (hC_eq hI))).trans_le hC.2

private lemma integrable_and_integral_frobenius_mul_mul_real {m r k n : ℕ}
    (S : Matrix (Fin m) (Fin r) ℝ) (T : Matrix (Fin k) (Fin n) ℝ) :
    Integrable (fun G : Matrix (Fin r) (Fin k) ℝ ↦ ‖S * G * T‖ ^ 2) (stdGaussianMatrix r k) ∧
      ∫ G : Matrix (Fin r) (Fin k) ℝ, ‖S * G * T‖ ^ 2 ∂(stdGaussianMatrix r k) =
        ‖S‖ ^ 2 * ‖T‖ ^ 2 := by
  have htr_exp (G : Matrix (Fin r) (Fin k) ℝ) :
      ‖S * G * T‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n,
          (∑ a : Fin r, ∑ b : Fin k, (S i a * T b j) * G a b) ^ 2 := by
    have h1 : ‖S * G * T‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ((S * G * T) i j) ^ 2 := by
      have hof := ofReal_frobenius_norm_sq (S * G * T)
      rw [RCLike.ofReal_real_eq_id, id_eq] at hof
      rw [hof]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_trivial, sq]; exact Finset.sum_comm
    rw [h1]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmem_ent (i : Fin m) (j : Fin n) :
      MemLp (fun G : Matrix (Fin r) (Fin k) ℝ ↦
        ∑ a : Fin r, ∑ b : Fin k, (S i a * T b j) * G a b) 2 (stdGaussianMatrix r k) :=
    memLp_finsetSum Finset.univ fun a _ ↦ memLp_finsetSum Finset.univ fun b _ ↦ by
      simpa [stdGaussianMatrix_def] using
        (memLp_apply_matrixNormalMeasure (0 : Matrix (Fin r) (Fin k) ℝ) 1 1 a b 2).const_mul
          (S i a * T b j)
  have hint : Integrable (fun G : Matrix (Fin r) (Fin k) ℝ ↦ ‖S * G * T‖ ^ 2)
      (stdGaussianMatrix r k) := by
    simp_rw [htr_exp]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hmem_ent i j).integrable_sq
  have hent_int (i : Fin m) (j : Fin n) :
      ∫ G, (∑ a : Fin r, ∑ b : Fin k, (S i a * T b j) * G a b) ^ 2 ∂(stdGaussianMatrix r k) =
        (∑ a : Fin r, (S i a) ^ 2) * ∑ b : Fin k, (T b j) ^ 2 := by
    let c : Fin r × Fin k → ℝ := fun q ↦ S i q.1 * T q.2 j
    have hmp := measurePreserving_entry_stdGaussianMatrix r k
    have hcont : Continuous (fun x : Fin r × Fin k → ℝ ↦ (∑ q : Fin r × Fin k, c q * x q) ^ 2) := by
      fun_prop
    have him := integral_map (μ := stdGaussianMatrix r k) hmp.measurable.aemeasurable
      hcont.aestronglyMeasurable
    rw [hmp.map_eq] at him
    have hfn_eq : ∫ G, (∑ a : Fin r, ∑ b : Fin k, (S i a * T b j) * G a b) ^ 2
          ∂(stdGaussianMatrix r k) =
        ∫ x : Fin r × Fin k → ℝ, (∑ q : Fin r × Fin k, c q * x q) ^ 2
          ∂(Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1) := by
      rw [him]; exact integral_congr_ae (ae_of_all _ fun G ↦ by simp [Fintype.sum_prod_type, c])
    rw [hfn_eq]
    have hcoord_mem (q : Fin r × Fin k) :
        MemLp (fun x : Fin r × Fin k → ℝ ↦ c q * x q) 2
          (Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1) :=
      ((memLp_id_gaussianReal 2).const_mul (c q)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin r × Fin k ↦ gaussianReal 0 1) q)
    have hmem_lin : MemLp (fun x : Fin r × Fin k → ℝ ↦ ∑ q : Fin r × Fin k, c q * x q) 2
        (Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1) :=
      memLp_finsetSum Finset.univ fun q _ ↦ hcoord_mem q
    have hmean0 : ∫ x, ∑ q : Fin r × Fin k, c q * x q
        ∂(Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1) = 0 := by
      rw [integral_finsetSum Finset.univ fun q _ ↦ (hcoord_mem q).integrable one_le_two]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hmq := measurePreserving_eval (fun _ : Fin r × Fin k ↦ gaussianReal 0 1) q
      rw [integral_const_mul,
        show (∫ a : Fin r × Fin k → ℝ, a q ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) =
            ∫ t : ℝ, t ∂gaussianReal 0 1 by
          have himq := integral_map (μ := Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1)
            hmq.measurable.aemeasurable (continuous_id (X := ℝ)).aestronglyMeasurable
          rw [hmq.map_eq] at himq; exact himq.symm,
        integral_id_gaussianReal, mul_zero]
    have hvar := variance_eq_sub hmem_lin
    simp only [Pi.pow_apply] at hvar
    rw [hmean0, zero_pow two_ne_zero, sub_zero] at hvar
    rw [← hvar, show (fun x : Fin r × Fin k → ℝ ↦ ∑ q : Fin r × Fin k, c q * x q) =
        ∑ q : Fin r × Fin k, fun x : Fin r × Fin k → ℝ ↦ c q * x q by funext x; simp,
      variance_sum_pi (X := fun q (t : ℝ) ↦ c q * t)
        (fun q ↦ (memLp_id_gaussianReal 2).const_mul (c q))]
    have hterm : ∀ q : Fin r × Fin k, Var[fun t : ℝ ↦ c q * t; gaussianReal 0 1] = c q ^ 2 := by
      intro q; change Var[fun t : ℝ ↦ c q * (id t); gaussianReal 0 1] = c q ^ 2
      rw [variance_const_mul, variance_id_gaussianReal, NNReal.coe_one, mul_one]
    simp_rw [hterm, c, mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  refine ⟨hint, ?_⟩
  simp_rw [htr_exp]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hmem_ent i j).integrable_sq]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ (hmem_ent _ j).integrable_sq,
    hent_int, ← Finset.mul_sum, ← Finset.sum_mul]
  have hS : ‖S‖ ^ 2 = ∑ i : Fin m, ∑ a : Fin r, (S i a) ^ 2 := by
    have hof := ofReal_frobenius_norm_sq S; rw [RCLike.ofReal_real_eq_id, id_eq] at hof
    rw [hof]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, sq]; exact Finset.sum_comm
  have hT : ‖T‖ ^ 2 = ∑ j : Fin n, ∑ b : Fin k, (T b j) ^ 2 := by
    have hof := ofReal_frobenius_norm_sq T; rw [RCLike.ofReal_real_eq_id, id_eq] at hof
    rw [hof]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, sq]
  rw [hS, hT]

private lemma integrable_and_integral_frobenius_mul_mul_field
    {r m n l : Type*} [Fintype r] [Fintype m] [Fintype n] [Fintype l]
    (S : Matrix r m 𝕜) (T : Matrix n l 𝕜) :
    Integrable (fun G : Matrix m n 𝕜 ↦ ‖S * G * T‖ ^ 2) (stdGaussianFieldMatrix 𝕜 m n) ∧
      ∫ G : Matrix m n 𝕜, ‖S * G * T‖ ^ 2 ∂(stdGaussianFieldMatrix 𝕜 m n) =
        ‖S‖ ^ 2 * ‖T‖ ^ 2 := by
  have hmeas : Measurable (fun G : Matrix m n 𝕜 ↦ ‖S * G * T‖ ^ 2) :=
    ((measurable_frobenius_norm_field (𝕜 := 𝕜)).comp
      (TauCeti.measurable_matrix_mul.comp
        ((TauCeti.measurable_matrix_mul.comp (measurable_const.prodMk measurable_id)).prodMk
          measurable_const))).pow_const 2
  by_cases hI : (RCLike.I : 𝕜) = 0
  · let e := RCLike.realRingEquiv hI
    let Sr := (S.map e).submatrix (Fintype.equivFin r).symm (Fintype.equivFin m).symm
    let Tr := (T.map e).submatrix (Fintype.equivFin n).symm (Fintype.equivFin l).symm
    have hmp := measurePreserving_realFin_to_field_equiv (𝕜 := 𝕜)
      (Fintype.equivFin m) (Fintype.equivFin n) hI
    have hnorm : ∀ x : 𝕜, ‖e x‖ = ‖x‖ := (RCLike.realLinearIsometryEquiv hI).norm_map
    have hcongr (G : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ) :
        ‖S * (G.submatrix (Fintype.equivFin m) (Fintype.equivFin n)).map e.symm * T‖ ^ 2 =
          ‖Sr * G * Tr‖ ^ 2 := by
      have hEq : (S * (G.submatrix (Fintype.equivFin m) (Fintype.equivFin n)).map e.symm * T).map e
          = (Sr * G * Tr).submatrix (Fintype.equivFin r) (Fintype.equivFin l) := by
        ext i j
        simp only [map_matrix_mul_ringEquiv e, Matrix.map_map, Function.comp_def,
          RingEquiv.apply_symm_apply, Matrix.map_id', Matrix.submatrix_apply, Matrix.mul_apply, Sr,
          Tr]
        rw [← (Fintype.equivFin n).sum_comp]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [← (Fintype.equivFin m).sum_comp]; simp
      rw [← map_matrix_frobenius_norm hnorm, hEq, frobenius_norm_submatrix_equiv]
    obtain ⟨hRi, hRv⟩ := integrable_and_integral_frobenius_mul_mul_real Sr Tr
    refine ⟨?_, ?_⟩
    · rw [← hmp.map_eq,
        integrable_map_measure hmeas.aestronglyMeasurable hmp.measurable.aemeasurable]
      exact hRi.congr (ae_of_all _ fun G ↦ (hcongr G).symm)
    · rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
      exact (integral_congr_ae (ae_of_all _ hcongr)).trans <|
        hRv.trans (by rw [frobenius_norm_submatrix_equiv, frobenius_norm_submatrix_equiv,
          map_matrix_frobenius_norm hnorm S, map_matrix_frobenius_norm hnorm T])
  · classical
    let e := rclikeComplexRingEquiv 𝕜 hI
    let Sc : Matrix r m ℂ := S.map e; let Tc : Matrix n l ℂ := T.map e
    have hmp := measurePreserving_complexMap_symm (m := m) (n := n) hI
    have hnorm : ∀ x : 𝕜, ‖e x‖ = ‖x‖ := rclikeComplexRingEquiv_norm hI
    have hcongr (G : Matrix m n ℂ) : ‖S * G.map e.symm * T‖ ^ 2 = ‖Sc * G * Tc‖ ^ 2 := by
      rw [← map_matrix_frobenius_norm hnorm (S * G.map e.symm * T)]
      have hEq : (S * G.map e.symm * T).map e = Sc * G * Tc := by
        rw [map_matrix_mul_ringEquiv e, map_matrix_mul_ringEquiv e]
        have hG : (G.map e.symm).map e = G := by ext i j; simp
        rw [hG]
      rw [hEq]
    refine ⟨?_, ?_⟩
    · rw [← hmp.map_eq,
        integrable_map_measure hmeas.aestronglyMeasurable hmp.measurable.aemeasurable]
      exact (integrable_frobenius_norm_mul_mul_stdProperComplexGaussianMatrix_sq Sc Tc).congr
        (ae_of_all _ fun G ↦ (hcongr G).symm)
    · rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
      exact (integral_congr_ae (ae_of_all _ hcongr)).trans <|
        (integral_frobenius_norm_mul_mul_stdProperComplexGaussianMatrix_sq Sc Tc).trans
          (by rw [map_matrix_frobenius_norm hnorm S, map_matrix_frobenius_norm hnorm T])

/-- **Integrability of `‖S * G * T‖_F ^ 2`** under `stdGaussianFieldMatrix 𝕜 m n` over `𝕜`. -/
theorem integrable_frobenius_norm_mul_mul_stdGaussianFieldMatrix_sq
    {r m n l : Type*} [Fintype r] [Fintype m] [Fintype n] [Fintype l]
    (S : Matrix r m 𝕜) (T : Matrix n l 𝕜) :
    Integrable (fun G : Matrix m n 𝕜 ↦ ‖S * G * T‖ ^ 2) (stdGaussianFieldMatrix 𝕜 m n) :=
  (integrable_and_integral_frobenius_mul_mul_field S T).1

/-- **Exact fixed-matrix Frobenius second moment over `[RCLike 𝕜]`** (Halko–Martinsson–Tropp
Proposition A.1): `𝔼[‖S * G * T‖_F ^ 2] = ‖S‖_F ^ 2 * ‖T‖_F ^ 2`. -/
theorem integral_frobenius_norm_mul_mul_stdGaussianFieldMatrix_sq
    {r m n l : Type*} [Fintype r] [Fintype m] [Fintype n] [Fintype l]
    (S : Matrix r m 𝕜) (T : Matrix n l 𝕜) :
    ∫ G : Matrix m n 𝕜, ‖S * G * T‖ ^ 2 ∂(stdGaussianFieldMatrix 𝕜 m n) =
      ‖S‖ ^ 2 * ‖T‖ ^ 2 :=
  (integrable_and_integral_frobenius_mul_mul_field S T).2

/-! ### 3. Full Row Rank and Pseudoinverse Second Moments over `[RCLike 𝕜]` -/

/-- Borel measurability of the set `{G : Matrix k n 𝕜 | (G * Gᴴ).PosDef}`. -/
theorem measurableSet_posDef_mul_conjTranspose (k n : Type*) [Finite k] [Fintype n] :
    MeasurableSet {G : Matrix k n 𝕜 | (G * Gᴴ).PosDef} := by
  classical
  let _ := Fintype.ofFinite k
  let e : Matrix k n 𝕜 → Matrix (Fin (Fintype.card k)) (Fin (Fintype.card n)) 𝕜 :=
    fun G ↦ G.submatrix (Fintype.equivFin k).symm (Fintype.equivFin n).symm
  have he_meas : Measurable e := Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  by_cases hI : (RCLike.I : 𝕜) = 0
  · let er := RCLike.realRingEquiv hI
    let φ : Matrix k n 𝕜 → selfAdjoint.submodule ℝ (Matrix (Fin (Fintype.card k))
        (Fin (Fintype.card k)) ℝ) := fun G ↦ gramSym ((e G).map er)
    have hφ_meas : Measurable φ :=
      (measurable_gramSym (Fintype.card k) (Fintype.card n)).comp <|
        (Measurable.of_eval_matrix _ fun _ _ ↦
          (RCLike.realLinearIsometryEquiv hI).continuous.measurable.comp
            Matrix.measurable_apply).comp he_meas
    have hpre : {G : Matrix k n 𝕜 | (G * Gᴴ).PosDef} =
        φ ⁻¹' {W | (W : Matrix (Fin (Fintype.card k)) (Fin (Fintype.card k)) ℝ).PosDef} := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, φ, coe_gramSym]
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        ← map_matrix_conjTranspose_of_star (rclikeRealRingEquiv_star hI),
        ← map_matrix_mul_ringEquiv er,
        map_matrix_posDef_iff_of_isometry er (rclikeRealRingEquiv_star hI) (fun _ ↦ rfl)]
      have hmul : e G * (e G)ᴴ = (G * Gᴴ).submatrix (Fintype.equivFin k).symm
          (Fintype.equivFin k).symm := by
        rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
      rw [hmul, posDef_submatrix_equiv_iff]
    rw [hpre]; exact (isOpen_posDefMatrix (Fintype.card k)).measurableSet.preimage hφ_meas
  · let ec := rclikeComplexRingEquiv 𝕜 hI
    let φ : Matrix k n 𝕜 → selfAdjoint.submodule ℝ (Matrix (Fin (Fintype.card k))
        (Fin (Fintype.card k)) ℂ) := fun G ↦ complexGramHerm ((e G).map ec)
    have hφ_meas : Measurable φ :=
      (measurable_complexGramHerm (Fintype.card k) (Fin (Fintype.card n))).comp <|
        (Measurable.of_eval_matrix _ fun _ _ ↦
          (rclikeComplexLIE 𝕜 hI).continuous.measurable.comp Matrix.measurable_apply).comp he_meas
    have hpre : {G : Matrix k n 𝕜 | (G * Gᴴ).PosDef} =
        φ ⁻¹' {W | (W : Matrix (Fin (Fintype.card k)) (Fin (Fintype.card k)) ℂ).PosDef} := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, φ, coe_complexGramHerm]
      rw [← map_matrix_conjTranspose_of_star (rclikeComplexRingEquiv_star hI),
        ← map_matrix_mul_ringEquiv ec,
        map_matrix_posDef_iff_of_isometry ec (rclikeComplexRingEquiv_star hI) (fun _ ↦ rfl)]
      have hmul : e G * (e G)ᴴ = (G * Gᴴ).submatrix (Fintype.equivFin k).symm
          (Fintype.equivFin k).symm := by
        rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
      rw [hmul, posDef_submatrix_equiv_iff]
    rw [hpre]; exact (isOpen_posDefHermMat (Fintype.card k)).measurableSet.preimage hφ_meas

/-- When `Fintype.card k ≤ Fintype.card n`, a standard Gaussian matrix `G ~ stdGaussianFieldMatrix`
almost surely has positive-definite Gram matrix `G * Gᴴ`. -/
theorem ae_posDef_mul_conjTranspose_stdGaussianFieldMatrix
    {k n : Type*} [Fintype k] [Fintype n] (hkn : Fintype.card k ≤ Fintype.card n) :
    ∀ᵐ G ∂stdGaussianFieldMatrix 𝕜 k n, (G * Gᴴ).PosDef := by
  have hms := measurableSet_posDef_mul_conjTranspose (𝕜 := 𝕜) k n
  by_cases hI : (RCLike.I : 𝕜) = 0
  · let e := RCLike.realRingEquiv hI
    have hmp := measurePreserving_realFin_to_field_equiv (𝕜 := 𝕜)
      (Fintype.equivFin k) (Fintype.equivFin n) hI
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hms]
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix hkn] with G hG
    have hmul : ((G.submatrix (Fintype.equivFin k) (Fintype.equivFin n)).map e.symm) *
        ((G.submatrix (Fintype.equivFin k) (Fintype.equivFin n)).map e.symm)ᴴ =
        ((G * Gᵀ).submatrix (Fintype.equivFin k) (Fintype.equivFin k)).map e.symm := by
      rw [← map_matrix_conjTranspose_of_star (rclikeRealRingEquiv_symm_star hI),
        ← map_matrix_mul_ringEquiv e.symm, Matrix.conjTranspose_submatrix,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.submatrix_mul_equiv]
    rw [hmul]
    exact (map_matrix_posDef_iff_of_isometry e.symm (rclikeRealRingEquiv_symm_star hI)
      (fun r ↦ RCLike.ofReal_re r) _).mpr ((posDef_submatrix_equiv_iff _ _).mpr hG)
  · let e := rclikeComplexRingEquiv 𝕜 hI
    have hmp := measurePreserving_complexFin_to_field_equiv (𝕜 := 𝕜)
      (Fintype.equivFin k) (Fintype.equivFin n) hI
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hms]
    filter_upwards [ae_posDef_mul_conjTranspose_stdProperComplexGaussianMatrix hkn] with G hG
    have hmul : ((G.submatrix (Fintype.equivFin k) (Fintype.equivFin n)).map e.symm) *
        ((G.submatrix (Fintype.equivFin k) (Fintype.equivFin n)).map e.symm)ᴴ =
        ((G * Gᴴ).submatrix (Fintype.equivFin k) (Fintype.equivFin k)).map e.symm := by
      rw [← map_matrix_conjTranspose_of_star (rclikeComplexRingEquiv_symm_star hI),
        ← map_matrix_mul_ringEquiv e.symm, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv]
    rw [hmul]
    exact (map_matrix_posDef_iff_of_isometry e.symm (rclikeComplexRingEquiv_symm_star hI)
      (fun w ↦ by simp [e, rclikeComplexRingEquiv]) _).mpr
      ((posDef_submatrix_equiv_iff _ _).mpr hG)

/-- If `(G * Gᴴ).PosDef`, then `G.vecMul` is injective, `G.pinv = Gᴴ * (G * Gᴴ)⁻¹`,
`G * G.pinv = 1`, and `G.pinvᴴ * G.pinv = (G * Gᴴ)⁻¹`. -/
theorem pinv_props_of_posDef_mul_conjTranspose {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n]
    {G : Matrix k n 𝕜} (hG : (G * Gᴴ).PosDef) :
    Function.Injective G.vecMul ∧ G.pinv = Gᴴ * (G * Gᴴ)⁻¹ ∧
      G * G.pinv = 1 ∧ G.pinvᴴ * G.pinv = (G * Gᴴ)⁻¹ := by
  have hinj : Function.Injective G.vecMul := by
    intro u v huv
    have h0 : (u - v) ᵥ* G = 0 := by rw [Matrix.sub_vecMul, sub_eq_zero]; exact huv
    by_contra hne
    have hpos := hG.re_dotProduct_pos (x := star (u - v))
      (fun h ↦ hne (sub_eq_zero.mp (star_eq_zero.mp h)))
    have hzero : star (star (u - v)) ⬝ᵥ (G * Gᴴ) *ᵥ star (u - v) = 0 := by
      rw [star_star, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, h0, zero_dotProduct]
    rw [hzero, map_zero] at hpos; exact lt_irrefl 0 hpos
  have hpinv : G.pinv = Gᴴ * (G * Gᴴ)⁻¹ := Matrix.pinv_eq_of_vecMul_injective hinj
  have hunit : IsUnit (G * Gᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hright : G * G.pinv = 1 := by
    rw [hpinv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit]
  have hgram : G.pinvᴴ * G.pinv = (G * Gᴴ)⁻¹ := by
    have hherm : ((G * Gᴴ)⁻¹)ᴴ = (G * Gᴴ)⁻¹ := by
      rw [Matrix.conjTranspose_nonsing_inv, hG.isHermitian.eq]
    rw [hpinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hherm,
      Matrix.mul_assoc, ← Matrix.mul_assoc G, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
  exact ⟨hinj, hpinv, hright, hgram⟩

private lemma integrable_and_integral_frobenius_pinv_sq_real {k p : ℕ} (hp : 2 ≤ p) :
    Integrable (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦ ‖G.pinv‖ ^ 2)
        (stdGaussianMatrix k (k + p)) ∧
      ∫ G : Matrix (Fin k) (Fin (k + p)) ℝ, ‖G.pinv‖ ^ 2 ∂(stdGaussianMatrix k (k + p)) =
        (k : ℝ) / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := k) (n := k + p)
    (Nat.le_add_right k p)
  rw [Nat.cast_add] at hmap
  let trL : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin k) ℝ ℝ ∘ₗ
      (selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)).subtype).toContinuousLinearMap
  have htr_iw : Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
      (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace) (nonsingularWishartMeasure ((k : ℝ) + p) 1) := by
    have hi := trL.integrable_comp (integrable_id_inverseWishartMeasure (p := k)
      (n := (k : ℝ) + p) Matrix.PosDef.one (by linarith))
    rw [inverseWishartMeasure_def, inv_one,
      integrable_map_measure trL.continuous.aestronglyMeasurable
        measurable_symmetricInv.aemeasurable] at hi
    exact hi.congr (ae_of_all _ fun W ↦ by simp [trL, coe_symmetricInv])
  have htr_G : Integrable (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦ ((G * Gᵀ)⁻¹).trace)
      (stdGaussianMatrix k (k + p)) := by
    rw [← hmap] at htr_iw
    exact ((integrable_map_measure htr_iw.aestronglyMeasurable
      (measurable_gramSym k (k + p)).aemeasurable).mp htr_iw).congr
      (ae_of_all _ fun G ↦ by simp [Function.comp_apply, coe_gramSym])
  have hae : (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦ ((G * Gᵀ)⁻¹).trace) =ᵐ[stdGaussianMatrix k
      (k + p)] fun G ↦ ‖G.pinv‖ ^ 2 := by
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p)
      (Nat.le_add_right k p)] with G hG
    have hof := ofReal_frobenius_norm_sq G.pinv
    rw [RCLike.ofReal_real_eq_id, id_eq, Matrix.conjTranspose_eq_transpose_of_trivial,
      (pinv_eq_of_posDef_mul_transpose hG).2.2.2] at hof
    exact hof.symm
  refine ⟨htr_G.congr hae, ?_⟩
  rw [← integral_congr_ae hae]
  have him : ∫ G : Matrix (Fin k) (Fin (k + p)) ℝ, ((G * Gᵀ)⁻¹).trace
        ∂(stdGaussianMatrix k (k + p)) =
      ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ),
        (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace ∂(nonsingularWishartMeasure ((k : ℝ) + p) 1) := by
    rw [← hmap]
    refine (integral_congr_ae (ae_of_all _ fun G ↦ by rw [← coe_gramSym G])).trans ?_
    exact (integral_map (measurable_gramSym k (k + p)).aemeasurable
      (hmap.symm ▸ htr_iw.aestronglyMeasurable)).symm
  rw [him, integral_trace_inv_nonsingularWishartMeasure_one k hp]

open scoped Matrix.Norms.L2Operator in
private lemma integrable_and_integral_l2OpNorm_pinv_sq_real {k p : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) :
    Integrable (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦ ‖G.pinv‖ ^ 2)
        (stdGaussianMatrix k (k + p)) ∧
      ∫ G : Matrix (Fin k) (Fin (k + p)) ℝ, ‖G.pinv‖ ^ 2 ∂(stdGaussianMatrix k (k + p)) ≤
        (Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) ^ 2 - 1) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := k) (n := k + p)
    (Nat.le_add_right k p)
  rw [Nat.cast_add] at hmap
  have hwish_int := integrable_inv_minEigenvalue_nonsingularWishartMeasure hk hp
  have hG_int : Integrable (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦
      (wishartMinEigenvalue (gramSym G))⁻¹) (stdGaussianMatrix k (k + p)) := by
    rw [← hmap] at hwish_int
    exact (integrable_map_measure hwish_int.aestronglyMeasurable
      (measurable_gramSym k (k + p)).aemeasurable).mp hwish_int
  have hae : (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦
      (wishartMinEigenvalue (gramSym G))⁻¹) =ᵐ[stdGaussianMatrix k (k + p)]
      fun G ↦ ‖G.pinv‖ ^ 2 := by
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p)
      (Nat.le_add_right k p)] with G hG
    have hW : (gramSym G : Matrix (Fin k) (Fin k) ℝ).PosDef := by simpa [coe_gramSym] using hG
    have hnorm_sq : ‖G.pinv‖ ^ 2 = (wishartMinEigenvalue (gramSym G))⁻¹ := by
      have hcs : ‖G.pinvᴴ * G.pinv‖ = ‖G.pinv‖ * ‖G.pinv‖ :=
        Matrix.l2_opNorm_conjTranspose_mul_self G.pinv
      rw [Matrix.conjTranspose_eq_transpose_of_trivial,
        (pinv_eq_of_posDef_mul_transpose hG).2.2.2] at hcs
      have hcfc := l2_opNorm_cfcSqrt_inv_eq hk (W := gramSym G) hW
      have hsq := congrArg (· ^ 2) hcfc
      have hmin_pos : 0 < wishartMinEigenvalue (gramSym G) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact wishartMinEigenvalue_pos hW
      rw [inv_pow, Real.sq_sqrt hmin_pos.le, coe_gramSym] at hsq
      have hS_sq : ‖(CFC.sqrt (G * Gᵀ)⁻¹).toEuclideanLin.toContinuousLinearMap‖ ^ 2 =
          ‖(G * Gᵀ)⁻¹‖ := by
        have hS_cs : ‖(CFC.sqrt (G * Gᵀ)⁻¹)ᴴ * CFC.sqrt (G * Gᵀ)⁻¹‖ =
            ‖CFC.sqrt (G * Gᵀ)⁻¹‖ * ‖CFC.sqrt (G * Gᵀ)⁻¹‖ :=
          Matrix.l2_opNorm_conjTranspose_mul_self _
        have hS_herm : (CFC.sqrt (G * Gᵀ)⁻¹)ᴴ = CFC.sqrt (G * Gᵀ)⁻¹ :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
        rw [hS_herm, CFC.sqrt_mul_sqrt_self _ hG.inv.posSemidef.nonneg] at hS_cs
        change ‖CFC.sqrt (G * Gᵀ)⁻¹‖ ^ 2 = ‖(G * Gᵀ)⁻¹‖
        rw [sq, ← hS_cs]
      rw [← hsq, hS_sq, hcs, sq]
    exact hnorm_sq.symm
  refine ⟨hG_int.congr hae, ?_⟩
  rw [← integral_congr_ae hae]
  have him : ∫ G : Matrix (Fin k) (Fin (k + p)) ℝ, (wishartMinEigenvalue (gramSym G))⁻¹
        ∂(stdGaussianMatrix k (k + p)) =
      ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ), (wishartMinEigenvalue W)⁻¹
        ∂(nonsingularWishartMeasure ((k : ℝ) + p) 1) := by
    rw [← hmap]
    exact (integral_map (measurable_gramSym k (k + p)).aemeasurable
      (hmap.symm ▸ hwish_int.aestronglyMeasurable)).symm
  rw [him]
  refine (integral_inv_minEigenvalue_nonsingularWishartMeasure_le_universal hk hp).trans ?_
  have h1 : (17 / 20 : ℝ) * ((Real.exp 1) ^ 2 * ((k : ℝ) + p) / (p : ℝ) ^ 2) ≤
      1 * ((Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) ^ 2 - 1)) := by
    refine mul_le_mul (by norm_num) ?_ (by positivity) zero_le_one
    exact div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by linarith)
  simpa only [one_mul] using h1

private lemma pinv_frobenius_sq_moment_field {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℕ}
    (hcard : Fintype.card κ = Fintype.card ι + p) (hp : 2 ≤ p) :
    Integrable (fun G : Matrix ι κ 𝕜 ↦ ‖G.pinv‖ ^ 2) (stdGaussianFieldMatrix 𝕜 ι κ) ∧
      ∫ G : Matrix ι κ 𝕜, ‖G.pinv‖ ^ 2 ∂(stdGaussianFieldMatrix 𝕜 ι κ) ≤
        (Fintype.card ι : ℝ) / ((p : ℝ) - 1) := by
  let k := Fintype.card ι
  let eκ : κ ≃ Fin (k + p) := (Fintype.equivFin κ).trans (finCongr hcard)
  refine transfer_moment_le (Fintype.equivFin ι) eκ
    (((measurable_frobenius_norm_field (𝕜 := 𝕜)).comp
      (measurable_matrix_pinv_field (𝕜 := 𝕜))).pow_const 2)
    (fun hI G ↦ by
      dsimp only [Function.comp_apply]
      rw [← map_matrix_pinv_of_starRingEquiv _ (rclikeRealRingEquiv_symm_star hI),
        map_matrix_frobenius_norm (f := ⇑(RCLike.realRingEquiv hI).symm)
          (RCLike.realLinearIsometryEquiv hI).symm.norm_map,
        pinv_submatrix_equiv, frobenius_norm_submatrix_equiv])
    (fun hI G ↦ by
      dsimp only [Function.comp_apply]
      rw [← map_matrix_pinv_of_starRingEquiv _ (rclikeComplexRingEquiv_symm_star hI),
        map_matrix_frobenius_norm (f := ⇑(rclikeComplexRingEquiv 𝕜 hI).symm)
          (rclikeComplexLIE 𝕜 hI).symm.norm_map,
        pinv_submatrix_equiv, frobenius_norm_submatrix_equiv])
    ⟨(integrable_and_integral_frobenius_pinv_sq_real hp).1,
     (integrable_and_integral_frobenius_pinv_sq_real hp).2.le⟩
    ⟨integrable_frobenius_norm_pinv_sq_stdProperComplexGaussianMatrix (by omega),
     integral_frobenius_norm_pinv_sq_stdProperComplexGaussianMatrix_le hp⟩

/-- **Integrability of `‖G.pinv‖_F ^ 2`** over `[RCLike 𝕜]` when `card κ = card ι + p`, `p ≥ 2`. -/
theorem integrable_frobenius_norm_pinv_sq_stdGaussianFieldMatrix
    {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℕ}
    (hcard : Fintype.card κ = Fintype.card ι + p) (hp : 2 ≤ p) :
    Integrable (fun G : Matrix ι κ 𝕜 ↦ ‖G.pinv‖ ^ 2) (stdGaussianFieldMatrix 𝕜 ι κ) :=
  (pinv_frobenius_sq_moment_field hcard hp).1

/-- **Unified Frobenius pseudoinverse second-moment bound** (Halko–Martinsson–Tropp Prop. A.6):
for `[RCLike 𝕜]`, `card κ = card ι + p`, and `p ≥ 2`, `𝔼[‖G.pinv‖_F ^ 2] ≤ card ι / (p - 1)`. -/
theorem integral_frobenius_norm_pinv_sq_stdGaussianFieldMatrix_le
    {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℕ}
    (hcard : Fintype.card κ = Fintype.card ι + p) (hp : 2 ≤ p) :
    ∫ G : Matrix ι κ 𝕜, ‖G.pinv‖ ^ 2 ∂(stdGaussianFieldMatrix 𝕜 ι κ) ≤
      (Fintype.card ι : ℝ) / ((p : ℝ) - 1) :=
  (pinv_frobenius_sq_moment_field hcard hp).2

open scoped Matrix.Norms.L2Operator in
private lemma pinv_l2OpNorm_sq_moment_field {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {p : ℕ} (hk : 1 ≤ Fintype.card ι) (hcard : Fintype.card κ = Fintype.card ι + p)
    (hp : 2 ≤ p) :
    Integrable (fun G : Matrix ι κ 𝕜 ↦ ‖G.pinv‖ ^ 2) (stdGaussianFieldMatrix 𝕜 ι κ) ∧
      ∫ G : Matrix ι κ 𝕜, ‖G.pinv‖ ^ 2 ∂(stdGaussianFieldMatrix 𝕜 ι κ) ≤
        (Real.exp 1) ^ 2 * ((Fintype.card ι : ℝ) + p) / ((p : ℝ) ^ 2 - 1) := by
  let k := Fintype.card ι
  let eκ : κ ≃ Fin (k + p) := (Fintype.equivFin κ).trans (finCongr hcard)
  refine transfer_moment_le (Fintype.equivFin ι) eκ
    (((measurable_l2_opNorm_field (𝕜 := 𝕜)).comp
      (measurable_matrix_pinv_field (𝕜 := 𝕜))).pow_const 2)
    (fun hI G ↦ by
      dsimp only [Function.comp_apply]
      rw [← map_matrix_pinv_of_starRingEquiv _ (rclikeRealRingEquiv_symm_star hI),
        map_matrix_l2_opNorm _ (RCLike.realLinearIsometryEquiv hI).symm.norm_map,
        pinv_submatrix_equiv, l2_opNorm_submatrix_equiv])
    (fun hI G ↦ by
      dsimp only [Function.comp_apply]
      rw [← map_matrix_pinv_of_starRingEquiv _ (rclikeComplexRingEquiv_symm_star hI),
        map_matrix_l2_opNorm _ (rclikeComplexLIE 𝕜 hI).symm.norm_map,
        pinv_submatrix_equiv, l2_opNorm_submatrix_equiv])
    (integrable_and_integral_l2OpNorm_pinv_sq_real hk hp)
    ⟨integrable_l2OpNorm_pinv_sq_stdProperComplexGaussianMatrix hk (by omega),
     integral_l2OpNorm_pinv_sq_stdProperComplexGaussianMatrix_le_sq_sub_one hk hp⟩

open scoped Matrix.Norms.L2Operator in
/-- **Integrability of `‖G.pinv‖₂ ^ 2`** over `[RCLike 𝕜]` when `1 ≤ card ι`,
`card κ = card ι + p`, and `p ≥ 2`. -/
theorem integrable_l2OpNorm_pinv_sq_stdGaussianFieldMatrix
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {p : ℕ}
    (hk : 1 ≤ Fintype.card ι) (hcard : Fintype.card κ = Fintype.card ι + p) (hp : 2 ≤ p) :
    Integrable (fun G : Matrix ι κ 𝕜 ↦ ‖G.pinv‖ ^ 2) (stdGaussianFieldMatrix 𝕜 ι κ) :=
  (pinv_l2OpNorm_sq_moment_field hk hcard hp).1

open scoped Matrix.Norms.L2Operator in
/-- **Unified spectral pseudoinverse second-moment bound** (Nakatsukasa Lemma 3.1 / Edelman):
for `[RCLike 𝕜]`, `1 ≤ card ι`, `card κ = card ι + p`, and `p ≥ 2`,
`𝔼[‖G.pinv‖₂ ^ 2] ≤ e ^ 2 * (card ι + p) / (p ^ 2 - 1)`. -/
theorem integral_l2OpNorm_pinv_sq_stdGaussianFieldMatrix_le
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {p : ℕ}
    (hk : 1 ≤ Fintype.card ι) (hcard : Fintype.card κ = Fintype.card ι + p) (hp : 2 ≤ p) :
    ∫ G : Matrix ι κ 𝕜, ‖G.pinv‖ ^ 2 ∂(stdGaussianFieldMatrix 𝕜 ι κ) ≤
      (Real.exp 1) ^ 2 * ((Fintype.card ι : ℝ) + p) / ((p : ℝ) ^ 2 - 1) :=
  (pinv_l2OpNorm_sq_moment_field hk hcard hp).2

end StdGaussianFieldMatrix

end Papers.arxiv_2610_04574
