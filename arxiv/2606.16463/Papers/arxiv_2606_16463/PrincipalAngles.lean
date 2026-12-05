module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2606_16463.Manifold
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
import TauCeti.Analysis.InnerProductSpace.Projection.Acute
import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing

/-!
# Principal Angles and Projector / Chordal Formulas on $\mathrm{Gr}(r, m)$

This module formalizes Section 2.1 of Leung (`arXiv:2606.16463v1`) on the finite Grassmann
manifold $\mathrm{Gr}(r, m)$:

* **Principal angles** (`principalAnglesVec X Y : Fin r → ℝ`): nonincreasing principal angles
  $\theta_0 \ge \dots \ge \theta_{r-1}$ in $[0, \pi / 2]$.
* **Singular-value and orthogonal decomposition of $Y_0^T Y_1$**:
  `svd_transpose_mul_singularValues_eq_cos_principalAngles` and
  `exists_orthogonal_transpose_mul_eq_cos_principalAngles`.
* **Acute-angle / invertibility criterion**: $\forall j,\, \theta_j < \pi / 2 \iff
  \mathrm{IsUnit}(Y_0^T Y_1) \iff \det(Y_0^T Y_1) \ne 0$.
* **Projector / chordal Frobenius formula**:
  $\frac{1}{\sqrt{2}} \|P_X - P_Y\|_F = \mathrm{chordalDist}(X, Y) =
  \bigl(\sum_{j=0}^{r-1} \sin^2 \theta_j\bigr)^{1/2}$.

## Main declarations

* `Papers.«arxiv-2606.16463».principalAnglesVec`: vector of $r$ principal angles in $[0, \pi / 2]$.
* `Papers.«arxiv-2606.16463».svd_transpose_mul_singularValues_eq_cos_principalAngles`,
  `Papers.«arxiv-2606.16463».exists_orthogonal_transpose_mul_eq_cos_principalAngles`: SVD/cosine
  characterization of $Y_0^T Y_1$.
* `Papers.«arxiv-2606.16463».forall_principalAnglesVec_lt_pi_div_two_iff_isUnit_transpose_mul`,
  `Papers.«arxiv-2606.16463».forall_principalAnglesVec_lt_pi_div_two_iff_det_transpose_mul_ne_zero`:
  strictly acute principal angles vs. nonsingularity of $Y_0^T Y_1$.
* `Papers.«arxiv-2606.16463».inv_sqrt_two_mul_frobenius_proj_sub_eq_chordalDist`,
  `Papers.«arxiv-2606.16463».chordalDist_eq_sqrt_sum_sq_sin_principalAnglesVec`,
  `Papers.«arxiv-2606.16463».inv_sqrt_two_mul_frobenius_proj_sub_eq_sqrt_sum_sq_sin`:
  projector-difference Frobenius and principal-sine identities.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 2.1 (`\label{sec:grassmann}`): principal angles $\theta_1, \dots, \theta_r \in
    [0, \pi/2]$ from $Y_0^T Y_1 = A \cos\Theta B^T$, acute-angle invertibility criterion, and
    $\frac{1}{\sqrt{2}}\|P_0 - P_1\|_F = (\sum_{j=1}^r \sin^2 \theta_j)^{1/2}$.

## Formalization notes

None.
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Principal Angles and Projector / Chordal Formulas -/

/-- The vector of $r$ principal angles $\theta_0 \ge \dots \ge \theta_{r-1}$ in $[0, \pi/2]$
between two subspaces $X, Y \in \mathrm{Gr}(r, m)$. -/
def principalAnglesVec {r m : ℕ} (X Y : Grassmannian r m) : Fin r → ℝ :=
  fun j ↦ X.toEuclidean.principalAngles Y.toEuclidean j.1

/-- Evaluation of `principalAnglesVec` at index `j`. -/
@[simp]
theorem principalAnglesVec_apply {r m : ℕ} (X Y : Grassmannian r m) (j : Fin r) :
    principalAnglesVec X Y j = X.toEuclidean.principalAngles Y.toEuclidean j.1 := by
  rfl

/-- Unapplied definitional equation for `principalAnglesVec`. -/
theorem principalAnglesVec_def {r m : ℕ} (X Y : Grassmannian r m) :
    principalAnglesVec X Y = fun j ↦ X.toEuclidean.principalAngles Y.toEuclidean j.1 := by
  rfl

/-- Every principal angle is nonnegative: $0 \le \theta_j(X, Y)$. -/
theorem principalAnglesVec_nonneg {r m : ℕ} (X Y : Grassmannian r m) (j : Fin r) :
    0 ≤ principalAnglesVec X Y j :=
  X.toEuclidean.principalAngles_nonneg Y.toEuclidean j.1

/-- Every principal angle is at most $\pi / 2$: $\theta_j(X, Y) \le \pi / 2$. -/
theorem principalAnglesVec_le_pi_div_two {r m : ℕ} (X Y : Grassmannian r m) (j : Fin r) :
    principalAnglesVec X Y j ≤ Real.pi / 2 :=
  X.toEuclidean.principalAngles_le_pi_div_two Y.toEuclidean j.1

/-- Principal angles of a subspace with itself vanish. -/
theorem principalAnglesVec_self {r m : ℕ} (X : Grassmannian r m) (j : Fin r) :
    principalAnglesVec X X j = 0 := by
  simp [principalAnglesVec_apply]

/-- Principal angles on $\mathrm{Gr}(r, m)$ are symmetric: $\theta_j(X, Y) = \theta_j(Y, X)$. -/
theorem principalAnglesVec_comm {r m : ℕ} (X Y : Grassmannian r m) (j : Fin r) :
    principalAnglesVec X Y j = principalAnglesVec Y X j := by
  rw [principalAnglesVec_apply, principalAnglesVec_apply,
    X.toEuclidean.principalAngles_comm Y.toEuclidean
      ((finrank_toEuclidean X).trans (finrank_toEuclidean Y).symm)]

/-- Principal-angle vectors are listed in nonincreasing order:
$\theta_0 \ge \dots \ge \theta_{r-1}$. -/
theorem principalAnglesVec_antitone {r m : ℕ} (X Y : Grassmannian r m) :
    Antitone (principalAnglesVec X Y) :=
  fun _ _ hij ↦ X.toEuclidean.principalAngles_antitone Y.toEuclidean hij

private lemma exists_orthonormal_rep {r m : ℕ} (X : Grassmannian r m) :
    ∃ Y : Matrix (Fin m) (Fin r) ℝ, ∃ hY : Yᵀ * Y = 1,
      X = TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY := by
  obtain ⟨f, hf⟩ := TauCeti.finiteGrassmannian.frameSpan_toFullRankFrame_surjective X
  let Y : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j ↦ f.1 j i
  have hY : Yᵀ * Y = 1 := by
    ext i j
    have hij := orthonormal_iff_ite.1 f.2 i j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hij
    simpa [Y, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm] using hij
  exact ⟨Y, hY, by rw [← hf]; rfl⟩

private lemma principalCosines_eq_cos_principalAnglesVec_rev {r m : ℕ}
    (X Y : Grassmannian r m) (j : Fin r) :
    X.toEuclidean.principalCosines Y.toEuclidean j.1 =
      Real.cos (principalAnglesVec X Y j.rev) := by
  obtain ⟨Y₀, hY₀, rfl⟩ := exists_orthonormal_rep X
  set X₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀
  let u : Fin r → EuclideanSpace ℝ (Fin m) := fun k ↦ WithLp.toLp 2 (Y₀.col k)
  have hu : Orthonormal ℝ u :=
    TauCeti.finiteGrassmannian.orthonormal_col_of_conjTranspose_mul_self (by simpa using hY₀)
  let S : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := hu.synthesisMapIsometry
  have hrange : (S.toLinearMap.toContinuousLinearMap).range = X₀.toEuclidean := by
    change LinearMap.range S.toLinearMap = X₀.toEuclidean
    rw [Orthonormal.synthesisMapIsometry_toLinearMap, TauCeti.range_synthesisMap]
    exact (TauCeti.finiteGrassmannian.toEuclidean_ofOrthonormalCols Y₀
      (by simpa using hY₀)).symm
  have hiso : Isometry (S.toLinearMap.toContinuousLinearMap) := S.isometry
  let Tc : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Y.toEuclidean.starProjection ∘L S.toLinearMap.toContinuousLinearMap).toLinearMap
  let Ts : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Y.toEuclideanᗮ.starProjection ∘L S.toLinearMap.toContinuousLinearMap).toLinearMap
  have hc_eq : X₀.toEuclidean.principalCosines Y.toEuclidean = Tc.singularValues := by
    rw [← hrange]
    exact Submodule.principalCosines_range_eq_singularValues Y.toEuclidean hiso
  have hs_eq : X₀.toEuclidean.principalSines Y.toEuclidean = Ts.singularValues := by
    rw [← hrange]
    exact Submodule.principalSines_range_eq_singularValues Y.toEuclidean hiso
  have hgram_sum : ∀ w : EuclideanSpace ℝ (Fin r),
      (LinearMap.adjoint Tc ∘ₗ Tc) w + (LinearMap.adjoint Ts ∘ₗ Ts) w = w := fun w ↦ by
    apply ext_inner_right ℝ
    intro z
    rw [inner_add_left, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]
    change ⟪Y.toEuclidean.starProjection (S w), Y.toEuclidean.starProjection (S z)⟫ +
        ⟪Y.toEuclideanᗮ.starProjection (S w), Y.toEuclideanᗮ.starProjection (S z)⟫ = ⟪w, z⟫
    have h1 : Y.toEuclidean.starProjection (Y.toEuclidean.starProjection (S z)) =
        Y.toEuclidean.starProjection (S z) :=
      Submodule.starProjection_eq_self_iff.2 (by simp)
    have h2 : Y.toEuclideanᗮ.starProjection (Y.toEuclideanᗮ.starProjection (S z)) =
        Y.toEuclideanᗮ.starProjection (S z) :=
      Submodule.starProjection_eq_self_iff.2 (by simp)
    rw [Submodule.inner_starProjection_left_eq_right, h1,
      Submodule.inner_starProjection_left_eq_right, h2, ← inner_add_right,
      Submodule.starProjection_add_starProjection_orthogonal, S.inner_map_map]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := finrank_euclideanSpace_fin
  let e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) :=
    Tc.rightSingularBasis.reindex (finCongr hfin)
  let e' : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) := e.reindex Fin.revPerm
  let μ : Fin r → ℝ := fun k ↦ 1 - Tc.singularValues k.rev.1 ^ 2
  have hμ_anti : Antitone μ := fun a b hab ↦ by
    dsimp only [μ]
    have hrev : b.rev.1 ≤ a.rev.1 := Fin.rev_le_rev.2 hab
    have hc : Tc.singularValues a.rev.1 ≤ Tc.singularValues b.rev.1 :=
      Tc.singularValues_antitone hrev
    have hc0 : 0 ≤ Tc.singularValues a.rev.1 := Tc.singularValues_nonneg _
    nlinarith
  have he' : ∀ k : Fin r, (LinearMap.adjoint Ts ∘ₗ Ts) (e' k) = μ k • e' k := fun k ↦ by
    have hk : e' k = Tc.rightSingularBasis ⟨k.rev.1, by rw [hfin]; exact k.rev.2⟩ := by
      simp only [e', e, OrthonormalBasis.reindex_apply]
      rfl
    have hTc := Tc.adjoint_comp_self_rightSingularBasis ⟨k.rev.1, by rw [hfin]; exact k.rev.2⟩
    have hsum := hgram_sum (e' k)
    rw [hk] at hsum ⊢
    rw [hTc] at hsum
    dsimp only [μ]
    calc (LinearMap.adjoint Ts ∘ₗ Ts) _
        = Tc.rightSingularBasis ⟨k.rev.1, _⟩ -
            (Tc.singularValues k.rev.1 ^ 2) • Tc.rightSingularBasis ⟨k.rev.1, _⟩ :=
          eq_sub_of_add_eq' hsum
      _ = (1 - Tc.singularValues k.rev.1 ^ 2) • Tc.rightSingularBasis ⟨k.rev.1, _⟩ := by
          rw [sub_smul, one_smul]
  have hTs_sq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis Ts e' hμ_anti he'
    j.rev
  simp only [μ, Fin.rev_rev] at hTs_sq
  have hsin_sq : Real.sin (principalAnglesVec X₀ Y j.rev) ^ 2 =
      1 - (X₀.toEuclidean.principalCosines Y.toEuclidean j.1) ^ 2 := by
    rw [principalAnglesVec_apply, Submodule.sin_principalAngles, hs_eq, hc_eq]
    exact hTs_sq
  have hcos_sq : (X₀.toEuclidean.principalCosines Y.toEuclidean j.1) ^ 2 =
      Real.cos (principalAnglesVec X₀ Y j.rev) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (principalAnglesVec X₀ Y j.rev)]
  have hc_nonneg : 0 ≤ X₀.toEuclidean.principalCosines Y.toEuclidean j.1 :=
    X₀.toEuclidean.principalCosines_nonneg Y.toEuclidean j.1
  have hcos_nonneg : 0 ≤ Real.cos (principalAnglesVec X₀ Y j.rev) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [principalAnglesVec_nonneg X₀ Y j.rev, Real.pi_pos],
        principalAnglesVec_le_pi_div_two X₀ Y j.rev⟩
  exact (sq_eq_sq₀ hc_nonneg hcos_nonneg).1 hcos_sq

private lemma overlapOperator_eq_toEuclideanLin {r m : ℕ}
    (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) :
    TauCeti.overlapOperator ℝ
      (fun k : Fin r ↦ (WithLp.toLp 2 (Y₀.col k) : EuclideanSpace ℝ (Fin m)))
      (fun k : Fin r ↦ (WithLp.toLp 2 (Y₁.col k) : EuclideanSpace ℝ (Fin m))) =
      (Y₀ᵀ * Y₁).toEuclideanLin := by
  rw [TauCeti.overlapOperator_eq_toEuclideanLin]
  congr 1
  ext i j
  simp only [Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Singular values of $Y_0^T Y_1$ are cosines of principal angles**: if $Y_0^T Y_0 = I_r$,
$Y_1^T Y_1 = I_r$, and $D$ is an ordered thin SVD of $Y_0^T Y_1$, then the $j$-th singular value of
$D$ equals $\cos \theta_{r - 1 - j}$, where $\theta_0 \ge \dots \ge \theta_{r - 1}$ are the
antitone principal angles in `principalAnglesVec`. -/
theorem svd_transpose_mul_singularValues_eq_cos_principalAngles {r m : ℕ}
    (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) (hY₀ : Y₀ᵀ * Y₀ = 1) (hY₁ : Y₁ᵀ * Y₁ = 1)
    (D : Matrix.CompactSVD r r r)
    (hD : (D.castRank (min_self r).symm).IsOrderedThinSVD (Y₀ᵀ * Y₁)) (j : Fin r) :
    D.s j = Real.cos (principalAnglesVec
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀)
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁) j.rev) := by
  have hs := hD.singularValues_eq (Fin.cast (min_self r).symm j)
  have hcast : Fin.cast (min_self r) (Fin.cast (min_self r).symm j) = j := by ext; rfl
  have hs' : D.s j = (toEuclideanLin (Y₀ᵀ * Y₁)).singularValues j.1 := by
    simpa only [Matrix.CompactSVD.castRank_s, Function.comp_apply, hcast, Fin.val_cast] using hs
  have hu₀ : Orthonormal ℝ fun k : Fin r ↦
      (WithLp.toLp 2 (Y₀.col k) : EuclideanSpace ℝ (Fin m)) :=
    TauCeti.finiteGrassmannian.orthonormal_col_of_conjTranspose_mul_self (by simpa using hY₀)
  have hu₁ : Orthonormal ℝ fun k : Fin r ↦
      (WithLp.toLp 2 (Y₁.col k) : EuclideanSpace ℝ (Fin m)) :=
    TauCeti.finiteGrassmannian.orthonormal_col_of_conjTranspose_mul_self (by simpa using hY₁)
  set X₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀
  set X₁ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁
  have hpc : X₀.toEuclidean.principalCosines X₁.toEuclidean =
      TauCeti.cosPrincipalAngles hu₀ hu₁ :=
    hu₀.principalCosines_eq_cosPrincipalAngles hu₁
      (TauCeti.finiteGrassmannian.toEuclidean_ofOrthonormalCols Y₀ (by simpa using hY₀)).symm
      (TauCeti.finiteGrassmannian.toEuclidean_ofOrthonormalCols Y₁ (by simpa using hY₁)).symm
  rw [hs', ← overlapOperator_eq_toEuclideanLin Y₀ Y₁, ← TauCeti.cosPrincipalAngles_def hu₀ hu₁,
    ← DFunLike.congr_fun hpc j.1]
  exact principalCosines_eq_cos_principalAnglesVec_rev X₀ X₁ j

/-- Existence of orthogonal matrices $A, B \in O(r)$ decomposing
$Y_0^T Y_1 = A\,\mathrm{diag}(\cos \theta)\,B^T$. -/
theorem exists_orthogonal_transpose_mul_eq_cos_principalAngles {r m : ℕ}
    (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) (hY₀ : Y₀ᵀ * Y₀ = 1) (hY₁ : Y₁ᵀ * Y₁ = 1) :
    ∃ A B : Matrix (Fin r) (Fin r) ℝ, Aᵀ * A = 1 ∧ Bᵀ * B = 1 ∧
      Y₀ᵀ * Y₁ = A * Matrix.diagonal (fun j ↦ Real.cos (principalAnglesVec
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁) j)) * Bᵀ := by
  let D := (Matrix.canonicalThinSVD (Y₀ᵀ * Y₁)).castRank (min_self r)
  have hD_ord : (D.castRank (min_self r).symm).IsOrderedThinSVD (Y₀ᵀ * Y₁) := by
    have heq : D.castRank (min_self r).symm = Matrix.canonicalThinSVD (Y₀ᵀ * Y₁) := by
      ext i j <;> simp [D, Matrix.CompactSVD.castRank_U, Matrix.CompactSVD.castRank_s,
        Matrix.CompactSVD.castRank_V]
    rw [heq]
    exact Matrix.isOrderedThinSVD_canonicalThinSVD (Y₀ᵀ * Y₁)
  have hD : D.IsCompactSVD (Y₀ᵀ * Y₁) :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD (Y₀ᵀ * Y₁)).1.castRank (min_self r)
  obtain ⟨hU, hV, _, heval⟩ := (Matrix.CompactSVD.isCompactSVD_iff D (Y₀ᵀ * Y₁)).1 hD
  refine ⟨D.U.submatrix id Fin.rev, D.V.submatrix id Fin.rev, ?_, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun hU i.rev) j.rev
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.rev_inj] using h
  · ext i j
    have h := congrFun (congrFun hV i.rev) j.rev
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.rev_inj] using h
  · rw [heval, Matrix.CompactSVD.eval_def]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.revPerm_apply]
    rw [svd_transpose_mul_singularValues_eq_cos_principalAngles Y₀ Y₁ hY₀ hY₁ D hD_ord k.rev,
      Fin.rev_rev]

/-- All principal angles between $\mathrm{span}(Y_0)$ and $\mathrm{span}(Y_1)$ are strictly less
than $\pi / 2$ if and only if $Y_0^T Y_1$ is invertible (`IsUnit (Y₀ᵀ * Y₁)`). -/
theorem forall_principalAnglesVec_lt_pi_div_two_iff_isUnit_transpose_mul {r m : ℕ}
    (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) (hY₀ : Y₀ᵀ * Y₀ = 1) (hY₁ : Y₁ᵀ * Y₁ = 1) :
    (∀ j : Fin r, principalAnglesVec
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀)
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁) j < Real.pi / 2) ↔
      IsUnit (Y₀ᵀ * Y₁) := by
  obtain ⟨A, B, hA, hB, hM⟩ :=
    exists_orthogonal_transpose_mul_eq_cos_principalAngles Y₀ Y₁ hY₀ hY₁
  set θ := principalAnglesVec
    (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀)
    (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁)
  have hAdet : A.det ≠ 0 := by
    have hdet : Aᵀ.det * A.det = 1 := by rw [← Matrix.det_mul, hA, Matrix.det_one]
    exact right_ne_zero_of_mul_eq_one hdet
  have hBTdet : Bᵀ.det ≠ 0 := by
    have hdet : Bᵀ.det * B.det = 1 := by rw [← Matrix.det_mul, hB, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hM, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  have hiff : (∀ j : Fin r, θ j < Real.pi / 2) ↔ ∀ a : Fin r, Real.cos (θ a) ≠ 0 := by
    refine forall_congr' fun j ↦ ?_
    have hle : θ j ≤ Real.pi / 2 := principalAnglesVec_le_pi_div_two _ _ j
    have hnonneg : 0 ≤ θ j := principalAnglesVec_nonneg _ _ j
    constructor
    · intro hlt
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne'
    · intro hne
      exact lt_of_le_of_ne hle fun heq ↦ hne (by rw [heq, Real.cos_pi_div_two])
  rw [hiff]
  simp only [Finset.mem_univ, forall_true_left]
  exact ⟨fun h ↦ ⟨⟨hAdet, h⟩, hBTdet⟩, fun h ↦ h.1.2⟩

/-- Determinant form of the acute-angle condition: all principal angles are $< \pi / 2$ iff
$\det(Y_0^T Y_1) \ne 0$. -/
theorem forall_principalAnglesVec_lt_pi_div_two_iff_det_transpose_mul_ne_zero {r m : ℕ}
    (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) (hY₀ : Y₀ᵀ * Y₀ = 1) (hY₁ : Y₁ᵀ * Y₁ = 1) :
    (∀ j : Fin r, principalAnglesVec
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀)
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁) j < Real.pi / 2) ↔
      (Y₀ᵀ * Y₁).det ≠ 0 := by
  rw [forall_principalAnglesVec_lt_pi_div_two_iff_isUnit_transpose_mul Y₀ Y₁ hY₀ hY₁,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Scaled Frobenius projector difference equals `TauCeti.finiteGrassmannian.chordalDist`. -/
theorem inv_sqrt_two_mul_frobenius_proj_sub_eq_chordalDist {r m : ℕ}
    (X Y : Grassmannian r m) :
    (1 / √2 : ℝ) * ‖projMatrix X - projMatrix Y‖ =
      TauCeti.finiteGrassmannian.chordalDist X Y := by
  obtain ⟨Y₀, hY₀, rfl⟩ := exists_orthonormal_rep X
  obtain ⟨Y₁, hY₁, rfl⟩ := exists_orthonormal_rep Y
  rw [projMatrix_ofOrthonormalCols Y₀ hY₀, projMatrix_ofOrthonormalCols Y₁ hY₁]
  have h :=
    TauCeti.finiteGrassmannian.chordalDist_ofOrthonormalCols_eq_inv_sqrt_two_mul_frobenius_proj_sub
      (U := Y₀) (V := Y₁) (by simpa using hY₀) (by simpa using hY₁)
  simpa using h.symm

/-- `chordalDist` equals $\bigl(\sum_{j=0}^{r-1} \sin^2 \theta_j\bigr)^{1/2}$. -/
theorem chordalDist_eq_sqrt_sum_sq_sin_principalAnglesVec {r m : ℕ}
    (X Y : Grassmannian r m) :
    TauCeti.finiteGrassmannian.chordalDist X Y =
      Real.sqrt (∑ j : Fin r, Real.sin (principalAnglesVec X Y j) ^ 2) := by
  rw [TauCeti.finiteGrassmannian.chordalDist_eq_sqrt_sum_sq_principalSines]
  congr 1
  have hsupp : (X.toEuclidean.principalSines Y.toEuclidean).support ⊆ Finset.range r := by
    intro i hi
    rw [Finset.mem_range]
    by_contra hge
    exact (Finsupp.mem_support_iff.1 hi)
      (X.toEuclidean.principalSines_of_finrank_le Y.toEuclidean
        ((finrank_toEuclidean X).trans_le (not_lt.1 hge)))
  rw [Finsupp.sum_of_support_subset (X.toEuclidean.principalSines Y.toEuclidean) hsupp
      (fun _ s ↦ s ^ 2) (fun _ _ ↦ sq_eq_zero_iff.2 rfl),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [principalAnglesVec_apply, Submodule.sin_principalAngles]

/-- **Projector Frobenius error formula**:
$\frac{1}{\sqrt{2}} \|P_X - P_Y\|_F = \bigl(\sum_{j=0}^{r-1} \sin^2 \theta_j\bigr)^{1/2}$. -/
theorem inv_sqrt_two_mul_frobenius_proj_sub_eq_sqrt_sum_sq_sin {r m : ℕ}
    (X Y : Grassmannian r m) :
    (1 / √2 : ℝ) * ‖projMatrix X - projMatrix Y‖ =
      Real.sqrt (∑ j : Fin r, Real.sin (principalAnglesVec X Y j) ^ 2) :=
  (inv_sqrt_two_mul_frobenius_proj_sub_eq_chordalDist X Y).trans
    (chordalDist_eq_sqrt_sum_sq_sin_principalAnglesVec X Y)

end Papers.arxiv_2606_16463
