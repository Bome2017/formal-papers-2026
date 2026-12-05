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

public import Papers.arxiv_2606_16463.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing

/-!
# Grassmann Logarithm Map and Normal-Neighborhood Agreement on $\mathrm{Gr}(r, m)$

This module formalizes the Grassmann logarithm map $\mathrm{Log}_{\mathcal{Y}_0}(\mathcal{Y}_1)$
from Section 2.2 of Leung (`arXiv:2606.16463v1`) on the finite Grassmann manifold
$\mathrm{Gr}(r, m)$:

1. **Matrix formula** (`grassmannLogDisplacement`, `grassmannLogMat`): for orthonormal
   representatives $Y_0, Y_1 \in \mathbb{R}^{m \times r}$ with $Y_0^T Y_1$ invertible,
   $A = Y_1 (Y_0^T Y_1)^{-1} - Y_0$ satisfies $Y_0^T A = 0$, and
   $\mathrm{Log}_{Y_0}(Y_1) = U \arctan(\Sigma) V^T$ for any compact SVD $A = U \Sigma V^T$.
2. **SVD independence and right $O(r)$-equivariance**: via Hermitian functional calculus on
   $A^T A$, `grassmannLogMat` is independent of the SVD choice and transforms as
   $(Y_0 R_0, Y_1 R_1) \mapsto \mathrm{Log}_{Y_0}(Y_1) R_0$.
3. **Intrinsic Grassmann logarithm** (`grassmannLog`): satisfies
   `grassmannExp x (grassmannLog x y) = y`, singular values equal to `principalAnglesVec x y`,
   `‖grassmannLog x y‖ = dist x y`, constant-speed / extrapolation metric bounds, exact inverse
   `grassmannLog x (riemannianExp ... x v) = v` whenever `‖v‖ < π / 2`, and agreement with
   `TauCeti.Manifold.riemannianLog` on normal domains.

## Main declarations

* `Papers.«arxiv-2606.16463».grassmannLogDisplacement`,
  `Papers.«arxiv-2606.16463».grassmannLogDisplacement_orth`,
  `Papers.«arxiv-2606.16463».grassmannLogDisplacement_right_orth`: $A = Y_1(Y_0^T Y_1)^{-1} - Y_0$.
* `Papers.«arxiv-2606.16463».grassmannLogMat`,
  `Papers.«arxiv-2606.16463».grassmannLogMat_eq_compactSVD`,
  `Papers.«arxiv-2606.16463».grassmannLogMat_orth`,
  `Papers.«arxiv-2606.16463».grassmannLogMat_right_orth`: thin-SVD Grassmann logarithm matrix.
* `Papers.«arxiv-2606.16463».grassmannLog`,
  `Papers.«arxiv-2606.16463».grassmannLog_ofOrthonormalCols`,
  `Papers.«arxiv-2606.16463».grassmannLog_self`,
  `Papers.«arxiv-2606.16463».singularValues_grassmannLogMat_eq_principalAnglesVec`,
  `Papers.«arxiv-2606.16463».norm_grassmannLog_eq_dist`,
  `Papers.«arxiv-2606.16463».grassmannExp_grassmannLog_eq`,
  `Papers.«arxiv-2606.16463».grassmannLog_riemannianExp_of_norm_lt`,
  `Papers.«arxiv-2606.16463».grassmannLog_eq_riemannianLog_ball`: intrinsic Grassmann logarithm
  properties and normal-neighborhood agreement.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 2.2: $A = Y_1 (Y_0^T Y_1)^{-1} - Y_0$, $Y_0^T A = 0$,
    $\mathrm{Log}_{\mathcal{Y}_0}(\mathcal{Y}_1) = U \arctan(\Sigma) V^T$, singular values
    equal to principal angles, and $\|\mathrm{Log}_{\mathcal{Y}_0}(\mathcal{Y}_1)\|_F =
    d_{\mathrm{Gr}}(\mathcal{Y}_0, \mathcal{Y}_1)$.

## Formalization notes

None.
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Matrix Displacement $A = Y_1 (Y_0^T Y_1)^{-1} - Y_0$ and Functional Calculus Bridge -/

/-- Horizontal tangent displacement matrix $A = Y_1 (Y_0^T Y_1)^{-1} - Y_0$ for the Grassmann
logarithm. -/
@[expose] def grassmannLogDisplacement {m r : ℕ} (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ :=
  Y₁ * (Y₀ᵀ * Y₁)⁻¹ - Y₀

/-- Definitional expansion of `grassmannLogDisplacement`. -/
theorem grassmannLogDisplacement_def {m r : ℕ} (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) :
    grassmannLogDisplacement Y₀ Y₁ = Y₁ * (Y₀ᵀ * Y₁)⁻¹ - Y₀ :=
  rfl

/-- Orthogonality of the displacement matrix: if $Y_0^T Y_0 = I_r$ and $Y_0^T Y_1$ is invertible,
then $Y_0^T (Y_1 (Y_0^T Y_1)^{-1} - Y_0) = 0$. -/
theorem grassmannLogDisplacement_orth {m r : ℕ} {Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ}
    (hY₀ : Y₀ᵀ * Y₀ = 1) (hunit : IsUnit (Y₀ᵀ * Y₁)) :
    Y₀ᵀ * grassmannLogDisplacement Y₀ Y₁ = 0 := by
  have hdet : IsUnit (Y₀ᵀ * Y₁).det := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  rw [grassmannLogDisplacement, Matrix.mul_sub, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, hY₀, sub_self]

private lemma unitaryGroup_transpose_mul_self {r : ℕ} (R : Matrix.unitaryGroup (Fin r) ℝ) :
    (R : Matrix (Fin r) (Fin r) ℝ)ᵀ * (R : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.1 R.2

private lemma unitaryGroup_mul_transpose_self {r : ℕ} (R : Matrix.unitaryGroup (Fin r) ℝ) :
    (R : Matrix (Fin r) (Fin r) ℝ) * (R : Matrix (Fin r) (Fin r) ℝ)ᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.1 R.2

/-- Right $O(r)$-equivariance of the displacement matrix: replacing $Y_0 \mapsto Y_0 R_0$ and
$Y_1 \mapsto Y_1 R_1$ transforms $A$ to $A R_0$ (independent of $R_1$). -/
theorem grassmannLogDisplacement_right_orth {m r : ℕ} (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ)
    (hunit : IsUnit (Y₀ᵀ * Y₁)) (R₀ R₁ : Matrix.unitaryGroup (Fin r) ℝ) :
    grassmannLogDisplacement (Y₀ * (R₀ : Matrix (Fin r) (Fin r) ℝ))
      (Y₁ * (R₁ : Matrix (Fin r) (Fin r) ℝ)) =
      grassmannLogDisplacement Y₀ Y₁ * (R₀ : Matrix (Fin r) (Fin r) ℝ) := by
  set Q₀ : Matrix (Fin r) (Fin r) ℝ := (R₀ : Matrix (Fin r) (Fin r) ℝ)
  set Q₁ : Matrix (Fin r) (Fin r) ℝ := (R₁ : Matrix (Fin r) (Fin r) ℝ)
  have hQ₀ : Q₀ᵀ * Q₀ = 1 := unitaryGroup_transpose_mul_self R₀
  have hQ₀' : Q₀ * Q₀ᵀ = 1 := unitaryGroup_mul_transpose_self R₀
  have hQ₁ : Q₁ᵀ * Q₁ = 1 := unitaryGroup_transpose_mul_self R₁
  have hQ₁' : Q₁ * Q₁ᵀ = 1 := unitaryGroup_mul_transpose_self R₁
  set M := Y₀ᵀ * Y₁
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hunit
  have hprod : ((Y₀ * Q₀)ᵀ * (Y₁ * Q₁)) = Q₀ᵀ * M * Q₁ := by
    simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
  have hinv_eq : ((Y₀ * Q₀)ᵀ * (Y₁ * Q₁))⁻¹ = Q₁ᵀ * M⁻¹ * Q₀ := by
    apply Matrix.inv_eq_right_inv
    calc ((Y₀ * Q₀)ᵀ * (Y₁ * Q₁)) * (Q₁ᵀ * M⁻¹ * Q₀)
        = Q₀ᵀ * M * (Q₁ * Q₁ᵀ) * M⁻¹ * Q₀ := by simp only [hprod, Matrix.mul_assoc]
      _ = Q₀ᵀ * (M * M⁻¹) * Q₀ := by rw [hQ₁', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q₀ᵀ * Q₀ := by rw [Matrix.mul_nonsing_inv M hdet, Matrix.mul_one]
      _ = 1 := hQ₀
  rw [grassmannLogDisplacement, grassmannLogDisplacement, Matrix.sub_mul, hinv_eq]
  congr 1
  calc (Y₁ * Q₁) * (Q₁ᵀ * M⁻¹ * Q₀)
      = Y₁ * (Q₁ * Q₁ᵀ) * M⁻¹ * Q₀ := by simp only [Matrix.mul_assoc]
    _ = Y₁ * M⁻¹ * Q₀ := by rw [hQ₁', Matrix.mul_one]

section FunctionalCalculusBridge

private lemma isHermitian_transpose_mul_self {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    (Aᵀ * A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]

private lemma eq_of_mul_orth_eq {m r : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin r) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    (hmul : ∀ k : Fin r, M₁ *ᵥ (fun j ↦ V j k) = M₂ *ᵥ (fun j ↦ V j k)) : M₁ = M₂ := by
  have hVV : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hmat : M₁ * V = M₂ * V := by
    ext i k
    have hk := congrFun (hmul k) i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hk
  calc M₁ = M₁ * (V * Vᵀ) := by rw [hVV, Matrix.mul_one]
    _ = (M₁ * V) * Vᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = (M₂ * V) * Vᵀ := by rw [hmat]
    _ = M₂ * (V * Vᵀ) := Matrix.mul_assoc _ _ _
    _ = M₂ := by rw [hVV, Matrix.mul_one]

private lemma compactSVD_cfc_left_right_eq {m r : ℕ} {A : Matrix (Fin m) (Fin r) ℝ}
    {D : Matrix.CompactSVD m r r} (hD : D.IsCompactSVD A) (f g : ℝ → ℝ)
    (hfg : ∀ x : ℝ, 0 ≤ x → g (x ^ 2) * x = f x) :
    D.U * Matrix.diagonal (fun i ↦ f (D.s i)) * D.Vᵀ = A * cfc g (Aᵀ * A) := by
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hAA : (Aᵀ * A).IsHermitian := isHermitian_transpose_mul_self A
  refine eq_of_mul_orth_eq hV fun k ↦ ?_
  let vk : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun j ↦ D.V j k)
  have hgram : (Aᵀ * A).toEuclideanLin vk = (D.s k ^ 2) • vk := by
    ext j
    have hmul := congrFun (hD.transpose_mul_self_mulVec_col_V k) j
    simpa only [vk, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      PiLp.smul_apply, Pi.smul_apply, smul_eq_mul] using hmul
  have hcfc_vk : (cfc g (Aᵀ * A)).toEuclideanLin vk = (g (D.s k ^ 2)) • vk :=
    hAA.toEuclideanLin_cfc_apply_of_apply_eq_smul g hgram
  have hcfc_mulVec : cfc g (Aᵀ * A) *ᵥ (fun j ↦ D.V j k) =
      g (D.s k ^ 2) • (fun j ↦ D.V j k) := by
    ext j
    have hj := congrFun (congrArg WithLp.ofLp hcfc_vk) j
    simpa only [vk, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_smul] using hj
  have hVdot : D.Vᵀ *ᵥ (fun j ↦ D.V j k) = Pi.single k 1 := by
    ext l
    have hdot := hD.dotProduct_col_V l k
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply,
      eq_comm] using hdot
  have hdiag : Matrix.diagonal (fun i ↦ f (D.s i)) *ᵥ Pi.single k (1 : ℝ) =
      f (D.s k) • Pi.single k (1 : ℝ) := by
    ext l
    rw [Matrix.mulVec_diagonal]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp [Pi.single_eq_of_ne hlk]
  have hlhs : (D.U * Matrix.diagonal (fun i ↦ f (D.s i)) * D.Vᵀ) *ᵥ (fun j ↦ D.V j k) =
      f (D.s k) • (fun i ↦ D.U i k) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVdot, hdiag,
      Matrix.mulVec_smul, Matrix.mulVec_single]
    ext i
    simp
  have hrhs : (A * cfc g (Aᵀ * A)) *ᵥ (fun j ↦ D.V j k) =
      (g (D.s k ^ 2) * D.s k) • (fun i ↦ D.U i k) := by
    rw [← Matrix.mulVec_mulVec, hcfc_mulVec, Matrix.mulVec_smul, hD.mulVec_col_V k, smul_smul]
  rw [hlhs, hrhs, hfg (D.s k) (hD.2.2.1 k)]

private lemma compactSVD_cfc_right_eq {m r : ℕ} {A : Matrix (Fin m) (Fin r) ℝ}
    {D : Matrix.CompactSVD m r r} (hD : D.IsCompactSVD A) (f g : ℝ → ℝ)
    (hfg : ∀ x : ℝ, 0 ≤ x → g (x ^ 2) = f x) :
    D.V * Matrix.diagonal (fun i ↦ f (D.s i)) * D.Vᵀ = cfc g (Aᵀ * A) := by
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hAA : (Aᵀ * A).IsHermitian := isHermitian_transpose_mul_self A
  refine eq_of_mul_orth_eq hV fun k ↦ ?_
  let vk : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun j ↦ D.V j k)
  have hgram : (Aᵀ * A).toEuclideanLin vk = (D.s k ^ 2) • vk := by
    ext j
    have hmul := congrFun (hD.transpose_mul_self_mulVec_col_V k) j
    simpa only [vk, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      PiLp.smul_apply, Pi.smul_apply, smul_eq_mul] using hmul
  have hcfc_vk : (cfc g (Aᵀ * A)).toEuclideanLin vk = (g (D.s k ^ 2)) • vk :=
    hAA.toEuclideanLin_cfc_apply_of_apply_eq_smul g hgram
  have hcfc_mulVec : cfc g (Aᵀ * A) *ᵥ (fun j ↦ D.V j k) =
      g (D.s k ^ 2) • (fun j ↦ D.V j k) := by
    ext j
    have hj := congrFun (congrArg WithLp.ofLp hcfc_vk) j
    simpa only [vk, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_smul] using hj
  have hVdot : D.Vᵀ *ᵥ (fun j ↦ D.V j k) = Pi.single k 1 := by
    ext l
    have hdot := hD.dotProduct_col_V l k
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply,
      eq_comm] using hdot
  have hdiag : Matrix.diagonal (fun i ↦ f (D.s i)) *ᵥ Pi.single k (1 : ℝ) =
      f (D.s k) • Pi.single k (1 : ℝ) := by
    ext l
    rw [Matrix.mulVec_diagonal]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp [Pi.single_eq_of_ne hlk]
  have hlhs : (D.V * Matrix.diagonal (fun i ↦ f (D.s i)) * D.Vᵀ) *ᵥ (fun j ↦ D.V j k) =
      f (D.s k) • (fun j ↦ D.V j k) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVdot, hdiag,
      Matrix.mulVec_smul, Matrix.mulVec_single]
    ext j
    simp
  rw [hlhs, hcfc_mulVec, hfg (D.s k) (hD.2.2.1 k)]

private lemma cfc_diagonal {r : ℕ} (d : Fin r → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ f (d i)) := by
  have hD : (Matrix.diagonal d).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]
  refine eq_of_mul_orth_eq (V := 1) (by simp) fun k ↦ ?_
  let ek : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun j ↦ (1 : Matrix (Fin r) (Fin r) ℝ) j k)
  have heig : (Matrix.diagonal d).toEuclideanLin ek = d k • ek := by
    ext j
    simp only [ek, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.one_apply, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    split_ifs with h
    · subst h; rfl
    · ring
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig
  ext j
  have hj := congrFun (congrArg WithLp.ofLp hcfc) j
  simp only [ek, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Matrix.mulVec_diagonal] at hj ⊢
  rw [hj]
  split_ifs with h
  · subst h; rfl
  · rfl

private def arctanKernel (t : ℝ) : ℝ :=
  if t = 0 then 0 else Real.arctan (Real.sqrt t) / Real.sqrt t

private def cosSqrtKernel (t : ℝ) : ℝ :=
  Real.cos (Real.sqrt t)

private def sincSqrtKernel (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.sin (Real.sqrt t) / Real.sqrt t

private lemma arctanKernel_sq_mul (x : ℝ) (hx : 0 ≤ x) :
    arctanKernel (x ^ 2) * x = Real.arctan x := by
  by_cases hx0 : x = 0
  · subst hx0; simp [arctanKernel]
  · have hsq : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
    simp only [arctanKernel, hsq, ↓reduceIte, Real.sqrt_sq hx]
    field_simp [hx0]

private lemma cosSqrtKernel_sq (x : ℝ) (hx : 0 ≤ x) :
    cosSqrtKernel (x ^ 2) = Real.cos x := by
  simp [cosSqrtKernel, Real.sqrt_sq hx]

private lemma sincSqrtKernel_sq_mul (x : ℝ) (hx : 0 ≤ x) :
    sincSqrtKernel (x ^ 2) * x = Real.sin x := by
  by_cases hx0 : x = 0
  · subst hx0; simp [sincSqrtKernel]
  · have hsq : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
    simp only [sincSqrtKernel, hsq, ↓reduceIte, Real.sqrt_sq hx]
    field_simp [hx0]

private lemma grassmannExpMat_eq_cfc {m r : ℕ} (hrm : r ≤ m) (Y Δ : Matrix (Fin m) (Fin r) ℝ) :
    grassmannExpMat Y Δ =
      Y * cfc cosSqrtKernel (Δᵀ * Δ) + Δ * cfc sincSqrtKernel (Δᵀ * Δ) := by
  set D := (Matrix.canonicalThinSVD Δ).castRank (Nat.min_eq_right hrm)
  have hD : D.IsCompactSVD Δ :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD Δ).1.castRank (Nat.min_eq_right hrm)
  rw [grassmannExpMat_eq_of_le hrm]
  change (Y * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
      D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) * D.Vᵀ = _
  rw [Matrix.add_mul, Matrix.mul_assoc Y D.V, Matrix.mul_assoc Y]
  rw [compactSVD_cfc_right_eq hD Real.cos cosSqrtKernel cosSqrtKernel_sq,
    compactSVD_cfc_left_right_eq hD Real.sin sincSqrtKernel sincSqrtKernel_sq_mul]

private lemma grassmannExpMat_of_transpose_mul_self_eq_diagonal {m r : ℕ} (hrm : r ≤ m)
    {Y Δ : Matrix (Fin m) (Fin r) ℝ} {d : Fin r → ℝ} (hgram : Δᵀ * Δ = Matrix.diagonal d) :
    grassmannExpMat Y Δ =
      Y * Matrix.diagonal (fun i ↦ cosSqrtKernel (d i)) +
        Δ * Matrix.diagonal (fun i ↦ sincSqrtKernel (d i)) := by
  rw [grassmannExpMat_eq_cfc hrm, hgram, cfc_diagonal, cfc_diagonal]

private lemma grassmannExpMat_mul_orth {m r : ℕ} (hrm : r ≤ m)
    (Y Δ : Matrix (Fin m) (Fin r) ℝ) (P : Matrix.unitaryGroup (Fin r) ℝ) :
    grassmannExpMat (Y * (P : Matrix (Fin r) (Fin r) ℝ))
        (Δ * (P : Matrix (Fin r) (Fin r) ℝ)) =
      grassmannExpMat Y Δ * (P : Matrix (Fin r) (Fin r) ℝ) := by
  rw [grassmannExpMat_eq_cfc hrm, grassmannExpMat_eq_cfc hrm, Matrix.add_mul]
  set Pp : Matrix (Fin r) (Fin r) ℝ := (P : Matrix (Fin r) (Fin r) ℝ)
  have hinter : (Δᵀ * Δ) * Pp = Pp * ((Δ * Pp)ᵀ * (Δ * Pp)) := by
    calc (Δᵀ * Δ) * Pp = (Pp * Ppᵀ) * (Δᵀ * Δ) * Pp := by
          rw [unitaryGroup_mul_transpose_self P, Matrix.one_mul]
      _ = Pp * ((Δ * Pp)ᵀ * (Δ * Pp)) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have h1 := (isHermitian_transpose_mul_self Δ).cfc_mul_eq_mul_cfc
    (isHermitian_transpose_mul_self (Δ * Pp)) hinter cosSqrtKernel
  have h2 := (isHermitian_transpose_mul_self Δ).cfc_mul_eq_mul_cfc
    (isHermitian_transpose_mul_self (Δ * Pp)) hinter sincSqrtKernel
  congr 1
  · calc (Y * Pp) * cfc cosSqrtKernel ((Δ * Pp)ᵀ * (Δ * Pp))
        = Y * (Pp * cfc cosSqrtKernel ((Δ * Pp)ᵀ * (Δ * Pp))) := Matrix.mul_assoc _ _ _
      _ = Y * (cfc cosSqrtKernel (Δᵀ * Δ) * Pp) := by rw [← h1]
      _ = Y * cfc cosSqrtKernel (Δᵀ * Δ) * Pp := (Matrix.mul_assoc _ _ _).symm
  · calc (Δ * Pp) * cfc sincSqrtKernel ((Δ * Pp)ᵀ * (Δ * Pp))
        = Δ * (Pp * cfc sincSqrtKernel ((Δ * Pp)ᵀ * (Δ * Pp))) := Matrix.mul_assoc _ _ _
      _ = Δ * (cfc sincSqrtKernel (Δᵀ * Δ) * Pp) := by rw [← h2]
      _ = Δ * cfc sincSqrtKernel (Δᵀ * Δ) * Pp := (Matrix.mul_assoc _ _ _).symm

private lemma grassmannLogMat_cfc_mul_orth {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (R : Matrix.unitaryGroup (Fin r) ℝ) :
    (A * (R : Matrix (Fin r) (Fin r) ℝ)) *
        cfc arctanKernel ((A * (R : Matrix (Fin r) (Fin r) ℝ))ᵀ *
          (A * (R : Matrix (Fin r) (Fin r) ℝ))) =
      (A * cfc arctanKernel (Aᵀ * A)) * (R : Matrix (Fin r) (Fin r) ℝ) := by
  set Q : Matrix (Fin r) (Fin r) ℝ := (R : Matrix (Fin r) (Fin r) ℝ)
  have hQQ : Q * Qᵀ = 1 := unitaryGroup_mul_transpose_self R
  have hinter : (Aᵀ * A) * Q = Q * ((A * Q)ᵀ * (A * Q)) := by
    calc (Aᵀ * A) * Q = (Q * Qᵀ) * (Aᵀ * A) * Q := by rw [hQQ, Matrix.one_mul]
      _ = Q * ((A * Q)ᵀ * (A * Q)) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hcfc := (isHermitian_transpose_mul_self A).cfc_mul_eq_mul_cfc
    (isHermitian_transpose_mul_self (A * Q)) hinter arctanKernel
  calc (A * Q) * cfc arctanKernel ((A * Q)ᵀ * (A * Q))
      = A * (Q * cfc arctanKernel ((A * Q)ᵀ * (A * Q))) := Matrix.mul_assoc _ _ _
    _ = A * (cfc arctanKernel (Aᵀ * A) * Q) := by rw [← hcfc]
    _ = (A * cfc arctanKernel (Aᵀ * A)) * Q := (Matrix.mul_assoc _ _ _).symm

private lemma compactSVD_arctan_mul_orth {m r : ℕ} {A A_R : Matrix (Fin m) (Fin r) ℝ}
    {D : Matrix.CompactSVD m r r} (hD : D.IsCompactSVD A)
    {D_R : Matrix.CompactSVD m r r} (hD_R : D_R.IsCompactSVD A_R)
    (R : Matrix.unitaryGroup (Fin r) ℝ) (hA : A_R = A * (R : Matrix (Fin r) (Fin r) ℝ)) :
    D_R.U * Matrix.diagonal (fun i ↦ Real.arctan (D_R.s i)) * D_R.Vᵀ =
      (D.U * Matrix.diagonal (fun i ↦ Real.arctan (D.s i)) * D.Vᵀ) *
        (R : Matrix (Fin r) (Fin r) ℝ) := by
  rw [compactSVD_cfc_left_right_eq hD_R Real.arctan arctanKernel arctanKernel_sq_mul,
    compactSVD_cfc_left_right_eq hD Real.arctan arctanKernel arctanKernel_sq_mul, hA]
  exact grassmannLogMat_cfc_mul_orth A R

private lemma compactSVD_arctan_of_transpose_mul_self_eq_diagonal {m r : ℕ}
    {A : Matrix (Fin m) (Fin r) ℝ} {D : Matrix.CompactSVD m r r} (hD : D.IsCompactSVD A)
    {d : Fin r → ℝ} (hgram : Aᵀ * A = Matrix.diagonal d) :
    D.U * Matrix.diagonal (fun i ↦ Real.arctan (D.s i)) * D.Vᵀ =
      A * Matrix.diagonal (fun i ↦ arctanKernel (d i)) := by
  rw [compactSVD_cfc_left_right_eq hD Real.arctan arctanKernel arctanKernel_sq_mul,
    hgram, cfc_diagonal]

end FunctionalCalculusBridge

open scoped Matrix.Norms.Frobenius

/-! ### 2. Grassmann Logarithm Matrix Formula `U arctan(Σ) V^T` (Section 2.2) -/

/-- Thin-SVD matrix formula for the Grassmann logarithm: given orthonormal representatives
$Y_0, Y_1 \in \mathbb{R}^{m \times r}$, compute the compact SVD
$Y_1 (Y_0^T Y_1)^{-1} - Y_0 = U \Sigma V^T$ and return $U \arctan(\Sigma) V^T$. -/
def grassmannLogMat {m r : ℕ} (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ :=
  if h : r ≤ m then
    let A := grassmannLogDisplacement Y₀ Y₁
    let D := (Matrix.canonicalThinSVD A).castRank (Nat.min_eq_right h)
    D.U * Matrix.diagonal (fun i ↦ Real.arctan (D.s i)) * D.Vᵀ
  else 0

/-- Definitional expansion of `grassmannLogMat` when $r \le m$. -/
theorem grassmannLogMat_eq_of_le {m r : ℕ} (h : r ≤ m) (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) :
    let A := grassmannLogDisplacement Y₀ Y₁
    let D := (Matrix.canonicalThinSVD A).castRank (Nat.min_eq_right h)
    grassmannLogMat Y₀ Y₁ =
      D.U * Matrix.diagonal (fun i ↦ Real.arctan (D.s i)) * D.Vᵀ := by
  simp [grassmannLogMat, h]

/-- SVD-choice independence of `grassmannLogMat`: for any compact SVD $D$ of
$A = Y_1 (Y_0^T Y_1)^{-1} - Y_0$, `grassmannLogMat Y₀ Y₁` equals
$D.U\,\mathrm{diag}(\arctan \circ D.s)\,D.V^T$. -/
theorem grassmannLogMat_eq_compactSVD {m r : ℕ} (hrm : r ≤ m) (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix.CompactSVD m r r) (hD : D.IsCompactSVD (grassmannLogDisplacement Y₀ Y₁)) :
    grassmannLogMat Y₀ Y₁ =
      D.U * Matrix.diagonal (fun i ↦ Real.arctan (D.s i)) * D.Vᵀ := by
  rw [grassmannLogMat_eq_of_le hrm]
  let D₀ := (Matrix.canonicalThinSVD (grassmannLogDisplacement Y₀ Y₁)).castRank
    (Nat.min_eq_right hrm)
  have hD₀ : D₀.IsCompactSVD (grassmannLogDisplacement Y₀ Y₁) :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD _).1.castRank (Nat.min_eq_right hrm)
  rw [compactSVD_cfc_left_right_eq hD₀ Real.arctan arctanKernel arctanKernel_sq_mul,
    ← compactSVD_cfc_left_right_eq hD Real.arctan arctanKernel arctanKernel_sq_mul]

/-- Horizontality of the Grassmann logarithm matrix: if $Y_0^T Y_0 = I_r$ and $Y_0^T Y_1$ is
invertible, then $Y_0^T \mathrm{Log}_{Y_0}(Y_1) = 0$. -/
theorem grassmannLogMat_orth {m r : ℕ} {Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ}
    (hY₀ : Y₀ᵀ * Y₀ = 1) (hunit : IsUnit (Y₀ᵀ * Y₁)) :
    Y₀ᵀ * grassmannLogMat Y₀ Y₁ = 0 := by
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY₀
  rw [grassmannLogMat_eq_of_le hrm]
  let A := grassmannLogDisplacement Y₀ Y₁
  let D := (Matrix.canonicalThinSVD A).castRank (Nat.min_eq_right hrm)
  have hD : D.IsCompactSVD A :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD A).1.castRank (Nat.min_eq_right hrm)
  rw [compactSVD_cfc_left_right_eq hD Real.arctan arctanKernel arctanKernel_sq_mul,
    ← Matrix.mul_assoc, grassmannLogDisplacement_orth hY₀ hunit, Matrix.zero_mul]

/-- Right $O(r)$-equivariance of `grassmannLogMat`: if $r \le m$ and $Y_0^T Y_1$ is invertible,
then replacing $(Y_0, Y_1)$ by $(Y_0 R_0, Y_1 R_1)$ multiplies `grassmannLogMat` on the right by
$R_0$ and does not depend on $R_1$. -/
theorem grassmannLogMat_right_orth {m r : ℕ} (hrm : r ≤ m) (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ)
    (hunit : IsUnit (Y₀ᵀ * Y₁)) (R₀ R₁ : Matrix.unitaryGroup (Fin r) ℝ) :
    grassmannLogMat (Y₀ * (R₀ : Matrix (Fin r) (Fin r) ℝ))
      (Y₁ * (R₁ : Matrix (Fin r) (Fin r) ℝ)) =
      grassmannLogMat Y₀ Y₁ * (R₀ : Matrix (Fin r) (Fin r) ℝ) := by
  rw [grassmannLogMat_eq_of_le hrm, grassmannLogMat_eq_of_le hrm]
  let A := grassmannLogDisplacement Y₀ Y₁
  let D := (Matrix.canonicalThinSVD A).castRank (Nat.min_eq_right hrm)
  have hD : D.IsCompactSVD A :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD A).1.castRank (Nat.min_eq_right hrm)
  let A_R := grassmannLogDisplacement (Y₀ * (R₀ : Matrix (Fin r) (Fin r) ℝ))
    (Y₁ * (R₁ : Matrix (Fin r) (Fin r) ℝ))
  let D_R := (Matrix.canonicalThinSVD A_R).castRank (Nat.min_eq_right hrm)
  have hD_R : D_R.IsCompactSVD A_R :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD A_R).1.castRank (Nat.min_eq_right hrm)
  exact compactSVD_arctan_mul_orth hD hD_R R₀
    (grassmannLogDisplacement_right_orth Y₀ Y₁ hunit R₀ R₁)

/-! ### 3. Intrinsic Grassmann Logarithm Map and Normal-Neighborhood Agreement -/

/-- Intrinsic **Grassmann logarithm map** $\mathrm{Log}_{\mathcal{X}}(\mathcal{Y}) \in
T_{\mathcal{X}} \mathrm{Gr}(r, m)$: when all principal angles between $\mathcal{X}$ and
$\mathcal{Y}$ are strictly smaller than $\pi / 2$, computes the tangent vector represented by
`grassmannLogMat Y₀ Y₁` in orthonormal representatives; outside this acute locus it takes the
zero tangent vector. -/
def grassmannLog {r m : ℕ} (x y : Grassmannian r m) :
    TangentSpace (GrassmannModel r m) x :=
  if _ : ∀ j : Fin r, principalAnglesVec x y j < Real.pi / 2 then
    let rep₀ := exists_orthonormal_rep x
    let rep₁ := exists_orthonormal_rep y
    let Y₀ := rep₀.choose
    let hY₀ := rep₀.choose_spec.1
    let hx := rep₀.choose_spec.2
    let Y₁ := rep₁.choose
    let hY₁ := rep₁.choose_spec.1
    let hy := rep₁.choose_spec.2
    have hunit : IsUnit (Y₀ᵀ * Y₁) :=
      (forall_principalAnglesVec_lt_pi_div_two_iff_isUnit_transpose_mul Y₀ Y₁ hY₀ hY₁).1
        (by rwa [← hx, ← hy])
    let Δ : HorizontalTangent Y₀ := ⟨grassmannLogMat Y₀ Y₁, grassmannLogMat_orth hY₀ hunit⟩
    let v₀ : TangentSpace (GrassmannModel r m)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀) :=
      (tangentSpaceEquiv Y₀ hY₀).symm Δ
    cast (congrArg (TangentSpace (GrassmannModel r m)) hx.symm) v₀
  else 0

/-- Evaluation of `grassmannLog` in arbitrary orthonormal representatives $Y_0, Y_1$ satisfying
$\mathrm{IsUnit}(Y_0^T Y_1)$ (all principal angles $< \pi / 2$). -/
theorem grassmannLog_ofOrthonormalCols {r m : ℕ}
    (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) (hY₀ : Y₀ᵀ * Y₀ = 1) (hY₁ : Y₁ᵀ * Y₁ = 1)
    (hunit : IsUnit (Y₀ᵀ * Y₁)) :
    (tangentSpaceEquiv Y₀ hY₀
      (grassmannLog (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁))).val =
      grassmannLogMat Y₀ Y₁ := by
  set x := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀
  set y := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁
  have hacute : ∀ j : Fin r, principalAnglesVec x y j < Real.pi / 2 :=
    (forall_principalAnglesVec_lt_pi_div_two_iff_isUnit_transpose_mul Y₀ Y₁ hY₀ hY₁).2 hunit
  dsimp only [grassmannLog]
  split_ifs with h_ac
  swap
  · exact (h_ac hacute).elim
  set Y₀' := (exists_orthonormal_rep x).choose
  set hY₀' := (exists_orthonormal_rep x).choose_spec.1
  set hx : x = TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀' hY₀' :=
    (exists_orthonormal_rep x).choose_spec.2
  set Y₁' := (exists_orthonormal_rep y).choose
  set hY₁' := (exists_orthonormal_rep y).choose_spec.1
  set hy : y = TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁' hY₁' :=
    (exists_orthonormal_rep y).choose_spec.2
  obtain ⟨R₀, hR₀⟩ := (ofOrthonormalCols_eq_ofOrthonormalCols_iff hY₀ hY₀').1 hx
  obtain ⟨R₁, hR₁⟩ := (ofOrthonormalCols_eq_ofOrthonormalCols_iff hY₁ hY₁').1 hy
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY₀
  let Q₀ : Matrix (Fin r) (Fin r) ℝ := (R₀ : Matrix (Fin r) (Fin r) ℝ)
  let Q₁ : Matrix (Fin r) (Fin r) ℝ := (R₁ : Matrix (Fin r) (Fin r) ℝ)
  have hlog_eq : grassmannLogMat Y₀' Y₁' = grassmannLogMat Y₀ Y₁ * Q₀ := by
    dsimp only [Y₀', Y₁', Q₀]
    rw [hR₀, hR₁]
    exact grassmannLogMat_right_orth hrm Y₀ Y₁ hunit R₀ R₁
  have hunit' : IsUnit (Y₀'ᵀ * Y₁') :=
    (forall_principalAnglesVec_lt_pi_div_two_iff_isUnit_transpose_mul Y₀' Y₁' hY₀' hY₁').1
      (by rwa [← hx, ← hy])
  have horth : Y₀ᵀ * grassmannLogMat Y₀ Y₁ = 0 := grassmannLogMat_orth hY₀ hunit
  have horth' : (Y₀ * Q₀)ᵀ * (grassmannLogMat Y₀ Y₁ * Q₀) = 0 := by
    calc (Y₀ * Q₀)ᵀ * (grassmannLogMat Y₀ Y₁ * Q₀)
        = Q₀ᵀ * (Y₀ᵀ * grassmannLogMat Y₀ Y₁) * Q₀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [horth, Matrix.mul_zero, Matrix.zero_mul]
  have hYR_orth : (Y₀ * Q₀)ᵀ * (Y₀ * Q₀) = 1 := by
    dsimp only [Q₀]
    simpa only [← hR₀] using hY₀'
  have h_heq₁ := tangentSpaceEquiv_mul_orth Y₀ hY₀ R₀ hYR_orth (grassmannLogMat Y₀ Y₁) horth horth'
  have hsubst_cast : ∀ (z : Grassmannian r m) (hz : x = z)
      (w : TangentSpace (GrassmannModel r m) z),
      HEq (cast (congrArg (TangentSpace (GrassmannModel r m)) hz.symm) w) w := by
    rintro z rfl w; rfl
  have h_eq₂ : HEq ((tangentSpaceEquiv Y₀' hY₀').symm
        ⟨grassmannLogMat Y₀' Y₁', grassmannLogMat_orth hY₀' hunit'⟩)
      ((tangentSpaceEquiv (Y₀ * Q₀) hYR_orth).symm ⟨grassmannLogMat Y₀ Y₁ * Q₀, horth'⟩) := by
    have heq_rec : ∀ (A : Matrix (Fin m) (Fin r) ℝ) (hA : Aᵀ * A = 1) (hAEq : Y₀' = A)
        (Δ₁ : HorizontalTangent Y₀') (Δ₂ : HorizontalTangent A) (hΔ : Δ₁.val = Δ₂.val),
        HEq ((tangentSpaceEquiv Y₀' hY₀').symm Δ₁) ((tangentSpaceEquiv A hA).symm Δ₂) := by
      rintro A hA rfl Δ₁ Δ₂ hΔ
      exact heq_of_eq (congrArg (tangentSpaceEquiv Y₀' hY₀').symm (HorizontalTangent.ext hΔ))
    exact heq_rec (Y₀ * Q₀) hYR_orth hR₀ _ _ hlog_eq
  have h_eq :
      cast (congrArg (TangentSpace (GrassmannModel r m)) hx.symm)
        ((tangentSpaceEquiv Y₀' hY₀').symm
          ⟨grassmannLogMat Y₀' Y₁', grassmannLogMat_orth hY₀' hunit'⟩) =
      (tangentSpaceEquiv Y₀ hY₀).symm ⟨grassmannLogMat Y₀ Y₁, horth⟩ := by
    apply eq_of_heq
    exact (hsubst_cast _ hx _).trans (h_eq₂.trans h_heq₁)
  rw [h_eq, LinearIsometryEquiv.apply_symm_apply]

/-- The Grassmann logarithm of a point with itself vanishes:
$\mathrm{Log}_{\mathcal{X}}(\mathcal{X}) = 0$. -/
@[simp]
theorem grassmannLog_self {r m : ℕ} (x : Grassmannian r m) : grassmannLog x x = 0 := by
  obtain ⟨Y, hY, rfl⟩ := exists_orthonormal_rep x
  have hunit : IsUnit (Yᵀ * Y) := by rw [hY]; exact isUnit_one
  have hdisp : grassmannLogDisplacement Y Y = 0 := by
    rw [grassmannLogDisplacement, hY, inv_one, Matrix.mul_one, sub_self]
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY
  have hlog : grassmannLogMat Y Y = 0 := by
    rw [grassmannLogMat_eq_of_le hrm]
    let D := (Matrix.canonicalThinSVD (grassmannLogDisplacement Y Y)).castRank
      (Nat.min_eq_right hrm)
    have hD : D.IsCompactSVD (grassmannLogDisplacement Y Y) :=
      (Matrix.isOrderedThinSVD_canonicalThinSVD _).1.castRank (Nat.min_eq_right hrm)
    rw [compactSVD_cfc_left_right_eq hD Real.arctan arctanKernel arctanKernel_sq_mul, hdisp,
      Matrix.zero_mul]
  apply (tangentSpaceEquiv Y hY).injective
  apply HorizontalTangent.ext
  rw [grassmannLog_ofOrthonormalCols Y Y hY hY hunit, hlog, map_zero, HorizontalTangent.val_zero]

private lemma eq_zero_of_lt_pi_div_two_sin_eq_zero {θ : ℝ}
    (h0 : 0 ≤ θ) (hpi : θ < Real.pi / 2) (hsin : Real.sin θ = 0) : θ = 0 := by
  by_contra hne
  have hpos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hne)
  have hlt : θ < Real.pi := hpi.trans (by linarith [Real.pi_pos])
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' hsin

private theorem grassmannLogMat_aligned_eq {r m : ℕ}
    (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) (hY₀ : Y₀ᵀ * Y₀ = 1) (hY₁ : Y₁ᵀ * Y₁ = 1)
    (hunit : IsUnit (Y₀ᵀ * Y₁)) :
    ∃ P Q : Matrix.unitaryGroup (Fin r) ℝ,
      let X₀ := Y₀ * (P : Matrix (Fin r) (Fin r) ℝ)
      let X₁ := Y₁ * (Q : Matrix (Fin r) (Fin r) ℝ)
      let θ := principalAnglesVec
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁)
      let W := X₁ - X₀ * Matrix.diagonal (fun j ↦ Real.cos (θ j))
      X₀ᵀ * W = 0 ∧
      Wᵀ * W = Matrix.diagonal (fun j ↦ Real.sin (θ j) ^ 2) ∧
      grassmannLogMat X₀ X₁ =
        W * Matrix.diagonal (fun j ↦ if Real.sin (θ j) = 0 then 0 else θ j / Real.sin (θ j)) ∧
      (grassmannLogMat X₀ X₁)ᵀ * grassmannLogMat X₀ X₁ =
        Matrix.diagonal (fun j ↦ θ j ^ 2) := by
  obtain ⟨P, Q, hP, hQ, hM⟩ :=
    exists_orthogonal_transpose_mul_eq_cos_principalAngles Y₀ Y₁ hY₀ hY₁
  let Pu : Matrix.unitaryGroup (Fin r) ℝ :=
    ⟨P, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact mul_eq_one_comm.mp hP⟩
  let Qu : Matrix.unitaryGroup (Fin r) ℝ :=
    ⟨Q, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact mul_eq_one_comm.mp hQ⟩
  refine ⟨Pu, Qu, ?_⟩
  let X₀ := Y₀ * P
  let X₁ := Y₁ * Q
  let x₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀
  let y₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁
  let θ := principalAnglesVec x₀ y₀
  have hθ_lt : ∀ j : Fin r, θ j < Real.pi / 2 :=
    (forall_principalAnglesVec_lt_pi_div_two_iff_isUnit_transpose_mul Y₀ Y₁ hY₀ hY₁).2 hunit
  have hθ_0 : ∀ j : Fin r, 0 ≤ θ j := fun j ↦ principalAnglesVec_nonneg x₀ y₀ j
  have hcos_pos : ∀ j : Fin r, 0 < Real.cos (θ j) := fun j ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_0 j, Real.pi_pos], hθ_lt j⟩
  have hX₀ : X₀ᵀ * X₀ = 1 := by
    calc X₀ᵀ * X₀ = Pᵀ * (Y₀ᵀ * Y₀) * P := by
          simp only [X₀, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hY₀, Matrix.mul_one, hP]
  have hX₁ : X₁ᵀ * X₁ = 1 := by
    calc X₁ᵀ * X₁ = Qᵀ * (Y₁ᵀ * Y₁) * Q := by
          simp only [X₁, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hY₁, Matrix.mul_one, hQ]
  have hX₀X₁ : X₀ᵀ * X₁ = Matrix.diagonal (fun j ↦ Real.cos (θ j)) := by
    calc X₀ᵀ * X₁ = Pᵀ * (Y₀ᵀ * Y₁) * Q := by
          simp only [X₀, X₁, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * (P * Matrix.diagonal (fun j ↦ Real.cos (θ j)) * Qᵀ) * Q := by rw [hM]
      _ = (Pᵀ * P) * Matrix.diagonal (fun j ↦ Real.cos (θ j)) * (Qᵀ * Q) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ Real.cos (θ j)) := by
            rw [hP, hQ, Matrix.one_mul, Matrix.mul_one]
  let W := X₁ - X₀ * Matrix.diagonal (fun j ↦ Real.cos (θ j))
  have hX₀W : X₀ᵀ * W = 0 := by
    dsimp only [W]
    rw [Matrix.mul_sub, hX₀X₁, ← Matrix.mul_assoc, hX₀, Matrix.one_mul, sub_self]
  have hX₁X₀ : X₁ᵀ * X₀ = Matrix.diagonal (fun j ↦ Real.cos (θ j)) := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hX₀X₁
  have hWTW : Wᵀ * W = Matrix.diagonal (fun j ↦ Real.sin (θ j) ^ 2) := by
    dsimp only [W]
    calc (X₁ - X₀ * Matrix.diagonal (fun j ↦ Real.cos (θ j)))ᵀ *
          (X₁ - X₀ * Matrix.diagonal (fun j ↦ Real.cos (θ j)))
        = X₁ᵀ * X₁ - X₁ᵀ * X₀ * Matrix.diagonal (fun j ↦ Real.cos (θ j)) -
            Matrix.diagonal (fun j ↦ Real.cos (θ j)) * (X₀ᵀ * X₁) +
            Matrix.diagonal (fun j ↦ Real.cos (θ j)) * (X₀ᵀ * X₀) *
              Matrix.diagonal (fun j ↦ Real.cos (θ j)) := by
            simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.diagonal_transpose,
              Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
            abel
      _ = 1 - Matrix.diagonal (fun j ↦ Real.cos (θ j) ^ 2) := by
            rw [hX₁, hX₁X₀, hX₀X₁, hX₀, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j <;> simp [hij, sq]
      _ = Matrix.diagonal (fun j ↦ Real.sin (θ j) ^ 2) := by
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
              linarith [Real.sin_sq_add_cos_sq (θ i)]
            · simp [hij]
  have hinv : (X₀ᵀ * X₁)⁻¹ = Matrix.diagonal (fun j ↦ (Real.cos (θ j))⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [hX₀X₁, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [(hcos_pos i).ne']
    · simp [hij]
  have hA₀ : grassmannLogDisplacement X₀ X₁ =
      W * Matrix.diagonal (fun j ↦ (Real.cos (θ j))⁻¹) := by
    rw [grassmannLogDisplacement, hinv]
    dsimp only [W]
    rw [Matrix.sub_mul, Matrix.mul_assoc X₀, Matrix.diagonal_mul_diagonal]
    have hdiag1 : Matrix.diagonal (fun j ↦ Real.cos (θ j) * (Real.cos (θ j))⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [(hcos_pos i).ne']
      · simp [hij]
    rw [hdiag1, Matrix.mul_one]
  have hA₀TA₀ : (grassmannLogDisplacement X₀ X₁)ᵀ * grassmannLogDisplacement X₀ X₁ =
      Matrix.diagonal (fun j ↦ Real.tan (θ j) ^ 2) := by
    rw [hA₀, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Wᵀ W, hWTW, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    rw [Real.tan_eq_sin_div_cos]
    ring
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY₀
  let A₀ := grassmannLogDisplacement X₀ X₁
  let D₀ := (Matrix.canonicalThinSVD A₀).castRank (Nat.min_eq_right hrm)
  have hD₀ : D₀.IsCompactSVD A₀ :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD A₀).1.castRank (Nat.min_eq_right hrm)
  have hlog : grassmannLogMat X₀ X₁ =
      W * Matrix.diagonal (fun j ↦ if Real.sin (θ j) = 0 then 0 else θ j / Real.sin (θ j)) := by
    rw [grassmannLogMat_eq_of_le hrm,
      compactSVD_arctan_of_transpose_mul_self_eq_diagonal hD₀ hA₀TA₀]
    dsimp only [A₀]
    rw [hA₀, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, arctanKernel]
      by_cases hs : Real.sin (θ i) = 0
      · have hθ0 : θ i = 0 := eq_zero_of_lt_pi_div_two_sin_eq_zero (hθ_0 i) (hθ_lt i) hs
        simp [hθ0]
      · have htan_pos : 0 < Real.tan (θ i) := by
          rw [Real.tan_eq_sin_div_cos]
          have hsin_pos : 0 < Real.sin (θ i) := lt_of_le_of_ne
            (Real.sin_nonneg_of_nonneg_of_le_pi (hθ_0 i)
              ((hθ_lt i).le.trans (by linarith [Real.pi_pos])))
            (Ne.symm hs)
          exact div_pos hsin_pos (hcos_pos i)
        have htan_sq : Real.tan (θ i) ^ 2 ≠ 0 := pow_ne_zero 2 htan_pos.ne'
        simp only [hs, ↓reduceIte, htan_sq, Real.sqrt_sq htan_pos.le,
          Real.arctan_tan (by linarith [hθ_0 i, Real.pi_pos]) (hθ_lt i)]
        rw [Real.tan_eq_sin_div_cos]
        field_simp [hs, (hcos_pos i).ne']
    · simp [hij]
  have hgram : (grassmannLogMat X₀ X₁)ᵀ * grassmannLogMat X₀ X₁ =
      Matrix.diagonal (fun j ↦ θ j ^ 2) := by
    rw [hlog, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Wᵀ W, hWTW, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases hs : Real.sin (θ j) = 0
    · have hθ0 : θ j = 0 := eq_zero_of_lt_pi_div_two_sin_eq_zero (hθ_0 j) (hθ_lt j) hs
      simp [hθ0]
    · simp only [hs, ↓reduceIte]
      field_simp [hs]
  exact ⟨hX₀W, hWTW, hlog, hgram⟩

/-- **Singular values of $\mathrm{Log}_{Y_0}(Y_1)$ are principal angles**: when $Y_0^T Y_1$ is
invertible, the ordered singular values of `grassmannLogMat Y₀ Y₁` coincide with
`principalAnglesVec (ofOrthonormalCols Y₀ hY₀) (ofOrthonormalCols Y₁ hY₁)`. -/
theorem singularValues_grassmannLogMat_eq_principalAnglesVec {r m : ℕ}
    (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) (hY₀ : Y₀ᵀ * Y₀ = 1) (hY₁ : Y₁ᵀ * Y₁ = 1)
    (hunit : IsUnit (Y₀ᵀ * Y₁)) (k : Fin r) :
    (grassmannLogMat Y₀ Y₁).toEuclideanLin.singularValues k =
      principalAnglesVec
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁) k := by
  obtain ⟨P, Q, -, -, -, hgram⟩ := grassmannLogMat_aligned_eq Y₀ Y₁ hY₀ hY₁ hunit
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY₀
  have hlog : grassmannLogMat Y₀ Y₁ =
      grassmannLogMat (Y₀ * (P : Matrix (Fin r) (Fin r) ℝ))
        (Y₁ * (Q : Matrix (Fin r) (Fin r) ℝ)) * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
    rw [grassmannLogMat_right_orth hrm Y₀ Y₁ hunit P Q, Matrix.mul_assoc,
      unitaryGroup_mul_transpose_self P, Matrix.mul_one]
  set Δ := grassmannLogMat Y₀ Y₁
  set Δ₀ := grassmannLogMat (Y₀ * (P : Matrix (Fin r) (Fin r) ℝ))
    (Y₁ * (Q : Matrix (Fin r) (Fin r) ℝ))
  let θ := principalAnglesVec
    (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀)
    (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁)
  have hΔTΔ : Δᵀ * Δ = (P : Matrix (Fin r) (Fin r) ℝ) *
      Matrix.diagonal (fun j ↦ θ j ^ 2) * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
    calc Δᵀ * Δ = (Δ₀ * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ)ᵀ *
          (Δ₀ * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ) := by rw [hlog]
      _ = (P : Matrix (Fin r) (Fin r) ℝ) * (Δ₀ᵀ * Δ₀) * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (P : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal (fun j ↦ θ j ^ 2) *
            (P : Matrix (Fin r) (Fin r) ℝ)ᵀ := by rw [hgram]
  let e₀ : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) :=
    EuclideanSpace.basisFun (Fin r) ℝ
  let U : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv P
  let b : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) := e₀.map U
  have hμ_anti : Antitone (fun j : Fin r ↦ θ j ^ 2) := fun a b hab ↦ by
    have hθ_ab := principalAnglesVec_antitone
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀)
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁) hab
    have h0 : 0 ≤ θ b := principalAnglesVec_nonneg
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀)
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁) b
    nlinarith
  have hMe : ∀ j : Fin r, (LinearMap.adjoint Δ.toEuclideanLin ∘ₗ Δ.toEuclideanLin) (b j) =
      (θ j ^ 2) • b j := fun j ↦ by
    have hcol : ((P : Matrix (Fin r) (Fin r) ℝ) *ᵥ (e₀ j).ofLp) =
        fun i ↦ (P : Matrix (Fin r) (Fin r) ℝ) i j := by
      have he0 : (e₀ j).ofLp = Pi.single j (1 : ℝ) := by
        ext a
        simp only [e₀, EuclideanSpace.basisFun_apply]
        rfl
      rw [he0, Matrix.mulVec_single]
      ext i
      simp
    have hbj : b j = WithLp.toLp 2 (fun i ↦ (P : Matrix (Fin r) (Fin r) ℝ) i j) := by
      simp only [b, OrthonormalBasis.map_apply, U, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
      rw [hcol]
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hcomp : Δᵀ.toEuclideanLin (Δ.toEuclideanLin (b j)) = (Δᵀ * Δ).toEuclideanLin (b j) := by
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec_mulVec]
    rw [hcomp, hΔTΔ, hbj]
    ext i
    have hP_T : (P : Matrix (Fin r) (Fin r) ℝ)ᵀ *ᵥ
        (fun l ↦ (P : Matrix (Fin r) (Fin r) ℝ) l j) = Pi.single j (1 : ℝ) := by
      ext a
      have ha := congrFun (congrFun (unitaryGroup_transpose_mul_self P) a) j
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mulVec,
        dotProduct, Pi.single_apply, eq_comm] using ha
    have hdiag_vec : Matrix.diagonal (fun l ↦ θ l ^ 2) *ᵥ Pi.single j (1 : ℝ) =
        (θ j ^ 2) • Pi.single j (1 : ℝ) := by
      ext a
      rw [Matrix.mulVec_diagonal]
      by_cases haj : a = j
      · subst haj; simp
      · simp [Pi.single_eq_of_ne haj]
    have hmul : ((P : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal (fun l ↦ θ l ^ 2) *
        (P : Matrix (Fin r) (Fin r) ℝ)ᵀ) *ᵥ
        (fun l ↦ (P : Matrix (Fin r) (Fin r) ℝ) l j) =
        (θ j ^ 2) • (fun l ↦ (P : Matrix (Fin r) (Fin r) ℝ) l j) := by
      rw [← Matrix.mulVec_mulVec, hP_T, ← Matrix.mulVec_mulVec, hdiag_vec,
        Matrix.mulVec_smul, Matrix.mulVec_single]
      ext a
      simp
    have hi := congrFun hmul i
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      PiLp.smul_apply, smul_eq_mul, Pi.smul_apply] using hi
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    Δ.toEuclideanLin b hμ_anti hMe k
  exact (sq_eq_sq₀ (Δ.toEuclideanLin.singularValues_nonneg k)
    (principalAnglesVec_nonneg _ _ k)).1 hsq

/-- **Norm of Grassmann logarithm equals geodesic distance**:
$\|\mathrm{Log}_{\mathcal{X}}(\mathcal{Y})\| = d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y})$
whenever all principal angles between $\mathcal{X}$ and $\mathcal{Y}$ are strictly smaller than
$\pi / 2$. -/
theorem norm_grassmannLog_eq_dist {r m : ℕ} {x y : Grassmannian r m}
    (hacute : ∀ j : Fin r, principalAnglesVec x y j < Real.pi / 2) :
    ‖grassmannLog x y‖ = dist x y := by
  obtain ⟨Y₀, hY₀, rfl⟩ := exists_orthonormal_rep x
  obtain ⟨Y₁, hY₁, rfl⟩ := exists_orthonormal_rep y
  have hunit : IsUnit (Y₀ᵀ * Y₁) :=
    (forall_principalAnglesVec_lt_pi_div_two_iff_isUnit_transpose_mul Y₀ Y₁ hY₀ hY₁).1 hacute
  set x₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀
  set y₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁
  have hiso := (tangentSpaceEquiv Y₀ hY₀).norm_map (grassmannLog x₀ y₀)
  rw [← hiso, HorizontalTangent.norm_eq_frobenius,
    grassmannLog_ofOrthonormalCols Y₀ Y₁ hY₀ hY₁ hunit,
    dist_eq_sqrt_sum_sq_principalAngles]
  obtain ⟨P, Q, -, -, -, hgram⟩ := grassmannLogMat_aligned_eq Y₀ Y₁ hY₀ hY₁ hunit
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY₀
  have hlog : grassmannLogMat Y₀ Y₁ =
      grassmannLogMat (Y₀ * (P : Matrix (Fin r) (Fin r) ℝ))
        (Y₁ * (Q : Matrix (Fin r) (Fin r) ℝ)) * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
    rw [grassmannLogMat_right_orth hrm Y₀ Y₁ hunit P Q, Matrix.mul_assoc,
      unitaryGroup_mul_transpose_self P, Matrix.mul_one]
  set Δ₀ := grassmannLogMat (Y₀ * (P : Matrix (Fin r) (Fin r) ℝ))
    (Y₁ * (Q : Matrix (Fin r) (Fin r) ℝ))
  have hnorm_tr : ‖grassmannLogMat Y₀ Y₁‖ ^ 2 =
      ((grassmannLogMat Y₀ Y₁)ᵀ * grassmannLogMat Y₀ Y₁).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  have hsq : ‖grassmannLogMat Y₀ Y₁‖ ^ 2 = ∑ j : Fin r, principalAnglesVec x₀ y₀ j ^ 2 := by
    rw [hnorm_tr, hlog]
    calc ((Δ₀ * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ)ᵀ *
            (Δ₀ * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ)).trace
        = ((P : Matrix (Fin r) (Fin r) ℝ) * (Δ₀ᵀ * Δ₀) *
            (P : Matrix (Fin r) (Fin r) ℝ)ᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (((P : Matrix (Fin r) (Fin r) ℝ)ᵀ * (P : Matrix (Fin r) (Fin r) ℝ)) *
            (Δ₀ᵀ * Δ₀)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (Δ₀ᵀ * Δ₀).trace := by rw [unitaryGroup_transpose_mul_self P, Matrix.one_mul]
      _ = (Matrix.diagonal (fun j ↦ principalAnglesVec x₀ y₀ j ^ 2)).trace := by rw [hgram]
      _ = ∑ j : Fin r, principalAnglesVec x₀ y₀ j ^ 2 := Matrix.trace_diagonal _
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    (by rw [hsq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])

/-- **Exact exponential-logarithm inverse on the acute locus**: whenever all principal angles
between $\mathcal{X}$ and $\mathcal{Y}$ are strictly smaller than $\pi / 2$,
$\mathrm{Exp}_{\mathcal{X}}(\mathrm{Log}_{\mathcal{X}}(\mathcal{Y})) = \mathcal{Y}$. -/
theorem grassmannExp_grassmannLog_eq {r m : ℕ} {x y : Grassmannian r m}
    (hacute : ∀ j : Fin r, principalAnglesVec x y j < Real.pi / 2) :
    grassmannExp x (grassmannLog x y) = y := by
  obtain ⟨Y₀, hY₀, rfl⟩ := exists_orthonormal_rep x
  obtain ⟨Y₁, hY₁, rfl⟩ := exists_orthonormal_rep y
  have hunit : IsUnit (Y₀ᵀ * Y₁) :=
    (forall_principalAnglesVec_lt_pi_div_two_iff_isUnit_transpose_mul Y₀ Y₁ hY₀ hY₁).1 hacute
  set x₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀
  set y₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁
  let θ := principalAnglesVec x₀ y₀
  obtain ⟨P, Q, hX₀W, -, hlog_aligned, hgram⟩ := grassmannLogMat_aligned_eq Y₀ Y₁ hY₀ hY₁ hunit
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY₀
  let X₀ := Y₀ * (P : Matrix (Fin r) (Fin r) ℝ)
  let X₁ := Y₁ * (Q : Matrix (Fin r) (Fin r) ℝ)
  let W := X₁ - X₀ * Matrix.diagonal (fun j ↦ Real.cos (θ j))
  have hX₀ : X₀ᵀ * X₀ = 1 := by
    calc X₀ᵀ * X₀ = (P : Matrix (Fin r) (Fin r) ℝ)ᵀ * (Y₀ᵀ * Y₀) *
          (P : Matrix (Fin r) (Fin r) ℝ) := by
            simp only [X₀, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hY₀, Matrix.mul_one, unitaryGroup_transpose_mul_self P]
  have hX₁ : X₁ᵀ * X₁ = 1 := by
    calc X₁ᵀ * X₁ = (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * (Y₁ᵀ * Y₁) *
          (Q : Matrix (Fin r) (Fin r) ℝ) := by
            simp only [X₁, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hY₁, Matrix.mul_one, unitaryGroup_transpose_mul_self Q]
  have hW_col_zero : ∀ j : Fin r, Real.sin (θ j) = 0 → ∀ i : Fin m, W i j = 0 := by
    intro j hs i
    have hX₁X₀ : X₁ᵀ * X₀ = Matrix.diagonal (fun k ↦ Real.cos (θ k)) := by
      have hX₀W' : X₀ᵀ * (X₁ - X₀ * Matrix.diagonal (fun k ↦ Real.cos (θ k))) = 0 := by
        simpa only [X₀, X₁, θ, W] using hX₀W
      rw [Matrix.mul_sub, ← Matrix.mul_assoc X₀ᵀ X₀, hX₀, Matrix.one_mul, sub_eq_zero] at hX₀W'
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hX₀W'
    have hWTW : Wᵀ * W = Matrix.diagonal (fun k ↦ Real.sin (θ k) ^ 2) := by
      dsimp only [W]
      have hX₀X₁ : X₀ᵀ * X₁ = Matrix.diagonal (fun k ↦ Real.cos (θ k)) := by
        simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hX₁X₀
      calc (X₁ - X₀ * Matrix.diagonal (fun k ↦ Real.cos (θ k)))ᵀ *
            (X₁ - X₀ * Matrix.diagonal (fun k ↦ Real.cos (θ k)))
          = X₁ᵀ * X₁ - X₁ᵀ * X₀ * Matrix.diagonal (fun k ↦ Real.cos (θ k)) -
              Matrix.diagonal (fun k ↦ Real.cos (θ k)) * (X₀ᵀ * X₁) +
              Matrix.diagonal (fun k ↦ Real.cos (θ k)) * (X₀ᵀ * X₀) *
                Matrix.diagonal (fun k ↦ Real.cos (θ k)) := by
              simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.diagonal_transpose,
                Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
              abel
        _ = Matrix.diagonal (fun k ↦ Real.sin (θ k) ^ 2) := by
              rw [hX₁, hX₁X₀, hX₀X₁, hX₀, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              ext a b
              by_cases hab : a = b
              · subst hab
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
                  Matrix.diagonal_apply_eq]
                linarith [Real.sin_sq_add_cos_sq (θ a)]
              · simp [hab]
    have hdiag := congrFun (congrFun hWTW j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq, hs,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hdiag
    have hsq : W i j * W i j = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_self_nonneg (W k j)) |>.1
        hdiag i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 hsq
  have hexp_aligned : grassmannExpMat X₀ (grassmannLogMat X₀ X₁) = X₁ := by
    rw [grassmannExpMat_of_transpose_mul_self_eq_diagonal hrm hgram, hlog_aligned]
    change X₀ * Matrix.diagonal (fun i ↦ cosSqrtKernel (θ i ^ 2)) +
      (W * Matrix.diagonal (fun j ↦ if Real.sin (θ j) = 0 then 0 else θ j / Real.sin (θ j))) *
        Matrix.diagonal (fun i ↦ sincSqrtKernel (θ i ^ 2)) = X₁
    rw [Matrix.mul_assoc W, Matrix.diagonal_mul_diagonal]
    have hcos_eq : Matrix.diagonal (fun j ↦ cosSqrtKernel (θ j ^ 2)) =
        Matrix.diagonal (fun j ↦ Real.cos (θ j)) := by
      congr 1; funext j
      exact cosSqrtKernel_sq (θ j) (principalAnglesVec_nonneg x₀ y₀ j)
    have hsin_prod :
        W * Matrix.diagonal (fun j ↦
          (if Real.sin (θ j) = 0 then 0 else θ j / Real.sin (θ j)) *
            sincSqrtKernel (θ j ^ 2)) = W := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sincSqrtKernel]
      by_cases hs : Real.sin (θ j) = 0
      · simp [hs, hW_col_zero j hs i]
      · have hθpos : 0 < θ j := by
          by_contra hle
          have h0 : θ j = 0 := le_antisymm (not_lt.1 hle) (principalAnglesVec_nonneg x₀ y₀ j)
          exact hs (by rw [h0, Real.sin_zero])
        have hθsq : θ j ^ 2 ≠ 0 := pow_ne_zero 2 hθpos.ne'
        simp only [hs, ↓reduceIte, hθsq, Real.sqrt_sq hθpos.le]
        have h1 : (θ j / Real.sin (θ j)) * (Real.sin (θ j) / θ j) = 1 := by
          field_simp [hs, hθpos.ne']
        rw [h1, mul_one]
    rw [hcos_eq, hsin_prod]
    dsimp only [W]
    abel
  have hP_exp : grassmannExpMat Y₀ (grassmannLogMat Y₀ Y₁) =
      X₁ * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
    have hlog_eq : grassmannLogMat X₀ X₁ =
        grassmannLogMat Y₀ Y₁ * (P : Matrix (Fin r) (Fin r) ℝ) :=
      grassmannLogMat_right_orth hrm Y₀ Y₁ hunit P Q
    have hmulP := grassmannExpMat_mul_orth hrm Y₀ (grassmannLogMat Y₀ Y₁) P
    rw [← hlog_eq, hexp_aligned] at hmulP
    calc grassmannExpMat Y₀ (grassmannLogMat Y₀ Y₁)
        = (grassmannExpMat Y₀ (grassmannLogMat Y₀ Y₁) * (P : Matrix (Fin r) (Fin r) ℝ)) *
            (P : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
          rw [Matrix.mul_assoc, unitaryGroup_mul_transpose_self P, Matrix.mul_one]
      _ = X₁ * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ := by rw [← hmulP]
  let D := (Matrix.canonicalThinSVD (grassmannLogMat Y₀ Y₁)).castRank (Nat.min_eq_right hrm)
  have hD : D.IsCompactSVD (grassmannLogMat Y₀ Y₁) :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD _).1.castRank (Nat.min_eq_right hrm)
  have hval : (tangentSpaceEquiv Y₀ hY₀ (grassmannLog x₀ y₀)).val = grassmannLogMat Y₀ Y₁ :=
    grassmannLog_ofOrthonormalCols Y₀ Y₁ hY₀ hY₁ hunit
  rw [(grassmannExp_ofOrthonormalCols Y₀ hY₀ (grassmannLog x₀ y₀) D (hval ▸ hD)).1]
  have heq_sub :
      TauCeti.finiteGrassmannian.ofOrthonormalCols
          (grassmannExpMat Y₀ (tangentSpaceEquiv Y₀ hY₀ (grassmannLog x₀ y₀)).val)
          (grassmannExpMat_orthonormal hY₀ (tangentSpaceEquiv Y₀ hY₀ (grassmannLog x₀ y₀)).orth) =
        TauCeti.finiteGrassmannian.ofOrthonormalCols
          (X₁ * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ)
          (by
            calc (X₁ * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ)ᵀ *
                  (X₁ * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ)
                = (P : Matrix (Fin r) (Fin r) ℝ) * (X₁ᵀ * X₁) *
                    (P : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
                  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
              _ = 1 := by rw [hX₁, Matrix.mul_one, unitaryGroup_mul_transpose_self P]) := by
    congr 1
    rw [hval, hP_exp]
  rw [heq_sub]
  let Ptu : Matrix.unitaryGroup (Fin r) ℝ :=
    ⟨(P : Matrix (Fin r) (Fin r) ℝ)ᵀ, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      exact unitaryGroup_transpose_mul_self P⟩
  calc TauCeti.finiteGrassmannian.ofOrthonormalCols (X₁ * (P : Matrix (Fin r) (Fin r) ℝ)ᵀ) _
      = TauCeti.finiteGrassmannian.ofOrthonormalCols X₁ (by simpa using hX₁) :=
        TauCeti.finiteGrassmannian.ofOrthonormalCols_mul_unitary (by simpa using hX₁) Ptu
    _ = y₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols_mul_unitary (by simpa using hY₁) Q

/-- Riemannian exponential version of `grassmannExp_grassmannLog_eq`. -/
theorem riemannianExp_grassmannLog_eq {r m : ℕ} {x y : Grassmannian r m}
    (hacute : ∀ j : Fin r, principalAnglesVec x y j < Real.pi / 2) :
    TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) x
      (grassmannLog x y) = y := by
  rw [← grassmannExp_eq_riemannianExp]
  exact grassmannExp_grassmannLog_eq hacute

/-- **Constant-speed minimizing geodesic property along `grassmannLog`**: for $s, t \in [0, 1]$
and acute principal angles, the geodesic
$s \mapsto \mathrm{Exp}_{\mathcal{X}}(s\,\mathrm{Log}_{\mathcal{X}}(\mathcal{Y}))$ satisfies
$d_{\mathrm{Gr}}(\gamma(s), \gamma(t)) = |s - t|\, d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y})$. -/
theorem dist_grassmannExp_smul_grassmannLog_eq {r m : ℕ} {x y : Grassmannian r m}
    (hacute : ∀ j : Fin r, principalAnglesVec x y j < Real.pi / 2)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (grassmannExp x (s • grassmannLog x y)) (grassmannExp x (t • grassmannLog x y)) =
      |s - t| * dist x y := by
  rw [grassmannExp_eq_riemannianExp, grassmannExp_eq_riemannianExp]
  have hmin : ‖grassmannLog x y‖ ≤ dist x
      (TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) x
        (grassmannLog x y)) := by
    rw [norm_grassmannLog_eq_dist hacute, riemannianExp_grassmannLog_eq hacute]
  simpa only [norm_grassmannLog_eq_dist hacute] using
    TauCeti.Manifold.dist_riemannianExp_smul_riemannianExp_smul hmin hs ht

/-- **General geodesic extrapolation bound**: for any $\lambda \in \mathbb{R}$ (including
$\lambda \notin [0, 1]$) and acute principal angles,
$d_{\mathrm{Gr}}(\mathcal{X},
\mathrm{Exp}_{\mathcal{X}}(\lambda\,\mathrm{Log}_{\mathcal{X}}(\mathcal{Y})))
\le |\lambda|\, d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y})$. -/
theorem dist_grassmannExp_smul_grassmannLog_le {r m : ℕ} {x y : Grassmannian r m}
    (hacute : ∀ j : Fin r, principalAnglesVec x y j < Real.pi / 2) (s : ℝ) :
    dist x (grassmannExp x (s • grassmannLog x y)) ≤ |s| * dist x y := by
  rw [grassmannExp_eq_riemannianExp]
  have h := TauCeti.Manifold.dist_riemannianExp_le x (s • grassmannLog x y)
  simpa only [norm_smul, Real.norm_eq_abs, norm_grassmannLog_eq_dist hacute] using h

/-- **Exact inverse on the tangent ball of radius $\pi / 2$**: whenever
$\|v\| < \pi / 2$, `grassmannLog` is the exact left inverse of `riemannianExp` on
$\mathrm{Gr}(r, m)$. -/
theorem grassmannLog_riemannianExp_of_norm_lt {r m : ℕ} {x : Grassmannian r m}
    {v : TangentSpace (GrassmannModel r m) x} (hv : ‖v‖ < Real.pi / 2) :
    grassmannLog x
        (TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) x v) =
      v := by
  obtain ⟨Y₀, hY₀, hx⟩ := exists_orthonormal_rep x
  revert v hv
  rw [hx]
  intro v hv
  let Δ := tangentSpaceEquiv Y₀ hY₀ v
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY₀
  let D := (Matrix.canonicalThinSVD Δ.val).castRank (Nat.min_eq_right hrm)
  have hD : D.IsCompactSVD Δ.val :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD Δ.val).1.castRank (Nat.min_eq_right hrm)
  obtain ⟨hU, hV, hs_nonneg, heval⟩ := (Matrix.CompactSVD.isCompactSVD_iff D Δ.val).1 hD
  have hsum_sq : ∑ j : Fin r, D.s j ^ 2 = ‖v‖ ^ 2 := by
    have hiso := (tangentSpaceEquiv Y₀ hY₀).norm_map v
    rw [← hiso, HorizontalTangent.norm_eq_frobenius, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq]
    exact hD.sum_sq_eq_sum_sq_entries
  have hs_lt : ∀ i : Fin r, D.s i < Real.pi / 2 := fun i ↦ by
    have hi_le : D.s i ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← hsum_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (D.s j)) (Finset.mem_univ i)
    have hle : D.s i ≤ ‖v‖ := (sq_le_sq₀ (hs_nonneg i) (norm_nonneg v)).1 hi_le
    exact hle.trans_lt hv
  have hcos_pos : ∀ i : Fin r, 0 < Real.cos (D.s i) := fun i ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs_nonneg i, Real.pi_pos], hs_lt i⟩
  let Y₁ := (Y₀ * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
    D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) * D.Vᵀ
  have hY₀U_sin : Y₀ᵀ * (D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) = 0 := by
    have hY₀UD : Y₀ᵀ * D.U * Matrix.diagonal D.s = 0 := by
      calc Y₀ᵀ * D.U * Matrix.diagonal D.s
          = (Y₀ᵀ * D.eval) * D.V := by
            simp only [Matrix.CompactSVD.eval_def, Matrix.mul_assoc, hV, Matrix.mul_one]
        _ = (Y₀ᵀ * Δ.val) * D.V := by rw [← heval]
        _ = 0 := by rw [Δ.orth, Matrix.zero_mul]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply]
    by_cases hs : D.s j = 0
    · simp [hs]
    · have hij := congrFun (congrFun hY₀UD i) j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply] at hij
      have hdot : (∑ k : Fin m, Y₀ k i * D.U k j) = 0 := by
        have hdot' : (∑ k : Fin m, Y₀ᵀ i k * D.U k j) * D.s j = 0 := by simpa using hij
        exact (mul_eq_zero.1 hdot').resolve_right hs
      have hdot'' : (∑ k : Fin m, Y₀ᵀ i k * D.U k j) = 0 := by simpa using hdot
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hdot'', zero_mul]
  have hY₀Y₁ : Y₀ᵀ * Y₁ = D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) * D.Vᵀ := by
    calc Y₀ᵀ * Y₁
        = (Y₀ᵀ * Y₀) * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) * D.Vᵀ +
            (Y₀ᵀ * (D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i)))) * D.Vᵀ := by
          simp only [Y₁, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) * D.Vᵀ := by
          rw [hY₀, Matrix.one_mul, hY₀U_sin, Matrix.zero_mul, add_zero]
  have hVV : D.V * D.Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hinv_mat : (Y₀ᵀ * Y₁) * (D.V * Matrix.diagonal (fun i ↦ (Real.cos (D.s i))⁻¹) * D.Vᵀ) =
      1 := by
    calc (Y₀ᵀ * Y₁) * (D.V * Matrix.diagonal (fun i ↦ (Real.cos (D.s i))⁻¹) * D.Vᵀ)
        = D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) * (D.Vᵀ * D.V) *
            Matrix.diagonal (fun i ↦ (Real.cos (D.s i))⁻¹) * D.Vᵀ := by
          simp only [hY₀Y₁, Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal (fun i ↦ Real.cos (D.s i)) *
            Matrix.diagonal (fun i ↦ (Real.cos (D.s i))⁻¹)) * D.Vᵀ := by
          rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * 1 * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp [(hcos_pos i).ne']
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hVV]
  have hunit : IsUnit (Y₀ᵀ * Y₁) := by
    refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
    have hdet : (Y₀ᵀ * Y₁).det *
        (D.V * Matrix.diagonal (fun i ↦ (Real.cos (D.s i))⁻¹) * D.Vᵀ).det = 1 := by
      rw [← Matrix.det_mul, hinv_mat, Matrix.det_one]
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one hdet)
  have hinv : (Y₀ᵀ * Y₁)⁻¹ = D.V * Matrix.diagonal (fun i ↦ (Real.cos (D.s i))⁻¹) * D.Vᵀ :=
    Matrix.inv_eq_right_inv hinv_mat
  have hdisp : grassmannLogDisplacement Y₀ Y₁ =
      D.U * Matrix.diagonal (fun i ↦ Real.tan (D.s i)) * D.Vᵀ := by
    rw [grassmannLogDisplacement, hinv]
    have ht1 : Y₁ * (D.V * Matrix.diagonal (fun i ↦ (Real.cos (D.s i))⁻¹) * D.Vᵀ) =
        Y₀ + D.U * Matrix.diagonal (fun i ↦ Real.tan (D.s i)) * D.Vᵀ := by
      calc Y₁ * (D.V * Matrix.diagonal (fun i ↦ (Real.cos (D.s i))⁻¹) * D.Vᵀ)
          = (Y₀ * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
              D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) * (D.Vᵀ * D.V) *
              Matrix.diagonal (fun i ↦ (Real.cos (D.s i))⁻¹) * D.Vᵀ := by
            simp only [Y₁, Matrix.mul_assoc]
        _ = (Y₀ * D.V * (Matrix.diagonal (fun i ↦ Real.cos (D.s i)) *
                Matrix.diagonal (fun i ↦ (Real.cos (D.s i))⁻¹)) +
              D.U * (Matrix.diagonal (fun i ↦ Real.sin (D.s i)) *
                Matrix.diagonal (fun i ↦ (Real.cos (D.s i))⁻¹))) * D.Vᵀ := by
            rw [hV, Matrix.mul_one]
            simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = (Y₀ * D.V + D.U * Matrix.diagonal (fun i ↦ Real.tan (D.s i))) * D.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            have h1 : Matrix.diagonal (fun i ↦ Real.cos (D.s i) * (Real.cos (D.s i))⁻¹) = 1 := by
              ext i j
              by_cases hij : i = j
              · subst hij; simp [(hcos_pos i).ne']
              · simp [hij]
            have h2 : Matrix.diagonal (fun i ↦ Real.sin (D.s i) * (Real.cos (D.s i))⁻¹) =
                Matrix.diagonal (fun i ↦ Real.tan (D.s i)) := by
              congr 1; funext i; exact (Real.tan_eq_sin_div_cos _).symm
            rw [h1, h2, Matrix.mul_one]
        _ = Y₀ + D.U * Matrix.diagonal (fun i ↦ Real.tan (D.s i)) * D.Vᵀ := by
            rw [Matrix.add_mul, Matrix.mul_assoc Y₀ D.V, hVV, Matrix.mul_one]
    rw [ht1, add_sub_cancel_left]
  let D_tan : Matrix.CompactSVD m r r := ⟨D.U, fun i ↦ Real.tan (D.s i), D.V⟩
  have hD_tan : D_tan.IsCompactSVD (grassmannLogDisplacement Y₀ Y₁) := by
    rw [Matrix.CompactSVD.isCompactSVD_iff]
    refine ⟨hU, hV, fun i ↦ ?_, hdisp⟩
    change 0 ≤ Real.tan (D.s i)
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hs_nonneg i)
      ((hs_lt i).le.trans (by linarith [Real.pi_pos]))) (hcos_pos i).le
  have hlog_eq : grassmannLogMat Y₀ Y₁ = Δ.val := by
    rw [grassmannLogMat_eq_compactSVD hrm Y₀ Y₁ D_tan hD_tan]
    have hdiag_tan : Matrix.diagonal (fun i ↦ Real.arctan (D_tan.s i)) =
        Matrix.diagonal D.s := by
      congr 1
      funext i
      exact Real.arctan_tan (by linarith [hs_nonneg i, Real.pi_pos]) (hs_lt i)
    change D.U * Matrix.diagonal (fun i ↦ Real.arctan (D_tan.s i)) * D.Vᵀ = Δ.val
    rw [hdiag_tan]
    exact heval.symm
  have hY₁_orth : Y₁ᵀ * Y₁ = 1 := by
    let Vu : Matrix.unitaryGroup (Fin r) ℝ :=
      ⟨D.V, by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial]
        exact mul_eq_one_comm.mp hV⟩
    have hΔ' : Y₀ᵀ * (D.U * Matrix.diagonal D.s * (Vu : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 0 := by
      change Y₀ᵀ * D.eval = 0
      rw [← heval]
      exact Δ.orth
    simpa only [WeightedStiefel.weightedGrassmannExpCurve_def, Matrix.one_mul,
      Matrix.transpose_transpose, one_mul, Vu, Y₁] using
      isWeightedStiefel_weightedGrassmannExpCurve_unit Y₀ hY₀ D.U hU Vu D.s hΔ' 1
  rw [← grassmannExp_eq_riemannianExp, (grassmannExp_ofOrthonormalCols Y₀ hY₀ v D hD).2.1]
  apply (tangentSpaceEquiv Y₀ hY₀).injective
  apply HorizontalTangent.ext
  rw [grassmannLog_ofOrthonormalCols Y₀ Y₁ hY₀ hY₁_orth hunit, hlog_eq]

/-- **Agreement with `TauCeti.Manifold.riemannianLog`**: on any normal domain $U$ around
$\mathcal{X}$, `grassmannLog` agrees with `riemannianLog` at every point
$y \in \mathrm{Exp}_{\mathcal{X}}(U)$ whose Riemannian logarithm has norm strictly less than
$\pi / 2$. -/
theorem grassmannLog_eq_riemannianLog_of_norm_lt {r m : ℕ} {x y : Grassmannian r m}
    {U : Set (TangentSpace (GrassmannModel r m) x)}
    (hy : y ∈ TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) x '' U)
    (hnorm : ‖TauCeti.Manifold.riemannianLog (GrassmannModel r m) (Grassmannian r m) x U y‖ <
      Real.pi / 2) :
    grassmannLog x y =
      TauCeti.Manifold.riemannianLog (GrassmannModel r m) (Grassmannian r m) x U y := by
  have hinv := TauCeti.Manifold.riemannianExp_riemannianLog hy
  have hlog := grassmannLog_riemannianExp_of_norm_lt hnorm
  rwa [hinv] at hlog

/-- **Normal-ball agreement**: if `Metric.ball 0 R` is a normal domain at $\mathcal{X}$ with
$0 < R \le \pi / 2$ and $d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y}) < R$, then $\mathcal{Y}$ lies
in the normal ball image and `grassmannLog x y` agrees with `riemannianLog` on `Metric.ball 0 R`. -/
theorem grassmannLog_eq_riemannianLog_ball {r m : ℕ} {x y : Grassmannian r m} {R : ℝ}
    (hdom : TauCeti.Manifold.IsNormalDomain (GrassmannModel r m) (Grassmannian r m) x
      (Metric.ball 0 R))
    (hR : R ≤ Real.pi / 2) (hdist : dist x y < R) :
    y ∈ TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) x ''
        Metric.ball 0 R ∧
      grassmannLog x y =
        TauCeti.Manifold.riemannianLog (GrassmannModel r m) (Grassmannian r m) x
          (Metric.ball 0 R) y := by
  have hy : y ∈ TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) x ''
      Metric.ball 0 R := by
    rw [hdom.image_riemannianExp_ball (Metric.ball_subset_ball le_rfl), Metric.mem_eball,
      edist_dist, dist_comm]
    exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg hdist) |>.2 hdist
  have hmem :
      TauCeti.Manifold.riemannianLog (GrassmannModel r m) (Grassmannian r m) x
          (Metric.ball 0 R) y ∈ Metric.ball 0 R :=
    TauCeti.Manifold.riemannianLog_mem hy
  have hnorm :
      ‖TauCeti.Manifold.riemannianLog (GrassmannModel r m) (Grassmannian r m) x
          (Metric.ball 0 R) y‖ < Real.pi / 2 :=
    (mem_ball_zero_iff.1 hmem).trans_le hR
  exact ⟨hy, grassmannLog_eq_riemannianLog_of_norm_lt hy hnorm⟩

end Papers.arxiv_2606_16463
