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

public import PaperLib.Topology.Grassmannian.ChordalMetric
public import Papers.arxiv_2606_16463.Atlas
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Induced

import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Canonical Riemannian Structure on the Finite Grassmannian

This module equips `Papers.«arxiv-2606.16463».Grassmannian r m` with its canonical Riemannian
metric induced by the scaled projector embedding
$\Phi(\mathcal{Y}) = \frac{1}{\sqrt{2}} P(\mathcal{Y})$, proves that $\Phi$ is an immersion,
installs the `scoped` Riemannian bundle, metric-space, and Riemannian manifold instances, and
proves smoothness of Grassmannian curves lifted from smooth orthonormal matrix curves.

## Main declarations

* `Papers.«arxiv-2606.16463».projMatrix`,
  `Papers.«arxiv-2606.16463».projMatrix_ofOrthonormalCols`: orthogonal projector matrix $P = Y Y^T$.
* `Papers.«arxiv-2606.16463».scaledProjectorVec`,
  `Papers.«arxiv-2606.16463».contMDiff_scaledProjectorVec`,
  `Papers.«arxiv-2606.16463».injective_mvfderiv_scaledProjectorVec`: scaled projector embedding
  $\frac{1}{\sqrt{2}} P(\mathcal{Y})$ and its immersion property.
* `Papers.«arxiv-2606.16463».instRiemannianBundleGrassmannian`,
  `Papers.«arxiv-2606.16463».instIsContMDiffRiemannianBundleGrassmannian`,
  `Papers.«arxiv-2606.16463».instMetricSpaceGrassmannian`,
  `Papers.«arxiv-2606.16463».instIsRiemannianManifoldGrassmannian`: canonical Riemannian metric and
  geodesic metric-space structure on $\mathrm{Gr}(r, m)$.
* `Papers.«arxiv-2606.16463».contMDiff_ofOrthonormalCols`: smoothness of
  $t \mapsto \mathrm{span}(Z(t))$ for smooth orthonormal-column matrix curves.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 2.1 (`\label{sec:grassmann}`): $P = Y Y^T$, canonical Frobenius metric on
    $\mathrm{Gr}(r, m)$.

## Formalization notes

None.
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Orthogonal Projector Embedding and Canonical Riemannian Metric -/

/-- Orthogonal projector matrix $P = Y Y^T \in \mathbb{R}^{m \times m}$ onto a subspace
$\mathcal{Y} \in \mathrm{Gr}(r, m)$. -/
@[expose] def projMatrix {r m : ℕ} (x : Grassmannian r m) : Matrix (Fin m) (Fin m) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m)).symm
    (TauCeti.finiteGrassmannian.starProjectionMap x)

/-- For an orthonormal representative $Y$ ($Y^T Y = I_r$), the orthogonal projector matrix of
$\mathrm{span}(Y)$ equals $Y Y^T$. -/
@[simp, grind =]
theorem projMatrix_ofOrthonormalCols {r m : ℕ} (Y : Matrix (Fin m) (Fin r) ℝ)
    (hY : Yᵀ * Y = 1) :
    projMatrix (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) = Y * Yᵀ := by
  rw [projMatrix, TauCeti.finiteGrassmannian.starProjectionMap_ofOrthonormalCols Y hY]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m)).symm_apply_apply (Y * Yᵀ)

private def fullRankFrameCols {r m : ℕ} (f : TauCeti.finiteFullRankFrame ℝ r m) :
    Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i j ↦ f.1 j i

private theorem isUnit_transpose_mul_self_fullRankFrameCols {r m : ℕ}
    (f : TauCeti.finiteFullRankFrame ℝ r m) :
    IsUnit ((fullRankFrameCols f)ᵀ * fullRankFrameCols f) := by
  set X : Matrix (Fin m) (Fin r) ℝ := fullRankFrameCols f
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  by_contra hdet
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hv' : Xᵀ.mulVec (X.mulVec v) = 0 := by simpa [Matrix.mulVec_mulVec] using hv
  have hnorm : ‖X.toEuclideanLin (WithLp.toLp 2 v)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp]
    have hcomm : (∑ i : Fin m, (X.mulVec v) i * (X.mulVec v) i) =
        ∑ j : Fin r, v j * ∑ i : Fin m, X i j * (X.mulVec v) i := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hcomm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hvj : (∑ i : Fin m, X i j * (X.mulVec v) i) = 0 := congrFun hv' j
    rw [hvj, mul_zero]
  have hzero : X.toEuclideanLin (WithLp.toLp 2 v) = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm)
  have hlin : (∑ j : Fin r, v j • f.1 j) = 0 := by
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hzero) i
    simpa [X, fullRankFrameCols, Matrix.mulVec, dotProduct, mul_comm] using hi
  have hv0 : v = 0 := funext fun j ↦ DFunLike.congr_fun ((linearIndependent_iff.1 f.2)
    (Finsupp.onFinset Finset.univ v fun _ _ ↦ Finset.mem_univ _)
    (by simpa [Finsupp.linearCombination_apply] using hlin)) j
  exact hv_ne hv0

private theorem projMatrix_frameSpan {r m : ℕ} (f : TauCeti.finiteFullRankFrame ℝ r m) :
    projMatrix (TauCeti.finiteGrassmannian.frameSpan f) =
      fullRankFrameCols f * ((fullRankFrameCols f)ᵀ * fullRankFrameCols f)⁻¹ *
        (fullRankFrameCols f)ᵀ := by
  set X : Matrix (Fin m) (Fin r) ℝ := fullRankFrameCols f
  set G : Matrix (Fin r) (Fin r) ℝ := Xᵀ * X
  have hG : IsUnit G := isUnit_transpose_mul_self_fullRankFrameCols f
  set P : Matrix (Fin m) (Fin m) ℝ := X * G⁻¹ * Xᵀ
  rw [projMatrix]
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m)).symm_apply_eq.mpr
  ext v : 1
  rw [TauCeti.finiteGrassmannian.starProjectionMap_def]
  have hlin : ∀ y : Fin r → ℝ,
      ∑ j : Fin r, y j • WithLp.toLp 2 (f.1 j) = WithLp.toLp 2 (X.mulVec y) := fun y ↦ by
    ext i
    simp [X, fullRankFrameCols, Matrix.mulVec, dotProduct, mul_comm]
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (K := (TauCeti.finiteGrassmannian.frameSpan f).toEuclidean) ?_ ?_
  · rw [TauCeti.finiteGrassmannian.toEuclidean_frameSpan,
      Submodule.mem_span_range_iff_exists_fun]
    refine ⟨(G⁻¹ * Xᵀ).mulVec v.ofLp, ?_⟩
    rw [hlin]
    ext i
    change (X.mulVec ((G⁻¹ * Xᵀ).mulVec v.ofLp)) i = (P.mulVec v.ofLp) i
    simp only [P, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  · rw [Submodule.mem_orthogonal]
    intro w hw
    rw [TauCeti.finiteGrassmannian.toEuclidean_frameSpan,
      Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [hlin c]
    have hadj : ⟪v - Matrix.toEuclideanCLM (𝕜 := ℝ) P v, WithLp.toLp 2 (X.mulVec c)⟫ =
        ⟪WithLp.toLp 2 (Xᵀ.mulVec (v - Matrix.toEuclideanCLM (𝕜 := ℝ) P v).ofLp),
          WithLp.toLp 2 c⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [real_inner_comm, hadj]
    have hXT : Xᵀ.mulVec (v - Matrix.toEuclideanCLM (𝕜 := ℝ) P v).ofLp = 0 := by
      have hPv : (Matrix.toEuclideanCLM (𝕜 := ℝ) P v).ofLp = P.mulVec v.ofLp := rfl
      have hXP : Xᵀ * P = Xᵀ := calc
        Xᵀ * P = (Xᵀ * X) * G⁻¹ * Xᵀ := by simp only [P, Matrix.mul_assoc]
        _ = G * G⁻¹ * Xᵀ := rfl
        _ = (1 : Matrix (Fin r) (Fin r) ℝ) * Xᵀ := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det G).1 hG)]
        _ = Xᵀ := Matrix.one_mul _
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, hPv, Matrix.mulVec_mulVec, hXP, sub_self]
    rw [hXT, WithLp.toLp_zero, inner_zero_left]

private theorem contDiffAt_matMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : ℕ} {A : E → Matrix (Fin m) (Fin n) ℝ} {B : E → Matrix (Fin n) (Fin p) ℝ}
    {x₀ : E} (hA : ContDiffAt ℝ ∞ A x₀) (hB : ContDiffAt ℝ ∞ B x₀) :
    ContDiffAt ℝ ∞ (fun x ↦ A x * B x) x₀ := by
  refine contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ ↦
    ((contDiffAt_pi.1 ((contDiffAt_pi.1 hA) i) k).mul
      (contDiffAt_pi.1 ((contDiffAt_pi.1 hB) k) j))

private def matEntryCLM (m r : ℕ) (i : Fin m) (j : Fin r) :
    Matrix (Fin m) (Fin r) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ Fin r → ℝ) i)

private theorem hasFDerivAt_matEntry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} {f : E → Matrix (Fin m) (Fin r) ℝ} {f' : E →L[ℝ] Matrix (Fin m) (Fin r) ℝ}
    {x : E} (hf : HasFDerivAt f f' x) (i : Fin m) (j : Fin r) :
    HasFDerivAt (fun y ↦ f y i j) ((matEntryCLM m r i j).comp f') x :=
  (matEntryCLM m r i j).hasFDerivAt.comp x hf

private theorem hasFDerivAt_matMul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : ℕ} {A : E → Matrix (Fin m) (Fin n) ℝ} {B : E → Matrix (Fin n) (Fin p) ℝ}
    {A' : E →L[ℝ] Matrix (Fin m) (Fin n) ℝ} {B' : E →L[ℝ] Matrix (Fin n) (Fin p) ℝ}
    {x : E} (hA : HasFDerivAt A A' x) (hB : HasFDerivAt B B' x) (u : E) :
    fderiv ℝ (fun y ↦ A y * B y) x u = A' u * B x + A x * B' u := by
  let F' : E →L[ℝ] Matrix (Fin m) (Fin p) ℝ :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      ∑ k : Fin n,
        (B x k j • (matEntryCLM m n i k).comp A' + A x i k • (matEntryCLM n p k j).comp B')
  have hF' : HasFDerivAt (fun y ↦ A y * B y) F' x := by
    refine hasFDerivAt_pi.2 fun i ↦ hasFDerivAt_pi.2 fun j ↦ ?_
    have hterm : ∀ k : Fin n, HasFDerivAt (fun y ↦ A y i k * B y k j)
        (B x k j • (matEntryCLM m n i k).comp A' + A x i k • (matEntryCLM n p k j).comp B') x :=
      fun k ↦ ((hasFDerivAt_matEntry hA i k).mul (hasFDerivAt_matEntry hB k j)).congr_fderiv
        (by ext w; simp [matEntryCLM, add_comm])
    have hsum := HasFDerivAt.sum (u := Finset.univ) fun k _ ↦ hterm k
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp [Matrix.mul_apply])
  rw [hF'.fderiv]
  refine Matrix.ext fun i j ↦ ?_
  change (ContinuousLinearMap.pi fun i' : Fin m ↦ ContinuousLinearMap.pi fun j' : Fin p ↦
      ∑ k : Fin n,
        (B x k j' • (matEntryCLM m n i' k).comp A' + A x i' k • (matEntryCLM n p k j').comp B'))
      u i j =
    (A' u * B x + A x * B' u) i j
  rw [ContinuousLinearMap.pi_apply, ContinuousLinearMap.pi_apply, sum_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, matEntryCLM, smul_eq_mul,
    Finset.sum_add_distrib, Matrix.add_apply, Matrix.mul_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Scaled projector embedding $\Phi(\mathcal{Y}) = \frac{1}{\sqrt{2}} P(\mathcal{Y})$ into
`EuclideanSpace ℝ (Fin (m * m))`. -/
@[expose] def scaledProjectorVec (r m : ℕ) (x : Grassmannian r m) :
    EuclideanSpace ℝ (Fin (m * m)) :=
  (1 / √2) • matModelCLE m m (projMatrix x)

theorem scaledProjectorVec_def (r m : ℕ) (x : Grassmannian r m) :
    scaledProjectorVec r m x = (1 / √2) • matModelCLE m m (projMatrix x) :=
  rfl

theorem contMDiff_scaledProjectorVec (r m : ℕ) :
    ContMDiff (GrassmannModel r m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m * m))) ∞
      (scaledProjectorVec r m) := by
  by_cases hrm : r ≤ m
  · rw [contMDiff_iff]
    refine ⟨?_, ?_⟩
    · have hproj : Continuous (projMatrix (r := r) (m := m)) := by
        change Continuous fun x : Grassmannian r m ↦
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m)).symm
            (TauCeti.finiteGrassmannian.starProjectionMap x)
        exact Matrix.continuous_toEuclideanCLM_symm.comp
          TauCeti.finiteGrassmannian.continuous_starProjectionMap
      exact (continuous_const (y := (1 / √2 : ℝ))).smul ((matModelCLE m m).continuous.comp hproj)
    · intro x y
      let σ := chartPerm hrm x
      have hchart : chartAt (GrassmannModelSpace r m) x = grassmannChart hrm σ :=
        chartAt_grassmannian_eq hrm x
      have hext : extChartAt (GrassmannModel r m) x =
          (grassmannChart hrm σ).extend (GrassmannModel r m) := by
        simp only [extChartAt, hchart]
      rw [hext]
      intro v _hv
      let fA : Matrix (Fin r) (Fin (m - r)) ℝ →
          TauCeti.finiteFullRankFrame ℝ r (r + (m - r)) := permGraphFrame σ
      let fB : Matrix (Fin r) (Fin (m - r)) ℝ → TauCeti.finiteFullRankFrame ℝ r m :=
        fun A ↦ TauCeti.finiteFullRankFrame.map
          (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.add_sub_cancel' hrm)).symm).toLinearMap
          (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.add_sub_cancel' hrm)).symm).injective
          (fA A)
      have hX_smooth : ContDiff ℝ ∞ fun w : GrassmannModelSpace r m ↦
          fullRankFrameCols (fB ((matModelCLE r (m - r)).symm w)) := by
        refine contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ ?_
        simp only [fullRankFrameCols, Matrix.of_apply, fB, TauCeti.finiteFullRankFrame.coe_map,
          LinearEquiv.coe_coe, fA]
        exact (contDiff_permGraphFrame_entry σ j _).comp (matModelCLE r (m - r)).symm.contDiff
      have hXT_smooth : ContDiff ℝ ∞ fun w : GrassmannModelSpace r m ↦
          (fullRankFrameCols (fB ((matModelCLE r (m - r)).symm w)))ᵀ :=
        contDiff_pi' fun j ↦ contDiff_pi' fun i ↦
          (contDiff_apply ℝ _ j).comp ((contDiff_apply ℝ _ i).comp hX_smooth)
      let A₀ := (matModelCLE r (m - r)).symm v
      have hG_unit : IsUnit ((fullRankFrameCols (fB A₀))ᵀ * fullRankFrameCols (fB A₀)) :=
        isUnit_transpose_mul_self_fullRankFrameCols (fB A₀)
      have hG_smooth : ContDiff ℝ ∞ fun w : GrassmannModelSpace r m ↦
          (fullRankFrameCols (fB ((matModelCLE r (m - r)).symm w)))ᵀ *
            fullRankFrameCols (fB ((matModelCLE r (m - r)).symm w)) :=
        hXT_smooth.matrix_mul hX_smooth
      have hP_at : ContDiffAt ℝ ∞ (fun w : GrassmannModelSpace r m ↦
          scaledProjectorVec r m ((grassmannChart hrm σ).symm w)) v := by
        have hmat_at : ContDiffAt ℝ ∞ (fun w : GrassmannModelSpace r m ↦
            let X := fullRankFrameCols (fB ((matModelCLE r (m - r)).symm w))
            X * (Xᵀ * X)⁻¹ * Xᵀ) v :=
          contDiffAt_matMul
            (contDiffAt_matMul hX_smooth.contDiffAt
              (contDiffAt_matrix_inv_of_isUnit hG_smooth hG_unit))
            hXT_smooth.contDiffAt
        have houter : ContDiff ℝ ∞ fun M : Matrix (Fin m) (Fin m) ℝ ↦
            (1 / √2 : ℝ) • matModelCLE m m M :=
          (contDiff_const (c := (1 / √2 : ℝ))).smul (matModelCLE m m).contDiff
        refine (ContDiff.comp_contDiffAt v houter hmat_at).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ ?_)
        have hspan : (grassmannChart hrm σ).symm w =
            TauCeti.finiteGrassmannian.frameSpan (fB ((matModelCLE r (m - r)).symm w)) := by
          rw [grassmannChart_symm_apply, ← frameSpan_permGraphFrame, ambHomeo_frameSpan]
        change scaledProjectorVec r m ((grassmannChart hrm σ).symm w) =
          (1 / √2 : ℝ) • matModelCLE m m
            (let X := fullRankFrameCols (fB ((matModelCLE r (m - r)).symm w))
            X * (Xᵀ * X)⁻¹ * Xᵀ)
        rw [hspan]
        dsimp only [scaledProjectorVec]
        rw [projMatrix_frameSpan]
      convert hP_at.contDiffWithinAt using 1
      ext w
      simp
  · intro x
    have : IsEmpty (Grassmannian r m) := TauCeti.finiteGrassmannian.isEmpty_of_lt (not_le.1 hrm)
    exact isEmptyElim x

theorem injective_mvfderiv_scaledProjectorVec (r m : ℕ) (x : Grassmannian r m) :
    Function.Injective (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) x) := by
  by_cases hrm : r ≤ m
  · let σ := chartPerm hrm x
    let q := m - r
    have hq : r + q = m := Nat.add_sub_cancel' hrm
    let eAmb : Fin (r + q) ≃ Fin m := finCongr hq
    let A₀ : Matrix (Fin r) (Fin q) ℝ :=
      (matModelCLE r q).symm (extChartAt (GrassmannModel r m) x x)
    let fA : Matrix (Fin r) (Fin q) ℝ → TauCeti.finiteFullRankFrame ℝ r (r + q) :=
      permGraphFrame σ
    let fB : Matrix (Fin r) (Fin q) ℝ → TauCeti.finiteFullRankFrame ℝ r m :=
      fun A ↦ TauCeti.finiteFullRankFrame.map
        (LinearEquiv.funCongrLeft ℝ ℝ eAmb.symm).toLinearMap
        (LinearEquiv.funCongrLeft ℝ ℝ eAmb.symm).injective (fA A)
    let X : Matrix (Fin r) (Fin q) ℝ → Matrix (Fin m) (Fin r) ℝ :=
      fun A ↦ fullRankFrameCols (fB A)
    let P : Matrix (Fin r) (Fin q) ℝ → Matrix (Fin m) (Fin m) ℝ :=
      fun A ↦ X A * ((X A)ᵀ * X A)⁻¹ * (X A)ᵀ
    have hX_smooth : ContDiff ℝ ∞ X := by
      refine contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ ?_
      simp only [X, fullRankFrameCols, Matrix.of_apply, fB, TauCeti.finiteFullRankFrame.coe_map,
        LinearEquiv.coe_coe, fA]
      exact contDiff_permGraphFrame_entry σ j _
    have hXT_smooth : ContDiff ℝ ∞ fun A ↦ (X A)ᵀ :=
      contDiff_pi' fun j ↦ contDiff_pi' fun i ↦
        (contDiff_apply ℝ _ j).comp ((contDiff_apply ℝ _ i).comp hX_smooth)
    have hP_at : ContDiffAt ℝ ∞ P A₀ := by
      have hG : ContDiff ℝ ∞ fun A ↦ (X A)ᵀ * X A := hXT_smooth.matrix_mul hX_smooth
      exact contDiffAt_matMul
        (contDiffAt_matMul hX_smooth.contDiffAt
          (contDiffAt_matrix_inv_of_isUnit hG
            (isUnit_transpose_mul_self_fullRankFrameCols (fB A₀))))
        hXT_smooth.contDiffAt
    have hPX : ∀ A, P A * X A = X A := fun A ↦ by
      have hdet : IsUnit ((X A)ᵀ * X A).det :=
        (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_transpose_mul_self_fullRankFrameCols (fB A))
      calc X A * ((X A)ᵀ * X A)⁻¹ * (X A)ᵀ * X A
          = X A * (((X A)ᵀ * X A)⁻¹ * ((X A)ᵀ * X A)) := by
              simp only [Matrix.mul_assoc]
        _ = X A := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    have hchart_eq : (scaledProjectorVec r m ∘ (extChartAt (GrassmannModel r m) x).symm) =
        fun w ↦ (1 / √2 : ℝ) • matModelCLE m m (P ((matModelCLE r q).symm w)) := by
      ext w k
      have hspan : (extChartAt (GrassmannModel r m) x).symm w =
          TauCeti.finiteGrassmannian.frameSpan (fB ((matModelCLE r q).symm w)) := by
        have hext : (extChartAt (GrassmannModel r m) x).symm w =
            (grassmannChart hrm σ).symm w := by
          rw [extChartAt, GrassmannModel_def]
          simp only [OpenPartialHomeomorph.extend_coe_symm,
            modelWithCornersSelf_coe_symm, Function.comp_id]
          rw [chartAt_grassmannian_eq hrm x]
        rw [hext, grassmannChart_symm_apply, ← frameSpan_permGraphFrame, ambHomeo_frameSpan]
      simp only [Function.comp_apply, scaledProjectorVec, hspan, projMatrix_frameSpan, P, X]
    have hdiffP : DifferentiableAt ℝ P A₀ := hP_at.differentiableAt (by simp)
    have hdiffX : DifferentiableAt ℝ X A₀ := (hX_smooth.differentiable (by simp)) A₀
    let scaleCLM : Matrix (Fin m) (Fin m) ℝ →L[ℝ] EuclideanSpace ℝ (Fin (m * m)) :=
      (1 / √2 : ℝ) • (matModelCLE m m : Matrix (Fin m) (Fin m) ℝ →L[ℝ]
        EuclideanSpace ℝ (Fin (m * m)))
    let L : GrassmannModelSpace r m →L[ℝ] EuclideanSpace ℝ (Fin (m * m)) :=
      scaleCLM.comp ((fderiv ℝ P A₀).comp ((matModelCLE r q).symm :
        GrassmannModelSpace r m →L[ℝ] Matrix (Fin r) (Fin q) ℝ))
    have hmvf : mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) x = L := by
      have h1 : HasFDerivAt (fun w : GrassmannModelSpace r m ↦
          (1 / √2 : ℝ) • matModelCLE m m (P ((matModelCLE r q).symm w))) L
          (extChartAt (GrassmannModel r m) x x) := by
        have hP' : HasFDerivAt P (fderiv ℝ P A₀)
            ((matModelCLE r q).symm (extChartAt (GrassmannModel r m) x x)) :=
          hdiffP.hasFDerivAt
        have hp : HasFDerivAt (fun w : GrassmannModelSpace r m ↦
            P ((matModelCLE r q).symm w))
            ((fderiv ℝ P A₀).comp ((matModelCLE r q).symm :
              GrassmannModelSpace r m →L[ℝ] Matrix (Fin r) (Fin q) ℝ))
            (extChartAt (GrassmannModel r m) x x) :=
          hP'.comp (extChartAt (GrassmannModel r m) x x) (matModelCLE r q).symm.hasFDerivAt
        exact scaleCLM.hasFDerivAt.comp (extChartAt (GrassmannModel r m) x x) hp
      have h3 : HasMFDerivAt (GrassmannModel r m)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (m * m))) (scaledProjectorVec r m) x L := by
        refine ⟨(contMDiff_scaledProjectorVec r m x).continuousAt, ?_⟩
        have hw : writtenInExtChartAt (GrassmannModel r m)
            𝓘(ℝ, EuclideanSpace ℝ (Fin (m * m))) x (scaledProjectorVec r m) =
            fun w ↦ (1 / √2 : ℝ) • matModelCLE m m (P ((matModelCLE r q).symm w)) := by
          ext w k
          simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe, chartAt_self_eq,
            OpenPartialHomeomorph.refl_apply]
          exact congrFun (congrArg WithLp.ofLp (congrFun hchart_eq w)) k
        rw [hw]
        exact h1.hasFDerivWithinAt
      exact h3.mfderiv
    intro u v huv
    rw [← sub_eq_zero, ← map_sub] at huv
    set w := u - v
    set H : Matrix (Fin r) (Fin q) ℝ := (matModelCLE r q).symm w
    have hDP : fderiv ℝ P A₀ H = 0 := by
      rw [hmvf] at huv
      have h2 : (1 / √2 : ℝ) • matModelCLE m m (fderiv ℝ P A₀ H) = 0 := huv
      rcases smul_eq_zero.1 h2 with hsqrt | hmat
      · exact absurd hsqrt (by positivity)
      · exact (matModelCLE m m).injective (by simpa using hmat)
    have hprod_deriv : fderiv ℝ (fun A ↦ P A * X A) A₀ H =
        fderiv ℝ P A₀ H * X A₀ + P A₀ * fderiv ℝ X A₀ H :=
      hasFDerivAt_matMul_apply hdiffP.hasFDerivAt hdiffX.hasFDerivAt H
    have hPX_deriv : fderiv ℝ (fun A ↦ P A * X A) A₀ H = fderiv ℝ X A₀ H := by
      rw [show (fun A ↦ P A * X A) = X from funext hPX]
    rw [hPX_deriv, hDP, Matrix.zero_mul, zero_add] at hprod_deriv
    set M : Matrix (Fin r) (Fin r) ℝ :=
      ((X A₀)ᵀ * X A₀)⁻¹ * (X A₀)ᵀ * fderiv ℝ X A₀ H
    have hDX_eq : fderiv ℝ X A₀ H = X A₀ * M := by
      calc fderiv ℝ X A₀ H = P A₀ * fderiv ℝ X A₀ H := hprod_deriv
        _ = X A₀ * M := by simp only [P, M, Matrix.mul_assoc]
    have htop_X : ∀ (A : Matrix (Fin r) (Fin q) ℝ) (j k : Fin r),
        X A (eAmb (σ (Fin.castAdd q j))) k = (Pi.single k (1 : ℝ) : Fin r → ℝ) j := fun A j k ↦ by
      simp [X, fullRankFrameCols, fB, fA, permGraphFrame_apply, eAmb]
    have htop_DX : ∀ j k : Fin r, (fderiv ℝ X A₀ H) (eAmb (σ (Fin.castAdd q j))) k = 0 := by
      intro j k
      have heval := hasFDerivAt_matEntry hdiffX.hasFDerivAt (eAmb (σ (Fin.castAdd q j))) k
      rw [show (fun A ↦ X A (eAmb (σ (Fin.castAdd q j))) k) =
        fun _ ↦ (Pi.single k (1 : ℝ) : Fin r → ℝ) j from funext fun A ↦ htop_X A j k] at heval
      have huniq : (fderiv ℝ X A₀ H) (eAmb (σ (Fin.castAdd q j))) k = 0 :=
        ContinuousLinearMap.ext_iff.1 (heval.unique (hasFDerivAt_const _ A₀)) H
      exact huniq
    have hM : M = 0 := by
      ext j k
      have h1 := congrFun (congrFun hDX_eq (eAmb (σ (Fin.castAdd q j)))) k
      rw [htop_DX j k, Matrix.mul_apply] at h1
      have hsum : (∑ l : Fin r, X A₀ (eAmb (σ (Fin.castAdd q j))) l * M l k) = M j k := by
        rw [Finset.sum_eq_single j]
        · simp [htop_X A₀ j j]
        · intro l _ hlj
          simp [htop_X A₀ j l, hlj]
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      exact hsum.symm.trans h1.symm
    have hDX0 : fderiv ℝ X A₀ H = 0 := by
      rw [hDX_eq, hM, Matrix.mul_zero]
    have hbot_X : ∀ (A : Matrix (Fin r) (Fin q) ℝ) (l : Fin q) (k : Fin r),
        X A (eAmb (σ (Fin.natAdd r l))) k = A k l := fun A l k ↦ by
      simp [X, fullRankFrameCols, fB, fA, permGraphFrame_apply, eAmb]
    have hH : H = 0 := by
      ext k l
      have heval := hasFDerivAt_matEntry hdiffX.hasFDerivAt (eAmb (σ (Fin.natAdd r l))) k
      rw [show (fun A ↦ X A (eAmb (σ (Fin.natAdd r l))) k) = fun A ↦ A k l from
        funext fun A ↦ hbot_X A l k] at heval
      have heval2 : HasFDerivAt (fun A : Matrix (Fin r) (Fin q) ℝ ↦ A k l)
          (matEntryCLM r q k l) A₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) l).hasFDerivAt.comp A₀
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ Fin q → ℝ) k).hasFDerivAt
      have h2 := ContinuousLinearMap.ext_iff.1 (heval.unique heval2) H
      have h2' : (fderiv ℝ X A₀ H) (eAmb (σ (Fin.natAdd r l))) k = H k l := h2
      rw [hDX0, Matrix.zero_apply] at h2'
      exact h2'.symm
    have hw : w = 0 := (matModelCLE r q).symm.injective (hH.trans (map_zero _).symm)
    exact sub_eq_zero.1 hw
  · have : IsEmpty (Grassmannian r m) := TauCeti.finiteGrassmannian.isEmpty_of_lt (not_le.1 hrm)
    exact isEmptyElim x

/-- Canonical $C^\infty$ Riemannian metric on `Grassmannian r m` induced by the scaled projector
embedding $\frac{1}{\sqrt{2}} P(\mathcal{Y})$. -/
@[expose] def grassmannRiemannianMetric (r m : ℕ) :
    ContMDiffRiemannianMetric (GrassmannModel r m) ∞ (GrassmannModelSpace r m)
      (fun x : Grassmannian r m ↦ TangentSpace (GrassmannModel r m) x) :=
  TauCeti.inducedRiemannianMetric (scaledProjectorVec r m)
    (contMDiff_scaledProjectorVec r m) (injective_mvfderiv_scaledProjectorVec r m)

/-- Scoped `RiemannianBundle` instance on `Grassmannian r m`. -/
@[instance_reducible]
scoped instance instRiemannianBundleGrassmannian (r m : ℕ) :
    RiemannianBundle (fun x : Grassmannian r m ↦ TangentSpace (GrassmannModel r m) x) :=
  ⟨(grassmannRiemannianMetric r m).toRiemannianMetric⟩

/-- Inner product formula for the canonical Riemannian metric on `Grassmannian r m`. -/
theorem grassmannRiemannianMetric_inner (r m : ℕ) (x : Grassmannian r m)
    (v w : TangentSpace (GrassmannModel r m) x) :
    ⟪v, w⟫ = ⟪mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) x v,
      mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) x w⟫ := by
  change ((grassmannRiemannianMetric r m).toRiemannianMetric).inner x v w = _
  dsimp only [grassmannRiemannianMetric, ContMDiffRiemannianMetric.toRiemannianMetric]
  exact TauCeti.inducedRiemannianMetric_inner (n := ∞) (scaledProjectorVec r m)
    (contMDiff_scaledProjectorVec r m) (injective_mvfderiv_scaledProjectorVec r m) x v w

/-- Scoped `IsContMDiffRiemannianBundle` instance on `Grassmannian r m`. -/
scoped instance instIsContMDiffRiemannianBundleGrassmannian (r m : ℕ) :
    IsContMDiffRiemannianBundle (GrassmannModel r m) ∞ (GrassmannModelSpace r m)
      (fun x : Grassmannian r m ↦ TangentSpace (GrassmannModel r m) x) :=
  Bundle.instIsContMDiffRiemannianBundle (grassmannRiemannianMetric r m)

theorem t3Space_grassmannian (r m : ℕ) : T3Space (Grassmannian r m) := by
  let _ : MetricSpace (Grassmannian r m) :=
    TauCeti.finiteGrassmannian.withChordalHomeomorph.symm.isEmbedding.comapMetricSpace
  infer_instance

/-- Scoped `MetricSpace` instance on `Grassmannian r m` induced by its canonical Riemannian
metric. -/
@[instance_reducible]
scoped instance (priority := low) instMetricSpaceGrassmannian (r m : ℕ) :
    MetricSpace (Grassmannian r m) :=
  let _ : T3Space (Grassmannian r m) := t3Space_grassmannian r m
  let _ : IsContinuousRiemannianBundle (GrassmannModelSpace r m)
      (fun x : Grassmannian r m ↦ TangentSpace (GrassmannModel r m) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := GrassmannModel r m) (n := ∞)
  TauCeti.MetricSpace.ofRiemannianMetric (GrassmannModel r m) (Grassmannian r m)

/-- Scoped `IsRiemannianManifold` instance on `Grassmannian r m`. -/
scoped instance instIsRiemannianManifoldGrassmannian (r m : ℕ) :
    IsRiemannianManifold (GrassmannModel r m) (Grassmannian r m) :=
  have _ : T3Space (Grassmannian r m) := t3Space_grassmannian r m
  have _ : IsContinuousRiemannianBundle (GrassmannModelSpace r m)
      (fun x : Grassmannian r m ↦ TangentSpace (GrassmannModel r m) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := GrassmannModel r m) (n := ∞)
  inferInstance

/-- Any smooth matrix curve $Z : \mathbb{R} \to \mathbb{R}^{m \times r}$ with orthonormal columns
($Z(t)^T Z(t) = I_r$) induces a smooth Grassmannian curve
$t \mapsto \mathrm{span}(Z(t))$. -/
theorem contMDiff_ofOrthonormalCols {r m : ℕ} (Z : ℝ → Matrix (Fin m) (Fin r) ℝ)
    (hZ : ∀ t, (Z t)ᵀ * Z t = 1) (hZ_smooth : ∀ i j, ContDiff ℝ ∞ fun t ↦ Z t i j) :
    ContMDiff 𝓘(ℝ, ℝ) (GrassmannModel r m) ∞
      (fun s ↦ TauCeti.finiteGrassmannian.ofOrthonormalCols (Z s) (hZ s)) := by
  set γ : ℝ → Grassmannian r m :=
    fun s ↦ TauCeti.finiteGrassmannian.ofOrthonormalCols (Z s) (hZ s)
  by_cases hrm : r ≤ m
  · rw [contMDiff_iff]
    have hγ_cont : Continuous γ := by
      have hframe : Continuous fun s : ℝ ↦ TauCeti.finiteOrthonormalFrame.toFullRankFrame
          ⟨fun j ↦ (Z s).col j,
            TauCeti.finiteGrassmannian.orthonormal_col_of_conjTranspose_mul_self (hZ s)⟩ :=
        TauCeti.finiteOrthonormalFrame.continuous_toFullRankFrame.comp
          (Continuous.subtype_mk (continuous_pi fun j ↦ continuous_pi fun i ↦
            (hZ_smooth i j).continuous) _)
      exact TauCeti.finiteGrassmannian.continuous_frameSpan.comp hframe
    refine ⟨hγ_cont, ?_⟩
    intro s₀ y
    let σ := chartPerm hrm y
    have hchart : chartAt (GrassmannModelSpace r m) y = grassmannChart hrm σ :=
      chartAt_grassmannian_eq hrm y
    have hext : extChartAt (GrassmannModel r m) y =
        (grassmannChart hrm σ).extend (GrassmannModel r m) := by
      simp only [extChartAt, hchart]
    rw [hext]
    intro s hs
    simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe]
    have hs_mem : γ s ∈ (grassmannChart hrm σ).source := by
      simpa using hs.2
    let fA : ℝ → TauCeti.finiteFullRankFrame ℝ r (r + (m - r)) := fun u ↦
      TauCeti.finiteFullRankFrame.map
        (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.add_sub_cancel' hrm))).toLinearMap
        (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.add_sub_cancel' hrm))).injective
        (TauCeti.finiteOrthonormalFrame.toFullRankFrame
          ⟨fun j ↦ (Z u).col j,
            TauCeti.finiteGrassmannian.orthonormal_col_of_conjTranspose_mul_self (hZ u)⟩)
    have hfA_span : ∀ u, (ambHomeo hrm).symm (γ u) =
        TauCeti.finiteGrassmannian.frameSpan (fA u) := fun u ↦ by
      have hZu : (Z u)ᴴ * Z u = 1 := by simpa using hZ u
      have hγu : γ u = TauCeti.finiteGrassmannian.ofOrthonormalCols (Z u) hZu := rfl
      rw [hγu, TauCeti.finiteGrassmannian.ofOrthonormalCols_def, ambHomeo_symm_frameSpan]
    have hmem_perm : TauCeti.finiteGrassmannian.frameSpan (fA s) ∈
        Set.range (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ) := by
      rw [grassmannChart_source] at hs_mem
      obtain ⟨w, hw, heq⟩ := hs_mem
      have hw' : (ambHomeo hrm).symm (γ s) ∈
          Set.range (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ) := by
        simpa [← heq] using hw
      rwa [hfA_span] at hw'
    have hu : IsUnit (Matrix.of fun i j ↦ (fA s).1 i (σ (Fin.castAdd (m - r) j))) :=
      (TauCeti.finiteGrassmannian.frameSpan_mem_range_permGraph_iff σ (fA s)).1 hmem_perm
    have hfA_entry : ∀ i l, ContDiff ℝ ∞ fun u : ℝ ↦ (fA u).1 i l := fun i l ↦ by
      simp only [fA, TauCeti.finiteFullRankFrame.coe_map, LinearEquiv.coe_coe,
        TauCeti.finiteOrthonormalFrame.coe_toFullRankFrame]
      exact hZ_smooth _ i
    have hB : ContDiff ℝ ∞ fun u : ℝ ↦
        Matrix.of fun i j ↦ (fA u).1 i (σ (Fin.castAdd (m - r) j)) :=
      contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ hfA_entry i _
    have hC : ContDiff ℝ ∞ fun u : ℝ ↦
        Matrix.of fun i k ↦ (fA u).1 i (σ (Fin.natAdd r k)) :=
      contDiff_pi' fun i ↦ contDiff_pi' fun k ↦ hfA_entry i _
    have hrat : ContDiffAt ℝ ∞ (fun u : ℝ ↦
        matModelCLE r (m - r)
          ((Matrix.of fun i j ↦ (fA u).1 i (σ (Fin.castAdd (m - r) j)))⁻¹ *
            Matrix.of fun i k ↦ (fA u).1 i (σ (Fin.natAdd r k)))) s :=
      (matModelCLE r (m - r)).contDiff.contDiffAt.comp s
        (contDiffAt_matMul (contDiffAt_matrix_inv_of_isUnit hB hu) hC.contDiffAt)
    refine (hrat.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hγ_cont.continuousAt.preimage_mem_nhds
      ((grassmannChart hrm σ).open_source.mem_nhds hs_mem)] with u hu_mem
    have hmem_u : TauCeti.finiteGrassmannian.frameSpan (fA u) ∈
        Set.range (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ) := by
      rw [grassmannChart_source] at hu_mem
      obtain ⟨w, hw, heq⟩ := hu_mem
      have hw' : (ambHomeo hrm).symm (γ u) ∈
          Set.range (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ) := by
        simpa [← heq] using hw
      rwa [hfA_span] at hw'
    have hu_unit := (TauCeti.finiteGrassmannian.frameSpan_mem_range_permGraph_iff σ
      (fA u)).1 hmem_u
    have hγu : γ u =
        TauCeti.finiteGrassmannian.ofOrthonormalCols (Z u) (by simpa using hZ u) := rfl
    have hγu' : (ambHomeo hrm).symm
        (TauCeti.finiteGrassmannian.ofOrthonormalCols (Z u) (by simpa using hZ u)) =
        TauCeti.finiteGrassmannian.frameSpan (fA u) := hfA_span u
    have hsymm_u : (extChartAt 𝓘(ℝ, ℝ) s₀).symm u = u := rfl
    simp only [Function.comp_apply, id_eq]
    rw [hsymm_u, grassmannChart_apply, hγu, hγu']
    exact congrArg (matModelCLE r (m - r))
      (TauCeti.finiteGrassmannian.permGraphChart_frameSpan σ (fA u) hu_unit)
  · intro s
    have : IsEmpty (Grassmannian r m) := TauCeti.finiteGrassmannian.isEmpty_of_lt (not_le.1 hrm)
    exact isEmptyElim (γ s)

end Papers.arxiv_2606_16463
