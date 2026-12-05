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

public import PaperLib.Topology.Grassmannian.Connectedness
public import PaperLib.Topology.Grassmannian.Homogeneous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IsManifold.Basic

import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Smooth Manifold Atlas on the Finite Grassmannian

This module equips `TauCeti.finiteGrassmannian ℝ r m` with its $C^\infty$ smooth manifold atlas via
the permuted coordinate graph charts `TauCeti.finiteGrassmannian.permGraphChart`, installed as
`scoped` instances inside `Papers.«arxiv-2606.16463»`.

## Main declarations

* `Papers.«arxiv-2606.16463».Grassmannian`: `TauCeti.finiteGrassmannian ℝ r m`.
* `Papers.«arxiv-2606.16463».GrassmannModelSpace`,
  `Papers.«arxiv-2606.16463».GrassmannModel`: model space $\mathbb{R}^{r(m - r)}$ and boundaryless
  model with corners.
* `Papers.«arxiv-2606.16463».matModelCLE`: continuous linear equivalence between
  `Matrix (Fin r) (Fin q) ℝ` and `EuclideanSpace ℝ (Fin (r * q))`.
* `Papers.«arxiv-2606.16463».instChartedSpaceGrassmannian`,
  `Papers.«arxiv-2606.16463».instIsManifoldGrassmannian`: smooth $C^\infty$ manifold structure on
  $\mathrm{Gr}(r, m)$.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 2.1 (`\label{sec:grassmann}`): $\mathrm{Gr}(r, m)$ as a smooth manifold of dimension
    $r(m - r)$.
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

noncomputable section

namespace Papers.arxiv_2606_16463

/-- The Grassmann manifold $\mathrm{Gr}(r, m)$ of $r$-dimensional linear subspaces of
$\mathbb{R}^m$. -/
abbrev Grassmannian (r m : ℕ) : Type :=
  TauCeti.finiteGrassmannian ℝ r m

/-- Euclidean coordinate model space $\mathbb{R}^{r(m - r)}$ for $\mathrm{Gr}(r, m)$. -/
abbrev GrassmannModelSpace (r m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (r * (m - r)))

/-- Boundaryless model with corners for $\mathrm{Gr}(r, m)$. -/
abbrev GrassmannModel (r m : ℕ) :
    ModelWithCorners ℝ (GrassmannModelSpace r m) (GrassmannModelSpace r m) :=
  𝓘(ℝ, GrassmannModelSpace r m)

theorem GrassmannModel_def (r m : ℕ) :
    GrassmannModel r m = 𝓘(ℝ, GrassmannModelSpace r m) :=
  rfl

/-- Continuous linear equivalence between $r \times q$ real matrices and
`EuclideanSpace ℝ (Fin (r * q))`. -/
@[expose] def matModelCLE (r q : ℕ) :
    Matrix (Fin r) (Fin q) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin (r * q)) :=
  let e : Matrix (Fin r) (Fin q) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (r * q)) :=
    { toFun := fun A ↦ WithLp.toLp 2 fun k ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      invFun := fun v ↦ Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
      left_inv := fun A ↦ by ext i j; simp
      right_inv := fun v ↦ by
        ext k
        exact congrArg v (finProdFinEquiv.apply_symm_apply k)
      map_add' := fun A B ↦ by ext k; simp
      map_smul' := fun c A ↦ by ext k; simp }
  e.toContinuousLinearEquiv

@[simp]
theorem matModelCLE_apply {r q : ℕ} (A : Matrix (Fin r) (Fin q) ℝ) (k : Fin (r * q)) :
    matModelCLE r q A k = A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
  rfl

@[simp]
theorem matModelCLE_symm_apply {r q : ℕ} (v : EuclideanSpace ℝ (Fin (r * q)))
    (i : Fin r) (j : Fin q) :
    (matModelCLE r q).symm v i j = v (finProdFinEquiv (i, j)) :=
  rfl

/-- Coordinate transport homeomorphism identifying `finiteGrassmannian ℝ r (r + (m - r))` with
`Grassmannian r m` when `r ≤ m`. -/
def ambHomeo {r m : ℕ} (hrm : r ≤ m) :
    TauCeti.finiteGrassmannian ℝ r (r + (m - r)) ≃ₜ Grassmannian r m :=
  TauCeti.finiteGrassmannian.mapHomeomorph
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.add_sub_cancel' hrm)).symm).toContinuousLinearEquiv

theorem ambHomeo_frameSpan {r m : ℕ} (hrm : r ≤ m)
    (f : TauCeti.finiteFullRankFrame ℝ r (r + (m - r))) :
    ambHomeo hrm (TauCeti.finiteGrassmannian.frameSpan f) =
      TauCeti.finiteGrassmannian.frameSpan
        (TauCeti.finiteFullRankFrame.map
          (LinearEquiv.funCongrLeft ℝ ℝ
            (finCongr (Nat.add_sub_cancel' hrm)).symm).toLinearMap
          (LinearEquiv.funCongrLeft ℝ ℝ
            (finCongr (Nat.add_sub_cancel' hrm)).symm).injective f) := by
  rw [ambHomeo, TauCeti.finiteGrassmannian.mapHomeomorph_apply,
    TauCeti.finiteGrassmannian.frameSpan_map]
  rfl

theorem ambHomeo_symm_frameSpan {r m : ℕ} (hrm : r ≤ m)
    (f : TauCeti.finiteFullRankFrame ℝ r m) :
    (ambHomeo hrm).symm (TauCeti.finiteGrassmannian.frameSpan f) =
      TauCeti.finiteGrassmannian.frameSpan
        (TauCeti.finiteFullRankFrame.map
          (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.add_sub_cancel' hrm))).toLinearMap
          (LinearEquiv.funCongrLeft ℝ ℝ
            (finCongr (Nat.add_sub_cancel' hrm))).injective f) := by
  rw [ambHomeo, TauCeti.finiteGrassmannian.mapHomeomorph_symm_apply,
    TauCeti.finiteGrassmannian.frameSpan_map]
  rfl

/-- Permuted graph coordinate chart on `Grassmannian r m` for `r ≤ m`. -/
def grassmannChart {r m : ℕ} (hrm : r ≤ m) (σ : Equiv.Perm (Fin (r + (m - r)))) :
    OpenPartialHomeomorph (Grassmannian r m) (GrassmannModelSpace r m) :=
  (ambHomeo hrm).symm.transOpenPartialHomeomorph
    ((TauCeti.finiteGrassmannian.permGraphChart σ).trans
      (matModelCLE r (m - r)).toHomeomorph.toOpenPartialHomeomorph)

theorem grassmannChart_source {r m : ℕ} (hrm : r ≤ m) (σ : Equiv.Perm (Fin (r + (m - r)))) :
    (grassmannChart hrm σ).source =
      ambHomeo hrm '' Set.range (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ) := by
  ext x
  simp only [grassmannChart, Homeomorph.transOpenPartialHomeomorph_source,
    OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    Set.preimage_univ, Set.inter_univ, TauCeti.finiteGrassmannian.permGraphChart_source,
    Set.mem_preimage, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨_, ⟨A, hA⟩, (ambHomeo hrm).apply_symm_apply x⟩
  · rintro ⟨_, ⟨A, rfl⟩, rfl⟩
    exact ⟨A, ((ambHomeo hrm).symm_apply_apply _).symm⟩

@[simp]
theorem grassmannChart_target {r m : ℕ} (hrm : r ≤ m) (σ : Equiv.Perm (Fin (r + (m - r)))) :
    (grassmannChart hrm σ).target = Set.univ := by
  simp [grassmannChart]

theorem grassmannChart_apply {r m : ℕ} (hrm : r ≤ m)
    (σ : Equiv.Perm (Fin (r + (m - r)))) (x : Grassmannian r m) :
    grassmannChart hrm σ x =
      matModelCLE r (m - r)
        (TauCeti.finiteGrassmannian.permGraphChart σ ((ambHomeo hrm).symm x)) := by
  simp [grassmannChart]

theorem grassmannChart_symm_apply {r m : ℕ} (hrm : r ≤ m)
    (σ : Equiv.Perm (Fin (r + (m - r)))) (v : GrassmannModelSpace r m) :
    (grassmannChart hrm σ).symm v =
      ambHomeo hrm (TauCeti.finiteGrassmannian.permGraph σ ((matModelCLE r (m - r)).symm v)) := by
  simp [grassmannChart]

private theorem exists_grassmannChart_mem {r m : ℕ} (hrm : r ≤ m) (x : Grassmannian r m) :
    ∃ σ : Equiv.Perm (Fin (r + (m - r))), x ∈ (grassmannChart hrm σ).source := by
  obtain ⟨σ, A, hA⟩ := TauCeti.finiteGrassmannian.exists_permGraph_eq ((ambHomeo hrm).symm x)
  refine ⟨σ, ?_⟩
  rw [grassmannChart_source]
  exact ⟨_, ⟨A, hA⟩, (ambHomeo hrm).apply_symm_apply x⟩

/-- Choice of permuted graph chart index covering `x : Grassmannian r m`. -/
noncomputable def chartPerm {r m : ℕ} (hrm : r ≤ m) (x : Grassmannian r m) :
    Equiv.Perm (Fin (r + (m - r))) :=
  Classical.choose (exists_grassmannChart_mem hrm x)

theorem mem_chartPerm_source {r m : ℕ} (hrm : r ≤ m) (x : Grassmannian r m) :
    x ∈ (grassmannChart hrm (chartPerm hrm x)).source :=
  Classical.choose_spec (exists_grassmannChart_mem hrm x)

/-- Full-rank frame associated with a permuted graph matrix `A`. -/
def permGraphFrame {r q : ℕ} (σ : Equiv.Perm (Fin (r + q))) (A : Matrix (Fin r) (Fin q) ℝ) :
    TauCeti.finiteFullRankFrame ℝ r (r + q) :=
  TauCeti.finiteFullRankFrame.map
    (TauCeti.finiteGrassmannian.permLinearEquiv ℝ σ).toLinearMap
    (TauCeti.finiteGrassmannian.permLinearEquiv ℝ σ).injective
    (TauCeti.finiteGrassmannian.graphFrame A)

@[simp]
theorem permGraphFrame_apply {r q : ℕ} (σ : Equiv.Perm (Fin (r + q)))
    (A : Matrix (Fin r) (Fin q) ℝ) (i : Fin r) (l : Fin (r + q)) :
    (permGraphFrame σ A).1 i l = (TauCeti.finiteGrassmannian.graphFrame A).1 i (σ.symm l) := by
  simp [permGraphFrame, TauCeti.finiteGrassmannian.permLinearEquiv_apply]

theorem frameSpan_permGraphFrame {r q : ℕ} (σ : Equiv.Perm (Fin (r + q)))
    (A : Matrix (Fin r) (Fin q) ℝ) :
    TauCeti.finiteGrassmannian.frameSpan (permGraphFrame σ A) =
      TauCeti.finiteGrassmannian.permGraph σ A := by
  rw [permGraphFrame, TauCeti.finiteGrassmannian.frameSpan_perm,
    TauCeti.finiteGrassmannian.frameSpan_graphFrame, TauCeti.finiteGrassmannian.permGraph_def]

theorem contDiff_permGraphFrame_entry {r q : ℕ} (σ : Equiv.Perm (Fin (r + q)))
    (i : Fin r) (l : Fin (r + q)) :
    ContDiff ℝ ∞ fun A : Matrix (Fin r) (Fin q) ℝ ↦ (permGraphFrame σ A).1 i l := by
  rw [show (fun A : Matrix (Fin r) (Fin q) ℝ ↦ (permGraphFrame σ A).1 i l) =
      fun A : Matrix (Fin r) (Fin q) ℝ ↦
        (TauCeti.finiteGrassmannian.graphFrame A).1 i (σ.symm l) from funext fun A ↦ by
    simp [permGraphFrame, TauCeti.finiteGrassmannian.permLinearEquiv_apply]]
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) (σ.symm l)
  · simp only [TauCeti.finiteGrassmannian.graphFrame_castAdd]
    exact contDiff_const
  · simp only [TauCeti.finiteGrassmannian.graphFrame_natAdd]
    exact (contDiff_apply ℝ _ k).comp (contDiff_apply ℝ _ i)

private def transBlockB {r q : ℕ} (τ σ : Equiv.Perm (Fin (r + q)))
    (A : Matrix (Fin r) (Fin q) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ (permGraphFrame σ A).1 i (τ (Fin.castAdd q j))

private def transBlockC {r q : ℕ} (τ σ : Equiv.Perm (Fin (r + q)))
    (A : Matrix (Fin r) (Fin q) ℝ) : Matrix (Fin r) (Fin q) ℝ :=
  Matrix.of fun i k ↦ (permGraphFrame σ A).1 i (τ (Fin.natAdd r k))

private theorem contDiff_transBlockB {r q : ℕ} (τ σ : Equiv.Perm (Fin (r + q))) :
    ContDiff ℝ ∞ (transBlockB τ σ) := by
  refine contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ ?_
  exact contDiff_permGraphFrame_entry σ i (τ (Fin.castAdd q j))

private theorem contDiff_transBlockC {r q : ℕ} (τ σ : Equiv.Perm (Fin (r + q))) :
    ContDiff ℝ ∞ (transBlockC τ σ) := by
  refine contDiff_pi' fun i ↦ contDiff_pi' fun k ↦ ?_
  exact contDiff_permGraphFrame_entry σ i (τ (Fin.natAdd r k))

private theorem contDiffAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : ℕ} {A : E → Matrix (Fin m) (Fin n) ℝ} {B : E → Matrix (Fin n) (Fin p) ℝ}
    {x₀ : E} (hA : ContDiffAt ℝ ∞ A x₀) (hB : ContDiffAt ℝ ∞ B x₀) :
    ContDiffAt ℝ ∞ (fun x ↦ A x * B x) x₀ := by
  refine contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ ↦
    ((contDiffAt_pi.1 ((contDiffAt_pi.1 hA) i) k).mul
      (contDiffAt_pi.1 ((contDiffAt_pi.1 hB) k) j))

private def matrixUnitCLE {r : ℕ} (u : (Matrix (Fin r) (Fin r) ℝ)ˣ) :
    EuclideanSpace ℝ (Fin r) ≃L[ℝ] EuclideanSpace ℝ (Fin r) where
  toLinearEquiv :=
    { toFun := fun v ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (u : Matrix (Fin r) (Fin r) ℝ) v
      invFun := fun v ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) ((u⁻¹ : (Matrix (Fin r) (Fin r) ℝ)ˣ) :
          Matrix (Fin r) (Fin r) ℝ) v
      left_inv := fun v ↦ by
        ext i
        simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec_mulVec]
      right_inv := fun v ↦ by
        ext i
        simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec_mulVec]
      map_add' := fun v w ↦ map_add _ v w
      map_smul' := fun c v ↦ map_smul _ c v }
  continuous_toFun := (Matrix.toEuclideanCLM (𝕜 := ℝ) (u : Matrix (Fin r) (Fin r) ℝ)).cont
  continuous_invFun :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) ((u⁻¹ : (Matrix (Fin r) (Fin r) ℝ)ˣ) :
      Matrix (Fin r) (Fin r) ℝ)).cont

/-- Smoothness of nonsingular matrix inversion on an open neighborhood of any invertible square
matrix. -/
theorem contDiffAt_matrix_inv_of_isUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {B : E → Matrix (Fin r) (Fin r) ℝ} (hB : ContDiff ℝ ∞ B)
    {x₀ : E} (hx₀ : IsUnit (B x₀)) :
    ContDiffAt ℝ ∞ (fun x ↦ (B x)⁻¹) x₀ := by
  let clmEquiv : Matrix (Fin r) (Fin r) ℝ ≃L[ℝ]
      (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    { toLinearEquiv :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin r)).toAlgEquiv.toLinearEquiv
      continuous_toFun := Matrix.continuous_toEuclideanCLM
      continuous_invFun := Matrix.continuous_toEuclideanCLM_symm }
  have hclm : ContDiff ℝ ∞ (fun x ↦ (clmEquiv (B x) :
      EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))) :=
    clmEquiv.contDiff.comp hB
  obtain ⟨u, hu⟩ := hx₀
  have hinv_at : ContDiffAt ℝ ∞
      (fun x ↦ clmEquiv.symm (ContinuousLinearMap.inverse (clmEquiv (B x)))) x₀ := by
    refine clmEquiv.symm.contDiff.contDiffAt.comp x₀ ?_
    refine ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse ⟨matrixUnitCLE u, ?_⟩ |>.comp x₀
      hclm.contDiffAt
    ext v i
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (u : Matrix (Fin r) (Fin r) ℝ) v).ofLp i =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (B x₀) v).ofLp i
    rw [hu]
  have hev : (fun x ↦ clmEquiv.symm (ContinuousLinearMap.inverse (clmEquiv (B x)))) =ᶠ[𝓝 x₀]
      fun x ↦ (B x)⁻¹ := by
    have hopen : IsOpen {M : Matrix (Fin r) (Fin r) ℝ | IsUnit M} := by
      simp_rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact isOpen_ne.preimage continuous_id.matrix_det
    have hx₀_mem : B x₀ ∈ {M : Matrix (Fin r) (Fin r) ℝ | IsUnit M} := ⟨u, hu⟩
    filter_upwards [(hB.continuous.continuousAt.preimage_mem_nhds (hopen.mem_nhds hx₀_mem))]
      with x hx
    obtain ⟨ux, hux⟩ := hx
    have hex_eq : (matrixUnitCLE ux : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) =
        clmEquiv (B x) := by
      ext v i
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) (ux : Matrix (Fin r) (Fin r) ℝ) v).ofLp i =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (B x) v).ofLp i
      rw [hux]
    have hBinv : (B x)⁻¹ = ((ux⁻¹ : (Matrix (Fin r) (Fin r) ℝ)ˣ) : Matrix (Fin r) (Fin r) ℝ) :=
      Matrix.inv_eq_right_inv (by rw [← hux]; exact Units.mul_inv ux)
    rw [← hex_eq, ContinuousLinearMap.inverse_equiv, hBinv]
    apply clmEquiv.symm_apply_eq.mpr
    ext v i
    rfl
  exact hinv_at.congr_of_eventuallyEq hev.symm

private theorem contDiffOn_grassmannChart_trans {r m : ℕ} (hrm : r ≤ m)
    (σ τ : Equiv.Perm (Fin (r + (m - r)))) :
    ContDiffOn ℝ ∞ (grassmannChart hrm τ ∘ (grassmannChart hrm σ).symm)
      ((grassmannChart hrm σ).symm ⁻¹' (grassmannChart hrm τ).source) := by
  intro v hv
  have hv_mem := hv
  simp only [Set.mem_preimage, grassmannChart_symm_apply, grassmannChart_source, Set.mem_image,
    (ambHomeo hrm).injective.eq_iff, exists_eq_right, ← frameSpan_permGraphFrame] at hv_mem
  set A₀ : Matrix (Fin r) (Fin (m - r)) ℝ := (matModelCLE r (m - r)).symm v
  have hunit₀ : IsUnit (transBlockB τ σ A₀) :=
    (TauCeti.finiteGrassmannian.frameSpan_mem_range_permGraph_iff τ
      (permGraphFrame σ A₀)).1 hv_mem
  have hinv_at : ContDiffAt ℝ ∞
      (fun w : GrassmannModelSpace r m ↦
        (transBlockB τ σ ((matModelCLE r (m - r)).symm w))⁻¹ *
          transBlockC τ σ ((matModelCLE r (m - r)).symm w)) v := by
    have hB : ContDiff ℝ ∞ fun w : GrassmannModelSpace r m ↦
        transBlockB τ σ ((matModelCLE r (m - r)).symm w) :=
      (contDiff_transBlockB τ σ).comp (matModelCLE r (m - r)).symm.contDiff
    have hC : ContDiff ℝ ∞ fun w : GrassmannModelSpace r m ↦
        transBlockC τ σ ((matModelCLE r (m - r)).symm w) :=
      (contDiff_transBlockC τ σ).comp (matModelCLE r (m - r)).symm.contDiff
    exact contDiffAt_matrix_mul (contDiffAt_matrix_inv_of_isUnit hB hunit₀) hC.contDiffAt
  have hcomp_at : ContDiffAt ℝ ∞
      (fun w : GrassmannModelSpace r m ↦
        matModelCLE r (m - r)
          ((transBlockB τ σ ((matModelCLE r (m - r)).symm w))⁻¹ *
            transBlockC τ σ ((matModelCLE r (m - r)).symm w))) v :=
    (matModelCLE r (m - r)).contDiff.contDiffAt.comp v hinv_at
  have hcont_symm : Continuous (grassmannChart hrm σ).symm := by
    rw [← continuousOn_univ, ← grassmannChart_target hrm σ]
    exact (grassmannChart hrm σ).continuousOn_symm
  have hopen : IsOpen ((grassmannChart hrm σ).symm ⁻¹' (grassmannChart hrm τ).source) :=
    (grassmannChart hrm τ).open_source.preimage hcont_symm
  refine (hcomp_at.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hopen.mem_nhds hv] with w hw
  simp only [Set.mem_preimage, grassmannChart_symm_apply, grassmannChart_source, Set.mem_image,
    (ambHomeo hrm).injective.eq_iff, exists_eq_right, ← frameSpan_permGraphFrame] at hw
  have huw : IsUnit (transBlockB τ σ ((matModelCLE r (m - r)).symm w)) :=
    (TauCeti.finiteGrassmannian.frameSpan_mem_range_permGraph_iff τ _).1 hw
  simp only [Function.comp_apply, grassmannChart_apply, grassmannChart_symm_apply,
    Homeomorph.symm_apply_apply, ← frameSpan_permGraphFrame]
  rw [TauCeti.finiteGrassmannian.permGraphChart_frameSpan τ _ huw]
  rfl

/-- Smooth manifold `ChartedSpace` structure on `Grassmannian r m`. -/
scoped instance instChartedSpaceGrassmannian (r m : ℕ) :
    ChartedSpace (GrassmannModelSpace r m) (Grassmannian r m) :=
  if hrm : r ≤ m then
    { atlas := Set.range (grassmannChart hrm)
      chartAt := fun x ↦ grassmannChart hrm (chartPerm hrm x)
      mem_chart_source := fun x ↦ mem_chartPerm_source hrm x
      chart_mem_atlas := fun x ↦ ⟨chartPerm hrm x, rfl⟩ }
  else
    let _ : IsEmpty (Grassmannian r m) := TauCeti.finiteGrassmannian.isEmpty_of_lt (not_le.1 hrm)
    { atlas := ∅
      chartAt := fun x ↦ isEmptyElim x
      mem_chart_source := fun x ↦ isEmptyElim x
      chart_mem_atlas := fun x ↦ isEmptyElim x }

theorem chartAt_grassmannian_eq {r m : ℕ} (hrm : r ≤ m) (x : Grassmannian r m) :
    chartAt (GrassmannModelSpace r m) x = grassmannChart hrm (chartPerm hrm x) :=
  congrArg (fun inst : ChartedSpace (GrassmannModelSpace r m) (Grassmannian r m) ↦
    inst.chartAt x) (dite_eq_left hrm)

/-- Smooth $C^\infty$ manifold structure on `Grassmannian r m`. -/
scoped instance instIsManifoldGrassmannian (r m : ℕ) :
    IsManifold (GrassmannModel r m) ∞ (Grassmannian r m) := by
  by_cases hrm : r ≤ m
  · have hatlas : (atlas (GrassmannModelSpace r m) (Grassmannian r m)) =
        Set.range (grassmannChart hrm) :=
      congrArg (fun inst : ChartedSpace (GrassmannModelSpace r m) (Grassmannian r m) ↦
        inst.atlas) (dite_eq_left hrm)
    refine isManifold_of_contDiffOn (GrassmannModel r m) ∞ (Grassmannian r m) fun e₁ e₂ he₁ he₂ ↦ ?_
    rw [hatlas] at he₁ he₂
    obtain ⟨σ, rfl⟩ := he₁
    obtain ⟨τ, rfl⟩ := he₂
    simpa only [GrassmannModel, OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, grassmannChart_target, Set.univ_inter,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
      Set.preimage_id, Set.inter_univ, Function.comp_id, Function.id_comp] using
      contDiffOn_grassmannChart_trans hrm σ τ
  · have : IsEmpty (Grassmannian r m) := TauCeti.finiteGrassmannian.isEmpty_of_lt (not_le.1 hrm)
    refine isManifold_of_contDiffOn (GrassmannModel r m) ∞ (Grassmannian r m) fun e₁ _ he₁ _ ↦ ?_
    have hatlas : (atlas (GrassmannModelSpace r m) (Grassmannian r m)) = ∅ :=
      congrArg (fun inst : ChartedSpace (GrassmannModelSpace r m) (Grassmannian r m) ↦
        inst.atlas) (dite_eq_right hrm)
    rw [hatlas] at he₁
    exact False.elim he₁

end Papers.arxiv_2606_16463
