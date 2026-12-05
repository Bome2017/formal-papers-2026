module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2607_23192.DifferentialArrays
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.Riemannian.IsometricEmbedding
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Riemannian `L²` Inner Product on Differential Arrays and Sphere Witness

This module formalizes the Riemannian `L²` inner product on `k`-differential arrays and a
concrete non-degenerate instantiation on the round unit 2-sphere `S² ⊂ ℝ³` from Section 2 and
Section 5.1 of Alvaro Almeida Gomez and Jorge Duque Franco, *Data-Driven Diffusion Processes on
Differential Forms via the Projected Ambient Connection Laplacian* (`arXiv:2607.23192`).

## Main declarations

* `Papers.«arxiv-2607.23192».DifferentialArray.diffArrayL2Inner`,
  `Papers.«arxiv-2607.23192».DifferentialArray.diffArrayL2Bilin`,
  `Papers.«arxiv-2607.23192».DifferentialArray.diffArrayL2Inner_self_eq_zero_iff`:
  Riemannian `L²` inner product on `DiffArray` and its definiteness on compact Hausdorff manifolds.
* `Papers.«arxiv-2607.23192».DifferentialArray.sphereDiagVec`,
  `Papers.«arxiv-2607.23192».DifferentialArray.vecToOneArray`,
  `Papers.«arxiv-2607.23192».DifferentialArray.sphereHeightDiffForm`,
  `Papers.«arxiv-2607.23192».DifferentialArray.sphereInitialDiffArray`,
  `Papers.«arxiv-2607.23192».DifferentialArray.musicalSharpEquiv_sphereHeightDiffForm`,
  `Papers.«arxiv-2607.23192».DifferentialArray.diffArrayL2Inner_sphereInitialDiffArray_pos`:
  concrete intended-domain instantiation on `S² ⊂ ℝ³` matching
  `v_1^0(p) = (1, 1, 1) - ⟪(1, 1, 1), p⟫ p`.

## Source correspondence

* `L²` inner product on `k`-differential arrays (`main.tex` lines 486–497):
  `diffArrayL2Inner`, `diffArrayL2Bilin`, `diffArrayL2Inner_comm`,
  `diffArrayL2Inner_self_nonneg`, `diffArrayL2Inner_self_eq_zero_iff`.
* Unit 2-sphere witness `eq:v1` (`main.tex` lines 1407–1414, 1447–1459):
  `sphereHeightDiffForm`, `sphereInitialDiffArray`,
  `musicalSharpEquiv_sphereHeightDiffForm`, `diffArrayL2Inner_sphereInitialDiffArray_pos`.
-/

@[expose] public section

noncomputable section

open Bundle Function Matrix MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

namespace Papers.arxiv_2607_23192.DifferentialArray

/-! ### 1. Riemannian `L²` inner product on `k`-differential arrays -/

section L2Inner

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Riemannian `L²` inner product of `k`-differential arrays** (`main.tex` lines 486–497):
`⟪W₁, W₂⟫_{L²} = ∫_M ⟪W₁(x), W₂(x)⟫_F dVol(x)`. -/
def diffArrayL2Inner {n : ℕ} (ι : M → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (W₁ W₂ : DiffArray I ι k) : ℝ :=
  ∫ x, ⟪W₁.1 x, W₂.1 x⟫ ∂TauCeti.riemannianVolume I M

/-- Definitional formula for `diffArrayL2Inner`. -/
theorem diffArrayL2Inner_def {n : ℕ} (ι : M → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (W₁ W₂ : DiffArray I ι k) :
    diffArrayL2Inner I ι k W₁ W₂ =
      ∫ x, ⟪W₁.1 x, W₂.1 x⟫ ∂TauCeti.riemannianVolume I M := by
  rfl

/-- Symmetry of the `L²` inner product on `k`-differential arrays. -/
theorem diffArrayL2Inner_comm {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (W₁ W₂ : DiffArray I ι k) :
    diffArrayL2Inner I ι k W₁ W₂ = diffArrayL2Inner I ι k W₂ W₁ := by
  simp_rw [diffArrayL2Inner_def, real_inner_comm]

/-- Nonnegativity of `⟪W, W⟫_{L²}` for every `k`-differential array `W`. -/
theorem diffArrayL2Inner_self_nonneg {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (W : DiffArray I ι k) :
    0 ≤ diffArrayL2Inner I ι k W W :=
  integral_nonneg fun x ↦ real_inner_self_nonneg (x := W.1 x)

@[simp]
theorem diffArrayL2Inner_zero_left {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (W : DiffArray I ι k) :
    diffArrayL2Inner I ι k 0 W = 0 := by
  simp [diffArrayL2Inner_def]

@[simp]
theorem diffArrayL2Inner_zero_right {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (W : DiffArray I ι k) :
    diffArrayL2Inner I ι k W 0 = 0 := by
  simp [diffArrayL2Inner_def]

theorem diffArrayL2Inner_smul_left {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (c : ℝ) (W₁ W₂ : DiffArray I ι k) :
    diffArrayL2Inner I ι k (c • W₁) W₂ = c * diffArrayL2Inner I ι k W₁ W₂ := by
  simp_rw [diffArrayL2Inner_def, SetLike.val_smul, Pi.smul_apply, real_inner_smul_left,
    integral_const_mul]

theorem diffArrayL2Inner_smul_right {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (c : ℝ) (W₁ W₂ : DiffArray I ι k) :
    diffArrayL2Inner I ι k W₁ (c • W₂) = c * diffArrayL2Inner I ι k W₁ W₂ := by
  simp_rw [diffArrayL2Inner_def, SetLike.val_smul, Pi.smul_apply, real_inner_smul_right,
    integral_const_mul]

section Compact

variable [CompactSpace M]

/-- On a compact Riemannian manifold, the pointwise Frobenius pairing `x ↦ ⟪W₁(x), W₂(x)⟫_F` of two
smooth `k`-differential arrays is integrable against `TauCeti.riemannianVolume I M`. -/
theorem integrable_inner_diffArray {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (W₁ W₂ : DiffArray I ι k) :
    Integrable (fun x ↦ ⟪W₁.1 x, W₂.1 x⟫) (TauCeti.riemannianVolume I M) :=
  (W₁.continuous.inner W₂.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem diffArrayL2Inner_add_left {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (W₁ W₂ W₃ : DiffArray I ι k) :
    diffArrayL2Inner I ι k (W₁ + W₂) W₃ =
      diffArrayL2Inner I ι k W₁ W₃ + diffArrayL2Inner I ι k W₂ W₃ := by
  simp_rw [diffArrayL2Inner_def, Submodule.coe_add, Pi.add_apply, inner_add_left]
  exact integral_add (integrable_inner_diffArray W₁ W₃) (integrable_inner_diffArray W₂ W₃)

theorem diffArrayL2Inner_add_right {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (W₁ W₂ W₃ : DiffArray I ι k) :
    diffArrayL2Inner I ι k W₁ (W₂ + W₃) =
      diffArrayL2Inner I ι k W₁ W₂ + diffArrayL2Inner I ι k W₁ W₃ := by
  rw [diffArrayL2Inner_comm, diffArrayL2Inner_add_left, diffArrayL2Inner_comm W₂,
    diffArrayL2Inner_comm W₃]

variable (I) in
/-- Bundled bilinear form of the `L²` inner product on `DiffArray I ι k` for a compact manifold. -/
def diffArrayL2Bilin {n : ℕ} (ι : M → EuclideanSpace ℝ (Fin n))
    (k : ℕ) : LinearMap.BilinForm ℝ (DiffArray I ι k) :=
  LinearMap.mk₂ ℝ (diffArrayL2Inner I ι k)
    diffArrayL2Inner_add_left diffArrayL2Inner_smul_left
    diffArrayL2Inner_add_right diffArrayL2Inner_smul_right

@[simp]
theorem diffArrayL2Bilin_apply {n k : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (W₁ W₂ : DiffArray I ι k) :
    diffArrayL2Bilin I ι k W₁ W₂ = diffArrayL2Inner I ι k W₁ W₂ := by
  rfl

/-- **Definiteness of the `L²` inner product on a compact Riemannian manifold**:
`⟪W, W⟫_{L²} = 0 ↔ W = 0`. -/
@[simp, grind =]
theorem diffArrayL2Inner_self_eq_zero_iff {n k : ℕ}
    {ι : M → EuclideanSpace ℝ (Fin n)} (W : DiffArray I ι k) :
    diffArrayL2Inner I ι k W W = 0 ↔ W = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [diffArrayL2Inner_def, integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ real_inner_self_nonneg)
    (integrable_inner_diffArray W W)] at h
  have hcont : Continuous (fun x : M ↦ ⟪W.1 x, W.1 x⟫) := W.continuous.inner W.continuous
  have hall : ∀ x : M, ⟪W.1 x, W.1 x⟫ = 0 := by
    by_contra! hne
    obtain ⟨x₀, hx₀⟩ := hne
    let U : Set M := {x | ⟪W.1 x, W.1 x⟫ ≠ 0}
    have hU_open : IsOpen U := isOpen_ne_fun hcont continuous_const
    have hU_pos : 0 < TauCeti.riemannianVolume I M U :=
      hU_open.measure_pos (TauCeti.riemannianVolume I M) ⟨x₀, hx₀⟩
    have hU_zero : TauCeti.riemannianVolume I M U = 0 := by
      rwa [Filter.EventuallyEq, ae_iff] at h
    exact hU_pos.ne' hU_zero
  apply DiffArray.ext
  intro x
  exact inner_self_eq_zero.mp (hall x)

end Compact

end L2Inner

/-! ### 2. Intended-domain witness on the round unit 2-sphere `S² ⊂ ℝ³` -/

section SphereWitness

/-- The diagonal ambient vector `(1, 1, 1) ∈ ℝ³` used in Section 5.1 (`eq:v1`, `main.tex`
lines 1447–1458). -/
def sphereDiagVec : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun _ : Fin 3 ↦ (1 : ℝ)

@[simp]
theorem sphereDiagVec_apply (j : Fin 3) : sphereDiagVec j = 1 := by
  rfl

/-- Canonical `C^∞` isometric immersion of the round unit 2-sphere `S² ⊂ ℝ³`. -/
theorem isIsometricImmersion_sphereTwo :
    TauCeti.IsIsometricImmersion (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) :=
  ((TauCeti.isIsometricEmbedding_coe_sphere_euclideanSpace 2).of_le
    (by decide)).isIsometricImmersion

/-- Identification of `EuclideanSpace ℝ (Fin 3)` with `KArray 3 1`, sending a vector `u ∈ ℝ³` to
the `1`-array `(i₁) ↦ u(i₁)`. -/
def vecToOneArray (u : EuclideanSpace ℝ (Fin 3)) : KArray 3 1 :=
  WithLp.toLp 2 fun I : Fin 1 → Fin 3 ↦ u (I 0)

@[simp]
theorem vecToOneArray_apply (u : EuclideanSpace ℝ (Fin 3)) (I : Fin 1 → Fin 3) :
    vecToOneArray u I = u (I 0) := by
  rfl

theorem vecToOneArray_eq_vecTensorProd (u : EuclideanSpace ℝ (Fin 3)) :
    vecToOneArray u = vecTensorProd ![u] := by
  ext I
  simp [vecTensorProd_apply]

@[simp]
theorem inner_vecToOneArray (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪vecToOneArray u, vecToOneArray v⟫ = ⟪u, v⟫ := by
  rw [vecToOneArray_eq_vecTensorProd, vecToOneArray_eq_vecTensorProd, inner_vecTensorProd]
  simp

/-- The differential `dh` on `S² ⊂ ℝ³` of the ambient height function `h(p) = ⟪(1, 1, 1), p⟫`,
realized as a smooth differential `1`-form `TauCeti.SmoothForm (𝓡 2) S² ℝ 1`. -/
def sphereHeightDiffForm :
    TauCeti.SmoothForm (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 1 :=
  (TauCeti.SmoothForm.degreeOneEquiv (I := 𝓡 2) (F := ℝ)).symm
    ⟨fun p ↦ (innerSL ℝ sphereDiagVec).comp
        (mvfderiv (𝓡 2)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) p),
      by
        have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((∞ : WithTop ℕ∞) + 1)
            ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) :=
          (TauCeti.isIsometricEmbedding_coe_sphere_euclideanSpace 2).contMDiff.of_le (by decide)
        have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ((∞ : WithTop ℕ∞) + 1)
            (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              ⟪sphereDiagVec, (p : EuclideanSpace ℝ (Fin 3))⟫) :=
          (innerSL ℝ sphereDiagVec).contDiff.contMDiff.comp hcoe
        have hd := hf.contMDiff_totalSpaceMk_mvfderiv (n := ∞)
        intro p
        refine (hd p).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
        refine congrArg (TotalSpace.mk' _ q) ?_
        ext v
        have hcomp : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            ⟪sphereDiagVec, (q : EuclideanSpace ℝ (Fin 3))⟫) =
            (innerSL ℝ sphereDiagVec) ∘
              ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) :=
          rfl
        rw [mvfderiv_apply_eq_mfderiv_apply, hcomp,
          mfderiv_comp q (innerSL ℝ sphereDiagVec).mdifferentiableAt
            (isIsometricImmersion_sphereTwo.mdifferentiableAt (by simp) q),
          ContinuousLinearMap.mfderiv_eq]
        rfl⟩

@[simp]
theorem sphereHeightDiffForm_apply
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : Fin 1 → TangentSpace (𝓡 2) p) :
    sphereHeightDiffForm.1 p v =
      ⟪sphereDiagVec,
        mvfderiv (𝓡 2)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          p (v 0)⟫ := by
  rw [sphereHeightDiffForm, TauCeti.SmoothForm.degreeOneEquiv_symm_apply_apply]
  rfl

/-- The initial tangent vector field `v_1^0(p) = (1, 1, 1) - ⟪(1, 1, 1), p⟫ p` on `S² ⊂ ℝ³` from
Equation `eq:v1` (`main.tex` lines 1448–1458), realized as a genuine `1`-differential array
`DiffArray (𝓡 2) (↑) 1`. -/
def sphereInitialDiffArray :
    DiffArray (𝓡 2)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨fun p ↦ vecToOneArray (sphereDiagVec - ⟪sphereDiagVec, (p : EuclideanSpace ℝ (Fin 3))⟫ • p.1),
    by
      have hp : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) :=
        isIsometricImmersion_sphereTwo.contMDiff
      have hinner : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            ⟪sphereDiagVec, (p : EuclideanSpace ℝ (Fin 3))⟫) :=
        (innerSL ℝ sphereDiagVec).contDiff.contMDiff.comp hp
      have hsmul : ContDiff ℝ ∞
          (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ q.1 • q.2) :=
        isBoundedBilinearMap_smul.contDiff
      have hprod : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            ⟪sphereDiagVec, (p : EuclideanSpace ℝ (Fin 3))⟫ • p.1) :=
        hsmul.comp_contMDiff (hinner.prodMk_space hp)
      have hvec : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            sphereDiagVec - ⟪sphereDiagVec, (p : EuclideanSpace ℝ (Fin 3))⟫ • p.1) :=
        contMDiff_const.sub hprod
      refine ⟨?_, fun p ↦ ?_⟩
      · have hconst : ContMDiff (𝓡 2) 𝓘(ℝ, KArray 3 1) ∞
            (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              vecTensorProd fun _ : Fin 1 ↦
                sphereDiagVec - ⟪sphereDiagVec, (p : EuclideanSpace ℝ (Fin 3))⟫ • p.1) :=
          contMDiff_vecTensorProd fun _ ↦ hvec
        intro p
        refine (hconst p).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
        dsimp only
        rw [vecToOneArray_eq_vecTensorProd]
        congr 1
        funext r
        fin_cases r
        rfl
      · dsimp only
        let w : EuclideanSpace ℝ (Fin 3) :=
          sphereDiagVec - ⟪sphereDiagVec, (p : EuclideanSpace ℝ (Fin 3))⟫ • p.1
        have hw_orth : w ∈ (ℝ ∙ (p : EuclideanSpace ℝ (Fin 3)))ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
          have hp_norm : ⟪(p : EuclideanSpace ℝ (Fin 3)), (p : EuclideanSpace ℝ (Fin 3))⟫ = 1 := by
            rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
          rw [inner_sub_left, real_inner_smul_left, hp_norm, mul_one, sub_self]
        have hw_tang :
            w ∈ tangentSubspace (𝓡 2)
              ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
                EuclideanSpace ℝ (Fin 3)) p := by
          let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
            TauCeti.finrank_euclideanSpace_fin_succ_fact 2
          let u := (TauCeti.sphereTangentEquiv (n := 2) p).symm ⟨w, hw_orth⟩
          refine ⟨u, ?_⟩
          have hu := TauCeti.coe_sphereTangentEquiv_apply p u
          simp [u] at hu
          exact hu.symm
        rw [diffArrayFiber_def, mem_alternatingArraySubspace_iff, vecToOneArray_eq_vecTensorProd]
        refine ⟨vecTensorProd_mem_tensorPowerSubspace (fun r ↦ by fin_cases r; exact hw_tang), ?_⟩
        intro σ I
        have hσ : σ = 1 := Subsingleton.elim _ _
        subst hσ
        simp⟩

/-- **Concrete musical isomorphism witness on `S² ⊂ ℝ³`**: the musical isomorphism `♯` sends the
height differential `1`-form `dh` (`sphereHeightDiffForm`) to
`v_1^0(p) = (1, 1, 1) - ⟪(1, 1, 1), p⟫ p` (`sphereInitialDiffArray`). -/
theorem musicalSharpEquiv_sphereHeightDiffForm :
    musicalSharpEquiv isIsometricImmersion_sphereTwo 1 sphereHeightDiffForm =
      sphereInitialDiffArray := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  apply (musicalSharpEquiv isIsometricImmersion_sphereTwo 1).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext p v
  rw [musicalSharpEquiv_symm_apply, sphereHeightDiffForm_apply]
  let dv : EuclideanSpace ℝ (Fin 3) :=
    mvfderiv (𝓡 2)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      p (v 0)
  have hdv : mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      p (v 0) = dv := by
    dsimp only [dv]
    exact (mvfderiv_apply_eq_mfderiv_apply
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      p (v 0)).symm
  have hv_eq : vecTensorProd (fun r : Fin 1 ↦
      (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        p (v r) : EuclideanSpace ℝ (Fin 3))) = vecToOneArray dv := by
    rw [vecToOneArray_eq_vecTensorProd]
    congr 1
    funext r
    fin_cases r
    exact hdv
  rw [hv_eq]
  dsimp only [sphereInitialDiffArray]
  rw [inner_vecToOneArray, inner_sub_left, real_inner_smul_left]
  have horth : ⟪(p : EuclideanSpace ℝ (Fin 3)), dv⟫ = 0 :=
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p (v 0)
  rw [horth, mul_zero, sub_zero]

/-- Non-degeneracy check on `S² ⊂ ℝ³`: the `1`-differential array `sphereInitialDiffArray` is
non-zero (for instance at `(1, 0, 0) ∈ S²`) and has strictly positive Riemannian `L²` inner
product `diffArrayL2Inner > 0`. -/
theorem diffArrayL2Inner_sphereInitialDiffArray_pos :
    0 < diffArrayL2Inner (𝓡 2)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) 1
      sphereInitialDiffArray sphereInitialDiffArray := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hne : sphereInitialDiffArray ≠ 0 := by
    intro h0
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      simp [e₀]
    have hval := congrArg (fun W : DiffArray (𝓡 2)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) 1 ↦
      W.1 ⟨e₀, he₀⟩ (fun _ ↦ 1)) h0
    dsimp only [sphereInitialDiffArray, vecToOneArray_apply] at hval
    have hzero : (0 : DiffArray (𝓡 2)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) 1).1
        ⟨e₀, he₀⟩ (fun _ ↦ 1) = 0 := rfl
    rw [hzero] at hval
    have hinner_e₀ : ⟪sphereDiagVec, e₀⟫ = 1 := by
      rw [real_inner_comm, EuclideanSpace.inner_single_left]
      simp
    rw [hinner_e₀, one_smul] at hval
    simp [sphereDiagVec, e₀] at hval
  exact lt_of_le_of_ne (diffArrayL2Inner_self_nonneg sphereInitialDiffArray)
    (Ne.symm ((diffArrayL2Inner_self_eq_zero_iff sphereInitialDiffArray).not.mpr hne))

end SphereWitness

end Papers.arxiv_2607_23192.DifferentialArray

end
