module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bagherian, "Axiomatic Foundation of
   Quantum-Inspired Distance Metrics", arXiv:2603.00406 (v1), https://arxiv.org/abs/2603.00406.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.ProjectiveSpace
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2603_00406.Characterization
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Unitary Riemannian Rigidity, Fubini–Study Uniqueness, and Bures Radial Reparameterization

Formalization of Maryam Bagherian's "Axiomatic Foundation of Quantum-Inspired Distance Metrics"
(`arXiv:2603.00406v1`, Subsection 4.1: smooth Riemannian metrics, unitary Riemannian rigidity,
combined Fubini–Study uniqueness, and the pure-state Bures radial reparameterization) under
standard Lean axioms:

1. **Smooth Riemannian metrics and unitary Riemannian rigidity**: vector-field smoothness of
   `Bundle.ContMDiffRiemannianMetric` (`contMDiff_inner_vectorFields`), the `U(n + 1)`-equivariant
   biholomorphism `cpnToProjDiffeomorph` between `TauCeti.ComplexProjectiveSpace n` and
   `ℙ ℂ (Fin (n + 1) → ℂ)`, unitarily invariant Riemannian metrics
   (`IsUnitaryInvariantProjRiemannianMetric`, `IsUnitaryInvariantRiemannianMetric`), and
   proportionality to the Fubini–Study Riemannian metric via `U(n)` isotropy irreducibility
   (`riemannian_rigidity_proj`, `riemannian_rigidity`).
2. **Uniqueness of the Fubini–Study metric**: Riemannian characterizations and the combined
   metric-and-Riemannian uniqueness characterization up to a positive scalar multiple
   (`fubiniStudy_uniqueness_proj_riemannian_iff`, `fubiniStudy_uniqueness_riemannian_iff`,
   `fubiniStudy_uniqueness`).
3. **Pure-state Bures distance as a radial reparameterization**: radial profile
   `buresRadialProfile θ = 2 sin(θ / 2)`, metric carrier `WithBuresPure`, topological equivalence
   (`isOpen_iff_buresDistPure`, `withBuresPureHomeomorph`), exact equality of variational curve
   lengths (`eVariationOn_withBuresPure_eq_withFubiniStudy`), existence of minimizing two-level
   geodesic curves (`exists_minimizing_twoLevelGeodesic_curve`), and coincidence of minimizing
   geodesics (`isMinimizingBuresCurve_iff_isMinimizingFSCurve`).

## Main declarations

- `Papers.arxiv-2603.00406.contMDiff_inner_vectorFields`,
  `Papers.arxiv-2603.00406.IsUnitaryInvariantProjRiemannianMetric`,
  `Papers.arxiv-2603.00406.cpnToProjDiffeomorph`,
  `Papers.arxiv-2603.00406.fubiniStudyRiemannianMetric`,
  `Papers.arxiv-2603.00406.IsUnitaryInvariantRiemannianMetric`,
  `Papers.arxiv-2603.00406.riemannian_rigidity_proj`,
  `Papers.arxiv-2603.00406.riemannian_rigidity`.
- `Papers.arxiv-2603.00406.fubiniStudy_uniqueness_proj_riemannian_iff`,
  `Papers.arxiv-2603.00406.fubiniStudy_uniqueness_riemannian_iff`,
  `Papers.arxiv-2603.00406.fubiniStudy_uniqueness`.
- `Papers.arxiv-2603.00406.buresRadialProfile`,
  `Papers.arxiv-2603.00406.strictMonoOn_buresRadialProfile`,
  `Papers.arxiv-2603.00406.buresDistPure_eq_buresRadialProfile`,
  `Papers.arxiv-2603.00406.WithBuresPure`,
  `Papers.arxiv-2603.00406.isOpen_iff_buresDistPure`,
  `Papers.arxiv-2603.00406.withBuresPureHomeomorph`,
  `Papers.arxiv-2603.00406.eVariationOn_withBuresPure_eq_withFubiniStudy`,
  `Papers.arxiv-2603.00406.exists_minimizing_twoLevelGeodesic_curve`,
  `Papers.arxiv-2603.00406.IsMinimizingBuresCurve`,
  `Papers.arxiv-2603.00406.IsMinimizingFSCurve`,
  `Papers.arxiv-2603.00406.isMinimizingBuresCurve_iff_isMinimizingFSCurve`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00406v1`), Subsection 4.1
(`\label{subsec:char}`, lines 1305–1409):

- `\label{def:rm}` and `\label{thm:riemannian_rigidity}` (lines 1305–1342):
  `contMDiff_inner_vectorFields`, `IsUnitaryInvariantProjRiemannianMetric`,
  `isUnitaryInvariantProjRiemannianMetric_fubiniStudyMetric`, `cpnToProjDiffeomorph`,
  `fubiniStudyRiemannianMetric`, `IsUnitaryInvariantRiemannianMetric`,
  `isUnitaryInvariantRiemannianMetric_fubiniStudy`, `riemannian_rigidity_proj`,
  `riemannian_rigidity_proj_exists`, `riemannian_rigidity`, `riemannian_rigidity_exists`.
- `\label{cor:fs_uniqueness}` (lines 1343–1356):
  `fubiniStudy_uniqueness_proj_riemannian_iff`, `fubiniStudy_uniqueness_riemannian_iff`,
  `fubiniStudy_uniqueness`.
- Corollary `Bures as a Radial Reparameterization` (lines 1366–1409): `buresRadialProfile`,
  `strictMonoOn_buresRadialProfile`, `buresDistPure_eq_buresRadialProfile`, `WithBuresPure`,
  `isOpen_iff_buresDistPure`, `withBuresPureHomeomorph`,
  `eVariationOn_withBuresPure_eq_withFubiniStudy`, `exists_minimizing_twoLevelGeodesic_curve`,
  `IsMinimizingBuresCurve`, `IsMinimizingFSCurve`,
  `isMinimizingBuresCurve_iff_isMinimizingFSCurve`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Matrix Metric Projectivization Set Topology
open scoped ContDiff InnerProductSpace
open scoped LinearAlgebra.Projectivization Manifold TauCeti.ComplexManifold

namespace Papers.arxiv_2603_00406

/-! ### 1. Smooth Riemannian Metrics and Riemannian Rigidity -/

section RiemannianRigidity

/-- Vector-field smoothness property of a smooth Riemannian metric `g`: for any two smooth tangent
vector fields `X` and `Y` on a `C^∞` manifold `M`, the function `p ↦ g.inner p (X p) (Y p)` is
smooth. -/
theorem contMDiff_inner_vectorFields
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (X Y : ContMDiffSection I E ∞ (fun x : M ↦ TangentSpace I x)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun p : M ↦ g.inner p (X p) (Y p)) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
    X.contMDiff Y.contMDiff

private lemma inner_mfderiv_congr {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    (B : ∀ y : M₂, TangentSpace I₂ y →L[ℝ] TangentSpace I₂ y →L[ℝ] ℝ)
    {f₁ f₂ : M₁ → M₂} (h : f₁ = f₂) (x : M₁) (u v : TangentSpace I₁ x) :
    B (f₁ x) (mfderiv I₁ I₂ f₁ x u) (mfderiv I₁ I₂ f₁ x v) =
      B (f₂ x) (mfderiv I₁ I₂ f₂ x u) (mfderiv I₁ I₂ f₂ x v) := by
  subst h; rfl

private lemma fubiniStudyMetric_inner_eq_eval₂_J {n : ℕ} (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    (TauCeti.fubiniStudyMetric n).inner x u v =
      (TauCeti.fubiniStudyKahlerForm n).eval₂ x u
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
          (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) x v) := by
  rw [TauCeti.fubiniStudyMetric_def]
  exact (TauCeti.isKahler_fubiniStudyKahlerForm n).toContMDiffRiemannianMetric_inner x u v

private lemma fubiniStudyMetric_inner_eq_inner {n : ℕ} (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    (TauCeti.fubiniStudyMetric n).inner x u v = inner ℝ u v := by
  rw [fubiniStudyMetric_inner_eq_eval₂_J, ← TauCeti.fubiniStudy_inner_eq_eval₂_J]

/-- Unitary invariance of a smooth Riemannian metric `g` on `ℙ ℂ (Fin (n + 1) → ℂ)` under the
action `TauCeti.unitaryBiholomorph n` of `U(n + 1)`. -/
def IsUnitaryInvariantProjRiemannianMetric {n : ℕ}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) x)) : Prop :=
  ∀ (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
    g.inner (TauCeti.unitaryBiholomorph n U x)
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (TauCeti.unitaryBiholomorph n U) x u)
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (TauCeti.unitaryBiholomorph n U) x v) =
    g.inner x u v

/-- Definitional characterization of `IsUnitaryInvariantProjRiemannianMetric`. -/
theorem isUnitaryInvariantProjRiemannianMetric_def {n : ℕ}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) x)) :
    IsUnitaryInvariantProjRiemannianMetric g ↔
      ∀ (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (x : ℙ ℂ (Fin (n + 1) → ℂ))
        (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
        g.inner (TauCeti.unitaryBiholomorph n U x)
          (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (TauCeti.unitaryBiholomorph n U) x u)
          (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (TauCeti.unitaryBiholomorph n U) x v) =
        g.inner x u v := by
  unfold IsUnitaryInvariantProjRiemannianMetric; exact Iff.rfl

/-- The Fubini–Study Riemannian metric `TauCeti.fubiniStudyMetric n` on `ℙ ℂ (Fin (n + 1) → ℂ)` is
unitarily invariant. -/
theorem isUnitaryInvariantProjRiemannianMetric_fubiniStudyMetric (n : ℕ) :
    IsUnitaryInvariantProjRiemannianMetric (TauCeti.fubiniStudyMetric n) := by
  intro U x u v
  rw [fubiniStudyMetric_inner_eq_inner, fubiniStudyMetric_inner_eq_inner]
  exact TauCeti.unitaryAction_isRiemannianIsometry U x u v

/-- Canonical `U(n + 1)`-equivariant biholomorphism between `TauCeti.ComplexProjectiveSpace n` and
`ℙ ℂ (Fin (n + 1) → ℂ)`. -/
def cpnToProjDiffeomorph (n : ℕ) :
    TauCeti.ComplexProjectiveSpace n ≃ₘ^∞⟮𝓘(ℂ, Fin n → ℂ), 𝓘(ℂ, Fin n → ℂ)⟯
      ℙ ℂ (Fin (n + 1) → ℂ) where
  toEquiv := (TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph n).toEquiv
  contMDiff_toFun p := by
    obtain ⟨k, hk⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen p
    have hcomp : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞
        ((Projectivization.affineChart (K := ℂ) k).symm ∘
          TauCeti.ComplexProjectiveSpace.affineChart k)
        (TauCeti.ComplexProjectiveSpace.affineOpen k) :=
      (Projectivization.contMDiff_affineChart_symm (𝕜 := ℂ) k ∞).comp_contMDiffOn
        (TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart k ∞)
    refine (hcomp.congr fun q hq ↦ ?_).contMDiffAt
      ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen k).mem_nhds hk)
    have hq_src : q ∈ (TauCeti.ComplexProjectiveSpace.affineChart k).source := by
      rwa [TauCeti.ComplexProjectiveSpace.affineChart_source]
    conv_lhs => rw [← (TauCeti.ComplexProjectiveSpace.affineChart k).left_inv hq_src,
      TauCeti.ComplexProjectiveSpace.affineChart_symm_apply]
    exact TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph_affineParam k _
  contMDiff_invFun x := by
    obtain ⟨k, hk⟩ := Projectivization.exists_mem_affineOpen x
    have hcomp : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞
        ((TauCeti.ComplexProjectiveSpace.affineChart k).symm ∘
          Projectivization.affineChart (K := ℂ) k)
        (Projectivization.affineOpen (K := ℂ) k) :=
      (TauCeti.ComplexProjectiveSpace.contMDiff_affineChart_symm k ∞).comp_contMDiffOn
        (Projectivization.contMDiffOn_affineChart (𝕜 := ℂ) k ∞)
    refine (hcomp.congr fun y hy ↦ ?_).contMDiffAt
      ((Projectivization.isOpen_affineOpen k).mem_nhds hk)
    have hy_src : y ∈ (Projectivization.affineChart (K := ℂ) k).source := by
      rwa [Projectivization.affineChart_source]
    change (TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph n).symm y =
      (TauCeti.ComplexProjectiveSpace.affineChart k).symm (Projectivization.affineChart k y)
    conv_lhs => rw [← (Projectivization.affineChart k).left_inv hy_src]
    rw [TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph_symm_affineChart_symm
      (n := n) k, TauCeti.ComplexProjectiveSpace.affineChart_symm_apply]

/-- Forward evaluation of `cpnToProjDiffeomorph`. -/
@[simp, grind =]
theorem cpnToProjDiffeomorph_apply (n : ℕ) (p : TauCeti.ComplexProjectiveSpace n) :
    cpnToProjDiffeomorph n p =
      TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph n p := by
  unfold cpnToProjDiffeomorph; rfl

/-- Inverse evaluation of `cpnToProjDiffeomorph`. -/
@[simp, grind =]
theorem cpnToProjDiffeomorph_symm_apply (n : ℕ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (cpnToProjDiffeomorph n).symm x =
      (TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph n).symm x := by
  unfold cpnToProjDiffeomorph; rfl

/-- `cpnToProjDiffeomorph n` intertwines the `U(n + 1)` action `U • p` on
`TauCeti.ComplexProjectiveSpace n` with `TauCeti.unitaryBiholomorph n U`. -/
theorem cpnToProjDiffeomorph_smul (n : ℕ) (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (p : TauCeti.ComplexProjectiveSpace n) :
    cpnToProjDiffeomorph n (U • p) = TauCeti.unitaryBiholomorph n U (cpnToProjDiffeomorph n p) := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [cpnToProjDiffeomorph_apply, cpnToProjDiffeomorph_apply,
      TauCeti.ComplexProjectiveSpace.smul_mk,
      TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph_mk,
      TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph_mk,
      TauCeti.unitaryBiholomorph_mk]
    congr 1
    rw [LinearIsometryEquiv.coe_smul_unitSphere, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

private lemma contMDiff_cpnToProj_real (n : ℕ) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ((∞ : ℕ∞ω) + 1) (cpnToProjDiffeomorph n) := by
  simpa using (cpnToProjDiffeomorph n).contMDiff.restrictScalars ℝ

private lemma contMDiff_cpnToProj_symm_real (n : ℕ) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ((∞ : ℕ∞ω) + 1) (cpnToProjDiffeomorph n).symm := by
  simpa using (cpnToProjDiffeomorph n).symm.contMDiff.restrictScalars ℝ

private lemma injective_mfderiv_cpnToProj (n : ℕ) (p : TauCeti.ComplexProjectiveSpace n) :
    Function.Injective
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n) p) := by
  have hd1 := ((contMDiff_cpnToProj_real n).of_le le_self_add).mdifferentiableAt
    (x := p) (by simp)
  have hd2 := ((contMDiff_cpnToProj_symm_real n).of_le le_self_add).mdifferentiableAt
    (x := cpnToProjDiffeomorph n p) (by simp)
  have hleft : Function.LeftInverse
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n).symm
        (cpnToProjDiffeomorph n p))
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n) p) := fun u ↦ by
    have hc := mfderiv_comp p hd2 hd1
    have hid : (cpnToProjDiffeomorph n).symm ∘ cpnToProjDiffeomorph n = id :=
      funext (cpnToProjDiffeomorph n).left_inv
    rw [hid, mfderiv_id] at hc
    exact (ContinuousLinearMap.ext_iff.mp hc u).symm
  exact hleft.injective

private lemma injective_mfderiv_cpnToProj_symm (n : ℕ) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    Function.Injective
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n).symm x) := by
  have hd1 := ((contMDiff_cpnToProj_symm_real n).of_le le_self_add).mdifferentiableAt
    (x := x) (by simp)
  have hd2 := ((contMDiff_cpnToProj_real n).of_le le_self_add).mdifferentiableAt
    (x := (cpnToProjDiffeomorph n).symm x) (by simp)
  have hleft : Function.LeftInverse
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n)
        ((cpnToProjDiffeomorph n).symm x))
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n).symm x) := fun u ↦ by
    have hc := mfderiv_comp x hd2 hd1
    have hid : (cpnToProjDiffeomorph n : _ → _) ∘ (cpnToProjDiffeomorph n).symm = id :=
      funext (cpnToProjDiffeomorph n).right_inv
    rw [hid, mfderiv_id] at hc
    exact (ContinuousLinearMap.ext_iff.mp hc u).symm
  exact hleft.injective

/-- Global Fubini–Study Riemannian metric on `TauCeti.ComplexProjectiveSpace n`, pulled back from
`TauCeti.fubiniStudyMetric n` along `cpnToProjDiffeomorph n`. -/
def fubiniStudyRiemannianMetric (n : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun p : TauCeti.ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p) :=
  (TauCeti.fubiniStudyMetric n).pullback (cpnToProjDiffeomorph n)
    (contMDiff_cpnToProj_real n) (injective_mfderiv_cpnToProj n)

/-- Fiberwise inner product formula for `fubiniStudyRiemannianMetric`. -/
@[simp, grind =]
theorem fubiniStudyRiemannianMetric_inner (n : ℕ) (p : TauCeti.ComplexProjectiveSpace n)
    (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p) :
    (fubiniStudyRiemannianMetric n).inner p u v =
      (TauCeti.fubiniStudyMetric n).inner (cpnToProjDiffeomorph n p)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n) p u)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n) p v) := by
  unfold fubiniStudyRiemannianMetric
  exact ContMDiffRiemannianMetric.pullback_inner _ _ _ _ _ _ _

/-- Smoothness of the unitary group action `q ↦ U • q` on `TauCeti.ComplexProjectiveSpace n`. -/
theorem contMDiff_unitary_smul (n : ℕ) (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun q : TauCeti.ComplexProjectiveSpace n ↦ U • q) := by
  have heq : (fun q : TauCeti.ComplexProjectiveSpace n ↦ U • q) =
      (cpnToProjDiffeomorph n).symm ∘ TauCeti.unitaryBiholomorph n U ∘ cpnToProjDiffeomorph n := by
    funext q
    rw [Function.comp_apply, Function.comp_apply, ← cpnToProjDiffeomorph_smul,
      cpnToProjDiffeomorph_apply, cpnToProjDiffeomorph_symm_apply,
      Homeomorph.symm_apply_apply]
  rw [heq]
  have h1 : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (cpnToProjDiffeomorph n).symm :=
    (contMDiff_cpnToProj_symm_real n).of_le le_self_add
  have h2 : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (TauCeti.unitaryBiholomorph n U) :=
    ((TauCeti.unitaryBiholomorph n U).isLocalDiffeomorph.restrictScalars ℝ).contMDiff
  have h3 : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (cpnToProjDiffeomorph n) :=
    (contMDiff_cpnToProj_real n).of_le le_self_add
  exact h1.comp (h2.comp h3)

/-- Unitary invariance of a smooth Riemannian metric `g` on `TauCeti.ComplexProjectiveSpace n`
under the left action of `U(n + 1)`. -/
def IsUnitaryInvariantRiemannianMetric {n : ℕ}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun p : TauCeti.ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p)) : Prop :=
  ∀ (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (p : TauCeti.ComplexProjectiveSpace n)
    (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p),
    g.inner (U • p)
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (fun q ↦ U • q) p u)
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (fun q ↦ U • q) p v) =
    g.inner p u v

/-- Definitional characterization of `IsUnitaryInvariantRiemannianMetric`. -/
theorem isUnitaryInvariantRiemannianMetric_def {n : ℕ}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun p : TauCeti.ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p)) :
    IsUnitaryInvariantRiemannianMetric g ↔
      ∀ (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (p : TauCeti.ComplexProjectiveSpace n)
        (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p),
        g.inner (U • p)
          (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (fun q ↦ U • q) p u)
          (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (fun q ↦ U • q) p v) =
        g.inner p u v := by
  unfold IsUnitaryInvariantRiemannianMetric; exact Iff.rfl

/-- The Fubini–Study Riemannian metric `fubiniStudyRiemannianMetric n` on
`TauCeti.ComplexProjectiveSpace n` is unitarily invariant. -/
theorem isUnitaryInvariantRiemannianMetric_fubiniStudy (n : ℕ) :
    IsUnitaryInvariantRiemannianMetric (fubiniStudyRiemannianMetric n) := by
  intro U p u v
  rw [fubiniStudyRiemannianMetric_inner, fubiniStudyRiemannianMetric_inner]
  have hcomp_eq : (cpnToProjDiffeomorph n : _ → _) ∘ (fun q ↦ U • q) =
      TauCeti.unitaryBiholomorph n U ∘ cpnToProjDiffeomorph n :=
    funext (cpnToProjDiffeomorph_smul n U)
  have hd_smul := (contMDiff_unitary_smul n U).mdifferentiableAt (x := p) (by simp)
  have hd_phi1 : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n)
      (U • p) :=
    ((contMDiff_cpnToProj_real n).of_le le_self_add).mdifferentiableAt (by simp)
  have hd_phi0 : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n) p :=
    ((contMDiff_cpnToProj_real n).of_le le_self_add).mdifferentiableAt (by simp)
  have hd_U : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (TauCeti.unitaryBiholomorph n U)
      (cpnToProjDiffeomorph n p) :=
    (((TauCeti.unitaryBiholomorph n U).isLocalDiffeomorph.restrictScalars
      ℝ).contMDiff).mdifferentiableAt (by simp)
  have hcongr := inner_mfderiv_congr (TauCeti.fubiniStudyMetric n).inner hcomp_eq p u v
  rw [mfderiv_comp p hd_phi1 hd_smul, mfderiv_comp p hd_U hd_phi0] at hcongr
  dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply] at hcongr
  exact hcongr.trans ((isUnitaryInvariantProjRiemannianMetric_def _).mp
    (isUnitaryInvariantProjRiemannianMetric_fubiniStudyMetric n) U _ _ _)

private def mulVecRealCLM {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin n,
      ((B i j • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j)

private lemma mulVecRealCLM_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    mulVecRealCLM B z = B *ᵥ z := by
  ext i
  simp [mulVecRealCLM, Matrix.mulVec, dotProduct]

private lemma unitaryBiholomorph_prodBlockSucc_comp_affineChart_symm {n : ℕ}
    (B : Matrix.unitaryGroup (Fin n) ℂ) :
    (TauCeti.unitaryBiholomorph n (Matrix.UnitaryGroup.prodBlockSucc ℂ n (1, B)) : _ → _) ∘
        (Projectivization.affineChart (K := ℂ) (0 : Fin (n + 1))).symm =
      (Projectivization.affineChart (K := ℂ) (0 : Fin (n + 1))).symm ∘
        mulVecRealCLM (B : Matrix (Fin n) (Fin n) ℂ) := by
  funext z
  rw [Function.comp_apply, Function.comp_apply, mulVecRealCLM_apply,
    Projectivization.affineChart_symm_apply, Projectivization.affineChart_symm_apply,
    TauCeti.unitaryBiholomorph_mk]
  congr 1
  ext k
  induction k using Fin.cases with
  | zero =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  | succ i =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma fubiniStudyMetric_chart_zero {n : ℕ} (u v : Fin n → ℂ) :
    let φ : (Fin n → ℂ) → ℙ ℂ (Fin (n + 1) → ℂ) :=
      (Projectivization.affineChart (K := ℂ) (0 : Fin (n + 1))).symm
    (TauCeti.fubiniStudyMetric n).inner (φ 0)
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).symm u))
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).symm v)) =
      2 * (TauCeti.fsHinner u v).re := by
  intro φ
  have hφ_hol := TauCeti.isLocalDiffeomorph_affineChart_symm (d := n) 0
  have hφR := TauCeti.contMDiff_affineChart_symm_real (d := n) 0 ∞
  have hJ := TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
    (hφ_hol.contMDiff.mdifferentiable (by simp))
  have hcomm := (TauCeti.isPseudoholomorphic_iff.mp hJ 0).mfderiv_apply_commute
  let u₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).symm u
  let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).symm v
  rw [fubiniStudyMetric_inner_eq_eval₂_J, ← hcomm v₀,
    ← TauCeti.SmoothForm.eval₂_mpullback φ hφR,
    TauCeti.mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eval₂]
  have hu₀ : NormedSpace.fromTangentSpace (0 : Fin n → ℂ) u₀ = u :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).apply_symm_apply u
  have hv₀ : NormedSpace.fromTangentSpace (0 : Fin n → ℂ) v₀ = v :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).apply_symm_apply v
  have hJ0 : NormedSpace.fromTangentSpace (0 : Fin n → ℂ)
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ) 0 v₀) =
      Complex.I • NormedSpace.fromTangentSpace (0 : Fin n → ℂ) v₀ :=
    TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply
      (E := Fin n → ℂ) (0 : Fin n → ℂ) v₀
  rw [hJ0, hu₀, hv₀, TauCeti.fsHerm_smul_right, Complex.conj_I, TauCeti.fsHerm_zero]
  simp [Complex.mul_im]

private lemma exists_unitary_mulVec_single {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℂ) :
    ∃ B : Matrix.unitaryGroup (Fin n) ℂ,
      u = ‖WithLp.toLp 2 u‖ •
        ((B : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single ⟨0, hn⟩ (1 : ℂ)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let uE : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 u
  by_cases hu : u = 0
  · refine ⟨1, ?_⟩
    subst hu
    simp
  · have huE : uE ≠ 0 := fun h0 ↦ hu (congrArg WithLp.ofLp h0)
    have hr : 0 < ‖uE‖ := norm_pos_iff.mpr huE
    let w : EuclideanSpace ℂ (Fin n) := ((‖uE‖ : ℂ)⁻¹) • uE
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
        inv_mul_cancel₀ hr.ne']
    let fam : Fin n → EuclideanSpace ℂ (Fin n) := fun _ ↦ w
    have horth : Orthonormal ℂ (({i₀} : Set (Fin n)).domRestrict fam) := by
      rw [orthonormal_iff_ite]
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      rw [mem_singleton_iff] at ha hb
      subst ha hb
      simp [fam, inner_self_eq_norm_sq_to_K, hw_norm]
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
    have hb0 : b i₀ = w := hb i₀ (mem_singleton i₀)
    let e0 := EuclideanSpace.basisFun (Fin n) ℂ
    let L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
      e0.repr.trans b.repr.symm
    have hL0 : L (e0 i₀) = w := by
      change b.repr.symm (e0.repr (e0 i₀)) = w
      rw [e0.repr_self, b.repr_symm_single, hb0]
    let B : Matrix.unitaryGroup (Fin n) ℂ :=
      ⟨L.toMatrix e0.toBasis e0.toBasis, L.toMatrix_mem_unitaryGroup e0 e0⟩
    refine ⟨B, ?_⟩
    have hmul : (B : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i₀ 1 = WithLp.ofLp w := by
      ext i
      have hrepr := LinearMap.toMatrix_mulVec_repr e0.toBasis e0.toBasis L.toLinearMap (e0 i₀)
      have hi := congrFun hrepr i
      have hsingle : ⇑(e0.toBasis.repr (e0 i₀)) = Pi.single i₀ (1 : ℂ) := by
        ext j
        dsimp [e0]
        rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
          EuclideanSpace.basisFun_apply]
        rfl
      have hRHS : (e0.toBasis.repr (L.toLinearMap (e0 i₀))) i = w.ofLp i := by
        change (e0.toBasis.repr (L (e0 i₀))) i = w.ofLp i
        rw [hL0]
        dsimp [e0]
        rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      rw [hsingle, hRHS] at hi
      exact hi
    rw [hmul]
    ext j
    simp only [Pi.smul_apply, w, PiLp.smul_apply, Complex.real_smul, smul_eq_mul, uE]
    calc u j = (‖WithLp.toLp 2 u‖ : ℂ) * ((‖WithLp.toLp 2 u‖ : ℂ)⁻¹ * u j) := by
          rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
      _ = _ := rfl

private lemma isotropy_bilinear_eq_fsHinner {n : ℕ} (hn : 1 ≤ n)
    (Bg : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ)
    (hBg_symm : ∀ u v, Bg u v = Bg v u)
    (hBg_pos : ∀ u, u ≠ 0 → 0 < Bg u u)
    (hBg_inv : ∀ (B : Matrix.unitaryGroup (Fin n) ℂ) (u v : Fin n → ℂ),
      Bg ((B : Matrix (Fin n) (Fin n) ℂ) *ᵥ u) ((B : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) = Bg u v) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v : Fin n → ℂ, Bg u v = c * (2 * (TauCeti.fsHinner u v).re) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → ℂ := Pi.single i₀ 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrFun h0 i₀
  have hBg_e₀_pos : 0 < Bg e₀ e₀ := hBg_pos e₀ he₀_ne
  let c : ℝ := Bg e₀ e₀ / 2
  have hc_pos : 0 < c := half_pos hBg_e₀_pos
  have hBg_diag (u : Fin n → ℂ) : Bg u u = c * (2 * (TauCeti.fsHinner u u).re) := by
    obtain ⟨B, huB⟩ := exists_unitary_mulVec_single hn u
    let r : ℝ := ‖WithLp.toLp 2 u‖
    have hnorm_sq : r ^ 2 = (TauCeti.fsHinner u u).re := by
      rw [TauCeti.fsHinner_self_eq_sum_norm_sq, Complex.ofReal_re]
      exact EuclideanSpace.norm_sq_eq (WithLp.toLp 2 u)
    conv_lhs => rw [huB]
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      hBg_inv B e₀ e₀, ← mul_assoc, ← sq, hnorm_sq]
    dsimp [c]; ring
  have hfs_symm (u v : Fin n → ℂ) : (TauCeti.fsHinner u v).re = (TauCeti.fsHinner v u).re := by
    rw [← TauCeti.conj_fsHinner v u, Complex.conj_re]
  refine ⟨c, hc_pos, fun u v ↦ ?_⟩
  have hpol1 : Bg (u + v) (u + v) - Bg (u - v) (u - v) = 4 * Bg u v := by
    simp only [map_add, map_sub, add_apply, sub_apply, hBg_symm v u]
    ring
  have hpol2 : (TauCeti.fsHinner (u + v) (u + v)).re - (TauCeti.fsHinner (u - v) (u - v)).re =
      4 * (TauCeti.fsHinner u v).re := by
    have hadd_uv : TauCeti.fsHinner (u + v) (u + v) =
        TauCeti.fsHinner u u + TauCeti.fsHinner u v + TauCeti.fsHinner v u +
          TauCeti.fsHinner v v := by
      simp only [TauCeti.fsHinner_add_left, TauCeti.fsHinner_add_right]
      ring
    have hsub_uv : TauCeti.fsHinner (u - v) (u - v) =
        TauCeti.fsHinner u u - TauCeti.fsHinner u v - TauCeti.fsHinner v u +
          TauCeti.fsHinner v v := by
      simp only [TauCeti.fsHinner_def, Pi.sub_apply, map_sub]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hadd_uv, hsub_uv]
    simp only [Complex.add_re, Complex.sub_re, hfs_symm v u]
    ring
  have hc_pol := congrArg (c * ·) hpol2
  linarith [hBg_diag (u + v), hBg_diag (u - v), hpol1, hc_pol]

/-- Riemannian rigidity on `ℙ ℂ (Fin (n + 1) → ℂ)` (`1 ≤ n`): every smooth unitarily invariant
Riemannian metric `g` is proportional to `TauCeti.fubiniStudyMetric n` by a unique positive
constant `c > 0`. -/
theorem riemannian_rigidity_proj {n : ℕ} (hn : 1 ≤ n)
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) x)}
    (hg : IsUnitaryInvariantProjRiemannianMetric g) :
    ∃! c : ℝ, ∃ hc : 0 < c,
      g = (TauCeti.fubiniStudyMetric n).rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc) ∧
      ∀ (x : ℙ ℂ (Fin (n + 1) → ℂ)) (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
        g.inner x u v = c * (TauCeti.fubiniStudyMetric n).inner x u v := by
  let φ : (Fin n → ℂ) → ℙ ℂ (Fin (n + 1) → ℂ) :=
    (Projectivization.affineChart (K := ℂ) (0 : Fin (n + 1))).symm
  have hφ_loc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ φ 0 :=
    (TauCeti.isLocalDiffeomorph_affineChart_symm (d := n) 0).restrictScalars ℝ 0
  have hdφ_inv := hφ_loc.isInvertible_mfderiv (by simp)
  have hdφ_diff : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ 0 :=
    (TauCeti.contMDiff_affineChart_symm_real (d := n) 0 ∞).mdifferentiableAt (by simp)
  let L₀ : (Fin n → ℂ) →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) (φ 0) :=
    (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ 0).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).symm.toContinuousLinearMap
  have hL₀_inj : Function.Injective L₀ :=
    hdφ_inv.injective.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).symm.injective
  have hL₀_surj : Function.Surjective L₀ :=
    hdφ_inv.surjective.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).symm.surjective
  let Bg : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ L₀).comp ((g.inner (φ 0)).comp L₀)
  have hBg_apply (u v : Fin n → ℂ) : Bg u v = g.inner (φ 0) (L₀ u) (L₀ v) := rfl
  have hBg_symm (u v : Fin n → ℂ) : Bg u v = Bg v u := g.symm (φ 0) (L₀ u) (L₀ v)
  have hBg_pos (u : Fin n → ℂ) (hu : u ≠ 0) : 0 < Bg u u :=
    g.pos (φ 0) (L₀ u) fun h0 ↦ hu (hL₀_inj (h0.trans (map_zero L₀).symm))
  have hBg_inv (B : Matrix.unitaryGroup (Fin n) ℂ) (u v : Fin n → ℂ) :
      Bg ((B : Matrix (Fin n) (Fin n) ℂ) *ᵥ u) ((B : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) = Bg u v := by
    let UB := Matrix.UnitaryGroup.prodBlockSucc ℂ n (1, B)
    let M := mulVecRealCLM (B : Matrix (Fin n) (Fin n) ℂ)
    have hcomm := unitaryBiholomorph_prodBlockSucc_comp_affineChart_symm B
    have hdU : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
        (TauCeti.unitaryBiholomorph n UB) (φ 0) :=
      (((TauCeti.unitaryBiholomorph n UB).isLocalDiffeomorph.restrictScalars
        ℝ).contMDiff).mdifferentiableAt (by simp)
    have hdM : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) M 0 :=
      (M.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    have hM0 : M 0 = 0 := map_zero M
    have hdφM : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ (M 0) := by
      simpa only [hM0] using hdφ_diff
    let u₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).symm u
    let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).symm v
    have hcongr := inner_mfderiv_congr g.inner hcomm 0 u₀ v₀
    rw [mfderiv_comp 0 hdU hdφ_diff, mfderiv_comp 0 hdφM hdM] at hcongr
    dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply] at hcongr
    have hlhs : g.inner (TauCeti.unitaryBiholomorph n UB (φ 0))
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (TauCeti.unitaryBiholomorph n UB) (φ 0) (L₀ u))
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (TauCeti.unitaryBiholomorph n UB) (φ 0) (L₀ v)) =
        Bg u v :=
      (isUnitaryInvariantProjRiemannianMetric_def g).mp hg UB (φ 0) (L₀ u) (L₀ v)
    have hM_tan (w : Fin n → ℂ) :
        mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) M 0
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).symm w) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (M 0)).symm (M w) := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (M 0)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, mfderiv_eq_fderiv, M.fderiv]
      exact congrArg M ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).apply_symm_apply w)
    let BgAt (z a b : Fin n → ℂ) : ℝ :=
      g.inner (φ z)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm a))
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm b))
    have hrhs : g.inner (φ (M 0))
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ (M 0)
          (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) M 0 u₀))
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ (M 0)
          (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) M 0 v₀)) =
        Bg ((B : Matrix (Fin n) (Fin n) ℂ) *ᵥ u) ((B : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) := by
      rw [hM_tan u, hM_tan v]
      change BgAt (M 0) (M u) (M v) = _
      rw [hM0, mulVecRealCLM_apply, mulVecRealCLM_apply]
      rfl
    exact hrhs.symm.trans (hcongr.symm.trans hlhs)
  obtain ⟨c, hc_pos, hBg_eq⟩ := isotropy_bilinear_eq_fsHinner hn Bg hBg_symm hBg_pos hBg_inv
  have hφ0_inner : ∀ u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) (φ 0),
      g.inner (φ 0) u v = c * (TauCeti.fubiniStudyMetric n).inner (φ 0) u v := fun u v ↦ by
    obtain ⟨u', rfl⟩ := hL₀_surj u
    obtain ⟨v', rfl⟩ := hL₀_surj v
    rw [← hBg_apply, hBg_eq u' v']
    congr 1
    exact (fubiniStudyMetric_chart_zero u' v').symm
  have hbase_inner : ∀ u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) (TauCeti.fubiniStudyBasepoint n),
      g.inner (TauCeti.fubiniStudyBasepoint n) u v =
        c * (TauCeti.fubiniStudyMetric n).inner (TauCeti.fubiniStudyBasepoint n) u v := by
    have hφ0 : φ 0 = TauCeti.fubiniStudyBasepoint n := TauCeti.affineChart_symm_zero_eq_basepoint n
    rwa [hφ0] at hφ0_inner
  have hall_inner (x : ℙ ℂ (Fin (n + 1) → ℂ)) (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
      g.inner x u v = c * (TauCeti.fubiniStudyMetric n).inner x u v := by
    obtain ⟨U, rfl⟩ := TauCeti.exists_unitaryAction_eq x
    have hU_loc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
        (TauCeti.unitaryBiholomorph n U) (TauCeti.fubiniStudyBasepoint n) :=
      ((TauCeti.unitaryBiholomorph n U).isLocalDiffeomorph.restrictScalars ℝ)
        (TauCeti.fubiniStudyBasepoint n)
    obtain ⟨u₀, rfl⟩ := (hU_loc.isInvertible_mfderiv (by simp)).surjective u
    obtain ⟨v₀, rfl⟩ := (hU_loc.isInvertible_mfderiv (by simp)).surjective v
    rw [(isUnitaryInvariantProjRiemannianMetric_def g).mp hg U _ u₀ v₀,
      (isUnitaryInvariantProjRiemannianMetric_def _).mp
        (isUnitaryInvariantProjRiemannianMetric_fubiniStudyMetric n) U _ u₀ v₀,
      hbase_inner u₀ v₀]
  refine ⟨c, ⟨hc_pos, ?_, hall_inner⟩, ?_⟩
  · refine ContMDiffRiemannianMetric.ext fun x u v ↦ ?_
    rw [ContMDiffRiemannianMetric.rescale_inner, hall_inner]
  · rintro c' ⟨_, _, hc'_inner⟩
    let e₀ : Fin n → ℂ := Pi.single ⟨0, hn⟩ 1
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrFun h0 ⟨0, hn⟩
    have hLe₀_ne : L₀ e₀ ≠ 0 := fun h0 ↦ he₀_ne (hL₀_inj (h0.trans (map_zero L₀).symm))
    have hfs_pos : 0 < (TauCeti.fubiniStudyMetric n).inner (φ 0) (L₀ e₀) (L₀ e₀) :=
      (TauCeti.fubiniStudyMetric n).pos (φ 0) (L₀ e₀) hLe₀_ne
    have h1 := hall_inner (φ 0) (L₀ e₀) (L₀ e₀)
    have h2 := hc'_inner (φ 0) (L₀ e₀) (L₀ e₀)
    exact mul_right_cancel₀ hfs_pos.ne' (h2.symm.trans h1)

/-- Existence form of Riemannian rigidity on `ℙ ℂ (Fin (n + 1) → ℂ)` valid for all `n : ℕ`
(including `n = 0`, where `ℙ ℂ (Fin 1 → ℂ)` is a point). -/
theorem riemannian_rigidity_proj_exists {n : ℕ}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) x)}
    (hg : IsUnitaryInvariantProjRiemannianMetric g) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (x : ℙ ℂ (Fin (n + 1) → ℂ)) (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
        g.inner x u v = c * (TauCeti.fubiniStudyMetric n).inner x u v := by
  cases n with
  | zero =>
    refine ⟨1, one_pos, fun x u v ↦ ?_⟩
    let φ : (Fin 0 → ℂ) → ℙ ℂ (Fin 1 → ℂ) :=
      (Projectivization.affineChart (K := ℂ) (0 : Fin 1)).symm
    have hφ_loc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin 0 → ℂ) 𝓘(ℝ, Fin 0 → ℂ) ∞ φ 0 :=
      (TauCeti.isLocalDiffeomorph_affineChart_symm (d := 0) 0).restrictScalars ℝ 0
    have hbase_zero : ∀ w : TangentSpace 𝓘(ℝ, Fin 0 → ℂ) (φ 0), w = 0 := fun w ↦ by
      obtain ⟨z, rfl⟩ := (hφ_loc.isInvertible_mfderiv (by simp)).surjective w
      have hz : z = 0 := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin 0 → ℂ)).injective
        (Subsingleton.elim _ _)
      rw [hz, map_zero]
    have hφ0 : φ 0 = TauCeti.fubiniStudyBasepoint 0 := TauCeti.affineChart_symm_zero_eq_basepoint 0
    rw [hφ0] at hbase_zero
    obtain ⟨U, rfl⟩ := TauCeti.exists_unitaryAction_eq x
    have hU_loc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin 0 → ℂ) 𝓘(ℝ, Fin 0 → ℂ) ∞
        (TauCeti.unitaryBiholomorph 0 U) (TauCeti.fubiniStudyBasepoint 0) :=
      ((TauCeti.unitaryBiholomorph 0 U).isLocalDiffeomorph.restrictScalars ℝ) _
    obtain ⟨u₀, rfl⟩ := (hU_loc.isInvertible_mfderiv (by simp)).surjective u
    rw [hbase_zero u₀, map_zero, map_zero, zero_apply, map_zero, zero_apply, mul_zero]
  | succ k =>
    obtain ⟨c, ⟨hc, _, hinner⟩, _⟩ := riemannian_rigidity_proj (Nat.succ_pos k) hg
    exact ⟨c, hc, hinner⟩

private lemma isUnitaryInvariantProj_pullback_symm {n : ℕ}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun p : TauCeti.ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p)}
    (hg : IsUnitaryInvariantRiemannianMetric g) :
    IsUnitaryInvariantProjRiemannianMetric
      (g.pullback (cpnToProjDiffeomorph n).symm
        (contMDiff_cpnToProj_symm_real n) (injective_mfderiv_cpnToProj_symm n)) := by
  intro U x u v
  rw [ContMDiffRiemannianMetric.pullback_inner, ContMDiffRiemannianMetric.pullback_inner]
  have hcomm : ((cpnToProjDiffeomorph n).symm : _ → _) ∘ TauCeti.unitaryBiholomorph n U =
      (fun q ↦ U • q) ∘ (cpnToProjDiffeomorph n).symm := by
    funext y
    rw [Function.comp_apply, Function.comp_apply]
    apply (TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph n).injective
    have h := (cpnToProjDiffeomorph_smul n U ((cpnToProjDiffeomorph n).symm y)).symm
    rw [cpnToProjDiffeomorph_apply, cpnToProjDiffeomorph_apply, cpnToProjDiffeomorph_symm_apply,
      Homeomorph.apply_symm_apply] at h
    rw [cpnToProjDiffeomorph_symm_apply, Homeomorph.apply_symm_apply]
    exact h
  have hd_U : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (TauCeti.unitaryBiholomorph n U)
      x :=
    (((TauCeti.unitaryBiholomorph n U).isLocalDiffeomorph.restrictScalars
      ℝ).contMDiff).mdifferentiableAt (by simp)
  have hd_psi1 : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n).symm
      (TauCeti.unitaryBiholomorph n U x) :=
    ((contMDiff_cpnToProj_symm_real n).of_le le_self_add).mdifferentiableAt (by simp)
  have hd_psi0 : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n).symm
      x :=
    ((contMDiff_cpnToProj_symm_real n).of_le le_self_add).mdifferentiableAt (by simp)
  have hd_smul := (contMDiff_unitary_smul n U).mdifferentiableAt
    (x := (cpnToProjDiffeomorph n).symm x) (by simp)
  have hcongr := inner_mfderiv_congr g.inner hcomm x u v
  rw [mfderiv_comp x hd_psi1 hd_U, mfderiv_comp x hd_smul hd_psi0] at hcongr
  dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply] at hcongr
  exact hcongr.trans ((isUnitaryInvariantRiemannianMetric_def g).mp hg U _ _ _)

private lemma pullback_symm_pullback_inner {n : ℕ}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun p : TauCeti.ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p))
    (p : TauCeti.ComplexProjectiveSpace n) (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p) :
    (g.pullback (cpnToProjDiffeomorph n).symm
        (contMDiff_cpnToProj_symm_real n) (injective_mfderiv_cpnToProj_symm n)).inner
      (cpnToProjDiffeomorph n p)
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n) p u)
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n) p v) =
      g.inner p u v := by
  rw [ContMDiffRiemannianMetric.pullback_inner]
  have hid : ((cpnToProjDiffeomorph n).symm : _ → _) ∘ cpnToProjDiffeomorph n = id :=
    funext (cpnToProjDiffeomorph n).left_inv
  have hd1 := ((contMDiff_cpnToProj_real n).of_le le_self_add).mdifferentiableAt
    (x := p) (by simp)
  have hd2 := ((contMDiff_cpnToProj_symm_real n).of_le le_self_add).mdifferentiableAt
    (x := cpnToProjDiffeomorph n p) (by simp)
  have hcongr := inner_mfderiv_congr g.inner hid p u v
  rw [mfderiv_comp p hd2 hd1, mfderiv_id] at hcongr
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, id_eq,
    ContinuousLinearMap.id_apply] using hcongr

/-- Riemannian rigidity on `TauCeti.ComplexProjectiveSpace n` (`1 ≤ n`): every smooth unitarily
invariant Riemannian metric `g` on `ℂPⁿ` equals `c • fubiniStudyRiemannianMetric n` for a unique
constant `c > 0`. -/
theorem riemannian_rigidity {n : ℕ} (hn : 1 ≤ n)
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun p : TauCeti.ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p)}
    (hg : IsUnitaryInvariantRiemannianMetric g) :
    ∃! c : ℝ, ∃ hc : 0 < c,
      g = (fubiniStudyRiemannianMetric n).rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc) ∧
      ∀ (p : TauCeti.ComplexProjectiveSpace n) (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p),
        g.inner p u v = c * (fubiniStudyRiemannianMetric n).inner p u v := by
  obtain ⟨c, ⟨hc_pos, _, hc_proj⟩, _⟩ :=
    riemannian_rigidity_proj hn (isUnitaryInvariantProj_pullback_symm hg)
  have hall (p : TauCeti.ComplexProjectiveSpace n) (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p) :
      g.inner p u v = c * (fubiniStudyRiemannianMetric n).inner p u v := by
    rw [← pullback_symm_pullback_inner g p u v, hc_proj, fubiniStudyRiemannianMetric_inner]
  refine ⟨c, ⟨hc_pos, ContMDiffRiemannianMetric.ext fun p u v ↦ by
      rw [ContMDiffRiemannianMetric.rescale_inner, hall], hall⟩, ?_⟩
  rintro c' ⟨_, _, hc'_all⟩
  let φ : (Fin n → ℂ) → ℙ ℂ (Fin (n + 1) → ℂ) :=
    (Projectivization.affineChart (K := ℂ) (0 : Fin (n + 1))).symm
  have hφ_loc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ φ 0 :=
    (TauCeti.isLocalDiffeomorph_affineChart_symm (d := n) 0).restrictScalars ℝ 0
  have hdφ_inj := (hφ_loc.isInvertible_mfderiv (by simp)).injective
  let e₀ : Fin n → ℂ := Pi.single ⟨0, hn⟩ 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrFun h0 ⟨0, hn⟩
  let w₀ : TangentSpace 𝓘(ℝ, Fin n → ℂ) (0 : Fin n → ℂ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).symm e₀
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦
    he₀_ne ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → ℂ)).symm.injective
      (h0.trans (map_zero _).symm))
  let v₀ : TangentSpace 𝓘(ℝ, Fin n → ℂ) (φ 0) :=
    mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ 0 w₀
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hw₀_ne (hdφ_inj (h0.trans (map_zero _).symm))
  let p₀ : TauCeti.ComplexProjectiveSpace n := (cpnToProjDiffeomorph n).symm (φ 0)
  let u₀ : TangentSpace 𝓘(ℝ, Fin n → ℂ) p₀ :=
    mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (cpnToProjDiffeomorph n).symm (φ 0) v₀
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦
    hv₀_ne (injective_mfderiv_cpnToProj_symm n (φ 0) (h0.trans (map_zero _).symm))
  have hpos : 0 < (fubiniStudyRiemannianMetric n).inner p₀ u₀ u₀ :=
    (fubiniStudyRiemannianMetric n).pos p₀ u₀ hu₀_ne
  have h1 := hall p₀ u₀ u₀
  have h2 := hc'_all p₀ u₀ u₀
  exact mul_right_cancel₀ hpos.ne' (h2.symm.trans h1)

/-- Existence form of Riemannian rigidity on `TauCeti.ComplexProjectiveSpace n` valid for all
`n : ℕ`. -/
theorem riemannian_rigidity_exists {n : ℕ}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun p : TauCeti.ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p)}
    (hg : IsUnitaryInvariantRiemannianMetric g) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : TauCeti.ComplexProjectiveSpace n) (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p),
        g.inner p u v = c * (fubiniStudyRiemannianMetric n).inner p u v := by
  obtain ⟨c, hc_pos, hc_proj⟩ :=
    riemannian_rigidity_proj_exists (isUnitaryInvariantProj_pullback_symm hg)
  exact ⟨c, hc_pos, fun p u v ↦ by
    rw [← pullback_symm_pullback_inner g p u v, hc_proj, fubiniStudyRiemannianMetric_inner]⟩

end RiemannianRigidity

/-! ### 2. Uniqueness of the Fubini–Study Metric -/

section FubiniStudyUniqueness

/-- Uniqueness of the Fubini–Study Riemannian metric on `ℙ ℂ (Fin (n + 1) → ℂ)` up to a positive
scalar multiple: a smooth Riemannian metric `g` is unitarily invariant if and only if it is a
positive constant multiple of `TauCeti.fubiniStudyMetric n`. -/
theorem fubiniStudy_uniqueness_proj_riemannian_iff {n : ℕ}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) x)) :
    IsUnitaryInvariantProjRiemannianMetric g ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ (x : ℙ ℂ (Fin (n + 1) → ℂ)) (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
          g.inner x u v = c * (TauCeti.fubiniStudyMetric n).inner x u v := by
  refine ⟨riemannian_rigidity_proj_exists, fun ⟨c, _, hc⟩ ↦ ?_⟩
  intro U x u v
  rw [hc, hc, (isUnitaryInvariantProjRiemannianMetric_def _).mp
    (isUnitaryInvariantProjRiemannianMetric_fubiniStudyMetric n) U x u v]

/-- Uniqueness of the Fubini–Study Riemannian metric on `TauCeti.ComplexProjectiveSpace n` up to a
positive scalar multiple: a smooth Riemannian metric `g` is unitarily invariant if and only if it
is a positive constant multiple of `fubiniStudyRiemannianMetric n`. -/
theorem fubiniStudy_uniqueness_riemannian_iff {n : ℕ}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun p : TauCeti.ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p)) :
    IsUnitaryInvariantRiemannianMetric g ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ (p : TauCeti.ComplexProjectiveSpace n) (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p),
          g.inner p u v = c * (fubiniStudyRiemannianMetric n).inner p u v := by
  refine ⟨riemannian_rigidity_exists, fun ⟨c, _, hc⟩ ↦ ?_⟩
  intro U p u v
  rw [hc, hc, (isUnitaryInvariantRiemannianMetric_def _).mp
    (isUnitaryInvariantRiemannianMetric_fubiniStudy n) U p u v]

/-- Combined uniqueness of the Fubini–Study metric up to a positive constant (`1 ≤ n`):
first, a projective function `d` on `ℂPⁿ` is a unitarily invariant projective metric satisfying
Two-Level Geodesic Additivity if and only if `d = c * fubiniStudyDist` for some `c > 0`; second, a
smooth Riemannian metric `g` on `ℂPⁿ` is unitarily invariant if and only if it is a positive
constant multiple of `fubiniStudyRiemannianMetric n`. -/
theorem fubiniStudy_uniqueness {n : ℕ} (hn : 1 ≤ n) :
    (∀ d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ,
      (IsProjectiveMetric d ∧ IsUnitaryInvariantDist d ∧ IsTwoLevelGeodesicAdditive d) ↔
        ∃ c : ℝ, 0 < c ∧
          ∀ p q : TauCeti.ComplexProjectiveSpace n,
            d p q = c * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) ∧
    (∀ g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
        (fun p : TauCeti.ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p),
      IsUnitaryInvariantRiemannianMetric g ↔
        ∃ c : ℝ, 0 < c ∧
          ∀ (p : TauCeti.ComplexProjectiveSpace n) (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p),
            g.inner p u v = c * (fubiniStudyRiemannianMetric n).inner p u v) :=
  ⟨fubiniStudy_uniqueness_metric_iff hn, fubiniStudy_uniqueness_riemannian_iff⟩

end FubiniStudyUniqueness

/-! ### 3. Pure-State Bures Distance as a Radial Reparameterization -/

section BuresReparameterization

open scoped ENNReal

/-- Pure-state Bures radial profile `g_B(θ) = 2 sin(θ / 2)`. -/
def buresRadialProfile (θ : ℝ) : ℝ :=
  2 * Real.sin (θ / 2)

/-- Definitional unfolding of `buresRadialProfile`. -/
theorem buresRadialProfile_def (θ : ℝ) :
    buresRadialProfile θ = 2 * Real.sin (θ / 2) := by
  unfold buresRadialProfile; rfl

/-- Value of `buresRadialProfile` at `0`. -/
@[simp, grind =]
theorem buresRadialProfile_zero : buresRadialProfile 0 = 0 := by
  simp [buresRadialProfile_def]

/-- `buresRadialProfile` is strictly increasing on `[0, π / 2]`. -/
theorem strictMonoOn_buresRadialProfile :
    StrictMonoOn buresRadialProfile (Icc 0 (Real.pi / 2)) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  rw [buresRadialProfile_def, buresRadialProfile_def]
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [Real.pi_pos, h₁.1] : -(Real.pi / 2) ≤ θ₁ / 2)
    (by linarith [Real.pi_pos, h₂.2] : θ₂ / 2 ≤ Real.pi / 2)
    (by linarith : θ₁ / 2 < θ₂ / 2)
  linarith

/-- On pure states, `buresDistPure` is the radial reparameterization `buresRadialProfile ∘ d_FS`. -/
theorem buresDistPure_eq_buresRadialProfile {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    buresDistPure p q =
      buresRadialProfile (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
  rw [buresRadialProfile_def, buresDistPure_eq_two_mul_sin_half]

private lemma chordalDist_le_buresDistPure {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    TauCeti.ComplexProjectiveSpace.chordalDist p q ≤ buresDistPure p q := by
  rw [TauCeti.ComplexProjectiveSpace.chordalDist_def, buresDistPure_def]
  apply Real.sqrt_le_sqrt
  nlinarith [TauCeti.ComplexProjectiveSpace.innerNorm_nonneg p q,
    TauCeti.ComplexProjectiveSpace.innerNorm_le_one p q]

private lemma buresDistPure_le_fs {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    buresDistPure p q ≤ TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q := by
  rw [buresDistPure_eq_two_mul_sin_half]
  have h0 : 0 ≤ TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q / 2 :=
    div_nonneg (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q) (by norm_num)
  linarith [Real.sin_le h0]

/-- Type wrapper equipping `TauCeti.ComplexProjectiveSpace n` with the pure-state Bures
`MetricSpace` structure (`dist x y = buresDistPure x.proj y.proj`). -/
@[ext]
structure WithBuresPure (n : ℕ) where
  /-- Wrap a projective point `p` in the pure-state Bures metric carrier. -/
  ofProj ::
  /-- Underlying projective ray in `TauCeti.ComplexProjectiveSpace n`. -/
  proj : TauCeti.ComplexProjectiveSpace n

/-- Injectivity characterization of `WithBuresPure.ofProj`. -/
@[grind =]
theorem WithBuresPure.ofProj_inj {n : ℕ} {p q : TauCeti.ComplexProjectiveSpace n} :
    WithBuresPure.ofProj p = WithBuresPure.ofProj q ↔ p = q :=
  ⟨congrArg WithBuresPure.proj, congrArg WithBuresPure.ofProj⟩

/-- Pure-state Bures `MetricSpace` structure on `WithBuresPure n`. -/
instance instMetricSpaceWithBuresPure (n : ℕ) : MetricSpace (WithBuresPure n) where
  dist x y := buresDistPure x.proj y.proj
  dist_self x := buresDistPure_self x.proj
  dist_comm x y := buresDistPure_comm x.proj y.proj
  dist_triangle x y z := buresDistPure_triangle x.proj y.proj z.proj
  eq_of_dist_eq_zero h := WithBuresPure.ext (buresDistPure_eq_zero_iff.mp h)

/-- Metric distance on `WithBuresPure n` equals `buresDistPure` on underlying rays. -/
@[simp, grind =]
theorem dist_withBuresPure {n : ℕ} (x y : WithBuresPure n) :
    dist x y = buresDistPure x.proj y.proj := rfl

/-- Metric distance between wrapped rays `WithBuresPure.ofProj p` and `WithBuresPure.ofProj q`. -/
@[grind =]
theorem dist_withBuresPure_ofProj {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    dist (WithBuresPure.ofProj p) (WithBuresPure.ofProj q) = buresDistPure p q := rfl

/-- Joint continuity of `buresDistPure` on `ComplexProjectiveSpace n × ComplexProjectiveSpace n`. -/
theorem continuous_buresDistPure {n : ℕ} :
    Continuous (fun pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n ↦
      buresDistPure pq.1 pq.2) := by
  have heq : (fun pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n ↦
      buresDistPure pq.1 pq.2) =
      fun pq ↦ Real.sqrt (2 * (1 - TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2)) :=
    funext fun pq ↦ buresDistPure_def pq.1 pq.2
  rw [heq]
  exact Real.continuous_sqrt.comp (continuous_const.mul
    (continuous_const.sub TauCeti.ComplexProjectiveSpace.continuous_innerNorm))

/-- Topological equivalence of `buresDistPure` and the quotient / Fubini–Study topology on `ℂPⁿ`:
a subset `U` is open if and only if every point of `U` admits an open `buresDistPure`-ball inside
`U`. -/
theorem isOpen_iff_buresDistPure {n : ℕ} (U : Set (TauCeti.ComplexProjectiveSpace n)) :
    IsOpen U ↔ ∀ p ∈ U, ∃ ε > 0, {q | buresDistPure p q < ε} ⊆ U := by
  rw [TauCeti.ComplexProjectiveSpace.isOpen_iff_fubiniStudyDist]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨ε, hε, hsub⟩ := h p hp
    have hpos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    refine ⟨2 / Real.pi * ε, mul_pos hpos hε, fun q hq ↦ hsub ?_⟩
    rw [mem_ofPred_eq] at hq ⊢
    have hlow : 2 / Real.pi * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ≤
        buresDistPure p q :=
      (TauCeti.ComplexProjectiveSpace.two_div_pi_mul_fubiniStudyDist_le_chordalDist p q).trans
        (chordalDist_le_buresDistPure p q)
    exact lt_of_mul_lt_mul_left (hlow.trans_lt hq) hpos.le
  · obtain ⟨ε, hε, hsub⟩ := h p hp
    exact ⟨ε, hε, fun q hq ↦ hsub ((buresDistPure_le_fs p q).trans_lt hq)⟩

/-- Homeomorphism between `TauCeti.ComplexProjectiveSpace n` and its pure-state Bures metric
carrier `WithBuresPure n`. -/
def withBuresPureHomeomorph (n : ℕ) : TauCeti.ComplexProjectiveSpace n ≃ₜ WithBuresPure n where
  toFun := WithBuresPure.ofProj
  invFun := WithBuresPure.proj
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Metric.continuous_iff'.2 fun p ε hε ↦ ?_
    have hopen : IsOpen {q : TauCeti.ComplexProjectiveSpace n | buresDistPure p q < ε} :=
      isOpen_Iio.preimage (continuous_buresDistPure.comp (Continuous.prodMk_right p))
    filter_upwards [hopen.mem_nhds (by simpa using hε)] with q hq
    simpa only [dist_withBuresPure_ofProj, buresDistPure_comm q p] using hq
  continuous_invFun := continuous_def.mpr fun U hU ↦ Metric.isOpen_iff.mpr fun x hx ↦ by
    obtain ⟨ε, hε, hsub⟩ := (isOpen_iff_buresDistPure U).mp hU x.proj hx
    refine ⟨ε, hε, fun y hy ↦ hsub ?_⟩
    rw [Metric.mem_ball, dist_withBuresPure, buresDistPure_comm] at hy
    exact hy

/-- Forward evaluation of `withBuresPureHomeomorph`. -/
@[simp, grind =]
theorem withBuresPureHomeomorph_apply {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    withBuresPureHomeomorph n p = WithBuresPure.ofProj p := by
  unfold withBuresPureHomeomorph; rfl

/-- Inverse evaluation of `withBuresPureHomeomorph`. -/
@[simp, grind =]
theorem withBuresPureHomeomorph_symm_apply {n : ℕ} (x : WithBuresPure n) :
    (withBuresPureHomeomorph n).symm x = x.proj := by
  unfold withBuresPureHomeomorph; rfl

private lemma cos_mul_le_sin_of_le {δ x : ℝ} (hδ_pi : δ ≤ Real.pi / 2)
    (hx0 : 0 ≤ x) (hxδ : x ≤ δ) :
    Real.cos δ * x ≤ Real.sin x := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_slope Real.sin hx_pos
    Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
  rw [Real.deriv_sin, Real.sin_zero, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hderiv
  have hcos : Real.cos δ ≤ Real.cos ξ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hξ.1.le (by linarith [Real.pi_pos]) (hξ.2.le.trans hxδ)
  linarith [mul_le_mul_of_nonneg_right hcos hx_pos.le]

private lemma edist_telescoping_le {X : Type*} [PseudoEMetricSpace X] (f : ℕ → X) (K : ℕ) :
    edist (f K) (f 0) ≤ ∑ j ∈ Finset.range K, edist (f (j + 1)) (f j) := by
  induction K with
  | zero => simp
  | succ k ih =>
    calc edist (f (k + 1)) (f 0)
        ≤ edist (f (k + 1)) (f k) + edist (f k) (f 0) := edist_triangle _ _ _
      _ ≤ edist (f (k + 1)) (f k) + ∑ j ∈ Finset.range k, edist (f (j + 1)) (f j) := by gcongr
      _ = ∑ j ∈ Finset.range (k + 1), edist (f (j + 1)) (f j) := by
          rw [Finset.sum_range_succ, add_comm]

/-- Exact variational curve-length equality: for every continuous curve
`γ : ℝ → TauCeti.ComplexProjectiveSpace n` on `[a, b]`, its pure-state Bures total variation
equals its Fubini–Study total variation. -/
theorem eVariationOn_withBuresPure_eq_withFubiniStudy {n : ℕ}
    {γ : ℝ → TauCeti.ComplexProjectiveSpace n} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) :
    eVariationOn (WithBuresPure.ofProj ∘ γ) (Icc a b) =
      eVariationOn (TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj ∘ γ) (Icc a b) := by
  let γB : ℝ → WithBuresPure n := WithBuresPure.ofProj ∘ γ
  let γFS : ℝ → TauCeti.ComplexProjectiveSpace.WithFubiniStudy n :=
    TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj ∘ γ
  refine le_antisymm ?_ ?_
  · refine iSup_le ?_
    rintro ⟨m, u, hu, hus⟩
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (eVariationOn.sum_le hu hus)
    dsimp only [Function.comp_apply]
    rw [edist_dist, edist_dist, dist_withBuresPure_ofProj,
      TauCeti.ComplexProjectiveSpace.dist_ofProj]
    exact ENNReal.ofReal_le_ofReal (buresDistPure_le_fs _ _)
  · have hcont_FS : ContinuousOn γFS (Icc a b) :=
      ((TauCeti.ComplexProjectiveSpace.withFubiniStudyHomeomorph
        n).continuous.comp_continuousOn hγ).congr fun t _ ↦
          (TauCeti.ComplexProjectiveSpace.withFubiniStudyHomeomorph_apply (γ t)).symm
    have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hcont_FS
    have hscale : ∀ k : ℕ,
        ENNReal.ofReal (Real.cos (Real.pi / (4 * ((k : ℝ) + 1)))) *
          eVariationOn γFS (Icc a b) ≤ eVariationOn γB (Icc a b) := by
      intro k
      set δ : ℝ := Real.pi / (4 * ((k : ℝ) + 1))
      have hpi := Real.pi_pos
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hδ_pos : 0 < δ := div_pos hpi (by positivity)
      have hδ_le : δ ≤ Real.pi / 4 := by
        dsimp [δ]; exact div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith)
      obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hunif (2 * δ) (by positivity)
      have hstep : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b →
          ENNReal.ofReal (Real.cos δ) * edist (γFS t) (γFS s) ≤ eVariationOn γB (Icc s t) := by
        intro s t has hst htb
        obtain ⟨K, hK_gt⟩ := exists_nat_gt (max 1 ((t - s) / η))
        have hK1_real : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK_gt
        have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
        have hK_η : (t - s) / η < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK_gt
        have hstep_lt : (t - s) / (K : ℝ) < η := by
          rw [div_lt_iff₀ hKpos, mul_comm]; exact (div_lt_iff₀ hη_pos).mp hK_η
        let w : ℕ → ℝ := fun j ↦ if j ≤ K then s + (j : ℝ) / (K : ℝ) * (t - s) else t
        have hw0 : w 0 = s := by simp [w]
        have hwK : w K = t := by
          simp only [w, le_refl, ↓reduceIte, div_self hKpos.ne', one_mul, add_sub_cancel]
        have hw_mono : Monotone w := monotone_nat_of_le_succ fun j ↦ by
          by_cases hj : j + 1 ≤ K
          · have hj' : j ≤ K := Nat.le_of_succ_le hj
            simp only [w, hj, hj', ↓reduceIte, Nat.cast_add, Nat.cast_one]
            have hnn : 0 ≤ (t - s) / (K : ℝ) := div_nonneg (sub_nonneg.mpr hst) hKpos.le
            have hrew : s + ((j : ℝ) + 1) / (K : ℝ) * (t - s) -
                (s + (j : ℝ) / (K : ℝ) * (t - s)) = (t - s) / (K : ℝ) := by ring
            linarith
          · by_cases hj0 : j ≤ K
            · have hjK : j = K := by omega
              subst hjK; rw [hwK]; simp [w, hj]
            · simp [w, hj, hj0]
        have hw_mem : ∀ j, w j ∈ Icc s t := fun j ↦ by
          by_cases hj : j ≤ K
          · have hjK : (j : ℝ) / (K : ℝ) ≤ 1 :=
              (div_le_one hKpos).mpr (Nat.cast_le.mpr hj)
            simp only [w, hj, ↓reduceIte, mem_Icc]
            refine ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hst)), ?_⟩
            nlinarith [sub_nonneg.mpr hst]
          · simp [w, hj, hst]
        have hpiece : ∀ j ∈ Finset.range K,
            ENNReal.ofReal (Real.cos δ) * edist (γFS (w (j + 1))) (γFS (w j)) ≤
              edist (γB (w (j + 1))) (γB (w j)) := by
          intro j hj
          have hj_lt : j < K := Finset.mem_range.mp hj
          have hj1_le : j + 1 ≤ K := hj_lt
          have hj_le : j ≤ K := hj_lt.le
          have hdiff_eq : w (j + 1) - w j = (t - s) / (K : ℝ) := by
            simp only [w, hj1_le, hj_le, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
          have hwj_ab : w j ∈ Icc a b :=
            ⟨has.trans (hw_mem j).1, (hw_mem j).2.trans htb⟩
          have hwj1_ab : w (j + 1) ∈ Icc a b :=
            ⟨has.trans (hw_mem (j + 1)).1, (hw_mem (j + 1)).2.trans htb⟩
          have hdist_w : dist (w (j + 1)) (w j) < η := by
            rw [Real.dist_eq, hdiff_eq,
              abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) hKpos.le)]
            exact hstep_lt
          have hfs_lt : TauCeti.ComplexProjectiveSpace.fubiniStudyDist
              (γ (w (j + 1))) (γ (w j)) < 2 * δ := by
            simpa only [γFS, Function.comp_apply, TauCeti.ComplexProjectiveSpace.dist_ofProj] using
              hη (w (j + 1)) hwj1_ab (w j) hwj_ab hdist_w
          let θ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ (w (j + 1))) (γ (w j))
          have hθ0 : 0 ≤ θ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg _ _
          have hcos_pos : 0 ≤ Real.cos δ :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          have hreal : Real.cos δ * θ ≤ buresDistPure (γ (w (j + 1))) (γ (w j)) := by
            rw [buresDistPure_eq_two_mul_sin_half]
            have hmvt := cos_mul_le_sin_of_le (δ := δ) (x := θ / 2)
              (by linarith) (by linarith) (by linarith)
            linarith
          dsimp only [γFS, γB, Function.comp_apply]
          rw [edist_dist, edist_dist, dist_withBuresPure_ofProj,
            TauCeti.ComplexProjectiveSpace.dist_ofProj, ← ENNReal.ofReal_mul hcos_pos]
          exact ENNReal.ofReal_le_ofReal hreal
        calc ENNReal.ofReal (Real.cos δ) * edist (γFS t) (γFS s)
            = ENNReal.ofReal (Real.cos δ) * edist (γFS (w K)) (γFS (w 0)) := by rw [hw0, hwK]
          _ ≤ ENNReal.ofReal (Real.cos δ) *
                ∑ j ∈ Finset.range K, edist (γFS (w (j + 1))) (γFS (w j)) := by
              gcongr; exact edist_telescoping_le (γFS ∘ w) K
          _ = ∑ j ∈ Finset.range K,
                ENNReal.ofReal (Real.cos δ) * edist (γFS (w (j + 1))) (γFS (w j)) :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ j ∈ Finset.range K, edist (γB (w (j + 1))) (γB (w j)) :=
              Finset.sum_le_sum hpiece
          _ ≤ eVariationOn γB (Icc s t) := eVariationOn.sum_le hw_mono hw_mem
      rw [eVariationOn, ENNReal.mul_iSup]
      refine iSup_le ?_
      rintro ⟨m, u, hu, hus⟩
      rw [Finset.mul_sum]
      calc ∑ i ∈ Finset.range m,
              ENNReal.ofReal (Real.cos δ) * edist (γFS (u (i + 1))) (γFS (u i))
          ≤ ∑ i ∈ Finset.range m, eVariationOn γB (Icc (u i) (u (i + 1))) :=
            Finset.sum_le_sum fun i _ ↦
              hstep (hus i).1 (hu (Nat.le_succ i)) (hus (i + 1)).2
        _ = eVariationOn γB (Icc (u 0) (u m)) := eVariationOn.sum' γB hu
        _ ≤ eVariationOn γB (Icc a b) :=
            eVariationOn.mono γB (Icc_subset_Icc (hus 0).1 (hus m).2)
    have htend_arg : Tendsto (fun k : ℕ ↦ Real.pi / (4 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have hden : Tendsto (fun k : ℕ ↦ 4 * ((k : ℝ) + 1)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop hden
    have htend_cos : Tendsto (fun k : ℕ ↦ ENNReal.ofReal
        (Real.cos (Real.pi / (4 * ((k : ℝ) + 1))))) atTop (𝓝 1) := by
      have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (Real.cos 0) := by simp
      rw [h1]
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_cos.continuousAt.tendsto.comp htend_arg)).congr fun _ ↦ rfl
    have htend_prod := ENNReal.Tendsto.mul_const htend_cos
      (b := eVariationOn γFS (Icc a b)) (Or.inl one_ne_zero)
    rw [one_mul] at htend_prod
    exact le_of_tendsto htend_prod (Eventually.of_forall hscale)

/-- Lower bound on the Bures and Fubini–Study arc-length of any continuous curve joining `p` to `q`
on `[a, b]` (`a ≤ b`). -/
theorem ofReal_fubiniStudyDist_le_eVariationOn_withBuresPure {n : ℕ}
    {γ : ℝ → TauCeti.ComplexProjectiveSpace n} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) {p q : TauCeti.ComplexProjectiveSpace n}
    (hp : γ a = p) (hq : γ b = q) :
    ENNReal.ofReal (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) ≤
      eVariationOn (WithBuresPure.ofProj ∘ γ) (Icc a b) := by
  rw [eVariationOn_withBuresPure_eq_withFubiniStudy hγ]
  have hle := eVariationOn.edist_le
    (TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj ∘ γ)
    (s := Icc a b) (x := a) (y := b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  simpa only [Function.comp_apply, hp, hq, edist_dist,
    TauCeti.ComplexProjectiveSpace.dist_ofProj] using hle

/-- Every pair of projective rays `p, q` in `ℂPⁿ` is joined on `[0, 1]` by a continuous two-level
geodesic curve whose Bures and Fubini–Study variational lengths both equal
`ENNReal.ofReal (fubiniStudyDist p q)`. -/
theorem exists_minimizing_twoLevelGeodesic_curve {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    ∃ γ : ℝ → TauCeti.ComplexProjectiveSpace n,
      Continuous γ ∧ γ 0 = p ∧ γ 1 = q ∧
      eVariationOn (WithBuresPure.ofProj ∘ γ) (Icc 0 1) =
        ENNReal.ofReal (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) ∧
      eVariationOn (TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj ∘ γ) (Icc 0 1) =
        ENNReal.ofReal (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
  rcases eq_or_ne p q with rfl | hne
  · refine ⟨fun _ ↦ p, continuous_const, rfl, rfl, ?_, ?_⟩
    · simp [eVariationOn.constant_on (by simp : ((WithBuresPure.ofProj ∘ fun _ : ℝ ↦ p) ''
        Icc 0 1).Subsingleton)]
    · simp [eVariationOn.constant_on (by simp :
        ((TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj ∘ fun _ : ℝ ↦ p) ''
          Icc 0 1).Subsingleton)]
  · induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
    induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h w => ?_
    let vE : EuclideanSpace ℂ (Fin (n + 1)) := v
    let wE : EuclideanSpace ℂ (Fin (n + 1)) := w
    have hv1 : ‖vE‖ = 1 := norm_eq_of_mem_sphere v
    have hw1 : ‖wE‖ = 1 := norm_eq_of_mem_sphere w
    have hlt1 : TauCeti.ComplexProjectiveSpace.innerNorm
        (TauCeti.ComplexProjectiveSpace.mk n v) (TauCeti.ComplexProjectiveSpace.mk n w) < 1 :=
      TauCeti.ComplexProjectiveSpace.innerNorm_lt_one_iff.mpr hne
    let r : ℝ := ‖⟪vE, wE⟫_ℂ‖
    have hr_eq : r = TauCeti.ComplexProjectiveSpace.innerNorm
        (TauCeti.ComplexProjectiveSpace.mk n v) (TauCeti.ComplexProjectiveSpace.mk n w) :=
      (TauCeti.ComplexProjectiveSpace.innerNorm_mk v w).symm
    have hr_lt1 : r < 1 := hr_eq ▸ hlt1
    have hr0 : 0 ≤ r := norm_nonneg _
    have hc_align : ∃ c : sphere (0 : ℂ) 1, ⟪vE, (c : ℂ) • wE⟫_ℂ = (r : ℂ) := by
      by_cases h0 : ⟪vE, wE⟫_ℂ = 0
      · exact ⟨1, by simp [r, h0]⟩
      · have hn0 : r ≠ 0 := norm_ne_zero_iff.mpr h0
        refine ⟨⟨(r : ℂ) / ⟪vE, wE⟫_ℂ, mem_sphere_zero_iff_norm.mpr ?_⟩, ?_⟩
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0]; exact div_self hn0
        · rw [inner_smul_right]; exact div_mul_cancel₀ _ h0
    obtain ⟨c, hc_in⟩ := hc_align
    let w' : EuclideanSpace ℂ (Fin (n + 1)) := (c : ℂ) • wE
    have hw'1 : ‖w'‖ = 1 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp c.2, one_mul, hw1]
    have hs_pos : 0 < 1 - r ^ 2 := by nlinarith
    let s : ℝ := Real.sqrt (1 - r ^ 2)
    have hs_gt : 0 < s := Real.sqrt_pos.mpr hs_pos
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_gt.ne'
    let u : EuclideanSpace ℂ (Fin (n + 1)) := ((s : ℂ)⁻¹) • (w' - (r : ℂ) • vE)
    have hvv : ⟪vE, vE⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv1]; norm_num
    have hre : RCLike.re ⟪(r : ℂ) • vE, w'⟫_ℂ = r ^ 2 := by
      rw [inner_smul_left, hc_in]; simp [sq]
    have hsq_u : ‖w' - (r : ℂ) • vE‖ ^ 2 = s ^ 2 := by
      rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hre, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr0, hv1, hw'1, Real.sq_sqrt hs_pos.le]
      ring
    have hu1 : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_gt.le,
        (sq_eq_sq₀ (norm_nonneg _) hs_gt.le).mp hsq_u, inv_mul_cancel₀ hs_gt.ne']
    have horth : ⟪vE, u⟫_ℂ = 0 := by
      dsimp only [u]
      rw [inner_smul_right, inner_sub_right, hc_in, inner_smul_right, hvv, mul_one, sub_self,
        mul_zero]
    let θ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist
      (TauCeti.ComplexProjectiveSpace.mk n v) (TauCeti.ComplexProjectiveSpace.mk n w)
    have hθ0 : 0 ≤ θ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg _ _
    have hθpi : θ ≤ Real.pi / 2 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two _ _
    have hcos_θ : Real.cos θ = r := by
      rw [TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist, ← hr_eq]
    have hsin_θ : Real.sin θ = s := by
      rw [TauCeti.ComplexProjectiveSpace.sin_fubiniStudyDist,
        TauCeti.ComplexProjectiveSpace.chordalDist_def, ← hr_eq]
    let γ : ℝ → TauCeti.ComplexProjectiveSpace n :=
      fun t ↦ twoLevelGeodesicRay hv1 hu1 horth (t * θ)
    have hγ_cont : Continuous γ := by
      have heq : γ = fun t ↦ TauCeti.ComplexProjectiveSpace.ofNeZero
          (twoLevelGeodesicVec vE u (t * θ)) (twoLevelGeodesicVec_ne_zero hv1 hu1 horth (t * θ)) :=
        funext fun t ↦ twoLevelGeodesicRay_eq_ofNeZero hv1 hu1 horth (t * θ)
      rw [heq]
      refine TauCeti.ComplexProjectiveSpace.continuous_ofNeZero ?_ _
      have hc1 : Continuous fun t : ℝ ↦ (Real.cos (t * θ) : ℂ) • vE :=
        (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
          (continuous_id.mul continuous_const))).smul continuous_const
      have hc2 : Continuous fun t : ℝ ↦ (Real.sin (t * θ) : ℂ) • u :=
        (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
          (continuous_id.mul continuous_const))).smul continuous_const
      exact (hc1.add hc2).congr fun t ↦ (twoLevelGeodesicVec_def vE u (t * θ)).symm
    have hγ0 : γ 0 = TauCeti.ComplexProjectiveSpace.mk n v := by
      dsimp [γ]
      rw [zero_mul, twoLevelGeodesicRay_def]
      congr 1; ext1
      simp [twoLevelGeodesicVec_def, vE]
    have hγ1 : γ 1 = TauCeti.ComplexProjectiveSpace.mk n w := by
      have hw'_eq : twoLevelGeodesicVec vE u θ = w' := by
        rw [twoLevelGeodesicVec_def, hcos_θ, hsin_θ]
        simp only [u, smul_smul, mul_inv_cancel₀ hs_ne, one_smul, add_sub_cancel]
      dsimp [γ]
      rw [one_mul, twoLevelGeodesicRay_def,
        show TauCeti.ComplexProjectiveSpace.mk n w =
          TauCeti.ComplexProjectiveSpace.mk n (c • w) from
          (TauCeti.ComplexProjectiveSpace.mk_smul n c w).symm]
      congr 1; ext1
      simpa only [TauCeti.Sphere.coe_sphere_smul] using hw'_eq
    have hvar_fs :
        eVariationOn (TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj ∘ γ) (Icc 0 1) =
          ENNReal.ofReal θ := by
      refine le_antisymm ?_ ?_
      · refine iSup_le ?_
        rintro ⟨m, x, hx, hxs⟩
        dsimp only [Function.comp_apply]
        have hstep : ∀ i ∈ Finset.range m,
            edist (TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj (γ (x (i + 1))))
              (TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj (γ (x i))) =
              ENNReal.ofReal ((x (i + 1) - x i) * θ) := by
          intro i _
          have hxi : x i ≤ x (i + 1) := hx (Nat.le_succ i)
          have hdiff : x (i + 1) * θ - x i * θ ≤ Real.pi / 2 := by
            nlinarith [(hxs i).1, (hxs (i + 1)).2]
          rw [edist_dist, TauCeti.ComplexProjectiveSpace.dist_ofProj,
            TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm]
          dsimp [γ]
          rw [fubiniStudyDist_twoLevelGeodesicRay hv1 hu1 horth
            (mul_le_mul_of_nonneg_right hxi hθ0) hdiff]
          congr 1; ring
        rw [Finset.sum_congr rfl hstep, ← ENNReal.ofReal_sum_of_nonneg
          (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hx (Nat.le_succ i))) hθ0)]
        apply ENNReal.ofReal_le_ofReal
        have htel : ∑ i ∈ Finset.range m, (x (i + 1) - x i) * θ = (x m - x 0) * θ := by
          rw [← Finset.sum_mul, Finset.sum_range_sub]
        rw [htel]
        nlinarith [(hxs 0).1, (hxs m).2]
      · have hle := eVariationOn.edist_le
          (TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj ∘ γ)
          (s := Icc 0 1) (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        simpa only [Function.comp_apply, hγ0, hγ1, edist_dist,
          TauCeti.ComplexProjectiveSpace.dist_ofProj, θ] using hle
    refine ⟨γ, hγ_cont, hγ0, hγ1, ?_, hvar_fs⟩
    rw [eVariationOn_withBuresPure_eq_withFubiniStudy hγ_cont.continuousOn, hvar_fs]

/-- A curve `γ` on `[a, b]` minimizes pure-state Bures variational arc-length between `p` and `q`
if it is continuous on `[a, b]`, joins `p` to `q`, and has minimal Bures total variation among all
continuous curves on `[a, b]` joining `p` to `q`. -/
def IsMinimizingBuresCurve {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) (a b : ℝ)
    (γ : ℝ → TauCeti.ComplexProjectiveSpace n) : Prop :=
  ContinuousOn γ (Icc a b) ∧ γ a = p ∧ γ b = q ∧
    ∀ γ' : ℝ → TauCeti.ComplexProjectiveSpace n,
      ContinuousOn γ' (Icc a b) → γ' a = p → γ' b = q →
      eVariationOn (WithBuresPure.ofProj ∘ γ) (Icc a b) ≤
        eVariationOn (WithBuresPure.ofProj ∘ γ') (Icc a b)

/-- Definitional characterization of `IsMinimizingBuresCurve`. -/
theorem isMinimizingBuresCurve_def {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) (a b : ℝ)
    (γ : ℝ → TauCeti.ComplexProjectiveSpace n) :
    IsMinimizingBuresCurve p q a b γ ↔
      ContinuousOn γ (Icc a b) ∧ γ a = p ∧ γ b = q ∧
        ∀ γ' : ℝ → TauCeti.ComplexProjectiveSpace n,
          ContinuousOn γ' (Icc a b) → γ' a = p → γ' b = q →
          eVariationOn (WithBuresPure.ofProj ∘ γ) (Icc a b) ≤
            eVariationOn (WithBuresPure.ofProj ∘ γ') (Icc a b) := by
  unfold IsMinimizingBuresCurve; exact Iff.rfl

/-- A curve `γ` on `[a, b]` minimizes Fubini–Study variational arc-length between `p` and `q` if
it is continuous on `[a, b]`, joins `p` to `q`, and has minimal Fubini–Study total variation among
all continuous curves on `[a, b]` joining `p` to `q`. -/
def IsMinimizingFSCurve {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) (a b : ℝ)
    (γ : ℝ → TauCeti.ComplexProjectiveSpace n) : Prop :=
  ContinuousOn γ (Icc a b) ∧ γ a = p ∧ γ b = q ∧
    ∀ γ' : ℝ → TauCeti.ComplexProjectiveSpace n,
      ContinuousOn γ' (Icc a b) → γ' a = p → γ' b = q →
      eVariationOn (TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj ∘ γ) (Icc a b) ≤
        eVariationOn (TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj ∘ γ') (Icc a b)

/-- Definitional characterization of `IsMinimizingFSCurve`. -/
theorem isMinimizingFSCurve_def {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) (a b : ℝ)
    (γ : ℝ → TauCeti.ComplexProjectiveSpace n) :
    IsMinimizingFSCurve p q a b γ ↔
      ContinuousOn γ (Icc a b) ∧ γ a = p ∧ γ b = q ∧
        ∀ γ' : ℝ → TauCeti.ComplexProjectiveSpace n,
          ContinuousOn γ' (Icc a b) → γ' a = p → γ' b = q →
          eVariationOn (TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj ∘ γ) (Icc a b) ≤
            eVariationOn (TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj ∘ γ') (Icc a b) :=
  by unfold IsMinimizingFSCurve; exact Iff.rfl

/-- Minimizing curves for `buresDistPure` and `fubiniStudyDist` coincide identically on `[a, b]`. -/
theorem isMinimizingBuresCurve_iff_isMinimizingFSCurve {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) (a b : ℝ)
    (γ : ℝ → TauCeti.ComplexProjectiveSpace n) :
    IsMinimizingBuresCurve p q a b γ ↔ IsMinimizingFSCurve p q a b γ := by
  rw [isMinimizingBuresCurve_def, isMinimizingFSCurve_def]
  refine ⟨fun ⟨hcont, ha, hb, hmin⟩ ↦ ⟨hcont, ha, hb, fun γ' hcont' ha' hb' ↦ ?_⟩,
    fun ⟨hcont, ha, hb, hmin⟩ ↦ ⟨hcont, ha, hb, fun γ' hcont' ha' hb' ↦ ?_⟩⟩
  · rw [← eVariationOn_withBuresPure_eq_withFubiniStudy hcont,
      ← eVariationOn_withBuresPure_eq_withFubiniStudy hcont']
    exact hmin γ' hcont' ha' hb'
  · rw [eVariationOn_withBuresPure_eq_withFubiniStudy hcont,
      eVariationOn_withBuresPure_eq_withFubiniStudy hcont']
    exact hmin γ' hcont' ha' hb'

end BuresReparameterization

end Papers.arxiv_2603_00406
