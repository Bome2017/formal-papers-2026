module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Frédéric
   Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand Djiadeu Ngaha, Nozah Mba Frankel,
   "Geometric Dissipation Structures and the Koszul Form", arXiv:2609.30976,
   https://arxiv.org/abs/2609.30976. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.30976/README.md.
-/

public import PaperLib.Geometry.Symplectic.BiLagrangian
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_2609_30976.LiePreliminaries
public import TauCeti.Analysis.Calculus.DifferentialForm.Exact
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Complex.UnitDisc.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Preliminaries for Geometric Dissipation Structures and the Koszul Form

Under standard Lean axioms, this module formalizes the mathematical preliminaries in Section 2
(re-exporting Sections 2.1–2.3 from `Papers.«arxiv-2609.30976».LiePreliminaries` and formalizing
Sections 2.4–2.6 together with the `sl(2, ℝ)` basis and dual trace pairing from Section 3) of
Prosper Rosaire Mama Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand
Djiadeu Ngaha, and Nozah Mba Frankel, *"Geometric Dissipation Structures and the Koszul Form"*
(`arXiv:2609.30976v1`), directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* Lie algebras, coadjoint orbits & foliations (`def:1`–`def:7`, `prop:1`, `prop:2`, re-exported
  from `LiePreliminaries`): `lie_jacobi_identity`, `mem_sl_iff_trace_zero`, `finrank_sl_fin`,
  `soEntryEquiv`, `finrank_so`, `adjointRep_apply`, `coadjointRep_apply`, `coadjointOrbit`,
  `kksSymplecticForm_apply`, `souriauCocycleTensor`, `souriauMetric`,
  `foliation_exists_flatChart`, `actionOrbitFoliation`,
  `mulInvariantExp_mem_leaf_actionOrbitFoliation`.
* Hessian, Koszul, bi-Lagrangian & Libermann (`subsec:hessian_koszul`,
  `subsec:bilagrangian_webs`, `subsec:momentum_map`): `hessianBilinForm`, `IsHessianMetric`,
  `koszulOneForm`, `mextDerivₗ_koszulOneForm`, `biLagrangian_iff`, `momentMap_smul_eq_add_defect`,
  `libermannFoliation_iff_poissonClosed`.
* Poincaré half-plane, unit disc & Cayley transform (`sec:start`): `cayleyHalfPlaneToDisc`,
  `cayleyDiscToHalfPlane`, `cayleyEquiv`, `cayleyHomeomorph`, `cayley_metric_pullback_factor`,
  `cayley_metric_pullback`.
* `sl(2, ℝ)` basis & dual pairing (Section 3): `sl2BasisVec`, `sl2DualBasisVec`, `slTracePairing`,
  `sl2_bracket_zero_one`, `sl2_bracket_one_two`, `sl2_bracket_two_zero`, `sl2Basis`,
  `sl2CoordEquiv`, `sl2DualCoordEquiv`, `sl2MatrixDualEquiv`.

## Source correspondence

`Manuscript1.tex` (`arXiv:2609.30976v1`, Section 2 and Section 3 proof):
`\label{def:1}`, `\label{c}`, `\label{def:2}`, `\label{prop:1}`, `\label{def:3}`, `\label{def:4}`,
`\label{def:5}`, `\label{def:6}`, `\label{00}`, `\label{def:7}`, `\label{prop:2}`,
`\label{subsec:hessian_koszul}`, `\label{subsec:bilagrangian_webs}`, `\label{subsec:momentum_map}`,
Poincaré half-plane / unit disc / Cayley transform, and Section 3 `sl(2, ℝ)` basis/dual pairing.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_30976

open Bundle Complex Filter Function Matrix Module Set TauCeti Topology UpperHalfPlane
open scoped Complex.UnitDisc ContDiff Manifold Matrix.Norms.Operator UpperHalfPlane

/-! ### Section 2.4: Hessian structures, Koszul 1-form, bi-Lagrangian & Libermann foliations -/

section HessianAndSymplectic

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second Fréchet derivative of `Φ` at `β` packaged as a bilinear form on `E`
(`subsec:hessian_koszul`). -/
def hessianBilinForm (Φ : E → ℝ) (β : E) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun u v ↦ (fderiv ℝ (fun y ↦ fderiv ℝ Φ y) β u) v)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp]
theorem hessianBilinForm_apply (Φ : E → ℝ) (β u v : E) :
    hessianBilinForm Φ β u v = (fderiv ℝ (fun y ↦ fderiv ℝ Φ y) β u) v :=
  (rfl)

/-- A Hessian metric on an open subset `Ω ⊆ E` induced by a `C²` potential `Φ : E → ℝ` whose
Hessian bilinear form is positive definite at every point of `Ω` (`subsec:hessian_koszul`). -/
structure IsHessianMetric (Ω : Set E) (Φ : E → ℝ) : Prop where
  isOpen : IsOpen Ω
  contDiffOn : ContDiffOn ℝ 2 Φ Ω
  posDef : ∀ β ∈ Ω, (hessianBilinForm Φ β).toQuadraticMap.PosDef

/-- Symmetry of the Hessian bilinear form on `Ω` (`subsec:hessian_koszul`). -/
theorem IsHessianMetric.isSymm {Ω : Set E} {Φ : E → ℝ} (h : IsHessianMetric Ω Φ)
    {β : E} (hβ : β ∈ Ω) : (hessianBilinForm Φ β).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro u v
  exact ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hβ)).isSymmSndFDerivAt (by simp)).eq u v

/-- Strict positivity of the Hessian bilinear form on nonzero vectors (`subsec:hessian_koszul`). -/
theorem IsHessianMetric.pos_of_ne_zero {Ω : Set E} {Φ : E → ℝ} (h : IsHessianMetric Ω Φ)
    {β : E} (hβ : β ∈ Ω) {u : E} (hu : u ≠ 0) : 0 < hessianBilinForm Φ β u u :=
  h.posDef β hβ u hu

/-- Nondegeneracy of the Hessian bilinear form on `Ω` (`subsec:hessian_koszul`). -/
theorem IsHessianMetric.nondegenerate {Ω : Set E} {Φ : E → ℝ} (h : IsHessianMetric Ω Φ)
    {β : E} (hβ : β ∈ Ω) : (hessianBilinForm Φ β).Nondegenerate := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;>
    · by_contra hu0
      have hpos := h.pos_of_ne_zero hβ hu0
      have hzero := hu u
      linarith

/-- On `Ω`, the exterior derivative of the differential 1-form `dΦ` vanishes
(`subsec:hessian_koszul`). -/
theorem IsHessianMetric.extDeriv_differentialOneForm_eq_zero {Ω : Set E} {Φ : E → ℝ}
    (h : IsHessianMetric Ω Φ) {β : E} (hβ : β ∈ Ω) :
    _root_.extDeriv (TauCeti.differentialOneForm ℝ Φ) β = 0 :=
  TauCeti.extDeriv_differentialOneForm_apply_eq_zero
    ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hβ)).isSymmSndFDerivAt (by simp))

/-- The Koszul 1-form `dΦ` associated with a smooth potential `Φ` on a manifold `M`
(`subsec:hessian_koszul`). -/
def koszulOneForm {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) : TauCeti.SmoothForm I M ℝ 1 :=
  TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction Φ)

theorem koszulOneForm_def {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) :
    koszulOneForm Φ = TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction Φ) :=
  (rfl)

@[simp]
theorem koszulOneForm_apply {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (x : M) (v : TangentSpace I x) :
    (koszulOneForm Φ).1 x ![v] = mvfderiv I Φ x v := by
  rw [koszulOneForm_def, TauCeti.mextDerivₗ_zero_apply]
  simp only [TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply]

/-- The Koszul 1-form `dΦ` is closed (`d(dΦ) = 0`) (`subsec:hessian_koszul`). -/
@[simp]
theorem mextDerivₗ_koszulOneForm {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) : TauCeti.mextDerivₗ I 1 (koszulOneForm Φ) = 0 := by
  rw [koszulOneForm_def, ← LinearMap.comp_apply, TauCeti.mextDerivₗ_comp_mextDerivₗ,
    LinearMap.zero_apply]

/-- The Koszul 1-form `dΦ` is a closed 1-form (`subsec:hessian_koszul`). -/
theorem isClosed_koszulOneForm {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) : (koszulOneForm Φ).IsClosed :=
  (TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero (koszulOneForm Φ)).2
    (mextDerivₗ_koszulOneForm Φ)

end Hessian

section BiLagrangianMomentLibermann

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Characterization of a bi-Lagrangian web `(F₁, F₂)` (`subsec:bilagrangian_webs`). -/
theorem biLagrangian_iff {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M] [IsManifold I (n₂ + 1) M]
    {k₁ k₂ : ℕ} {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (F₁ : TauCeti.Foliation I n₁ M k₁) (F₂ : TauCeti.Foliation I n₂ M k₂) :
    SymplecticGeometry.IsBiLagrangian hσ F₁ F₂ ↔
      SymplecticGeometry.IsLagrangianFoliation hσ F₁ ∧
        SymplecticGeometry.IsLagrangianFoliation hσ F₂ ∧
        ∀ x : M, IsCompl (F₁.distribution x) (F₂.distribution x) :=
  SymplecticGeometry.isBiLagrangian_iff hσ F₁ F₂

/-- First foliation of a bi-Lagrangian web is Libermann (`subsec:bilagrangian_webs`). -/
theorem biLagrangian_isLibermann₁ {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M]
    [IsManifold I (n₂ + 1) M] {k₁ k₂ : ℕ} {σ : TauCeti.SmoothTwoForm I M}
    {hσ : σ.IsNondegenerate} {F₁ : TauCeti.Foliation I n₁ M k₁}
    {F₂ : TauCeti.Foliation I n₂ M k₂} (h : SymplecticGeometry.IsBiLagrangian hσ F₁ F₂) :
    SymplecticGeometry.IsLibermannFoliation hσ F₁ :=
  h.isLibermannFoliation₁

/-- Second foliation of a bi-Lagrangian web is Libermann (`subsec:bilagrangian_webs`). -/
theorem biLagrangian_isLibermann₂ {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M]
    [IsManifold I (n₂ + 1) M] {k₁ k₂ : ℕ} {σ : TauCeti.SmoothTwoForm I M}
    {hσ : σ.IsNondegenerate} {F₁ : TauCeti.Foliation I n₁ M k₁}
    {F₂ : TauCeti.Foliation I n₂ M k₂} (h : SymplecticGeometry.IsBiLagrangian hσ F₁ F₂) :
    SymplecticGeometry.IsLibermannFoliation hσ F₂ :=
  h.isLibermannFoliation₂

/-- Equal ranks in a bi-Lagrangian web (`subsec:bilagrangian_webs`). -/
theorem biLagrangian_finrank_eq [Nonempty M] [FiniteDimensional ℝ E] {n₁ n₂ : ℕ∞ω}
    [IsManifold I (n₁ + 1) M] [IsManifold I (n₂ + 1) M] {k₁ k₂ : ℕ}
    {σ : TauCeti.SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {F₁ : TauCeti.Foliation I n₁ M k₁} {F₂ : TauCeti.Foliation I n₂ M k₂}
    (h : SymplecticGeometry.IsBiLagrangian hσ F₁ F₂) :
    k₁ = k₂ ∧ 2 * k₁ = Module.finrank ℝ E :=
  h.finrank_eq

/-- Definition of a moment map `ι_{X_M} σ = d⟨J, X⟩` (`subsec:momentum_map`). -/
theorem momentMap_iff {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (σ : TauCeti.SmoothTwoForm I M) (a : TauCeti.InfinitesimalAction 𝔤 I M)
    (μ : M → Dual ℝ 𝔤) :
    σ.IsMomentMap a μ ↔
      ∀ Z : 𝔤, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ μ x Z) ∧
        σ.IsHamiltonianVectorField (fun x ↦ μ x Z) (a Z) :=
  σ.isMomentMap_iff

/-- Affine transformation law `J(g · x) = Ad*_g(J(x)) + θ(g)` (`subsec:momentum_map`). -/
theorem momentMap_smul_eq_add_defect {EG HG : Type*} [NormedAddCommGroup EG]
    [NormedSpace ℝ EG] [CompleteSpace EG] [CompleteSpace E] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
    [Group G] [LieGroup IG ∞ G]
    [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul IG I ∞ G M]
    {σ : TauCeti.SmoothTwoForm I M} {μ : M → Dual ℝ (GroupLieAlgebra IG G)}
    (h : σ.IsMomentMap (TauCeti.InfinitesimalAction.fundamental IG G I M) μ)
    {g : G}
    (hg : TauCeti.SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    (x x₀ : M) :
    μ (g • x) =
      TauCeti.Lie.coadjointRepresentation ℝ IG G g (μ x) + TauCeti.momentDefect μ g x₀ :=
  h.apply_smul_eq_add_momentDefect hg x x₀

/-- A foliation on a symplectic manifold is Libermann iff first integrals on every open set are
closed under the Poisson bracket (`subsec:momentum_map`). -/
theorem libermannFoliation_iff_poissonClosed [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [IsManifold I (∞ + 1) M] {k : ℕ}
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (hclosed : σ.IsClosed)
    (F : TauCeti.Foliation I ∞ M k) :
    SymplecticGeometry.IsLibermannFoliation hσ F ↔
      ∀ (U : Set M), IsOpen U → ∀ {f g : M → ℝ},
        ContMDiffOn I 𝓘(ℝ) ∞ f U → ContMDiffOn I 𝓘(ℝ) ∞ g U →
        F.IsLeafwiseConstantOn f U → F.IsLeafwiseConstantOn g U →
        F.IsLeafwiseConstantOn (σ.poissonBracket f g) U :=
  SymplecticGeometry.isLibermannFoliation_iff hσ hclosed F

end BiLagrangianMomentLibermann

end HessianAndSymplectic

/-! ### Section 2.5: Poincaré half-plane `ℍ`, unit disc `𝔻`, and Cayley transform -/

section CayleyTransform

/-- Complex Cayley transform `z ↦ (z - i) / (z + i)`. -/
def cayleyMap (z : ℂ) : ℂ :=
  (z - Complex.I) / (z + Complex.I)

@[simp]
theorem cayleyMap_apply (z : ℂ) : cayleyMap z = (z - Complex.I) / (z + Complex.I) :=
  (rfl)

/-- Inverse complex Cayley transform `w ↦ i (1 + w) / (1 - w)`. -/
def invCayleyMap (w : ℂ) : ℂ :=
  Complex.I * (1 + w) / (1 - w)

@[simp]
theorem invCayleyMap_apply (w : ℂ) : invCayleyMap w = Complex.I * (1 + w) / (1 - w) :=
  (rfl)

/-- The Cayley transform from the Poincaré upper half-plane `ℍ` to the unit disc `𝔻`. -/
def cayleyHalfPlaneToDisc (z : ℍ) : 𝔻 :=
  Complex.UnitDisc.mk (cayleyMap (z : ℂ)) <| by
    simpa [Metric.mem_ball, Complex.dist_eq] using
      TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo z.im_pos

@[simp]
theorem coe_cayleyHalfPlaneToDisc (z : ℍ) :
    (cayleyHalfPlaneToDisc z : ℂ) = cayleyMap (z : ℂ) :=
  (rfl)

/-- The inverse Cayley transform from the Poincaré unit disc `𝔻` to the upper half-plane `ℍ`. -/
def cayleyDiscToHalfPlane (w : 𝔻) : ℍ :=
  ⟨invCayleyMap (w : ℂ), TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo w.2⟩

@[simp]
theorem coe_cayleyDiscToHalfPlane (w : 𝔻) :
    (cayleyDiscToHalfPlane w : ℂ) = invCayleyMap (w : ℂ) :=
  (rfl)

@[simp]
theorem cayleyDiscToHalfPlane_cayleyHalfPlaneToDisc (z : ℍ) :
    cayleyDiscToHalfPlane (cayleyHalfPlaneToDisc z) = z := by
  apply UpperHalfPlane.ext
  have hz : (z : ℂ) + Complex.I ≠ 0 :=
    TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt z.im_pos)
  simpa using TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hz

@[simp]
theorem cayleyHalfPlaneToDisc_cayleyDiscToHalfPlane (w : 𝔻) :
    cayleyHalfPlaneToDisc (cayleyDiscToHalfPlane w) = w := by
  apply Complex.UnitDisc.coe_injective
  have hden : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Complex.UnitDisc.coe_ne_one w).symm
  have hden' : Complex.I * (1 + (w : ℂ)) / (1 - w) + Complex.I ≠ 0 := by
    have hcalc : Complex.I * (1 + (w : ℂ)) / (1 - w) + Complex.I = 2 * Complex.I / (1 - w) := by
      field_simp; ring
    rw [hcalc]
    exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hden
  simpa [cayleyMap, invCayleyMap] using by field_simp; ring

/-- The Cayley transform as a bijection `ℍ ≃ 𝔻`. -/
def cayleyEquiv : ℍ ≃ 𝔻 where
  toFun := cayleyHalfPlaneToDisc
  invFun := cayleyDiscToHalfPlane
  left_inv := cayleyDiscToHalfPlane_cayleyHalfPlaneToDisc
  right_inv := cayleyHalfPlaneToDisc_cayleyDiscToHalfPlane

@[simp]
theorem cayleyEquiv_apply (z : ℍ) : cayleyEquiv z = cayleyHalfPlaneToDisc z :=
  (rfl)

@[simp]
theorem cayleyEquiv_symm_apply (w : 𝔻) : cayleyEquiv.symm w = cayleyDiscToHalfPlane w :=
  (rfl)

/-- The Cayley transform as a homeomorphism `ℍ ≃ₜ 𝔻`. -/
def cayleyHomeomorph : ℍ ≃ₜ 𝔻 where
  toEquiv := cayleyEquiv
  continuous_toFun := by
    rw [Complex.UnitDisc.isEmbedding_coe.continuous_iff]
    exact (UpperHalfPlane.continuous_coe.sub continuous_const).div
      (UpperHalfPlane.continuous_coe.add continuous_const) fun z ↦
      TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt z.im_pos)
  continuous_invFun := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    exact (continuous_const.mul (continuous_const.add Complex.UnitDisc.continuous_coe)).div
      (continuous_const.sub Complex.UnitDisc.continuous_coe) fun w ↦
      sub_ne_zero.mpr (Complex.UnitDisc.coe_ne_one w).symm

@[simp]
theorem cayleyHomeomorph_apply (z : ℍ) : cayleyHomeomorph z = cayleyHalfPlaneToDisc z :=
  (rfl)

@[simp]
theorem cayleyHomeomorph_symm_apply (w : 𝔻) :
    cayleyHomeomorph.symm w = cayleyDiscToHalfPlane w :=
  (rfl)

/-- Complex derivative of `cayleyMap` on `ℍ`. -/
theorem hasDerivAt_cayleyMap (z : ℍ) :
    HasDerivAt cayleyMap (2 * Complex.I / ((z : ℂ) + Complex.I) ^ 2) (z : ℂ) := by
  have hz : (z : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt z.im_pos)
  refine (((hasDerivAt_id (z : ℂ)).sub_const Complex.I).div
    ((hasDerivAt_id (z : ℂ)).add_const Complex.I) hz).congr_deriv ?_
  simp only [id]
  field_simp; ring

@[simp]
theorem deriv_cayleyMap (z : ℍ) :
    deriv cayleyMap (z : ℂ) = 2 * Complex.I / ((z : ℂ) + Complex.I) ^ 2 :=
  (hasDerivAt_cayleyMap z).deriv

/-- Exact identity for `1 - |c(z)|^2` on `ℍ`. -/
theorem norm_cayleyHalfPlaneToDisc_sq_sub (z : ℍ) :
    1 - ‖(cayleyHalfPlaneToDisc z : ℂ)‖ ^ 2 = 4 * z.im / ‖(z : ℂ) + Complex.I‖ ^ 2 := by
  have hz : (z : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt z.im_pos)
  have hnorm_sq : ‖(z : ℂ) + Complex.I‖ ^ 2 = ‖(z : ℂ) - Complex.I‖ ^ 2 + 4 * z.im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im]
    ring
  rw [coe_cayleyHalfPlaneToDisc, cayleyMap_apply, norm_div, div_pow]
  have hden : ‖(z : ℂ) + Complex.I‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  field_simp; linarith

/-- Conformal metric pullback factor confirming `ds^2_ℍ = cayley^*(ds^2_𝔻)`. -/
theorem cayley_metric_pullback_factor (z : ℍ) :
    4 * ‖deriv cayleyMap (z : ℂ)‖ ^ 2 / (1 - ‖(cayleyHalfPlaneToDisc z : ℂ)‖ ^ 2) ^ 2 =
      1 / z.im ^ 2 := by
  have hz : (z : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt z.im_pos)
  have hden_pos : 0 < ‖(z : ℂ) + Complex.I‖ := norm_pos_iff.2 hz
  have him_ne : z.im ≠ 0 := z.im_ne_zero
  rw [deriv_cayleyMap, norm_cayleyHalfPlaneToDisc_sq_sub, norm_div, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, norm_pow]
  field_simp; ring

/-- Pointwise pullback of the Poincaré disc Riemannian metric on tangent vectors `v : ℂ`. -/
theorem cayley_metric_pullback (z : ℍ) (v : ℂ) :
    4 * ‖deriv cayleyMap (z : ℂ) * v‖ ^ 2 / (1 - ‖(cayleyHalfPlaneToDisc z : ℂ)‖ ^ 2) ^ 2 =
      ‖v‖ ^ 2 / z.im ^ 2 := by
  rw [norm_mul, mul_pow, ← mul_assoc, mul_div_right_comm, cayley_metric_pullback_factor]
  ring

end CayleyTransform

/-! ### Section 2.6: `sl(2, ℝ)` basis, dual basis, and trace pairing -/

section Sl2Basis

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Explicit `2 × 2` real matrix builder avoiding `!![...]` under `module`. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

@[simp]
theorem mat2_apply_00 (a b c d : ℝ) : mat2 a b c d 0 0 = a := (rfl)
@[simp]
theorem mat2_apply_01 (a b c d : ℝ) : mat2 a b c d 0 1 = b := (rfl)
@[simp]
theorem mat2_apply_10 (a b c d : ℝ) : mat2 a b c d 1 0 = c := (rfl)
@[simp]
theorem mat2_apply_11 (a b c d : ℝ) : mat2 a b c d 1 1 = d := (rfl)

/-- Basis matrices `α₁, α₂, α₃` of `sl(2, ℝ)` from Section 3. -/
def sl2BasisMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => mat2 0 1 (-1) 0
  | 1 => mat2 1 0 0 (-1)
  | 2 => mat2 0 1 1 0

@[simp] theorem sl2BasisMat_zero : sl2BasisMat 0 = mat2 0 1 (-1) 0 := (rfl)
@[simp] theorem sl2BasisMat_one : sl2BasisMat 1 = mat2 1 0 0 (-1) := (rfl)
@[simp] theorem sl2BasisMat_two : sl2BasisMat 2 = mat2 0 1 1 0 := (rfl)

theorem sl2BasisMat_mem_sl (i : Fin 3) :
    sl2BasisMat i ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := by
  rw [LieAlgebra.SpecialLinear.mem_sl_iff]
  fin_cases i <;> simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

/-- Basis vectors `α₁, α₂, α₃` in `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`. -/
def sl2BasisVec (i : Fin 3) : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  ⟨sl2BasisMat i, sl2BasisMat_mem_sl i⟩

@[simp]
theorem coe_sl2BasisVec (i : Fin 3) :
    (sl2BasisVec i : Matrix (Fin 2) (Fin 2) ℝ) = sl2BasisMat i :=
  (rfl)

/-- Normalized Killing / trace pairing `⟨A, B⟩ = (1/2) Tr(AB)` on `sl(2, ℝ)`. -/
def slTracePairing (A B : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) : ℝ :=
  (2⁻¹ : ℝ) * (A.1 * B.1).trace

theorem slTracePairing_def (A B : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    slTracePairing A B = (2⁻¹ : ℝ) * (A.1 * B.1).trace :=
  (rfl)

/-- The normalized trace pairing packaged as a bilinear form on `sl(2, ℝ)`. -/
def slTracePairingBilin : LinearMap.BilinForm ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  LinearMap.mk₂ ℝ slTracePairing
    (fun _ _ _ ↦ by simp [slTracePairing, Matrix.add_mul, Matrix.trace_add, mul_add])
    (fun _ _ _ ↦ by simp [slTracePairing, Matrix.trace_smul]; ring)
    (fun _ _ _ ↦ by simp [slTracePairing, Matrix.trace_add, mul_add])
    (fun _ _ _ ↦ by simp [slTracePairing, Matrix.trace_smul]; ring)

@[simp]
theorem slTracePairingBilin_apply (A B : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    slTracePairingBilin A B = slTracePairing A B :=
  (rfl)

theorem slTracePairing_comm (A B : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    slTracePairing A B = slTracePairing B A := by
  simp only [slTracePairing, Matrix.trace_mul_comm A.1 B.1]

theorem slTracePairingBilin_isSymm : slTracePairingBilin.IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  exact slTracePairing_comm

theorem slTracePairing_ad_invariant (X Y Z : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    slTracePairing ⁅X, Y⁆ Z = slTracePairing X ⁅Y, Z⁆ := by
  simp only [slTracePairing, LieAlgebra.SpecialLinear.sl_bracket, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.mul_assoc]
  have h : (Y.1 * (X.1 * Z.1)).trace = (X.1 * (Z.1 * Y.1)).trace := by
    rw [Matrix.trace_mul_comm Y.1 (X.1 * Z.1), Matrix.mul_assoc]
  linarith

/-- Dual basis matrices `α₁*, α₂*, α₃*` of `sl(2, ℝ)` from Section 3. -/
def sl2DualBasisMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => mat2 0 (-1) 1 0
  | 1 => mat2 1 0 0 (-1)
  | 2 => mat2 0 1 1 0

@[simp] theorem sl2DualBasisMat_zero : sl2DualBasisMat 0 = mat2 0 (-1) 1 0 := (rfl)
@[simp] theorem sl2DualBasisMat_one : sl2DualBasisMat 1 = mat2 1 0 0 (-1) := (rfl)
@[simp] theorem sl2DualBasisMat_two : sl2DualBasisMat 2 = mat2 0 1 1 0 := (rfl)

theorem sl2DualBasisMat_mem_sl (i : Fin 3) :
    sl2DualBasisMat i ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := by
  rw [LieAlgebra.SpecialLinear.mem_sl_iff]
  fin_cases i <;> simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

/-- Dual basis vectors `α₁*, α₂*, α₃*` in `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`. -/
def sl2DualBasisVec (i : Fin 3) : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  ⟨sl2DualBasisMat i, sl2DualBasisMat_mem_sl i⟩

@[simp]
theorem coe_sl2DualBasisVec (i : Fin 3) :
    (sl2DualBasisVec i : Matrix (Fin 2) (Fin 2) ℝ) = sl2DualBasisMat i :=
  (rfl)

/-- Biorthogonality `⟨α_i, α_j*⟩ = δ_{ij}` under `slTracePairing`. -/
@[simp]
theorem slTracePairing_sl2BasisVec_sl2DualBasisVec (i j : Fin 3) :
    slTracePairing (sl2BasisVec i) (sl2DualBasisVec j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [slTracePairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Bracket `⁅α₁, α₂⁆ = -2 • α₃`. -/
theorem sl2_bracket_zero_one :
    ⁅sl2BasisVec 0, sl2BasisVec 1⁆ = (-2 : ℝ) • sl2BasisVec 2 := by
  apply Subtype.ext; rw [LieAlgebra.SpecialLinear.sl_bracket]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Bracket `⁅α₂, α₃⁆ = 2 • α₁`. -/
theorem sl2_bracket_one_two :
    ⁅sl2BasisVec 1, sl2BasisVec 2⁆ = (2 : ℝ) • sl2BasisVec 0 := by
  apply Subtype.ext; rw [LieAlgebra.SpecialLinear.sl_bracket]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Bracket `⁅α₃, α₁⁆ = -2 • α₂`. -/
theorem sl2_bracket_two_zero :
    ⁅sl2BasisVec 2, sl2BasisVec 0⁆ = (-2 : ℝ) • sl2BasisVec 1 := by
  apply Subtype.ext; rw [LieAlgebra.SpecialLinear.sl_bracket]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Expansion of any `A ∈ sl(2, ℝ)` in `sl2BasisVec` via the dual trace pairing. -/
theorem sl2_eq_sum_dualPairing (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    A = ∑ i : Fin 3, slTracePairing A (sl2DualBasisVec i) • sl2BasisVec i := by
  have htr : A.1 0 0 + A.1 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using
      LieAlgebra.SpecialLinear.mem_sl_iff.mp A.property
  have h0 : slTracePairing A (sl2DualBasisVec 0) = (A.1 0 1 - A.1 1 0) / 2 := by
    simp [slTracePairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h1 : slTracePairing A (sl2DualBasisVec 1) = A.1 0 0 := by
    simp [slTracePairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    linarith
  have h2 : slTracePairing A (sl2DualBasisVec 2) = (A.1 0 1 + A.1 1 0) / 2 := by
    simp [slTracePairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  apply Subtype.ext; ext i j
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2] <;> linarith

/-- Expansion of any `B ∈ sl(2, ℝ)` in `sl2DualBasisVec` via the basis trace pairing. -/
theorem sl2_eq_sum_basisPairing (B : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    B = ∑ i : Fin 3, slTracePairing (sl2BasisVec i) B • sl2DualBasisVec i := by
  have htr : B.1 0 0 + B.1 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using
      LieAlgebra.SpecialLinear.mem_sl_iff.mp B.property
  have h0 : slTracePairing (sl2BasisVec 0) B = (B.1 1 0 - B.1 0 1) / 2 := by
    simp [slTracePairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h1 : slTracePairing (sl2BasisVec 1) B = B.1 0 0 := by
    simp [slTracePairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    linarith
  have h2 : slTracePairing (sl2BasisVec 2) B = (B.1 0 1 + B.1 1 0) / 2 := by
    simp [slTracePairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  apply Subtype.ext; ext i j
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2] <;> linarith

/-- Nondegeneracy of the normalized trace pairing on `sl(2, ℝ)`. -/
theorem slTracePairingBilin_nondegenerate : slTracePairingBilin.Nondegenerate := by
  refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_⟩
  · rw [sl2_eq_sum_dualPairing A]
    simp only [slTracePairingBilin_apply] at hA
    simp [hA]
  · rw [sl2_eq_sum_basisPairing B]
    simp only [slTracePairingBilin_apply] at hB
    simp [hB]

/-- Linear independence of `sl2BasisVec`. -/
theorem linearIndependent_sl2BasisVec : LinearIndependent ℝ sl2BasisVec := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro c₁ c₂ h
  funext j
  have h' := congrArg (fun X ↦ slTracePairing X (sl2DualBasisVec j)) h
  simp only [Fintype.linearCombination_apply, ← slTracePairingBilin_apply, map_sum, map_smul] at h'
  simpa [slTracePairingBilin_apply, Finset.sum_ite_eq'] using h'

/-- Linear independence of `sl2DualBasisVec`. -/
theorem linearIndependent_sl2DualBasisVec : LinearIndependent ℝ sl2DualBasisVec := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro c₁ c₂ h
  funext i
  have h' := congrArg (fun X ↦ slTracePairing (sl2BasisVec i) X) h
  simp only [Fintype.linearCombination_apply, ← slTracePairingBilin_apply, map_sum, map_smul] at h'
  simpa [slTracePairingBilin_apply, Finset.sum_ite_eq'] using h'

/-- The canonical basis `(α₁, α₂, α₃)` of `sl(2, ℝ)`. -/
def sl2Basis : Basis (Fin 3) ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  Basis.mk linearIndependent_sl2BasisVec fun A _ ↦ by
    rw [sl2_eq_sum_dualPairing A]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

@[simp]
theorem sl2Basis_apply (i : Fin 3) : sl2Basis i = sl2BasisVec i := by
  simp [sl2Basis]

@[simp]
theorem sl2Basis_repr_apply (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) (i : Fin 3) :
    sl2Basis.repr A i = slTracePairing A (sl2DualBasisVec i) := by
  have h := congrArg (fun B ↦ sl2Basis.repr B i) (sl2_eq_sum_dualPairing A)
  rw [h, map_sum]
  simp [← sl2Basis_apply, Finsupp.single_apply]

/-- The dual basis `(α₁*, α₂*, α₃*)` of `sl(2, ℝ)`. -/
def sl2DualBasis : Basis (Fin 3) ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  Basis.mk linearIndependent_sl2DualBasisVec fun B _ ↦ by
    rw [sl2_eq_sum_basisPairing B]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

@[simp]
theorem sl2DualBasis_apply (i : Fin 3) : sl2DualBasis i = sl2DualBasisVec i := by
  simp [sl2DualBasis]

@[simp]
theorem sl2DualBasis_repr_apply (B : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) (i : Fin 3) :
    sl2DualBasis.repr B i = slTracePairing (sl2BasisVec i) B := by
  have h := congrArg (fun C ↦ sl2DualBasis.repr C i) (sl2_eq_sum_basisPairing B)
  rw [h, map_sum]
  simp [← sl2DualBasis_apply, Finsupp.single_apply]

/-- Coordinate equivalence `sl(2, ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)` with respect to `(α₁, α₂, α₃)`. -/
def sl2CoordEquiv : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  sl2Basis.equivFun

@[simp]
theorem sl2CoordEquiv_apply (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) (i : Fin 3) :
    sl2CoordEquiv A i = slTracePairing A (sl2DualBasisVec i) := by
  simp [sl2CoordEquiv]

@[simp]
theorem sl2CoordEquiv_symm_apply (x : Fin 3 → ℝ) :
    sl2CoordEquiv.symm x = ∑ i : Fin 3, x i • sl2BasisVec i := by
  simp [sl2CoordEquiv, Basis.equivFun_symm_apply]

/-- Dual coordinate equivalence `sl(2, ℝ)* ≃ₗ[ℝ] (Fin 3 → ℝ)` via `(α₁, α₂, α₃)`. -/
def sl2DualCoordEquiv :
    Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun ξ i := ξ (sl2BasisVec i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ∑ i : Fin 3, x i • (sl2Basis.coord i)
  left_inv ξ := by
    ext A
    conv_rhs => rw [sl2_eq_sum_dualPairing A]
    simp [map_sum, map_smul, Finset.sum_apply, Basis.coord_apply, smul_eq_mul, mul_comm]
  right_inv x := by
    funext j
    simp [Finset.sum_apply, Basis.coord_apply, ← sl2Basis_apply, Finsupp.single_apply]

@[simp]
theorem sl2DualCoordEquiv_apply (ξ : Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))
    (i : Fin 3) : sl2DualCoordEquiv ξ i = ξ (sl2BasisVec i) :=
  (rfl)

@[simp]
theorem sl2DualCoordEquiv_symm_apply (x : Fin 3 → ℝ)
    (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    sl2DualCoordEquiv.symm x A = ∑ i : Fin 3, x i * slTracePairing A (sl2DualBasisVec i) := by
  simp [sl2DualCoordEquiv, Finset.sum_apply, Basis.coord_apply, smul_eq_mul]

/-- Matrix identification `sl(2, ℝ)* ≃ₗ[ℝ] sl(2, ℝ)` via the normalized trace pairing:
`ξ ↦ ∑ i, ξ (α_i) • α_i*`. -/
def sl2MatrixDualEquiv :
    Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ≃ₗ[ℝ]
      LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  (slTracePairingBilin.toDual slTracePairingBilin_nondegenerate).symm

@[simp]
theorem slTracePairing_sl2MatrixDualEquiv
    (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    (ξ : Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) :
    slTracePairing A (sl2MatrixDualEquiv ξ) = ξ A := by
  rw [slTracePairing_comm, ← slTracePairingBilin_apply]
  exact LinearMap.BilinForm.apply_toDual_symm_apply ξ A

@[simp]
theorem sl2MatrixDualEquiv_symm_apply
    (A B : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    sl2MatrixDualEquiv.symm B A = slTracePairing B A :=
  (rfl)

theorem sl2MatrixDualEquiv_apply (ξ : Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) :
    sl2MatrixDualEquiv ξ = ∑ i : Fin 3, ξ (sl2BasisVec i) • sl2DualBasisVec i := by
  apply sl2MatrixDualEquiv.symm.injective
  ext A
  rw [sl2MatrixDualEquiv.symm_apply_apply, sl2MatrixDualEquiv_symm_apply, slTracePairing_comm,
    ← slTracePairingBilin_apply, map_sum]
  conv_lhs => rw [sl2_eq_sum_dualPairing A]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

end Sl2Basis

end Papers.arxiv_2609_30976
