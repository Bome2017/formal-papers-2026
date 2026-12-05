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

public import PaperLib.Geometry.Symplectic.ParaKahler
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2609_30976.KoszulLegendre
public import Papers.arxiv_2609_30976.UpperHalfPlaneMomentMap

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Para-Kähler Berezin Quantization, Gaussian Normalization, and Section 6 Refutations

Under standard Lean axioms, this module formalizes Section 6 (`\label{sec6}`, Theorem
`\label{thm:berezin_koszul}`, lines 1085–1310) of Prosper Rosaire Mama Assandje, Frédéric
Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand Djiadeu Ngaha, and Nozah Mba Frankel,
*"Geometric Dissipation Structures and the Koszul Form"* (`arXiv:2609.30976v1`).

## Main declarations

* Para-Kähler and bi-Lagrangian structure on `(ℍ, ω_ℍ)`:
  `poincareSplitComplexCLM`, `poincareSplitComplex`, `isParaHermitianForm_poincare`,
  `splitNijenhuis_poincareSplitComplex`, `isParaKahler_poincare`, `poincareVerticalFoliation`,
  `poincareHorizontalFoliation`, `isBiLagrangian_poincare`.
* Para-holomorphic condition and non-vacuity:
  `IsParaHolomorphic`, `isParaHolomorphic_iff_indep_re`, `standingHypotheses_berezin_inhabited`.
* Refutation of the literal para-Hilbert space `ℋ_k(ℍ)` and reproducing kernel asymptotic:
  `sl2ConeQuad_upperHalfPlaneMomentMatrix`, `berezinWeight`, `berezinWeight_eq_const`,
  `InBerezinParaHilbert`, `berezinParaHilbert_eq_zero`,
  `not_exists_nonzero_inBerezinParaHilbert`, `berezinReproducingKernel_eq_zero`,
  `not_berezin_reproducing_kernel_asymptotic`.
* Fisher–Souriau Taylor expansion, exact 3D Gaussian normalization, and determinant-exponent
  disproofs: `hessianBilinForm_koszulPotential_eq_dotProduct`,
  `hessianBilinForm_neg_koszulPotential_eq_dotProduct`, `koszulPotential_taylor_secondOrder`,
  `fisherSouriauMatrix_isHermitian`, `fisherSouriauMatrix_posDef`, `gaussian_integral_posDef`,
  `fisherSouriau_gaussian_integral`, `fisherSouriau_gaussian_integral_inv`,
  `fisherSouriau_gaussian_integral_inv_closedForm`,
  `fisherSouriau_gaussian_integral_ne_claimed_eq32`,
  `fisherSouriau_gaussian_integral_inv_ne_claimed_eq33`.
* Headline summaries: `poincareHalfPlane_paraKahler_and_berezin_refutation`,
  `fisherSouriau_gaussian_normalization`.

## Source correspondence & errata

`Manuscript1.tex` (`arXiv:2609.30976v1`, Section 6 `\label{thm:berezin_koszul}`). The
para-Kähler structure, bi-Lagrangian vertical/horizontal foliations, para-holomorphic constraint
`∂f/∂x = 0`, second-order Taylor expansion of `Φ`, positive-definite Fisher–Souriau metric
`I₊(β) = -Hess Φ(β)`, and exact 3D Gaussian normalization integral are proved faithfully.
Compiling disproof theorems refute three literal claims: (1) on `ℍ`, `q(J(z)) ≡ 4` makes
`e^{-k Φ(J(z))}` a positive constant so `ℋ_k(ℍ) = {0}` and `K_k(z, z̄) = 0`, (2) `det(Hess Φ) < 0`
on `Ω`, and (3) the determinant exponents in the Gaussian integral and its reciprocal are `-1/2`
and `+1/2`, opposite to the `+1/2` and `-1/2` printed in Equations (32)–(33).
-/

public section
noncomputable section
namespace Papers.arxiv_2609_30976

open Asymptotics Bundle FiberBundle Filter Function Matrix MeasureTheory Module Set
  SymplecticGeometry TauCeti Topology VectorField
open scoped ContDiff ENNReal Manifold Matrix Matrix.Norms.Operator MatrixGroups NNReal Topology
  UpperHalfPlane

attribute [local instance] Matrix.linftyOpTopologicalSpace
local notation "sl2R" => LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

/-! ### 1. Para-Kähler and bi-Lagrangian structure on `(ℍ, ω_ℍ)` -/

/-- Pointwise split-complex operator `J(u) = -u.re + i u.im` on `ℂ` (`J(∂_x) = -∂_x`,
`J(∂_y) = ∂_y`). -/
def poincareSplitComplexCLM : ℂ →L[ℝ] ℂ :=
  -(Complex.ofRealCLM.comp Complex.reCLM) +
    Complex.I • (Complex.ofRealCLM.comp Complex.imCLM)

theorem poincareSplitComplexCLM_def :
    poincareSplitComplexCLM =
      -(Complex.ofRealCLM.comp Complex.reCLM) +
        Complex.I • (Complex.ofRealCLM.comp Complex.imCLM) := (rfl)

@[simp] theorem poincareSplitComplexCLM_apply (u : ℂ) :
    poincareSplitComplexCLM u = (-u.re : ℂ) + Complex.I * (u.im : ℂ) := by
  simp [poincareSplitComplexCLM_def, smul_eq_mul]

theorem poincareSplitComplexCLM_re (u : ℂ) : (poincareSplitComplexCLM u).re = -u.re := by simp
theorem poincareSplitComplexCLM_im (u : ℂ) : (poincareSplitComplexCLM u).im = u.im := by simp
theorem poincareSplitComplexCLM_one : poincareSplitComplexCLM 1 = -1 := by simp
theorem poincareSplitComplexCLM_I : poincareSplitComplexCLM Complex.I = Complex.I := by simp

theorem poincareSplitComplexCLM_apply_apply (u : ℂ) :
    poincareSplitComplexCLM (poincareSplitComplexCLM u) = u :=
  Complex.ext (by simp) (by simp)

private def constVF (v : ℂ) (z : ℍ) : TangentSpace 𝓘(ℝ, ℂ) z := v
private def constModelVF (v : ℂ) (w : ℂ) : TangentSpace 𝓘(ℝ, ℂ) w := v

private theorem mpullback_const_uhp (v : ℂ) :
    VectorField.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℍ → ℂ) (constModelVF v) = constVF v := by
  funext z; rw [VectorField.mpullback_apply, mfderiv_coe_real]
  change (ContinuousLinearMap.id ℝ ℂ).inverse v = v
  rw [ContinuousLinearMap.inverse_id]; rfl

private theorem contMDiff_const_tangent_uhp (v : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun z : ℍ ↦ (⟨z, constVF v z⟩ : TangentBundle 𝓘(ℝ, ℂ) ℍ)) := by
  rw [show (fun z : ℍ ↦ (⟨z, constVF v z⟩ : TangentBundle 𝓘(ℝ, ℂ) ℍ)) =
      fun z : ℍ ↦ ⟨z, VectorField.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℍ → ℂ) (constModelVF v) z⟩
    by rw [mpullback_const_uhp]]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (contDiff_const (c := v))).mpullback_vectorField (contMDiff_coe_real (n := ∞))
    (fun z ↦ by
      rw [mfderiv_coe_real]
      exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ ℂ)) le_rfl

private theorem mlieBracket_const_uhp (u v : ℂ) (z : ℍ) :
    mlieBracket 𝓘(ℝ, ℂ) (constVF u) (constVF v) z = 0 := by
  rw [← mpullback_const_uhp u, ← mpullback_const_uhp v]
  have h := mpullback_mlieBracket (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (f := ((↑) : ℍ → ℂ))
    (V := constModelVF u) (W := constModelVF v)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (contMDiff_coe_real.contMDiffAt (n := ∞) (x := z)) (by simp)
  rw [← h, VectorField.mpullback_apply,
    show mlieBracket 𝓘(ℝ, ℂ) (constModelVF u) (constModelVF v) (z : ℂ) = 0 from
      mlieBracket_const_model_space (𝕜 := ℝ) (F := ℂ) u v (z : ℂ), map_zero]

private def poincareSplitEnd (x : ℍ) : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  poincareSplitComplexCLM

/-- Constant smooth split-complex structure `J_ℍ` on the Poincaré upper half-plane `ℍ`. -/
def poincareSplitComplex : SmoothSplitComplexStructure 𝓘(ℝ, ℂ) ℍ where
  toEndomorphism :=
    ⟨poincareSplitEnd, fun z ↦ by
      rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩
      have heq : (fun y : ℍ ↦ inTangentCoordinates 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℍ → ℍ) (id : ℍ → ℍ)
            poincareSplitEnd z y) = fun _ ↦ poincareSplitComplexCLM := by
        funext y
        have hy : y ∈ (chartAt ℂ z).source := mem_chart_source ℂ y
        rw [inTangentCoordinates_eq (id : ℍ → ℍ) (id : ℍ → ℍ) poincareSplitEnd hy hy]
        have ha : achart ℂ z = achart ℂ y := rfl
        ext w
        simp only [id_eq, ContinuousLinearMap.comp_apply, ha,
          (tangentBundleCore 𝓘(ℝ, ℂ) ℍ).coordChange_self (achart ℂ y) y (mem_chart_source ℂ y)]
        exact congrArg poincareSplitComplexCLM
          ((tangentBundleCore 𝓘(ℝ, ℂ) ℍ).coordChange_self (achart ℂ y) y
            (mem_chart_source ℂ y) w)
      simpa only [inTangentCoordinates] using (heq ▸ contMDiffAt_const)⟩
  square_eq_one _ := by ext u; exact poincareSplitComplexCLM_apply_apply u

@[simp] theorem poincareSplitComplex_apply (z : ℍ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    poincareSplitComplex z v = poincareSplitComplexCLM v := (rfl)

/-- Para-Hermitian compatibility `ω_ℍ(J u, J v) = -ω_ℍ(u, v)` on `(ℍ, ω_ℍ)`. -/
theorem isParaHermitianForm_poincare :
    isParaHermitianForm poincareSymplecticForm poincareSplitComplex := by
  rw [isParaHermitianForm_iff]; intro z u v
  let uc : ℂ := u; let vc : ℂ := v
  change SmoothBundleForm.eval₂ poincareSymplecticForm z
      (constVF (poincareSplitComplexCLM uc) z) (constVF (poincareSplitComplexCLM vc) z) =
    -SmoothBundleForm.eval₂ poincareSymplecticForm z (constVF uc z) (constVF vc z)
  rw [poincareSymplecticForm_eval₂, poincareSymplecticForm_eval₂]
  simp only [constVF, poincareSplitComplexCLM_re, poincareSplitComplexCLM_im]; ring

/-- Vanishing of the split-complex Nijenhuis tensor `N_J = 0` on `ℍ`. -/
theorem splitNijenhuis_poincareSplitComplex : poincareSplitComplex.splitNijenhuis = 0 := by
  funext z; ext u v
  let uc : ℂ := u; let vc : ℂ := v
  have h1 := poincareSplitComplex.splitNijenhuis_apply (x := z)
    (X := constVF uc) (Y := constVF vc)
    ((contMDiff_const_tangent_uhp uc z).mdifferentiableAt (by simp))
    ((contMDiff_const_tangent_uhp vc z).mdifferentiableAt (by simp))
  have hKu : (fun y : ℍ ↦ poincareSplitComplex y (constVF uc y)) =
      constVF (poincareSplitComplexCLM uc) := rfl
  have hKv : (fun y : ℍ ↦ poincareSplitComplex y (constVF vc y)) =
      constVF (poincareSplitComplexCLM vc) := rfl
  rw [hKu, hKv, mlieBracket_const_uhp, mlieBracket_const_uhp, mlieBracket_const_uhp,
    mlieBracket_const_uhp] at h1
  simpa [constVF, uc, vc, map_zero] using h1

/-- `(ℍ, ω_ℍ, J_ℍ)` is a para-Kähler manifold. -/
theorem isParaKahler_poincare :
    IsParaKahler poincareSymplecticForm poincareSplitComplex where
  isSymplectic := isSymplectic_poincareSymplecticForm
  isParaHermitian := isParaHermitianForm_poincare
  nijenhuis_eq_zero := splitNijenhuis_poincareSplitComplex

private theorem plusDistribution_eq_span_I (z : ℍ) :
    poincareSplitComplex.plusDistribution z = Submodule.span ℝ {constVF Complex.I z} := by
  ext v
  rw [SmoothSplitComplexStructure.mem_plusDistribution_iff, poincareSplitComplex_apply,
    Submodule.mem_span_singleton]
  let vc : ℂ := v; change poincareSplitComplexCLM vc = vc ↔ ∃ a : ℝ, a • Complex.I = vc
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ by
    rw [← ha]; exact Complex.ext (by simp [Complex.real_smul]) (by simp [Complex.real_smul])⟩
  have hre : vc.re = 0 := by
    have := congrArg Complex.re h; simp only [poincareSplitComplexCLM_re] at this; linarith
  exact ⟨vc.im, Complex.ext (by simp [Complex.real_smul, hre]) (by simp [Complex.real_smul])⟩

private theorem minusDistribution_eq_span_one (z : ℍ) :
    poincareSplitComplex.minusDistribution z = Submodule.span ℝ {constVF 1 z} := by
  ext v
  rw [SmoothSplitComplexStructure.mem_minusDistribution_iff, poincareSplitComplex_apply,
    Submodule.mem_span_singleton]
  let vc : ℂ := v; change poincareSplitComplexCLM vc = -vc ↔ ∃ a : ℝ, a • (1 : ℂ) = vc
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ by
    rw [← ha]; exact Complex.ext (by simp [Complex.real_smul]) (by simp [Complex.real_smul])⟩
  have him : vc.im = 0 := by
    have := congrArg Complex.im h
    simp only [poincareSplitComplexCLM_im, Complex.neg_im] at this; linarith
  exact ⟨vc.re, Complex.ext (by simp [Complex.real_smul]) (by simp [Complex.real_smul, him])⟩

private theorem isContMDiffDistribution_const_span {v₀ : ℂ} (hv₀ : v₀ ≠ 0)
    (D : ∀ z : ℍ, Submodule ℝ (TangentSpace 𝓘(ℝ, ℂ) z))
    (hD : ∀ z : ℍ, D z = Submodule.span ℝ {constVF v₀ z}) :
    IsContMDiffDistribution 𝓘(ℝ, ℂ) ∞ 1 D := by
  rw [isContMDiffDistribution_iff]; intro z₀
  refine ⟨Set.univ, isOpen_univ, trivial, fun _ ↦ constVF v₀,
    fun _ ↦ (contMDiff_const_tangent_uhp v₀).contMDiffOn, fun {z} _ ↦ ?_,
    fun {z} _ ↦ by rw [hD z, Set.range_const]⟩
  rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
  have h1 : c 0 • constVF v₀ z = 0 := by simpa only [Fin.sum_univ_one] using hc
  exact (smul_eq_zero.mp (h1 : c 0 • v₀ = 0)).resolve_right hv₀

/-- Vertical `+1`-eigenfoliation `ℱ₁` (`Tℱ₁ = span(∂/∂y)`, leaves `x = const`). -/
def poincareVerticalFoliation : Foliation 𝓘(ℝ, ℂ) ∞ ℍ 1 where
  one_le := by simp
  distribution := poincareSplitComplex.plusDistribution
  isContMDiffDistribution :=
    isContMDiffDistribution_const_span Complex.I_ne_zero _ plusDistribution_eq_span_I
  isInvolutiveDistribution := isParaKahler_poincare.isInvolutiveDistribution_plusDistribution

/-- Horizontal `-1`-eigenfoliation `ℱ₂` (`Tℱ₂ = span(∂/∂x)`, leaves `y = const`). -/
def poincareHorizontalFoliation : Foliation 𝓘(ℝ, ℂ) ∞ ℍ 1 where
  one_le := by simp
  distribution := poincareSplitComplex.minusDistribution
  isContMDiffDistribution :=
    isContMDiffDistribution_const_span one_ne_zero _ minusDistribution_eq_span_one
  isInvolutiveDistribution := isParaKahler_poincare.isInvolutiveDistribution_minusDistribution

theorem poincareVerticalFoliation_distribution (z : ℍ) :
    poincareVerticalFoliation.distribution z = poincareSplitComplex.plusDistribution z := (rfl)

theorem poincareHorizontalFoliation_distribution (z : ℍ) :
    poincareHorizontalFoliation.distribution z = poincareSplitComplex.minusDistribution z := (rfl)

/-- Membership in `T_z ℱ₁ = span(∂/∂y)` is equivalent to `v.re = 0`. -/
@[simp] theorem mem_poincareVerticalFoliation_iff (z : ℍ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    v ∈ poincareVerticalFoliation.distribution z ↔ (v : ℂ).re = 0 := by
  rw [poincareVerticalFoliation_distribution, SmoothSplitComplexStructure.mem_plusDistribution_iff,
    poincareSplitComplex_apply]
  let vc : ℂ := v; change poincareSplitComplexCLM vc = vc ↔ vc.re = 0
  refine ⟨fun h ↦ ?_, fun h ↦ Complex.ext (by simp [h]) (by simp)⟩
  have := congrArg Complex.re h; simp only [poincareSplitComplexCLM_re] at this; linarith

/-- Membership in `T_z ℱ₂ = span(∂/∂x)` is equivalent to `v.im = 0`. -/
@[simp] theorem mem_poincareHorizontalFoliation_iff (z : ℍ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    v ∈ poincareHorizontalFoliation.distribution z ↔ (v : ℂ).im = 0 := by
  rw [poincareHorizontalFoliation_distribution,
    SmoothSplitComplexStructure.mem_minusDistribution_iff, poincareSplitComplex_apply]
  let vc : ℂ := v; change poincareSplitComplexCLM vc = -vc ↔ vc.im = 0
  refine ⟨fun h ↦ ?_, fun h ↦ Complex.ext (by simp) (by simp [h])⟩
  have := congrArg Complex.im h
  simp only [poincareSplitComplexCLM_im, Complex.neg_im] at this; linarith

/-- Horizontal isotropy `ω_ℍ(∂/∂x, ∂/∂x) = 0`. -/
theorem poincareSymplecticForm_eval₂_one_one (z : ℍ) :
    SmoothBundleForm.eval₂ poincareSymplecticForm z
      ((1 : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z) ((1 : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z) = 0 :=
  (poincareSymplecticForm_eval₂ z _ _).trans (by simp)

/-- Vertical isotropy `ω_ℍ(∂/∂y, ∂/∂y) = 0`. -/
theorem poincareSymplecticForm_eval₂_I_I (z : ℍ) :
    SmoothBundleForm.eval₂ poincareSymplecticForm z
      ((Complex.I : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z)
      ((Complex.I : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z) = 0 :=
  (poincareSymplecticForm_eval₂ z _ _).trans (by simp)

/-- The vertical and horizontal eigenfoliations `(ℱ₁, ℱ₂)` form a bi-Lagrangian structure on
`(ℍ, ω_ℍ)`. -/
theorem isBiLagrangian_poincare :
    IsBiLagrangian isNondegenerate_poincareSymplecticForm poincareVerticalFoliation
      poincareHorizontalFoliation :=
  isParaKahler_poincare.isBiLagrangian poincareVerticalFoliation poincareHorizontalFoliation
    rfl rfl

/-! ### 2. Para-holomorphic functions `∂̄_{ℱ₂} f = 0` and non-vacuity -/

/-- A smooth function `f : ℍ → ℂ` is **para-holomorphic** (`∂̄_{ℱ₂} f = 0`) if its exterior
derivative vanishes along the horizontal foliation `Tℱ₂ = span(∂/∂x)`. -/
def IsParaHolomorphic (f : ℍ → ℂ) : Prop :=
  ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧
    ∀ (z : ℍ) (v : TangentSpace 𝓘(ℝ, ℂ) z),
      v ∈ poincareHorizontalFoliation.distribution z → mvfderiv 𝓘(ℝ, ℂ) f z v = 0

theorem isParaHolomorphic_def (f : ℍ → ℂ) :
    IsParaHolomorphic f =
      (ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧
        ∀ (z : ℍ) (v : TangentSpace 𝓘(ℝ, ℂ) z),
          v ∈ poincareHorizontalFoliation.distribution z → mvfderiv 𝓘(ℝ, ℂ) f z v = 0) := (rfl)

private def horizCurve (y : ℝ) (hy : 0 < y) (t : ℝ) : ℍ :=
  ⟨(t : ℂ) + Complex.I * (y : ℂ), by simp [hy]⟩

private theorem hasMFDerivAt_horizCurve (y : ℝ) (hy : 0 < y) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (horizCurve y hy) t
      (Complex.ofRealCLM : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (horizCurve y hy t)) := by
  refine ⟨by rw [ContinuousAt, nhds_induced, tendsto_comap_iff]
             exact (Complex.continuous_ofReal.add continuous_const).continuousAt, ?_⟩
  have hfd : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, ℂ) t (horizCurve y hy))
      Complex.ofRealCLM (range 𝓘(ℝ)) (extChartAt 𝓘(ℝ) t t) := by
    simpa [writtenInExtChartAt, Function.comp_def, horizCurve, UpperHalfPlane.isOpenEmbedding_coe]
      using Complex.ofRealCLM.hasFDerivAt.add_const (Complex.I * (y : ℂ))
  exact hfd.congr_fderiv (by ext; rfl)

private theorem horizCurve_re (z : ℍ) : horizCurve z.im z.im_pos z.re = z :=
  UpperHalfPlane.ext (Complex.ext (by simp [horizCurve]) (by simp [horizCurve]))

/-- **Para-holomorphic characterization (`∂̄_{ℱ₂} f = 0 ↔ ∂f/∂x = 0`):** a smooth function on `ℍ`
is para-holomorphic iff it depends only on the imaginary coordinate `y = z.im`. -/
theorem isParaHolomorphic_iff_indep_re (f : ℍ → ℂ) :
    IsParaHolomorphic f ↔
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧ ∀ z w : ℍ, z.im = w.im → f z = f w := by
  constructor
  · rintro ⟨hf, hvan⟩; refine ⟨hf, fun z w hzw ↦ ?_⟩
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (horizCurve z.im z.im_pos s)) 0 t := fun t ↦ by
      let zt : ℍ := horizCurve z.im z.im_pos t
      let L : ℝ →L[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f zt).comp
        (Complex.ofRealCLM : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) zt)
      have hfd : HasFDerivAt (fun s : ℝ ↦ f (horizCurve z.im z.im_pos s)) L t :=
        hasMFDerivAt_iff_hasFDerivAt.mp (((hf zt).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
          (hasMFDerivAt_horizCurve z.im z.im_pos t))
      have h0 : L (1 : ℝ) = 0 := by
        have hmv := hvan zt (constVF 1 zt)
          (by rw [mem_poincareHorizontalFoliation_iff]; simp [constVF])
        rw [mvfderiv_apply_eq_mfderiv_apply] at hmv
        change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f zt (Complex.ofRealCLM (1 : ℝ)) = 0
        rw [Complex.ofRealCLM_apply, Complex.ofReal_one]; exact hmv
      have hd : HasDerivAt (fun s : ℝ ↦ f (horizCurve z.im z.im_pos s)) (L 1) t := hfd.hasDerivAt
      rwa [h0] at hd
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
      (fun t ↦ (hderiv t).deriv) z.re w.re
    have hw : horizCurve z.im z.im_pos w.re = w :=
      UpperHalfPlane.ext (Complex.ext (by simp [horizCurve]) (by simp [horizCurve, hzw]))
    simpa [horizCurve_re z, hw] using hconst
  · rintro ⟨hf, hindep⟩; refine ⟨hf, fun z v hv ↦ ?_⟩
    rw [mem_poincareHorizontalFoliation_iff] at hv
    have hfd0 : HasFDerivAt (fun s : ℝ ↦ f (horizCurve z.im z.im_pos s)) (0 : ℝ →L[ℝ] ℂ) z.re := by
      rw [show (fun s : ℝ ↦ f (horizCurve z.im z.im_pos s)) = fun _ ↦ f z from
        funext fun _ ↦ hindep _ z (by simp [horizCurve])]
      exact hasFDerivAt_const (f z) z.re
    let L : ℝ →L[ℝ] ℂ :=
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (horizCurve z.im z.im_pos z.re)).comp
        (Complex.ofRealCLM : TangentSpace 𝓘(ℝ) z.re →L[ℝ]
          TangentSpace 𝓘(ℝ, ℂ) (horizCurve z.im z.im_pos z.re))
    have hfd1 : HasFDerivAt (fun s : ℝ ↦ f (horizCurve z.im z.im_pos s)) L z.re :=
      hasMFDerivAt_iff_hasFDerivAt.mp (((hf _).mdifferentiableAt (by simp)).hasMFDerivAt.comp z.re
        (hasMFDerivAt_horizCurve z.im z.im_pos z.re))
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (constVF 1 z) = 0 := by
      have hL1 : L (1 : ℝ) = 0 := by
        simpa using congrArg (fun M : ℝ →L[ℝ] ℂ ↦ M (1 : ℝ)) (hfd1.unique hfd0)
      have hL1' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (horizCurve z.im z.im_pos z.re)
          (constVF 1 (horizCurve z.im z.im_pos z.re)) = 0 := by
        change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (horizCurve z.im z.im_pos z.re)
            (Complex.ofRealCLM (1 : ℝ)) = 0 at hL1
        rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at hL1; exact hL1
      rwa [horizCurve_re z] at hL1'
    let vc : ℂ := v
    have hv_eq : v = vc.re • constVF 1 z := by
      change vc = vc.re • (1 : ℂ); exact Complex.ext (by simp) (by simp [hv, vc])
    rw [mvfderiv_apply_eq_mfderiv_apply, hv_eq,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z).map_smul, h1, smul_zero]; rfl

/-- The imaginary coordinate `z ↦ (z.im : ℂ)` is a nonzero para-holomorphic function on `ℍ`. -/
theorem isParaHolomorphic_im : IsParaHolomorphic (fun z : ℍ ↦ (z.im : ℂ)) := by
  rw [isParaHolomorphic_iff_indep_re]
  exact ⟨Complex.ofRealCLM.contDiff.contMDiff.comp contMDiff_im,
    fun _ _ hzw ↦ congrArg Complex.ofReal hzw⟩

/-! ### 3. Constancy of the Koszul weight on `ℍ` and refutation of `ℋ_k(ℍ)` and `K_k` -/

/-- The Lorentzian quadratic form `q(J(z))` is identically `4` along the `SL(2, ℝ)` moment map. -/
theorem sl2ConeQuad_upperHalfPlaneMomentMatrix (z : ℍ) :
    sl2ConeQuad (upperHalfPlaneMomentMatrix z) = 4 := by
  rw [sl2ConeQuad_eq_det, coe_upperHalfPlaneMomentMatrix, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_fin_two]
  simp only [mat2_apply_00, mat2_apply_01, mat2_apply_10, mat2_apply_11]
  field_simp [z.im_ne_zero]; ring

/-- Every image point `J(z)` of the Poincaré moment map lies in the open Koszul cone `Ω`. -/
theorem upperHalfPlaneMomentMatrix_mem_koszulCone (z : ℍ) :
    upperHalfPlaneMomentMatrix z ∈ koszulCone := by
  rw [mem_koszulCone_iff, sl2ConeQuad_upperHalfPlaneMomentMatrix]; norm_num

/-- Direct coordinate lift of `upperHalfPlaneMomentMap z ∈ Dual ℝ sl(2, ℝ)` into `sl(2, ℝ)`. -/
def momentToLie (z : ℍ) : sl2R :=
  sl2CoordEquiv.symm (sl2DualCoordEquiv (upperHalfPlaneMomentMap z))

theorem momentToLie_def (z : ℍ) :
    momentToLie z = sl2CoordEquiv.symm (sl2DualCoordEquiv (upperHalfPlaneMomentMap z)) := (rfl)

/-- The direct coordinate lift `momentToLie z` also has constant Lorentzian norm `q = 4`. -/
theorem sl2ConeQuad_momentToLie (z : ℍ) : sl2ConeQuad (momentToLie z) = 4 := by
  rw [sl2ConeQuad_apply, momentToLie_def, LinearEquiv.apply_symm_apply, sl2DualCoordEquiv_apply,
    sl2DualCoordEquiv_apply, sl2DualCoordEquiv_apply, upperHalfPlaneMomentMap_basis_zero,
    upperHalfPlaneMomentMap_basis_one, upperHalfPlaneMomentMap_basis_two]
  exact momentCoord₁_sq_sub_sq z

/-- **Non-vacuity witness:** all standing geometric hypotheses of the Berezin–Koszul quantization
setting hold jointly on `(ℍ, ω_ℍ, J_ℍ)` with a nonzero para-holomorphic function. -/
theorem standingHypotheses_berezin_inhabited :
    IsParaKahler poincareSymplecticForm poincareSplitComplex ∧
      IsBiLagrangian isNondegenerate_poincareSymplecticForm poincareVerticalFoliation
        poincareHorizontalFoliation ∧
      (∀ z : ℍ, upperHalfPlaneMomentMatrix z ∈ koszulCone) ∧
      ∃ f : ℍ → ℂ, IsParaHolomorphic f ∧ f ≠ 0 :=
  ⟨isParaKahler_poincare, isBiLagrangian_poincare, upperHalfPlaneMomentMatrix_mem_koszulCone,
    fun z ↦ (z.im : ℂ), isParaHolomorphic_im, fun h0 ↦ by simpa using congrFun h0 UpperHalfPlane.I⟩

/-- The weighted Koszul density `e^{-k Φ(J(z))}` on `ℍ`. -/
def berezinWeight (C : ℝ) (k : ℕ) (z : ℍ) : ℝ :=
  Real.exp (-(k : ℝ) * koszulPotential C (upperHalfPlaneMomentMatrix z))

theorem berezinWeight_def (C : ℝ) (k : ℕ) (z : ℍ) :
    berezinWeight C k z =
      Real.exp (-(k : ℝ) * koszulPotential C (upperHalfPlaneMomentMatrix z)) := (rfl)

/-- Because `q(J(z)) ≡ 4` on `ℍ`, the Koszul weight `e^{-k Φ(J(z))}` is constant on `ℍ`. -/
theorem berezinWeight_eq_const (C : ℝ) (k : ℕ) (z : ℍ) :
    berezinWeight C k z =
      Real.exp (-(k : ℝ) * (-Real.log (2 * Real.pi) + 2 + (1 / 2 : ℝ) * Real.log 4 + C)) := by
  rw [berezinWeight_def, koszulPotential_apply, sl2ConeQuad_upperHalfPlaneMomentMatrix,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem berezinWeight_pos (C : ℝ) (k : ℕ) (z : ℍ) : 0 < berezinWeight C k z := Real.exp_pos _

/-- Membership in the weighted para-Hilbert space
`ℋ_k(ℍ) = {f ∈ C^∞(ℍ, ℂ) | ∂̄_{ℱ₂} f = 0 ∧ ∫_ℍ |f(z)|² e^{-k Φ(J(z))} ω_ℍ < ∞}`. -/
def InBerezinParaHilbert (C : ℝ) (k : ℕ) (f : ℍ → ℂ) : Prop :=
  IsParaHolomorphic f ∧
    Integrable (fun z : ℍ ↦ ‖f z‖ ^ 2 * berezinWeight C k z) (volume : Measure ℍ)

theorem inBerezinParaHilbert_def (C : ℝ) (k : ℕ) (f : ℍ → ℂ) :
    InBerezinParaHilbert C k f =
      (IsParaHolomorphic f ∧
        Integrable (fun z : ℍ ↦ ‖f z‖ ^ 2 * berezinWeight C k z) (volume : Measure ℍ)) := (rfl)

private theorem volume_strip_eq_top {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (volume : Measure ℍ) {z : ℍ | z.im ∈ Set.Ioo a b} = ⊤ := by
  let S : Set ℍ := {z : ℍ | z.im ∈ Set.Ioo a b}
  have himg : ((↑) : ℍ → ℂ) '' S =
      Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ Set.Ioo a b) := by
    ext w
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
      Complex.measurableEquivRealProd_apply, S, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hz, h⟩ ↦ h ▸ hz, fun hw ↦ ⟨⟨w, lt_trans ha hw.1⟩, hw, rfl⟩⟩
  have hms : MeasurableSet (Set.univ ×ˢ Set.Ioo a b : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioo
  have hstrip : (volume : Measure ℂ) (((↑) : ℍ → ℂ) '' S) = ⊤ := by
    rw [himg, Complex.volume_preserving_equiv_real_prod.measure_preimage hms.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_univ, Real.volume_Ioo]
    exact ENNReal.top_mul (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  rw [UpperHalfPlane.volume_eq_lintegral]
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / b ^ 2)
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (div_pos one_pos (sq_pos_of_pos (lt_trans ha hab)))
  have hle : c * (volume : Measure ℂ) (((↑) : ℍ → ℂ) '' S) ≤
      ∫⁻ w : ℂ in ((↑) : ℍ → ℂ) '' S, ↑((1 / ‖w.im‖₊) ^ 2 : ℝ≥0) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono'
      (himg ▸ (Complex.measurableEquivRealProd.measurable hms)) fun w hw ↦ ?_
    rw [himg] at hw
    have hw_im : w.im ∈ Set.Ioo a b := by simpa [Complex.measurableEquivRealProd_apply] using hw
    have hw_pos : 0 < w.im := lt_trans ha hw_im.1
    rw [show (↑((1 / ‖w.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((1 / w.im) ^ 2) by
      rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rw [Real.norm_of_nonneg hw_pos.le]]
    exact ENNReal.ofReal_le_ofReal (by
      rw [_root_.one_div_pow]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hw_pos) (sq_le_sq' (by linarith) hw_im.2.le))
  rw [hstrip, ENNReal.mul_top hc.ne'] at hle; exact top_unique hle

/-- Every function in the weighted para-Hilbert space `ℋ_k(ℍ)` vanishes identically
(`ℋ_k(ℍ) = {0}`). -/
theorem berezinParaHilbert_eq_zero (C : ℝ) (k : ℕ) {f : ℍ → ℂ}
    (hf : InBerezinParaHilbert C k f) (z₀ : ℍ) : f z₀ = 0 := by
  by_contra hne
  rcases hf with ⟨hpara, hint⟩
  have ⟨hsm, hindep⟩ := (isParaHolomorphic_iff_indep_re f).mp hpara
  set w₀ : ℝ := berezinWeight C k z₀
  have hweq : ∀ z : ℍ, berezinWeight C k z = w₀ := fun z ↦ by
    rw [berezinWeight_eq_const, ← berezinWeight_eq_const C k z₀]
  let g : ℍ → ℝ := fun z ↦ ‖f z‖ ^ 2 * berezinWeight C k z
  have hg_pos : 0 < g z₀ :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (berezinWeight_pos C k z₀)
  let γ : ℝ → ℂ := fun y ↦ (z₀.re : ℂ) + Complex.I * (y : ℂ)
  let φ : ℝ → ℝ := fun y ↦ ‖f (UpperHalfPlane.ofComplex (γ y))‖ ^ 2 * w₀
  have hφ_cont : ContinuousAt φ z₀.im := by
    have him : 0 < (γ z₀.im).im := by simp [γ, z₀.im_pos]
    have h1 : ContinuousAt γ z₀.im :=
      continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
    have h2 := (contMDiffAt_ofComplex_real (n := ∞) him).continuousAt
    exact (((ContinuousAt.comp (hsm _).continuousAt (h2.comp h1)).norm).pow 2).mul
      continuousAt_const
  have hφ_z₀ : φ z₀.im = g z₀ := by
    have him : 0 < (γ z₀.im).im := by simp [γ, z₀.im_pos]
    have hz : UpperHalfPlane.ofComplex (γ z₀.im) = z₀ := UpperHalfPlane.ext (by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
      exact Complex.ext (by simp [γ]) (by simp [γ]))
    simp [φ, g, hz, hweq]
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    ((hφ_cont.eventually (Ioi_mem_nhds (show g z₀ / 2 < φ z₀.im by rw [hφ_z₀]; linarith))).and
      (isOpen_Ioi.mem_nhds z₀.im_pos))
  let a : ℝ := z₀.im - r / 2; let b : ℝ := z₀.im + r / 2
  have ha_pos : 0 < a := (hr (show dist a z₀.im < r by
    rw [Real.dist_eq]; simp only [a, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr_pos)]
    linarith)).2
  let S : Set ℍ := {z : ℍ | z.im ∈ Set.Ioo a b}
  have hg_ge : ∀ z ∈ S, ENNReal.ofReal (g z₀ / 2) ≤ ‖g z‖ₑ := fun z hz ↦ by
    have hza : z₀.im - r / 2 < z.im := hz.1; have hzb : z.im < z₀.im + r / 2 := hz.2
    have hφz : g z₀ / 2 < φ z.im := (hr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).1
    have hzw : f z = f (UpperHalfPlane.ofComplex (γ z.im)) := hindep _ _ (by
      have him : 0 < (γ z.im).im := by simp [γ, z.im_pos]
      have hc := congrArg UpperHalfPlane.im (UpperHalfPlane.ofComplex_apply_of_im_pos him)
      simpa [γ] using hc.symm)
    have hgz_eq : g z = φ z.im := by simp only [g, φ, hzw, hweq]
    rw [Real.eNorm_eq_ofReal (by rw [hgz_eq]; linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have htop : (⊤ : ℝ≥0∞) ≤ ∫⁻ z : ℍ, ‖g z‖ₑ ∂(volume : Measure ℍ) :=
    calc (⊤ : ℝ≥0∞)
        = ENNReal.ofReal (g z₀ / 2) * (volume : Measure ℍ) S := by
          rw [volume_strip_eq_top ha_pos (by dsimp [a, b]; linarith),
            ENNReal.mul_top (ENNReal.ofReal_pos.mpr (half_pos hg_pos)).ne']
      _ = ∫⁻ _ in S, ENNReal.ofReal (g z₀ / 2) ∂(volume : Measure ℍ) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in S, ‖g z‖ₑ ∂(volume : Measure ℍ) := setLIntegral_mono'
          ((Complex.continuous_im.comp UpperHalfPlane.continuous_coe).measurable measurableSet_Ioo)
          hg_ge
      _ ≤ ∫⁻ z : ℍ, ‖g z‖ₑ ∂(volume : Measure ℍ) := setLIntegral_le_lintegral S _
  exact lt_irrefl (⊤ : ℝ≥0∞) (lt_of_le_of_lt htop hint.hasFiniteIntegral)

/-- There is no nonzero function in the weighted para-Hilbert space `ℋ_k(ℍ)`. -/
theorem not_exists_nonzero_inBerezinParaHilbert (C : ℝ) (k : ℕ) :
    ¬∃ f : ℍ → ℂ, InBerezinParaHilbert C k f ∧ f ≠ 0 :=
  fun ⟨_, hf, hne⟩ ↦ hne (funext (berezinParaHilbert_eq_zero C k hf))

/-- Every diagonal Berezin kernel `K_k(z, z̄) = ∑_m |ψ_m(z)|²` built from functions in
`ℋ_k(ℍ)` vanishes identically. -/
theorem berezinReproducingKernel_eq_zero {ι : Type*} (C : ℝ) (k : ℕ) (ψ : ι → ℍ → ℂ)
    (hψ : ∀ m, InBerezinParaHilbert C k (ψ m)) (z : ℍ) : ∑' m, ‖ψ m z‖ ^ 2 = 0 := by
  simp [berezinParaHilbert_eq_zero C k (hψ _)]

/-- For any `c > 0` and `n : ℕ`, the diagonal Berezin kernel `K_k(z, z̄) = ∑_m |ψ_{k,m}(z)|²` of
`ℋ_k(ℍ)` cannot satisfy a positive asymptotic `(k / (2π))^n * c * (1 + O(k⁻¹))` as `k → ∞`. -/
theorem not_berezin_reproducing_kernel_asymptotic {ι : Type*} (C : ℝ)
    (ψ : ℕ → ι → ℍ → ℂ) (hψ : ∀ k m, InBerezinParaHilbert C k (ψ k m))
    (z : ℍ) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ¬∃ r : ℕ → ℝ,
      (r =O[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      ∀ᶠ k : ℕ in atTop,
        (∑' m, ‖ψ k m z‖ ^ 2) = ((k : ℝ) / (2 * Real.pi)) ^ n * c * (1 + r k) := by
  rintro ⟨r, hrO, hEq⟩
  have hr_neg_one : ∀ᶠ k : ℕ in atTop, r k = -1 := by
    filter_upwards [hEq, eventually_ge_atTop 1] with k hk hk1
    rw [berezinReproducingKernel_eq_zero C k (ψ k) (hψ k) z] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [(mul_eq_zero.mp hk.symm).resolve_left (by positivity :
      ((k : ℝ) / (2 * Real.pi)) ^ n * c ≠ 0)]
  have hcontra : (0 : ℝ) = -1 := tendsto_nhds_unique
    (hrO.trans_tendsto (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    (tendsto_const_nhds.congr' (hr_neg_one.mono fun _ h ↦ h.symm))
  norm_num at hcontra

/-! ### 4. Fisher–Souriau Taylor expansion, 3D Gaussian integral & Eq. (32)–(33) disproofs -/

/-- Matrix expression `Hess Φ(β)(u, v) = uᵀ (koszulHessianMatrix β) v` in coordinates. -/
theorem hessianBilinForm_koszulPotential_eq_dotProduct (C : ℝ) {β : sl2R} (hβ : β ∈ koszulCone)
    (u v : sl2R) :
    hessianBilinForm (koszulPotential C) β u v =
      dotProduct (sl2CoordEquiv u) (koszulHessianMatrix β *ᵥ sl2CoordEquiv v) := by
  conv_lhs => rw [sl2_eq_sum_dualPairing u, sl2_eq_sum_dualPairing v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ← sl2CoordEquiv_apply, hessianBilinForm_koszulPotential_basis hβ C, dotProduct, mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Matrix expression `Hess(-Φ)(β)(u, v) = uᵀ (fisherSouriauMatrix β) v` in coordinates. -/
theorem hessianBilinForm_neg_koszulPotential_eq_dotProduct (C : ℝ) {β : sl2R}
    (hβ : β ∈ koszulCone) (u v : sl2R) :
    hessianBilinForm (fun x ↦ -koszulPotential C x) β u v =
      dotProduct (sl2CoordEquiv u) (fisherSouriauMatrix β *ᵥ sl2CoordEquiv v) := by
  conv_lhs => rw [sl2_eq_sum_dualPairing u, sl2_eq_sum_dualPairing v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ← sl2CoordEquiv_apply, hessianBilinForm_neg_koszulPotential_basis hβ C, dotProduct, mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private instance instFiniteDimensionalSl2R : FiniteDimensional ℝ sl2R :=
  Module.Finite.equiv sl2CoordEquiv.symm

private theorem sl2CoordEquiv_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ (h : sl2R) (i : Fin 3), |sl2CoordEquiv h i| ≤ M * ‖h‖ := by
  let coordCLE : sl2R ≃L[ℝ] (Fin 3 → ℝ) := sl2CoordEquiv.toContinuousLinearEquiv
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp
    (coordCLE.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ zero_lt_one))
  refine ⟨2 / ρ, div_pos two_pos hρ_pos, fun h i ↦ ?_⟩
  by_cases hh0 : h = 0
  · rw [hh0, map_zero, Pi.zero_apply, abs_zero, norm_zero, mul_zero]
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    set c : ℝ := (ρ / 2) / ‖h‖; have hc_pos : 0 < c := div_pos (half_pos hρ_pos) hh_pos
    have hlt : ‖coordCLE (c • h)‖ < 1 := by
      simpa [dist_eq_norm, map_zero] using hρ (show dist (c • h) 0 < ρ by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hc_pos.le,
          div_mul_cancel₀ _ hh_pos.ne']; linarith)
    have hi_lt : |sl2CoordEquiv (c • h) i| < 1 := by
      rw [← Real.norm_eq_abs]; exact lt_of_le_of_lt (norm_le_pi_norm (coordCLE (c • h)) i) hlt
    have hmul : c * |sl2CoordEquiv h i| < 1 := by
      rwa [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc_pos] at hi_lt
    have hle : |sl2CoordEquiv h i| ≤ 1 / c := (le_div_iff₀' hc_pos).mpr hmul.le
    rwa [show 1 / c = 2 / ρ * ‖h‖ by simp only [c]; field_simp [hρ_pos.ne', hh_pos.ne']] at hle

private theorem bilin_eq_sum_coords (B : sl2R →L[ℝ] sl2R →L[ℝ] ℝ) (h : sl2R) :
    B h h = ∑ i : Fin 3, ∑ j : Fin 3,
      sl2CoordEquiv h i * sl2CoordEquiv h j * B (sl2BasisVec i) (sl2BasisVec j) := by
  conv_lhs => rw [sl2_eq_sum_dualPairing h]
  simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply,
    smul_eq_mul, ← sl2CoordEquiv_apply]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Second-order Taylor expansion of `Φ` on `Ω`:**
`Φ(β + h) = Φ(β) + Θ(β)(h) + (1/2) hᵀ (Hess Φ(β)) h + o(‖h‖²)`. -/
theorem koszulPotential_taylor_secondOrder (C : ℝ) {β : sl2R} (hβ : β ∈ koszulCone) :
    (fun h : sl2R ↦
      koszulPotential C (β + h) - koszulPotential C β - koszulLegendreMap β h -
        (1 / 2 : ℝ) * dotProduct (sl2CoordEquiv h) (koszulHessianMatrix β *ᵥ sl2CoordEquiv h))
      =o[𝓝 0] (fun h : sl2R ↦ ‖h‖ ^ 2) := by
  let Φ : sl2R → ℝ := koszulPotential C
  let dΦ : sl2R → (sl2R →L[ℝ] ℝ) := fderiv ℝ Φ
  let d2Φ : sl2R → (sl2R →L[ℝ] sl2R →L[ℝ] ℝ) := fderiv ℝ dΦ
  have hC2 : ContDiffOn ℝ 2 Φ koszulCone := (contDiffOn_koszulPotential C).of_le (by simp)
  have hcont2 : ContinuousAt d2Φ β :=
    ((hC2.contDiffAt (isOpen_koszulCone.mem_nhds hβ)).fderiv_right (m := 1)
      (by norm_num)).fderiv_right (m := 0) (by norm_num) |>.continuousAt
  have hadd_tendsto : Tendsto (fun w : sl2R ↦ β + w) (𝓝 0) (𝓝 β) := by
    have h : ContinuousAt (fun w : sl2R ↦ β + w) 0 := continuousAt_const.add continuousAt_id
    simpa using h.tendsto
  obtain ⟨M, hM_pos, hcoord_le⟩ := sl2CoordEquiv_bound
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  let ε' : ℝ := ε / (9 * M ^ 2); have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  have hnear_all : ∀ᶠ w : sl2R in 𝓝 0,
      ∀ i j : Fin 3, |d2Φ (β + w) (sl2BasisVec i) (sl2BasisVec j) -
        d2Φ β (sl2BasisVec i) (sl2BasisVec j)| < ε' := by
    have hpair : ∀ p : Fin 3 × Fin 3, ∀ᶠ w : sl2R in 𝓝 0,
        |d2Φ (β + w) (sl2BasisVec p.1) (sl2BasisVec p.2) -
          d2Φ β (sl2BasisVec p.1) (sl2BasisVec p.2)| < ε' := fun p ↦ by
      have hce : ContinuousAt (fun x : sl2R ↦ d2Φ x (sl2BasisVec p.1) (sl2BasisVec p.2)) β :=
        (ContinuousLinearMap.apply ℝ ℝ (sl2BasisVec p.2)).continuous.continuousAt.comp
          ((ContinuousLinearMap.apply ℝ (sl2R →L[ℝ] ℝ)
            (sl2BasisVec p.1)).continuous.continuousAt.comp hcont2)
      filter_upwards [hadd_tendsto.eventually
        (hce.eventually (Metric.ball_mem_nhds _ hε'_pos))] with w hw
      simpa [Real.dist_eq] using hw
    filter_upwards [Filter.eventually_all.mpr hpair] with w hw i j; exact hw (i, j)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hadd_tendsto.eventually (isOpen_koszulCone.mem_nhds hβ)).and hnear_all)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  have hh_norm : ‖h‖ < δ := by simpa [dist_zero_right] using hh
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, dist (s • h) 0 < δ := fun s hs ↦ by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) hs.2) hh_norm
  let ψ : ℝ → ℝ := fun s ↦ dΦ (β + s • h) h - dΦ β h - s * d2Φ β h h
  have hψ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ψ t‖ ≤ ε * ‖h‖ ^ 2 := fun t ht ↦ by
    have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivWithinAt ψ (d2Φ (β + s • h) h h - d2Φ β h h) (Set.Icc (0 : ℝ) t) s := fun s hs ↦ by
      have hd_diff : HasFDerivAt dΦ (d2Φ (β + s • h)) (β + s • h) :=
        (((hC2.contDiffAt (isOpen_koszulCone.mem_nhds
          (hδ (hseg s ⟨hs.1, le_trans hs.2 ht.2⟩)).1)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have hline : HasDerivAt (fun r : ℝ ↦ β + r • h) h s := by
        simpa using (hasDerivAt_id s |>.smul_const h).const_add β
      have h1 : HasDerivAt (fun r : ℝ ↦ dΦ (β + r • h) h) (d2Φ (β + s • h) h h) s := by
        refine ((hd_diff.clm_apply (hasFDerivAt_const h (β + s • h))).comp_hasDerivAt s
          hline).congr_deriv ?_
        simp [ContinuousLinearMap.flip_apply]
      have h2 : HasDerivAt (fun r : ℝ ↦ r * d2Φ β h h) (d2Φ β h h) s := by
        simpa using (hasDerivAt_id s).mul_const (d2Φ β h h)
      exact ((h1.sub_const _).sub h2).hasDerivWithinAt
    have hψ_dbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
        ‖d2Φ (β + s • h) h h - d2Φ β h h‖ ≤ ε * ‖h‖ ^ 2 := fun s hs ↦ by
      have hlt := (hδ (hseg s ⟨hs.1, le_trans hs.2 ht.2⟩)).2
      have hdiff : d2Φ (β + s • h) h h - d2Φ β h h = ∑ i : Fin 3, ∑ j : Fin 3,
          sl2CoordEquiv h i * sl2CoordEquiv h j *
            (d2Φ (β + s • h) (sl2BasisVec i) (sl2BasisVec j) -
              d2Φ β (sl2BasisVec i) (sl2BasisVec j)) := by
        rw [bilin_eq_sum_coords (d2Φ (β + s • h)) h, bilin_eq_sum_coords (d2Φ β) h,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Real.norm_eq_abs, hdiff]
      calc |∑ i : Fin 3, ∑ j : Fin 3, sl2CoordEquiv h i * sl2CoordEquiv h j *
              (d2Φ (β + s • h) (sl2BasisVec i) (sl2BasisVec j) -
                d2Φ β (sl2BasisVec i) (sl2BasisVec j))|
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, |sl2CoordEquiv h i * sl2CoordEquiv h j *
              (d2Φ (β + s • h) (sl2BasisVec i) (sl2BasisVec j) -
                d2Φ β (sl2BasisVec i) (sl2BasisVec j))| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (M * ‖h‖) * (M * ‖h‖) * ε' :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul (hcoord_le h i) (hcoord_le h j) (abs_nonneg _)
                (by positivity)) (hlt i j).le (abs_nonneg _) (by positivity)
        _ = ε * ‖h‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε']
            field_simp [hM_pos.ne']; ring
    have hmvt1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ_deriv hψ_dbound
      (convex_Icc (0 : ℝ) t) (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1)
    rw [show ψ 0 = 0 by simp [ψ], sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at hmvt1
    exact le_trans hmvt1 (mul_le_of_le_one_right (by positivity) ht.2)
  let g : ℝ → ℝ := fun t ↦ Φ (β + t • h) - Φ β - t * dΦ β h - (t ^ 2 / 2) * d2Φ β h h
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (ψ t) (Set.Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hf_diff : HasFDerivAt Φ (dΦ (β + t • h)) (β + t • h) :=
      (((contDiffOn_koszulPotential C).contDiffAt
        (isOpen_koszulCone.mem_nhds (hδ (hseg t ht)).1)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ β + s • h) h t := by
      simpa using (hasDerivAt_id t |>.smul_const h).const_add β
    have h2 : HasDerivAt (fun s : ℝ ↦ s * dΦ β h) (dΦ β h) t := by
      simpa using (hasDerivAt_id t).mul_const (dΦ β h)
    have h3 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * d2Φ β h h) (t * d2Φ β h h) t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2).mul_const (d2Φ β h h)
    exact ((((hf_diff.comp_hasDerivAt t hline).sub_const _).sub h2).sub h3).hasDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hψ_bound
    (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 =
      Φ (β + h) - Φ β - koszulLegendreMap β h -
        (1 / 2 : ℝ) * dotProduct (sl2CoordEquiv h) (koszulHessianMatrix β *ᵥ sl2CoordEquiv h) := by
    simp only [g, one_smul, one_mul, one_pow, dΦ, Φ, d2Φ, fderiv_koszulPotential_apply]
    rw [← hessianBilinForm_apply (koszulPotential C) β h h,
      hessianBilinForm_koszulPotential_eq_dotProduct C hβ h h]
  rw [show g 0 = 0 by simp [g], sub_zero, hg1] at hmvt
  simp only [sub_zero, norm_one, mul_one] at hmvt
  rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]; exact hmvt

/-- Symmetry (`IsHermitian`) of the `3 × 3` Fisher–Souriau matrix on `koszulCone`. -/
theorem fisherSouriauMatrix_isHermitian {β : sl2R} (hβ : β ∈ koszulCone) :
    (fisherSouriauMatrix β).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext i j
  rw [Matrix.transpose_apply, ← hessianBilinForm_neg_koszulPotential_basis hβ 0 j i,
    ← hessianBilinForm_neg_koszulPotential_basis hβ 0 i j,
    hessianBilinForm_apply, hessianBilinForm_apply]
  have hC2 : ContDiffAt ℝ 2 (fun x ↦ -koszulPotential 0 x) β :=
    (((contDiffOn_koszulPotential 0).neg).contDiffAt (isOpen_koszulCone.mem_nhds hβ)).of_le
      (by simp)
  exact (hC2.isSymmSndFDerivAt (by norm_num)).eq (sl2BasisVec j) (sl2BasisVec i)

/-- Positive definiteness (`Matrix.PosDef`) of the `3 × 3` Fisher–Souriau matrix on `koszulCone`. -/
theorem fisherSouriauMatrix_posDef {β : sl2R} (hβ : β ∈ koszulCone) :
    (fisherSouriauMatrix β).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fisherSouriauMatrix_isHermitian hβ, fun v hv ↦ ?_⟩
  let u : sl2R := sl2CoordEquiv.symm v
  have hu : u ≠ 0 := fun h0 ↦ hv (by
    have h1 := congrArg sl2CoordEquiv h0
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1; exact h1)
  rw [show dotProduct (star v) (fisherSouriauMatrix β *ᵥ v) =
      hessianBilinForm (fun x ↦ -koszulPotential 0 x) β u u by
    rw [hessianBilinForm_neg_koszulPotential_eq_dotProduct 0 hβ u u,
      LinearEquiv.apply_symm_apply, star_trivial]]
  exact (isHessianMetric_neg_koszulPotential 0).posDef β hβ u hu

/-- **Exact `n`-dimensional Gaussian integral** for any real symmetric positive-definite matrix
`A : Matrix (Fin n) (Fin n) ℝ` and `k > 0`:
`∫_{ℝⁿ} exp(-(k/2) vᵀ A v) dv = (2π / k)^(n/2) (det A)^(-1/2)`. -/
theorem gaussian_integral_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {k : ℝ} (hk : 0 < k) :
    ∫ v : Fin n → ℝ, Real.exp (-(k / 2) * dotProduct v (A *ᵥ v)) =
      (2 * Real.pi / k) ^ ((n : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) := by
  let hH : A.IsHermitian := hA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hU_mul_right : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU_abs_det : |U.det| = 1 := by
    have hsq : U.det ^ 2 = 1 :=
      calc U.det ^ 2 = Uᵀ.det * U.det := by rw [sq, Matrix.det_transpose]
        _ = (Uᵀ * U).det := (Matrix.det_mul Uᵀ U).symm
        _ = 1 := by rw [hU_mul, Matrix.det_one]
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' U) (Matrix.toLin' Uᵀ)
      (by rw [← Matrix.toLin'_mul, hU_mul_right, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hU_mul, Matrix.toLin'_one])
  let me : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving me volume volume := by
    refine ⟨me.measurable, ?_⟩; ext s hs
    rw [Measure.map_apply me.measurable hs]
    change (volume : Measure (Fin n → ℝ)) (e ⁻¹' s) = volume s
    rw [MeasureTheory.Measure.addHaar_preimage_linearEquiv volume e s,
      show |LinearMap.det (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| = 1 by
        change |LinearMap.det (Matrix.toLin' Uᵀ)| = 1
        rw [LinearMap.det_toLin', Matrix.det_transpose]; exact hU_abs_det,
      ENNReal.ofReal_one, one_mul]
  have hdiag : Uᵀ * A * U = Matrix.diagonal hH.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hquad : ∀ w : Fin n → ℝ,
      dotProduct (me w) (A *ᵥ me w) = ∑ i : Fin n, hH.eigenvalues i * (w i) ^ 2 := fun w ↦ by
    change dotProduct (U *ᵥ w) (A *ᵥ (U *ᵥ w)) = _
    have hstep : dotProduct (U *ᵥ w) (A *ᵥ (U *ᵥ w)) = dotProduct w ((Uᵀ * A * U) *ᵥ w) :=
      calc dotProduct (U *ᵥ w) (A *ᵥ (U *ᵥ w))
          = dotProduct (w ᵥ* Uᵀ) (A *ᵥ (U *ᵥ w)) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct w (Uᵀ *ᵥ (A *ᵥ (U *ᵥ w))) := (Matrix.dotProduct_mulVec w Uᵀ _).symm
        _ = dotProduct w ((Uᵀ * A * U) *ᵥ w) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hstep, hdiag]; simp only [dotProduct, Matrix.mulVec_diagonal, sq]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hchg : ∫ v : Fin n → ℝ, Real.exp (-(k / 2) * dotProduct v (A *ᵥ v)) =
      ∫ w : Fin n → ℝ, ∏ i : Fin n, Real.exp (-(k * hH.eigenvalues i / 2) * (w i) ^ 2) := by
    rw [← hmp.integral_comp' (g := fun v ↦ Real.exp (-(k / 2) * dotProduct v (A *ᵥ v)))]
    congr 1; funext w; rw [hquad w, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ congrArg Real.exp (by ring)
  rw [hchg, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun i x ↦ Real.exp (-(k * hH.eigenvalues i / 2) * x ^ 2))]
  have h1d : ∀ i : Fin n,
      ∫ x : ℝ, Real.exp (-(k * hH.eigenvalues i / 2) * x ^ 2) =
        (2 * Real.pi / k) ^ ((1 : ℝ) / 2) * (hH.eigenvalues i) ^ (-(1 : ℝ) / 2) := fun i ↦ by
    have hlam : 0 < hH.eigenvalues i := hA.eigenvalues_pos i
    rw [integral_gaussian, show Real.pi / (k * hH.eigenvalues i / 2) =
        (2 * Real.pi / k) * (hH.eigenvalues i)⁻¹ by field_simp [hk.ne', hlam.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]; ring_nf
  simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow1 : ((2 * Real.pi / k) ^ ((1 : ℝ) / 2)) ^ n = (2 * Real.pi / k) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hprod_rpow : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (hH.eigenvalues i) ^ (-(1 : ℝ) / 2)) =
        (∏ i ∈ s, hH.eigenvalues i) ^ (-(1 : ℝ) / 2) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.prod_cons, Finset.prod_cons, ih, Real.mul_rpow (hA.eigenvalues_pos a).le
        (Finset.prod_nonneg fun i _ ↦ (hA.eigenvalues_pos i).le)]
  rw [hpow1, hprod_rpow Finset.univ, show A.det = ∏ i : Fin n, hH.eigenvalues i by
    simpa using hH.det_eq_prod_eigenvalues]

/-- **Exact 3D Fisher–Souriau Gaussian normalization integral** on `koszulCone`:
`∫_{ℝ³} exp(-(k/2) vᵀ I₊(β) v) dv = (2π / k)^(3/2) (det I₊(β))^(-1/2)`. -/
theorem fisherSouriau_gaussian_integral {β : sl2R} (hβ : β ∈ koszulCone) {k : ℝ} (hk : 0 < k) :
    ∫ v : Fin 3 → ℝ, Real.exp (-(k / 2) * dotProduct v (fisherSouriauMatrix β *ᵥ v)) =
      (2 * Real.pi / k) ^ ((3 : ℝ) / 2) * (fisherSouriauMatrix β).det ^ (-(1 : ℝ) / 2) := by
  simpa using gaussian_integral_posDef (fisherSouriauMatrix_posDef hβ) hk

/-- **Exact reciprocal coherent-state normalization factor** on `koszulCone`:
`(∫_{ℝ³} exp(-(k/2) vᵀ I₊(β) v) dv)⁻¹ = (k / (2π))^(3/2) (det I₊(β))^(1/2)`. -/
theorem fisherSouriau_gaussian_integral_inv {β : sl2R} (hβ : β ∈ koszulCone) {k : ℝ}
    (hk : 0 < k) :
    (∫ v : Fin 3 → ℝ, Real.exp (-(k / 2) * dotProduct v (fisherSouriauMatrix β *ᵥ v)))⁻¹ =
      (k / (2 * Real.pi)) ^ ((3 : ℝ) / 2) * (fisherSouriauMatrix β).det ^ ((1 : ℝ) / 2) := by
  have hdet : 0 < (fisherSouriauMatrix β).det := fisherSouriauMatrix_det_pos hβ
  rw [fisherSouriau_gaussian_integral hβ hk, mul_inv,
    ← Real.inv_rpow (by positivity), inv_div, ← Real.rpow_neg hdet.le]; ring_nf

/-- Closed-form reciprocal Gaussian normalization in terms of `q = sl2ConeQuad β`. -/
theorem fisherSouriau_gaussian_integral_inv_closedForm {β : sl2R} (hβ : β ∈ koszulCone)
    {k : ℝ} (hk : 0 < k) :
    (∫ v : Fin 3 → ℝ, Real.exp (-(k / 2) * dotProduct v (fisherSouriauMatrix β *ᵥ v)))⁻¹ =
      (k / (2 * Real.pi)) ^ ((3 : ℝ) / 2) *
        ((1 + Real.sqrt (sl2ConeQuad β)) / (sl2ConeQuad β) ^ ((3 : ℝ) / 2)) := by
  have hq : 0 < sl2ConeQuad β := mem_koszulCone_iff.mp hβ
  have hs : 0 < 1 + Real.sqrt (sl2ConeQuad β) := by linarith [Real.sqrt_pos.mpr hq]
  rw [fisherSouriau_gaussian_integral_inv hβ hk, fisherSouriauMatrix_det hβ,
    Real.div_rpow (sq_nonneg _) (pow_nonneg hq.le 3), ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hs.le, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hq.le]; norm_num

/-- Concrete lower-cone witness `β = -2 α₁ ∈ Ω₋` (`q = 4`). -/
theorem neg_two_sl2BasisVec_zero_mem_koszulLowerCone :
    (-2 : ℝ) • sl2BasisVec 0 ∈ koszulLowerCone := by
  rw [mem_koszulLowerCone_iff, sl2ConeQuad_smul, map_smul, Pi.smul_apply, sl2CoordEquiv_apply,
    slTracePairing_sl2BasisVec_sl2DualBasisVec]; simp

private theorem neg_two_mem_koszulCone : (-2 : ℝ) • sl2BasisVec 0 ∈ koszulCone :=
  mem_koszulCone_iff.mpr
    (mem_koszulLowerCone_iff.mp neg_two_sl2BasisVec_zero_mem_koszulLowerCone).1

/-- At `β = -2 α₁ ∈ Ω₋`, `det I₊(β) = 9 / 64` (and `det Hess Φ(β) = -9 / 64 < 0`). -/
theorem fisherSouriauMatrix_det_neg_two_sl2BasisVec_zero :
    (fisherSouriauMatrix ((-2 : ℝ) • sl2BasisVec 0)).det = 9 / 64 := by
  rw [fisherSouriauMatrix_det neg_two_mem_koszulCone, sl2ConeQuad_smul,
    show sl2ConeQuad (sl2BasisVec 0) = 1 by simp,
    show Real.sqrt ((-2 : ℝ) ^ 2 * 1) = 2 by
      rw [show (-2 : ℝ) ^ 2 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

private theorem rpow_nine_64_ne : (9 / 64 : ℝ) ^ (-(1 : ℝ) / 2) ≠ (9 / 64 : ℝ) ^ ((1 : ℝ) / 2) := by
  have h1 : (9 / 64 : ℝ) ^ ((1 : ℝ) / 2) = 3 / 8 := by
    rw [← Real.sqrt_eq_rpow, show (9 / 64 : ℝ) = (3 / 8 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h2 : (9 / 64 : ℝ) ^ (-(1 : ℝ) / 2) = 8 / 3 := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num), h1]; norm_num
  rw [h1, h2]; norm_num

/-- At `β = -2 α₁ ∈ Ω₋`, the Gaussian normalization integral has determinant exponent `-1/2`,
strictly different from `+1/2`. -/
theorem fisherSouriau_gaussian_integral_ne_claimed_eq32 {k : ℝ} (hk : 0 < k) :
    let β : sl2R := (-2 : ℝ) • sl2BasisVec 0
    ∫ v : Fin 3 → ℝ, Real.exp (-(k / 2) * dotProduct v (fisherSouriauMatrix β *ᵥ v)) ≠
      (2 * Real.pi / k) ^ ((3 : ℝ) / 2) * (fisherSouriauMatrix β).det ^ ((1 : ℝ) / 2) := by
  intro β heq
  rw [fisherSouriau_gaussian_integral neg_two_mem_koszulCone hk] at heq
  have hdet_eq := mul_left_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne' heq
  rw [fisherSouriauMatrix_det_neg_two_sl2BasisVec_zero] at hdet_eq
  exact rpow_nine_64_ne hdet_eq

/-- At `β = -2 α₁ ∈ Ω₋`, the reciprocal Gaussian normalization has determinant exponent `+1/2`,
strictly different from `-1/2`. -/
theorem fisherSouriau_gaussian_integral_inv_ne_claimed_eq33 {k : ℝ} (hk : 0 < k) :
    let β : sl2R := (-2 : ℝ) • sl2BasisVec 0
    (∫ v : Fin 3 → ℝ, Real.exp (-(k / 2) * dotProduct v (fisherSouriauMatrix β *ᵥ v)))⁻¹ ≠
      (k / (2 * Real.pi)) ^ ((3 : ℝ) / 2) * (fisherSouriauMatrix β).det ^ (-(1 : ℝ) / 2) := by
  intro β heq
  rw [fisherSouriau_gaussian_integral_inv neg_two_mem_koszulCone hk] at heq
  have hdet_eq := mul_left_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne' heq
  rw [fisherSouriauMatrix_det_neg_two_sl2BasisVec_zero] at hdet_eq
  exact rpow_nine_64_ne hdet_eq.symm

/-! ### 5. Headline summary theorems -/

/-- Headline summary of the para-Kähler geometry on `(ℍ, ω_ℍ, J_ℍ)` and refutations of the
weighted para-Hilbert space `ℋ_k(ℍ)` and Hessian-determinant sign. -/
theorem poincareHalfPlane_paraKahler_and_berezin_refutation (C : ℝ) :
    IsParaKahler poincareSymplecticForm poincareSplitComplex ∧
      IsBiLagrangian isNondegenerate_poincareSymplecticForm poincareVerticalFoliation
        poincareHorizontalFoliation ∧
      (∀ f : ℍ → ℂ, IsParaHolomorphic f ↔
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧ ∀ z w : ℍ, z.im = w.im → f z = f w) ∧
      (∀ (k : ℕ) (f : ℍ → ℂ), InBerezinParaHilbert C k f → ∀ z : ℍ, f z = 0) ∧
      (∀ (β : sl2R), β ∈ koszulCone → (koszulHessianMatrix β).det < 0) :=
  ⟨isParaKahler_poincare, isBiLagrangian_poincare, isParaHolomorphic_iff_indep_re,
    fun k _ hf z ↦ berezinParaHilbert_eq_zero C k hf z,
    fun _ hβ ↦ koszulHessianMatrix_det_lt_zero hβ⟩

/-- Headline summary of the positive-definite Fisher–Souriau metric, exact 3D Gaussian
normalization integral and reciprocal, and determinant-exponent disproof. -/
theorem fisherSouriau_gaussian_normalization {β : sl2R} (hβ : β ∈ koszulCone) {k : ℝ}
    (hk : 0 < k) :
    (fisherSouriauMatrix β).PosDef ∧
      (∫ v : Fin 3 → ℝ, Real.exp (-(k / 2) * dotProduct v (fisherSouriauMatrix β *ᵥ v)) =
        (2 * Real.pi / k) ^ ((3 : ℝ) / 2) * (fisherSouriauMatrix β).det ^ (-(1 : ℝ) / 2)) ∧
      ((∫ v : Fin 3 → ℝ, Real.exp (-(k / 2) * dotProduct v (fisherSouriauMatrix β *ᵥ v)))⁻¹ =
        (k / (2 * Real.pi)) ^ ((3 : ℝ) / 2) * (fisherSouriauMatrix β).det ^ ((1 : ℝ) / 2)) ∧
      ((∫ v : Fin 3 → ℝ,
          Real.exp (-(k / 2) *
            dotProduct v (fisherSouriauMatrix ((-2 : ℝ) • sl2BasisVec 0) *ᵥ v))) ≠
        (2 * Real.pi / k) ^ ((3 : ℝ) / 2) *
          (fisherSouriauMatrix ((-2 : ℝ) • sl2BasisVec 0)).det ^ ((1 : ℝ) / 2)) :=
  ⟨fisherSouriauMatrix_posDef hβ, fisherSouriau_gaussian_integral hβ hk,
    fisherSouriau_gaussian_integral_inv hβ hk,
    fisherSouriau_gaussian_integral_ne_claimed_eq32 hk⟩

end Papers.arxiv_2609_30976
end
end
