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

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_30976.Preliminaries
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialLinear
public import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Poincaré Half-Plane Symplectic Structure and Equivariant `SL(2, ℝ)` Moment Map

Under standard Lean axioms, this module formalizes Theorem 1 and its proof in Section 3 (`sec3`,
lines 587–754) of Prosper Rosaire Mama Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu,
Michel Bertrand Djiadeu Ngaha, and Nozah Mba Frankel, *"Geometric Dissipation Structures and the
Koszul Form"* (`arXiv:2609.30976v1`), on canonical `Mathlib` and `TauCeti` carriers:
* Manifold & symplectic 2-form `ω_ℍ`: `instIsManifoldRealUpperHalfPlane`, `contMDiff_coe_real`,
  `contMDiff_re`, `contMDiff_im`, `hasMFDerivAt_coe_real`, `mfderiv_coe_real`,
  `poincareSymplecticForm`, `poincareSymplecticForm_eval₂_complex`,
  `isSymplectic_poincareSymplecticForm`, `contMDiff_sl2_smul`, `mfderiv_sl2_smul_apply`,
  `mpullback_smul_poincareSymplecticForm`.
* Infinitesimal `sl(2, ℝ)` action & Wirtinger PDEs: `sl2Exp`, `coe_sl2Exp_smul_zero`–`two`,
  `sl2FundamentalField`, `hasDerivAt_sl2Exp_smul`, `sl2InfinitesimalAction`, `momentCoord₁`–`₃`,
  `wirtingerDz`, `wirtingerDbarz`, `isHamiltonianVectorField_momentCoord₁`–`₃`.
* Equivariant moment map & matrix form: `upperHalfPlaneMomentMap`,
  `isMomentMap_upperHalfPlaneMomentMap`, `momentCocycle_upperHalfPlaneMomentMap`,
  `upperHalfPlaneMomentMatrix`, `coe_upperHalfPlaneMomentMatrix_complex`,
  `upperHalfPlaneMomentMatrix_smul`, `poincareHalfPlane_equivariant_momentMap`.
## Source correspondence & errata
`Manuscript1.tex` (`arXiv:2609.30976v1`, Section 3 `\label{sec3}`, lines 587–754): Theorem 1 and
its proof (`\label{e}`, `\label{e1}`, `\label{e2}`, `\label{e3}`). Errata: None.
-/
public section
noncomputable section
namespace Papers.arxiv_2609_30976
open Bundle Complex Filter Function Matrix Module NormedSpace Set TauCeti Topology UpperHalfPlane
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator MatrixGroups Topology UpperHalfPlane
attribute [local instance] Matrix.linftyOpTopologicalSpace
local notation "sl2R" => LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

/-- Scoped `LieRing` instance on `2 × 2` real matrices via matrix commutator. -/
scoped instance instLieRingMatrixFin2Real : LieRing (Matrix (Fin 2) (Fin 2) ℝ) :=
  LieRing.ofAssociativeRing
/-- Scoped `LieAlgebra ℝ` instance on `2 × 2` real matrices via matrix commutator. -/
scoped instance instLieAlgebraMatrixFin2Real : LieAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  LieAlgebra.ofAssociativeAlgebra

/-! ### 1. Real smooth manifold structure and calculus on `ℍ` -/

/-- Smooth real manifold structure on the Poincaré upper half-plane `ℍ` modeled on `ℂ` over `ℝ`. -/
scoped instance instIsManifoldRealUpperHalfPlane {n : ℕ∞ω} : IsManifold 𝓘(ℝ, ℂ) n ℍ :=
  UpperHalfPlane.isOpenEmbedding_coe.isManifold_singleton
theorem contMDiff_coe_real {n : ℕ∞ω} : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n ((↑) : ℍ → ℂ) :=
  fun _ ↦ contMDiffAt_extChartAt
theorem contMDiffAt_ofComplex_real {n : ℕ∞ω} {w : ℂ} (hw : 0 < w.im) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n UpperHalfPlane.ofComplex w := by
  rw [_root_.contMDiffAt_iff]
  refine ⟨?_, by simpa using ((contDiffAt_id (𝕜 := ℝ)).congr_of_eventuallyEq
      (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex hw)).contDiffWithinAt⟩
  rw [ContinuousAt, nhds_induced, tendsto_comap_iff]
  exact Tendsto.congr' (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex hw).symm
    (by simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hw] using tendsto_id)
theorem contMDiff_re {n : ℕ∞ω} : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) n (fun z : ℍ ↦ z.re) :=
  Complex.reCLM.contDiff.contMDiff.comp contMDiff_coe_real
theorem contMDiff_im {n : ℕ∞ω} : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) n (fun z : ℍ ↦ z.im) :=
  Complex.imCLM.contDiff.contMDiff.comp contMDiff_coe_real
theorem hasMFDerivAt_coe_real (z : ℍ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℍ → ℂ) z (ContinuousLinearMap.id ℝ ℂ) :=
  TauCeti.hasMFDerivAt_extChartAt_self (I := 𝓘(ℝ, ℂ)) z
theorem mfderiv_coe_real (z : ℍ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℍ → ℂ) z = ContinuousLinearMap.id ℝ ℂ :=
  (hasMFDerivAt_coe_real z).mfderiv
theorem hasMFDerivAt_comp_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℂ → E} {L : ℂ →L[ℝ] E} (z : ℍ) (hF : HasFDerivAt F L (z : ℂ)) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℍ ↦ F (w : ℂ)) z L :=
  (hF.hasMFDerivAt.comp z (hasMFDerivAt_coe_real z)).congr_mfderiv (by ext; rfl)
theorem mvfderiv_comp_coe {F : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ} (z : ℍ) (hF : HasFDerivAt F L (z : ℂ)) :
    mvfderiv 𝓘(ℝ, ℂ) (fun w : ℍ ↦ F (w : ℂ)) z = L := by
  ext v; rw [mvfderiv_apply_eq_mfderiv_apply, (hasMFDerivAt_comp_coe z hF).mfderiv]; rfl
private theorem hasFDerivAt_div_real {f g : ℂ → ℝ} {f' g' : ℂ →L[ℝ] ℝ} {w : ℂ}
    (hf : HasFDerivAt f f' w) (hg : HasFDerivAt g g' w) (hw : g w ≠ 0) :
    HasFDerivAt (fun u ↦ f u / g u) ((1 / g w) • f' - (f w / g w ^ 2) • g') w := by
  have hinv : HasFDerivAt (fun u ↦ (g u)⁻¹) ((-(g w ^ 2)⁻¹) • g') w :=
    ((hasFDerivAt_inv hw).comp w hg).congr_fderiv (by ext v; simp [smul_eq_mul, mul_comm])
  refine ((hf.mul hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
  ext v; simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  field_simp [hw]; ring

/-! ### 2. Kähler / Poincaré symplectic 2-form `ω_ℍ` and `SL(2, ℝ)` invariance -/

private def complexAreaSymplecticForm : TauCeti.SymplecticForm ℂ where
  toBilinForm := LinearMap.mk₂ ℝ (fun u v : ℂ ↦ u.re * v.im - u.im * v.re)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  isAlt u := by simp; ring
  nondegenerate := ⟨fun u hu ↦ Complex.ext (by simpa using hu Complex.I)
      (by simp; linarith [show -u.im = 0 by simpa using hu 1]),
    fun v hv ↦ Complex.ext (by simp; linarith [show -v.re = 0 by simpa using hv Complex.I])
      (by simpa using hv 1)⟩
private def poincareDensityMap : C^∞⟮𝓘(ℝ, ℂ), ℍ; ℝ⟯ :=
  ⟨fun z : ℍ ↦ 1 / z.im ^ 2,
    contMDiff_const.div₀ (contMDiff_im.pow 2) fun z ↦ pow_ne_zero 2 z.im_ne_zero⟩
/-- The Poincaré / Kähler symplectic two-form `ω_ℍ = (dx ∧ dy) / y^2` on `ℍ`. -/
def poincareSymplecticForm : TauCeti.SmoothTwoForm 𝓘(ℝ, ℂ) ℍ :=
  TauCeti.SmoothForm.funSMulₗ poincareDensityMap
    (TauCeti.SmoothForm.mpullback ((↑) : ℍ → ℂ) contMDiff_coe_real
      complexAreaSymplecticForm.constSmooth)
theorem poincareSymplecticForm_eval₂ (z : ℍ) (u v : TangentSpace 𝓘(ℝ, ℂ) z) :
    SmoothBundleForm.eval₂ poincareSymplecticForm z u v =
      (u.re * v.im - u.im * v.re) / z.im ^ 2 := by
  let uc : ℂ := u; let vc : ℂ := v
  rw [poincareSymplecticForm, SmoothBundleForm.eval₂_apply,
    congrFun (TauCeti.SmoothForm.coe_funSMulₗ poincareDensityMap _) z,
    ContinuousAlternatingMap.smul_apply, ← SmoothBundleForm.eval₂_apply,
    TauCeti.SmoothForm.eval₂_mpullback, mfderiv_coe_real, smul_eq_mul]
  change (1 / z.im ^ 2) * SmoothBundleForm.eval₂ complexAreaSymplecticForm.constSmooth (z : ℂ)
    uc vc = (uc.re * vc.im - uc.im * vc.re) / z.im ^ 2
  rw [TauCeti.SymplecticForm.constSmooth_apply]; simp [complexAreaSymplecticForm]; ring
@[simp] theorem poincareSymplecticForm_apply (z : ℍ) (u v : TangentSpace 𝓘(ℝ, ℂ) z) :
    poincareSymplecticForm.1 z ![u, v] = (u.re * v.im - u.im * v.re) / z.im ^ 2 := by
  rw [← SmoothBundleForm.eval₂_apply, poincareSymplecticForm_eval₂]
/-- Complex Wirtinger expression `ω_ℍ = (-2i / (z - z̄)^2) dz ∧ dz̄` on `ℍ`. -/
theorem poincareSymplecticForm_eval₂_complex (z : ℍ) (u v : ℂ) :
    ((SmoothBundleForm.eval₂ poincareSymplecticForm z u v : ℝ) : ℂ) =
      (-2 * Complex.I / ((z : ℂ) - starRingEnd ℂ (z : ℂ)) ^ 2) *
        (u * starRingEnd ℂ v - v * starRingEnd ℂ u) := by
  have hsub : (z : ℂ) - starRingEnd ℂ (z : ℂ) = 2 * Complex.I * (z.im : ℂ) :=
    Complex.ext (by simp) (by simp; ring)
  have hwedge : u * starRingEnd ℂ v - v * starRingEnd ℂ u =
      -2 * Complex.I * ((u.re * v.im - u.im * v.re : ℝ) : ℂ) :=
    Complex.ext (by simp; ring) (by simp; ring)
  rw [poincareSymplecticForm_eval₂ z u v, hsub, hwedge]; push_cast
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr z.im_ne_zero]
theorem isClosed_poincareSymplecticForm : poincareSymplecticForm.IsClosed :=
  TauCeti.SmoothForm.isClosed_of_finrank_le (by simp [Complex.finrank_real_complex])
    poincareSymplecticForm
theorem isNondegenerate_poincareSymplecticForm : poincareSymplecticForm.IsNondegenerate := by
  rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft]; intro z u hu; let uc : ℂ := u
  have hsq : z.im ^ 2 ≠ 0 := pow_ne_zero 2 z.im_ne_zero
  have hI := (poincareSymplecticForm_eval₂ z uc (Complex.I : ℂ)).symm.trans (hu (Complex.I : ℂ))
  have h1 := (poincareSymplecticForm_eval₂ z uc (1 : ℂ)).symm.trans (hu (1 : ℂ))
  simp only [Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, div_eq_zero_iff, hsq,
    or_false] at hI h1
  exact @Complex.ext uc 0 (by simp; linarith) (by simp; linarith)
/-- Symplecticity of the Poincaré two-form `ω_ℍ` on `ℍ`. -/
theorem isSymplectic_poincareSymplecticForm : poincareSymplecticForm.IsSymplectic :=
  ⟨isClosed_poincareSymplecticForm, isNondegenerate_poincareSymplecticForm⟩

private def sl2MoebiusComplex (g : SL(2, ℝ)) (w : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))
private theorem sl2_det_eq_one (g : SL(2, ℝ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := Matrix.SpecialLinearGroup.det_coe g; rwa [Matrix.det_fin_two] at h
private theorem sl2_denom_ne_zero (g : SL(2, ℝ)) (z : ℍ) :
    (g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ) ≠ 0 := by
  refine UpperHalfPlane.linear_ne_zero z fun h0 ↦ ?_
  have hdet := sl2_det_eq_one g
  rw [show g 1 0 = 0 from congrFun h0 0, show g 1 1 = 0 from congrFun h0 1] at hdet
  norm_num at hdet
private theorem hasDerivAt_sl2MoebiusComplex (g : SL(2, ℝ)) (z : ℍ) :
    HasDerivAt (sl2MoebiusComplex g)
      (1 / ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) ^ 2) (z : ℂ) := by
  have hdet : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 :=
    mod_cast sl2_det_eq_one g
  refine ((((hasDerivAt_id (z : ℂ)).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)).div
    (((hasDerivAt_id (z : ℂ)).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ))
    (sl2_denom_ne_zero g z)).congr_deriv ?_
  simp only [id, mul_one]; congr 1; linear_combination hdet
/-- Smoothness of the `SL(2, ℝ)` Möbius action `z ↦ g • z` on `ℍ` over `ℝ`. -/
theorem contMDiff_sl2_smul {n : ℕ∞ω} (g : SL(2, ℝ)) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n (fun z : ℍ ↦ g • z) := by
  intro z
  have hcdC : ContDiffAt ℂ n (sl2MoebiusComplex g) (z : ℂ) :=
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).div
      ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const) (sl2_denom_ne_zero g z)
  have hgz : sl2MoebiusComplex g (z : ℂ) = ((g • z : ℍ) : ℂ) := by
    simp [sl2MoebiusComplex, UpperHalfPlane.coe_specialLinearGroup_apply]
  have hcomp : (fun w : ℍ ↦ g • w) =
      fun w : ℍ ↦ UpperHalfPlane.ofComplex (sl2MoebiusComplex g (w : ℂ)) :=
    funext fun w ↦ by
      rw [show sl2MoebiusComplex g (w : ℂ) = ((g • w : ℍ) : ℂ) by
        simp [sl2MoebiusComplex, UpperHalfPlane.coe_specialLinearGroup_apply],
        UpperHalfPlane.ofComplex_apply]
  rw [hcomp]
  exact (contMDiffAt_ofComplex_real (hgz ▸ (g • z).im_pos)).comp z
    ((hcdC.restrict_scalars ℝ).contMDiffAt.comp z (contMDiff_coe_real z))
theorem mfderiv_sl2_smul_apply (g : SL(2, ℝ)) (z : ℍ) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℍ ↦ g • w) z v =
      (v / ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) ^ 2 : ℂ) := by
  have h1 := congrArg (fun L ↦ L v) (mfderiv_comp z
    (hasMFDerivAt_coe_real (g • z)).mdifferentiableAt
    ((contMDiff_sl2_smul (n := ∞) g).mdifferentiable (by simp) z))
  rw [mfderiv_coe_real] at h1
  dsimp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.id_apply] at h1
  have hcomp : (((↑) : ℍ → ℂ) ∘ fun w : ℍ ↦ g • w) = fun w : ℍ ↦ sl2MoebiusComplex g (w : ℂ) :=
    funext fun w ↦ by simp [sl2MoebiusComplex, UpperHalfPlane.coe_specialLinearGroup_apply]
  have hf := (hasDerivAt_sl2MoebiusComplex g z).hasFDerivAt.restrictScalars ℝ
  have h2 := congrArg (fun L ↦ L v) (hasMFDerivAt_comp_coe z hf).mfderiv
  rw [← hcomp] at h2; exact h1.symm.trans (h2.trans (mul_one_div v _))
theorem sl2_smul_im (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).im = z.im / ‖(g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)‖ ^ 2 := by
  have hnsq := (Complex.normSq_pos.mpr (sl2_denom_ne_zero g z)).ne'
  rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.sq_norm, Complex.div_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, add_zero, sub_zero]
  field_simp [hnsq]; linear_combination sl2_det_eq_one g
/-- Pullback invariance `(g • ·)* ω_ℍ = ω_ℍ` of `poincareSymplecticForm` under `SL(2, ℝ)`. -/
@[simp] theorem mpullback_smul_poincareSymplecticForm (g : SL(2, ℝ)) :
    TauCeti.SmoothForm.mpullback (fun z : ℍ ↦ g • z) (contMDiff_sl2_smul g)
      poincareSymplecticForm = poincareSymplecticForm := by
  apply SmoothBundleForm.ext_eval₂; intro z u v
  let uc : ℂ := u; let vc : ℂ := v; set D : ℂ := (g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)
  rw [TauCeti.SmoothForm.eval₂_mpullback]
  change SmoothBundleForm.eval₂ poincareSymplecticForm (g • z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℍ ↦ g • w) z uc)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℍ ↦ g • w) z vc) =
    SmoothBundleForm.eval₂ poincareSymplecticForm z uc vc
  rw [mfderiv_sl2_smul_apply, mfderiv_sl2_smul_apply]
  have he1 := poincareSymplecticForm_eval₂ (g • z) (uc / D ^ 2) (vc / D ^ 2)
  have he2 := poincareSymplecticForm_eval₂ z uc vc
  have hnormD : ‖D‖ ≠ 0 := norm_ne_zero_iff.mpr (sl2_denom_ne_zero g z)
  have hw : ((uc / D ^ 2).re * (vc / D ^ 2).im - (uc / D ^ 2).im * (vc / D ^ 2).re) =
      (uc.re * vc.im - uc.im * vc.re) / ‖D‖ ^ 4 := by
    set w : ℂ := (D ^ 2)⁻¹
    have hnorm : w.re ^ 2 + w.im ^ 2 = 1 / ‖D‖ ^ 4 := by
      rw [show w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring,
        norm_inv, norm_pow]; field_simp [hnormD]
    simpa [div_eq_mul_inv, w] using (show (uc * w).re * (vc * w).im - (uc * w).im * (vc * w).re =
      (w.re ^ 2 + w.im ^ 2) * (uc.re * vc.im - uc.im * vc.re) by
        simp only [Complex.mul_re, Complex.mul_im]; ring).trans (by rw [hnorm]; ring)
  refine he1.trans (Eq.trans ?_ he2.symm)
  rw [hw, sl2_smul_im]; field_simp [hnormD, z.im_ne_zero]; rfl

/-! ### 3. One-parameter subgroups `exp(t α_i)` and infinitesimal `sl(2, ℝ)` action -/

/-- Lie exponential map `exp : sl(2, ℝ) → SL(2, ℝ)` via the matrix exponential. -/
def sl2Exp (A : sl2R) : SL(2, ℝ) := ⟨NormedSpace.exp A.1, Matrix.det_exp_eq_one_of_mem_sl A.1 A.2⟩
theorem sl2Exp_def (A : sl2R) :
    sl2Exp A = ⟨NormedSpace.exp A.1, Matrix.det_exp_eq_one_of_mem_sl A.1 A.2⟩ := (rfl)
@[simp] theorem coe_sl2Exp (A : sl2R) :
    (sl2Exp A : Matrix (Fin 2) (Fin 2) ℝ) = NormedSpace.exp A.1 := (rfl)
@[simp] theorem sl2Exp_zero : sl2Exp 0 = 1 := by ext i j; simp [sl2Exp]
private theorem matrix_exp_smul_eq_of_hasDerivAt (A : Matrix (Fin 2) (Fin 2) ℝ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (h0 : M 0 = 1)
    (hd : ∀ t : ℝ, HasDerivAt M (A * M t) t) (t : ℝ) : NormedSpace.exp (t • A) = M t := by
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ NormedSpace.exp (u • (-A)) * M u
  have hF (u : ℝ) : HasDerivAt F 0 u :=
    ((_root_.hasDerivAt_exp_smul_const (-A) u).mul (hd u)).congr_deriv (by simp [Matrix.mul_assoc])
  have hFt : NormedSpace.exp (-(t • A)) * M t = 1 := by
    simpa [F, smul_neg, h0] using is_const_of_deriv_eq_zero
      (fun u ↦ (hF u).differentiableAt) (fun u ↦ (hF u).deriv) t 0
  calc NormedSpace.exp (t • A)
      = NormedSpace.exp (t • A) * (NormedSpace.exp (-(t • A)) * M t) := by rw [hFt, mul_one]
    _ = M t := Matrix.exp_mul_exp_neg_mul (t • A) (M t)
private theorem hasDerivAt_mat2 {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun u ↦ mat2 (a u) (b u) (c u) (d u)) (mat2 a' b' c' d') t := by
  refine ((((ha.smul_const (mat2 1 0 0 0)).add (hb.smul_const (mat2 0 1 0 0))).add
    ((hc.smul_const (mat2 0 0 1 0)).add (hd.smul_const (mat2 0 0 0 1)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem coe_sl2Exp_smul_zero (t : ℝ) :
    (sl2Exp (t • sl2BasisVec 0) : Matrix (Fin 2) (Fin 2) ℝ) =
      mat2 (Real.cos t) (Real.sin t) (-Real.sin t) (Real.cos t) := by
  rw [coe_sl2Exp, Submodule.coe_smul_of_tower, coe_sl2BasisVec]
  refine matrix_exp_smul_eq_of_hasDerivAt (sl2BasisMat 0)
    (fun u ↦ mat2 (Real.cos u) (Real.sin u) (-Real.sin u) (Real.cos u))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (fun u ↦ ?_) t
  refine (hasDerivAt_mat2 (Real.hasDerivAt_cos u) (Real.hasDerivAt_sin u)
    (Real.hasDerivAt_sin u).neg (Real.hasDerivAt_cos u)).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem coe_sl2Exp_smul_one (t : ℝ) :
    (sl2Exp (t • sl2BasisVec 1) : Matrix (Fin 2) (Fin 2) ℝ) =
      mat2 (Real.exp t) 0 0 (Real.exp (-t)) := by
  rw [coe_sl2Exp, Submodule.coe_smul_of_tower, coe_sl2BasisVec]
  refine matrix_exp_smul_eq_of_hasDerivAt (sl2BasisMat 1)
    (fun u ↦ mat2 (Real.exp u) 0 0 (Real.exp (-u)))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (fun u ↦ ?_) t
  have hneg : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-u)) u :=
    ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).congr_deriv (by ring)
  refine (hasDerivAt_mat2 (Real.hasDerivAt_exp u) (hasDerivAt_const u 0)
    (hasDerivAt_const u 0) hneg).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem coe_sl2Exp_smul_two (t : ℝ) :
    (sl2Exp (t • sl2BasisVec 2) : Matrix (Fin 2) (Fin 2) ℝ) =
      mat2 (Real.cosh t) (Real.sinh t) (Real.sinh t) (Real.cosh t) := by
  rw [coe_sl2Exp, Submodule.coe_smul_of_tower, coe_sl2BasisVec]
  refine matrix_exp_smul_eq_of_hasDerivAt (sl2BasisMat 2)
    (fun u ↦ mat2 (Real.cosh u) (Real.sinh u) (Real.sinh u) (Real.cosh u))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (fun u ↦ ?_) t
  refine (hasDerivAt_mat2 (Real.hasDerivAt_cosh u) (Real.hasDerivAt_sinh u)
    (Real.hasDerivAt_sinh u) (Real.hasDerivAt_cosh u)).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Complex polynomial value `X_A(z) = -c z^2 + (a - d) z + b : ℂ` of the fundamental field. -/
def sl2FundamentalComplex (A : sl2R) (z : ℍ) : ℂ :=
  (-(A.1 1 0 : ℂ)) * (z : ℂ) ^ 2 + ((A.1 0 0 - A.1 1 1 : ℝ) : ℂ) * (z : ℂ) + (A.1 0 1 : ℂ)
@[simp] theorem sl2FundamentalComplex_apply (A : sl2R) (z : ℍ) :
    sl2FundamentalComplex A z =
      (-(A.1 1 0 : ℂ)) * (z : ℂ) ^ 2 + ((A.1 0 0 - A.1 1 1 : ℝ) : ℂ) * (z : ℂ) + (A.1 0 1 : ℂ) :=
  (rfl)
/-- Fundamental vector field `X_A(z)` in `TangentSpace 𝓘(ℝ, ℂ) z` generated by `A ∈ sl(2, ℝ)`. -/
def sl2FundamentalField (A : sl2R) (z : ℍ) : TangentSpace 𝓘(ℝ, ℂ) z := sl2FundamentalComplex A z
theorem sl2FundamentalField_def (A : sl2R) (z : ℍ) :
    sl2FundamentalField A z = sl2FundamentalComplex A z := (rfl)
@[simp] theorem sl2FundamentalField_basis_zero (z : ℍ) :
    sl2FundamentalField (sl2BasisVec 0) z = ((1 : ℂ) + (z : ℂ) ^ 2) := by
  rw [sl2FundamentalField_def]
  change sl2FundamentalComplex (sl2BasisVec 0) z = (1 : ℂ) + (z : ℂ) ^ 2; simp; ring
@[simp] theorem sl2FundamentalField_basis_one (z : ℍ) :
    sl2FundamentalField (sl2BasisVec 1) z = ((2 : ℂ) * (z : ℂ)) := by
  rw [sl2FundamentalField_def]
  change sl2FundamentalComplex (sl2BasisVec 1) z = (2 : ℂ) * (z : ℂ)
  simp only [sl2FundamentalComplex_apply, coe_sl2BasisVec, sl2BasisMat_one, mat2_apply_00,
    mat2_apply_01, mat2_apply_10, mat2_apply_11]; push_cast; ring
@[simp] theorem sl2FundamentalField_basis_two (z : ℍ) :
    sl2FundamentalField (sl2BasisVec 2) z = ((1 : ℂ) - (z : ℂ) ^ 2) := by
  rw [sl2FundamentalField_def]
  change sl2FundamentalComplex (sl2BasisVec 2) z = (1 : ℂ) - (z : ℂ) ^ 2; simp; ring

private def mat2EntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private theorem hasDerivAt_sl2Exp_entry_zero (A : sl2R) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ (sl2Exp (t • A)).1 i j) (A.1 i j) 0 := by
  have h := _root_.hasDerivAt_exp_smul_const A.1 (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact (mat2EntryCLM i j).hasFDerivAt.comp_hasDerivAt 0 h
/-- Infinitesimal generator formula `d/dt|_{t=0} (exp(t A) • z) = X_A(z)` on `ℍ`. -/
theorem hasDerivAt_sl2Exp_smul (A : sl2R) (z : ℍ) :
    HasDerivAt (fun t : ℝ ↦ ((sl2Exp (t • A) • z : ℍ) : ℂ)) (sl2FundamentalField A z) 0 := by
  have hentry (i j : Fin 2) :
      HasDerivAt (fun t : ℝ ↦ (((sl2Exp (t • A)).1 i j : ℝ) : ℂ)) (A.1 i j : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_sl2Exp_entry_zero A i j)
  have hnum : HasDerivAt
      (fun t : ℝ ↦ (((sl2Exp (t • A)).1 0 0 : ℝ) : ℂ) * (z : ℂ) + ((sl2Exp (t • A)).1 0 1 : ℝ))
      ((A.1 0 0 : ℂ) * (z : ℂ) + (A.1 0 1 : ℂ)) 0 :=
    ((hentry 0 0).mul_const (z : ℂ)).add (hentry 0 1)
  have hden : HasDerivAt
      (fun t : ℝ ↦ (((sl2Exp (t • A)).1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((sl2Exp (t • A)).1 1 1 : ℝ))
      ((A.1 1 0 : ℂ) * (z : ℂ) + (A.1 1 1 : ℂ)) 0 :=
    ((hentry 1 0).mul_const (z : ℂ)).add (hentry 1 1)
  have hden0 : (((sl2Exp ((0 : ℝ) • A)).1 1 0 : ℝ) : ℂ) * (z : ℂ) +
      (((sl2Exp ((0 : ℝ) • A)).1 1 1 : ℝ) : ℂ) = 1 := by simp
  rw [sl2FundamentalField_def]
  refine ((hnum.div hden (by rw [hden0]; exact one_ne_zero)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [UpperHalfPlane.coe_specialLinearGroup_apply]))
    |>.congr_deriv ?_
  have hnum0 : (((sl2Exp ((0 : ℝ) • A)).1 0 0 : ℝ) : ℂ) * (z : ℂ) +
      (((sl2Exp ((0 : ℝ) • A)).1 0 1 : ℝ) : ℂ) = (z : ℂ) := by simp
  rw [hnum0, hden0, sl2FundamentalComplex_apply]; push_cast; ring

/-! ### 4. First integrals `J₁, J₂, J₃`, Wirtinger PDEs, and Hamiltonian equations -/

/-- First Hamiltonian integral `J₁(z) = -(1 + x^2 + y^2) / y` on `ℍ`. -/
def momentCoord₁ (z : ℍ) : ℝ := -(1 + z.re ^ 2 + z.im ^ 2) / z.im
@[simp] theorem momentCoord₁_apply (z : ℍ) :
    momentCoord₁ z = -(1 + z.re ^ 2 + z.im ^ 2) / z.im := (rfl)
/-- Second Hamiltonian integral `J₂(z) = -2 x / y` on `ℍ`. -/
def momentCoord₂ (z : ℍ) : ℝ := -2 * z.re / z.im
@[simp] theorem momentCoord₂_apply (z : ℍ) : momentCoord₂ z = -2 * z.re / z.im := (rfl)
/-- Third Hamiltonian integral `J₃(z) = (x^2 + y^2 - 1) / y` on `ℍ`. -/
def momentCoord₃ (z : ℍ) : ℝ := (z.re ^ 2 + z.im ^ 2 - 1) / z.im
@[simp] theorem momentCoord₃_apply (z : ℍ) : momentCoord₃ z = (z.re ^ 2 + z.im ^ 2 - 1) / z.im :=
  (rfl)
theorem momentCoord₁_lt_zero (z : ℍ) : momentCoord₁ z < 0 :=
  div_neg_of_neg_of_pos (by nlinarith [sq_nonneg z.re, sq_nonneg z.im]) z.im_pos
theorem momentCoord₁_sq_sub_sq (z : ℍ) :
    momentCoord₁ z ^ 2 - momentCoord₂ z ^ 2 - momentCoord₃ z ^ 2 = 4 := by
  simp only [momentCoord₁_apply, momentCoord₂_apply, momentCoord₃_apply]
  field_simp [z.im_ne_zero]; ring
theorem contMDiff_momentCoord₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ momentCoord₁ :=
  (((contMDiff_const.add (contMDiff_re.pow 2)).add (contMDiff_im.pow 2)).neg).div₀
    contMDiff_im fun z ↦ z.im_ne_zero
theorem contMDiff_momentCoord₂ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ momentCoord₂ :=
  (contMDiff_const.mul contMDiff_re).div₀ contMDiff_im fun z ↦ z.im_ne_zero
theorem contMDiff_momentCoord₃ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ momentCoord₃ :=
  (((contMDiff_re.pow 2).add (contMDiff_im.pow 2)).sub contMDiff_const).div₀
    contMDiff_im fun z ↦ z.im_ne_zero
private theorem coe_sub_conj_eq (z : ℍ) :
    (z : ℂ) - starRingEnd ℂ (z : ℂ) = 2 * Complex.I * (z.im : ℂ) :=
  Complex.ext (by simp) (by simp; ring)
private theorem coe_add_conj_eq (z : ℍ) : (z : ℂ) + starRingEnd ℂ (z : ℂ) = 2 * (z.re : ℂ) :=
  Complex.ext (by simp; ring) (by simp)
private theorem coe_mul_conj_eq (z : ℍ) :
    (z : ℂ) * starRingEnd ℂ (z : ℂ) = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) :=
  Complex.ext (by simp [sq]) (by simp [sq]; ring)
theorem momentCoord₁_complex (z : ℍ) : (momentCoord₁ z : ℂ) =
    -2 * Complex.I * (1 + (z : ℂ) * starRingEnd ℂ (z : ℂ)) / ((z : ℂ) - starRingEnd ℂ (z : ℂ)) := by
  rw [momentCoord₁_apply, coe_sub_conj_eq, coe_mul_conj_eq]; push_cast
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr z.im_ne_zero]; ring
theorem momentCoord₂_complex (z : ℍ) : (momentCoord₂ z : ℂ) =
    -2 * Complex.I * ((z : ℂ) + starRingEnd ℂ (z : ℂ)) / ((z : ℂ) - starRingEnd ℂ (z : ℂ)) := by
  rw [momentCoord₂_apply, coe_sub_conj_eq, coe_add_conj_eq]; push_cast
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr z.im_ne_zero]
theorem momentCoord₃_complex (z : ℍ) : (momentCoord₃ z : ℂ) =
    -2 * Complex.I * (1 - (z : ℂ) * starRingEnd ℂ (z : ℂ)) / ((z : ℂ) - starRingEnd ℂ (z : ℂ)) := by
  rw [momentCoord₃_apply, coe_sub_conj_eq, coe_mul_conj_eq]; push_cast
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr z.im_ne_zero]; ring

/-- Holomorphic Wirtinger operator `∂/∂z = (1/2) (∂_x - i ∂_y)` on `ℂ → ℂ`. -/
def wirtingerDz (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  (2⁻¹ : ℂ) * (fderiv ℝ F w 1 - Complex.I * fderiv ℝ F w Complex.I)
theorem wirtingerDz_def (F : ℂ → ℂ) (w : ℂ) :
    wirtingerDz F w = (2⁻¹ : ℂ) * (fderiv ℝ F w 1 - Complex.I * fderiv ℝ F w Complex.I) := (rfl)
/-- Antiholomorphic Wirtinger operator `∂/∂z̄ = (1/2) (∂_x + i ∂_y)` on `ℂ → ℂ`. -/
def wirtingerDbarz (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  (2⁻¹ : ℂ) * (fderiv ℝ F w 1 + Complex.I * fderiv ℝ F w Complex.I)
theorem wirtingerDbarz_def (F : ℂ → ℂ) (w : ℂ) :
    wirtingerDbarz F w = (2⁻¹ : ℂ) * (fderiv ℝ F w 1 + Complex.I * fderiv ℝ F w Complex.I) := (rfl)
theorem fderiv_eq_wirtingerDz_add_wirtingerDbarz {F : ℂ → ℂ} {w : ℂ} (v : ℂ) :
    fderiv ℝ F w v = wirtingerDz F w * v + wirtingerDbarz F w * starRingEnd ℂ v := by
  conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I from Complex.ext (by simp) (by simp)]
  rw [map_add, map_smul, map_smul, wirtingerDz_def, wirtingerDbarz_def]
  have hre : (v.re : ℂ) = (2⁻¹ : ℂ) * (v + starRingEnd ℂ v) := Complex.ext (by simp; ring) (by simp)
  have him : (v.im : ℂ) = (-2⁻¹ : ℂ) * Complex.I * (v - starRingEnd ℂ v) :=
    Complex.ext (by simp; ring) (by simp)
  change (v.re : ℂ) * fderiv ℝ F w 1 + (v.im : ℂ) * fderiv ℝ F w Complex.I = _
  rw [hre, him]; ring
theorem poincareSymplecticForm_interior_sl2FundamentalField_complex (A : sl2R) (z : ℍ) (v : ℂ) :
    ((SmoothBundleForm.eval₂ poincareSymplecticForm z (sl2FundamentalField A z) v : ℝ) : ℂ) =
      (-2 * Complex.I / ((z : ℂ) - starRingEnd ℂ (z : ℂ)) ^ 2) *
        (sl2FundamentalComplex A z * starRingEnd ℂ v -
          starRingEnd ℂ (sl2FundamentalComplex A z) * v) := by
  rw [sl2FundamentalField_def, poincareSymplecticForm_eval₂_complex]; ring

private def quadOverIm (p q r : ℝ) (w : ℂ) : ℝ :=
  (p + q * w.re + r * (w.re ^ 2 + w.im ^ 2)) / w.im
private theorem hasFDerivAt_quadOverIm (p q r : ℝ) (z : ℍ) :
    HasFDerivAt (quadOverIm p q r)
      (((q + 2 * r * z.re) / z.im) • Complex.reCLM +
        ((-p - q * z.re - r * z.re ^ 2 + r * z.im ^ 2) / z.im ^ 2) • Complex.imCLM) (z : ℂ) := by
  have hnum := ((hasFDerivAt_const p (z : ℂ)).add (Complex.reCLM.hasFDerivAt.const_mul q)).add
    (((Complex.reCLM.hasFDerivAt.pow 2).add (Complex.imCLM.hasFDerivAt.pow 2)).const_mul r)
  refine ((hasFDerivAt_div_real hnum Complex.imCLM.hasFDerivAt z.im_ne_zero).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v; simp only [Pi.add_apply, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    _root_.zero_apply, Complex.reCLM_apply, Complex.imCLM_apply, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im, smul_eq_mul]
  field_simp [z.im_ne_zero]; ring
private theorem wirtinger_quadOverIm (p q r : ℝ) (g : ℍ → ℝ)
    (hg : ∀ w : ℍ, g w = quadOverIm p q r (w : ℂ)) (z : ℍ) :
    wirtingerDz (fun w : ℂ ↦ (g (UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) =
      -2 * Complex.I * ((p : ℂ) + (q : ℂ) * starRingEnd ℂ (z : ℂ) +
        (r : ℂ) * starRingEnd ℂ (z : ℂ) ^ 2) / ((z : ℂ) - starRingEnd ℂ (z : ℂ)) ^ 2 ∧
    wirtingerDbarz (fun w : ℂ ↦ (g (UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) =
      2 * Complex.I * ((p : ℂ) + (q : ℂ) * (z : ℂ) + (r : ℂ) * (z : ℂ) ^ 2) /
        ((z : ℂ) - starRingEnd ℂ (z : ℂ)) ^ 2 := by
  have hev : (fun w : ℂ ↦ (g (UpperHalfPlane.ofComplex w) : ℂ)) =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ ↦ (quadOverIm p q r w : ℂ) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [hg, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have hFG := (Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ)
    (hasFDerivAt_quadOverIm p q r z)).congr_of_eventuallyEq hev
  have him : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
  have hz : (z : ℂ) = (z.re : ℂ) + Complex.I * (z.im : ℂ) := Complex.ext (by simp) (by simp)
  have hzb : starRingEnd ℂ (z : ℂ) = (z.re : ℂ) - Complex.I * (z.im : ℂ) :=
    Complex.ext (by simp) (by simp)
  rw [wirtingerDz_def, wirtingerDbarz_def, hFG.fderiv, coe_sub_conj_eq]
  simp only [_root_.add_apply, _root_.smul_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul, mul_zero, mul_one, add_zero,
    zero_add]
  refine ⟨?_, ?_⟩
  · rw [hzb]; push_cast; field_simp [Complex.I_ne_zero, him]; ring_nf; simp [Complex.I_sq]; ring
  · conv_rhs => rw [hz]
    push_cast; field_simp [Complex.I_ne_zero, him]; ring_nf; simp [Complex.I_sq]; ring

theorem wirtingerDz_momentCoord₁ (z : ℍ) :
    wirtingerDz (fun w : ℂ ↦ (momentCoord₁ (UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) =
      2 * Complex.I * (1 + starRingEnd ℂ (z : ℂ) ^ 2) / ((z : ℂ) - starRingEnd ℂ (z : ℂ)) ^ 2 :=
  ((wirtinger_quadOverIm (-1) 0 (-1) momentCoord₁ (fun _ ↦ by simp [quadOverIm]; ring) z).1).trans
    (by push_cast; ring)
theorem wirtingerDbarz_momentCoord₁ (z : ℍ) :
    wirtingerDbarz (fun w : ℂ ↦ (momentCoord₁ (UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) =
      -2 * Complex.I * (1 + (z : ℂ) ^ 2) / ((z : ℂ) - starRingEnd ℂ (z : ℂ)) ^ 2 :=
  ((wirtinger_quadOverIm (-1) 0 (-1) momentCoord₁ (fun _ ↦ by simp [quadOverIm]; ring) z).2).trans
    (by push_cast; ring)
theorem wirtingerDz_momentCoord₂ (z : ℍ) :
    wirtingerDz (fun w : ℂ ↦ (momentCoord₂ (UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) =
      4 * Complex.I * starRingEnd ℂ (z : ℂ) / ((z : ℂ) - starRingEnd ℂ (z : ℂ)) ^ 2 :=
  ((wirtinger_quadOverIm 0 (-2) 0 momentCoord₂ (fun _ ↦ by simp [quadOverIm]) z).1).trans
    (by push_cast; ring)
theorem wirtingerDbarz_momentCoord₂ (z : ℍ) :
    wirtingerDbarz (fun w : ℂ ↦ (momentCoord₂ (UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) =
      -4 * Complex.I * (z : ℂ) / ((z : ℂ) - starRingEnd ℂ (z : ℂ)) ^ 2 :=
  ((wirtinger_quadOverIm 0 (-2) 0 momentCoord₂ (fun _ ↦ by simp [quadOverIm]) z).2).trans
    (by push_cast; ring)
theorem wirtingerDz_momentCoord₃ (z : ℍ) :
    wirtingerDz (fun w : ℂ ↦ (momentCoord₃ (UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) =
      2 * Complex.I * (1 - starRingEnd ℂ (z : ℂ) ^ 2) / ((z : ℂ) - starRingEnd ℂ (z : ℂ)) ^ 2 :=
  ((wirtinger_quadOverIm (-1) 0 1 momentCoord₃ (fun _ ↦ by simp [quadOverIm]; ring) z).1).trans
    (by push_cast; ring)
theorem wirtingerDbarz_momentCoord₃ (z : ℍ) :
    wirtingerDbarz (fun w : ℂ ↦ (momentCoord₃ (UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) =
      -2 * Complex.I * (1 - (z : ℂ) ^ 2) / ((z : ℂ) - starRingEnd ℂ (z : ℂ)) ^ 2 :=
  ((wirtinger_quadOverIm (-1) 0 1 momentCoord₃ (fun _ ↦ by simp [quadOverIm]; ring) z).2).trans
    (by push_cast; ring)

private theorem isHamiltonianVectorField_quadOverIm (p q r : ℝ) (g : ℍ → ℝ) (A : sl2R)
    (hg : ∀ w : ℍ, g w = quadOverIm p q r (w : ℂ))
    (hX : ∀ w : ℍ, sl2FundamentalComplex A w =
      -(p : ℂ) - (q : ℂ) * (w : ℂ) - (r : ℂ) * (w : ℂ) ^ 2) :
    poincareSymplecticForm.IsHamiltonianVectorField g (sl2FundamentalField A) := by
  rw [TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff]; intro z v; let vc : ℂ := v
  rw [poincareSymplecticForm_eval₂, sl2FundamentalField_def, funext hg,
    mvfderiv_comp_coe z (hasFDerivAt_quadOverIm p q r z)]
  change ((sl2FundamentalComplex A z).re * vc.im - (sl2FundamentalComplex A z).im * vc.re) /
      z.im ^ 2 =
    (((q + 2 * r * z.re) / z.im) • Complex.reCLM +
      ((-p - q * z.re - r * z.re ^ 2 + r * z.im ^ 2) / z.im ^ 2) • Complex.imCLM) vc
  rw [hX z]; simp only [sq, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im, _root_.add_apply, _root_.smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul]
  field_simp [z.im_ne_zero]; ring

/-! ### 5. Equivariant moment map `J : ℍ → sl(2, ℝ)*`, matrix form, and headline theorem -/

/-- The `SL(2, ℝ)` moment map `J : ℍ → Dual ℝ (sl(2, ℝ))` on the Poincaré half-plane. -/
def upperHalfPlaneMomentMap (z : ℍ) : Dual ℝ sl2R :=
  sl2DualCoordEquiv.symm ![momentCoord₁ z, momentCoord₂ z, momentCoord₃ z]
theorem upperHalfPlaneMomentMap_def (z : ℍ) :
    upperHalfPlaneMomentMap z =
      sl2DualCoordEquiv.symm ![momentCoord₁ z, momentCoord₂ z, momentCoord₃ z] := (rfl)
@[simp] theorem upperHalfPlaneMomentMap_basis_zero (z : ℍ) :
    upperHalfPlaneMomentMap z (sl2BasisVec 0) = momentCoord₁ z := by
  rw [← sl2DualCoordEquiv_apply, upperHalfPlaneMomentMap_def, LinearEquiv.apply_symm_apply]; rfl
@[simp] theorem upperHalfPlaneMomentMap_basis_one (z : ℍ) :
    upperHalfPlaneMomentMap z (sl2BasisVec 1) = momentCoord₂ z := by
  rw [← sl2DualCoordEquiv_apply, upperHalfPlaneMomentMap_def, LinearEquiv.apply_symm_apply]; rfl
@[simp] theorem upperHalfPlaneMomentMap_basis_two (z : ℍ) :
    upperHalfPlaneMomentMap z (sl2BasisVec 2) = momentCoord₃ z := by
  rw [← sl2DualCoordEquiv_apply, upperHalfPlaneMomentMap_def, LinearEquiv.apply_symm_apply]; rfl
theorem upperHalfPlaneMomentMap_apply (z : ℍ) (A : sl2R) :
    upperHalfPlaneMomentMap z A = slTracePairing A (sl2DualBasisVec 0) * momentCoord₁ z +
      slTracePairing A (sl2DualBasisVec 1) * momentCoord₂ z +
      slTracePairing A (sl2DualBasisVec 2) * momentCoord₃ z := by
  conv_lhs => rw [sl2_eq_sum_dualPairing A]
  rw [map_sum, Fin.sum_univ_three]; simp [map_smul, smul_eq_mul]
theorem contMDiff_upperHalfPlaneMomentMap (A : sl2R) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun z : ℍ ↦ upperHalfPlaneMomentMap z A) := by
  rw [funext fun z ↦ upperHalfPlaneMomentMap_apply z A]
  exact ((contMDiff_const.mul contMDiff_momentCoord₁).add
    (contMDiff_const.mul contMDiff_momentCoord₂)).add (contMDiff_const.mul contMDiff_momentCoord₃)
theorem isHamiltonianVectorField_upperHalfPlaneMomentMap (A : sl2R) :
    poincareSymplecticForm.IsHamiltonianVectorField
      (fun z ↦ upperHalfPlaneMomentMap z A) (sl2FundamentalField A) := by
  refine isHamiltonianVectorField_quadOverIm (-A.1 0 1) (-(A.1 0 0 - A.1 1 1)) (A.1 1 0) _ A
    (fun z ↦ ?_) (fun z ↦ by simp [sl2FundamentalComplex_apply]; ring)
  rw [upperHalfPlaneMomentMap_apply, slTracePairing_def, slTracePairing_def, slTracePairing_def]
  simp only [quadOverIm, momentCoord₁_apply, momentCoord₂_apply, momentCoord₃_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, coe_sl2DualBasisVec,
    sl2DualBasisMat_zero, sl2DualBasisMat_one, sl2DualBasisMat_two, mat2_apply_00, mat2_apply_01,
    mat2_apply_10, mat2_apply_11, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp [z.im_ne_zero]; ring
@[simp] theorem hamiltonianVectorField_upperHalfPlaneMomentMap (A : sl2R) :
    poincareSymplecticForm.hamiltonianVectorField (fun z ↦ upperHalfPlaneMomentMap z A) =
      sl2FundamentalField A :=
  (isNondegenerate_poincareSymplecticForm.isHamiltonianVectorField_iff_eq.mp
    (isHamiltonianVectorField_upperHalfPlaneMomentMap A)).symm
theorem isHamiltonianVectorField_momentCoord₁ :
    poincareSymplecticForm.IsHamiltonianVectorField momentCoord₁
      (sl2FundamentalField (sl2BasisVec 0)) :=
  funext upperHalfPlaneMomentMap_basis_zero ▸
    isHamiltonianVectorField_upperHalfPlaneMomentMap (sl2BasisVec 0)
theorem isHamiltonianVectorField_momentCoord₂ :
    poincareSymplecticForm.IsHamiltonianVectorField momentCoord₂
      (sl2FundamentalField (sl2BasisVec 1)) :=
  funext upperHalfPlaneMomentMap_basis_one ▸
    isHamiltonianVectorField_upperHalfPlaneMomentMap (sl2BasisVec 1)
theorem isHamiltonianVectorField_momentCoord₃ :
    poincareSymplecticForm.IsHamiltonianVectorField momentCoord₃
      (sl2FundamentalField (sl2BasisVec 2)) :=
  funext upperHalfPlaneMomentMap_basis_two ▸
    isHamiltonianVectorField_upperHalfPlaneMomentMap (sl2BasisVec 2)
@[simp] theorem hamiltonianVectorField_momentCoord₁ :
    poincareSymplecticForm.hamiltonianVectorField momentCoord₁ =
      sl2FundamentalField (sl2BasisVec 0) :=
  funext upperHalfPlaneMomentMap_basis_zero ▸
    hamiltonianVectorField_upperHalfPlaneMomentMap (sl2BasisVec 0)
@[simp] theorem hamiltonianVectorField_momentCoord₂ :
    poincareSymplecticForm.hamiltonianVectorField momentCoord₂ =
      sl2FundamentalField (sl2BasisVec 1) :=
  funext upperHalfPlaneMomentMap_basis_one ▸
    hamiltonianVectorField_upperHalfPlaneMomentMap (sl2BasisVec 1)
@[simp] theorem hamiltonianVectorField_momentCoord₃ :
    poincareSymplecticForm.hamiltonianVectorField momentCoord₃ =
      sl2FundamentalField (sl2BasisVec 2) :=
  funext upperHalfPlaneMomentMap_basis_two ▸
    hamiltonianVectorField_upperHalfPlaneMomentMap (sl2BasisVec 2)
theorem contMDiff_sl2FundamentalField (A : sl2R) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).tangent) ∞
      (fun z : ℍ ↦ (⟨z, sl2FundamentalField A z⟩ : TangentBundle 𝓘(ℝ, ℂ) ℍ)) := by
  have h := isNondegenerate_poincareSymplecticForm.contMDiff_hamiltonianVectorField
    (n := ∞) le_rfl (by simpa using contMDiff_upperHalfPlaneMomentMap A)
  rwa [hamiltonianVectorField_upperHalfPlaneMomentMap A] at h

private theorem sl2_diag_neg (A : sl2R) : A.1 1 1 = -A.1 0 0 := by
  linarith [show A.1 0 0 + A.1 1 1 = 0 by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using
      LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2]
theorem poincareSymplecticForm_sl2FundamentalField (z : ℍ) (A B : sl2R) :
    SmoothBundleForm.eval₂ poincareSymplecticForm z
      (sl2FundamentalField A z) (sl2FundamentalField B z) = upperHalfPlaneMomentMap z ⁅A, B⁆ := by
  rw [poincareSymplecticForm_eval₂, upperHalfPlaneMomentMap_apply, sl2FundamentalField_def,
    sl2FundamentalField_def, slTracePairing_def, slTracePairing_def, slTracePairing_def]
  simp only [sl2FundamentalComplex_apply, LieAlgebra.SpecialLinear.sl_bracket, Matrix.trace,
    Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, momentCoord₁_apply,
    momentCoord₂_apply, momentCoord₃_apply, coe_sl2DualBasisVec, sl2DualBasisMat_zero,
    sl2DualBasisMat_one, sl2DualBasisMat_two, mat2_apply_00, mat2_apply_01, mat2_apply_10,
    mat2_apply_11, sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im, sl2_diag_neg A, sl2_diag_neg B]
  field_simp [z.im_ne_zero]; ring
theorem poissonBracket_upperHalfPlaneMomentMap (A B : sl2R) (z : ℍ) :
    poincareSymplecticForm.poissonBracket
      (fun w ↦ upperHalfPlaneMomentMap w A) (fun w ↦ upperHalfPlaneMomentMap w B) z =
      upperHalfPlaneMomentMap z ⁅A, B⁆ := by
  rw [isNondegenerate_poincareSymplecticForm.poissonBracket_eq_mvfderiv,
    hamiltonianVectorField_upperHalfPlaneMomentMap,
    ← TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mp
      (isHamiltonianVectorField_upperHalfPlaneMomentMap A) z (sl2FundamentalField B z),
    poincareSymplecticForm_sl2FundamentalField]
private def sl2FundamentalFieldLinear : sl2R →ₗ[ℝ] (z : ℍ) → TangentSpace 𝓘(ℝ, ℂ) z where
  toFun := sl2FundamentalField
  map_add' A B := funext fun z ↦ by
    change (-((A.1 + B.1) 1 0 : ℂ)) * (z : ℂ) ^ 2 +
      (((A.1 + B.1) 0 0 - (A.1 + B.1) 1 1 : ℝ) : ℂ) * (z : ℂ) + ((A.1 + B.1) 0 1 : ℂ) =
      sl2FundamentalComplex A z + sl2FundamentalComplex B z
    simp only [sl2FundamentalComplex_apply, Matrix.add_apply]; push_cast; ring
  map_smul' c A := funext fun z ↦ by
    change sl2FundamentalComplex (c • A) z = c • sl2FundamentalComplex A z
    simp only [sl2FundamentalComplex_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul]; push_cast; ring
/-- The canonical infinitesimal action of `sl(2, ℝ)` on the Poincaré half-plane `ℍ`. -/
def sl2InfinitesimalAction : TauCeti.InfinitesimalAction sl2R 𝓘(ℝ, ℂ) ℍ where
  toLinearMap := sl2FundamentalFieldLinear
  contMDiff_toLinearMap' := contMDiff_sl2FundamentalField
  toLinearMap_lie' A B := by
    have hbr := isNondegenerate_poincareSymplecticForm.hamiltonianVectorField_poissonBracket
      isClosed_poincareSymplecticForm ((contMDiff_upperHalfPlaneMomentMap A).of_le (by simp))
      ((contMDiff_upperHalfPlaneMomentMap B).of_le (by simp))
    rwa [funext (poissonBracket_upperHalfPlaneMomentMap A B),
      hamiltonianVectorField_upperHalfPlaneMomentMap,
      hamiltonianVectorField_upperHalfPlaneMomentMap,
      hamiltonianVectorField_upperHalfPlaneMomentMap] at hbr
@[simp] theorem sl2InfinitesimalAction_apply (A : sl2R) (z : ℍ) :
    sl2InfinitesimalAction A z = sl2FundamentalField A z := (rfl)
/-- `upperHalfPlaneMomentMap` is a moment map for `(ℍ, ω_ℍ)` and `sl2InfinitesimalAction`. -/
theorem isMomentMap_upperHalfPlaneMomentMap :
    poincareSymplecticForm.IsMomentMap sl2InfinitesimalAction upperHalfPlaneMomentMap :=
  ⟨contMDiff_upperHalfPlaneMomentMap, isHamiltonianVectorField_upperHalfPlaneMomentMap⟩
@[simp] theorem momentCocycle_upperHalfPlaneMomentMap (z : ℍ) :
    poincareSymplecticForm.momentCocycle sl2InfinitesimalAction upperHalfPlaneMomentMap z = 0 :=
  TauCeti.SmoothTwoForm.momentCocycle_eq_zero_iff.mpr (poincareSymplecticForm_sl2FundamentalField z)

/-- Matrix form `J(z) ∈ sl(2, ℝ)` of the moment map under the dual trace pairing. -/
def upperHalfPlaneMomentMatrix (z : ℍ) : sl2R := sl2MatrixDualEquiv (upperHalfPlaneMomentMap z)
theorem upperHalfPlaneMomentMatrix_def (z : ℍ) :
    upperHalfPlaneMomentMatrix z = sl2MatrixDualEquiv (upperHalfPlaneMomentMap z) := (rfl)
@[simp] theorem slTracePairing_upperHalfPlaneMomentMatrix (A : sl2R) (z : ℍ) :
    slTracePairing A (upperHalfPlaneMomentMatrix z) = upperHalfPlaneMomentMap z A :=
  slTracePairing_sl2MatrixDualEquiv A (upperHalfPlaneMomentMap z)
theorem coe_upperHalfPlaneMomentMatrix (z : ℍ) :
    (upperHalfPlaneMomentMatrix z : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / z.im) • mat2 (-2 * z.re) (2 * (z.re ^ 2 + z.im ^ 2)) (-2) (2 * z.re) := by
  rw [upperHalfPlaneMomentMatrix_def, sl2MatrixDualEquiv_apply, Fin.sum_univ_three]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [momentCoord₁_apply, momentCoord₂_apply, momentCoord₃_apply] <;>
    field_simp [z.im_ne_zero] <;> ring
/-- Explicit `2 × 2` complex matrix constructor `[[a, b], [c, d]]`. -/
def mat2Complex (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
@[simp] theorem mat2Complex_apply_00 (a b c d : ℂ) : mat2Complex a b c d 0 0 = a := (rfl)
@[simp] theorem mat2Complex_apply_01 (a b c d : ℂ) : mat2Complex a b c d 0 1 = b := (rfl)
@[simp] theorem mat2Complex_apply_10 (a b c d : ℂ) : mat2Complex a b c d 1 0 = c := (rfl)
@[simp] theorem mat2Complex_apply_11 (a b c d : ℂ) : mat2Complex a b c d 1 1 = d := (rfl)
/-- Complex `(z, z̄)` matrix formula for `upperHalfPlaneMomentMatrix`. -/
theorem coe_upperHalfPlaneMomentMatrix_complex (z : ℍ) :
    (upperHalfPlaneMomentMatrix z : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal =
      ((2 * Complex.I) / ((z : ℂ) - starRingEnd ℂ (z : ℂ))) •
        mat2Complex (-((z : ℂ) + starRingEnd ℂ (z : ℂ)))
          (2 * (z : ℂ) * starRingEnd ℂ (z : ℂ)) (-2) ((z : ℂ) + starRingEnd ℂ (z : ℂ)) := by
  have him : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
  rw [coe_upperHalfPlaneMomentMatrix, coe_sub_conj_eq, coe_add_conj_eq, mul_assoc 2 (z : ℂ),
    coe_mul_conj_eq, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.smul_apply, Matrix.map_apply, mat2_apply_00,
    mat2_apply_01, mat2_apply_10, mat2_apply_11, mat2Complex_apply_00, mat2Complex_apply_01,
    mat2Complex_apply_10, mat2Complex_apply_11, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (push_cast; field_simp [Complex.I_ne_zero, him])

/-- Adjoint conjugation `Ad_g(A) = g A g⁻¹` of `SL(2, ℝ)` on `sl(2, ℝ)`. -/
def sl2Adjoint (g : SL(2, ℝ)) (A : sl2R) : sl2R :=
  ⟨g.1 * A.1 * g⁻¹.1, by
    rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show g⁻¹.1 * g.1 = 1 from congrArg Subtype.val (inv_mul_cancel g), one_mul]
    exact LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2⟩
@[simp] theorem coe_sl2Adjoint (g : SL(2, ℝ)) (A : sl2R) :
    (sl2Adjoint g A : Matrix (Fin 2) (Fin 2) ℝ) = g.1 * A.1 * g⁻¹.1 := (rfl)
private theorem sl2_coe_inv_eq (g : SL(2, ℝ)) :
    g⁻¹.1 = mat2 (g 1 1) (-g 0 1) (-g 1 0) (g 0 0) := by
  have hdet := sl2_det_eq_one g
  have hmul : g.1 * mat2 (g 1 1) (-g 0 1) (-g 1 0) (g 0 0) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  calc g⁻¹.1 = g⁻¹.1 * (g.1 * mat2 (g 1 1) (-g 0 1) (-g 1 0) (g 0 0)) := by rw [hmul, mul_one]
    _ = (g⁻¹ * g).1 * mat2 (g 1 1) (-g 0 1) (-g 1 0) (g 0 0) := by rw [← Matrix.mul_assoc]; rfl
    _ = mat2 (g 1 1) (-g 0 1) (-g 1 0) (g 0 0) := by simp
private theorem sl2_smul_re (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).re = ((g 0 0 * z.re + g 0 1) * (g 1 0 * z.re + g 1 1) + g 0 0 * g 1 0 * z.im ^ 2) /
        ‖(g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)‖ ^ 2 := by
  have hnsq := (Complex.normSq_pos.mpr (sl2_denom_ne_zero g z)).ne'
  rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.sq_norm, Complex.div_re,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, add_zero, sub_zero]
  field_simp [hnsq]
private theorem sl2_smul_normSq (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).re ^ 2 + (g • z).im ^ 2 = ((g 0 0 * z.re + g 0 1) ^ 2 + (g 0 0 * z.im) ^ 2) /
        ‖(g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)‖ ^ 2 := by
  rw [show (g • z).re ^ 2 + (g • z).im ^ 2 = ‖((g • z : ℍ) : ℂ)‖ ^ 2 by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [UpperHalfPlane.coe_re]; ring,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, norm_div, div_pow]; congr 1
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
/-- Strong `SL(2, ℝ)` matrix equivariance `J(g • z) = g J(z) g⁻¹`. -/
theorem upperHalfPlaneMomentMatrix_smul (g : SL(2, ℝ)) (z : ℍ) :
    (upperHalfPlaneMomentMatrix (g • z)).1 = g.1 * (upperHalfPlaneMomentMatrix z).1 * g⁻¹.1 := by
  have hD : ‖(g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sl2_denom_ne_zero g z)
  have hDsq : ‖(g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)‖ ^ 2 =
      (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [UpperHalfPlane.coe_re]; ring
  rw [coe_upperHalfPlaneMomentMatrix (g • z), coe_upperHalfPlaneMomentMatrix z, sl2_coe_inv_eq g,
    sl2_smul_normSq, sl2_smul_re, sl2_smul_im, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    mat2_apply_00, mat2_apply_01, mat2_apply_10, mat2_apply_11, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (field_simp [hD, z.im_ne_zero]; (try rw [hDsq]); ring)
@[simp] theorem upperHalfPlaneMomentMatrix_smul_eq_sl2Adjoint (g : SL(2, ℝ)) (z : ℍ) :
    upperHalfPlaneMomentMatrix (g • z) = sl2Adjoint g (upperHalfPlaneMomentMatrix z) :=
  Subtype.ext (upperHalfPlaneMomentMatrix_smul g z)
/-- Strong `SL(2, ℝ)` coadjoint equivariance `⟨J(g • z), A⟩ = ⟨J(z), Ad_{g⁻¹}(A)⟩`. -/
theorem upperHalfPlaneMomentMap_smul_apply (g : SL(2, ℝ)) (z : ℍ) (A : sl2R) :
    upperHalfPlaneMomentMap (g • z) A = upperHalfPlaneMomentMap z (sl2Adjoint g⁻¹ A) := by
  rw [← slTracePairing_upperHalfPlaneMomentMatrix, ← slTracePairing_upperHalfPlaneMomentMatrix,
    slTracePairing_def, slTracePairing_def, upperHalfPlaneMomentMatrix_smul]
  congr 1; simp only [coe_sl2Adjoint, inv_inv]
  rw [← Matrix.mul_assoc A.1 (g.1 * (upperHalfPlaneMomentMatrix z).1) g⁻¹.1,
    Matrix.trace_mul_comm _ g⁻¹.1]
  simp only [Matrix.mul_assoc]
/-- Combined equivariant moment map theorem on the Poincaré half-plane `(ℍ, ω_ℍ)`. -/
theorem poincareHalfPlane_equivariant_momentMap :
    poincareSymplecticForm.IsSymplectic ∧
      (∀ g : SL(2, ℝ), TauCeti.SmoothForm.mpullback (fun z : ℍ ↦ g • z) (contMDiff_sl2_smul g)
        poincareSymplecticForm = poincareSymplecticForm) ∧
      (∀ z : ℍ, sl2FundamentalField (sl2BasisVec 0) z = ((1 : ℂ) + (z : ℂ) ^ 2) ∧
        sl2FundamentalField (sl2BasisVec 1) z = ((2 : ℂ) * (z : ℂ)) ∧
        sl2FundamentalField (sl2BasisVec 2) z = ((1 : ℂ) - (z : ℂ) ^ 2)) ∧
      poincareSymplecticForm.IsMomentMap sl2InfinitesimalAction upperHalfPlaneMomentMap ∧
      (∀ z : ℍ, (upperHalfPlaneMomentMatrix z : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal =
        ((2 * Complex.I) / ((z : ℂ) - starRingEnd ℂ (z : ℂ))) •
          mat2Complex (-((z : ℂ) + starRingEnd ℂ (z : ℂ)))
            (2 * (z : ℂ) * starRingEnd ℂ (z : ℂ)) (-2) ((z : ℂ) + starRingEnd ℂ (z : ℂ))) ∧
      (∀ (g : SL(2, ℝ)) (z : ℍ) (A : sl2R),
        upperHalfPlaneMomentMap (g • z) A = upperHalfPlaneMomentMap z (sl2Adjoint g⁻¹ A)) :=
  ⟨isSymplectic_poincareSymplecticForm, mpullback_smul_poincareSymplecticForm,
    fun z ↦ ⟨sl2FundamentalField_basis_zero z, sl2FundamentalField_basis_one z,
      sl2FundamentalField_basis_two z⟩,
    isMomentMap_upperHalfPlaneMomentMap, coe_upperHalfPlaneMomentMatrix_complex,
    upperHalfPlaneMomentMap_smul_apply⟩

end Papers.arxiv_2609_30976
