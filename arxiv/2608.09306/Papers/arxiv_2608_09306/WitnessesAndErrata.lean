module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Saipele nansidi, Bertuel Tangue
   Ndawa, Luc Emery Diekouam Fotso, Emmanuel Fouotsa, Joseph Dongho, "Factorization of
   Isomorphisms of $(H,θ)$-twisted Lie algebroids", arXiv:2608.09306,
   https://arxiv.org/abs/2608.09306. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09306.TmodConformal
public import TauCeti.Geometry.Manifold.DeRham.Circle

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Joint Non-Vacuity Witnesses and Source Discrepancy Counterexamples

This module provides explicit, genuine-manifold witnesses and counterexamples for
`arXiv:2608.09306` (*Factorization of Isomorphisms of `(H, θ)`-twisted Lie algebroids*):

1. **Nondegenerate Darboux witness on `ℝ²`** (`darbouxThetaATP`): jointly inhabits the
   nondegenerate hypotheses of `tfix_classification`, `mem_gauSubgroupoid_of_ker_eq_bot`,
   `nondegenerate_shiftFiber_equiv`, `ThetaATP.sharpCohomologyMap_bijective_of_ker_eq_bot`,
   and `delta_eq_zero_of_ker_eq_bot`.
2. **Nontrivial twisted witness `(Λ, H, θ)` on `ℝ³`** (`twistedPoissonThetaATP3`): exhibits a
   degenerate `θ`-atP structure with nonzero `Λ`, `H`, and `θ` together with a nonconstant Casimir
   function `f = x₂` realizing `IsTMod (conformalCasimirIso _ _)`.
3. **Circle non-exact shift witness** (`circle_nonexact_shift_witness`): witnesses `prop:nogo`
   and the non-exact realization `(0, 0, 0) ⟶ (0, 0, η)` outside `𝒯_cg` on `Circle`.
4. **Erratum 1 counterexample (`thm:main`, `Dyn_Twister_Theta.tex`, lines 1012–1018)**:
   on the disconnected open 1-manifold `{x : ℝ | x ≠ 0}`, `f(x) = 1_{x > 0}` is a nonconstant
   smooth Casimir function whose conformal isomorphism `Ψ_f` lies in `𝒯_fix` rather than `𝒯_mod`.
5. **Erratum 2 counterexamples (`thm:structure-fibre (ii)`, lines 1133 & 1157–1161)**:
   shows on `ℝ²` (`darbouxThetaATP`) that `Θ_{0, B}` fails bijectivity for `B = dx₀ ∧ dx₁`, and on
   `ℝ³` (`zeroThetaATP 0`) that `B₁ = 0` and `B₂ = x₀ dx₁ ∧ dx₂` represent the same class modulo
   `Ann(D)` with bijective `Θ_{0, Bᵢ}` yet determine distinct elements of `ShiftFiber`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_09306

open Bundle CategoryTheory Filter Manifold Module VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### Coordinate calculus on `EuclideanSpace ℝ (Fin n)` -/

section EuclideanCoords

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev EucI (n : ℕ) : ModelWithCorners ℝ (Euc n) (Euc n) := 𝓘(ℝ, Euc n)

private def eucProj {n : ℕ} {x : Euc n} (j : Fin n) : TangentSpace (EucI n) x →L[ℝ] ℝ :=
  (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ)

private lemma tangentSpace_euc_ext {n : ℕ} {x : Euc n} {u v : TangentSpace (EucI n) x}
    (h : ∀ j : Fin n, eucProj j u = eucProj j v) : u = v :=
  PiLp.ext h

private def eucCoord {n : ℕ} (i : Fin n) : C^∞⟮EucI n, Euc n; ℝ⟯ :=
  ⟨fun x ↦ x i, (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).contMDiff⟩

@[simp] private lemma eucCoord_apply {n : ℕ} (i : Fin n) (x : Euc n) :
    eucCoord i x = x i := rfl

private def eucOneForm {n : ℕ} (i : Fin n) : SmoothForm (EucI n) (Euc n) ℝ 1 :=
  mextDerivₗ (EucI n) 0 (SmoothForm.ofFunction (eucCoord i))

private lemma mvfderiv_eucCoord {n : ℕ} (i : Fin n) (x : Euc n)
    (v : TangentSpace (EucI n) x) :
    mvfderiv (EucI n) (eucCoord i) x v = eucProj i v := by
  rw [TauCeti.mvfderiv_eq_fderiv_apply]
  change fderiv ℝ (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ) x v =
    (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ) v
  rw [ContinuousLinearMap.fderiv]

private lemma eucOneForm_apply {n : ℕ} (i : Fin n) (x : Euc n) (v : TangentSpace (EucI n) x) :
    (eucOneForm i).1 x ![v] = eucProj i v := by
  rw [eucOneForm, mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply,
    ← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_eucCoord]

private def eucDerivFun {n : ℕ} (i : Fin n) (f : C^∞⟮EucI n, Euc n; ℝ⟯) :
    C^∞⟮EucI n, Euc n; ℝ⟯ :=
  ⟨fun x ↦ fderiv ℝ (f : Euc n → ℝ) x (EuclideanSpace.single i (1 : ℝ)), by
    have hcd : ContDiff ℝ ∞ (f : Euc n → ℝ) := contMDiff_iff_contDiff.mp f.contMDiff
    have hfd : ContDiff ℝ ∞ (fderiv ℝ (f : Euc n → ℝ)) := hcd.fderiv_right (by simp)
    exact (hfd.clm_apply contDiff_const).contMDiff⟩

private def eucDeriv {n : ℕ} (i : Fin n) :
    Derivation ℝ C^∞⟮EucI n, Euc n; ℝ⟯ C^∞⟮EucI n, Euc n; ℝ⟯ where
  toFun := eucDerivFun i
  map_add' f g := ContMDiffMap.ext fun x ↦ by
    change fderiv ℝ (⇑f + ⇑g) x _ = _
    have hdf : DifferentiableAt ℝ (f : Euc n → ℝ) x :=
      (contMDiff_iff_contDiff.mp f.contMDiff).differentiable (by simp) x
    have hdg : DifferentiableAt ℝ (g : Euc n → ℝ) x :=
      (contMDiff_iff_contDiff.mp g.contMDiff).differentiable (by simp) x
    rw [fderiv_add hdf hdg]
    rfl
  map_smul' c f := ContMDiffMap.ext fun x ↦ by
    change fderiv ℝ (c • ⇑f) x _ = _
    have hdf : DifferentiableAt ℝ (f : Euc n → ℝ) x :=
      (contMDiff_iff_contDiff.mp f.contMDiff).differentiable (by simp) x
    rw [fderiv_const_smul hdf]
    rfl
  map_one_eq_zero' := ContMDiffMap.ext fun x ↦ by
    change fderiv ℝ (fun _ : Euc n ↦ (1 : ℝ)) x _ = 0
    simp
  leibniz' f g := ContMDiffMap.ext fun x ↦ by
    change fderiv ℝ (⇑f * ⇑g) x _ = _
    have hdf : DifferentiableAt ℝ (f : Euc n → ℝ) x :=
      (contMDiff_iff_contDiff.mp f.contMDiff).differentiable (by simp) x
    have hdg : DifferentiableAt ℝ (g : Euc n → ℝ) x :=
      (contMDiff_iff_contDiff.mp g.contMDiff).differentiable (by simp) x
    rw [fderiv_mul hdf hdg]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rfl

private lemma eucDeriv_apply {n : ℕ} (i : Fin n) (f : C^∞⟮EucI n, Euc n; ℝ⟯) (x : Euc n) :
    eucDeriv i f x = fderiv ℝ (f : Euc n → ℝ) x (EuclideanSpace.single i (1 : ℝ)) := rfl

private def eucConstVF {n : ℕ} (i : Fin n) :
    Cₛ^∞⟮EucI n; Euc n, (TangentSpace (EucI n) : Euc n → Type _)⟯ :=
  derivationEquivSmoothVectorField (eucDeriv i)

private lemma eucProj_eucConstVF {n : ℕ} (i j : Fin n) (x : Euc n) :
    eucProj j (eucConstVF i x) = if i = j then 1 else 0 := by
  rw [← mvfderiv_eucCoord, eucConstVF, Derivation.derivationEquivSmoothVectorField_apply_apply,
    Derivation.mvfderiv_vectorField, eucDeriv_apply]
  change fderiv ℝ (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ) x (EuclideanSpace.single i (1 : ℝ)) = _
  rw [ContinuousLinearMap.fderiv]
  change (EuclideanSpace.single i (1 : ℝ)) j = _
  rw [PiLp.single_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma eucDeriv_eucCoord {n : ℕ} (i j : Fin n) :
    eucDeriv i (eucCoord j) = if i = j then 1 else 0 := by
  ext x
  rw [eucDeriv_apply]
  change fderiv ℝ (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ) x (EuclideanSpace.single i (1 : ℝ)) = _
  rw [ContinuousLinearMap.fderiv]
  change (EuclideanSpace.single i (1 : ℝ)) j = _
  rw [PiLp.single_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma eucDeriv_commute {n : ℕ} (i j : Fin n) :
    Commute (eucDeriv i : Module.End ℝ C^∞⟮EucI n, Euc n; ℝ⟯) (eucDeriv j) := by
  ext f x
  simp only [mul_apply_eq_comp, Derivation.coeFn_coe]
  rw [eucDeriv_apply, eucDeriv_apply]
  have hf_eq (k : Fin n) :
      (⇑(eucDeriv k f) : Euc n → ℝ) = fun y ↦ fderiv ℝ f y (EuclideanSpace.single k (1 : ℝ)) :=
    funext fun y ↦ eucDeriv_apply k f y
  have hsymm : IsSymmSndFDerivAt ℝ (f : Euc n → ℝ) x :=
    (contMDiffAt_iff_contDiffAt.mp (f.contMDiff x)).isSymmSndFDerivAt (by simp)
  have hdf : Differentiable ℝ (fderiv ℝ (f : Euc n → ℝ)) :=
    ((contMDiff_iff_contDiff.mp f.contMDiff).fderiv_right (m := ∞) (by simp)).differentiable
      (by simp)
  have hc (k : Fin n) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single k (1 : ℝ))) x =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))) ∘L
          fderiv ℝ (fderiv ℝ (f : Euc n → ℝ)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt.comp x
      (hdf x).hasFDerivAt).fderiv
  rw [hf_eq j, hf_eq i, hc j, hc i, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.apply_apply]
  exact hsymm.eq (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

private lemma tangentSpace_eq_sum_eucConstVF {n : ℕ} (x : Euc n)
    (u : TangentSpace (EucI n) x) :
    u = ∑ i : Fin n, eucProj i u • eucConstVF i x := by
  refine tangentSpace_euc_ext fun j ↦ ?_
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, eucProj_eucConstVF]
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp

private lemma oneForm_decomp_euc {n : ℕ} (α : SmoothForm (EucI n) (Euc n) ℝ 1) :
    ∃ c : Fin n → C^∞⟮EucI n, Euc n; ℝ⟯, α = ∑ i : Fin n, c i • eucOneForm i := by
  refine ⟨fun i ↦ SmoothForm.evalVectorField α (eucConstVF i), ?_⟩
  ext x v
  have hv : v = ![v 0] := funext fun j ↦ by fin_cases j; rfl
  rw [hv, ← SmoothForm.degreeOneEquiv_apply_apply_vec]
  conv_lhs => rw [tangentSpace_eq_sum_eucConstVF x (v 0), map_sum]
  simp only [map_smul, smul_eq_mul, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply, SmoothForm.smul_contMDiffMap_apply, eucOneForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SmoothForm.evalVectorField_apply, mul_comm]

private lemma euc_schoutenBivector_eq_zero {n : ℕ}
    {Λ : C^∞⟮EucI n, Euc n; ℝ⟯ →ₗ[ℝ] C^∞⟮EucI n, Euc n; ℝ⟯ →ₗ[ℝ] C^∞⟮EucI n, Euc n; ℝ⟯}
    (hΛ : Λ.IsAlternatingBiderivation) (hp : Λ.IsPoissonBracket) :
    hΛ.schoutenBivector = 0 := by
  ext v x
  obtain ⟨α, hα⟩ := oneForm_decomp_euc (v 0)
  obtain ⟨β, hβ⟩ := oneForm_decomp_euc (v 1)
  obtain ⟨γ, hγ⟩ := oneForm_decomp_euc (v 2)
  let F₁ (η γ' : SmoothForm (EucI n) (Euc n) ℝ 1) :
      SmoothForm (EucI n) (Euc n) ℝ 1 →ₗ[C^∞⟮EucI n, Euc n; ℝ⟯] C^∞⟮EucI n, Euc n; ℝ⟯ :=
    { toFun := fun ξ ↦ SmoothForm.evalVectorField γ' (hΛ.schoutenDefect ξ η)
      map_add' := fun _ _ ↦ by
        rw [hΛ.schoutenDefect_add_left, SmoothForm.evalVectorField_add_right]
      map_smul' := fun f ξ ↦ by
        rw [hΛ.schoutenDefect_smul_left, SmoothForm.evalVectorField_smul_contMDiffMap_right]; rfl }
  let F₂ (ξ γ' : SmoothForm (EucI n) (Euc n) ℝ 1) :
      SmoothForm (EucI n) (Euc n) ℝ 1 →ₗ[C^∞⟮EucI n, Euc n; ℝ⟯] C^∞⟮EucI n, Euc n; ℝ⟯ :=
    { toFun := fun η ↦ SmoothForm.evalVectorField γ' (hΛ.schoutenDefect ξ η)
      map_add' := fun _ _ ↦ by
        rw [hΛ.schoutenDefect_add_right, SmoothForm.evalVectorField_add_right]
      map_smul' := fun f η ↦ by
        rw [hΛ.schoutenDefect_smul_right, SmoothForm.evalVectorField_smul_contMDiffMap_right]; rfl }
  let F₃ (ξ η : SmoothForm (EucI n) (Euc n) ℝ 1) :
      SmoothForm (EucI n) (Euc n) ℝ 1 →ₗ[C^∞⟮EucI n, Euc n; ℝ⟯] C^∞⟮EucI n, Euc n; ℝ⟯ :=
    { toFun := fun γ' ↦ SmoothForm.evalVectorField γ' (hΛ.schoutenDefect ξ η)
      map_add' := fun _ _ ↦ SmoothForm.evalVectorField_add_left _ _ _
      map_smul' := fun _ _ ↦ SmoothForm.evalVectorField_smul_contMDiffMap_left _ _ _ }
  have hzero_val : ((0 : (SmoothForm (EucI n) (Euc n) ℝ 1) [⋀^Fin 3]→ₗ[C^∞⟮EucI n, Euc n; ℝ⟯]
      C^∞⟮EucI n, Euc n; ℝ⟯) v) x = 0 := rfl
  rw [hzero_val]
  have hval : hΛ.schoutenBivector v = F₁ (v 1) (v 2) (v 0) := hΛ.schoutenBivector_apply_vec v
  rw [hval, hα, map_sum, ContMDiffMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [LinearMap.map_smul, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply]
  change (α i x) * (F₂ (eucOneForm i) (v 2) (v 1) x) = 0
  rw [hβ, map_sum, ContMDiffMap.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [LinearMap.map_smul, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply]
  change (α i x) * ((β j x) * (F₃ (eucOneForm i) (eucOneForm j) (v 2) x)) = 0
  rw [hγ, map_sum, ContMDiffMap.coe_sum, Finset.sum_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [LinearMap.map_smul, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply]
  have hjac : F₃ (eucOneForm i) (eucOneForm j) (eucOneForm k) = 0 := by
    change SmoothForm.evalVectorField (eucOneForm k)
        (hΛ.schoutenDefect (eucOneForm i) (eucOneForm j)) = 0
    rw [eucOneForm, eucOneForm, eucOneForm, hΛ.evalVectorField_schoutenDefect_mextDeriv_ofFunction]
    ext y
    rw [hΛ.schoutenJacobiator_apply]
    exact congrArg (· y) (hp.jacobi (eucCoord i) (eucCoord j) (eucCoord k))
  rw [hjac, ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero, mul_zero, mul_zero]

private def eucBivector2 :
    C^∞⟮EucI 2, Euc 2; ℝ⟯ →ₗ[ℝ] C^∞⟮EucI 2, Euc 2; ℝ⟯ →ₗ[ℝ] C^∞⟮EucI 2, Euc 2; ℝ⟯ :=
  LinearMap.wedgeBiderivation (eucDeriv (n := 2) 1) (eucDeriv (n := 2) 0)

private lemma isAlternatingBiderivation_eucBivector2 :
    eucBivector2.IsAlternatingBiderivation :=
  LinearMap.isAlternatingBiderivation_wedgeBiderivation _ _

private lemma isPoissonBracket_eucBivector2 : eucBivector2.IsPoissonBracket :=
  LinearMap.isPoissonBracket_wedgeBiderivation _ _ (eucDeriv_commute 1 0)

private lemma eucBivector2_oneFormField_eucOneForm_zero :
    isAlternatingBiderivation_eucBivector2.oneFormField (eucOneForm (n := 2) 0) =
      eucConstVF (n := 2) 1 := by
  ext x
  have hcoord (j : Fin 2) :
      eucProj j (isAlternatingBiderivation_eucBivector2.oneFormField
          (eucOneForm (n := 2) 0) x) =
        eucBivector2 (eucCoord 0) (eucCoord j) x := by
    have hv := isAlternatingBiderivation_eucBivector2.mvfderiv_oneFormField_mextDeriv_ofFunction
      (eucCoord (n := 2) 0) (eucCoord j) x
    rwa [mvfderiv_eucCoord] at hv
  have h00 : eucBivector2 (eucCoord 0) (eucCoord 0) x = 0 := by
    rw [isAlternatingBiderivation_eucBivector2.apply_self]; rfl
  have h01 : eucBivector2 (eucCoord 0) (eucCoord 1) x = 1 := by
    rw [eucBivector2, LinearMap.wedgeBiderivation_apply, eucDeriv_eucCoord, eucDeriv_eucCoord,
      eucDeriv_eucCoord, eucDeriv_eucCoord]
    simp
  refine tangentSpace_euc_ext fun j ↦ ?_
  rw [hcoord j, eucProj_eucConstVF]
  fin_cases j
  · simp [h00]
  · simp [h01]

private lemma eucBivector2_oneFormField_eucOneForm_one :
    isAlternatingBiderivation_eucBivector2.oneFormField (eucOneForm (n := 2) 1) =
      -eucConstVF (n := 2) 0 := by
  ext x
  have hcoord (j : Fin 2) :
      eucProj j (isAlternatingBiderivation_eucBivector2.oneFormField
          (eucOneForm (n := 2) 1) x) =
        eucBivector2 (eucCoord 1) (eucCoord j) x := by
    have hv := isAlternatingBiderivation_eucBivector2.mvfderiv_oneFormField_mextDeriv_ofFunction
      (eucCoord (n := 2) 1) (eucCoord j) x
    rwa [mvfderiv_eucCoord] at hv
  have h10 : eucBivector2 (eucCoord 1) (eucCoord 0) x = -1 := by
    rw [eucBivector2, LinearMap.wedgeBiderivation_apply, eucDeriv_eucCoord, eucDeriv_eucCoord,
      eucDeriv_eucCoord, eucDeriv_eucCoord]
    simp
  have h11 : eucBivector2 (eucCoord 1) (eucCoord 1) x = 0 := by
    rw [isAlternatingBiderivation_eucBivector2.apply_self]; rfl
  refine tangentSpace_euc_ext fun j ↦ ?_
  rw [hcoord j, ContMDiffSection.coe_neg, Pi.neg_apply, map_neg, eucProj_eucConstVF]
  fin_cases j
  · simp [h10]
  · simp [h11]

private lemma eucBivector2_schouten_eq_zero :
    isAlternatingBiderivation_eucBivector2.schoutenBivector =
      isAlternatingBiderivation_eucBivector2.sharpForm 3 0 := by
  rw [map_zero]
  exact euc_schoutenBivector_eq_zero _ isPoissonBracket_eucBivector2

private lemma eucBivector2_hasConstantRank :
    isAlternatingBiderivation_eucBivector2.HasConstantRank := by
  refine ⟨2, fun x ↦ ?_⟩
  have htop : isAlternatingBiderivation_eucBivector2.characteristicDist x = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hsum : v = eucProj 0 v • eucConstVF (n := 2) 0 x +
        eucProj 1 v • eucConstVF (n := 2) 1 x :=
      (tangentSpace_eq_sum_eucConstVF x v).trans (Fin.sum_univ_two _)
    rw [hsum]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [isAlternatingBiderivation_eucBivector2.mem_characteristicDist_iff]
      refine ⟨-SmoothForm.degreeOneEquiv (eucOneForm (n := 2) 1) x, ?_⟩
      rw [map_neg, ← isAlternatingBiderivation_eucBivector2.oneFormField_apply,
        eucBivector2_oneFormField_eucOneForm_one, ContMDiffSection.coe_neg, Pi.neg_apply,
        neg_neg]
    · rw [isAlternatingBiderivation_eucBivector2.mem_characteristicDist_iff]
      refine ⟨SmoothForm.degreeOneEquiv (eucOneForm (n := 2) 0) x, ?_⟩
      rw [← isAlternatingBiderivation_eucBivector2.oneFormField_apply,
        eucBivector2_oneFormField_eucOneForm_zero]
  rw [htop, finrank_top]
  exact finrank_euclideanSpace_fin

end EuclideanCoords

/-! ### Nondegenerate Darboux witness on `ℝ²` (`darbouxThetaATP`) -/

section DarbouxWitness

/-- Canonical Darboux `θ`-almost twisted Poisson structure `(∂₀ ∧ ∂₁, 0, 0)` on `ℝ²`
(`EuclideanSpace ℝ (Fin 2)`). -/
def darbouxThetaATP :
    ThetaATP 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  bivector := eucBivector2
  isBivector := isAlternatingBiderivation_eucBivector2
  hasConstantRank := eucBivector2_hasConstantRank
  flux := 0
  leeForm := 0
  isClosed_leeForm := SmoothForm.isClosed_zero
  sharp_leeForm := map_zero _
  schouten_eq := eucBivector2_schouten_eq_zero
  lichnerowicz_flux := map_zero _

/-- The Darboux structure `darbouxThetaATP` on `ℝ²` is nondegenerate (`ker Λ♯ = ⊥`). -/
theorem darbouxThetaATP_ker_eq_bot :
    LinearMap.ker darbouxThetaATP.isBivector.oneFormField = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro α hα
  obtain ⟨c, rfl⟩ := oneForm_decomp_euc α
  dsimp only [darbouxThetaATP] at hα
  rw [Fin.sum_univ_two, LinearMap.mem_ker, map_add, map_smul, map_smul,
    eucBivector2_oneFormField_eucOneForm_zero, eucBivector2_oneFormField_eucOneForm_one,
    smul_neg] at hα
  have h0 (x : Euc 2) : c 0 x = 0 := by
    have hx := congrArg (fun X ↦ eucProj 1 (X x)) hα
    simpa [eucProj_eucConstVF] using hx
  have h1 (x : Euc 2) : c 1 x = 0 := by
    have hx := congrArg (fun X ↦ eucProj 0 (X x)) hα
    simpa [eucProj_eucConstVF] using hx
  have hc0 : c 0 = 0 := ContMDiffMap.ext h0
  have hc1 : c 1 = 0 := ContMDiffMap.ext h1
  rw [Fin.sum_univ_two, hc0, hc1, zero_smul, zero_smul, add_zero]

/-- **Joint nondegenerate non-vacuity witness**: on `darbouxThetaATP`, `ker Λ♯ = ⊥` and `f = 0`
is a Casimir, jointly instantiating `isThetaDiracSubbundle_bivectorGraph`, `tfix_classification`,
`mem_gauSubgroupoid_of_ker_eq_bot`, `nondegenerate_shiftFiber_equiv`,
`sharpCohomologyMap_bijective_of_ker_eq_bot`, and `delta_eq_zero_of_ker_eq_bot`. -/
theorem darbouxThetaATP_joint_witness :
    IsThetaDiracSubbundle darbouxThetaATP.leeForm darbouxThetaATP.flux
        (bivectorGraph darbouxThetaATP.isBivector) ∧
      LinearMap.ker darbouxThetaATP.isBivector.oneFormField = ⊥ ∧
      IsCasimir darbouxThetaATP 0 ∧
      (∀ n, Function.Bijective (darbouxThetaATP.sharpCohomologyMap n)) ∧
      (∀ {S' : ThetaATP 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
          (Φ : darbouxThetaATP ⟶ S'),
        Φ ∈ (tfixSubgroupoid (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
            (M := EuclideanSpace ℝ (Fin 2))).arrows darbouxThetaATP S' →
          Φ ∈ (gauSubgroupoid (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
            (M := EuclideanSpace ℝ (Fin 2))).arrows darbouxThetaATP S') ∧
      (∀ {S' : ThetaATP 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
          (Φ : darbouxThetaATP ⟶ S'), Φ.delta = 0) ∧
      Nonempty ({ B : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2)) ℝ 2 //
          Function.Bijective (conformalGaugeMap darbouxThetaATP 0 B) } ≃
        ShiftFiber darbouxThetaATP
          ⟨mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
              (SmoothForm.ofFunction (0 :
                C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯)),
            mextDerivₗ_mem_closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 _⟩) := by
  have hker := darbouxThetaATP_ker_eq_bot
  have hcas : IsCasimir darbouxThetaATP 0 := by
    have hz : SmoothForm.ofFunction (0 : C^∞⟮EucI 2, Euc 2; ℝ⟯) = 0 := by
      rw [← SmoothForm.ofFunctionLinearMap_apply, map_zero]
    rw [isCasimir_iff, hz, map_zero, map_zero]
  refine ⟨darbouxThetaATP.isThetaDiracSubbundle_bivectorGraph, hker, hcas,
    fun n ↦ darbouxThetaATP.sharpCohomologyMap_bijective_of_ker_eq_bot hker n,
    fun {S'} Φ hΦ ↦ mem_gauSubgroupoid_of_ker_eq_bot hker hΦ,
    fun {S'} Φ ↦ delta_eq_zero_of_ker_eq_bot hker Φ,
    ⟨nondegenerate_shiftFiber_equiv darbouxThetaATP hker hcas⟩⟩

end DarbouxWitness

/-! ### Nontrivial `(Λ, H, θ)` witness on `ℝ³` with nonconstant Casimir -/

section TwistedThreeWitness

private def eucBivector3 :
    C^∞⟮EucI 3, Euc 3; ℝ⟯ →ₗ[ℝ] C^∞⟮EucI 3, Euc 3; ℝ⟯ →ₗ[ℝ] C^∞⟮EucI 3, Euc 3; ℝ⟯ :=
  LinearMap.wedgeBiderivation (eucDeriv (n := 3) 1) (eucDeriv (n := 3) 0)

private lemma isAlternatingBiderivation_eucBivector3 :
    eucBivector3.IsAlternatingBiderivation :=
  LinearMap.isAlternatingBiderivation_wedgeBiderivation _ _

private lemma isPoissonBracket_eucBivector3 : eucBivector3.IsPoissonBracket :=
  LinearMap.isPoissonBracket_wedgeBiderivation _ _ (eucDeriv_commute 1 0)

private lemma eucBivector3_oneFormField_eucOneForm (k : Fin 3) :
    (isAlternatingBiderivation_eucBivector3.oneFormField (eucOneForm (n := 3) k)) =
      if k = 0 then eucConstVF (n := 3) 1 else if k = 1 then -eucConstVF (n := 3) 0 else 0 := by
  ext x
  have hcoord (j : Fin 3) :
      eucProj j (isAlternatingBiderivation_eucBivector3.oneFormField
          (eucOneForm (n := 3) k) x) =
        eucBivector3 (eucCoord k) (eucCoord j) x := by
    have hv := isAlternatingBiderivation_eucBivector3.mvfderiv_oneFormField_mextDeriv_ofFunction
      (eucCoord (n := 3) k) (eucCoord j) x
    rwa [mvfderiv_eucCoord] at hv
  refine tangentSpace_euc_ext fun j ↦ ?_
  rw [hcoord j]
  fin_cases k <;> fin_cases j <;>
    simp [eucBivector3, LinearMap.wedgeBiderivation_apply, eucDeriv_eucCoord,
      eucProj_eucConstVF]

private lemma eucBivector3_oneFormField_two_eq_zero (α : SmoothForm (EucI 3) (Euc 3) ℝ 1)
    (x : Euc 3) :
    eucProj 2 (isAlternatingBiderivation_eucBivector3.oneFormField α x) = 0 := by
  obtain ⟨c, rfl⟩ := oneForm_decomp_euc α
  rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
    eucBivector3_oneFormField_eucOneForm 0, eucBivector3_oneFormField_eucOneForm 1,
    eucBivector3_oneFormField_eucOneForm 2]
  simp [eucProj_eucConstVF]

private lemma eucBivector3_hasConstantRank :
    isAlternatingBiderivation_eucBivector3.HasConstantRank := by
  refine ⟨2, fun x ↦ ?_⟩
  let b : Fin 2 → isAlternatingBiderivation_eucBivector3.characteristicDist x :=
    fun i ↦ match i with
    | 0 => ⟨eucConstVF (n := 3) 0 x, by
        rw [isAlternatingBiderivation_eucBivector3.mem_characteristicDist_iff]
        refine ⟨-SmoothForm.degreeOneEquiv (eucOneForm (n := 3) 1) x, ?_⟩
        rw [map_neg, ← isAlternatingBiderivation_eucBivector3.oneFormField_apply,
          eucBivector3_oneFormField_eucOneForm 1]
        simp⟩
    | 1 => ⟨eucConstVF (n := 3) 1 x, by
        rw [isAlternatingBiderivation_eucBivector3.mem_characteristicDist_iff]
        refine ⟨SmoothForm.degreeOneEquiv (eucOneForm (n := 3) 0) x, ?_⟩
        rw [← isAlternatingBiderivation_eucBivector3.oneFormField_apply,
          eucBivector3_oneFormField_eucOneForm 0]
        simp⟩
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hx := congrArg (fun v : isAlternatingBiderivation_eucBivector3.characteristicDist x ↦
      eucProj i.castSucc v.1) hc
    rw [Submodule.coe_sum, map_sum] at hx
    fin_cases i <;>
      simpa [b, Fin.sum_univ_two, eucProj_eucConstVF] using hx
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range b) := by
    intro v _
    have hv2 : eucProj 2 v.1 = 0 := by
      obtain ⟨ξ, hξ⟩ := (isAlternatingBiderivation_eucBivector3.mem_characteristicDist_iff).mp v.2
      rw [← hξ]
      let coeff (k : Fin 3) : C^∞⟮EucI 3, Euc 3; ℝ⟯ :=
        ⟨fun _ ↦ ξ (eucConstVF (n := 3) k x), contMDiff_const⟩
      let α : SmoothForm (EucI 3) (Euc 3) ℝ 1 := ∑ k : Fin 3, coeff k • eucOneForm (n := 3) k
      have hαx : SmoothForm.degreeOneEquiv α x = ξ := by
        ext w
        rw [SmoothForm.degreeOneEquiv_apply_apply_vec]
        conv_rhs => rw [tangentSpace_eq_sum_eucConstVF x w, map_sum]
        simp only [α, Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply,
          SmoothForm.smul_contMDiffMap_apply, eucOneForm_apply, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change ξ (eucConstVF (n := 3) k x) * eucProj k w =
          eucProj k w * ξ (eucConstVF (n := 3) k x)
        ring
      rw [← hαx, ← isAlternatingBiderivation_eucBivector3.oneFormField_apply]
      exact eucBivector3_oneFormField_two_eq_zero α x
    have hv_eq : v = eucProj 0 v.1 • b 0 + eucProj 1 v.1 • b 1 := by
      apply Subtype.ext
      refine tangentSpace_euc_ext fun j ↦ ?_
      change eucProj j v.1 =
        eucProj j (eucProj 0 v.1 • (b 0).1 + eucProj 1 v.1 • (b 1).1)
      dsimp only [b]
      simp only [map_add, map_smul, smul_eq_mul, eucProj_eucConstVF]
      fin_cases j <;> simp [hv2]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)).trans (Fintype.card_fin 2)

private lemma eucBivector3_schouten_eq_zero :
    isAlternatingBiderivation_eucBivector3.schoutenBivector = 0 :=
  euc_schoutenBivector_eq_zero _ isPoissonBracket_eucBivector3

private def flux3 : SmoothForm (EucI 3) (Euc 3) ℝ 3 :=
  SmoothForm.wedge (eucOneForm (n := 3) 0)
    (SmoothForm.wedge (eucOneForm (n := 3) 1) (eucOneForm (n := 3) 2))

private lemma flux3_eval_std (x : Euc 3) :
    flux3.1 x ![eucConstVF (n := 3) 0 x, eucConstVF (n := 3) 1 x,
      eucConstVF (n := 3) 2 x] = 1 := by
  have hvec : ![eucConstVF (n := 3) 0 x, eucConstVF (n := 3) 1 x,
      eucConstVF (n := 3) 2 x] =
      Matrix.vecCons (eucConstVF (n := 3) 0 x)
        ![eucConstVF (n := 3) 1 x, eucConstVF (n := 3) 2 x] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, ← RoughForm.interior_apply, flux3, SmoothForm.coe_wedge, SmoothForm.coe_wedge,
    RoughForm.interior_wedge_apply]
  have hf : RoughForm.interior ⇑(eucConstVF (n := 3) 0)
      (eucOneForm (n := 3) 0 : RoughForm (EucI 3) (Euc 3) ℝ 1) =
      RoughForm.ofFunction (EucI 3) 1 := by
    ext y v
    have hv : Matrix.vecCons (eucConstVF (n := 3) 0 y) v = ![eucConstVF (n := 3) 0 y] :=
      funext fun i ↦ by fin_cases i; rfl
    rw [RoughForm.interior_apply, hv, eucOneForm_apply, RoughForm.ofFunction_apply, Pi.one_apply,
      eucProj_eucConstVF]
    simp
  have hzero : RoughForm.interior ⇑(eucConstVF (n := 3) 0)
      (RoughForm.wedge (eucOneForm (n := 3) 1 : RoughForm (EucI 3) (Euc 3) ℝ 1)
        (eucOneForm (n := 3) 2 : RoughForm (EucI 3) (Euc 3) ℝ 1)) = 0 := by
    ext y v
    rw [RoughForm.interior_wedge_apply]
    have h1 : RoughForm.interior ⇑(eucConstVF (n := 3) 0)
        (eucOneForm (n := 3) 1 : RoughForm (EucI 3) (Euc 3) ℝ 1) = 0 := by
      ext z w
      have hw : Matrix.vecCons (eucConstVF (n := 3) 0 z) w = ![eucConstVF (n := 3) 0 z] :=
        funext fun i ↦ by fin_cases i; rfl
      rw [RoughForm.interior_apply, hw, eucOneForm_apply, eucProj_eucConstVF]
      simp
    have h2 : RoughForm.interior ⇑(eucConstVF (n := 3) 0)
        (eucOneForm (n := 3) 2 : RoughForm (EucI 3) (Euc 3) ℝ 1) = 0 := by
      ext z w
      have hw : Matrix.vecCons (eucConstVF (n := 3) 0 z) w = ![eucConstVF (n := 3) 0 z] :=
        funext fun i ↦ by fin_cases i; rfl
      rw [RoughForm.interior_apply, hw, eucOneForm_apply, eucProj_eucConstVF]
      simp
    rw [h1, h2, RoughForm.wedge_zero_left, RoughForm.wedge_zero_right]
    simp
  rw [hf, hzero, RoughForm.wedge_zero_right]
  change ((RoughForm.ofFunction (EucI 3) 1).wedge
      (RoughForm.wedge (eucOneForm (n := 3) 1 : RoughForm (EucI 3) (Euc 3) ℝ 1)
        (eucOneForm (n := 3) 2 : RoughForm (EucI 3) (Euc 3) ℝ 1))) x
        (![eucConstVF (n := 3) 1 x, eucConstVF (n := 3) 2 x] ∘
          Fin.cast (show 0 + 1 + 1 = 1 + 1 by omega)) +
      (-1 : ℝ) ^ (0 + 1) • (0 : ℝ) = 1
  rw [smul_zero, add_zero, RoughForm.ofFunction_wedge_apply]
  have harg : (fun i : Fin 2 ↦
      ![eucConstVF (n := 3) 1 x, eucConstVF (n := 3) 2 x]
        (Fin.cast (show 0 + 1 + 1 = 1 + 1 by omega) i)) =
      ![eucConstVF (n := 3) 1 x, eucConstVF (n := 3) 2 x] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [← SmoothForm.coe_wedge]
  change (1 : Euc 3 → ℝ) x *
      (SmoothForm.wedge (eucOneForm (n := 3) 1) (eucOneForm (n := 3) 2)).1 x
        (fun i : Fin 2 ↦ ![eucConstVF (n := 3) 1 x, eucConstVF (n := 3) 2 x]
          (Fin.cast (show 0 + 1 + 1 = 1 + 1 by omega) i)) = 1
  rw [harg, SmoothForm.wedge_apply_one_one, Pi.one_apply, one_mul,
    eucOneForm_apply, eucOneForm_apply, eucOneForm_apply, eucOneForm_apply,
    eucProj_eucConstVF, eucProj_eucConstVF, eucProj_eucConstVF, eucProj_eucConstVF]
  norm_num

private lemma sharpForm_flux3_eq_zero :
    isAlternatingBiderivation_eucBivector3.sharpForm 3 flux3 = 0 := by
  ext v x
  rw [isAlternatingBiderivation_eucBivector3.sharpForm_apply]
  have hzero : ((0 : (SmoothForm (EucI 3) (Euc 3) ℝ 1) [⋀^Fin 3]→ₗ[C^∞⟮EucI 3, Euc 3; ℝ⟯]
      C^∞⟮EucI 3, Euc 3; ℝ⟯) v) x = 0 := rfl
  rw [hzero]
  let w : Fin 3 → TangentSpace (EucI 3) x :=
    fun i ↦ isAlternatingBiderivation_eucBivector3.oneFormField (v i) x
  have hw2 (i : Fin 3) : eucProj 2 (w i) = 0 :=
    eucBivector3_oneFormField_two_eq_zero (v i) x
  let L : Euc 2 →L[ℝ] TangentSpace (EucI 3) x :=
    (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).smulRight
        (eucConstVF (n := 3) 0 x) +
      (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).smulRight
        (eucConstVF (n := 3) 1 x)
  let u : Fin 3 → Euc 2 := fun i ↦
    eucProj 0 (w i) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      eucProj 1 (w i) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hp (a b : Fin 2) :
      (EuclideanSpace.proj a : Euc 2 →L[ℝ] ℝ) (EuclideanSpace.single b (1 : ℝ)) =
        if b = a then 1 else 0 := by
    change (EuclideanSpace.single b (1 : ℝ)) a = _
    fin_cases a <;> fin_cases b <;> simp
  have hLu (i : Fin 3) : L (u i) = w i := by
    refine tangentSpace_euc_ext fun j ↦ ?_
    dsimp only [L, u]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, map_add,
      map_smul, smul_eq_mul, hp, eucProj_eucConstVF]
    fin_cases j <;> simp [hw2 i]
  have hcomp : (flux3.1 x).compContinuousLinearMap L = 0 := by
    apply ContinuousAlternatingMap.eq_zero_of_finrank_lt
    simp
  have hval : flux3.1 x w = (flux3.1 x).compContinuousLinearMap L u := by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    exact funext fun i ↦ (hLu i).symm
  rw [hval, hcomp]
  simp

/-- A genuine degenerate `θ`-almost twisted Poisson structure `(Λ, H, θ)` on `ℝ³` with all
three components `Λ ≠ 0`, `H ≠ 0`, and `θ ≠ 0` simultaneously nontrivial. -/
def twistedPoissonThetaATP3 :
    ThetaATP 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  bivector := eucBivector3
  isBivector := isAlternatingBiderivation_eucBivector3
  hasConstantRank := eucBivector3_hasConstantRank
  flux := flux3
  leeForm := eucOneForm (n := 3) 2
  isClosed_leeForm := SmoothForm.isClosed_mextDerivₗ _
  sharp_leeForm := by
    simpa [Fin.reduceEq] using eucBivector3_oneFormField_eucOneForm 2
  schouten_eq := eucBivector3_schouten_eq_zero.trans sharpForm_flux3_eq_zero.symm
  lichnerowicz_flux :=
    SmoothForm.eq_zero_of_finrank_lt (by simp) _

/-- **Joint nontrivial `(Λ, H, θ)` witness with nonconstant Casimir**:
`twistedPoissonThetaATP3` satisfies `bivector ≠ 0`, `flux ≠ 0`, `leeForm ≠ 0`, and the coordinate
function `f = x₂` is a nonconstant Casimir (`df ≠ 0`) whose conformal Casimir isomorphism `Ψ_f`
belongs to `𝒯_mod`. -/
theorem twistedPoissonThetaATP3_joint_witness :
    twistedPoissonThetaATP3.bivector ≠ 0 ∧
      twistedPoissonThetaATP3.flux ≠ 0 ∧
      twistedPoissonThetaATP3.leeForm ≠ 0 ∧
      ∃ (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
          (hf : IsCasimir twistedPoissonThetaATP3 f),
        IsTMod (conformalCasimirIso twistedPoissonThetaATP3 hf) := by
  have hbiv : twistedPoissonThetaATP3.bivector ≠ 0 := by
    intro h0
    have hval := congrArg (fun B ↦ B (eucCoord 0) (eucCoord 1) 0) h0
    change eucBivector3 (eucCoord 0) (eucCoord 1) 0 = 0 at hval
    rw [eucBivector3, LinearMap.wedgeBiderivation_apply, eucDeriv_eucCoord, eucDeriv_eucCoord,
      eucDeriv_eucCoord, eucDeriv_eucCoord] at hval
    simp at hval
  have hflux : twistedPoissonThetaATP3.flux ≠ 0 := by
    intro h0
    have hval := congrArg (fun F : SmoothForm (EucI 3) (Euc 3) ℝ 3 ↦
      F.1 0 ![eucConstVF (n := 3) 0 0, eucConstVF (n := 3) 1 0,
        eucConstVF (n := 3) 2 0]) h0
    change flux3.1 0 _ = 0 at hval
    rw [flux3_eval_std] at hval
    norm_num at hval
  have hlee : twistedPoissonThetaATP3.leeForm ≠ 0 := by
    intro h0
    have hval := congrArg (fun α : SmoothForm (EucI 3) (Euc 3) ℝ 1 ↦
      α.1 0 ![eucConstVF (n := 3) 2 0]) h0
    change (eucOneForm (n := 3) 2).1 0 ![eucConstVF (n := 3) 2 0] = 0 at hval
    rw [eucOneForm_apply, eucProj_eucConstVF] at hval
    norm_num at hval
  have hf : IsCasimir twistedPoissonThetaATP3 (eucCoord (n := 3) 2) := by
    rw [isCasimir_iff]
    exact twistedPoissonThetaATP3.sharp_leeForm
  have hdf : mextDerivₗ (EucI 3) 0 (SmoothForm.ofFunction (eucCoord (n := 3) 2)) ≠ 0 := hlee
  exact ⟨hbiv, hflux, hlee, eucCoord 2, hf,
    isTMod_conformalCasimirIso_of_mextDeriv_ne_zero twistedPoissonThetaATP3 hf hdf⟩

end TwistedThreeWitness

/-! ### Circle non-exact shift witness outside `𝒯_cg` (`prop:nogo`) -/

section CircleWitness

/-- **Joint `prop:nogo` witness on `Circle`**: the angular closed `1`-form `η` on `Circle`
realizes a morphism `idZeroShiftIso η : (0, 0, 0) ⟶ (0, 0, η)` in `𝒯_mod` outside `𝒯_cg`. -/
theorem circle_nonexact_shift_witness :
    let Φ := idZeroShiftIso (I := 𝓡 1) (M := Circle) TauCeti.circleAngularClosedForm
    IsTMod Φ ∧
      Φ.delta = TauCeti.circleAngularClosedForm ∧
      Φ ∉ (tcgSubgroupoid (I := 𝓡 1) (M := Circle)).arrows
        (zeroThetaATP 0) (zeroThetaATP TauCeti.circleAngularClosedForm) := by
  have hne : TauCeti.circleAngularClosedForm ≠ 0 := by
    intro h0
    have hcoh : TauCeti.deRhamCohomology.mk (𝓡 1) 1 TauCeti.circleAngularClosedForm = 0 := by
      rw [h0, map_zero]
    exact TauCeti.deRhamCohomology.mk_circleAngularClosedForm_ne_zero hcoh
  refine ⟨(isTMod_iff _).mpr (by simpa [idZeroShiftIso_delta] using hne),
    idZeroShiftIso_delta _,
    idZeroShiftIso_not_mem_tcgSubgroupoid_of_cohomology_ne_zero
      TauCeti.deRhamCohomology.mk_circleAngularClosedForm_ne_zero⟩

end CircleWitness

/-! ### Source discrepancy counterexamples -/

section ErrataCounterexamples

/-- **Erratum 1 (`thm:main`, `Dyn_Twister_Theta.tex`, lines 1012–1018)**:
without connectedness (or `df ≠ 0`), Proposition `thm:main` fails: on the disconnected smooth
1-manifold `U = {x : ℝ | x ≠ 0}` equipped with `(0, 0, 0)`, the smooth locally constant function
`f(x) = 1_{x > 0}` is a nonconstant Casimir function, yet `Ψ_f ∈ 𝒯_fix`, so `¬ IsTMod Ψ_f`. -/
theorem erratum1_thm_main_counterexample :
    let U : TopologicalSpace.Opens ℝ := ⟨{x : ℝ | x ≠ 0}, isOpen_ne⟩
    ∃ (S : ThetaATP 𝓘(ℝ, ℝ) U) (f : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯) (hf : IsCasimir S f),
      (¬ ∃ c : ℝ, ∀ x : U, f x = c) ∧ ¬ IsTMod (conformalCasimirIso S hf) := by
  let U : TopologicalSpace.Opens ℝ := ⟨{x : ℝ | x ≠ 0}, isOpen_ne⟩
  let S : ThetaATP 𝓘(ℝ, ℝ) U := zeroThetaATP 0
  have hf_lc : IsLocallyConstant (fun x : U ↦ if (0 : ℝ) < x.1 then (1 : ℝ) else 0) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    rcases lt_or_gt_of_ne x.2 with hx_neg | hx_pos
    · have hnhd : {y : U | y.1 < 0} ∈ 𝓝 x :=
        (isOpen_Iio.preimage continuous_subtype_val).mem_nhds hx_neg
      filter_upwards [hnhd] with y hy
      simp [not_lt_of_gt hy, not_lt_of_gt hx_neg]
    · have hnhd : {y : U | 0 < y.1} ∈ 𝓝 x :=
        (isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hx_pos
      filter_upwards [hnhd] with y hy
      simp [hy, hx_pos]
  let f : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯ :=
    ⟨fun x ↦ if (0 : ℝ) < x.1 then 1 else 0, hf_lc.contMDiff⟩
  have hf_cas : IsCasimir S f := by
    rw [isCasimir_iff]
    exact zeroThetaATP_oneFormField 0 _
  refine ⟨S, f, hf_cas, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h1 := hc ⟨1, by norm_num⟩
    have hm1 := hc ⟨-1, by norm_num⟩
    norm_num [f] at h1 hm1
    linarith
  · rw [isTMod_iff, not_not, ← mem_tfixSubgroupoid_iff]
    exact conformalCasimirIso_mem_tfixSubgroupoid_of_isLocallyConstant S hf_cas hf_lc

/-- **Erratum 2(a) (`thm:structure-fibre (ii)`, lines 1133 & 1157–1161)**:
on `darbouxThetaATP` (`ℝ²`) with `f = 0`, `B = dx₀ ∧ dx₁` yields a non-bijective conformal gauge
map `Θ_{0, B}`, showing `B ↦ Θ_{f, B}` is not defined on all of `Ω²(M) / Ann(D)`. -/
theorem erratum2a_noninvertible_counterexample :
    ∃ B : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 2,
      ¬ Function.Bijective (conformalGaugeMap darbouxThetaATP 0 B) := by
  let B : SmoothForm (EucI 2) (Euc 2) ℝ 2 :=
    SmoothForm.wedge (eucOneForm (n := 2) 0) (eucOneForm (n := 2) 1)
  refine ⟨B, fun hbij ↦ ?_⟩
  have hzero : conformalGaugeMap darbouxThetaATP 0 B (eucOneForm (n := 2) 0) = 0 := by
    ext x v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [conformalGaugeMap_apply, expFun_zero, one_smul, SmoothForm.add_toRoughForm,
      Pi.add_apply, ContinuousAlternatingMap.add_apply, SmoothForm.interior_apply]
    change (eucOneForm (n := 2) 0).1 x v +
        B.1 x (Matrix.vecCons (isAlternatingBiderivation_eucBivector2.oneFormField
          (eucOneForm (n := 2) 0) x) v) = 0
    rw [hv, eucBivector2_oneFormField_eucOneForm_zero]
    have hcons : Matrix.vecCons (eucConstVF (n := 2) 1 x) ![v 0] =
        ![eucConstVF (n := 2) 1 x, v 0] := by
      ext i; fin_cases i <;> rfl
    have hB : B = SmoothForm.wedge (eucOneForm (n := 2) 0) (eucOneForm (n := 2) 1) := rfl
    rw [hcons, hB, SmoothForm.wedge_apply_one_one]
    simp only [eucOneForm_apply, eucProj_eucConstVF]
    norm_num
  have h0eq := hbij.injective (hzero.trans (conformalGaugeMap darbouxThetaATP 0 B).map_zero.symm)
  have hval := congrArg (fun (α : SmoothForm (EucI 2) (Euc 2) ℝ 1) ↦
    α.1 0 ![eucConstVF (n := 2) 0 0]) h0eq
  rw [eucOneForm_apply, eucProj_eucConstVF] at hval
  change (1 : ℝ) = (0 : SmoothForm (EucI 2) (Euc 2) ℝ 1).1 0 ![eucConstVF (n := 2) 0 0] at hval
  simp only [Submodule.coe_zero, Pi.zero_apply] at hval
  change (1 : ℝ) = 0 at hval
  norm_num at hval

/-- **Erratum 2(b) (`thm:structure-fibre (ii)`, lines 1133 & 1157–1161)**:
on `S = zeroThetaATP 0` over `ℝ³`, `B₁ = 0` and `B₂ = x₀ dx₁ ∧ dx₂` satisfy
`B₁ - B₂ ∈ Ann(D)` (equal in `Ω²(ℝ³)/Ann(D)`) and both define bijective maps `Θ_{0, Bᵢ} = id`,
yet they induce distinct morphisms in `ShiftFiber S 0` because their target fluxes differ. -/
theorem erratum2b_quotient_not_well_defined_on_shiftFiber :
    let S : ThetaATP 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) := zeroThetaATP 0
    let f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ := 0
    ∃ (hf : IsCasimir S f)
      (B₁ B₂ : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ℝ 2)
      (h₁ : Function.Bijective (conformalGaugeMap S f B₁))
      (h₂ : Function.Bijective (conformalGaugeMap S f B₂)),
      (Submodule.Quotient.mk B₁ :
          SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ℝ 2 ⧸
            annihilatorTwoForms S) =
        Submodule.Quotient.mk B₂ ∧
      (⟨_, conformalGaugeIso S hf B₁ h₁, conformalGaugeIso_mem_shiftFiber S hf B₁ h₁⟩ :
          ShiftFiber S ⟨mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 0 (SmoothForm.ofFunction f),
            mextDerivₗ_mem_closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 0 _⟩) ≠
        ⟨_, conformalGaugeIso S hf B₂ h₂, conformalGaugeIso_mem_shiftFiber S hf B₂ h₂⟩ := by
  let S : ThetaATP (EucI 3) (Euc 3) := zeroThetaATP 0
  let f : C^∞⟮EucI 3, Euc 3; ℝ⟯ := 0
  have hf : IsCasimir S f := by
    rw [isCasimir_iff]; exact zeroThetaATP_oneFormField 0 _
  let B₁ : SmoothForm (EucI 3) (Euc 3) ℝ 2 := 0
  let B₂ : SmoothForm (EucI 3) (Euc 3) ℝ 2 :=
    eucCoord (n := 3) 0 • SmoothForm.wedge (eucOneForm (n := 3) 1) (eucOneForm (n := 3) 2)
  have hmap_id (B : SmoothForm (EucI 3) (Euc 3) ℝ 2) :
      conformalGaugeMap S f B = LinearMap.id := by
    ext α x v
    rw [conformalGaugeMap_apply, expFun_zero, one_smul, zeroThetaATP_oneFormField,
      SmoothForm.interior_zero_field, add_zero, LinearMap.id_apply]
  have h₁ : Function.Bijective (conformalGaugeMap S f B₁) := by
    rw [hmap_id B₁]; exact Function.bijective_id
  have h₂ : Function.Bijective (conformalGaugeMap S f B₂) := by
    rw [hmap_id B₂]; exact Function.bijective_id
  have hAnn : B₁ - B₂ ∈ annihilatorTwoForms S := by
    rw [mem_annihilatorTwoForms_iff]
    intro α
    rw [zeroThetaATP_oneFormField, SmoothForm.interior_zero_field]
  refine ⟨hf, B₁, B₂, h₁, h₂, (Submodule.Quotient.eq (annihilatorTwoForms S)).mpr hAnn, ?_⟩
  rw [ne_eq, conformalGaugeIso_shiftFiber_eq_iff, Submodule.mem_inf, LinearMap.mem_ker, not_and]
  intro _ hker
  have hz : SmoothForm.ofFunction f = 0 := by
    change SmoothForm.ofFunction (0 : C^∞⟮EucI 3, Euc 3; ℝ⟯) = 0
    rw [← SmoothForm.ofFunctionLinearMap_apply, map_zero]
  rw [conformalDeform_leeForm, zeroThetaATP_leeForm, hz, map_zero,
    add_zero, ZeroMemClass.coe_zero, SmoothForm.lichnerowiczDerivₗ_zero_oneForm, map_sub, map_zero,
    zero_sub, neg_eq_zero] at hker
  have hdB₂ : (mextDerivₗ (EucI 3) 2 B₂).1 0
      ![eucConstVF (n := 3) 0 0, eucConstVF (n := 3) 1 0, eucConstVF (n := 3) 2 0] = 1 := by
    let ψ := SmoothForm.wedge (eucOneForm (n := 3) 1) (eucOneForm (n := 3) 2)
    have hfun : (B₂ : RoughForm (EucI 3) (Euc 3) ℝ 2) =
        fun y ↦ (eucCoord (n := 3) 0 y) • ψ.1 y := by
      funext y
      ext w
      exact SmoothForm.smul_contMDiffMap_apply (eucCoord (n := 3) 0) ψ y w
    rw [mextDerivₗ_apply, hfun, mextDeriv_fun_smul
      ((eucCoord (n := 3) 0).contMDiff.mdifferentiableAt (by simp))
      (ψ.mdifferentiableAt 0)]
    have he0 : eucCoord (n := 3) 0 (0 : Euc 3) = 0 := by simp [PiLp.zero_apply]
    rw [he0, zero_mul, add_zero]
    have hcast : (![eucConstVF (n := 3) 0 0, eucConstVF (n := 3) 1 0,
          eucConstVF (n := 3) 2 0] ∘ Fin.cast (show 0 + 1 + 2 = 2 + 1 by omega)) =
        ![eucConstVF (n := 3) 0 0, eucConstVF (n := 3) 1 0, eucConstVF (n := 3) 2 0] := by
      ext i; fin_cases i <;> rfl
    rw [hcast]
    have hm : mextDeriv (RoughForm.ofFunction (EucI 3) (eucCoord (n := 3) 0)) =
        (eucOneForm (n := 3) 0).1 := by
      rw [eucOneForm, mextDerivₗ_apply, SmoothForm.coe_ofFunction]
    rw [hm, ← SmoothForm.coe_wedge]
    exact flux3_eval_std 0
  have h0 := congrArg (fun (η : SmoothForm (EucI 3) (Euc 3) ℝ 3) ↦
    η.1 0 ![eucConstVF (n := 3) 0 0, eucConstVF (n := 3) 1 0,
      eucConstVF (n := 3) 2 0]) hker
  rw [hdB₂] at h0
  change (1 : ℝ) = (0 : SmoothForm (EucI 3) (Euc 3) ℝ 3).1 0 _ at h0
  simp only [Submodule.coe_zero, Pi.zero_apply] at h0
  change (1 : ℝ) = 0 at h0
  norm_num at h0

end ErrataCounterexamples

end Papers.arxiv_2608_09306
