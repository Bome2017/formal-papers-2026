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

public import PaperLib.Geometry.Symplectic.LocallyConformal
public import Papers.arxiv_2608_09306.GroupoidDelta
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Geometry.Manifold.DeRham.Witten
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv

/-!
# Conformal Casimir Transformations and Exact Shift Fibers `ℱ_X(df)`

This module formalizes the first part of Section 5 of `arXiv:2608.09306` (*Factorization of
Isomorphisms of `(H, θ)`-twisted Lie algebroids*, `Dyn_Twister_Theta.tex`, lines 975–1083 and
1231–1236):

1. **Casimir functions and conformal scaling**: `IsCasimir`, `expFun`, and exponential exterior
   differentiation rules.
2. **Conformal deformations `(Λ_f, H_f, θ_f)`** (`\eqref{eq:conformal-deformation}`, Proposition
   `prop:struct`): `conformalDeform`, verifying closedness of `θ_f`, `Λ_f♯(θ_f) = 0`, constant
   rank, `½[Λ_f, Λ_f] = Λ_f♯(H_f)`, and `d_{θ_f} H_f = 0`.
3. **Conformal Casimir isomorphisms `Ψ_f`** (Proposition `thm:main` and Remark, lines 1012–1043):
   `conformalCasimirIso`, its shift `Δ(Ψ_f) = df`, membership in `𝒯_mod` when `df ≠ 0` (and for
   nonconstant `f` on preconnected `M`), and membership in `𝒯_fix` when `f` is locally constant.
4. **Exact shift fibers `ℱ_X(df)` and reduction** (Proposition `prop:reduction`, lines 1044–1081):
   `ShiftFiber`, `TfixOut`, and `conformalReductionEquiv`.
5. **Zero-bivector `θ`-atP structures** (`Dyn_Twister_Theta.tex`, lines 1231–1236):
   `zeroThetaATP` and `idZeroShiftIso` witnessing `(0, 0, 0) ⟶ (0, 0, η)` for any closed
   `1`-form `η`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_09306

open Bundle CategoryTheory Filter Manifold Module VectorField TauCeti
open scoped ContDiff Manifold Topology

section ExpScaling

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M]

/-- Smooth exponential `x ↦ Real.exp (f x)` of a smooth real-valued function `f : C^∞(M)`. -/
def expFun (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ Real.exp (f x), (Real.contDiff_exp.comp_contMDiff f.contMDiff :)⟩

/-- Pointwise evaluation of `expFun f`. -/
@[simp] theorem expFun_apply (f : C^∞⟮I, M; ℝ⟯) (x : M) : expFun f x = Real.exp (f x) := by rfl

/-- Exponential of `0` is the constant function `1`. -/
@[simp] theorem expFun_zero : expFun (0 : C^∞⟮I, M; ℝ⟯) = 1 :=
  ContMDiffMap.ext fun x ↦ by
    rw [expFun_apply, ContMDiffMap.coe_zero, Pi.zero_apply, Real.exp_zero,
      ContMDiffMap.coe_one, Pi.one_apply]

/-- Exponential converts addition to multiplication: `expFun (f + g) = expFun f * expFun g`. -/
theorem expFun_add (f g : C^∞⟮I, M; ℝ⟯) : expFun (f + g) = expFun f * expFun g :=
  ContMDiffMap.ext fun x ↦ by
    rw [expFun_apply, ContMDiffMap.coe_add, Pi.add_apply, Real.exp_add,
      ContMDiffMap.coe_mul, Pi.mul_apply, expFun_apply, expFun_apply]

/-- Multiplicative inverse identity `expFun (-f) * expFun f = 1`. -/
@[simp] theorem expFun_neg_mul (f : C^∞⟮I, M; ℝ⟯) : expFun (-f) * expFun f = 1 := by
  rw [← expFun_add, neg_add_cancel, expFun_zero]

/-- Multiplicative inverse identity `expFun f * expFun (-f) = 1`. -/
@[simp] theorem expFun_mul_neg (f : C^∞⟮I, M; ℝ⟯) : expFun f * expFun (-f) = 1 := by
  rw [← expFun_add, add_neg_cancel, expFun_zero]

variable [IsManifold I ∞ M]

/-- Exterior derivative of `expFun f`: `d(e^f) = e^f • df`. -/
theorem mextDeriv_expFun (f : C^∞⟮I, M; ℝ⟯) :
    mextDerivₗ I 0 (SmoothForm.ofFunction (expFun f)) =
      expFun f • mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
  apply Subtype.ext
  funext x
  rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, SmoothForm.coe_smul_contMDiffMap,
    mextDerivₗ_apply, SmoothForm.coe_ofFunction]
  exact mextDeriv_ofFunction_comp_of_hasDerivAt (f.contMDiff.mdifferentiableAt (by simp))
    (Real.hasDerivAt_exp (f x))

/-- Identification of `TauCeti.expSMulEquiv k f 1 φ` with `expFun f • φ`. -/
theorem expSMulEquiv_one_eq_smul {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k) :
    TauCeti.expSMulEquiv k f 1 φ = expFun f • φ := by
  ext x v
  simp only [TauCeti.coe_expSMulEquiv, ContinuousAlternatingMap.smul_apply,
    SmoothForm.smul_contMDiffMap_apply, one_mul, expFun_apply]

/-- Identification of `TauCeti.expSMulEquiv k f (-1) φ` with `expFun (-f) • φ`. -/
theorem expSMulEquiv_neg_one_eq_smul {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k) :
    TauCeti.expSMulEquiv k f (-1) φ = expFun (-f) • φ := by
  ext x v
  simp only [TauCeti.coe_expSMulEquiv, ContinuousAlternatingMap.smul_apply,
    SmoothForm.smul_contMDiffMap_apply, neg_one_mul, expFun_apply, ContMDiffMap.coe_neg,
    Pi.neg_apply]

/-- `C^∞(M)`-linear automorphism `α ↦ e^f α` on smooth `1`-forms. -/
def expFun_oneFormEquiv (f : C^∞⟮I, M; ℝ⟯) :
    SmoothForm I M ℝ 1 ≃ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 where
  toFun α := expFun f • α
  invFun α := expFun (-f) • α
  map_add' α β := smul_add (expFun f) α β
  map_smul' g α := by
    simp only [RingHom.id_apply, smul_smul, mul_comm (expFun f) g]
  left_inv α := by dsimp only; rw [smul_smul, expFun_neg_mul, one_smul]
  right_inv α := by dsimp only; rw [smul_smul, expFun_mul_neg, one_smul]

/-- Forward evaluation of `expFun_oneFormEquiv`. -/
@[simp] theorem expFun_oneFormEquiv_apply (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1) :
    expFun_oneFormEquiv f α = expFun f • α := by rfl

/-- Inverse evaluation of `expFun_oneFormEquiv`. -/
@[simp] theorem expFun_oneFormEquiv_symm_apply (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1) :
    (expFun_oneFormEquiv f).symm α = expFun (-f) • α := by rfl

end ExpScaling

section Casimir

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- A smooth function `f : C^∞(M)` is a **Casimir function** for a `θ`-atP structure
`(Λ, H, θ)` if `Λ♯(df) = 0` (`Dyn_Twister_Theta.tex`, line 979). -/
def IsCasimir (S : ThetaATP I M) (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  S.isBivector.oneFormField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) = 0

/-- Characterization of `IsCasimir S f` as `Λ♯(df) = 0`. -/
@[simp] theorem isCasimir_iff (S : ThetaATP I M) (f : C^∞⟮I, M; ℝ⟯) :
    IsCasimir S f ↔ S.isBivector.oneFormField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) = 0 :=
  Iff.rfl

private lemma smoothForm_ofFunction_neg {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] (f : C^∞⟮I', M'; ℝ⟯) :
    SmoothForm.ofFunction (-f) = -SmoothForm.ofFunction f := by
  rw [← SmoothForm.ofFunctionLinearMap_apply, ← SmoothForm.ofFunctionLinearMap_apply, map_neg]

/-- If `f` is a Casimir function for `S`, then `-f` is also a Casimir function for `S`. -/
theorem isCasimir_neg {S : ThetaATP I M} {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f) :
    IsCasimir S (-f) := by
  rw [isCasimir_iff, smoothForm_ofFunction_neg, map_neg, map_neg, hf, neg_zero]

/-- Exponential of a Casimir function is again a Casimir function. -/
theorem isCasimir_expFun {S : ThetaATP I M} {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f) :
    IsCasimir S (expFun f) := by
  rw [isCasimir_iff, mextDeriv_expFun, map_smul, hf, smul_zero]

end Casimir

section ConformalDeformation

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- **Proposition `prop:struct`** (`Dyn_Twister_Theta.tex`, lines 980–1010):
given a `θ`-atP structure `S = (Λ, H, θ)` and a Casimir function `f ∈ Cas(Λ)`, the conformal
deformation `(Λ_f, H_f, θ_f) = (e^{-f} Λ, e^f H, θ + df)` is again a `θ`-atP structure on `M`.
-/
def conformalDeform (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f) :
    ThetaATP I M where
  bivector := LinearMap.smulBiderivation (expFun (-f)) S.bivector
  isBivector := LinearMap.isAlternatingBiderivation_smulBiderivation S.isBivector (expFun (-f))
  hasConstantRank := by
    obtain ⟨r, hr⟩ := S.hasConstantRank
    refine ⟨r, fun x ↦ ?_⟩
    have hdist : (LinearMap.isAlternatingBiderivation_smulBiderivation S.isBivector
        (expFun (-f))).characteristicDist x = S.isBivector.characteristicDist x := by
      ext v
      rw [LinearMap.IsAlternatingBiderivation.mem_characteristicDist_iff,
        LinearMap.IsAlternatingBiderivation.mem_characteristicDist_iff,
        S.isBivector.sharpAt_smulBiderivation (expFun (-f)) x]
      constructor
      · rintro ⟨ξ, rfl⟩
        exact ⟨expFun (-f) x • ξ, by rw [smul_apply, map_smul]⟩
      · rintro ⟨ξ, rfl⟩
        refine ⟨(Real.exp (-f x))⁻¹ • ξ, ?_⟩
        rw [smul_apply, map_smul, expFun_apply, ContMDiffMap.coe_neg, Pi.neg_apply, smul_smul,
          mul_inv_cancel₀ (Real.exp_pos _).ne', one_smul]
    rw [hdist, hr x]
  flux := TauCeti.expSMulEquiv 3 f 1 S.flux
  leeForm := S.leeForm + mextDerivₗ I 0 (SmoothForm.ofFunction f)
  isClosed_leeForm :=
    S.isClosed_leeForm.add (SmoothForm.isClosed_mextDerivₗ (SmoothForm.ofFunction f))
  sharp_leeForm := by
    rw [S.isBivector.oneFormField_smulBiderivation, map_add, S.sharp_leeForm, hf, add_zero,
      smul_zero]
  schouten_eq := by
    have hf_exp : S.isBivector.oneFormField
        (mextDerivₗ I 0 (SmoothForm.ofFunction (expFun (-f)))) = 0 :=
      isCasimir_expFun (isCasimir_neg hf)
    rw [S.isBivector.schoutenBivector_smulBiderivation hf_exp, S.schouten_eq,
      S.isBivector.sharpForm_smulBiderivation, expSMulEquiv_one_eq_smul,
      (S.isBivector.sharpForm 3).map_smul, smul_smul]
    have hpow : expFun (-f) ^ 3 * expFun f = expFun (-f) * expFun (-f) := by
      calc
        expFun (-f) ^ 3 * expFun f
          = expFun (-f) * expFun (-f) * (expFun (-f) * expFun f) := by ring
        _ = expFun (-f) * expFun (-f) * 1 := by rw [expFun_neg_mul]
        _ = expFun (-f) * expFun (-f) := mul_one _
    rw [hpow]
  lichnerowicz_flux := by
    rw [SmoothForm.lichnerowiczDerivₗ_add_mextDeriv_eq_zero_iff,
      ← TauCeti.expSMulEquiv_symm, LinearEquiv.symm_apply_apply]
    exact S.lichnerowicz_flux

/-- Bivector of `conformalDeform S hf` is `e^{-f} • S.bivector`. -/
@[simp] theorem conformalDeform_bivector (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) :
    (conformalDeform S hf).bivector = LinearMap.smulBiderivation (expFun (-f)) S.bivector := by
  rfl

/-- Anchor of `conformalDeform S hf` satisfies `Λ_f♯(α) = e^{-f} • Λ♯(α)`. -/
@[simp] theorem conformalDeform_oneFormField (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) (α : SmoothForm I M ℝ 1) :
    (conformalDeform S hf).isBivector.oneFormField α =
      expFun (-f) • S.isBivector.oneFormField α :=
  S.isBivector.oneFormField_smulBiderivation (expFun (-f)) α

/-- Flux `3`-form of `conformalDeform S hf` is `TauCeti.expSMulEquiv 3 f 1 S.flux`. -/
@[simp] theorem conformalDeform_flux (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) :
    (conformalDeform S hf).flux = TauCeti.expSMulEquiv 3 f 1 S.flux := by rfl

/-- Flux `3`-form of `conformalDeform S hf` written as `expFun f • S.flux`. -/
theorem conformalDeform_flux_eq_smul (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) :
    (conformalDeform S hf).flux = expFun f • S.flux :=
  expSMulEquiv_one_eq_smul f S.flux

/-- Lee `1`-form of `conformalDeform S hf` is `θ + df`. -/
@[simp] theorem conformalDeform_leeForm (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) :
    (conformalDeform S hf).leeForm = S.leeForm + mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
  rfl

end ConformalDeformation

section ConformalCasimirIso

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

private lemma derivation_oneFormField_expFun_eq_zero {S : ThetaATP I M}
    {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f) (γ : SmoothForm I M ℝ 1) :
    derivationEquivSmoothVectorField.symm (S.isBivector.oneFormField γ) (expFun f) = 0 := by
  ext x
  rw [ContMDiffSection.derivationEquivSmoothVectorField_symm_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    ← SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, ← SmoothForm.evalVectorField_apply]
  have h1 : SmoothForm.evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction (expFun f)))
      (S.isBivector.oneFormField γ) = 0 := by
    ext y
    rw [SmoothForm.evalVectorField_apply, ← S.isBivector.oneFormPairing_apply,
      S.isBivector.oneFormPairing_skew, ContMDiffMap.coe_neg, Pi.neg_apply,
      S.isBivector.oneFormPairing_apply, isCasimir_expFun hf, ContMDiffSection.coe_zero,
      Pi.zero_apply, map_zero, neg_zero, ContMDiffMap.coe_zero, Pi.zero_apply]
  rw [h1, ContMDiffMap.coe_zero, Pi.zero_apply]

/-- **Proposition `thm:main` (morphism construction)** (`Dyn_Twister_Theta.tex`, lines 1012–1038):
for any Casimir function `f ∈ Cas(Λ)`, the `C^∞(M)`-linear automorphism `Ψ_f(α) = e^f α` is an
isomorphism of `(H, θ)`-twisted Lie algebroids from `S = (Λ, H, θ)` to
`conformalDeform S hf = (Λ_f, H_f, θ_f)`. -/
def conformalCasimirIso (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f) :
    S ⟶ conformalDeform S hf where
  toLinearEquiv := expFun_oneFormEquiv f
  anchor_comp α := by
    rw [expFun_oneFormEquiv_apply, conformalDeform_oneFormField, map_smul, smul_smul,
      expFun_neg_mul, one_smul]
  map_bracket α β := by
    have hanc (γ : SmoothForm I M ℝ 1) :
        (conformalDeform S hf).isBivector.oneFormField (expFun f • γ) =
          S.isBivector.oneFormField γ := by
      rw [conformalDeform_oneFormField, map_smul, smul_smul, expFun_neg_mul, one_smul]
    have hkoszul : (conformalDeform S hf).isBivector.oneFormKoszulBracket
        (expFun f • α) (expFun f • β) =
        expFun f • S.isBivector.oneFormKoszulBracket α β -
          (expFun f * S.isBivector.oneFormPairing α β) •
            mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
      change (LinearMap.isAlternatingBiderivation_smulBiderivation S.isBivector
          (expFun (-f))).oneFormKoszulBracket (expFun f • α) (expFun f • β) = _
      rw [S.isBivector.oneFormKoszulBracket_smulBiderivation (expFun (-f)),
        S.isBivector.oneFormKoszulBracket_smul_left,
        S.isBivector.oneFormKoszulBracket_smul_right,
        derivation_oneFormField_expFun_eq_zero hf,
        derivation_oneFormField_expFun_eq_zero hf, zero_smul, add_zero, zero_smul, sub_zero,
        smul_smul, smul_smul, expFun_neg_mul, one_mul, mextDeriv_expFun,
        smoothForm_ofFunction_neg, map_neg, smul_neg, smul_neg]
      have hpair : S.isBivector.oneFormPairing (expFun f • α) (expFun f • β) =
          expFun f * (expFun f * S.isBivector.oneFormPairing α β) := by
        rw [S.isBivector.oneFormPairing.map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
          smul_eq_mul]
      rw [hpair, smul_smul]
      have hcoef : expFun f * (expFun f * S.isBivector.oneFormPairing α β) * expFun (-f) =
          expFun f * S.isBivector.oneFormPairing α β := by
        calc
          expFun f * (expFun f * S.isBivector.oneFormPairing α β) * expFun (-f)
            = expFun f * S.isBivector.oneFormPairing α β * (expFun f * expFun (-f)) := by ring
          _ = expFun f * S.isBivector.oneFormPairing α β * 1 := by rw [expFun_mul_neg]
          _ = expFun f * S.isBivector.oneFormPairing α β := mul_one _
      rw [hcoef, sub_eq_add_neg]
    have hflux : ((conformalDeform S hf).flux.interior
          ((conformalDeform S hf).isBivector.oneFormField (expFun f • α))).interior
          ((conformalDeform S hf).isBivector.oneFormField (expFun f • β)) =
        expFun f • ((S.flux.interior (S.isBivector.oneFormField α)).interior
          (S.isBivector.oneFormField β)) := by
      rw [hanc α, hanc β, conformalDeform_flux_eq_smul, SmoothForm.interior_smul_contMDiffMap,
        SmoothForm.interior_smul_contMDiffMap]
    have hlee : (conformalDeform S hf).isBivector.oneFormPairing (expFun f • α) (expFun f • β) •
          (conformalDeform S hf).leeForm =
        expFun f • (S.isBivector.oneFormPairing α β • S.leeForm) +
          (expFun f * S.isBivector.oneFormPairing α β) •
            mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
      change (LinearMap.isAlternatingBiderivation_smulBiderivation S.isBivector
          (expFun (-f))).oneFormPairing (expFun f • α) (expFun f • β) •
          (S.leeForm + mextDerivₗ I 0 (SmoothForm.ofFunction f)) = _
      rw [S.isBivector.oneFormPairing_smulBiderivation (expFun (-f)),
        S.isBivector.oneFormPairing.map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
        smul_eq_mul]
      have hcoef : expFun (-f) * (expFun f * (expFun f * S.isBivector.oneFormPairing α β)) =
          expFun f * S.isBivector.oneFormPairing α β := by
        calc
          expFun (-f) * (expFun f * (expFun f * S.isBivector.oneFormPairing α β))
            = (expFun (-f) * expFun f) * (expFun f * S.isBivector.oneFormPairing α β) := by ring
          _ = 1 * (expFun f * S.isBivector.oneFormPairing α β) := by rw [expFun_neg_mul]
          _ = expFun f * S.isBivector.oneFormPairing α β := one_mul _
      rw [hcoef, smul_add, smul_smul]
    simp only [expFun_oneFormEquiv_apply]
    rw [ThetaATP.twistedKoszulBracket_apply, ThetaATP.twistedKoszulBracket_apply, hkoszul, hflux,
      hlee, smul_add, smul_add]
    abel

/-- Forward action `(conformalCasimirIso S hf) α = expFun f • α`. -/
@[simp] theorem conformalCasimirIso_apply (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) (α : SmoothForm I M ℝ 1) :
    conformalCasimirIso S hf α = expFun f • α := by rfl

/-- Inverse action `(Groupoid.inv (conformalCasimirIso S hf)) α = expFun (-f) • α`. -/
theorem conformalCasimirIso_inv_apply (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) (α : SmoothForm I M ℝ 1) :
    Groupoid.inv (conformalCasimirIso S hf) α = expFun (-f) • α := by rfl

/-- Underlying inverse `LinearEquiv` action `(conformalCasimirIso S hf).toLinearEquiv.symm α =
expFun (-f) • α`. -/
@[simp] theorem conformalCasimirIso_toLinearEquiv_symm_apply (S : ThetaATP I M)
    {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f) (α : SmoothForm I M ℝ 1) :
    (conformalCasimirIso S hf).toLinearEquiv.symm α = expFun (-f) • α := by rfl

/-- Underlying `1`-form of `Δ(Ψ_f)` equals `df`. -/
theorem conformalCasimirIso_delta (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) :
    (conformalCasimirIso S hf).delta.1 = mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
  rw [ThetaATPIso.delta_coe, conformalDeform_leeForm, add_sub_cancel_left]

/-- Shift invariant `Δ(Ψ_f)` equals `df` in `closedForms I M 1`. -/
@[simp] theorem conformalCasimirIso_delta_eq (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) :
    (conformalCasimirIso S hf).delta =
      ⟨mextDerivₗ I 0 (SmoothForm.ofFunction f), mextDerivₗ_mem_closedForms I 0 _⟩ :=
  Subtype.ext (conformalCasimirIso_delta S hf)

/-- Exact characterization `IsTMod (conformalCasimirIso S hf) ↔ df ≠ 0`. -/
theorem isTMod_conformalCasimirIso_iff (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) :
    IsTMod (conformalCasimirIso S hf) ↔ mextDerivₗ I 0 (SmoothForm.ofFunction f) ≠ 0 := by
  rw [isTMod_iff, ne_eq, ne_eq, Subtype.ext_iff, ZeroMemClass.coe_zero,
    conformalCasimirIso_delta]

/-- Sharp sufficient condition for `Ψ_f ∈ 𝒯_mod`:
`df ≠ 0` implies `IsTMod (conformalCasimirIso S hf)`. -/
theorem isTMod_conformalCasimirIso_of_mextDeriv_ne_zero (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) (hdf : mextDerivₗ I 0 (SmoothForm.ofFunction f) ≠ 0) :
    IsTMod (conformalCasimirIso S hf) :=
  (isTMod_conformalCasimirIso_iff S hf).mpr hdf

/-- Characterization of `Ψ_f ∈ 𝒯_fix`: `conformalCasimirIso S hf ∈ 𝒯_fix` iff `f` is locally
constant (`Dyn_Twister_Theta.tex`, Remark at lines 1040–1042). -/
theorem conformalCasimirIso_mem_tfixSubgroupoid_iff_isLocallyConstant (S : ThetaATP I M)
    {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f) :
    conformalCasimirIso S hf ∈
        (tfixSubgroupoid (I := I) (M := M)).arrows S (conformalDeform S hf) ↔
      IsLocallyConstant f := by
  rw [mem_tfixSubgroupoid_iff, Subtype.ext_iff, ZeroMemClass.coe_zero, conformalCasimirIso_delta,
    ← Subtype.val_inj, mextDerivₗ_apply, SmoothForm.coe_ofFunction, Submodule.coe_zero,
    TauCeti.mextDeriv_ofFunction_eq_zero_iff (f.contMDiff.mdifferentiable (by simp))]

/-- **Remark (lines 1040–1042)**: if `f` is locally constant, then `Ψ_f ∈ 𝒯_fix`. -/
theorem conformalCasimirIso_mem_tfixSubgroupoid_of_isLocallyConstant (S : ThetaATP I M)
    {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f) (hlc : IsLocallyConstant f) :
    conformalCasimirIso S hf ∈
      (tfixSubgroupoid (I := I) (M := M)).arrows S (conformalDeform S hf) :=
  (conformalCasimirIso_mem_tfixSubgroupoid_iff_isLocallyConstant S hf).mpr hlc

/-- **Proposition `thm:main` (connected case)** (`Dyn_Twister_Theta.tex`, lines 1012–1018):
on a preconnected manifold `M`, any nonconstant Casimir function `f` induces a conformal Casimir
isomorphism `Ψ_f` belonging to `𝒯_mod`. -/
theorem isTMod_conformalCasimirIso_of_not_const [PreconnectedSpace M] (S : ThetaATP I M)
    {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f) (hnc : ¬ ∃ c : ℝ, ∀ x, f x = c) :
    IsTMod (conformalCasimirIso S hf) := by
  rw [isTMod_iff, ne_eq, ← mem_tfixSubgroupoid_iff]
  intro hmem
  have hlc : IsLocallyConstant f :=
    (conformalCasimirIso_mem_tfixSubgroupoid_iff_isLocallyConstant S hf).mp hmem
  obtain ⟨c, hc⟩ := hlc.exists_eq_const
  exact hnc ⟨c, fun x ↦ congrFun hc x⟩

end ConformalCasimirIso

section ShiftFiberReduction

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- The **shift fiber** `ℱ_X(η) = { Φ ∈ Mor(𝒯(M)) : source(Φ) = X, Δ(Φ) = η }`
(`Dyn_Twister_Theta.tex`, line 1048). -/
@[expose] def ShiftFiber (S : ThetaATP I M) (η : closedForms I M 1) : Type _ :=
  Σ S' : ThetaATP I M, { Φ : S ⟶ S' // Φ.delta = η }

/-- The star `{ χ ∈ 𝒯_fix : source(χ) = S }` of fixed-`θ` morphisms issuing from `S`
(`Dyn_Twister_Theta.tex`, line 1054). -/
@[expose] def TfixOut (S : ThetaATP I M) : Type _ :=
  Σ S' : ThetaATP I M, ↥((tfixSubgroupoid (I := I) (M := M)).arrows S S')

/-- **Proposition `prop:reduction`** (`Dyn_Twister_Theta.tex`, lines 1051–1081):
for any `S : ThetaATP I M` and `f ∈ Cas(Λ)`, left-precomposition with `Ψ_f⁻¹` (`τ(Φ) = Φ ∘ Ψ_f⁻¹`)
establishes a bijection between `ℱ_S(df)` and the star of `𝒯_fix` issuing from `Y_f`, with inverse
`σ(χ) = χ ∘ Ψ_f`. -/
def conformalReductionEquiv (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f) :
    ShiftFiber S ⟨mextDerivₗ I 0 (SmoothForm.ofFunction f), mextDerivₗ_mem_closedForms I 0 _⟩ ≃
      TfixOut (conformalDeform S hf) where
  toFun x := ⟨x.1, Groupoid.inv (conformalCasimirIso S hf) ≫ x.2.1, by
    rw [mem_tfixSubgroupoid_iff, ThetaATPIso.delta_comp, ThetaATPIso.delta_inv, x.2.2]
    apply Subtype.ext
    rw [Submodule.coe_add, Submodule.coe_neg, ZeroMemClass.coe_zero,
      conformalCasimirIso_delta, add_neg_cancel]⟩
  invFun y := ⟨y.1, conformalCasimirIso S hf ≫ y.2.1, by
    rw [ThetaATPIso.delta_comp, (mem_tfixSubgroupoid_iff y.2.1).mp y.2.2, zero_add]
    exact Subtype.ext (conformalCasimirIso_delta S hf)⟩
  left_inv x := by
    cases x
    dsimp only
    refine congrArg (Sigma.mk _) (Subtype.ext (ThetaATPIso.ext fun α ↦ ?_))
    rw [ThetaATPIso.comp_apply, ThetaATPIso.comp_apply, ThetaATPIso.groupoid_inv_apply_self]
  right_inv y := by
    cases y
    dsimp only
    refine congrArg (Sigma.mk _) (Subtype.ext (ThetaATPIso.ext fun α ↦ ?_))
    rw [ThetaATPIso.comp_apply, ThetaATPIso.comp_apply, ThetaATPIso.apply_groupoid_inv]

/-- Target object of `conformalReductionEquiv S hf x` equals `x.1`. -/
@[simp] theorem conformalReductionEquiv_fst (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f)
    (x : ShiftFiber S ⟨mextDerivₗ I 0 (SmoothForm.ofFunction f),
      mextDerivₗ_mem_closedForms I 0 _⟩) :
    (conformalReductionEquiv S hf x).1 = x.1 := by rfl

/-- Underlying morphism of `conformalReductionEquiv S hf x` is `Groupoid.inv Ψ_f ≫ x.2.1`
(up to the definitional target identification `conformalReductionEquiv_fst`). -/
theorem conformalReductionEquiv_snd_eq (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f)
    (x : ShiftFiber S ⟨mextDerivₗ I 0 (SmoothForm.ofFunction f),
      mextDerivₗ_mem_closedForms I 0 _⟩) :
    (conformalReductionEquiv S hf x).2.1 =
      (Groupoid.inv (conformalCasimirIso S hf) ≫ x.2.1) ≫
        eqToHom (conformalReductionEquiv_fst S hf x).symm := by
  refine ThetaATPIso.ext fun α ↦ ?_
  rw [ThetaATPIso.comp_apply, ThetaATPIso.eqToHom_apply]
  rfl

/-- Pointwise `1`-form action of `(conformalReductionEquiv S hf x).2.1` as
`Groupoid.inv Ψ_f ≫ x.2.1`. -/
theorem conformalReductionEquiv_snd_comp_apply (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f)
    (x : ShiftFiber S ⟨mextDerivₗ I 0 (SmoothForm.ofFunction f),
      mextDerivₗ_mem_closedForms I 0 _⟩) (α : SmoothForm I M ℝ 1) :
    (conformalReductionEquiv S hf x).2.1 α =
      (Groupoid.inv (conformalCasimirIso S hf) ≫ x.2.1) α := by rfl

/-- Pointwise `1`-form action of `(conformalReductionEquiv S hf x).2.1`. -/
@[simp] theorem conformalReductionEquiv_snd_apply (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f)
    (x : ShiftFiber S ⟨mextDerivₗ I 0 (SmoothForm.ofFunction f),
      mextDerivₗ_mem_closedForms I 0 _⟩) (α : SmoothForm I M ℝ 1) :
    (conformalReductionEquiv S hf x).2.1 α = x.2.1 (expFun (-f) • α) := by
  rw [conformalReductionEquiv_snd_comp_apply, ThetaATPIso.comp_apply,
    conformalCasimirIso_inv_apply]

/-- Target object of `(conformalReductionEquiv S hf).symm y` equals `y.1`. -/
@[simp] theorem conformalReductionEquiv_symm_fst (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) (y : TfixOut (conformalDeform S hf)) :
    ((conformalReductionEquiv S hf).symm y).1 = y.1 := by rfl

/-- Underlying morphism of `(conformalReductionEquiv S hf).symm y` is `Ψ_f ≫ y.2.1`
(up to the definitional target identification `conformalReductionEquiv_symm_fst`). -/
theorem conformalReductionEquiv_symm_snd_eq (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) (y : TfixOut (conformalDeform S hf)) :
    ((conformalReductionEquiv S hf).symm y).2.1 =
      (conformalCasimirIso S hf ≫ y.2.1) ≫
        eqToHom (conformalReductionEquiv_symm_fst S hf y).symm := by
  refine ThetaATPIso.ext fun α ↦ ?_
  rw [ThetaATPIso.comp_apply, ThetaATPIso.eqToHom_apply]
  rfl

/-- Pointwise `1`-form action of `((conformalReductionEquiv S hf).symm y).2.1` as
`Ψ_f ≫ y.2.1`. -/
theorem conformalReductionEquiv_symm_snd_comp_apply (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) (y : TfixOut (conformalDeform S hf)) (α : SmoothForm I M ℝ 1) :
    ((conformalReductionEquiv S hf).symm y).2.1 α = (conformalCasimirIso S hf ≫ y.2.1) α := by
  rfl

/-- Pointwise `1`-form action of `((conformalReductionEquiv S hf).symm y).2.1`. -/
@[simp] theorem conformalReductionEquiv_symm_snd_apply (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) (y : TfixOut (conformalDeform S hf)) (α : SmoothForm I M ℝ 1) :
    ((conformalReductionEquiv S hf).symm y).2.1 α = y.2.1 (expFun f • α) := by
  rw [conformalReductionEquiv_symm_snd_comp_apply, ThetaATPIso.comp_apply,
    conformalCasimirIso_apply]

end ShiftFiberReduction

section ZeroStructure

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

private lemma sharpAt_zero_biderivation (x : M) :
    (LinearMap.isAlternatingBiderivation_zero (R := ℝ) (A := C^∞⟮I, M; ℝ⟯)).sharpAt x = 0 := by
  symm
  refine LinearMap.isAlternatingBiderivation_zero.eq_sharpAt_of_mvfderiv x 0 fun f ↦ ?_
  symm
  apply tangentToPointDerivation_injective (I := I) x
  ext (g : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply, zero_apply, map_zero,
    Derivation.mvfderiv_vectorField, LinearMap.IsAlternatingBiderivation.rightDerivation_apply]
  rfl

/-- The zero-bivector `θ`-atP structure `(0, 0, θ)` associated to any closed `1`-form
`θ ∈ Z¹_dR(M)` (`Dyn_Twister_Theta.tex`, lines 1233–1235). -/
def zeroThetaATP (θ : closedForms I M 1) : ThetaATP I M where
  bivector := 0
  isBivector := LinearMap.isAlternatingBiderivation_zero
  hasConstantRank := ⟨0, fun x ↦ by
    have hbot : (LinearMap.isAlternatingBiderivation_zero (R := ℝ)
        (A := C^∞⟮I, M; ℝ⟯)).characteristicDist x = ⊥ := by
      ext v
      simp only [LinearMap.IsAlternatingBiderivation.mem_characteristicDist_iff,
        sharpAt_zero_biderivation, zero_apply, Submodule.mem_bot, exists_const, eq_comm]
    rw [hbot, finrank_bot]⟩
  flux := 0
  leeForm := θ.1
  isClosed_leeForm := (SmoothForm.isClosed_def _).mpr ((mem_closedForms I θ.1).mp θ.2)
  sharp_leeForm := by
    ext x
    rw [LinearMap.IsAlternatingBiderivation.oneFormField_apply, sharpAt_zero_biderivation,
      zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
  schouten_eq := by
    have hzero : ∀ α β : SmoothForm I M ℝ 1,
        (LinearMap.isAlternatingBiderivation_zero (R := ℝ) (A := C^∞⟮I, M; ℝ⟯)).schoutenDefect
          α β = 0 := by
      intro α β
      rw [LinearMap.IsAlternatingBiderivation.schoutenDefect_def]
      have h1 : (LinearMap.isAlternatingBiderivation_zero (R := ℝ)
          (A := C^∞⟮I, M; ℝ⟯)).oneFormField α = 0 := by
        ext x
        rw [LinearMap.IsAlternatingBiderivation.oneFormField_apply, sharpAt_zero_biderivation,
          zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
      have h2 : (LinearMap.isAlternatingBiderivation_zero (R := ℝ)
          (A := C^∞⟮I, M; ℝ⟯)).oneFormField β = 0 := by
        ext x
        rw [LinearMap.IsAlternatingBiderivation.oneFormField_apply, sharpAt_zero_biderivation,
          zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
      have h3 : (LinearMap.isAlternatingBiderivation_zero (R := ℝ)
          (A := C^∞⟮I, M; ℝ⟯)).oneFormField
          ((LinearMap.isAlternatingBiderivation_zero (R := ℝ)
            (A := C^∞⟮I, M; ℝ⟯)).oneFormKoszulBracket α β) = 0 := by
        ext x
        rw [LinearMap.IsAlternatingBiderivation.oneFormField_apply, sharpAt_zero_biderivation,
          zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
      rw [h1, h2, h3, map_zero, sub_zero]
    ext v x
    simp only [LinearMap.IsAlternatingBiderivation.schoutenBivector_apply_vec, hzero,
      SmoothForm.evalVectorField_zero_right, map_zero, zero_apply]
  lichnerowicz_flux := map_zero _

/-- Bivector of `zeroThetaATP θ` is `0`. -/
@[simp] theorem zeroThetaATP_bivector (θ : closedForms I M 1) :
    (zeroThetaATP (I := I) (M := M) θ).bivector = 0 := by rfl

/-- Flux of `zeroThetaATP θ` is `0`. -/
@[simp] theorem zeroThetaATP_flux (θ : closedForms I M 1) :
    (zeroThetaATP (I := I) (M := M) θ).flux = 0 := by rfl

/-- Lee `1`-form of `zeroThetaATP θ` is `θ.1`. -/
@[simp] theorem zeroThetaATP_leeForm (θ : closedForms I M 1) :
    (zeroThetaATP (I := I) (M := M) θ).leeForm = θ.1 := by rfl

/-- One-form anchor of `zeroThetaATP θ` vanishes identically. -/
@[simp] theorem zeroThetaATP_oneFormField (θ : closedForms I M 1) (α : SmoothForm I M ℝ 1) :
    (zeroThetaATP (I := I) (M := M) θ).isBivector.oneFormField α = 0 := by
  ext x
  rw [LinearMap.IsAlternatingBiderivation.oneFormField_apply]
  change (LinearMap.isAlternatingBiderivation_zero (R := ℝ) (A := C^∞⟮I, M; ℝ⟯)).sharpAt x
    (SmoothForm.degreeOneEquiv α x) = _
  rw [sharpAt_zero_biderivation, zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply]

/-- Twisted Koszul bracket of `zeroThetaATP θ` vanishes identically. -/
theorem zeroThetaATP_twistedKoszulBracket (θ : closedForms I M 1)
    (α β : SmoothForm I M ℝ 1) :
    (zeroThetaATP (I := I) (M := M) θ).twistedKoszulBracket α β = 0 := by
  rw [ThetaATP.twistedKoszulBracket_apply,
    LinearMap.IsAlternatingBiderivation.oneFormKoszulBracket_eq_lieDeriv_sub_interior,
    zeroThetaATP_oneFormField, zeroThetaATP_oneFormField, SmoothForm.lieDeriv_zero_field,
    SmoothForm.interior_zero_field, sub_zero, zeroThetaATP_flux, SmoothForm.interior_zero,
    SmoothForm.interior_zero, zero_add]
  have hpair : (zeroThetaATP (I := I) (M := M) θ).isBivector.oneFormPairing α β = 0 := by
    ext x
    rw [LinearMap.IsAlternatingBiderivation.oneFormPairing_apply, zeroThetaATP_oneFormField,
      ContMDiffSection.coe_zero, Pi.zero_apply, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply]
  rw [hpair, zero_smul, add_zero]

/-- **Non-exact shift realization on zero structures** (`Dyn_Twister_Theta.tex`, lines 1233–1236):
for any closed `1`-form `η ∈ Z¹_dR(M)`, the identity `id : Ω¹(M) → Ω¹(M)` is a morphism
`(0, 0, 0) ⟶ (0, 0, η)` in `𝒯(M)` with `Δ(id) = η`. -/
def idZeroShiftIso (η : closedForms I M 1) :
    zeroThetaATP (I := I) (M := M) 0 ⟶ zeroThetaATP η where
  toLinearEquiv := LinearEquiv.refl _ _
  anchor_comp α := by
    rw [LinearEquiv.refl_apply, zeroThetaATP_oneFormField, zeroThetaATP_oneFormField]
  map_bracket α β := by
    rw [LinearEquiv.refl_apply, LinearEquiv.refl_apply, LinearEquiv.refl_apply,
      zeroThetaATP_twistedKoszulBracket, zeroThetaATP_twistedKoszulBracket]

/-- Forward action of `idZeroShiftIso η` is the identity on `Ω¹(M)`. -/
@[simp] theorem idZeroShiftIso_apply (η : closedForms I M 1) (α : SmoothForm I M ℝ 1) :
    idZeroShiftIso (I := I) (M := M) η α = α := by rfl

/-- Shift invariant of `idZeroShiftIso η` equals `η`. -/
@[simp] theorem idZeroShiftIso_delta (η : closedForms I M 1) :
    (idZeroShiftIso (I := I) (M := M) η).delta = η := by
  ext x v
  rw [ThetaATPIso.delta_coe, zeroThetaATP_leeForm, zeroThetaATP_leeForm, ZeroMemClass.coe_zero,
    sub_zero]

end ZeroStructure

end Papers.arxiv_2608_09306
