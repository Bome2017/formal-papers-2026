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

public import PaperLib.Algebra.LieRinehartAlgebra.DeRham
public import PaperLib.Geometry.Manifold.PoissonManifold.CotangentEndomorphism
public import Papers.arxiv_2608_09306.ThetaCourant
public import TauCeti.Geometry.Manifold.DeRham.Basic

import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# `(H, θ)`-Twisted Cotangent Lie Algebroid and Cohomology

This module formalizes Subsection 2.3 of `arXiv:2608.09306`
(*Factorization of Isomorphisms of `(H, θ)`-twisted Lie algebroids*,
`Dyn_Twister_Theta.tex`, lines 546–585):

1. **`(H, θ)`-twisted Koszul bracket and cotangent Lie algebroid**:
   `ThetaATP.twistedKoszulBracket`
   (`[α, β]_{H, θ} = [α, β]_K + i_{Λ♯ β} i_{Λ♯ α} H + Λ(α, β) θ`),
   its Courant–Dirac graph identity `(Λ♯ α, α) ∘_{θ, H} (Λ♯ β, β) = (Λ♯ [α, β]_{H, θ},
   [α, β]_{H, θ})`, and the induced `TauCeti.LieAlgebroid` structure
   `ThetaATP.cotangentLieAlgebroid` (`𝒜(Λ, H, θ)`) on `T^* M` with anchor `Λ♯` (reproving the
   cited result of Nansidi–Tangue Ndawa–Dongho directly under standard Lean axioms).
2. **`θ`-almost twisted Poisson cohomology and de Rham comparison**:
   `ThetaATP.cochainComplex` (`\eqref{eq:opcobord}`), `ThetaATP.cohomology`
   (`H^n_{θ\text{-atP}}(M)`), the anticommutation identity `∂_{H, θ} ∘ Λ♯ = -Λ♯ ∘ d`
   (`ThetaATP.deRhamDeriv_sharpCochain_eq_neg`), the induced morphism
   `ThetaATP.sharpCohomologyMap`, and the proof that `sharpCohomologyMap` is bijective in every
   degree when `Λ` is nondegenerate (`ker Λ♯ = ⊥`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_09306

open Bundle CategoryTheory Filter Manifold Module VectorField TauCeti
open scoped ContDiff LieRinehartAlgebra Manifold Topology

section TwistedLieAlgebroidAndCohomology

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- The **`(H, θ)`-twisted Koszul bracket** on `Ω¹(M)` associated to `S : ThetaATP I M`:
`[α, β]_{H, θ} = [α, β]_K + i_{Λ♯ β} i_{Λ♯ α} H + Λ(α, β) • θ`
(`Dyn_Twister_Theta.tex`, §2.3, lines 551–557). -/
def ThetaATP.twistedKoszulBracket (S : ThetaATP I M) :
    SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 1 where
  toFun α :=
    { toFun := fun β ↦ S.isBivector.oneFormKoszulBracket α β +
        (S.flux.interior (S.isBivector.oneFormField α)).interior (S.isBivector.oneFormField β) +
        S.isBivector.oneFormPairing α β • S.leeForm
      map_add' := fun β₁ β₂ ↦ by
        simp only [map_add, SmoothForm.interior_add_field, add_smul]
        abel
      map_smul' := fun c β ↦ by
        simp only [map_smul, LinearMap.map_smul_of_tower, SmoothForm.interior_smul_field,
          RingHom.id_apply, smul_assoc, smul_add] }
  map_add' α₁ α₂ := LinearMap.ext fun β ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      SmoothForm.interior_add_field, SmoothForm.interior_add, add_smul]
    abel
  map_smul' c α := LinearMap.ext fun β ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      map_smul, LinearMap.map_smul_of_tower, SmoothForm.interior_smul_field,
      SmoothForm.interior_smul, smul_assoc, smul_add]

/-- Definitional expansion of `ThetaATP.twistedKoszulBracket`. -/
@[simp] theorem ThetaATP.twistedKoszulBracket_apply (S : ThetaATP I M)
    (α β : SmoothForm I M ℝ 1) :
    S.twistedKoszulBracket α β = S.isBivector.oneFormKoszulBracket α β +
      (S.flux.interior (S.isBivector.oneFormField α)).interior (S.isBivector.oneFormField β) +
      S.isBivector.oneFormPairing α β • S.leeForm := by rfl

/-- Evaluating `S.leeForm` along `Λ♯ α` vanishes because `Λ♯(θ) = 0`. -/
theorem ThetaATP.evalVectorField_leeForm_oneFormField (S : ThetaATP I M)
    (α : SmoothForm I M ℝ 1) :
    SmoothForm.evalVectorField S.leeForm (S.isBivector.oneFormField α) = 0 := by
  ext x
  rw [SmoothForm.evalVectorField_apply, ← S.isBivector.oneFormPairing_apply,
    S.isBivector.oneFormPairing_skew α S.leeForm, ContMDiffMap.coe_neg, Pi.neg_apply,
    S.isBivector.oneFormPairing_apply, S.sharp_leeForm, ContMDiffSection.coe_zero, Pi.zero_apply,
    map_zero, neg_zero, ContMDiffMap.coe_zero, Pi.zero_apply]

/-- Graph realization of `ThetaATP.twistedKoszulBracket` inside `(TM ⊕ T^*M, ∘_{θ, H})`:
`(Λ♯ α, α) ∘_{θ, H} (Λ♯ β, β) = (Λ♯ [α, β]_{H, θ}, [α, β]_{H, θ})`. -/
theorem ThetaATP.twistedThetaDorfmanBracket_bivectorGraph (S : ThetaATP I M)
    (α β : SmoothForm I M ℝ 1) :
    twistedThetaDorfmanBracket S.leeForm S.flux
      (S.isBivector.oneFormField α, α) (S.isBivector.oneFormField β, β) =
      (S.isBivector.oneFormField (S.twistedKoszulBracket α β), S.twistedKoszulBracket α β) := by
  have hmem := S.isThetaDiracSubbundle_bivectorGraph.closed_under_bracket
    ((mem_bivectorGraph_iff S.isBivector (S.isBivector.oneFormField α, α)).mpr rfl)
    ((mem_bivectorGraph_iff S.isBivector (S.isBivector.oneFormField β, β)).mpr rfl)
  rw [mem_bivectorGraph_iff] at hmem
  have hsnd : (twistedThetaDorfmanBracket S.leeForm S.flux
      (S.isBivector.oneFormField α, α) (S.isBivector.oneFormField β, β)).2 =
      S.twistedKoszulBracket α β := by
    rw [twistedThetaDorfmanBracket_bivectorGraph_snd, S.evalVectorField_leeForm_oneFormField α,
      S.evalVectorField_leeForm_oneFormField β, zero_smul, zero_smul, sub_zero, add_zero,
      S.twistedKoszulBracket_apply]
  exact Prod.ext (hmem.trans (congrArg S.isBivector.oneFormField hsnd)) hsnd

/-- Anchor homomorphism `Λ♯ [α, β]_{H, θ} = [Λ♯ α, Λ♯ β]`. -/
theorem ThetaATP.oneFormField_twistedKoszulBracket (S : ThetaATP I M)
    (α β : SmoothForm I M ℝ 1) :
    S.isBivector.oneFormField (S.twistedKoszulBracket α β) =
      (LieAlgebroid.tangent I M).bracket (S.isBivector.oneFormField α)
        (S.isBivector.oneFormField β) := by
  have h := congrArg Prod.fst (S.twistedThetaDorfmanBracket_bivectorGraph α β)
  rw [twistedThetaDorfmanBracket_fst] at h
  exact h.symm

/-- Alternating property `[α, α]_{H, θ} = 0`. -/
theorem ThetaATP.twistedKoszulBracket_self (S : ThetaATP I M)
    (α : SmoothForm I M ℝ 1) :
    S.twistedKoszulBracket α α = 0 := by
  rw [S.twistedKoszulBracket_apply, S.isBivector.oneFormKoszulBracket_self,
    S.flux.interior_self, S.isBivector.oneFormPairing_self, zero_smul, add_zero, add_zero]

/-- Skew-symmetry `[α, β]_{H, θ} = -[β, α]_{H, θ}`. -/
theorem ThetaATP.twistedKoszulBracket_skew (S : ThetaATP I M)
    (α β : SmoothForm I M ℝ 1) :
    S.twistedKoszulBracket α β = -S.twistedKoszulBracket β α := by
  rw [S.twistedKoszulBracket_apply, S.twistedKoszulBracket_apply,
    S.isBivector.oneFormKoszulBracket_skew α β,
    S.flux.interior_swap (S.isBivector.oneFormField α) (S.isBivector.oneFormField β),
    S.isBivector.oneFormPairing_skew α β, neg_smul]
  abel

/-- Right `C^∞(M)`-Leibniz rule `[α, f • β]_{H, θ} = f • [α, β]_{H, θ} + (Λ♯(α) f) • β`. -/
theorem ThetaATP.twistedKoszulBracket_smul_right (S : ThetaATP I M)
    (α β : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) :
    S.twistedKoszulBracket α (f • β) =
      f • S.twistedKoszulBracket α β +
        (vectorFieldDerivation (S.isBivector.oneFormField α) f) • β := by
  have h1 := S.twistedThetaDorfmanBracket_bivectorGraph α (f • β)
  rw [S.isBivector.oneFormField.map_smul] at h1
  have hsmul : (f • S.isBivector.oneFormField β, f • β) =
      f • ((S.isBivector.oneFormField β, β) : GeneralizedTangentSection I M) := rfl
  rw [hsmul, twistedThetaDorfmanBracket_smul_right,
    S.twistedThetaDorfmanBracket_bivectorGraph α β] at h1
  simpa [courantAnchor_apply] using (congrArg Prod.snd h1).symm

/-- Jacobi identity `[α, [β, γ]_{H, θ}]_{H, θ} = [[α, β]_{H, θ}, γ]_{H, θ} +
[β, [α, γ]_{H, θ}]_{H, θ}` derived directly from the Courant Loday–Jacobi identity on `L_Λ`. -/
theorem ThetaATP.twistedKoszulBracket_jacobi (S : ThetaATP I M)
    (α β γ : SmoothForm I M ℝ 1) :
    S.twistedKoszulBracket α (S.twistedKoszulBracket β γ) =
      S.twistedKoszulBracket (S.twistedKoszulBracket α β) γ +
        S.twistedKoszulBracket β (S.twistedKoszulBracket α γ) := by
  have hC := (isThetaCourantStructure_twistedThetaDorfmanBracket_iff S.isClosed_leeForm S.flux).mpr
    S.lichnerowicz_flux
  have hj := hC.leibniz_jacobi (S.isBivector.oneFormField α, α)
    (S.isBivector.oneFormField β, β) (S.isBivector.oneFormField γ, γ)
  rw [S.twistedThetaDorfmanBracket_bivectorGraph β γ,
    S.twistedThetaDorfmanBracket_bivectorGraph α (S.twistedKoszulBracket β γ),
    S.twistedThetaDorfmanBracket_bivectorGraph α β,
    S.twistedThetaDorfmanBracket_bivectorGraph (S.twistedKoszulBracket α β) γ,
    S.twistedThetaDorfmanBracket_bivectorGraph α γ,
    S.twistedThetaDorfmanBracket_bivectorGraph β (S.twistedKoszulBracket α γ)] at hj
  exact congrArg Prod.snd hj

private def cotangentBracket (S : ThetaATP I M) :
    Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯ →ₗ[ℝ]
        Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯ where
  toFun a :=
    { toFun := fun b ↦ SmoothForm.degreeOneEquiv
        (S.twistedKoszulBracket (SmoothForm.degreeOneEquiv.symm a)
          (SmoothForm.degreeOneEquiv.symm b))
      map_add' := fun b₁ b₂ ↦ by simp only [map_add]
      map_smul' := fun c b ↦ by
        rw [LinearMapClass.map_smul_of_tower SmoothForm.degreeOneEquiv.symm c, map_smul,
          LinearMapClass.map_smul_of_tower SmoothForm.degreeOneEquiv c, RingHom.id_apply] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
  map_smul' c _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [LinearMapClass.map_smul_of_tower SmoothForm.degreeOneEquiv.symm c,
      LinearMap.map_smul, LinearMap.smul_apply,
      LinearMapClass.map_smul_of_tower SmoothForm.degreeOneEquiv c]

private lemma cotangentBracket_apply (S : ThetaATP I M)
    (a b : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    cotangentBracket S a b = SmoothForm.degreeOneEquiv
      (S.twistedKoszulBracket (SmoothForm.degreeOneEquiv.symm a)
        (SmoothForm.degreeOneEquiv.symm b)) := rfl

/-- The **`(H, θ)`-twisted cotangent Lie algebroid** `𝒜(Λ, H, θ) = (T^*M, [·, ·]_{H, θ}, Λ♯)`
associated to a `θ`-atP structure `S` (`Dyn_Twister_Theta.tex`, §2.3, lines 558–562). -/
def ThetaATP.cotangentLieAlgebroid (S : ThetaATP I M) :
    LieAlgebroid I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) where
  anchor := S.isBivector.sharpSection
  bracket := cotangentBracket S
  bracket_self a := by
    rw [cotangentBracket_apply, S.twistedKoszulBracket_self, map_zero]
  bracket_bracket a b c := by
    rw [cotangentBracket_apply, cotangentBracket_apply, cotangentBracket_apply,
      cotangentBracket_apply, cotangentBracket_apply, cotangentBracket_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      S.twistedKoszulBracket_jacobi, map_add]
  bracket_smul_apply a b f x := by
    have hsmul : SmoothForm.degreeOneEquiv.symm (f • b) =
        f • SmoothForm.degreeOneEquiv.symm b := by
      apply SmoothForm.degreeOneEquiv.injective
      rw [LinearEquiv.apply_symm_apply, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
        LinearEquiv.apply_symm_apply]
    rw [cotangentBracket_apply, hsmul, S.twistedKoszulBracket_smul_right, map_add,
      SmoothForm.degreeOneEquiv_smul_contMDiffMap, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
      LinearEquiv.apply_symm_apply, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply, S.isBivector.oneFormField_apply,
      LinearEquiv.apply_symm_apply, S.isBivector.sharpSection_apply]
    rfl

/-- Anchor of `S.cotangentLieAlgebroid` equals `S.isBivector.sharpSection`. -/
@[simp] theorem ThetaATP.cotangentLieAlgebroid_anchor (S : ThetaATP I M) :
    S.cotangentLieAlgebroid.anchor = S.isBivector.sharpSection := by rfl

/-- `SmoothForm.degreeOneEquiv` intertwines `S.twistedKoszulBracket` with the section bracket of
`S.cotangentLieAlgebroid`. -/
@[simp] theorem ThetaATP.cotangentLieAlgebroid_bracket_degreeOneEquiv (S : ThetaATP I M)
    (α β : SmoothForm I M ℝ 1) :
    S.cotangentLieAlgebroid.bracket (SmoothForm.degreeOneEquiv α) (SmoothForm.degreeOneEquiv β) =
      SmoothForm.degreeOneEquiv (S.twistedKoszulBracket α β) := by
  change cotangentBracket S (SmoothForm.degreeOneEquiv α) (SmoothForm.degreeOneEquiv β) = _
  rw [cotangentBracket_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- `C^∞(M)`-linear equivalence `Ω¹(M) ≃ₗ[C^∞(M)] S.cotangentLieAlgebroid.Sections`. -/
def ThetaATP.oneFormSectionsEquiv (S : ThetaATP I M) :
    SmoothForm I M ℝ 1 ≃ₗ[C^∞⟮I, M; ℝ⟯] S.cotangentLieAlgebroid.Sections where
  toFun α := S.cotangentLieAlgebroid.sectionsEquiv.symm (SmoothForm.degreeOneEquiv α)
  invFun s := SmoothForm.degreeOneEquiv.symm (S.cotangentLieAlgebroid.sectionsEquiv s)
  map_add' α β := by simp only [map_add]
  map_smul' f α := by
    simp only [SmoothForm.degreeOneEquiv_smul_contMDiffMap, RingHom.id_apply, map_smul]
  left_inv α := by simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  right_inv s := by simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

/-- Pointwise evaluation under `S.oneFormSectionsEquiv`. -/
@[simp] theorem ThetaATP.sectionsEquiv_oneFormSectionsEquiv (S : ThetaATP I M)
    (α : SmoothForm I M ℝ 1) :
    S.cotangentLieAlgebroid.sectionsEquiv (S.oneFormSectionsEquiv α) =
      SmoothForm.degreeOneEquiv α := by
  simp only [ThetaATP.oneFormSectionsEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply]

/-- Lie bracket on `S.cotangentLieAlgebroid.Sections` corresponds to `S.twistedKoszulBracket`. -/
theorem ThetaATP.oneFormSectionsEquiv_twistedKoszulBracket (S : ThetaATP I M)
    (α β : SmoothForm I M ℝ 1) :
    S.oneFormSectionsEquiv (S.twistedKoszulBracket α β) =
      ⁅S.oneFormSectionsEquiv α, S.oneFormSectionsEquiv β⁆ := by
  apply S.cotangentLieAlgebroid.sectionsEquiv.injective
  simp only [ThetaATP.sectionsEquiv_oneFormSectionsEquiv, LieAlgebroid.sectionsEquiv_lie,
    S.cotangentLieAlgebroid_bracket_degreeOneEquiv]

/-- Lie–Rinehart derivation action of `S.oneFormSectionsEquiv α` on `f : C^∞(M)` equals
`vectorFieldDerivation (S.isBivector.oneFormField α) f`. -/
@[simp] theorem ThetaATP.lie_oneFormSectionsEquiv (S : ThetaATP I M)
    (α : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) :
    ⁅S.oneFormSectionsEquiv α, f⁆ = vectorFieldDerivation (S.isBivector.oneFormField α) f := by
  ext x
  rw [LieAlgebroid.Sections.lie_apply, ThetaATP.sectionsEquiv_oneFormSectionsEquiv,
    ContMDiffSection.vectorFieldDerivation_apply_apply]
  have hanch : S.cotangentLieAlgebroid.anchor x ((SmoothForm.degreeOneEquiv α) x) =
      S.isBivector.oneFormField α x := by
    change S.isBivector.sharpSection x (SmoothForm.degreeOneEquiv α x) = _
    rw [S.isBivector.sharpSection_apply, ← S.isBivector.oneFormField_apply]
  rw [show S.cotangentLieAlgebroid.anchor x ((SmoothForm.degreeOneEquiv α) x) =
    S.isBivector.oneFormField α x from hanch]

/-- The **Chevalley–Eilenberg cochain complex** `(𝔛^*(M), ∂_{H, θ})` of `𝒜(Λ, H, θ)`
(`Dyn_Twister_Theta.tex`, §2.3, equation `\eqref{eq:opcobord}`, lines 565–578), realized on
`AlternatingMap` cochains `(S.cotangentLieAlgebroid.Sections) [⋀^Fin n]→ₗ[C^∞(M)] C^∞(M)`. -/
abbrev ThetaATP.cochainComplex (S : ThetaATP I M) : CochainComplex (ModuleCat.{_} ℝ) ℕ :=
  LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ S.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯

/-- The **`θ`-almost twisted Poisson cohomology** `H^n_{θ\text{-atP}}(M, Λ, H, θ)` in degree `n`
(`Dyn_Twister_Theta.tex`, §2.3, lines 579–580). -/
abbrev ThetaATP.cohomology (S : ThetaATP I M) (n : ℕ) : ModuleCat.{_} ℝ :=
  LieRinehartAlgebra.cohomology ℝ C^∞⟮I, M; ℝ⟯ S.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯ n

/-- `C^∞(M)`-linear equivalence identifying alternating `n`-forms on `Ω¹(M)` with degree-`n`
Chevalley–Eilenberg cochains of `S.cotangentLieAlgebroid`. -/
def ThetaATP.multivectorCochainEquiv (S : ThetaATP I M) (n : ℕ) :
    ((SmoothForm I M ℝ 1) [⋀^Fin n]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) ≃ₗ[C^∞⟮I, M; ℝ⟯]
      ((S.cotangentLieAlgebroid.Sections) [⋀^Fin n]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) where
  toFun P := P.compLinearMap S.oneFormSectionsEquiv.symm.toLinearMap
  invFun Q := Q.compLinearMap S.oneFormSectionsEquiv.toLinearMap
  map_add' _ _ := AlternatingMap.add_compLinearMap _ _ _
  map_smul' _ _ := rfl
  left_inv P := AlternatingMap.ext fun v ↦ by
    change P (fun i ↦ S.oneFormSectionsEquiv.symm (S.oneFormSectionsEquiv (v i))) = P v
    simp only [LinearEquiv.symm_apply_apply]
  right_inv Q := AlternatingMap.ext fun w ↦ by
    change Q (fun i ↦ S.oneFormSectionsEquiv (S.oneFormSectionsEquiv.symm (w i))) = Q w
    simp only [LinearEquiv.apply_symm_apply]

/-- Evaluation formula for `ThetaATP.multivectorCochainEquiv`. -/
@[simp] theorem ThetaATP.multivectorCochainEquiv_apply (S : ThetaATP I M) (n : ℕ)
    (P : (SmoothForm I M ℝ 1) [⋀^Fin n]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (w : Fin n → S.cotangentLieAlgebroid.Sections) :
    S.multivectorCochainEquiv n P w = P (S.oneFormSectionsEquiv.symm ∘ w) := by rfl

/-- Bundled sharp cochain map `Λ♯ : Ω^n(M) →ₗ[C^∞(M)] C^n(𝒜(Λ, H, θ))`. -/
def ThetaATP.sharpCochain (S : ThetaATP I M) (n : ℕ) :
    SmoothForm I M ℝ n →ₗ[C^∞⟮I, M; ℝ⟯]
      ((S.cotangentLieAlgebroid.Sections) [⋀^Fin n]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) :=
  (S.multivectorCochainEquiv n).toLinearMap.comp (S.isBivector.sharpForm n)

/-- Pointwise evaluation of `S.sharpCochain n ψ`. -/
@[simp] theorem ThetaATP.sharpCochain_apply (S : ThetaATP I M) (n : ℕ)
    (ψ : SmoothForm I M ℝ n) (w : Fin n → S.cotangentLieAlgebroid.Sections) (x : M) :
    S.sharpCochain n ψ w x =
      (-1 : ℝ) ^ n *
        ψ.1 x (fun i ↦ S.isBivector.oneFormField (S.oneFormSectionsEquiv.symm (w i)) x) := by
  rw [ThetaATP.sharpCochain, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ThetaATP.multivectorCochainEquiv_apply, S.isBivector.sharpForm_apply]
  rfl

/-- **Cochain anticommutation `∂_{H, θ} ∘ Λ♯ = -Λ♯ ∘ d`**
(`Dyn_Twister_Theta.tex`, §2.3, line 581). -/
theorem ThetaATP.deRhamDeriv_sharpCochain_eq_neg (S : ThetaATP I M) (n : ℕ)
    (ψ : SmoothForm I M ℝ n) :
    LieRinehartAlgebra.deRhamDeriv ℝ C^∞⟮I, M; ℝ⟯ S.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯ n
        (S.sharpCochain n ψ) =
      -S.sharpCochain (n + 1) (mextDerivₗ I n ψ) := by
  cases n with
  | zero =>
    refine AlternatingMap.ext fun w ↦ ContMDiffMap.ext fun x ↦ ?_
    have hw0 : w = ![w 0] := funext fun i ↦ by fin_cases i; rfl
    let α := S.oneFormSectionsEquiv.symm (w 0)
    have hwα : w 0 = S.oneFormSectionsEquiv α := (S.oneFormSectionsEquiv.apply_symm_apply _).symm
    rw [LieRinehartAlgebra.deRhamDeriv_zero_apply, hw0, hwα]
    have hconst_fn : (fun y ↦ ψ.1 y 0) = ⇑(S.sharpCochain 0 ψ ![]) := funext fun y ↦ by
      have h0 : (fun i : Fin 0 ↦
          S.isBivector.oneFormField (S.oneFormSectionsEquiv.symm (![] i)) y) = 0 :=
        Subsingleton.elim _ 0
      rw [S.sharpCochain_apply, pow_zero, one_mul, h0]
    let ψ₀ : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun y ↦ ψ.1 y 0, by rw [hconst_fn]; exact (S.sharpCochain 0 ψ ![]).contMDiff⟩
    have hconst : S.sharpCochain 0 ψ ![] = ψ₀ :=
      ContMDiffMap.ext fun y ↦ (congrFun hconst_fn y).symm
    rw [hconst, Matrix.cons_val_zero, S.lie_oneFormSectionsEquiv,
      ContMDiffSection.vectorFieldDerivation_apply_apply]
    have hd := mextDeriv_ofFunction_apply (I := I)
      (fun y ↦ ψ.1 y 0) x (S.isBivector.oneFormField α x)
    rw [← RoughForm.eq_ofFunction (ψ.1 : RoughForm I M ℝ 0),
      ← mvfderiv_apply_eq_mfderiv_apply] at hd
    have hmvf : mvfderiv I (⇑ψ₀) x (S.isBivector.oneFormField α x) =
        mvfderiv I (fun y ↦ ψ.1 y 0) x (S.isBivector.oneFormField α x) :=
      congrArg (fun g : M → ℝ ↦ mvfderiv I g x (S.isBivector.oneFormField α x))
        (funext fun _ ↦ rfl)
    rw [neg_apply, ContMDiffMap.coe_neg, Pi.neg_apply, S.sharpCochain_apply]
    have hfun : (fun i : Fin 1 ↦ S.isBivector.oneFormField
        (S.oneFormSectionsEquiv.symm (![S.oneFormSectionsEquiv α] i)) x) =
        ![S.isBivector.oneFormField α x] := by
      ext i; fin_cases i; simp
    rw [hfun, mextDerivₗ_apply, hd, hmvf, pow_one]
    ring
  | succ m =>
    refine AlternatingMap.ext fun w ↦ ContMDiffMap.ext fun x ↦ ?_
    let α : Fin (m + 2) → SmoothForm I M ℝ 1 := fun i ↦ S.oneFormSectionsEquiv.symm (w i)
    let V : Fin (m + 2) → (y : M) → TangentSpace I y :=
      fun i y ↦ S.isBivector.oneFormField (α i) y
    have hw : ∀ i, w i = S.oneFormSectionsEquiv (α i) :=
      fun i ↦ (S.oneFormSectionsEquiv.apply_symm_apply _).symm
    have hV_diff : ∀ i, MDifferentiableAt I I.tangent
        (fun y ↦ (V i y : TangentBundle I M)) x :=
      fun i ↦ (S.isBivector.oneFormField (α i)).contMDiff.mdifferentiableAt (by simp)
    have hd := ψ.mextDeriv_apply_vectorField (x := x) hV_diff
    rw [LieRinehartAlgebra.deRhamDeriv_succ_apply, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.coe_sum, ContMDiffMap.coe_sum, Finset.sum_apply, Finset.sum_apply,
      neg_apply, ContMDiffMap.coe_neg, Pi.neg_apply, S.sharpCochain_apply]
    have hV_eq : (fun i ↦ S.isBivector.oneFormField (S.oneFormSectionsEquiv.symm (w i)) x) =
        (V · x) := rfl
    rw [hV_eq, mextDerivₗ_apply, hd]
    have hterm1 : ∑ i : Fin (m + 2),
        ((-1 : ℤ) ^ (i : ℕ) • ⁅w i, S.sharpCochain (m + 1) ψ (i.removeNth w)⁆) x =
        (-1 : ℝ) ^ (m + 1) * ∑ i : Fin (m + 2),
          ((-1 : ℤ) ^ i.val • mvfderiv I (fun y ↦ ψ.1 y (i.removeNth (V · y))) x (V i x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrem (y : M) : S.sharpCochain (m + 1) ψ (i.removeNth w) y =
          (-1 : ℝ) ^ (m + 1) * ψ.1 y (i.removeNth (V · y)) := by
        rw [S.sharpCochain_apply]; rfl
      have hrem_fn : (fun y ↦ S.sharpCochain (m + 1) ψ (i.removeNth w) y) =
          fun y ↦ (-1 : ℝ) ^ (m + 1) * ψ.1 y (i.removeNth (V · y)) := funext hrem
      rw [← Int.cast_smul_eq_zsmul ℝ, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        hw i, S.lie_oneFormSectionsEquiv, ContMDiffSection.vectorFieldDerivation_apply_apply]
      change (↑((-1 : ℤ) ^ (i : ℕ)) : ℝ) *
        mvfderiv I (fun y ↦ S.sharpCochain (m + 1) ψ (i.removeNth w) y) x (V i x) = _
      rw [hrem_fn]
      have hconst_mul : mvfderiv I (fun y ↦ (-1 : ℝ) ^ (m + 1) * ψ.1 y (i.removeNth (V · y))) x
          (V i x) = (-1 : ℝ) ^ (m + 1) *
            mvfderiv I (fun y ↦ ψ.1 y (i.removeNth (V · y))) x (V i x) := by
        have hg : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ ψ.1 y (i.removeNth (V · y))) x := by
          have hs := (S.sharpCochain (m + 1) ψ (i.removeNth w)).contMDiff.mdifferentiableAt
            (x := x) (by simp)
          have heq : (fun y ↦ ψ.1 y (i.removeNth (V · y))) =
              fun y ↦ (-1 : ℝ) ^ (m + 1) * S.sharpCochain (m + 1) ψ (i.removeNth w) y := by
            funext y
            rw [hrem y, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
          rw [heq]; exact (mdifferentiableAt_const (c := (-1 : ℝ) ^ (m + 1))).mul hs
        simpa only [smul_apply, smul_eq_mul] using congrArg (· (V i x))
          (mvfderiv_const_smul hg ((-1 : ℝ) ^ (m + 1)))
      rw [hconst_mul, zsmul_eq_mul]; ring
    have hterm2 : ∑ i : Fin (m + 1),
        (∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) • S.sharpCochain (m + 1) ψ
          (Matrix.vecCons ⁅w i.castSucc, w j.succ⁆
            (j.removeNth (i.castSucc.removeNth w)))) x =
        -((-1 : ℝ) ^ (m + 1) * ∑ i : Fin (m + 1), ∑ j ≥ i,
          ((-1 : ℤ) ^ (i + j : ℕ) • ψ.1 x
            (Matrix.vecCons (mlieBracket I (V i.castSucc) (V j.succ) x)
              (j.removeNth (i.castSucc.removeNth (V · x)))))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContMDiffMap.coe_sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        S.sharpCochain_apply, hw i.castSucc, hw j.succ,
        ← S.oneFormSectionsEquiv_twistedKoszulBracket]
      have hvec : (fun l : Fin (m + 1) ↦ S.isBivector.oneFormField (S.oneFormSectionsEquiv.symm
          (Matrix.vecCons
            (S.oneFormSectionsEquiv (S.twistedKoszulBracket (α i.castSucc) (α j.succ)))
            (j.removeNth (i.castSucc.removeNth w)) l)) x) =
          Matrix.vecCons (mlieBracket I (V i.castSucc) (V j.succ) x)
            (j.removeNth (i.castSucc.removeNth (V · x))) := by
        ext l; cases l using Fin.cases with
        | zero =>
          simp only [Matrix.cons_val_zero, LinearEquiv.symm_apply_apply,
            S.oneFormField_twistedKoszulBracket, LieAlgebroid.tangent_bracket_apply, V]
        | succ l =>
          simp only [Matrix.cons_val_succ]; rfl
      rw [hvec, zsmul_eq_mul, pow_succ (-1 : ℤ) (i + j : ℕ), Int.cast_mul, Int.cast_neg,
        Int.cast_one]
      ring
    have hpow : (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) := by rw [pow_succ]; ring
    rw [hterm1, hterm2, hpow]
    ring

/-- Alternating-sign cochain map `(-1)^n Λ♯ : deRhamComplex I M ⟶ S.cochainComplex` realizing the
cohomology morphism induced by `∂_{H, θ} ∘ Λ♯ = -Λ♯ ∘ d`. -/
def ThetaATP.sharpChainMap (S : ThetaATP I M) : deRhamComplex I M ⟶ S.cochainComplex :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom ((((-1 : ℝ) ^ n) • (S.sharpCochain n).restrictScalars ℝ).comp
      (deRhamComplexXIso I (M := M) n).hom.hom))
    fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      have hd := congrArg ModuleCat.Hom.hom
        (LieRinehartAlgebra.cochainComplex_d_succ ℝ C^∞⟮I, M; ℝ⟯
          S.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯ n)
      refine (DFunLike.congr_fun hd _).trans ?_
      change LieRinehartAlgebra.deRhamDeriv ℝ C^∞⟮I, M; ℝ⟯ S.cotangentLieAlgebroid.Sections
          C^∞⟮I, M; ℝ⟯ n
          ((-1 : ℝ) ^ n • S.sharpCochain n ((deRhamComplexXIso I (M := M) n).hom x)) =
        (-1 : ℝ) ^ (n + 1) • S.sharpCochain (n + 1)
          ((deRhamComplexXIso I (M := M) (n + 1)).hom ((deRhamComplex I M).d n (n + 1) x))
      rw [deRhamComplex_d_apply, Iso.inv_hom_id_apply, LinearMap.map_smul_of_tower,
        S.deRhamDeriv_sharpCochain_eq_neg, smul_neg, pow_succ (-1 : ℝ) n, mul_neg, mul_one,
        neg_smul]

/-- Induced cohomology morphism `Λ♯ : H^n_dR(M, ℝ) →ₗ[ℝ] H^n_{θ\text{-atP}}(M, Λ, H, θ)`
(`Dyn_Twister_Theta.tex`, §2.3, lines 582–583) on `TauCeti.deRhamCohomology I M n`. -/
def ThetaATP.sharpCohomologyMap (S : ThetaATP I M) (n : ℕ) :
    deRhamCohomology I M n →ₗ[ℝ] S.cohomology n :=
  (HomologicalComplex.homologyMap S.sharpChainMap n).hom

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma contMDiffOn_trivializationAt_clmAt_vec
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x₀ : M) :
    ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun y ↦ (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y (X y))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  let e := trivializationAt E (TangentSpace I) x₀
  intro y hy
  have hsec : ContMDiffWithinAt I 𝓘(ℝ, E) ∞ (fun z ↦ (e ⟨z, X z⟩).2) e.baseSet y :=
    ((e.contMDiffAt_section_iff hy).mp (X.contMDiff y)).contMDiffWithinAt
  refine hsec.congr_of_eventuallyEq ?_ (e.continuousLinearMapAt_apply_of_mem ℝ hy (X y))
  filter_upwards [nhdsWithin_le_nhds (e.open_baseSet.mem_nhds hy)] with z hz
  exact e.continuousLinearMapAt_apply_of_mem ℝ hz (X z)

private def liftCotangentSectionAt (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm
    (ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ∞ x ξ).choose

omit [BoundarylessManifold I M] in
private lemma degreeOneEquiv_liftCotangentSectionAt (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    SmoothForm.degreeOneEquiv (liftCotangentSectionAt (I := I) x ξ) x = ξ := by
  dsimp only [liftCotangentSectionAt]
  rw [LinearEquiv.apply_symm_apply]
  have hs := (ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ∞ x ξ).choose_spec
  rwa [ContMDiffSection.evalLinearMap_apply] at hs

/-- On a constant-rank bivector `Λ`, vanishing of `ker(Λ♯ : Ω¹(M) → 𝔛¹(M))` implies pointwise
bijectivity of every fiber map `Λ♯_x : T^*_x M → T_x M`. -/
theorem ThetaATP.forall_sharpAt_bijective_of_ker_eq_bot (S : ThetaATP I M)
    (hnondeg : LinearMap.ker S.isBivector.oneFormField = ⊥) (x : M) :
    Function.Bijective (S.isBivector.sharpAt x) := by
  obtain ⟨r, hr⟩ := S.hasConstantRank
  have htan : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace x
  have hdual : Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = Module.finrank ℝ E := by
    let : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
    have heq := (LinearMap.toContinuousLinearMap :
      Module.Dual ℝ (TangentSpace I x) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)).finrank_eq
    rw [← heq, Subspace.dual_finrank_eq, htan]
  have hr_le : r ≤ Module.finrank ℝ E := by
    rw [← hr x, ← htan]
    exact Submodule.finrank_le (S.isBivector.characteristicDist x)
  have hr_eq : r = Module.finrank ℝ E := by
    by_contra hr_ne
    have hr_lt : r < Module.finrank ℝ E := lt_of_le_of_ne hr_le hr_ne
    have hker_ne : LinearMap.ker (S.isBivector.sharpAt x).toLinearMap ≠ ⊥ := by
      intro hbot
      have hchar_eq : S.isBivector.characteristicDist x =
          LinearMap.range (S.isBivector.sharpAt x).toLinearMap := by
        ext v; simp [S.isBivector.mem_characteristicDist_iff]
      have hsum := LinearMap.finrank_range_add_finrank_ker (S.isBivector.sharpAt x).toLinearMap
      rw [← hchar_eq, hr x, hbot, finrank_bot, add_zero, hdual] at hsum
      omega
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hξ₀_sharp : S.isBivector.sharpAt x ξ₀ = 0 := hξ₀_mem
    let ζ : SmoothForm I M ℝ 1 := liftCotangentSectionAt x ξ₀
    have hζx : SmoothForm.degreeOneEquiv ζ x = ξ₀ := degreeOneEquiv_liftCotangentSectionAt x ξ₀
    let bD : Module.Basis (Fin r) ℝ (S.isBivector.characteristicDist x) :=
      Module.finBasisOfFinrankEq ℝ (S.isBivector.characteristicDist x) (hr x)
    have hη_ex : ∀ i : Fin r, ∃ η : SmoothForm I M ℝ 1,
        S.isBivector.oneFormField η x = (bD i : TangentSpace I x) := by
      intro i
      obtain ⟨ξ, hξ⟩ := (S.isBivector.mem_characteristicDist_iff).mp (bD i).2
      refine ⟨liftCotangentSectionAt x ξ, ?_⟩
      rw [S.isBivector.oneFormField_apply, degreeOneEquiv_liftCotangentSectionAt, hξ]
    choose η hη using hη_ex
    let e := trivializationAt E (TangentSpace I) x
    let A (y : M) : (Fin r → ℝ) →L[ℝ] TangentSpace I y :=
      ∑ i : Fin r, ContinuousLinearMap.smulRight (ContinuousLinearMap.proj i)
        (S.isBivector.oneFormField (η i) y)
    let A_triv (y : M) : (Fin r → ℝ) →L[ℝ] E := e.continuousLinearMapAt ℝ y ∘L A y
    have hA_triv : ContMDiffOn I 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] E) ∞ A_triv e.baseSet := by
      intro y hy
      rw [TauCeti.contMDiffWithinAt_clm_apply]
      intro v
      have hsum : (fun z ↦ A_triv z v) = fun z ↦
          ∑ i : Fin r, v i • e.continuousLinearMapAt ℝ z (S.isBivector.oneFormField (η i) z) := by
        funext z
        simp only [A_triv, A, ContinuousLinearMap.comp_apply, FunLike.coe_sum,
          Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
          map_sum, map_smul]
      rw [hsum]
      exact ContMDiffWithinAt.sum fun i _ ↦
        (contMDiffWithinAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (c := v i)).smul
          (contMDiffOn_trivializationAt_clmAt_vec (S.isBivector.oneFormField (η i)) x y hy)
    have hA_inj : Function.Injective (A x) := by
      intro v₁ v₂ hv
      have hlin : (∑ i : Fin r, (v₁ i - v₂ i) • (bD i : TangentSpace I x)) = 0 := by
        have hv' : A x v₁ - A x v₂ = 0 := sub_eq_zero.mpr hv
        simp only [A, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, hη] at hv'
        simpa only [← Finset.sum_sub_distrib, sub_smul] using hv'
      have hsum_zero : (∑ j : Fin r, (v₁ j - v₂ j) • bD j) = 0 := by
        apply Subtype.ext
        simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hlin
      ext i
      have hi := congrFun (bD.equivFun.congr_arg hsum_zero) i
      rw [map_sum, map_zero, Finset.sum_apply, Pi.zero_apply] at hi
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, bD.equivFun_self, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
      exact sub_eq_zero.mp hi
    have hAtriv_inj : Function.Injective (A_triv x) := by
      intro v₁ v₂ hv
      apply hA_inj
      have hx_e : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
      simpa only [A_triv, ContinuousLinearMap.comp_apply,
        e.symmL_continuousLinearMapAt hx_e] using congrArg (e.symmL ℝ x) hv
    obtain ⟨P, hP⟩ := (A_triv x).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hAtriv_inj)
    let Pclm : E →L[ℝ] (Fin r → ℝ) := P.toContinuousLinearMap
    let Q (y : M) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := Pclm ∘L A_triv y
    have hQ_smooth : ContMDiffOn I 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) ∞ Q e.baseSet :=
      contMDiffOn_const.clm_comp hA_triv
    have hQx : Q x = 1 := ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun hP v
    have hQunit : ∀ᶠ y in 𝓝 x, (Q y).IsInvertible := by
      have hi : (Q x).IsInvertible := by rw [hQx]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
      exact (hQ_smooth.continuousOn.continuousAt
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x))).tendsto.eventually
        hi.eventually_nhds
    obtain ⟨W₀, hWQ, hW₀_open, hxW₀⟩ := eventually_nhds_iff.mp hQunit
    obtain ⟨F, hF⟩ := exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x
    let bE := Module.finBasis ℝ E
    let φ (k : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (bE.coord k).toContinuousLinearMap
    let c (k : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun y ↦ φ k (F y), (φ k).contMDiff.comp F.contMDiff⟩
    obtain ⟨U_chart, hU_chart_mem, hU_chart_open, hxU_chart⟩ :=
      eventually_nhds_iff.mp hF.eventuallyEq_nhds
    let U := e.baseSet ∩ W₀ ∩ U_chart ∩ (chartAt H_mod x).source
    have hU_open : IsOpen U :=
      ((e.open_baseSet.inter hW₀_open).inter hU_chart_open).inter (chartAt H_mod x).open_source
    have hxU : x ∈ U :=
      ⟨⟨⟨mem_baseSet_trivializationAt _ _ x, hxW₀⟩, hxU_chart⟩, mem_chart_source H_mod x⟩
    have hU_nhds : U ∈ 𝓝 x := hU_open.mem_nhds hxU
    let L_triv (y : M) : E →L[ℝ] (Fin r → ℝ) := (Q y).inverse ∘L Pclm
    have hL_triv : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] (Fin r → ℝ)) ∞ L_triv U := by
      refine ContMDiffOn.clm_comp ?_ contMDiffOn_const
      intro y hy
      exact (hWQ y hy.1.1.2).contDiffAt_map_inverse.comp_contMDiffWithinAt
        ((hQ_smooth y hy.1.1.1).mono (Set.inter_subset_left.trans
          (Set.inter_subset_left.trans Set.inter_subset_left)))
    have hg_ex : ∀ (i : Fin r) (k : Fin (Module.finrank ℝ E)),
        ∃ G : C^∞⟮I, M; ℝ⟯, (G : M → ℝ) =ᶠ[𝓝 x] fun y ↦ L_triv y (bE k) i := by
      intro i k
      let piCLM : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
      have hloc : ContMDiffOn I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (fun y ↦ piCLM (L_triv y (bE k))) U :=
        fun y hy ↦ piCLM.contMDiff.contMDiffAt.comp_contMDiffWithinAt y
          ((hL_triv y hy).clm_apply
            (contMDiffWithinAt_const (I := I) (I' := 𝓘(ℝ, E)) (c := bE k)))
      exact ContMDiffOn.exists_contMDiffMap_eventuallyEq (n := (⊤ : ℕ∞)) hloc hU_nhds
    choose g hg_eq using hg_ex
    let α_loc (i : Fin r) : SmoothForm I M ℝ 1 :=
      ∑ k : Fin (Module.finrank ℝ E), g i k • mextDerivₗ I 0 (SmoothForm.ofFunction (c k))
    have hg_all : ∀ᶠ y in 𝓝 x, ∀ (i : Fin r) (k : Fin (Module.finrank ℝ E)),
        g i k y = L_triv y (bE k) i :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun k ↦ hg_eq i k
    obtain ⟨W_g, hWg_mem, hWg_open, hxWg⟩ := eventually_nhds_iff.mp hg_all
    let W := U ∩ W_g
    have hW_nhds : W ∈ 𝓝 x := (hU_open.inter hWg_open).mem_nhds ⟨hxU, hxWg⟩
    have hW_prop : ∀ y ∈ W, ∀ γ : SmoothForm I M ℝ 1,
        (S.isBivector.oneFormField γ y) =
          ∑ i : Fin r, (α_loc i).1 y ![S.isBivector.oneFormField γ y] •
            S.isBivector.oneFormField (η i) y ∧
        ∀ i j : Fin r, (α_loc i).1 y ![S.isBivector.oneFormField (η j) y] =
          if i = j then 1 else 0 := by
      intro y hy
      have hyU : y ∈ U := hy.1
      have hgy : ∀ (i : Fin r) (k : Fin (Module.finrank ℝ E)), g i k y = L_triv y (bE k) i :=
        hWg_mem y hy.2
      have hye : y ∈ e.baseSet := hyU.1.1.1
      have hyW₀ : y ∈ W₀ := hyU.1.1.2
      have hy_chart : y ∈ (chartAt H_mod x).source := hyU.2
      have hFy_nhds : Filter.EventuallyEq (𝓝 y) (F : M → E) (extChartAt I x) :=
        hU_chart_mem y hyU.1.2
      have hci (k : Fin (Module.finrank ℝ E)) (v : TangentSpace I y) :
          mvfderiv I (c k) y v = bE.repr (e.continuousLinearMapAt ℝ y v) k := by
        have hFd : MDiffAt F y := F.contMDiff.mdifferentiable (by simp) y
        have hci' : mvfderiv I (φ k ∘ F) y v = bE.coord k (mvfderiv I (extChartAt I x) y v) := by
          rw [← hFy_nhds.mvfderiv_eq, mvfderiv_comp y (φ k).mdifferentiableAt hFd,
            ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, (φ k).fderiv,
            ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
            mvfderiv_apply_eq_mfderiv_apply, ContinuousLinearEquiv.coe_coe,
            NormedSpace.fromTangentSpace_apply]
        have ht := e.continuousLinearMapAt_apply_of_mem (R := ℝ) (b := y) hye v
        have ht' := ht; rw [TangentBundle.continuousLinearMapAt_trivializationAt hy_chart] at ht'
        have htriv : e.continuousLinearMapAt ℝ y v = mvfderiv I (extChartAt I x) y v := by
          rw [mvfderiv_apply_eq_mfderiv_apply]; exact ht.trans ht'.symm
        rw [show (c k : M → ℝ) = φ k ∘ F from rfl, hci', ← htriv, bE.coord_apply]
      have hα_loc (i : Fin r) (v : TangentSpace I y) :
          (α_loc i).1 y ![v] = L_triv y (e.continuousLinearMapAt ℝ y v) i := by
        rw [← SmoothForm.degreeOneEquiv_apply_apply_vec]
        change SmoothForm.degreeOneEquiv
            (∑ k, g i k • mextDerivₗ I 0 (SmoothForm.ofFunction (c k))) y v = _
        rw [map_sum, ← ContMDiffSection.evalLinearMap_apply (𝕜 := ℝ) (I := I) (F := E →L[ℝ] ℝ)
          (n := ∞) (V := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y, map_sum]
        simp only [ContMDiffSection.evalLinearMap_apply, sum_apply]
        have hterm (k : Fin (Module.finrank ℝ E)) :
            SmoothForm.degreeOneEquiv (g i k • mextDerivₗ I 0 (SmoothForm.ofFunction (c k))) y v =
              L_triv y (bE k) i * bE.repr (e.continuousLinearMapAt ℝ y v) k := by
          rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
            SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, smul_apply, smul_eq_mul, hci, hgy]
        simp_rw [hterm]
        have hsum : ∑ k : Fin (Module.finrank ℝ E),
            L_triv y (bE k) i * bE.repr (e.continuousLinearMapAt ℝ y v) k =
            L_triv y (∑ k, bE.repr (e.continuousLinearMapAt ℝ y v) k • bE k) i := by
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [hsum, bE.sum_repr]
      have hQinv_left : ∀ w : Fin r → ℝ, L_triv y (A_triv y w) = w := fun w ↦ by
        obtain ⟨eqv, heqv⟩ := hWQ y hyW₀
        change (Q y).inverse (Q y w) = w
        rw [← heqv, ContinuousLinearMap.inverse_equiv]
        exact eqv.left_inv w
      have hrange : LinearMap.range (A y).toLinearMap = S.isBivector.characteristicDist y := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rintro _ ⟨v, rfl⟩
          have hAv : A y v = ∑ i, v i • S.isBivector.oneFormField (η i) y := by
            simp [A, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
          change A y v ∈ S.isBivector.characteristicDist y
          rw [hAv]
          refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
          rw [S.isBivector.mem_characteristicDist_iff]
          exact ⟨SmoothForm.degreeOneEquiv (η i) y, (S.isBivector.oneFormField_apply (η i) y).symm⟩
        · have hAy_inj : Function.Injective (A y) := fun v₁ v₂ hv ↦ by
            have hL_inj : L_triv y (A_triv y v₁) = L_triv y (A_triv y v₂) := by
              simp only [A_triv, ContinuousLinearMap.comp_apply, hv]
            rwa [hQinv_left, hQinv_left] at hL_inj
          rw [LinearMap.finrank_range_of_inj hAy_inj, Module.finrank_fin_fun, hr y]
      have hdual_pair (i j : Fin r) :
          (α_loc i).1 y ![S.isBivector.oneFormField (η j) y] = if i = j then 1 else 0 := by
        have hAj : S.isBivector.oneFormField (η j) y = A y (Pi.single j (1 : ℝ)) := by
          simp [A, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
            Pi.single_apply]
        rw [hα_loc, hAj]
        change L_triv y (A_triv y (Pi.single j (1 : ℝ))) i = _
        rw [hQinv_left, Pi.single_apply]
      refine fun γ ↦ ⟨?_, hdual_pair⟩
      have hmem : S.isBivector.oneFormField γ y ∈ LinearMap.range (A y).toLinearMap := by
        rw [hrange, S.isBivector.mem_characteristicDist_iff]
        exact ⟨SmoothForm.degreeOneEquiv γ y, (S.isBivector.oneFormField_apply γ y).symm⟩
      obtain ⟨c_vec, hc_vec⟩ := hmem
      have hc_eq (i : Fin r) : (α_loc i).1 y ![S.isBivector.oneFormField γ y] = c_vec i := by
        rw [hα_loc, ← hc_vec]
        exact congrFun (hQinv_left c_vec) i
      simp_rw [hc_eq]
      have hAc : A y c_vec = ∑ i, c_vec i • S.isBivector.oneFormField (η i) y := by
        simp [A, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
      exact hc_vec.symm.trans hAc
    let β : SmoothForm I M ℝ 1 :=
      ζ - ∑ i : Fin r, SmoothForm.evalVectorField ζ (S.isBivector.oneFormField (η i)) • α_loc i
    have hβ_sharp : ∀ y ∈ W, S.isBivector.oneFormField β y = 0 := by
      intro y hy
      have hβ_η (j : Fin r) :
          SmoothForm.degreeOneEquiv β y (S.isBivector.oneFormField (η j) y) = 0 := by
        have hsum_apply :
            (∑ i : Fin r,
              SmoothForm.evalVectorField ζ (S.isBivector.oneFormField (η i)) • α_loc i).1 y
                ![S.isBivector.oneFormField (η j) y] =
            ∑ i : Fin r, SmoothForm.evalVectorField ζ (S.isBivector.oneFormField (η i)) y *
              (α_loc i).1 y ![S.isBivector.oneFormField (η j) y] := by
          simp only [Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply,
            SmoothForm.smul_contMDiffMap_apply, smul_eq_mul]
        rw [SmoothForm.degreeOneEquiv_apply_apply_vec,
          show β.1 y ![S.isBivector.oneFormField (η j) y] =
            ζ.1 y ![S.isBivector.oneFormField (η j) y] -
            (∑ i : Fin r,
              SmoothForm.evalVectorField ζ (S.isBivector.oneFormField (η i)) • α_loc i).1 y
                ![S.isBivector.oneFormField (η j) y] from rfl,
          hsum_apply]
        have hp (i : Fin r) : (α_loc i).1 y ![S.isBivector.oneFormField (η j) y] =
            if i = j then 1 else 0 := (hW_prop y hy ζ).2 i j
        simp only [hp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec, sub_self]
      let bT := Module.finBasis ℝ (TangentSpace I y)
      apply bT.repr.injective
      ext k
      rw [map_zero, Finsupp.zero_apply]
      let ξk : TangentSpace I y →L[ℝ] ℝ := (bT.coord k).toContinuousLinearMap
      let γk : SmoothForm I M ℝ 1 := liftCotangentSectionAt y ξk
      have hγk : SmoothForm.degreeOneEquiv γk y = ξk := degreeOneEquiv_liftCotangentSectionAt y ξk
      have hsk := congrArg (· y) (S.isBivector.oneFormPairing_skew γk β)
      rw [S.isBivector.oneFormPairing_apply, ContMDiffMap.coe_neg, Pi.neg_apply,
        S.isBivector.oneFormPairing_apply, hγk] at hsk
      have hrecon := (hW_prop y hy γk).1
      have hzero : SmoothForm.degreeOneEquiv β y (S.isBivector.oneFormField γk y) = 0 := by
        rw [hrecon, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, hβ_η i, smul_zero]
      rw [hzero] at hsk
      exact neg_eq_zero.mp hsk.symm
    obtain ⟨b, hb_supp⟩ :=
      (SmoothBumpFunction.nhds_basis_support (I := I) hW_nhds).mem_iff.mp hW_nhds
    let χ : C^∞⟮I, M; ℝ⟯ := ⟨b, b.contMDiff⟩
    let γ : SmoothForm I M ℝ 1 := χ • β
    have hγ_ker : γ ∈ LinearMap.ker S.isBivector.oneFormField := by
      rw [LinearMap.mem_ker]
      ext y
      rw [map_smul, ContMDiffSection.smul_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
      by_cases hy : y ∈ W
      · rw [hβ_sharp y hy, smul_zero]
      · have hb0 : χ y = 0 := Function.notMem_support.mp fun hm ↦ hy (hb_supp.2 hm)
        rw [hb0, zero_smul]
    rw [hnondeg, Submodule.mem_bot] at hγ_ker
    have hγx : SmoothForm.degreeOneEquiv γ x = ξ₀ := by
      have hx_eval (i : Fin r) :
          SmoothForm.evalVectorField ζ (S.isBivector.oneFormField (η i)) x = 0 := by
        have hsk := congrArg (· x) (S.isBivector.oneFormPairing_skew (η i) ζ)
        rw [S.isBivector.oneFormPairing_apply, ContMDiffMap.coe_neg, Pi.neg_apply,
          S.isBivector.oneFormPairing_apply, hζx, S.isBivector.oneFormField_apply ζ x,
          hζx, hξ₀_sharp, map_zero, neg_zero] at hsk
        rw [SmoothForm.evalVectorField_apply, hζx, hsk]
      have hβx : SmoothForm.degreeOneEquiv β x = ξ₀ := by
        dsimp only [β]
        rw [← ContMDiffSection.evalLinearMap_apply (𝕜 := ℝ) (I := I) (F := E →L[ℝ] ℝ)
          (n := ∞) (V := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) x, map_sub, map_sub,
          ContMDiffSection.evalLinearMap_apply, ← hζx, map_sum, map_sum, sub_eq_self]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [ContMDiffSection.evalLinearMap_apply, SmoothForm.degreeOneEquiv_smul_contMDiffMap]
        ext v
        rw [ContMDiffSection.smul_apply, hx_eval i, zero_smul]
      dsimp only [γ]
      rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap]
      ext v
      have hb1 : χ x = 1 := b.eq_one
      rw [ContMDiffSection.smul_apply, hb1, one_smul, hβx]
    rw [hγ_ker, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply] at hγx
    exact hξ₀_ne hγx.symm
  have hchar_eq : S.isBivector.characteristicDist x =
      LinearMap.range (S.isBivector.sharpAt x).toLinearMap := by
    ext v; simp [S.isBivector.mem_characteristicDist_iff]
  have hrange : LinearMap.range (S.isBivector.sharpAt x).toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← hchar_eq, hr x, hr_eq, htan])
  have hsurj : Function.Surjective (S.isBivector.sharpAt x) :=
    LinearMap.range_eq_top.mp hrange
  let : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdual.trans htan.symm)).mpr hsurj, hsurj⟩

/-- When `∀ x, Bijective (Λ♯_x)`, `Λ♯ : Ω¹(M) ≃ₗ[C^∞(M)] 𝔛¹(M)` is a `C^∞(M)`-linear isomorphism. -/
def ThetaATP.oneFormFieldEquiv_of_forall_sharpAt_bijective (S : ThetaATP I M)
    (hbij : ∀ x : M, Function.Bijective (S.isBivector.sharpAt x)) :
    SmoothForm I M ℝ 1 ≃ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := by
  have hinv_ex : ∀ x : M, ∃ e : (TangentSpace I x →L[ℝ] ℝ) ≃L[ℝ] TangentSpace I x,
      (e : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x) = S.isBivector.sharpAt x := by
    intro x
    let := VectorBundle.finiteDimensional ℝ (E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
    let : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
    let := FiberBundle.t2Space (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
    exact ⟨(LinearEquiv.ofBijective (S.isBivector.sharpAt x).toLinearMap
      (hbij x)).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩
  choose e he using hinv_ex
  have he_sec : ∀ x : M, (e x : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x) =
      S.isBivector.sharpSection x := fun x ↦ by
    ext ξ; rw [he x, S.isBivector.sharpSection_apply]
  have hinv_sec : ∀ x : M, (S.isBivector.sharpSection x).IsInvertible := fun x ↦ ⟨e x, he_sec x⟩
  let Ainv : Cₛ^∞⟮I; E →L[ℝ] (E →L[ℝ] ℝ),
      fun x : M ↦ TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)⟯ :=
    ⟨fun x ↦ (S.isBivector.sharpSection x).inverse,
      S.isBivector.sharpSection.contMDiff.clm_bundle_inverse hinv_sec⟩
  have hAinv (x : M) : Ainv x = (S.isBivector.sharpSection x).inverse := rfl
  let invMap : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      SmoothForm I M ℝ 1 :=
    { toFun := fun X ↦ SmoothForm.degreeOneEquiv.symm
        ⟨fun x ↦ Ainv x (X x), Ainv.contMDiff.clm_bundle_apply X.contMDiff⟩
      map_add' := fun X Y ↦ by
        apply SmoothForm.degreeOneEquiv.injective
        ext x v; simp only [LinearEquiv.apply_symm_apply, map_add, ContMDiffSection.coe_add,
          Pi.add_apply]; rfl
      map_smul' := fun f X ↦ by
        apply SmoothForm.degreeOneEquiv.injective
        ext x v
        simp only [LinearEquiv.apply_symm_apply, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
          ContMDiffSection.smul_apply, map_smul, RingHom.id_apply]; rfl }
  have hinvMap_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
      SmoothForm.degreeOneEquiv (invMap X) x = Ainv x (X x) := by
    have h1 : invMap X = SmoothForm.degreeOneEquiv.symm
        ⟨fun y ↦ Ainv y (X y), Ainv.contMDiff.clm_bundle_apply X.contMDiff⟩ := rfl
    rw [h1, LinearEquiv.apply_symm_apply]
    rfl
  refine LinearEquiv.ofLinearMap S.isBivector.oneFormField invMap ?_ ?_
  · apply LinearMap.ext; intro X; ext x
    rw [LinearMap.comp_apply, LinearMap.id_apply, S.isBivector.oneFormField_apply, hinvMap_apply,
      ← S.isBivector.sharpSection_apply, hAinv, ← he_sec x, ContinuousLinearMap.inverse_equiv]
    exact (e x).right_inv (X x)
  · apply LinearMap.ext; intro α
    apply SmoothForm.degreeOneEquiv.injective
    ext x v
    rw [LinearMap.comp_apply, LinearMap.id_apply, hinvMap_apply, S.isBivector.oneFormField_apply,
      ← S.isBivector.sharpSection_apply, hAinv, ← he_sec x, ContinuousLinearMap.inverse_equiv]
    exact congrArg (· v) ((e x).left_inv (SmoothForm.degreeOneEquiv α x))

omit [BoundarylessManifold I M] in
private lemma alternating_map_congr_at (n : ℕ)
    (Q : (Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) [⋀^Fin n]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (x : M) {X Y : Fin n → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hXY : ∀ i, X i x = Y i x) : Q X x = Q Y x := by
  classical
  have step : ∀ (k : ℕ) (hk : k ≤ n),
      Q (fun i : Fin n ↦ if (i : ℕ) < k then Y i else X i) x = Q X x := by
    intro k hk
    induction k with
    | zero => simp only [Nat.not_lt_zero, ↓reduceIte]
    | succ k ih =>
      let idx : Fin n := ⟨k, hk⟩
      let Z : Fin n → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
        fun i ↦ if (i : ℕ) < k then Y i else X i
      have hZ_next : (fun i : Fin n ↦ if (i : ℕ) < k + 1 then Y i else X i) =
          Function.update Z idx (Y idx) := by
        ext i y
        by_cases hi : i = idx
        · subst hi; simp [Z, idx, Function.update_self]
        · have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
          have hlt : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
          simp [Z, Function.update_of_ne hi, hlt]
      have hZ_curr : Z = Function.update Z idx (X idx) := by
        ext i y
        by_cases hi : i = idx
        · subst hi; simp [Z, idx, Function.update_self]
        · simp [Function.update_of_ne hi]
      let Φ : (Π y : M, TangentSpace I y) → ℝ := fun s ↦
        if hs : CMDiff ∞ (T% s) then Q (Function.update Z idx ⟨s, hs⟩) x else 0
      have hadd : ∀ {s s' : Π y : M, TangentSpace I y},
          CMDiff ∞ (T% s) → CMDiff ∞ (T% s') → Φ (s + s') = Φ s + Φ s' := by
        intro s s' hs hs'
        have hss' : CMDiff ∞ (T% (s + s')) := hs.add_section hs'
        simp only [Φ, hss', hs, hs', ↓reduceDIte]
        have heq : (⟨s + s', hss'⟩ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) =
            ⟨s, hs⟩ + ⟨s', hs'⟩ := rfl
        rw [heq, Q.map_update_add]
        rfl
      have hsmul : ∀ {f : M → ℝ} {s : Π y : M, TangentSpace I y},
          ContMDiff I 𝓘(ℝ) ∞ f → CMDiff ∞ (T% s) → Φ (f • s) = f x • Φ s := by
        intro f s hf hs
        have hfs : CMDiff ∞ (T% (f • s)) := hf.smul_section hs
        simp only [Φ, hfs, hs, ↓reduceDIte]
        let fMap : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
        let sSec : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨s, hs⟩
        have heq : (⟨f • s, hfs⟩ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) = fMap • sSec :=
          ContMDiffSection.ext fun y ↦ (ContMDiffSection.smul_apply fMap sSec y).symm
        rw [heq, Q.map_update_smul, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply]
        rfl
      have hΦeq := TauCeti.Manifold.eq_of_contMDiff_tensorial Φ x hadd hsmul
        (Y idx).contMDiff (X idx).contMDiff (hXY idx).symm
      simp only [Φ, (Y idx).contMDiff, (X idx).contMDiff, ↓reduceDIte] at hΦeq
      have hYeta : (⟨⇑(Y idx), (Y idx).contMDiff⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) = Y idx :=
        ContMDiffSection.ext fun _ ↦ rfl
      have hXeta : (⟨⇑(X idx), (X idx).contMDiff⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) = X idx :=
        ContMDiffSection.ext fun _ ↦ rfl
      rw [hYeta, hXeta] at hΦeq
      rw [hZ_next, hΦeq, ← hZ_curr]
      exact ih (Nat.le_of_succ_le hk)
  have hfin := step n le_rfl
  have heq : (fun i : Fin n ↦ if (i : ℕ) < n then Y i else X i) = Y := by
    ext i y; simp [i.isLt]
  rw [heq] at hfin
  exact hfin.symm

private def liftVectorFieldAt (x : M) (v : TangentSpace I x) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  (ContMDiffSection.evalLinearMap_surjective (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) ∞ x v).choose

omit [BoundarylessManifold I M] in
private lemma liftVectorFieldAt_apply (x : M) (v : TangentSpace I x) :
    liftVectorFieldAt (I := I) x v x = v := by
  dsimp only [liftVectorFieldAt]
  have hs := (ContMDiffSection.evalLinearMap_surjective (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) ∞ x v).choose_spec
  rwa [ContMDiffSection.evalLinearMap_apply] at hs

omit [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma tangentFiniteDimensional (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  ‹FiniteDimensional ℝ E›

omit [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private def rawToContinuousAlt (n : ℕ) (x : M)
    (A : TangentSpace I x [⋀^Fin n]→ₗ[ℝ] ℝ) :
    TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ :=
  have : FiniteDimensional ℝ (TangentSpace I x) := tangentFiniteDimensional (I := I) x
  A.toContinuousAlternatingMap

omit [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma coe_rawToContinuousAlt (n : ℕ) (x : M)
    (A : TangentSpace I x [⋀^Fin n]→ₗ[ℝ] ℝ) (v : Fin n → TangentSpace I x) :
    rawToContinuousAlt (I := I) n x A v = A v := by
  have : FiniteDimensional ℝ (TangentSpace I x) := tangentFiniteDimensional (I := I) x
  dsimp only [rawToContinuousAlt]
  rw [AlternatingMap.coe_toContinuousAlternatingMap]

omit [BoundarylessManifold I M] in
private def invRaw (n : ℕ)
    (Q : (Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) [⋀^Fin n]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (x : M) : (TangentSpace I x) [⋀^Fin n]→ₗ[ℝ] ℝ where
  toFun v := Q (fun i ↦ liftVectorFieldAt x (v i)) x
  map_update_add' v i w₁ w₂ := by
    classical
    let Y₁ := liftVectorFieldAt x w₁
    let Y₂ := liftVectorFieldAt x w₂
    have h1 : Q (fun j ↦ liftVectorFieldAt x (Function.update v i (w₁ + w₂) j)) x =
        Q (Function.update (fun j ↦ liftVectorFieldAt x (v j)) i (Y₁ + Y₂)) x := by
      refine alternating_map_congr_at n Q x fun j ↦ ?_
      by_cases hj : j = i
      · subst hj; simp [Y₁, Y₂, liftVectorFieldAt_apply]
      · simp [hj]
    have h2 (w : TangentSpace I x) :
        Q (fun j ↦ liftVectorFieldAt x (Function.update v i w j)) x =
          Q (Function.update (fun j ↦ liftVectorFieldAt x (v j)) i
            (liftVectorFieldAt x w)) x := by
      refine alternating_map_congr_at n Q x fun j ↦ ?_
      by_cases hj : j = i
      · subst hj; simp [liftVectorFieldAt_apply]
      · simp [hj]
    rw [h1, Q.map_update_add, h2 w₁, h2 w₂]; rfl
  map_update_smul' v i c w := by
    classical
    let Y := liftVectorFieldAt x w
    let cMap : C^∞⟮I, M; ℝ⟯ := ⟨fun _ ↦ c, contMDiff_const⟩
    have hcMap_smul : (cMap • Y) x = c • w := by
      rw [ContMDiffSection.smul_apply]
      change c • liftVectorFieldAt x w x = c • w
      rw [liftVectorFieldAt_apply]
    have h1 : Q (fun j ↦ liftVectorFieldAt x (Function.update v i (c • w) j)) x =
        Q (Function.update (fun j ↦ liftVectorFieldAt x (v j)) i (cMap • Y)) x := by
      refine alternating_map_congr_at n Q x fun j ↦ ?_
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self, hcMap_smul, liftVectorFieldAt_apply]
      · simp [hj]
    have h2 : Q (fun j ↦ liftVectorFieldAt x (Function.update v i w j)) x =
        Q (Function.update (fun j ↦ liftVectorFieldAt x (v j)) i Y) x := by
      refine alternating_map_congr_at n Q x fun j ↦ ?_
      by_cases hj : j = i
      · subst hj; simp [Y, liftVectorFieldAt_apply]
      · simp [hj]
    rw [h1, Q.map_update_smul, h2]
    change c * _ = c • _
    rw [smul_eq_mul]
  map_eq_zero_of_eq' v i j hij hne := by
    classical
    let X : Fin n → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      fun l ↦ if l = j then liftVectorFieldAt x (v i) else liftVectorFieldAt x (v l)
    have h1 : Q (fun l ↦ liftVectorFieldAt x (v l)) x = Q X x := by
      refine alternating_map_congr_at n Q x fun l ↦ ?_
      by_cases hl : l = j
      · subst hl; simp [X, hij, liftVectorFieldAt_apply]
      · simp [X, hl]
    have hXij : X i = X j := by simp [X]
    rw [h1, Q.map_eq_zero_of_eq X hXij hne]; rfl

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private def smoothFormToAlt (n : ℕ) (ψ : SmoothForm I M ℝ n) :
    (Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) [⋀^Fin n]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ where
  toFun X := ⟨fun x ↦ ψ.1 x (fun i ↦ X i x), by
    have happly : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun x ↦
        TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (ψ.1 x (fun i ↦ X i x))) :=
      ContMDiff.continuousAlternatingMap_bundle_apply (b := id)
        (v := fun i x ↦ X i x) ψ.contMDiff (fun i ↦ (X i).contMDiff)
    intro x₀
    have hy' := (Bundle.contMDiffAt_totalSpace_iff (IM := I) (IB := I) (n := ∞)).mp (happly x₀)
    simpa [Bundle.Trivial.eq_trivialization] using hy'.2⟩
  map_update_add' X i Y₁ Y₂ := ContMDiffMap.ext fun x ↦ by
    classical
    change ψ.1 x (fun j ↦ Function.update X i (Y₁ + Y₂) j x) =
      ψ.1 x (fun j ↦ Function.update X i Y₁ j x) + ψ.1 x (fun j ↦ Function.update X i Y₂ j x)
    have hupd (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
        (fun j ↦ Function.update X i Z j x) =
          Function.update (fun j ↦ X j x) i (Z x) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hupd (Y₁ + Y₂), hupd Y₁, hupd Y₂, ContMDiffSection.coe_add, Pi.add_apply,
      ContinuousAlternatingMap.map_update_add]
  map_update_smul' X i f Y := ContMDiffMap.ext fun x ↦ by
    classical
    change ψ.1 x (fun j ↦ Function.update X i (f • Y) j x) =
      f x * ψ.1 x (fun j ↦ Function.update X i Y j x)
    have hupd (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
        (fun j ↦ Function.update X i Z j x) =
          Function.update (fun j ↦ X j x) i (Z x) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hupd (f • Y), hupd Y, ContMDiffSection.smul_apply,
      ContinuousAlternatingMap.map_update_smul, smul_eq_mul]
  map_eq_zero_of_eq' X i j hij hne := ContMDiffMap.ext fun x ↦ by
    change ψ.1 x (fun l ↦ X l x) = 0
    exact (ψ.1 x).map_eq_zero_of_eq _ (congrArg (· x) hij) hne

private def altToSmoothForm (n : ℕ)
    (Q : (Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) [⋀^Fin n]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) :
    SmoothForm I M ℝ n :=
  ⟨fun x ↦ rawToContinuousAlt (I := I) n x (invRaw n Q x), by
    refine IsSmoothForm.mem_smoothBundleForms ?_
    rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
    intro x₀ v
    let e := trivializationAt E (TangentSpace I) x₀
    have he_mem : e.baseSet ∈ 𝓝 x₀ :=
      e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀)
    obtain ⟨ρ, hρ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) he_mem).mem_iff.mp he_mem
    let X (i : Fin n) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨(ρ : M → ℝ) • (fun y ↦ e.symm y (v i)),
        ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρ
          (TauCeti.Manifold.contMDiffOn_symm_baseSet (v i))⟩
    have hev : (fun y ↦ rawToContinuousAlt (I := I) n y (invRaw n Q y) (e.symmL ℝ y ∘ v)) =ᶠ[𝓝 x₀]
        fun y ↦ Q X y := by
      filter_upwards [ρ.eventuallyEq_one, he_mem] with y hyρ hyb
      have hXy (i : Fin n) : X i y = e.symmL ℝ y (v i) := by
        change ρ y • e.symm y (v i) = _
        rw [show ρ y = 1 from hyρ, one_smul, e.symmL_apply hyb]
      have hφy : rawToContinuousAlt (I := I) n y (invRaw n Q y) (e.symmL ℝ y ∘ v) =
          Q (fun i ↦ liftVectorFieldAt y (e.symmL ℝ y (v i))) y := by
        rw [coe_rawToContinuousAlt]; rfl
      rw [hφy]
      exact alternating_map_congr_at n Q y fun i ↦
        (liftVectorFieldAt_apply y _).trans (hXy i).symm
    exact ((Q X).contMDiff x₀).congr_of_eventuallyEq hev⟩

omit [BoundarylessManifold I M] in
private lemma coe_altToSmoothForm (n : ℕ)
    (Q : (Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) [⋀^Fin n]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (x : M) (v : Fin n → TangentSpace I x) :
    (altToSmoothForm (I := I) n Q).1 x v = invRaw (I := I) n Q x v :=
  coe_rawToContinuousAlt (I := I) n x (invRaw n Q x) v

private def smoothFormEquivAlternatingVectorField (n : ℕ) :
    SmoothForm I M ℝ n ≃ₗ[C^∞⟮I, M; ℝ⟯]
      ((Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) [⋀^Fin n]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) where
  toFun := smoothFormToAlt n
  invFun := altToSmoothForm n
  map_add' _ _ := AlternatingMap.ext fun _ ↦ ContMDiffMap.ext fun _ ↦ rfl
  map_smul' f ψ := AlternatingMap.ext fun X ↦ ContMDiffMap.ext fun x ↦ by
    change (f • ψ).1 x (fun i ↦ X i x) = f x * ψ.1 x (fun i ↦ X i x)
    rw [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul]
  left_inv ψ := by
    ext x v
    change (altToSmoothForm n (smoothFormToAlt n ψ)).1 x v = ψ.1 x v
    rw [coe_altToSmoothForm]
    exact congrArg (ψ.1 x) (funext fun i ↦ liftVectorFieldAt_apply x (v i))
  right_inv Q := by
    ext X x
    change (altToSmoothForm n Q).1 x (fun i ↦ X i x) = Q X x
    rw [coe_altToSmoothForm]
    exact alternating_map_congr_at n Q x fun i ↦ liftVectorFieldAt_apply x (X i x)

/-- When `∀ x, Bijective (Λ♯_x)`, `S.sharpCohomologyMap n` is bijective in every degree `n`. -/
theorem ThetaATP.sharpCohomologyMap_bijective_of_forall_sharpAt_bijective (S : ThetaATP I M)
    (hbij : ∀ x : M, Function.Bijective (S.isBivector.sharpAt x)) (n : ℕ) :
    Function.Bijective (S.sharpCohomologyMap n) := by
  let eq1 : SmoothForm I M ℝ 1 ≃ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    S.oneFormFieldEquiv_of_forall_sharpAt_bijective hbij
  have hsharp_bij (k : ℕ) : Function.Bijective (S.isBivector.sharpForm k) := by
    let eqPullk :
        ((Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) [⋀^Fin k]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
          ≃ₗ[C^∞⟮I, M; ℝ⟯] ((SmoothForm I M ℝ 1) [⋀^Fin k]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) :=
      { toFun := fun P ↦ P.compLinearMap eq1.toLinearMap
        invFun := fun Q ↦ Q.compLinearMap eq1.symm.toLinearMap
        map_add' := fun _ _ ↦ AlternatingMap.add_compLinearMap _ _ _
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun P ↦ AlternatingMap.ext fun v ↦ by
          change P (fun i ↦ eq1 (eq1.symm (v i))) = P v
          simp only [eq1.apply_symm_apply]
        right_inv := fun Q ↦ AlternatingMap.ext fun w ↦ by
          change Q (fun i ↦ eq1.symm (eq1 (w i))) = Q w
          simp only [eq1.symm_apply_apply] }
    have hcomp : ⇑(S.isBivector.sharpForm k) =
        (fun Q ↦ ((-1 : ℝ) ^ k) • Q) ∘
          ⇑((smoothFormEquivAlternatingVectorField k).trans eqPullk) := by
      funext ψ
      refine AlternatingMap.ext fun v ↦ ContMDiffMap.ext fun x ↦ ?_
      rw [S.isBivector.sharpForm_apply]
      change (-1 : ℝ) ^ k * ψ.1 x (fun i ↦ S.isBivector.oneFormField (v i) x) =
        (-1 : ℝ) ^ k * ψ.1 x (fun i ↦ eq1 (v i) x)
      rfl
    rw [hcomp]
    have hneg_bij : Function.Bijective (fun Q :
        (SmoothForm I M ℝ 1) [⋀^Fin k]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ ↦ ((-1 : ℝ) ^ k) • Q) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨fun Q ↦ ((-1 : ℝ) ^ k) • Q,
         fun Q ↦ by
           dsimp only
           rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul],
         fun Q ↦ by
           dsimp only
           rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]⟩
    exact hneg_bij.comp ((smoothFormEquivAlternatingVectorField k).trans eqPullk).bijective
  have hf_iso : ∀ k : ℕ, IsIso (S.sharpChainMap.f k) := fun k ↦ by
    have hfbij : Function.Bijective (S.sharpChainMap.f k).hom := by
      have h1 : Function.Bijective ((deRhamComplexXIso I (M := M) k).hom.hom) :=
        CategoryTheory.ConcreteCategory.bijective_of_isIso (deRhamComplexXIso I (M := M) k).hom
      have h2 : Function.Bijective (S.sharpCochain k) :=
        (S.multivectorCochainEquiv k).bijective.comp (hsharp_bij k)
      have h3 : Function.Bijective (fun Q :
          (S.cotangentLieAlgebroid.Sections) [⋀^Fin k]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ ↦
          ((-1 : ℝ) ^ k) • Q) :=
        Function.bijective_iff_has_inverse.mpr
          ⟨fun Q ↦ ((-1 : ℝ) ^ k) • Q,
           fun Q ↦ by
             dsimp only
             rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul],
           fun Q ↦ by
             dsimp only
             rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]⟩
      have hfn : ⇑(S.sharpChainMap.f k).hom =
          (fun Q ↦ ((-1 : ℝ) ^ k) • Q) ∘ ⇑(S.sharpCochain k) ∘
            ⇑((deRhamComplexXIso I (M := M) k).hom.hom) := by
        funext x; rfl
      rw [hfn]
      exact h3.comp (h2.comp h1)
    exact (CategoryTheory.ConcreteCategory.isIso_iff_bijective (S.sharpChainMap.f k)).mpr hfbij
  have hchain_iso : IsIso S.sharpChainMap := HomologicalComplex.Hom.isIso_of_components _
  have hhom_iso : IsIso (HomologicalComplex.homologyMap S.sharpChainMap n) :=
    (HomologicalComplex.homologyFunctor (ModuleCat ℝ) (ComplexShape.up ℕ) n).map_isIso _
  exact CategoryTheory.ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap S.sharpChainMap n)

/-- **Cohomology isomorphism for nondegenerate `θ`-atP structures**
(`Dyn_Twister_Theta.tex`, §2.3, line 584): when `ker Λ♯ = ⊥`, `S.sharpCohomologyMap n` is
bijective in every degree `n`. -/
theorem ThetaATP.sharpCohomologyMap_bijective_of_ker_eq_bot (S : ThetaATP I M)
    (hnondeg : LinearMap.ker S.isBivector.oneFormField = ⊥) (n : ℕ) :
    Function.Bijective (S.sharpCohomologyMap n) :=
  S.sharpCohomologyMap_bijective_of_forall_sharpAt_bijective
    (S.forall_sharpAt_bijective_of_ker_eq_bot hnondeg) n

end TwistedLieAlgebroidAndCohomology

end Papers.arxiv_2608_09306
