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
public import PaperLib.Geometry.Manifold.LieAlgebroid.Morphism
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.SingleObj
public import Papers.arxiv_2608_09306.TwistedCohomology

import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Groupoid `𝒯(M)`, Classifying Functor `Δ`, and Characteristic Invariance

This module formalizes Section 3 of `arXiv:2608.09306` (*Factorization of Isomorphisms of
`(H, θ)`-twisted Lie algebroids*, `Dyn_Twister_Theta.tex`, lines 586–744):

1. **Isomorphisms of `(H, θ)`-twisted Lie algebroids and the groupoid `𝒯(M)`**
   (Definition `def:morphism`, Proposition `thm:groupoid`): `ThetaATPIso`, conversions to
   `TauCeti.LieAlgebroid.Hom` and `LieRinehartAlgebra.Equiv`, and the
   `CategoryTheory.Groupoid (ThetaATP I M)` instance.
2. **Cohomological invariance** (Corollary `cor:cohom`): contravariant cochain pullback
   `ThetaATPIso.cochainPullback` satisfying `∂_{H, θ} ∘ Φ = Φ ∘ ∂_{H', θ'}`, cochain isomorphism
   `ThetaATPIso.cochainIso`, and natural cohomology isomorphisms `ThetaATPIso.cohomologyIso`.
3. **Classifying functor `Δ`, subgroupoid `𝒯_fix`, and family `𝒯_mod`** (Definition `def:Delta`,
   Property `prop:Delta-functeur`, Remark lines 700–713): `ThetaATPIso.delta`, `deltaFunctor`,
   `tfixSubgroupoid := Subgroupoid.ker (deltaFunctor I M)`, `tfixSubgroupoid_isNormal`, and
   `IsTMod`.
4. **Invariance of the characteristic sub-bundle** (Proposition `preservation_ancre`):
   `ThetaATP.characteristicKernel`, `ThetaATP.characteristicImage`, `ker Λ♯ = (im Λ♯)°`, and
   `Φ(ker Λ♯) = ker (Λ')♯ = ker Λ♯`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_09306

open Bundle CategoryTheory Filter Manifold Module VectorField TauCeti
open scoped ContDiff LieRinehartAlgebra Manifold Topology

section GroupoidAndDelta

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- **Definition `def:morphism`** (`Dyn_Twister_Theta.tex`, lines 589–604):
an isomorphism of `(H, θ)`-twisted Lie algebroids from `𝒜(Λ, H, θ)` to `𝒜(Λ', H', θ')` is a
`C^∞(M)`-linear isomorphism `Φ : Ω¹(M) ≃ₗ[C^∞(M)] Ω¹(M)` satisfying
`(Λ')♯ ∘ Φ = Λ♯` and `Φ [α, β]_{H, θ} = [Φ α, Φ β]_{H', θ'}`. -/
structure ThetaATPIso (S S' : ThetaATP I M) where
  /-- Underlying `C^∞(M)`-linear isomorphism `Φ : Ω¹(M) ≃ₗ[C^∞(M)] Ω¹(M)`. -/
  toLinearEquiv : SmoothForm I M ℝ 1 ≃ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1
  /-- Anchor compatibility `(Λ')♯ ∘ Φ = Λ♯`. -/
  anchor_comp (α : SmoothForm I M ℝ 1) :
    S'.isBivector.oneFormField (toLinearEquiv α) = S.isBivector.oneFormField α
  /-- Bracket preservation `Φ([α, β]_{H, θ}) = [Φ α, Φ β]_{H', θ'}`. -/
  map_bracket (α β : SmoothForm I M ℝ 1) :
    toLinearEquiv (S.twistedKoszulBracket α β) =
      S'.twistedKoszulBracket (toLinearEquiv α) (toLinearEquiv β)

namespace ThetaATPIso

/-- Two `ThetaATPIso`s are equal iff their underlying `toLinearEquiv`s agree pointwise. -/
theorem ext_toLinearEquiv {S S' : ThetaATP I M} {Φ₁ Φ₂ : ThetaATPIso S S'}
    (h : ∀ α : SmoothForm I M ℝ 1, Φ₁.toLinearEquiv α = Φ₂.toLinearEquiv α) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; congr; exact LinearEquiv.ext h

/-- Identity isomorphism on `S : ThetaATP I M`. -/
@[expose] protected def id (S : ThetaATP I M) : ThetaATPIso S S where
  toLinearEquiv := LinearEquiv.refl _ _
  anchor_comp _ := rfl
  map_bracket _ _ := rfl

/-- Composition of two morphisms `Φ₁ : ThetaATPIso S₁ S₂` and `Φ₂ : ThetaATPIso S₂ S₃`,
acting on `Ω¹(M)` as `Φ₂ ∘ Φ₁`. -/
@[expose] protected def comp {S₁ S₂ S₃ : ThetaATP I M}
    (Φ₁ : ThetaATPIso S₁ S₂) (Φ₂ : ThetaATPIso S₂ S₃) : ThetaATPIso S₁ S₃ where
  toLinearEquiv := Φ₁.toLinearEquiv.trans Φ₂.toLinearEquiv
  anchor_comp α := by
    rw [LinearEquiv.trans_apply, Φ₂.anchor_comp, Φ₁.anchor_comp]
  map_bracket α β := by
    rw [LinearEquiv.trans_apply, Φ₁.map_bracket, Φ₂.map_bracket]; rfl

/-- Inverse morphism `Φ.symm : ThetaATPIso S₂ S₁` of `Φ : ThetaATPIso S₁ S₂`. -/
@[expose] protected def symm {S₁ S₂ : ThetaATP I M}
    (Φ : ThetaATPIso S₁ S₂) : ThetaATPIso S₂ S₁ where
  toLinearEquiv := Φ.toLinearEquiv.symm
  anchor_comp α := by
    rw [← Φ.anchor_comp (Φ.toLinearEquiv.symm α), Φ.toLinearEquiv.apply_symm_apply]
  map_bracket α β := by
    apply Φ.toLinearEquiv.injective
    rw [Φ.toLinearEquiv.apply_symm_apply, Φ.map_bracket,
      Φ.toLinearEquiv.apply_symm_apply, Φ.toLinearEquiv.apply_symm_apply]

end ThetaATPIso

/-- **Proposition `thm:groupoid`** (`Dyn_Twister_Theta.tex`, lines 606–652):
the collection `𝒯(M)` of `θ`-atP structures and their twisted Lie algebroid isomorphisms forms a
groupoid under composition (`CategoryTheory.Groupoid (ThetaATP I M)`). -/
instance instGroupoidThetaATP : CategoryTheory.Groupoid (ThetaATP I M) where
  Hom := ThetaATPIso
  id := ThetaATPIso.id
  comp := ThetaATPIso.comp
  inv := ThetaATPIso.symm
  id_comp Φ := ThetaATPIso.ext_toLinearEquiv fun _ ↦ rfl
  comp_id Φ := ThetaATPIso.ext_toLinearEquiv fun _ ↦ rfl
  assoc Φ₁ Φ₂ Φ₃ := ThetaATPIso.ext_toLinearEquiv fun _ ↦ rfl
  inv_comp Φ := ThetaATPIso.ext_toLinearEquiv fun α ↦ by
    change Φ.toLinearEquiv (Φ.toLinearEquiv.symm α) = α
    exact Φ.toLinearEquiv.apply_symm_apply α
  comp_inv Φ := ThetaATPIso.ext_toLinearEquiv fun α ↦ by
    change Φ.toLinearEquiv.symm (Φ.toLinearEquiv α) = α
    exact Φ.toLinearEquiv.symm_apply_apply α

namespace ThetaATPIso

instance instEquivLikeHom (S S' : ThetaATP I M) :
    EquivLike (S ⟶ S') (SmoothForm I M ℝ 1) (SmoothForm I M ℝ 1) where
  coe Φ := Φ.toLinearEquiv
  inv Φ := Φ.toLinearEquiv.symm
  left_inv Φ := Φ.toLinearEquiv.left_inv
  right_inv Φ := Φ.toLinearEquiv.right_inv
  coe_injective' _ _ h _ :=
    ThetaATPIso.ext_toLinearEquiv (fun α ↦ congrFun h α)

/-- Two isomorphisms in `𝒯(M)` are equal iff they agree on all smooth `1`-forms. -/
@[ext] theorem ext {S S' : ThetaATP I M} {Φ₁ Φ₂ : S ⟶ S'}
    (h : ∀ α : SmoothForm I M ℝ 1, Φ₁ α = Φ₂ α) : Φ₁ = Φ₂ :=
  DFunLike.ext Φ₁ Φ₂ h

/-- Applying `Φ.toLinearEquiv` equals applying `Φ`. -/
@[simp] theorem toLinearEquiv_apply {S S' : ThetaATP I M} (Φ : S ⟶ S')
    (α : SmoothForm I M ℝ 1) : Φ.toLinearEquiv α = Φ α := by rfl

/-- Additivity of `Φ : S ⟶ S'`. -/
@[simp] theorem map_add {S S' : ThetaATP I M} (Φ : S ⟶ S')
    (α β : SmoothForm I M ℝ 1) : Φ (α + β) = Φ α + Φ β :=
  Φ.toLinearEquiv.map_add α β

/-- Subtraction preservation of `Φ : S ⟶ S'`. -/
@[simp] theorem map_sub {S S' : ThetaATP I M} (Φ : S ⟶ S')
    (α β : SmoothForm I M ℝ 1) : Φ (α - β) = Φ α - Φ β :=
  Φ.toLinearEquiv.map_sub α β

/-- Zero preservation of `Φ : S ⟶ S'`. -/
@[simp] theorem map_zero {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    Φ 0 = 0 :=
  Φ.toLinearEquiv.map_zero

/-- Negation preservation of `Φ : S ⟶ S'`. -/
@[simp] theorem map_neg {S S' : ThetaATP I M} (Φ : S ⟶ S')
    (α : SmoothForm I M ℝ 1) : Φ (-α) = -Φ α :=
  Φ.toLinearEquiv.map_neg α

/-- `C^∞(M)`-linearity of `Φ : S ⟶ S'`. -/
@[simp] theorem map_smul_fun {S S' : ThetaATP I M} (Φ : S ⟶ S')
    (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1) : Φ (f • α) = f • Φ α :=
  Φ.toLinearEquiv.map_smul f α

/-- `ℝ`-linearity of `Φ : S ⟶ S'`. -/
@[simp] theorem map_smul {S S' : ThetaATP I M} (Φ : S ⟶ S')
    (c : ℝ) (α : SmoothForm I M ℝ 1) : Φ (c • α) = c • Φ α :=
  LinearMapClass.map_smul_of_tower Φ.toLinearEquiv c α

/-- Anchor compatibility `(Λ')♯ (Φ α) = Λ♯ α`. -/
@[simp] theorem oneFormField_apply {S S' : ThetaATP I M} (Φ : S ⟶ S')
    (α : SmoothForm I M ℝ 1) :
    S'.isBivector.oneFormField (Φ α) = S.isBivector.oneFormField α :=
  Φ.anchor_comp α

/-- Bracket compatibility `Φ([α, β]_{H, θ}) = [Φ α, Φ β]_{H', θ'}`. -/
theorem twistedKoszulBracket_apply {S S' : ThetaATP I M} (Φ : S ⟶ S')
    (α β : SmoothForm I M ℝ 1) :
    Φ (S.twistedKoszulBracket α β) = S'.twistedKoszulBracket (Φ α) (Φ β) :=
  Φ.map_bracket α β

/-- Evaluation of the identity morphism `(𝟙 S) α = α`. -/
@[simp] theorem id_apply (S : ThetaATP I M) (α : SmoothForm I M ℝ 1) :
    (𝟙 S : S ⟶ S) α = α := by rfl

/-- Evaluation of categorical composition `(Φ₁ ≫ Φ₂) α = Φ₂ (Φ₁ α)`. -/
@[simp] theorem comp_apply {S₁ S₂ S₃ : ThetaATP I M} (Φ₁ : S₁ ⟶ S₂) (Φ₂ : S₂ ⟶ S₃)
    (α : SmoothForm I M ℝ 1) : (Φ₁ ≫ Φ₂) α = Φ₂ (Φ₁ α) := by rfl

/-- Evaluation of groupoid inverse `(Groupoid.inv Φ) α = Φ.toLinearEquiv.symm α`. -/
theorem groupoid_inv_apply {S₁ S₂ : ThetaATP I M} (Φ : S₁ ⟶ S₂)
    (α : SmoothForm I M ℝ 1) : (Groupoid.inv Φ) α = Φ.toLinearEquiv.symm α := by rfl

/-- Evaluation of categorical inverse `(inv Φ) α = Φ.toLinearEquiv.symm α`. -/
@[simp] theorem inv_apply {S₁ S₂ : ThetaATP I M} (Φ : S₁ ⟶ S₂) (α : SmoothForm I M ℝ 1) :
    (CategoryTheory.inv Φ) α = Φ.toLinearEquiv.symm α := by
  rw [← Groupoid.inv_eq_inv]; rfl

/-- Left-inverse cancellation `Φ ((Groupoid.inv Φ) α) = α`. -/
theorem apply_groupoid_inv {S₁ S₂ : ThetaATP I M} (Φ : S₁ ⟶ S₂)
    (α : SmoothForm I M ℝ 1) : Φ ((Groupoid.inv Φ) α) = α :=
  Φ.toLinearEquiv.apply_symm_apply α

/-- Right-inverse cancellation `(Groupoid.inv Φ) (Φ α) = α`. -/
theorem groupoid_inv_apply_self {S₁ S₂ : ThetaATP I M} (Φ : S₁ ⟶ S₂)
    (α : SmoothForm I M ℝ 1) : (Groupoid.inv Φ) (Φ α) = α :=
  Φ.toLinearEquiv.symm_apply_apply α

/-- Evaluation of `eqToHom h` on `SmoothForm I M ℝ 1` is the identity. -/
@[simp] theorem eqToHom_apply {S₁ S₂ : ThetaATP I M} (h : S₁ = S₂)
    (α : SmoothForm I M ℝ 1) : (eqToHom h : S₁ ⟶ S₂) α = α := by
  subst h; rfl

/-- `toLinearEquiv` of `𝟙 S` is `LinearEquiv.refl`. -/
@[simp] theorem toLinearEquiv_id (S : ThetaATP I M) :
    (𝟙 S : S ⟶ S).toLinearEquiv = LinearEquiv.refl _ _ := by rfl

/-- `toLinearEquiv` of `Φ₁ ≫ Φ₂` is `Φ₁.toLinearEquiv.trans Φ₂.toLinearEquiv`. -/
@[simp] theorem toLinearEquiv_comp {S₁ S₂ S₃ : ThetaATP I M}
    (Φ₁ : S₁ ⟶ S₂) (Φ₂ : S₂ ⟶ S₃) :
    (Φ₁ ≫ Φ₂).toLinearEquiv = Φ₁.toLinearEquiv.trans Φ₂.toLinearEquiv := by rfl

/-- `toLinearEquiv` of `Groupoid.inv Φ` is `Φ.toLinearEquiv.symm`. -/
theorem toLinearEquiv_groupoid_inv {S₁ S₂ : ThetaATP I M} (Φ : S₁ ⟶ S₂) :
    (Groupoid.inv Φ).toLinearEquiv = Φ.toLinearEquiv.symm := by rfl

/-- `toLinearEquiv` of `CategoryTheory.inv Φ` is `Φ.toLinearEquiv.symm`. -/
@[simp] theorem toLinearEquiv_inv {S₁ S₂ : ThetaATP I M} (Φ : S₁ ⟶ S₂) :
    (CategoryTheory.inv Φ).toLinearEquiv = Φ.toLinearEquiv.symm := by
  rw [← Groupoid.inv_eq_inv]; rfl

/-- `toLinearEquiv` of `eqToHom h` is `LinearEquiv.refl`. -/
@[simp] theorem toLinearEquiv_eqToHom {S₁ S₂ : ThetaATP I M} (h : S₁ = S₂) :
    (eqToHom h : S₁ ⟶ S₂).toLinearEquiv = LinearEquiv.refl _ _ := by
  subst h; rfl

/-- Smooth cotangent-bundle endomorphism induced by `Φ : S ⟶ S'`. -/
def toBundleHom {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
      fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)⟯ :=
  LinearMap.oneFormBundleEndo Φ.toLinearEquiv.toLinearMap

private lemma toBundleHom_apply_degreeOneEquiv {S S' : ThetaATP I M} (Φ : S ⟶ S')
    (γ : SmoothForm I M ℝ 1) (x : M) :
    Φ.toBundleHom x (SmoothForm.degreeOneEquiv γ x) = SmoothForm.degreeOneEquiv (Φ γ) x :=
  LinearMap.oneFormBundleEndo_apply_degreeOneEquiv Φ.toLinearEquiv.toLinearMap γ x

/-- Base-preserving Lie algebroid morphism `S.cotangentLieAlgebroid → S'.cotangentLieAlgebroid`
induced by `Φ : S ⟶ S'`. -/
def toLieAlgebroidHom {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    S.cotangentLieAlgebroid.Hom S'.cotangentLieAlgebroid where
  toBundleHom := Φ.toBundleHom
  anchor_comp x v := by
    obtain ⟨s, hs⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ∞ x v
    rw [ContMDiffSection.evalLinearMap_apply] at hs
    let α : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm s
    have hα : SmoothForm.degreeOneEquiv α x = v := by
      dsimp only [α]; rw [LinearEquiv.apply_symm_apply, hs]
    rw [← hα, S'.cotangentLieAlgebroid_anchor, S.cotangentLieAlgebroid_anchor,
      toBundleHom_apply_degreeOneEquiv, S'.isBivector.sharpSection_apply,
      S.isBivector.sharpSection_apply, ← S'.isBivector.oneFormField_apply,
      ← S.isBivector.oneFormField_apply, Φ.oneFormField_apply]
  map_bracket_apply a b x := by
    let α : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm a
    let β : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm b
    have ha : SmoothForm.degreeOneEquiv α = a := SmoothForm.degreeOneEquiv.apply_symm_apply a
    have hb : SmoothForm.degreeOneEquiv β = b := SmoothForm.degreeOneEquiv.apply_symm_apply b
    have hpush (γ : SmoothForm I M ℝ 1) :
        (⟨fun y ↦ Φ.toBundleHom y (SmoothForm.degreeOneEquiv γ y),
          Φ.toBundleHom.contMDiff.clm_bundle_apply (SmoothForm.degreeOneEquiv γ).contMDiff⟩ :
            Cₛ^∞⟮I; E →L[ℝ] ℝ, fun y : M ↦ TangentSpace I y →L[ℝ] ℝ⟯) =
          SmoothForm.degreeOneEquiv (Φ γ) :=
      ContMDiffSection.ext fun y ↦ toBundleHom_apply_degreeOneEquiv Φ γ y
    conv_lhs => rw [← ha, ← hb, S.cotangentLieAlgebroid_bracket_degreeOneEquiv]
    rw [toBundleHom_apply_degreeOneEquiv, Φ.twistedKoszulBracket_apply]
    conv_rhs =>
      rw [← ha, ← hb, hpush α, hpush β, S'.cotangentLieAlgebroid_bracket_degreeOneEquiv]

/-- Base-preserving Lie–Rinehart equivalence between sections of `𝒜(Λ, H, θ)` and
`𝒜(Λ', H', θ')` induced by `Φ : S ⟶ S'`. -/
def toLieRinehartEquiv {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    S.cotangentLieAlgebroid.Sections ≃ₗ⁅(AlgEquiv.refl : C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮I, M; ℝ⟯)⁆
      S'.cotangentLieAlgebroid.Sections :=
  let e := S.oneFormSectionsEquiv.symm.trans (Φ.toLinearEquiv.trans S'.oneFormSectionsEquiv)
  { toLieEquiv :=
      { e.restrictScalars ℝ with
        map_lie' := fun {s₁ s₂} ↦ by
          let α₁ := S.oneFormSectionsEquiv.symm s₁
          let α₂ := S.oneFormSectionsEquiv.symm s₂
          have hs₁ : s₁ = S.oneFormSectionsEquiv α₁ :=
            (S.oneFormSectionsEquiv.apply_symm_apply s₁).symm
          have hs₂ : s₂ = S.oneFormSectionsEquiv α₂ :=
            (S.oneFormSectionsEquiv.apply_symm_apply s₂).symm
          have he (γ : SmoothForm I M ℝ 1) :
              e (S.oneFormSectionsEquiv γ) = S'.oneFormSectionsEquiv (Φ γ) := by
            simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
              toLinearEquiv_apply]
          change e ⁅s₁, s₂⁆ = ⁅e s₁, e s₂⁆
          rw [hs₁, hs₂, ← S.oneFormSectionsEquiv_twistedKoszulBracket, he, he, he,
            Φ.twistedKoszulBracket_apply, S'.oneFormSectionsEquiv_twistedKoszulBracket] }
    map_smul_apply' := fun f s ↦ e.map_smul f s
    apply_lie' := fun f s ↦ by
      let α := S.oneFormSectionsEquiv.symm s
      have hs : s = S.oneFormSectionsEquiv α :=
        (S.oneFormSectionsEquiv.apply_symm_apply s).symm
      have he : e (S.oneFormSectionsEquiv α) = S'.oneFormSectionsEquiv (Φ α) := by
        simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, toLinearEquiv_apply]
      change ⁅s, f⁆ = ⁅e s, f⁆
      rw [hs, S.lie_oneFormSectionsEquiv, he, S'.lie_oneFormSectionsEquiv, Φ.oneFormField_apply] }

/-- Action of `Φ.toLieRinehartEquiv` on `S.oneFormSectionsEquiv α`. -/
@[simp] theorem toLieRinehartEquiv_oneFormSectionsEquiv {S S' : ThetaATP I M}
    (Φ : S ⟶ S') (α : SmoothForm I M ℝ 1) :
    Φ.toLieRinehartEquiv (S.oneFormSectionsEquiv α) = S'.oneFormSectionsEquiv (Φ α) := by
  change (S.oneFormSectionsEquiv.symm.trans (Φ.toLinearEquiv.trans S'.oneFormSectionsEquiv))
      (S.oneFormSectionsEquiv α) = _
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, toLinearEquiv_apply]

/-- `toLieRinehartEquiv` of the identity morphism is `LieRinehartAlgebra.Equiv.refl`. -/
@[simp] theorem toLieRinehartEquiv_id (S : ThetaATP I M) :
    (𝟙 S : S ⟶ S).toLieRinehartEquiv = LieRinehartAlgebra.Equiv.refl := by
  ext s
  let α := S.oneFormSectionsEquiv.symm s
  have hs : s = S.oneFormSectionsEquiv α := (S.oneFormSectionsEquiv.apply_symm_apply s).symm
  rw [hs, toLieRinehartEquiv_oneFormSectionsEquiv, id_apply, LieRinehartAlgebra.Equiv.refl_apply]

/-- `toLieRinehartEquiv` respects composition. -/
@[simp] theorem toLieRinehartEquiv_comp {S₁ S₂ S₃ : ThetaATP I M}
    (Φ₁ : S₁ ⟶ S₂) (Φ₂ : S₂ ⟶ S₃) :
    (Φ₁ ≫ Φ₂).toLieRinehartEquiv = Φ₁.toLieRinehartEquiv.trans Φ₂.toLieRinehartEquiv := by
  ext s
  let α := S₁.oneFormSectionsEquiv.symm s
  have hs : s = S₁.oneFormSectionsEquiv α := (S₁.oneFormSectionsEquiv.apply_symm_apply s).symm
  rw [hs]
  change (Φ₁ ≫ Φ₂).toLieRinehartEquiv (S₁.oneFormSectionsEquiv α) =
    Φ₂.toLieRinehartEquiv (Φ₁.toLieRinehartEquiv (S₁.oneFormSectionsEquiv α))
  rw [toLieRinehartEquiv_oneFormSectionsEquiv, comp_apply,
    toLieRinehartEquiv_oneFormSectionsEquiv, toLieRinehartEquiv_oneFormSectionsEquiv]

/-- `toLieRinehartEquiv` respects inversion. -/
theorem toLieRinehartEquiv_inv {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    (Groupoid.inv Φ).toLieRinehartEquiv = Φ.toLieRinehartEquiv.symm := by
  ext s
  apply Φ.toLieRinehartEquiv.injective
  let α := S'.oneFormSectionsEquiv.symm s
  have hs : s = S'.oneFormSectionsEquiv α := (S'.oneFormSectionsEquiv.apply_symm_apply s).symm
  have hlhs : Φ.toLieRinehartEquiv ((Groupoid.inv Φ).toLieRinehartEquiv s) = s := by
    rw [hs, toLieRinehartEquiv_oneFormSectionsEquiv, toLieRinehartEquiv_oneFormSectionsEquiv,
      Φ.apply_groupoid_inv]
  exact hlhs.trans (Φ.toLieRinehartEquiv.apply_symm_apply s).symm

/-- Contravariant cochain map `(Φ^* P)(α₁, …, α_n) = P(Φ α₁, …, Φ α_n)` from
`S'.cochainComplex` to `S.cochainComplex` (`Dyn_Twister_Theta.tex`, lines 664–670), realizing
`∂_{H, θ} ∘ Φ^* = Φ^* ∘ ∂_{H', θ'}`. -/
def cochainPullback {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    S'.cochainComplex ⟶ S.cochainComplex :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom
      ((Φ.toLieRinehartEquiv.pullbackEquiv n).toLinearMap))
    fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun P ↦ by
      have hd₁ := congrArg ModuleCat.Hom.hom (LieRinehartAlgebra.cochainComplex_d_succ
        ℝ C^∞⟮I, M; ℝ⟯ S.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯ n)
      have hd₂ := congrArg ModuleCat.Hom.hom (LieRinehartAlgebra.cochainComplex_d_succ
        ℝ C^∞⟮I, M; ℝ⟯ S'.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯ n)
      change (S.cochainComplex.d n (n + 1)).hom
          ((Φ.toLieRinehartEquiv.pullbackEquiv n) P) =
        (Φ.toLieRinehartEquiv.pullbackEquiv (n + 1))
          ((S'.cochainComplex.d n (n + 1)).hom P)
      exact (DFunLike.congr_fun hd₁ _).trans <|
        (Φ.toLieRinehartEquiv.deRhamDeriv_pullbackEquiv n P).trans <|
          congrArg (Φ.toLieRinehartEquiv.pullbackEquiv (n + 1))
            (DFunLike.congr_fun hd₂ P).symm

/-- Cochain isomorphism `S.cochainComplex ≅ S'.cochainComplex` induced by `Φ : S ⟶ S'` via
pullback along `Φ⁻¹`. -/
def cochainIso {S S' : ThetaATP I M} (Φ : S ⟶ S') : S.cochainComplex ≅ S'.cochainComplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := ModuleCat.ofHom ((Groupoid.inv Φ).toLieRinehartEquiv.pullbackEquiv n).toLinearMap
        inv := ModuleCat.ofHom (Φ.toLieRinehartEquiv.pullbackEquiv n).toLinearMap
        hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun P ↦ by
          let P' : S.cotangentLieAlgebroid.Sections [⋀^Fin n]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ := P
          change Φ.toLieRinehartEquiv.pullbackEquiv n
              ((Groupoid.inv Φ).toLieRinehartEquiv.pullbackEquiv n P') = P'
          refine AlternatingMap.ext fun w ↦ ?_
          rw [LieRinehartAlgebra.Equiv.pullbackEquiv_apply,
            LieRinehartAlgebra.Equiv.pullbackEquiv_apply]
          change P' ((Groupoid.inv Φ).toLieRinehartEquiv ∘ Φ.toLieRinehartEquiv ∘ w) = P' w
          refine congrArg P' (funext fun i ↦ ?_)
          dsimp only [Function.comp_def]
          let α := S.oneFormSectionsEquiv.symm (w i)
          have hw : w i = S.oneFormSectionsEquiv α :=
            (S.oneFormSectionsEquiv.apply_symm_apply _).symm
          rw [hw, toLieRinehartEquiv_oneFormSectionsEquiv, toLieRinehartEquiv_oneFormSectionsEquiv,
            Φ.groupoid_inv_apply_self]
        inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun Q ↦ by
          let Q' :
              S'.cotangentLieAlgebroid.Sections [⋀^Fin n]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ := Q
          change (Groupoid.inv Φ).toLieRinehartEquiv.pullbackEquiv n
              (Φ.toLieRinehartEquiv.pullbackEquiv n Q') = Q'
          refine AlternatingMap.ext fun w ↦ ?_
          rw [LieRinehartAlgebra.Equiv.pullbackEquiv_apply,
            LieRinehartAlgebra.Equiv.pullbackEquiv_apply]
          change Q' (Φ.toLieRinehartEquiv ∘ (Groupoid.inv Φ).toLieRinehartEquiv ∘ w) = Q' w
          refine congrArg Q' (funext fun i ↦ ?_)
          dsimp only [Function.comp_def]
          let α := S'.oneFormSectionsEquiv.symm (w i)
          have hw : w i = S'.oneFormSectionsEquiv α :=
            (S'.oneFormSectionsEquiv.apply_symm_apply _).symm
          rw [hw, toLieRinehartEquiv_oneFormSectionsEquiv, toLieRinehartEquiv_oneFormSectionsEquiv,
            Φ.apply_groupoid_inv] })
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      refine ModuleCat.hom_ext <| LinearMap.ext fun P ↦ ?_
      have hd₁ := congrArg ModuleCat.Hom.hom (LieRinehartAlgebra.cochainComplex_d_succ
        ℝ C^∞⟮I, M; ℝ⟯ S'.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯ i)
      have hd₂ := congrArg ModuleCat.Hom.hom (LieRinehartAlgebra.cochainComplex_d_succ
        ℝ C^∞⟮I, M; ℝ⟯ S.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯ i)
      change (S'.cochainComplex.d i (i + 1)).hom
          (((Groupoid.inv Φ).toLieRinehartEquiv.pullbackEquiv i) P) =
        ((Groupoid.inv Φ).toLieRinehartEquiv.pullbackEquiv (i + 1))
          ((S.cochainComplex.d i (i + 1)).hom P)
      exact (DFunLike.congr_fun hd₁ _).trans <|
        ((Groupoid.inv Φ).toLieRinehartEquiv.deRhamDeriv_pullbackEquiv i P).trans <|
          congrArg ((Groupoid.inv Φ).toLieRinehartEquiv.pullbackEquiv (i + 1))
            (DFunLike.congr_fun hd₂ P).symm

/-- **Corollary `cor:cohom`** (`Dyn_Twister_Theta.tex`, lines 654–673):
every morphism `Φ : S ⟶ S'` in `𝒯(M)` induces an isomorphism on `θ`-almost twisted Poisson
cohomology `S.cohomology n ≅ S'.cohomology n` in every degree `n`. -/
def cohomologyIso {S S' : ThetaATP I M} (Φ : S ⟶ S') (n : ℕ) :
    S.cohomology n ≅ S'.cohomology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℝ) (ComplexShape.up ℕ) n).mapIso Φ.cochainIso

/-- `cohomologyIso` sends the identity morphism to the identity isomorphism. -/
@[simp] theorem cohomologyIso_id (S : ThetaATP I M) (n : ℕ) :
    (𝟙 S : S ⟶ S).cohomologyIso n = Iso.refl _ := by
  have hch : (𝟙 S : S ⟶ S).cochainIso = Iso.refl S.cochainComplex := by
    ext k P
    let P' : S.cotangentLieAlgebroid.Sections [⋀^Fin k]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ := P
    change ((Groupoid.inv (𝟙 S : S ⟶ S)).toLieRinehartEquiv.pullbackEquiv k) P' = P'
    have hinv : Groupoid.inv (𝟙 S : S ⟶ S) = 𝟙 S := ThetaATPIso.ext fun _ ↦ rfl
    rw [hinv, toLieRinehartEquiv_id, LieRinehartAlgebra.Equiv.pullbackEquiv_refl]
  rw [cohomologyIso, hch, Functor.mapIso_refl]
  rfl

/-- `cohomologyIso` respects composition of morphisms in `𝒯(M)`. -/
@[simp] theorem cohomologyIso_comp {S₁ S₂ S₃ : ThetaATP I M}
    (Φ₁ : S₁ ⟶ S₂) (Φ₂ : S₂ ⟶ S₃) (n : ℕ) :
    (Φ₁ ≫ Φ₂).cohomologyIso n = Φ₁.cohomologyIso n ≪≫ Φ₂.cohomologyIso n := by
  have hch : (Φ₁ ≫ Φ₂).cochainIso = Φ₁.cochainIso ≪≫ Φ₂.cochainIso := by
    ext k P
    let P' : S₁.cotangentLieAlgebroid.Sections [⋀^Fin k]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ := P
    change ((Groupoid.inv (Φ₁ ≫ Φ₂)).toLieRinehartEquiv.pullbackEquiv k) P' =
      ((Groupoid.inv Φ₂).toLieRinehartEquiv.pullbackEquiv k)
        (((Groupoid.inv Φ₁).toLieRinehartEquiv.pullbackEquiv k) P')
    have hinv : Groupoid.inv (Φ₁ ≫ Φ₂) = Groupoid.inv Φ₂ ≫ Groupoid.inv Φ₁ :=
      ThetaATPIso.ext fun _ ↦ rfl
    have hcomp (s : S₃.cotangentLieAlgebroid.Sections) :
        (Groupoid.inv Φ₂ ≫ Groupoid.inv Φ₁).toLieRinehartEquiv s =
          (Groupoid.inv Φ₁).toLieRinehartEquiv ((Groupoid.inv Φ₂).toLieRinehartEquiv s) := by
      let α := S₃.oneFormSectionsEquiv.symm s
      have hs : s = S₃.oneFormSectionsEquiv α := (S₃.oneFormSectionsEquiv.apply_symm_apply s).symm
      rw [hs, toLieRinehartEquiv_oneFormSectionsEquiv, comp_apply,
        toLieRinehartEquiv_oneFormSectionsEquiv, toLieRinehartEquiv_oneFormSectionsEquiv]
    rw [hinv]
    refine AlternatingMap.ext fun w ↦ ?_
    rw [LieRinehartAlgebra.Equiv.pullbackEquiv_apply, LieRinehartAlgebra.Equiv.pullbackEquiv_apply,
      LieRinehartAlgebra.Equiv.pullbackEquiv_apply]
    change P' ((Groupoid.inv Φ₂ ≫ Groupoid.inv Φ₁).toLieRinehartEquiv ∘ w) =
      P' ((Groupoid.inv Φ₁).toLieRinehartEquiv ∘ (Groupoid.inv Φ₂).toLieRinehartEquiv ∘ w)
    exact congrArg P' (funext fun i ↦ hcomp (w i))
  rw [cohomologyIso, hch, Functor.mapIso_trans]
  rfl

/-- **Definition `def:Delta`** (`Dyn_Twister_Theta.tex`, lines 677–685): the classifying invariant
`Δ(Φ) = θ' - θ ∈ Z¹_dR(M)` associated to `Φ : (Λ, H, θ) ⟶ (Λ', H', θ')`. -/
def delta {S S' : ThetaATP I M} (_Φ : S ⟶ S') : closedForms I M 1 :=
  ⟨S'.leeForm - S.leeForm,
    Submodule.sub_mem _
      ((mem_closedForms I S'.leeForm).mpr ((SmoothForm.isClosed_def _).mp S'.isClosed_leeForm))
      ((mem_closedForms I S.leeForm).mpr ((SmoothForm.isClosed_def _).mp S.isClosed_leeForm))⟩

/-- Underlying smooth `1`-form of `Φ.delta` is `S'.leeForm - S.leeForm`. -/
@[simp] theorem delta_coe {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    (Φ.delta : SmoothForm I M ℝ 1) = S'.leeForm - S.leeForm := by rfl

/-- **Property `prop:Delta-functeur` (i)**: `Δ(Id) = 0`. -/
@[simp] theorem delta_id (S : ThetaATP I M) : (𝟙 S : S ⟶ S).delta = 0 :=
  Subtype.ext (sub_self S.leeForm)

/-- **Property `prop:Delta-functeur` (ii)**: `Δ(Φ₁ ≫ Φ₂) = Δ(Φ₂) + Δ(Φ₁)`
(where `Φ₁ ≫ Φ₂` corresponds to `Φ₂ ∘ Φ₁`). -/
@[simp] theorem delta_comp {S₁ S₂ S₃ : ThetaATP I M} (Φ₁ : S₁ ⟶ S₂) (Φ₂ : S₂ ⟶ S₃) :
    (Φ₁ ≫ Φ₂).delta = Φ₂.delta + Φ₁.delta := by
  ext x v
  change (S₃.leeForm - S₁.leeForm).1 x v =
    (S₃.leeForm - S₂.leeForm).1 x v + (S₂.leeForm - S₁.leeForm).1 x v
  have hsub (α β : SmoothForm I M ℝ 1) : (α - β).1 x v = α.1 x v - β.1 x v := rfl
  rw [hsub, hsub, hsub]
  ring

/-- **Property `prop:Delta-functeur` (iii)**: `Δ(Φ⁻¹) = -Δ(Φ)`. -/
theorem delta_inv {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    (Groupoid.inv Φ).delta = -Φ.delta := by
  ext x v
  change (S.leeForm - S'.leeForm).1 x v = -((S'.leeForm - S.leeForm).1 x v)
  have hsub (α β : SmoothForm I M ℝ 1) : (α - β).1 x v = α.1 x v - β.1 x v := rfl
  rw [hsub, hsub]
  ring

/-- `Δ` evaluated on `CategoryTheory.inv Φ`. -/
@[simp] theorem delta_category_inv {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    (CategoryTheory.inv Φ).delta = -Φ.delta := by
  rw [← Groupoid.inv_eq_inv]; exact delta_inv Φ

end ThetaATPIso

/-- **Property `prop:Delta-functeur`** (`Dyn_Twister_Theta.tex`, lines 688–698):
the classifying map `Δ` as a groupoid functor `𝒯(M) ⥤ SingleObj (Multiplicative Z¹_dR(M))`. -/
def deltaFunctor :
    ThetaATP I M ⥤ SingleObj (Multiplicative (closedForms I M 1)) :=
  SingleObj.differenceFunctor fun S : ThetaATP I M ↦
    Multiplicative.ofAdd
      ⟨S.leeForm,
        (mem_closedForms I S.leeForm).mpr ((SmoothForm.isClosed_def _).mp S.isClosed_leeForm)⟩

/-- Action of `deltaFunctor` on morphisms equals `Φ.delta`. -/
@[simp] theorem deltaFunctor_map {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    Multiplicative.toAdd ((deltaFunctor (I := I) (M := M)).map Φ) = Φ.delta := by
  ext x v
  change (⟨S'.leeForm,
      (mem_closedForms I S'.leeForm).mpr ((SmoothForm.isClosed_def _).mp S'.isClosed_leeForm)⟩ -
      ⟨S.leeForm,
        (mem_closedForms I S.leeForm).mpr ((SmoothForm.isClosed_def _).mp S.isClosed_leeForm)⟩ :
      closedForms I M 1).1.1 x v = _
  rfl

/-- **Remark (lines 704–713)**: the kernel subgroupoid `𝒯_fix = ker Δ ≤ 𝒯(M)` consisting of all
morphisms fixing the `1`-form `θ`. -/
def tfixSubgroupoid : Subgroupoid (ThetaATP I M) :=
  Subgroupoid.ker (deltaFunctor (I := I) (M := M))

/-- Membership in `𝒯_fix`: `Φ ∈ tfixSubgroupoid.arrows S S' ↔ Φ.delta = 0`. -/
@[simp] theorem mem_tfixSubgroupoid_iff {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    Φ ∈ (tfixSubgroupoid (I := I) (M := M)).arrows S S' ↔ Φ.delta = 0 := by
  rw [tfixSubgroupoid, Subgroupoid.mem_ker_iff]
  constructor
  · rintro ⟨h, hmap⟩
    have h' := congrArg Multiplicative.toAdd hmap
    rw [deltaFunctor_map] at h'
    rw [Subsingleton.elim h rfl, eqToHom_refl] at h'
    exact h'
  · intro h
    refine ⟨rfl, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [deltaFunctor_map, h, eqToHom_refl]
    rfl

/-- Membership in `𝒯_fix` in terms of Lee forms: `Φ ∈ 𝒯_fix ↔ S'.leeForm = S.leeForm`. -/
theorem mem_tfixSubgroupoid_iff_leeForm {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    Φ ∈ (tfixSubgroupoid (I := I) (M := M)).arrows S S' ↔ S'.leeForm = S.leeForm := by
  rw [mem_tfixSubgroupoid_iff, Subtype.ext_iff, ThetaATPIso.delta_coe,
    ZeroMemClass.coe_zero, sub_eq_zero]

/-- `𝒯_fix = ker Δ` is a normal subgroupoid of `𝒯(M)`. -/
theorem tfixSubgroupoid_isNormal : (tfixSubgroupoid (I := I) (M := M)).IsNormal :=
  Subgroupoid.ker_isNormal (deltaFunctor (I := I) (M := M))

/-- **Remark (line 709)**: the complementary family `𝒯_mod = Mor(𝒯(M)) \ 𝒯_fix` of morphisms
shifting `θ` (`Δ(Φ) ≠ 0`). -/
def IsTMod {S S' : ThetaATP I M} (Φ : S ⟶ S') : Prop :=
  Φ ∉ (tfixSubgroupoid (I := I) (M := M)).arrows S S'

/-- Characterization of `IsTMod Φ` as `Φ.delta ≠ 0`. -/
@[simp] theorem isTMod_iff {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    IsTMod Φ ↔ Φ.delta ≠ 0 :=
  not_congr (mem_tfixSubgroupoid_iff Φ)

/-- Characterization of `IsTMod Φ` as `S'.leeForm ≠ S.leeForm`. -/
theorem isTMod_iff_leeForm {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    IsTMod Φ ↔ S'.leeForm ≠ S.leeForm :=
  not_congr (mem_tfixSubgroupoid_iff_leeForm Φ)

/-- Characteristic kernel sub-module `K = ker(Λ♯ : Ω¹(M) → 𝔛¹(M))` of `S : ThetaATP I M`. -/
def ThetaATP.characteristicKernel (S : ThetaATP I M) :
    Submodule C^∞⟮I, M; ℝ⟯ (SmoothForm I M ℝ 1) :=
  LinearMap.ker S.isBivector.oneFormField

/-- Characteristic image sub-module `D = im(Λ♯ : Ω¹(M) → 𝔛¹(M))` of `S : ThetaATP I M`. -/
def ThetaATP.characteristicImage (S : ThetaATP I M) :
    Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  LinearMap.range S.isBivector.oneFormField

/-- Membership criterion for `S.characteristicKernel`. -/
@[simp] theorem ThetaATP.mem_characteristicKernel_iff (S : ThetaATP I M)
    (α : SmoothForm I M ℝ 1) :
    α ∈ S.characteristicKernel ↔ S.isBivector.oneFormField α = 0 := Iff.rfl

/-- Membership criterion for `S.characteristicImage`. -/
@[simp] theorem ThetaATP.mem_characteristicImage_iff (S : ThetaATP I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    X ∈ S.characteristicImage ↔ ∃ α : SmoothForm I M ℝ 1, S.isBivector.oneFormField α = X :=
  Iff.rfl

/-- Annihilator identity `ker(Λ♯) = (im(Λ♯))°` (`Dyn_Twister_Theta.tex`, lines 732–736). -/
theorem ThetaATP.characteristicKernel_eq_annihilator (S : ThetaATP I M)
    (α : SmoothForm I M ℝ 1) :
    α ∈ S.characteristicKernel ↔
      ∀ X ∈ S.characteristicImage, SmoothForm.evalVectorField α X = 0 := by
  constructor
  · intro hα X hX
    rw [S.mem_characteristicKernel_iff] at hα
    obtain ⟨β, rfl⟩ := hX
    have hsk := S.isBivector.oneFormPairing_skew β α
    ext x
    rw [SmoothForm.evalVectorField_apply, ← S.isBivector.oneFormPairing_apply, hsk,
      ContMDiffMap.coe_neg, Pi.neg_apply, S.isBivector.oneFormPairing_apply, hα,
      ContMDiffSection.coe_zero, Pi.zero_apply, map_zero, neg_zero, ContMDiffMap.coe_zero,
      Pi.zero_apply]
  · intro hann
    rw [S.mem_characteristicKernel_iff]
    ext x
    let b := Module.finBasis ℝ (TangentSpace I x)
    apply b.repr.injective
    ext i
    rw [ContMDiffSection.coe_zero, Pi.zero_apply, map_zero, Finsupp.zero_apply]
    obtain ⟨s, hs⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ∞ x (b.coord i).toContinuousLinearMap
    rw [ContMDiffSection.evalLinearMap_apply] at hs
    let β : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm s
    have hβ : SmoothForm.degreeOneEquiv β x = (b.coord i).toContinuousLinearMap := by
      dsimp only [β]; rw [LinearEquiv.apply_symm_apply, hs]
    have hzero := congrArg (· x) (hann (S.isBivector.oneFormField β) ⟨β, rfl⟩)
    have hsk := congrArg (· x) (S.isBivector.oneFormPairing_skew β α)
    rw [SmoothForm.evalVectorField_apply, ← S.isBivector.oneFormPairing_apply,
      ContMDiffMap.coe_zero, Pi.zero_apply] at hzero
    rw [hzero, ContMDiffMap.coe_neg, Pi.neg_apply, S.isBivector.oneFormPairing_apply, hβ] at hsk
    have hneg := neg_eq_zero.mp hsk.symm
    simpa only [ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap',
      b.coord_apply, ContMDiffSection.coe_zero, Pi.zero_apply] using hneg

/-- **Proposition `preservation_ancre` (part 1)**: every isomorphism `Φ : S ⟶ S'` in `𝒯(M)`
preserves the characteristic image `im (Λ')♯ = im Λ♯`. -/
theorem ThetaATPIso.characteristicImage_eq {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    S'.characteristicImage = S.characteristicImage := by
  ext X
  constructor
  · rintro ⟨β, rfl⟩
    refine ⟨Groupoid.inv Φ β, ?_⟩
    rw [← Φ.oneFormField_apply (Groupoid.inv Φ β), Φ.apply_groupoid_inv]
  · rintro ⟨α, rfl⟩
    exact ⟨Φ α, Φ.oneFormField_apply α⟩

/-- **Proposition `preservation_ancre` (part 2)**: every isomorphism `Φ : S ⟶ S'` in `𝒯(M)`
preserves the characteristic kernel `ker (Λ')♯ = ker Λ♯`. -/
theorem ThetaATPIso.characteristicKernel_eq {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    S'.characteristicKernel = S.characteristicKernel := by
  ext α
  rw [S'.characteristicKernel_eq_annihilator, S.characteristicKernel_eq_annihilator,
    Φ.characteristicImage_eq]

/-- **Proposition `preservation_ancre` (part 3)** (`Dyn_Twister_Theta.tex`, lines 716–743):
`Φ(ker Λ♯) = ker (Λ')♯ = ker Λ♯`. -/
theorem ThetaATPIso.map_characteristicKernel {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    Submodule.map (Φ.toLinearEquiv.toLinearMap) S.characteristicKernel =
      S.characteristicKernel := by
  ext α
  constructor
  · rintro ⟨κ, hκ, rfl⟩
    rw [← Φ.characteristicKernel_eq, S'.mem_characteristicKernel_iff, LinearEquiv.coe_toLinearMap,
      toLinearEquiv_apply, Φ.oneFormField_apply]
    exact hκ
  · intro hα
    refine ⟨Groupoid.inv Φ α, ?_, ?_⟩
    · change S.isBivector.oneFormField ((Groupoid.inv Φ) α) = 0
      rw [← Φ.oneFormField_apply (Groupoid.inv Φ α), Φ.apply_groupoid_inv]
      rw [← Φ.characteristicKernel_eq, S'.mem_characteristicKernel_iff] at hα
      exact hα
    · simp only [LinearEquiv.coe_toLinearMap, toLinearEquiv_apply, Φ.apply_groupoid_inv]

/-- Elementwise invariance `Φ α ∈ ker Λ♯ ↔ α ∈ ker Λ♯`. -/
theorem ThetaATPIso.mem_characteristicKernel_map_iff {S S' : ThetaATP I M}
    (Φ : S ⟶ S') (α : SmoothForm I M ℝ 1) :
    Φ α ∈ S.characteristicKernel ↔ α ∈ S.characteristicKernel := by
  conv_lhs =>
    rw [← Φ.characteristicKernel_eq, S'.mem_characteristicKernel_iff, Φ.oneFormField_apply]
  rw [S.mem_characteristicKernel_iff]

end GroupoidAndDelta

end Papers.arxiv_2608_09306
