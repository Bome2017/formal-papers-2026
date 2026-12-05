module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Plakosh, O. O. Pypka, "Dedekind
   Poisson Algebras over Arbitrary Fields", arXiv:2609.13767, https://arxiv.org/abs/2609.13767.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13767.SimultaneousSimilarity

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection

/-!
# Type (II) Isomorphism Theorem for Dedekind Poisson Algebras (Section 7)

Second part of Section 7 of *Dedekind Poisson Algebras over Arbitrary
Fields* (`arXiv:2609.13767`) by A. I. Plakosh and O. O. Pypka.

## Main declarations

- `Papers.arxiv_2609_13767.thm_isomorphism_typeII`,
  `Papers.arxiv_2609_13767.thm_isomorphism_typeII_sameUniverse`,
  `Papers.arxiv_2609_13767.thm_isomorphism_typeII_finrank`: isomorphism theorem for canonical
  Type (II) Dedekind Poisson algebras `P = E ⊕ Z ⊕ V ⊕ F c` over arbitrary fields and arbitrary
  dimensions, reducing Poisson isomorphism to matching idempotent presence (`E = 0 ↔ E' = 0`),
  equal dimension of $Z$, and simultaneous similarity of $(\beta, \omega)$ and
  $(\beta', \omega')$.
- `Papers.arxiv_2609_13767.thm_isomorphism_typeII_concrete`: isomorphism criterion on the
  concrete `TypeIISpace` carrier models.

## Source correspondence

From `dedekind_poisson_algebras.tex`:
- Theorem `\label{thm:isomorphism}` (Type (II)):
  `Papers.arxiv_2609_13767.thm_isomorphism_typeII`,
  `Papers.arxiv_2609_13767.thm_isomorphism_typeII_sameUniverse`,
  `Papers.arxiv_2609_13767.thm_isomorphism_typeII_finrank`,
  `Papers.arxiv_2609_13767.thm_isomorphism_typeII_concrete`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v₁ v₂ w₁ w₂ u₁ u₂
open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2609_13767

section Helpers

private theorem isComplOfDisjointSup {F P : Type*} [Field F] [AddCommGroup P]
    [Module F P] (U W : Submodule F P) (hUW : U ⊓ W = ⊥) :
    IsCompl (U.comap (U ⊔ W).subtype) (W.comap (U ⊔ W).subtype) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap] at hx
    have hxUW : (x : P) ∈ U ⊓ W := ⟨hx.1, hx.2⟩
    rw [hUW, Submodule.mem_bot] at hxUW
    exact Subtype.ext hxUW
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨x, hx⟩ _
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, w, hw, rfl⟩
    have hu' : (⟨u, Submodule.mem_sup_left hu⟩ : ↥(U ⊔ W)) ∈ U.comap (U ⊔ W).subtype := hu
    have hw' : (⟨w, Submodule.mem_sup_right hw⟩ : ↥(U ⊔ W)) ∈ W.comap (U ⊔ W).subtype := hw
    have hsum : (⟨u + w, hx⟩ : ↥(U ⊔ W)) =
        ⟨u, Submodule.mem_sup_left hu⟩ + ⟨w, Submodule.mem_sup_right hw⟩ := rfl
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hu') (Submodule.mem_sup_right hw')

private noncomputable def submoduleEquivComapSupLeft {F P : Type*} [Field F] [AddCommGroup P]
    [Module F P] (U W : Submodule F P) :
    U ≃ₗ[F] U.comap (U ⊔ W).subtype where
  toFun u := ⟨⟨u.1, Submodule.mem_sup_left u.2⟩, u.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def submoduleEquivComapSupRight {F P : Type*} [Field F] [AddCommGroup P]
    [Module F P] (U W : Submodule F P) :
    W ≃ₗ[F] W.comap (U ⊔ W).subtype where
  toFun w := ⟨⟨w.1, Submodule.mem_sup_right w.2⟩, w.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def supProdEquivOfDisjoint {F P : Type*} [Field F] [AddCommGroup P]
    [Module F P] (U W : Submodule F P) (hUW : U ⊓ W = ⊥) :
    (U × W) ≃ₗ[F] ↥(U ⊔ W) :=
  ((submoduleEquivComapSupLeft U W).prodCongr (submoduleEquivComapSupRight U W)).trans
    (Submodule.prodEquivOfIsCompl (U.comap (U ⊔ W).subtype) (W.comap (U ⊔ W).subtype)
      (isComplOfDisjointSup U W hUW))

private noncomputable def complementQuotientEquiv {F P : Type*} [Field F] [AddCommGroup P]
    [Module F P] (U W S : Submodule F P) (hinf : U ⊓ W = ⊥) (hsup : U ⊔ W = S) :
    U ≃ₗ[F] (↥S ⧸ W.comap S.subtype) := by
  let φ : U →ₗ[F] (↥S ⧸ W.comap S.subtype) :=
    { toFun := fun u ↦ Submodule.Quotient.mk ⟨(u : P), hsup ▸ Submodule.mem_sup_left u.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    change Submodule.Quotient.mk (⟨(u : P), _⟩ : S) = 0 at hu
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hu
    have hu_inf : (u : P) ∈ U ⊓ W := ⟨u.2, hu⟩
    rw [hinf, Submodule.mem_bot] at hu_inf
    exact Subtype.ext hu_inf
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hx' : x ∈ U ⊔ W := hsup ▸ hx
    rcases Submodule.mem_sup.mp hx' with ⟨u, hu, w, hw, rfl⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    symm
    change Submodule.Quotient.mk (⟨u + w, hx⟩ : S) =
      Submodule.Quotient.mk (⟨u, hsup ▸ Submodule.mem_sup_left hu⟩ : S)
    rw [Submodule.Quotient.eq]
    change (⟨u + w, hx⟩ - ⟨u, hsup ▸ Submodule.mem_sup_left hu⟩ : S) ∈ W.comap S.subtype
    rw [Submodule.mem_comap]
    simpa using hw
  exact LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

private theorem complementQuotientEquiv_apply {F P : Type*} [Field F] [AddCommGroup P]
    [Module F P] (U W S : Submodule F P) (hinf : U ⊓ W = ⊥) (hsup : U ⊔ W = S) (u : U) :
    complementQuotientEquiv U W S hinf hsup u =
      Submodule.Quotient.mk ⟨(u : P), hsup ▸ Submodule.mem_sup_left u.2⟩ := rfl

end Helpers

section TypeIIHelpers

private lemma typeII_iso_mp_lam
    {F : Type*} {P₁ : Type v₁} {P₂ : Type v₂} [Field F]
    [NonUnitalCommRing P₁] [Module F P₁] [IsScalarTower F P₁ P₁] [SMulCommClass F P₁ P₁]
    [NonUnitalCommRing P₂] [Module F P₂] [IsScalarTower F P₂ P₂] [SMulCommClass F P₂ P₂]
    {c₁ : P₁} {c₂ : P₂} (hc₁0 : c₁ ≠ 0)
    (hN2₁ : (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P₁)).map
      (SMulMemClass.subtype (nilSubalgebra F P₁)) = Submodule.span F {c₁})
    (hN2₂ : (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P₂)).map
      (SMulMemClass.subtype (nilSubalgebra F P₂)) = Submodule.span F {c₂})
    (f : P₁ ≃ₙₐ[F] P₂) :
    ∃ lam : Fˣ, f c₁ = (lam : F) • c₂ := by
  have hfc₁_mem : f c₁ ∈ Submodule.span F ({c₂} : Set P₂) := by
    have hc₁_sq : c₁ ∈ (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P₁)).map
        (SMulMemClass.subtype (nilSubalgebra F P₁)) :=
      hN2₁.symm ▸ Submodule.subset_span (Set.mem_singleton c₁)
    rcases Submodule.mem_map.mp hc₁_sq with ⟨u, hu, huc⟩
    have hN_map := nonUnitalAlgEquiv_map_nilIdealSubmodule f
    have hsub : ∀ x : nilSubalgebra F P₁, f (x : P₁) ∈ nilIdealSubmodule F P₂ := fun x ↦ by
      rw [← hN_map]; exact Submodule.mem_map.mpr ⟨x.1, x.2, rfl⟩
    let fN : nilSubalgebra F P₁ →ₙₐ[F] nilSubalgebra F P₂ :=
      { toFun := fun x ↦ ⟨f (x : P₁), hsub x⟩
        map_zero' := Subtype.ext (map_zero f)
        map_add' := fun a b ↦ Subtype.ext (map_add f a.1 b.1)
        map_smul' := fun r a ↦ Subtype.ext (map_smul f r a.1)
        map_mul' := fun a b ↦ Subtype.ext (map_mul f a.1 b.1) }
    have hsq_mem : ∀ w ∈ NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P₁),
        fN w ∈ NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P₂) := by
      intro w hw
      rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_def] at hw ⊢
      induction hw using Submodule.span_induction with
      | mem _ hm =>
        rcases hm with ⟨a, _, b, _, rfl⟩
        rw [map_mul]; exact NonAssocAlgebra.mul_mem_squareSubmodule (fN a) (fN b)
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
      | smul r x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ r ihx
    have hfN : f c₁ ∈ (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P₂)).map
        (SMulMemClass.subtype (nilSubalgebra F P₂)) := by
      refine Submodule.mem_map.mpr ⟨fN u, hsq_mem u hu, ?_⟩
      change f ((SMulMemClass.subtype (nilSubalgebra F P₁)) u) = f c₁; rw [huc]
    exact hN2₂ ▸ hfN
  rcases Submodule.mem_span_singleton.mp hfc₁_mem with ⟨lamVal, hlam_eq⟩
  have hlam0 : lamVal ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hlam_eq
    exact hc₁0 (f.injective (hlam_eq.symm.trans (map_zero f).symm))
  exact ⟨Units.mk0 lamVal hlam0, hlam_eq.symm⟩

private lemma typeII_iso_mp_Zrank
    {F : Type*} {P₁ : Type v₁} {P₂ : Type v₂} [Field F]
    [NonUnitalCommRing P₁] [Module F P₁] [IsScalarTower F P₁ P₁] [SMulCommClass F P₁ P₁]
    [NonUnitalCommRing P₂] [Module F P₂] [IsScalarTower F P₂ P₂] [SMulCommClass F P₂ P₂]
    {Z₁ : Submodule F P₁} {c₁ : P₁} {Z₂ : Submodule F P₂} {c₂ : P₂}
    (hZ₁_inf : Z₁ ⊓ Submodule.span F {c₁} = ⊥)
    (hZ₂_inf : Z₂ ⊓ Submodule.span F {c₂} = ⊥)
    (hA₁ : nilAnnihilatorSubmodule F P₁ = Z₁ ⊔ Submodule.span F {c₁})
    (hA₂ : nilAnnihilatorSubmodule F P₂ = Z₂ ⊔ Submodule.span F {c₂})
    (f : P₁ ≃ₙₐ[F] P₂) {lam : Fˣ} (hfc₁ : f c₁ = (lam : F) • c₂) :
    Cardinal.lift.{v₂} (Module.rank F Z₁) = Cardinal.lift.{v₁} (Module.rank F Z₂) := by
  let fLin : P₁ ≃ₗ[F] P₂ :=
    { toFun := f, invFun := f.symm, left_inv := f.left_inv, right_inv := f.right_inv,
      map_add' := map_add f, map_smul' := fun r x ↦ map_smul f r x }
  let fA : nilAnnihilatorSubmodule F P₁ ≃ₗ[F] nilAnnihilatorSubmodule F P₂ :=
    ((nilAnnihilatorSubmodule F P₁).equivMapOfInjective fLin.toLinearMap fLin.injective).trans
      (LinearEquiv.ofEq _ _ (nonUnitalAlgEquiv_map_nilAnnihilatorSubmodule f))
  have hC₁_map : ((Submodule.span F ({c₁} : Set P₁)).comap
      (nilAnnihilatorSubmodule F P₁).subtype).map fA.toLinearMap =
      (Submodule.span F ({c₂} : Set P₂)).comap (nilAnnihilatorSubmodule F P₂).subtype := by
    ext y; rw [Submodule.mem_map, Submodule.mem_comap]; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Submodule.mem_comap] at hx
      rcases Submodule.mem_span_singleton.mp hx with ⟨α, hα⟩
      have hx' : (x : P₁) = α • c₁ := hα.symm
      have hyc : (α * (lam : F)) • c₂ = ((fA x : nilAnnihilatorSubmodule F P₂) : P₂) := by
        change (α * (lam : F)) • c₂ = f (x : P₁)
        rw [hx', map_smul, hfc₁, smul_smul, mul_comm α (lam : F)]
      exact Submodule.mem_span_singleton.mpr ⟨α * (lam : F), hyc⟩
    · intro hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨γ, hγ⟩
      let x₀ : nilAnnihilatorSubmodule F P₁ :=
        ⟨(γ * (lam : F)⁻¹) • c₁, hA₁ ▸ Submodule.mem_sup_right
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c₁)))⟩
      refine ⟨x₀, Submodule.mem_comap.mpr
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c₁))), ?_⟩
      apply Subtype.ext
      change f ((γ * (lam : F)⁻¹) • c₁) = (y : P₂)
      rw [map_smul, hfc₁, smul_smul, mul_assoc, inv_mul_cancel₀ lam.ne_zero, mul_one, hγ]; rfl
  let qZ₁ := complementQuotientEquiv Z₁ (Submodule.span F {c₁}) (nilAnnihilatorSubmodule F P₁)
    hZ₁_inf hA₁.symm
  let qZ₂ := complementQuotientEquiv Z₂ (Submodule.span F {c₂}) (nilAnnihilatorSubmodule F P₂)
    hZ₂_inf hA₂.symm
  let qZ₁₂ := Submodule.Quotient.equiv
    ((Submodule.span F ({c₁} : Set P₁)).comap (nilAnnihilatorSubmodule F P₁).subtype)
    ((Submodule.span F ({c₂} : Set P₂)).comap (nilAnnihilatorSubmodule F P₂).subtype)
    fA hC₁_map
  exact Module.nonempty_linearEquiv_iff_lift_rank_eq.mp ⟨(qZ₁.trans qZ₁₂).trans qZ₂.symm⟩

private lemma typeII_iso_mp_sim
    {F : Type*} {P₁ : Type v₁} {P₂ : Type v₂} [Field F]
    [NonUnitalCommRing P₁] [Module F P₁] [IsScalarTower F P₁ P₁] [SMulCommClass F P₁ P₁]
    [NonUnitalCommRing P₂] [Module F P₂] [IsScalarTower F P₂ P₂] [SMulCommClass F P₂ P₂]
    {B₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁} {Z₁ V₁ : Submodule F P₁} {c₁ : P₁}
    {β₁ ω₁ : LinearMap.BilinForm F V₁}
    (hV₁_inf : V₁ ⊓ (Z₁ ⊔ Submodule.span F {c₁}) = ⊥)
    (hN₁ : nilIdealSubmodule F P₁ = V₁ ⊔ (Z₁ ⊔ Submodule.span F {c₁}))
    (hA₁ : nilAnnihilatorSubmodule F P₁ = Z₁ ⊔ Submodule.span F {c₁})
    (hVops₁ : ∀ u v : V₁, (u : P₁) * (v : P₁) = β₁ u v • c₁ ∧ B₁ (u : P₁) (v : P₁) = ω₁ u v • c₁)
    {B₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {Z₂ V₂ : Submodule F P₂} {c₂ : P₂}
    {β₂ ω₂ : LinearMap.BilinForm F V₂}
    (hc₂0 : c₂ ≠ 0) (hV₂_inf : V₂ ⊓ (Z₂ ⊔ Submodule.span F {c₂}) = ⊥)
    (hN₂ : nilIdealSubmodule F P₂ = V₂ ⊔ (Z₂ ⊔ Submodule.span F {c₂}))
    (hA₂ : nilAnnihilatorSubmodule F P₂ = Z₂ ⊔ Submodule.span F {c₂})
    (hVops₂ : ∀ u v : V₂, (u : P₂) * (v : P₂) = β₂ u v • c₂ ∧ B₂ (u : P₂) (v : P₂) = ω₂ u v • c₂)
    (hZops₂ : ∀ z ∈ Z₂, ∀ p : P₂, z * p = 0 ∧ B₂ z p = 0 ∧ B₂ p z = 0)
    (hcops₂ : ∀ p : P₂, c₂ * p = 0 ∧ B₂ c₂ p = 0 ∧ B₂ p c₂ = 0)
    (f : P₁ ≃ₙₐ[F] P₂) (hfB : LinearMap.IsNonUnitalPoissonAlgHom B₁ B₂ f.toNonUnitalAlgHom)
    {lam : Fˣ} (hfc₁ : f c₁ = (lam : F) • c₂) :
    SimultaneouslySimilar β₁ ω₁ β₂ ω₂ := by
  let fLin : P₁ ≃ₗ[F] P₂ :=
    { toFun := f, invFun := f.symm, left_inv := f.left_inv, right_inv := f.right_inv,
      map_add' := map_add f, map_smul' := fun r x ↦ map_smul f r x }
  let fN : nilIdealSubmodule F P₁ ≃ₗ[F] nilIdealSubmodule F P₂ :=
    ((nilIdealSubmodule F P₁).equivMapOfInjective fLin.toLinearMap fLin.injective).trans
      (LinearEquiv.ofEq _ _ (nonUnitalAlgEquiv_map_nilIdealSubmodule f))
  have hA_map : ((nilAnnihilatorSubmodule F P₁).comap
      (nilIdealSubmodule F P₁).subtype).map fN.toLinearMap =
      (nilAnnihilatorSubmodule F P₂).comap (nilIdealSubmodule F P₂).subtype := by
    have hAm := nonUnitalAlgEquiv_map_nilAnnihilatorSubmodule f
    ext y; rw [Submodule.mem_map, Submodule.mem_comap]; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Submodule.mem_comap] at hx
      change f (x : P₁) ∈ nilAnnihilatorSubmodule F P₂
      rw [← hAm]; exact Submodule.mem_map.mpr ⟨x.1, hx, rfl⟩
    · intro hy
      have hx : f.symm (y : P₂) ∈ nilAnnihilatorSubmodule F P₁ := by
        rcases Submodule.mem_map.mp (hAm.symm ▸ hy) with ⟨x, hx, hxy⟩
        have heqx : f.symm (y : P₂) = x := f.symm_apply_eq.mpr hxy.symm
        rwa [heqx]
      exact ⟨⟨f.symm (y : P₂), nilAnnihilatorSubmodule_le_nilIdealSubmodule hx⟩, hx,
        Subtype.ext (f.apply_symm_apply _)⟩
  let qV₁ := complementQuotientEquiv V₁ (nilAnnihilatorSubmodule F P₁) (nilIdealSubmodule F P₁)
    (hA₁.symm ▸ hV₁_inf) (by rw [hA₁, hN₁])
  let qV₂ := complementQuotientEquiv V₂ (nilAnnihilatorSubmodule F P₂) (nilIdealSubmodule F P₂)
    (hA₂.symm ▸ hV₂_inf) (by rw [hA₂, hN₂])
  let qV₁₂ := Submodule.Quotient.equiv
    ((nilAnnihilatorSubmodule F P₁).comap (nilIdealSubmodule F P₁).subtype)
    ((nilAnnihilatorSubmodule F P₂).comap (nilIdealSubmodule F P₂).subtype) fN hA_map
  let φ : V₁ ≃ₗ[F] V₂ := (qV₁.trans qV₁₂).trans qV₂.symm
  have hφ_mod : ∀ u : V₁, f (u : P₁) - (φ u : P₂) ∈ nilAnnihilatorSubmodule F P₂ := fun u ↦ by
    have hq : qV₂ (φ u) = qV₁₂ (qV₁ u) := by
      simp only [φ, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [complementQuotientEquiv_apply, complementQuotientEquiv_apply] at hq
    change Submodule.Quotient.mk ⟨(φ u : P₂), _⟩ = Submodule.Quotient.mk (fN ⟨(u : P₁), _⟩) at hq
    rw [Submodule.Quotient.eq] at hq
    have hmem := ((nilAnnihilatorSubmodule F P₂).comap (nilIdealSubmodule F P₂).subtype).neg_mem hq
    rw [Submodule.mem_comap] at hmem
    have hmem' : -((φ u : P₂) - f (u : P₁)) ∈ nilAnnihilatorSubmodule F P₂ := hmem
    rwa [neg_sub] at hmem'
  have hAnn₂_mul : ∀ a ∈ nilAnnihilatorSubmodule F P₂, ∀ p : P₂, a * p = 0 := fun a ha p ↦ by
    rw [hA₂] at ha
    rcases Submodule.mem_sup.mp ha with ⟨z, hz, cp, hcp, rfl⟩
    rcases Submodule.mem_span_singleton.mp hcp with ⟨γ, rfl⟩
    rw [add_mul, (hZops₂ z hz p).1, smul_mul_assoc, (hcops₂ p).1, smul_zero, add_zero]
  have hAnn₂_br : ∀ a ∈ nilAnnihilatorSubmodule F P₂, ∀ p : P₂,
      B₂ a p = 0 ∧ B₂ p a = 0 := fun a ha p ↦ by
    rw [hA₂] at ha
    rcases Submodule.mem_sup.mp ha with ⟨z, hz, cp, hcp, rfl⟩
    rcases Submodule.mem_span_singleton.mp hcp with ⟨γ, rfl⟩
    exact ⟨by simp [(hZops₂ z hz p).2.1, (hcops₂ p).2.1],
      by simp [(hZops₂ z hz p).2.2, (hcops₂ p).2.2]⟩
  refine ⟨φ, lam, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · have hfu : f (u : P₁) = (φ u : P₂) + (f (u : P₁) - (φ u : P₂)) := (add_sub_cancel _ _).symm
    have hfv : f (v : P₁) = (φ v : P₂) + (f (v : P₁) - (φ v : P₂)) := (add_sub_cancel _ _).symm
    have hmul₂ : f ((u : P₁) * (v : P₁)) = β₂ (φ u) (φ v) • c₂ := by
      rw [map_mul, hfu, hfv, add_mul, mul_add, mul_add,
        hAnn₂_mul _ (hφ_mod u) (φ v : P₂), hAnn₂_mul _ (hφ_mod u) (f (v : P₁) - (φ v : P₂)),
        mul_comm (φ u : P₂) (f (v : P₁) - (φ v : P₂)),
        hAnn₂_mul _ (hφ_mod v) (φ u : P₂), add_zero, add_zero, add_zero]
      exact (hVops₂ (φ u) (φ v)).1
    have hmul₁ : f ((u : P₁) * (v : P₁)) = ((lam : F) * β₁ u v) • c₂ := by
      rw [(hVops₁ u v).1, map_smul, hfc₁, smul_smul, mul_comm (β₁ u v) (lam : F)]
    have hdiff : (β₂ (φ u) (φ v) - (lam : F) * β₁ u v) • c₂ = 0 := by
      rw [sub_smul, ← hmul₂, ← hmul₁, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hc₂0)
  · have hfu : f (u : P₁) = (φ u : P₂) + (f (u : P₁) - (φ u : P₂)) := (add_sub_cancel _ _).symm
    have hfv : f (v : P₁) = (φ v : P₂) + (f (v : P₁) - (φ v : P₂)) := (add_sub_cancel _ _).symm
    have hbr₂ : f (B₁ (u : P₁) (v : P₁)) = ω₂ (φ u) (φ v) • c₂ := by
      rw [show f (B₁ (u : P₁) (v : P₁)) = B₂ (f (u : P₁)) (f (v : P₁)) from
        hfB (u : P₁) (v : P₁), hfu, hfv]
      simp only [map_add, LinearMap.add_apply, (hAnn₂_br _ (hφ_mod u) _).1,
        (hAnn₂_br _ (hφ_mod v) _).2, add_zero]
      exact (hVops₂ (φ u) (φ v)).2
    have hbr₁ : f (B₁ (u : P₁) (v : P₁)) = ((lam : F) * ω₁ u v) • c₂ := by
      rw [(hVops₁ u v).2, map_smul, hfc₁, smul_smul, mul_comm (ω₁ u v) (lam : F)]
    have hdiff : (ω₂ (φ u) (φ v) - (lam : F) * ω₁ u v) • c₂ = 0 := by
      rw [sub_smul, ← hbr₂, ← hbr₁, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hc₂0)

private lemma typeII_iso_E_orth {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
    [IsScalarTower F P P]
    {B : P →ₗ[F] P →ₗ[F] P} {E N₀ : Submodule F P}
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      (∀ x ∈ N₀, e * x = 0) ∧ (∀ p : P, B e p = 0 ∧ B p e = 0))
    (ep : E) {np : P} (hnp : np ∈ N₀) :
    (ep : P) * np = 0 ∧ B (ep : P) np = 0 ∧ B np (ep : P) = 0 := by
  rcases hE with rfl | ⟨e, _, _, rfl, heN, heB⟩
  · simp [(Submodule.mem_bot F).mp ep.2]
  · rcases Submodule.mem_span_singleton.mp ep.2 with ⟨α, hα⟩
    rw [← hα]
    exact ⟨by rw [smul_mul_assoc, heN np hnp, smul_zero],
      by rw [map_smul, LinearMap.smul_apply, (heB np).1, smul_zero],
      by rw [map_smul, (heB np).2, smul_zero]⟩

private lemma typeII_iso_E_br {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
    {B : P →ₗ[F] P →ₗ[F] P} {E N₀ : Submodule F P}
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      (∀ x ∈ N₀, e * x = 0) ∧ (∀ p : P, B e p = 0 ∧ B p e = 0))
    (ep₁ ep₂ : E) : B (ep₁ : P) (ep₂ : P) = 0 := by
  rcases hE with rfl | ⟨e, _, _, rfl, _, heB⟩
  · simp [(Submodule.mem_bot F).mp ep₁.2]
  · rcases Submodule.mem_span_singleton.mp ep₁.2 with ⟨α, hα⟩
    rw [← hα, map_smul, LinearMap.smul_apply, (heB ep₂.1).1, smul_zero]

private lemma typeII_iso_N_ops {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
    [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} {Z V : Submodule F P} {c : P} {β ω : LinearMap.BilinForm F V}
    (hVops : ∀ u v : V, (u : P) * (v : P) = β u v • c ∧ B (u : P) (v : P) = ω u v • c)
    (hZops : ∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0 ∧ B p z = 0)
    (hcops : ∀ p : P, c * p = 0 ∧ B c p = 0 ∧ B p c = 0)
    (v₁ v₂ : V) (z₁ z₂ : Z) (γ₁ γ₂ : F) :
    ((v₁ : P) + ((z₁ : P) + γ₁ • c)) * ((v₂ : P) + ((z₂ : P) + γ₂ • c)) = β v₁ v₂ • c ∧
      B ((v₁ : P) + ((z₁ : P) + γ₁ • c)) ((v₂ : P) + ((z₂ : P) + γ₂ • c)) = ω v₁ v₂ • c := by
  have hZ_r : ∀ (p : P) (z : Z), p * (z : P) = 0 := fun p z ↦
    mul_comm (z : P) p ▸ (hZops z.1 z.2 p).1
  have hc_r : ∀ p : P, p * c = 0 := fun p ↦ mul_comm c p ▸ (hcops p).1
  refine ⟨?_, ?_⟩
  · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (hZops z₁.1 z₁.2 _).1,
      (hcops _).1, hZ_r _ z₂, hc_r, smul_zero, add_zero]
    exact (hVops v₁ v₂).1
  · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      (hZops z₁.1 z₁.2 _).2.1, (hZops z₂.1 z₂.2 _).2.2, (hcops _).2.1, (hcops _).2.2,
      smul_zero, add_zero]
    exact (hVops v₁ v₂).2

private lemma typeII_iso_mpr_build
    {F : Type*} {P₁ : Type v₁} {P₂ : Type v₂} [Field F]
    [NonUnitalCommRing P₁] [Module F P₁] [IsScalarTower F P₁ P₁] [SMulCommClass F P₁ P₁]
    [NonUnitalCommRing P₂] [Module F P₂] [IsScalarTower F P₂ P₂] [SMulCommClass F P₂ P₂]
    {B₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁} {E₁ Z₁ V₁ : Submodule F P₁} {c₁ : P₁}
    {β₁ ω₁ : LinearMap.BilinForm F V₁}
    (hc₁0 : c₁ ≠ 0) (hZ₁_inf : Z₁ ⊓ Submodule.span F {c₁} = ⊥)
    (hV₁_inf : V₁ ⊓ (Z₁ ⊔ Submodule.span F {c₁}) = ⊥)
    (hcomp₁ : IsCompl E₁ (V₁ ⊔ (Z₁ ⊔ Submodule.span F {c₁})))
    (hE₁ : E₁ = ⊥ ∨ ∃ e : P₁, e ≠ 0 ∧ e * e = e ∧ E₁ = Submodule.span F {e} ∧
      (∀ x ∈ V₁ ⊔ (Z₁ ⊔ Submodule.span F {c₁}), e * x = 0) ∧
      (∀ p : P₁, B₁ e p = 0 ∧ B₁ p e = 0))
    (hVops₁ : ∀ u v : V₁, (u : P₁) * (v : P₁) = β₁ u v • c₁ ∧ B₁ (u : P₁) (v : P₁) = ω₁ u v • c₁)
    (hZops₁ : ∀ z ∈ Z₁, ∀ p : P₁, z * p = 0 ∧ B₁ z p = 0 ∧ B₁ p z = 0)
    (hcops₁ : ∀ p : P₁, c₁ * p = 0 ∧ B₁ c₁ p = 0 ∧ B₁ p c₁ = 0)
    {B₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {E₂ Z₂ V₂ : Submodule F P₂} {c₂ : P₂}
    {β₂ ω₂ : LinearMap.BilinForm F V₂}
    (hc₂0 : c₂ ≠ 0) (hZ₂_inf : Z₂ ⊓ Submodule.span F {c₂} = ⊥)
    (hV₂_inf : V₂ ⊓ (Z₂ ⊔ Submodule.span F {c₂}) = ⊥)
    (hcomp₂ : IsCompl E₂ (V₂ ⊔ (Z₂ ⊔ Submodule.span F {c₂})))
    (hE₂ : E₂ = ⊥ ∨ ∃ e : P₂, e ≠ 0 ∧ e * e = e ∧ E₂ = Submodule.span F {e} ∧
      (∀ x ∈ V₂ ⊔ (Z₂ ⊔ Submodule.span F {c₂}), e * x = 0) ∧
      (∀ p : P₂, B₂ e p = 0 ∧ B₂ p e = 0))
    (hVops₂ : ∀ u v : V₂, (u : P₂) * (v : P₂) = β₂ u v • c₂ ∧ B₂ (u : P₂) (v : P₂) = ω₂ u v • c₂)
    (hZops₂ : ∀ z ∈ Z₂, ∀ p : P₂, z * p = 0 ∧ B₂ z p = 0 ∧ B₂ p z = 0)
    (hcops₂ : ∀ p : P₂, c₂ * p = 0 ∧ B₂ c₂ p = 0 ∧ B₂ p c₂ = 0)
    (φ : V₁ ≃ₗ[F] V₂) (θ : Z₁ ≃ₗ[F] Z₂) (lam : Fˣ)
    (hβ_sim : ∀ u v : V₁, β₂ (φ u) (φ v) = (lam : F) * β₁ u v)
    (hω_sim : ∀ u v : V₁, ω₂ (φ u) (φ v) = (lam : F) * ω₁ u v)
    (φE : E₁ ≃ₗ[F] E₂)
    (hφE_mul : ∀ u v w : E₁,
      (w : P₁) = (u : P₁) * (v : P₁) → (φE u : P₂) * (φE v : P₂) = (φE w : P₂)) :
    ∃ e : P₁ ≃ₙₐ[F] P₂, LinearMap.IsNonUnitalPoissonAlgHom B₁ B₂ e.toNonUnitalAlgHom := by
  let decomp₁ : (E₁ × (V₁ × (Z₁ × Submodule.span F ({c₁} : Set P₁)))) ≃ₗ[F] P₁ :=
    ((LinearEquiv.refl F E₁).prodCongr
      (((LinearEquiv.refl F V₁).prodCongr
          (supProdEquivOfDisjoint Z₁ (Submodule.span F {c₁}) hZ₁_inf)).trans
        (supProdEquivOfDisjoint V₁ (Z₁ ⊔ Submodule.span F {c₁}) hV₁_inf))).trans
      (E₁.prodEquivOfIsCompl (V₁ ⊔ (Z₁ ⊔ Submodule.span F {c₁})) hcomp₁)
  let decomp₂ : (E₂ × (V₂ × (Z₂ × Submodule.span F ({c₂} : Set P₂)))) ≃ₗ[F] P₂ :=
    ((LinearEquiv.refl F E₂).prodCongr
      (((LinearEquiv.refl F V₂).prodCongr
          (supProdEquivOfDisjoint Z₂ (Submodule.span F {c₂}) hZ₂_inf)).trans
        (supProdEquivOfDisjoint V₂ (Z₂ ⊔ Submodule.span F {c₂}) hV₂_inf))).trans
      (E₂.prodEquivOfIsCompl (V₂ ⊔ (Z₂ ⊔ Submodule.span F {c₂})) hcomp₂)
  let φC : Submodule.span F ({c₁} : Set P₁) ≃ₗ[F] Submodule.span F ({c₂} : Set P₂) :=
    ((LinearEquiv.toSpanNonzeroSingleton F P₁ c₁ hc₁0).symm ≪≫ₗ
      LinearEquiv.smulOfNeZero F F (lam : F) lam.ne_zero) ≪≫ₗ
      LinearEquiv.toSpanNonzeroSingleton F P₂ c₂ hc₂0
  have hφC_smul : ∀ γ : F,
      (φC ⟨γ • c₁, Submodule.smul_mem _ γ (Submodule.subset_span (Set.mem_singleton c₁))⟩ : P₂) =
        ((lam : F) * γ) • c₂ := fun γ ↦ by
    change (φC (LinearEquiv.toSpanNonzeroSingleton F P₁ c₁ hc₁0 γ) : P₂) = ((lam : F) * γ) • c₂
    dsimp only [φC]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.smulOfNeZero_apply, LinearEquiv.toSpanNonzeroSingleton_apply, smul_eq_mul]
  let fLin : P₁ ≃ₗ[F] P₂ :=
    decomp₁.symm ≪≫ₗ (φE.prodCongr (φ.prodCongr (θ.prodCongr φC))) ≪≫ₗ decomp₂
  have hf_apply : ∀ (ep : E₁) (v : V₁) (z : Z₁) (γ : F),
      fLin ((ep : P₁) + ((v : P₁) + ((z : P₁) + γ • c₁))) =
        (φE ep : P₂) + ((φ v : P₂) + ((θ z : P₂) + ((lam : F) * γ) • c₂)) := by
    intro ep v z γ
    let cElem : Submodule.span F ({c₁} : Set P₁) :=
      ⟨γ • c₁, Submodule.smul_mem _ γ (Submodule.subset_span (Set.mem_singleton c₁))⟩
    have hin : decomp₁.symm ((ep : P₁) + ((v : P₁) + ((z : P₁) + (cElem : P₁)))) =
        (ep, (v, (z, cElem))) := decomp₁.symm_apply_eq.mpr rfl
    change fLin ((ep : P₁) + ((v : P₁) + ((z : P₁) + (cElem : P₁)))) = _
    simp only [fLin, LinearEquiv.trans_apply, hin, LinearEquiv.prodCongr_apply]
    change ((φE ep : P₂) + ((φ v : P₂) + ((θ z : P₂) + (φC cElem : P₂)))) = _
    rw [hφC_smul γ]
  have hdecomp_mem₁ : ∀ (v : V₁) (z : Z₁) (γ : F),
      (v : P₁) + ((z : P₁) + γ • c₁) ∈ V₁ ⊔ (Z₁ ⊔ Submodule.span F {c₁}) := fun v z γ ↦
    Submodule.add_mem _ (Submodule.mem_sup_left v.2) (Submodule.mem_sup_right
      (Submodule.add_mem _ (Submodule.mem_sup_left z.2) (Submodule.mem_sup_right
        (Submodule.smul_mem _ γ (Submodule.subset_span (Set.mem_singleton c₁))))))
  have hdecomp_mem₂ : ∀ (v : V₂) (z : Z₂) (γ : F),
      (v : P₂) + ((z : P₂) + γ • c₂) ∈ V₂ ⊔ (Z₂ ⊔ Submodule.span F {c₂}) := fun v z γ ↦
    Submodule.add_mem _ (Submodule.mem_sup_left v.2) (Submodule.mem_sup_right
      (Submodule.add_mem _ (Submodule.mem_sup_left z.2) (Submodule.mem_sup_right
        (Submodule.smul_mem _ γ (Submodule.subset_span (Set.mem_singleton c₂))))))
  have hunpack₁ : ∀ x : P₁, ∃ (ep : E₁) (v : V₁) (z : Z₁) (γ : F),
      x = (ep : P₁) + ((v : P₁) + ((z : P₁) + γ • c₁)) := fun x ↦ by
    obtain ⟨⟨ep, v, z, cElem⟩, hx⟩ := decomp₁.surjective x
    rcases Submodule.mem_span_singleton.mp cElem.2 with ⟨γ, hγ⟩
    refine ⟨ep, v, z, γ, ?_⟩
    rw [← hx]; change ((ep : P₁) + ((v : P₁) + ((z : P₁) + (cElem : P₁)))) = _; rw [hγ]
  let fAlg : P₁ ≃ₙₐ[F] P₂ :=
    { toFun := fLin, invFun := fLin.symm, left_inv := fLin.left_inv, right_inv := fLin.right_inv,
      map_add' := map_add fLin, map_smul' := map_smul fLin
      map_mul' := fun x y ↦ by
        obtain ⟨ep₁, v₁, z₁, γ₁, rfl⟩ := hunpack₁ x
        obtain ⟨ep₂, v₂, z₂, γ₂, rfl⟩ := hunpack₁ y
        let n₁ := (v₁ : P₁) + ((z₁ : P₁) + γ₁ • c₁)
        let n₂ := (v₂ : P₁) + ((z₂ : P₁) + γ₂ • c₁)
        let m₁ := (φ v₁ : P₂) + ((θ z₁ : P₂) + ((lam : F) * γ₁) • c₂)
        let m₂ := (φ v₂ : P₂) + ((θ z₂ : P₂) + ((lam : F) * γ₂) • c₂)
        have hmul₁ : ((ep₁ : P₁) + n₁) * ((ep₂ : P₁) + n₂) =
            (ep₁ : P₁) * (ep₂ : P₁) + β₁ v₁ v₂ • c₁ := by
          rw [add_mul (ep₁ : P₁) n₁ ((ep₂ : P₁) + n₂), mul_add (ep₁ : P₁) (ep₂ : P₁) n₂,
            mul_add n₁ (ep₂ : P₁) n₂, add_assoc,
            (typeII_iso_E_orth hE₁ ep₁ (hdecomp_mem₁ v₂ z₂ γ₂)).1, zero_add,
            mul_comm n₁ (ep₂ : P₁), (typeII_iso_E_orth hE₁ ep₂ (hdecomp_mem₁ v₁ z₁ γ₁)).1,
            zero_add, (typeII_iso_N_ops hVops₁ hZops₁ hcops₁ v₁ v₂ z₁ z₂ γ₁ γ₂).1]
        obtain ⟨ep₁₂, hep₁₂⟩ : ∃ ep₁₂ : E₁, (ep₁₂ : P₁) = (ep₁ : P₁) * (ep₂ : P₁) := by
          rcases hE₁ with rfl | ⟨e₁, _, hee₁, rfl, _⟩
          · exact ⟨0, by rw [(Submodule.mem_bot F).mp ep₁.2, zero_mul]; rfl⟩
          · rcases Submodule.mem_span_singleton.mp ep₁.2 with ⟨α, hα⟩
            rcases Submodule.mem_span_singleton.mp ep₂.2 with ⟨δ, hδ⟩
            exact ⟨⟨(α * δ) • e₁,
                Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₁))⟩,
              by rw [← hα, ← hδ, smul_mul_assoc, mul_smul_comm, hee₁, smul_smul]⟩
        have hmul₁' : ((ep₁ : P₁) + n₁) * ((ep₂ : P₁) + n₂) =
            (ep₁₂ : P₁) + (((0 : V₁) : P₁) + (((0 : Z₁) : P₁) + β₁ v₁ v₂ • c₁)) := by
          simpa [hep₁₂] using hmul₁
        rw [hmul₁', hf_apply ep₁₂ 0 0 (β₁ v₁ v₂), hf_apply ep₁ v₁ z₁ γ₁, hf_apply ep₂ v₂ z₂ γ₂]
        change (φE ep₁₂ : P₂) + (((φ 0 : V₂) : P₂) + (((θ 0 : Z₂) : P₂) +
            ((lam : F) * β₁ v₁ v₂) • c₂)) = ((φE ep₁ : P₂) + m₁) * ((φE ep₂ : P₂) + m₂)
        simp only [map_zero, Submodule.coe_zero, zero_add]
        rw [add_mul (φE ep₁ : P₂) m₁ ((φE ep₂ : P₂) + m₂),
          mul_add (φE ep₁ : P₂) (φE ep₂ : P₂) m₂, mul_add m₁ (φE ep₂ : P₂) m₂, add_assoc,
          (typeII_iso_E_orth hE₂ (φE ep₁) (hdecomp_mem₂ (φ v₂) (θ z₂) ((lam : F) * γ₂))).1,
          zero_add, mul_comm m₁ (φE ep₂ : P₂),
          (typeII_iso_E_orth hE₂ (φE ep₂) (hdecomp_mem₂ (φ v₁) (θ z₁) ((lam : F) * γ₁))).1,
          zero_add, (typeII_iso_N_ops hVops₂ hZops₂ hcops₂ (φ v₁) (φ v₂) (θ z₁) (θ z₂)
            ((lam : F) * γ₁) ((lam : F) * γ₂)).1, hβ_sim v₁ v₂, hφE_mul ep₁ ep₂ ep₁₂ hep₁₂] }
  refine ⟨fAlg, fun x y ↦ ?_⟩
  obtain ⟨ep₁, v₁, z₁, γ₁, rfl⟩ := hunpack₁ x
  obtain ⟨ep₂, v₂, z₂, γ₂, rfl⟩ := hunpack₁ y
  let n₁ := (v₁ : P₁) + ((z₁ : P₁) + γ₁ • c₁)
  let n₂ := (v₂ : P₁) + ((z₂ : P₁) + γ₂ • c₁)
  let m₁ := (φ v₁ : P₂) + ((θ z₁ : P₂) + ((lam : F) * γ₁) • c₂)
  let m₂ := (φ v₂ : P₂) + ((θ z₂ : P₂) + ((lam : F) * γ₂) • c₂)
  have hB₁_eq : B₁ ((ep₁ : P₁) + n₁) ((ep₂ : P₁) + n₂) =
      ((0 : E₁) : P₁) + (((0 : V₁) : P₁) + (((0 : Z₁) : P₁) + ω₁ v₁ v₂ • c₁)) := by
    rw [map_add B₁ (ep₁ : P₁) n₁, LinearMap.add_apply, map_add (B₁ (ep₁ : P₁)) (ep₂ : P₁) n₂,
      map_add (B₁ n₁) (ep₂ : P₁) n₂, typeII_iso_E_br hE₁ ep₁ ep₂,
      (typeII_iso_E_orth hE₁ ep₁ (hdecomp_mem₁ v₂ z₂ γ₂)).2.1,
      (typeII_iso_E_orth hE₁ ep₂ (hdecomp_mem₁ v₁ z₁ γ₁)).2.2, zero_add, zero_add, zero_add,
      (typeII_iso_N_ops hVops₁ hZops₁ hcops₁ v₁ v₂ z₁ z₂ γ₁ γ₂).2]
    simp only [Submodule.coe_zero, zero_add]
  have hB₂_eq : B₂ ((φE ep₁ : P₂) + m₁) ((φE ep₂ : P₂) + m₂) = ω₂ (φ v₁) (φ v₂) • c₂ := by
    rw [map_add B₂ (φE ep₁ : P₂) m₁, LinearMap.add_apply,
      map_add (B₂ (φE ep₁ : P₂)) (φE ep₂ : P₂) m₂, map_add (B₂ m₁) (φE ep₂ : P₂) m₂,
      typeII_iso_E_br hE₂ (φE ep₁) (φE ep₂),
      (typeII_iso_E_orth hE₂ (φE ep₁) (hdecomp_mem₂ (φ v₂) (θ z₂) ((lam : F) * γ₂))).2.1,
      (typeII_iso_E_orth hE₂ (φE ep₂) (hdecomp_mem₂ (φ v₁) (θ z₁) ((lam : F) * γ₁))).2.2,
      zero_add, zero_add, zero_add,
      (typeII_iso_N_ops hVops₂ hZops₂ hcops₂ (φ v₁) (φ v₂) (θ z₁) (θ z₂)
        ((lam : F) * γ₁) ((lam : F) * γ₂)).2]
  change fLin (B₁ ((ep₁ : P₁) + n₁) ((ep₂ : P₁) + n₂)) =
    B₂ (fLin ((ep₁ : P₁) + n₁)) (fLin ((ep₂ : P₁) + n₂))
  rw [hB₁_eq, hf_apply 0 0 0 (ω₁ v₁ v₂), hf_apply ep₁ v₁ z₁ γ₁, hf_apply ep₂ v₂ z₂ γ₂]
  change (φE 0 : P₂) + ((φ 0 : P₂) + ((θ 0 : P₂) + ((lam : F) * ω₁ v₁ v₂) • c₂)) =
    B₂ ((φE ep₁ : P₂) + m₁) ((φE ep₂ : P₂) + m₂)
  simp only [map_zero, Submodule.coe_zero, zero_add]
  rw [hB₂_eq, hω_sim v₁ v₂]

end TypeIIHelpers

section TypeII

variable {F : Type*} {P₁ : Type v₁} {P₂ : Type v₂} [Field F]
  [NonUnitalCommRing P₁] [Module F P₁] [IsScalarTower F P₁ P₁] [SMulCommClass F P₁ P₁]
  [NonUnitalCommRing P₂] [Module F P₂] [IsScalarTower F P₂ P₂] [SMulCommClass F P₂ P₂]

/-- **Isomorphism theorem for canonical Type (II) algebras**: two Type (II) Dedekind Poisson
algebras `P₁ = E₁ ⊕ Z₁ ⊕ V₁ ⊕ F c₁` and `P₂ = E₂ ⊕ Z₂ ⊕ V₂ ⊕ F c₂` over `F` are Poisson
isomorphic if and only if they agree on idempotent presence (`E₁ = ⊥ ↔ E₂ = ⊥`), `Z₁` and `Z₂`
have equal `F`-dimension, and the pairs of bilinear forms `(β₁, ω₁)` and `(β₂, ω₂)` are
simultaneously similar. -/
theorem thm_isomorphism_typeII
    {B₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁} {E₁ Z₁ V₁ : Submodule F P₁} {c₁ : P₁}
    {β₁ ω₁ : LinearMap.BilinForm F V₁}
    (hc₁0 : c₁ ≠ 0) (hZ₁_inf : Z₁ ⊓ Submodule.span F {c₁} = ⊥)
    (hV₁_inf : V₁ ⊓ (Z₁ ⊔ Submodule.span F {c₁}) = ⊥)
    (hcomp₁ : IsCompl E₁ (V₁ ⊔ (Z₁ ⊔ Submodule.span F {c₁})))
    [Nontrivial V₁]
    (hE₁ : E₁ = ⊥ ∨ ∃ e : P₁, e ≠ 0 ∧ e * e = e ∧ E₁ = Submodule.span F {e} ∧
      (∀ x ∈ V₁ ⊔ (Z₁ ⊔ Submodule.span F {c₁}), e * x = 0) ∧
      (∀ p : P₁, B₁ e p = 0 ∧ B₁ p e = 0))
    (hβ₁_aniso : ∀ v : V₁, v ≠ 0 → β₁ v v ≠ 0)
    (hVops₁ : ∀ u v : V₁, (u : P₁) * (v : P₁) = β₁ u v • c₁ ∧ B₁ (u : P₁) (v : P₁) = ω₁ u v • c₁)
    (hZops₁ : ∀ z ∈ Z₁, ∀ p : P₁, z * p = 0 ∧ B₁ z p = 0 ∧ B₁ p z = 0)
    (hcops₁ : ∀ p : P₁, c₁ * p = 0 ∧ B₁ c₁ p = 0 ∧ B₁ p c₁ = 0)
    {B₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {E₂ Z₂ V₂ : Submodule F P₂} {c₂ : P₂}
    {β₂ ω₂ : LinearMap.BilinForm F V₂}
    (hc₂0 : c₂ ≠ 0) (hZ₂_inf : Z₂ ⊓ Submodule.span F {c₂} = ⊥)
    (hV₂_inf : V₂ ⊓ (Z₂ ⊔ Submodule.span F {c₂}) = ⊥)
    (hcomp₂ : IsCompl E₂ (V₂ ⊔ (Z₂ ⊔ Submodule.span F {c₂})))
    [Nontrivial V₂]
    (hE₂ : E₂ = ⊥ ∨ ∃ e : P₂, e ≠ 0 ∧ e * e = e ∧ E₂ = Submodule.span F {e} ∧
      (∀ x ∈ V₂ ⊔ (Z₂ ⊔ Submodule.span F {c₂}), e * x = 0) ∧
      (∀ p : P₂, B₂ e p = 0 ∧ B₂ p e = 0))
    (hβ₂_aniso : ∀ v : V₂, v ≠ 0 → β₂ v v ≠ 0)
    (hVops₂ : ∀ u v : V₂, (u : P₂) * (v : P₂) = β₂ u v • c₂ ∧ B₂ (u : P₂) (v : P₂) = ω₂ u v • c₂)
    (hZops₂ : ∀ z ∈ Z₂, ∀ p : P₂, z * p = 0 ∧ B₂ z p = 0 ∧ B₂ p z = 0)
    (hcops₂ : ∀ p : P₂, c₂ * p = 0 ∧ B₂ c₂ p = 0 ∧ B₂ p c₂ = 0) :
    (∃ e : P₁ ≃ₙₐ[F] P₂, LinearMap.IsNonUnitalPoissonAlgHom B₁ B₂ e.toNonUnitalAlgHom) ↔
      (E₁ = ⊥ ↔ E₂ = ⊥) ∧
        Cardinal.lift.{v₂} (Module.rank F Z₁) = Cardinal.lift.{v₁} (Module.rank F Z₂) ∧
        SimultaneouslySimilar β₁ ω₁ β₂ ω₂ := by
  have hN₁ := nilIdealSubmodule_eq_of_isTypeII hcomp₁ hE₁ hVops₁ hZops₁ hcops₁
  have hN₂ := nilIdealSubmodule_eq_of_isTypeII hcomp₂ hE₂ hVops₂ hZops₂ hcops₂
  have hN2₁ := nilSquare_map_eq_span_of_isTypeII hcomp₁ hE₁ hβ₁_aniso hVops₁ hZops₁ hcops₁
  have hN2₂ := nilSquare_map_eq_span_of_isTypeII hcomp₂ hE₂ hβ₂_aniso hVops₂ hZops₂ hcops₂
  have hA₁ := nilAnnihilatorSubmodule_eq_of_isTypeII hc₁0 hcomp₁ hE₁ hβ₁_aniso hVops₁ hZops₁ hcops₁
  have hA₂ := nilAnnihilatorSubmodule_eq_of_isTypeII hc₂0 hcomp₂ hE₂ hβ₂_aniso hVops₂ hZops₂ hcops₂
  have hid₁ := exists_nonzero_idempotent_iff_of_isTypeII hcomp₁ hE₁ hVops₁ hZops₁ hcops₁
  have hid₂ := exists_nonzero_idempotent_iff_of_isTypeII hcomp₂ hE₂ hVops₂ hZops₂ hcops₂
  constructor
  · rintro ⟨f, hfB⟩
    have hEiff : E₁ = ⊥ ↔ E₂ = ⊥ := by
      have hid_equiv : (∃ e : P₁, e ≠ 0 ∧ e * e = e) ↔ ∃ e : P₂, e ≠ 0 ∧ e * e = e :=
        ⟨fun ⟨e, he0, hee⟩ ↦ ⟨f e, fun h ↦ he0 (f.injective (h.trans (map_zero f).symm)),
            by rw [← map_mul, hee]⟩,
         fun ⟨e, he0, hee⟩ ↦ ⟨f.symm e,
            fun h ↦ he0 (f.symm.injective (h.trans (map_zero f.symm).symm)),
            by rw [← map_mul, hee]⟩⟩
      rw [← not_iff_not]; exact hid₁.symm.trans (hid_equiv.trans hid₂)
    obtain ⟨lam, hfc₁⟩ := typeII_iso_mp_lam hc₁0 hN2₁ hN2₂ f
    exact ⟨hEiff, typeII_iso_mp_Zrank hZ₁_inf hZ₂_inf hA₁ hA₂ f hfc₁,
      typeII_iso_mp_sim hV₁_inf hN₁ hA₁ hVops₁ hc₂0 hV₂_inf hN₂ hA₂ hVops₂ hZops₂ hcops₂ f hfB hfc₁⟩
  · rintro ⟨hEiff, hrank, φ, lam, hβ_sim, hω_sim⟩
    obtain ⟨θ⟩ := Module.nonempty_linearEquiv_iff_lift_rank_eq.mpr hrank
    have hbuild := typeII_iso_mpr_build hc₁0 hZ₁_inf hV₁_inf hcomp₁ hE₁ hVops₁ hZops₁ hcops₁
      hc₂0 hZ₂_inf hV₂_inf hcomp₂ hE₂ hVops₂ hZops₂ hcops₂ φ θ lam hβ_sim hω_sim
    rcases hE₁ with rfl | ⟨e₁, he₁0, hee₁, rfl, _⟩
    · have hbot₂ : E₂ = ⊥ := hEiff.mp rfl
      subst hbot₂
      exact hbuild
        { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0,
          left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _,
          map_add' := fun _ _ ↦ Subsingleton.elim _ _,
          map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
        (fun _ _ _ _ ↦ by simp [Subsingleton.elim _ (0 : (⊥ : Submodule F P₂))])
    · rcases hE₂ with hbot₂ | ⟨e₂, he₂0, hee₂, rfl, _⟩
      · exfalso
        have hbot₁ : Submodule.span F ({e₁} : Set P₁) = ⊥ := hEiff.mpr hbot₂
        exact he₁0 ((Submodule.mem_bot F).mp (hbot₁ ▸ Submodule.subset_span (Set.mem_singleton e₁)))
      · let e₁Equiv := LinearEquiv.toSpanNonzeroSingleton F P₁ e₁ he₁0
        let e₂Equiv := LinearEquiv.toSpanNonzeroSingleton F P₂ e₂ he₂0
        let φE : Submodule.span F ({e₁} : Set P₁) ≃ₗ[F] Submodule.span F ({e₂} : Set P₂) :=
          e₁Equiv.symm ≪≫ₗ e₂Equiv
        refine hbuild φE fun u v w hw ↦ ?_
        obtain ⟨α, rfl⟩ := e₁Equiv.surjective u
        obtain ⟨γ, rfl⟩ := e₁Equiv.surjective v
        have hw' : (w : P₁) = (α * γ) • e₁ := by
          rw [hw, LinearEquiv.toSpanNonzeroSingleton_apply,
            LinearEquiv.toSpanNonzeroSingleton_apply, smul_mul_assoc, mul_smul_comm, hee₁,
            smul_smul]
        have hweq : w = e₁Equiv (α * γ) := Subtype.ext hw'
        subst hweq
        have hφ_apply : ∀ t : F, φE (e₁Equiv t) = e₂Equiv t := fun t ↦ by
          dsimp only [φE]; rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        rw [hφ_apply (α * γ), hφ_apply α, hφ_apply γ,
          LinearEquiv.toSpanNonzeroSingleton_apply, LinearEquiv.toSpanNonzeroSingleton_apply,
          LinearEquiv.toSpanNonzeroSingleton_apply, smul_mul_assoc, mul_smul_comm, hee₂, smul_smul]

/-- Finite-dimensional specialization of `thm_isomorphism_typeII` using `Module.finrank`. -/
theorem thm_isomorphism_typeII_finrank
    {B₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁} {E₁ Z₁ V₁ : Submodule F P₁} [Module.Finite F Z₁] {c₁ : P₁}
    {β₁ ω₁ : LinearMap.BilinForm F V₁}
    (hc₁0 : c₁ ≠ 0) (hZ₁_inf : Z₁ ⊓ Submodule.span F {c₁} = ⊥)
    (hV₁_inf : V₁ ⊓ (Z₁ ⊔ Submodule.span F {c₁}) = ⊥)
    (hcomp₁ : IsCompl E₁ (V₁ ⊔ (Z₁ ⊔ Submodule.span F {c₁})))
    [Nontrivial V₁]
    (hE₁ : E₁ = ⊥ ∨ ∃ e : P₁, e ≠ 0 ∧ e * e = e ∧ E₁ = Submodule.span F {e} ∧
      (∀ x ∈ V₁ ⊔ (Z₁ ⊔ Submodule.span F {c₁}), e * x = 0) ∧
      (∀ p : P₁, B₁ e p = 0 ∧ B₁ p e = 0))
    (hβ₁_aniso : ∀ v : V₁, v ≠ 0 → β₁ v v ≠ 0)
    (hVops₁ : ∀ u v : V₁, (u : P₁) * (v : P₁) = β₁ u v • c₁ ∧ B₁ (u : P₁) (v : P₁) = ω₁ u v • c₁)
    (hZops₁ : ∀ z ∈ Z₁, ∀ p : P₁, z * p = 0 ∧ B₁ z p = 0 ∧ B₁ p z = 0)
    (hcops₁ : ∀ p : P₁, c₁ * p = 0 ∧ B₁ c₁ p = 0 ∧ B₁ p c₁ = 0)
    {B₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {E₂ Z₂ V₂ : Submodule F P₂} [Module.Finite F Z₂] {c₂ : P₂}
    {β₂ ω₂ : LinearMap.BilinForm F V₂}
    (hc₂0 : c₂ ≠ 0) (hZ₂_inf : Z₂ ⊓ Submodule.span F {c₂} = ⊥)
    (hV₂_inf : V₂ ⊓ (Z₂ ⊔ Submodule.span F {c₂}) = ⊥)
    (hcomp₂ : IsCompl E₂ (V₂ ⊔ (Z₂ ⊔ Submodule.span F {c₂})))
    [Nontrivial V₂]
    (hE₂ : E₂ = ⊥ ∨ ∃ e : P₂, e ≠ 0 ∧ e * e = e ∧ E₂ = Submodule.span F {e} ∧
      (∀ x ∈ V₂ ⊔ (Z₂ ⊔ Submodule.span F {c₂}), e * x = 0) ∧
      (∀ p : P₂, B₂ e p = 0 ∧ B₂ p e = 0))
    (hβ₂_aniso : ∀ v : V₂, v ≠ 0 → β₂ v v ≠ 0)
    (hVops₂ : ∀ u v : V₂, (u : P₂) * (v : P₂) = β₂ u v • c₂ ∧ B₂ (u : P₂) (v : P₂) = ω₂ u v • c₂)
    (hZops₂ : ∀ z ∈ Z₂, ∀ p : P₂, z * p = 0 ∧ B₂ z p = 0 ∧ B₂ p z = 0)
    (hcops₂ : ∀ p : P₂, c₂ * p = 0 ∧ B₂ c₂ p = 0 ∧ B₂ p c₂ = 0) :
    (∃ e : P₁ ≃ₙₐ[F] P₂, LinearMap.IsNonUnitalPoissonAlgHom B₁ B₂ e.toNonUnitalAlgHom) ↔
      (E₁ = ⊥ ↔ E₂ = ⊥) ∧ Module.finrank F Z₁ = Module.finrank F Z₂ ∧
        SimultaneouslySimilar β₁ ω₁ β₂ ω₂ := by
  rw [thm_isomorphism_typeII hc₁0 hZ₁_inf hV₁_inf hcomp₁ hE₁ hβ₁_aniso hVops₁
    hZops₁ hcops₁ hc₂0 hZ₂_inf hV₂_inf hcomp₂ hE₂ hβ₂_aniso hVops₂ hZops₂ hcops₂,
    ← Module.nonempty_linearEquiv_iff_lift_rank_eq,
    FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq]

end TypeII

section TypeIISameUniverse

/-- Same-universe specialization of `thm_isomorphism_typeII` using unlifted `Module.rank`. -/
theorem thm_isomorphism_typeII_sameUniverse {F : Type*} {P₁ P₂ : Type u} [Field F]
    [NonUnitalCommRing P₁] [Module F P₁] [IsScalarTower F P₁ P₁] [SMulCommClass F P₁ P₁]
    [NonUnitalCommRing P₂] [Module F P₂] [IsScalarTower F P₂ P₂] [SMulCommClass F P₂ P₂]
    {B₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁} {E₁ Z₁ V₁ : Submodule F P₁} {c₁ : P₁}
    {β₁ ω₁ : LinearMap.BilinForm F V₁}
    (hc₁0 : c₁ ≠ 0) (hZ₁_inf : Z₁ ⊓ Submodule.span F {c₁} = ⊥)
    (hV₁_inf : V₁ ⊓ (Z₁ ⊔ Submodule.span F {c₁}) = ⊥)
    (hcomp₁ : IsCompl E₁ (V₁ ⊔ (Z₁ ⊔ Submodule.span F {c₁})))
    [Nontrivial V₁]
    (hE₁ : E₁ = ⊥ ∨ ∃ e : P₁, e ≠ 0 ∧ e * e = e ∧ E₁ = Submodule.span F {e} ∧
      (∀ x ∈ V₁ ⊔ (Z₁ ⊔ Submodule.span F {c₁}), e * x = 0) ∧
      (∀ p : P₁, B₁ e p = 0 ∧ B₁ p e = 0))
    (hβ₁_aniso : ∀ v : V₁, v ≠ 0 → β₁ v v ≠ 0)
    (hVops₁ : ∀ u v : V₁, (u : P₁) * (v : P₁) = β₁ u v • c₁ ∧ B₁ (u : P₁) (v : P₁) = ω₁ u v • c₁)
    (hZops₁ : ∀ z ∈ Z₁, ∀ p : P₁, z * p = 0 ∧ B₁ z p = 0 ∧ B₁ p z = 0)
    (hcops₁ : ∀ p : P₁, c₁ * p = 0 ∧ B₁ c₁ p = 0 ∧ B₁ p c₁ = 0)
    {B₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {E₂ Z₂ V₂ : Submodule F P₂} {c₂ : P₂}
    {β₂ ω₂ : LinearMap.BilinForm F V₂}
    (hc₂0 : c₂ ≠ 0) (hZ₂_inf : Z₂ ⊓ Submodule.span F {c₂} = ⊥)
    (hV₂_inf : V₂ ⊓ (Z₂ ⊔ Submodule.span F {c₂}) = ⊥)
    (hcomp₂ : IsCompl E₂ (V₂ ⊔ (Z₂ ⊔ Submodule.span F {c₂})))
    [Nontrivial V₂]
    (hE₂ : E₂ = ⊥ ∨ ∃ e : P₂, e ≠ 0 ∧ e * e = e ∧ E₂ = Submodule.span F {e} ∧
      (∀ x ∈ V₂ ⊔ (Z₂ ⊔ Submodule.span F {c₂}), e * x = 0) ∧
      (∀ p : P₂, B₂ e p = 0 ∧ B₂ p e = 0))
    (hβ₂_aniso : ∀ v : V₂, v ≠ 0 → β₂ v v ≠ 0)
    (hVops₂ : ∀ u v : V₂, (u : P₂) * (v : P₂) = β₂ u v • c₂ ∧ B₂ (u : P₂) (v : P₂) = ω₂ u v • c₂)
    (hZops₂ : ∀ z ∈ Z₂, ∀ p : P₂, z * p = 0 ∧ B₂ z p = 0 ∧ B₂ p z = 0)
    (hcops₂ : ∀ p : P₂, c₂ * p = 0 ∧ B₂ c₂ p = 0 ∧ B₂ p c₂ = 0) :
    (∃ e : P₁ ≃ₙₐ[F] P₂, LinearMap.IsNonUnitalPoissonAlgHom B₁ B₂ e.toNonUnitalAlgHom) ↔
      (E₁ = ⊥ ↔ E₂ = ⊥) ∧ Module.rank F Z₁ = Module.rank F Z₂ ∧
        SimultaneouslySimilar β₁ ω₁ β₂ ω₂ := by
  simpa using thm_isomorphism_typeII hc₁0 hZ₁_inf hV₁_inf hcomp₁ hE₁ hβ₁_aniso hVops₁
    hZops₁ hcops₁ hc₂0 hZ₂_inf hV₂_inf hcomp₂ hE₂ hβ₂_aniso hVops₂ hZops₂ hcops₂

end TypeIISameUniverse

section ConcreteTypeII

private noncomputable def typeIIIsoSubE (F : Type*) [Field F] (hasIdem : Bool) (Z V : Type*)
    [AddCommGroup Z] [Module F Z] [AddCommGroup V] [Module F V] :
    Submodule F (TypeIISpace F hasIdem Z V) where
  carrier := {x | x.zeroPart = 0 ∧ x.activePart = 0 ∧ x.squareCoeff = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, TypeIISpace.add_zeroPart, TypeIISpace.add_activePart,
      TypeIISpace.add_squareCoeff] at *; simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' r {x} hx := by
    simp only [Set.mem_ofPred_eq, TypeIISpace.smul_zeroPart, TypeIISpace.smul_activePart,
      TypeIISpace.smul_squareCoeff] at *; simp [hx.1, hx.2.1, hx.2.2]

private noncomputable def typeIIIsoSubZ (F : Type*) [Field F] (hasIdem : Bool) (Z V : Type*)
    [AddCommGroup Z] [Module F Z] [AddCommGroup V] [Module F V] :
    Submodule F (TypeIISpace F hasIdem Z V) where
  carrier := {x | x.idem = 0 ∧ x.activePart = 0 ∧ x.squareCoeff = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, TypeIISpace.add_idem, TypeIISpace.add_activePart,
      TypeIISpace.add_squareCoeff] at *; simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' r {x} hx := by
    simp only [Set.mem_ofPred_eq, TypeIISpace.smul_idem, TypeIISpace.smul_activePart,
      TypeIISpace.smul_squareCoeff] at *; simp [hx.1, hx.2.1, hx.2.2]

private noncomputable def typeIIIsoSubV (F : Type*) [Field F] (hasIdem : Bool) (Z V : Type*)
    [AddCommGroup Z] [Module F Z] [AddCommGroup V] [Module F V] :
    Submodule F (TypeIISpace F hasIdem Z V) where
  carrier := {x | x.idem = 0 ∧ x.zeroPart = 0 ∧ x.squareCoeff = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, TypeIISpace.add_idem, TypeIISpace.add_zeroPart,
      TypeIISpace.add_squareCoeff] at *; simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' r {x} hx := by
    simp only [Set.mem_ofPred_eq, TypeIISpace.smul_idem, TypeIISpace.smul_zeroPart,
      TypeIISpace.smul_squareCoeff] at *; simp [hx.1, hx.2.1, hx.2.2]

private lemma typeIISpace_iso_isCompl (F : Type*) [Field F] (hasIdem : Bool) (Z V : Type*)
    [AddCommGroup Z] [Module F Z] [AddCommGroup V] [Module F V] :
    IsCompl (typeIIIsoSubE F hasIdem Z V)
      (typeIIIsoSubV F hasIdem Z V ⊔
        (typeIIIsoSubZ F hasIdem Z V ⊔ Submodule.span F {⟨0, 0, 0, 1⟩})) := by
  let c : TypeIISpace F hasIdem Z V := ⟨0, 0, 0, 1⟩
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxE, hxN⟩
    rcases Submodule.mem_sup.mp hxN with ⟨vx, hvx, zc, hzc, hsum1⟩
    rcases Submodule.mem_sup.mp hzc with ⟨zx, hzx, cx, hcx, hsum2⟩
    rcases Submodule.mem_span_singleton.mp hcx with ⟨γ, rfl⟩
    rw [Submodule.mem_bot]
    have h1 : x.idem = 0 := by
      have hsum1' := congrArg TypeIISpace.idem hsum1
      have hsum2' := congrArg TypeIISpace.idem hsum2
      rw [TypeIISpace.add_idem, hvx.1, zero_add] at hsum1'
      rw [TypeIISpace.add_idem, hzx.1, TypeIISpace.smul_idem, zero_add] at hsum2'
      have hcid : ({ idem := 0, zeroPart := 0, activePart := 0, squareCoeff := 1 } :
          TypeIISpace F hasIdem Z V).idem = 0 := rfl
      rw [← hsum2', hcid, smul_zero] at hsum1'
      exact hsum1'.symm
    exact TypeIISpace.ext h1 hxE.1 hxE.2.1 hxE.2.2
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx_eq : x = ⟨x.idem, 0, 0, 0⟩ + (⟨0, 0, x.activePart, 0⟩ +
        (⟨0, x.zeroPart, 0, 0⟩ + x.squareCoeff • c)) :=
      TypeIISpace.ext (by simp [c]) (by simp [c]) (by simp [c]) (by simp [c])
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨rfl, rfl, rfl⟩)
      (Submodule.mem_sup_right (Submodule.add_mem _ (Submodule.mem_sup_left ⟨rfl, rfl, rfl⟩)
        (Submodule.mem_sup_right (Submodule.add_mem _ (Submodule.mem_sup_left ⟨rfl, rfl, rfl⟩)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_singleton c))))))))

private lemma typeIISpace_iso_E_spec (F : Type*) [Field F] (hasIdem : Bool) (Z V : Type*)
    [AddCommGroup Z] [Module F Z] [AddCommGroup V] [Module F V]
    (β ω : LinearMap.BilinForm F V) (hβ : β.IsSymm) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
    let c : TypeIISpace F hasIdem Z V := ⟨0, 0, 0, 1⟩
    (typeIIIsoSubE F hasIdem Z V = ⊥ ∨
      ∃ e : TypeIISpace F hasIdem Z V, e ≠ 0 ∧ e * e = e ∧
        typeIIIsoSubE F hasIdem Z V = Submodule.span F {e} ∧
        (∀ x ∈ typeIIIsoSubV F hasIdem Z V ⊔ (typeIIIsoSubZ F hasIdem Z V ⊔ Submodule.span F {c}),
          e * x = 0) ∧
        (∀ p : TypeIISpace F hasIdem Z V,
          typeIIBracket F hasIdem Z V ω e p = 0 ∧ typeIIBracket F hasIdem Z V ω p e = 0)) ∧
      (typeIIIsoSubE F hasIdem Z V = ⊥ ↔ hasIdem = false) := by
  let : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
  let c : TypeIISpace F hasIdem Z V := ⟨0, 0, 0, 1⟩
  cases hasIdem
  · have hbot : typeIIIsoSubE F false Z V = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
      exact TypeIISpace.ext (funext fun i ↦ Fin.elim0 i) hx.1 hx.2.1 hx.2.2
    exact ⟨Or.inl hbot, iff_of_true hbot rfl⟩
  · let e : TypeIISpace F true Z V := ⟨fun _ ↦ 1, 0, 0, 0⟩
    refine ⟨Or.inr ⟨e, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro h
      exact one_ne_zero (congrFun (congrArg TypeIISpace.idem h) ⟨0, by simp⟩)
    · change (⟨e.idem * e.idem, 0, 0, β e.activePart e.activePart⟩ :
          TypeIISpace F true Z V) = e
      exact TypeIISpace.ext (funext fun _ ↦ mul_one 1) rfl rfl (by simp [e])
    · refine le_antisymm ?_ ?_
      · intro x hx
        refine Submodule.mem_span_singleton.mpr ⟨x.idem ⟨0, by simp⟩, ?_⟩
        refine TypeIISpace.ext (funext fun i ↦ ?_) ?_ ?_ ?_
        · obtain ⟨j, hj⟩ := i
          simp only [↓reduceIte] at hj
          have hj0 : j = 0 := by omega
          subst hj0; simp [e]
        · simpa [e] using hx.1.symm
        · simpa [e] using hx.2.1.symm
        · simpa [e] using hx.2.2.symm
      · rw [Submodule.span_le, Set.singleton_subset_iff]; exact ⟨rfl, rfl, rfl⟩
    · intro x hx
      rcases Submodule.mem_sup.mp hx with ⟨vx, hvx, zc, hzc, rfl⟩
      rcases Submodule.mem_sup.mp hzc with ⟨zx, hzx, cx, hcx, rfl⟩
      rcases Submodule.mem_span_singleton.mp hcx with ⟨γ, rfl⟩
      change (⟨e.idem * (vx.idem + (zx.idem + (γ • c).idem)), 0, 0,
          β e.activePart (vx.activePart + (zx.activePart + (γ • c).activePart))⟩ :
          TypeIISpace F true Z V) = 0
      exact TypeIISpace.ext (funext fun i ↦ by simp [hvx.1, hzx.1, c]) rfl rfl (by simp [e])
    · intro p
      exact ⟨TypeIISpace.ext rfl rfl rfl (by simp [e]),
        TypeIISpace.ext rfl rfl rfl (by simp [e])⟩
    · simp only [Bool.true_eq_false, iff_false]
      intro hbot
      have heE : e ∈ typeIIIsoSubE F true Z V := ⟨rfl, rfl, rfl⟩
      rw [hbot, Submodule.mem_bot] at heE
      exact one_ne_zero (congrFun (congrArg TypeIISpace.idem heE) ⟨0, by simp⟩)

private lemma typeIISpace_submodules_spec (F : Type*) [Field F] (hasIdem : Bool) (Z V : Type*)
    [AddCommGroup Z] [Module F Z] [AddCommGroup V] [Module F V] [Nontrivial V]
    (β ω : LinearMap.BilinForm F V) (hβ : β.IsSymm) (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
    ∃ (E Zsub Vsub : Submodule F (TypeIISpace F hasIdem Z V)) (c : TypeIISpace F hasIdem Z V)
      (β' ω' : LinearMap.BilinForm F Vsub),
      c ≠ 0 ∧
      Zsub ⊓ Submodule.span F {c} = ⊥ ∧
      Vsub ⊓ (Zsub ⊔ Submodule.span F {c}) = ⊥ ∧
      IsCompl E (Vsub ⊔ (Zsub ⊔ Submodule.span F {c})) ∧
      Nontrivial Vsub ∧
      (E = ⊥ ∨ ∃ e : TypeIISpace F hasIdem Z V, e ≠ 0 ∧ e * e = e ∧
        E = Submodule.span F {e} ∧
        (∀ x ∈ Vsub ⊔ (Zsub ⊔ Submodule.span F {c}), e * x = 0) ∧
        (∀ p : TypeIISpace F hasIdem Z V,
          typeIIBracket F hasIdem Z V ω e p = 0 ∧ typeIIBracket F hasIdem Z V ω p e = 0)) ∧
      (∀ v : Vsub, v ≠ 0 → β' v v ≠ 0) ∧
      (∀ u v : Vsub, (u : TypeIISpace F hasIdem Z V) * (v : TypeIISpace F hasIdem Z V) =
          β' u v • c ∧
        typeIIBracket F hasIdem Z V ω u v = ω' u v • c) ∧
      (∀ z ∈ Zsub, ∀ p : TypeIISpace F hasIdem Z V,
        z * p = 0 ∧ typeIIBracket F hasIdem Z V ω z p = 0 ∧
          typeIIBracket F hasIdem Z V ω p z = 0) ∧
      (∀ p : TypeIISpace F hasIdem Z V,
        c * p = 0 ∧ typeIIBracket F hasIdem Z V ω c p = 0 ∧
          typeIIBracket F hasIdem Z V ω p c = 0) ∧
      (E = ⊥ ↔ hasIdem = false) ∧
      Nonempty (Z ≃ₗ[F] Zsub) ∧
      (∃ eV : V ≃ₗ[F] Vsub,
        (∀ u v : V, β' (eV u) (eV v) = β u v) ∧
        (∀ u v : V, ω' (eV u) (eV v) = ω u v)) := by
  let : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
  let E := typeIIIsoSubE F hasIdem Z V
  let Zsub := typeIIIsoSubZ F hasIdem Z V
  let Vsub := typeIIIsoSubV F hasIdem Z V
  let c : TypeIISpace F hasIdem Z V := ⟨0, 0, 0, 1⟩
  have hc0 : c ≠ 0 := fun h ↦ one_ne_zero (congrArg TypeIISpace.squareCoeff h)
  let embZ : Z ≃ₗ[F] Zsub :=
    { toFun := fun z ↦ ⟨⟨0, z, 0, 0⟩, rfl, rfl, rfl⟩
      invFun := fun x ↦ x.1.zeroPart
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx1, hx2, hx3⟩ ↦
        Subtype.ext (TypeIISpace.ext hx1.symm rfl hx2.symm hx3.symm)
      map_add' := fun _ _ ↦ Subtype.ext (TypeIISpace.ext (add_zero 0).symm rfl
        (add_zero 0).symm (add_zero 0).symm)
      map_smul' := fun r _ ↦ Subtype.ext (TypeIISpace.ext (smul_zero r).symm rfl
        (smul_zero r).symm (smul_zero r).symm) }
  let embV : V ≃ₗ[F] Vsub :=
    { toFun := fun v ↦ ⟨⟨0, 0, v, 0⟩, rfl, rfl, rfl⟩
      invFun := fun x ↦ x.1.activePart
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx1, hx2, hx3⟩ ↦
        Subtype.ext (TypeIISpace.ext hx1.symm hx2.symm rfl hx3.symm)
      map_add' := fun _ _ ↦ Subtype.ext (TypeIISpace.ext (add_zero 0).symm (add_zero 0).symm rfl
        (add_zero 0).symm)
      map_smul' := fun r _ ↦ Subtype.ext (TypeIISpace.ext (smul_zero r).symm (smul_zero r).symm rfl
        (smul_zero r).symm) }
  let β' : LinearMap.BilinForm F Vsub := β.comp embV.symm.toLinearMap embV.symm.toLinearMap
  let ω' : LinearMap.BilinForm F Vsub := ω.comp embV.symm.toLinearMap embV.symm.toLinearMap
  have hEspec := typeIISpace_iso_E_spec F hasIdem Z V β ω hβ
  refine ⟨E, Zsub, Vsub, c, β', ω', hc0, ?_, ?_, typeIISpace_iso_isCompl F hasIdem Z V, ?_,
    hEspec.1, ?_, ?_, ?_, ?_, hEspec.2, ⟨embZ⟩, embV, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxZ, hxC⟩
    rcases Submodule.mem_span_singleton.mp hxC with ⟨γ, rfl⟩
    rw [Submodule.mem_bot]
    have hγ : γ = 0 := by simpa [c] using hxZ.2.2
    simp [hγ]
  · rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxV, hxZC⟩
    rcases Submodule.mem_sup.mp hxZC with ⟨z, hz, cp, hcp, hsum⟩
    rcases Submodule.mem_span_singleton.mp hcp with ⟨γ, rfl⟩
    rw [Submodule.mem_bot]
    have h3 : x.activePart = 0 := by
      have := congrArg TypeIISpace.activePart hsum
      simpa [hz.2.1, c] using this.symm
    exact TypeIISpace.ext hxV.1 hxV.2.1 h3 hxV.2.2
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨⟨embV v, 0, fun h ↦ hv (embV.injective (by simpa using h))⟩⟩
  · intro u hu0
    apply hβ_aniso u.1.activePart
    intro hact
    apply hu0
    exact Subtype.ext (TypeIISpace.ext u.2.1 u.2.2.1 hact u.2.2.2)
  · intro u v
    refine ⟨?_, ?_⟩
    · change (⟨u.1.idem * v.1.idem, 0, 0, β u.1.activePart v.1.activePart⟩ :
          TypeIISpace F hasIdem Z V) = β u.1.activePart v.1.activePart • c
      refine TypeIISpace.ext ?_ ?_ ?_ ?_ <;> simp [u.2.1, c]
    · refine TypeIISpace.ext ?_ ?_ ?_ ?_ <;> simp [c, ω', embV]
  · intro z hz p
    refine ⟨?_, TypeIISpace.ext rfl rfl rfl (by simp [hz.2.1]),
      TypeIISpace.ext rfl rfl rfl (by simp [hz.2.1])⟩
    change (⟨z.idem * p.idem, 0, 0, β z.activePart p.activePart⟩ :
        TypeIISpace F hasIdem Z V) = 0
    exact TypeIISpace.ext (funext fun i ↦ by simp [hz.1]) rfl rfl (by simp [hz.2.1])
  · intro p
    refine ⟨?_, TypeIISpace.ext rfl rfl rfl (by simp [c]),
      TypeIISpace.ext rfl rfl rfl (by simp [c])⟩
    change (⟨c.idem * p.idem, 0, 0, β c.activePart p.activePart⟩ :
        TypeIISpace F hasIdem Z V) = 0
    exact TypeIISpace.ext (funext fun i ↦ by simp [c]) rfl rfl (by simp [c])

/-- Isomorphism theorem on concrete `TypeIISpace` models: `(TypeIISpace F hasIdem₁ Z₁ V₁,
typeIIMul β₁, typeIIBracket ω₁)` and `(TypeIISpace F hasIdem₂ Z₂ V₂, typeIIMul β₂,
typeIIBracket ω₂)` (in particular for alternating `ω₁, ω₂`) are Poisson isomorphic if and only if
`hasIdem₁ = hasIdem₂`, `Z₁` and `Z₂` have equal `F`-dimension, and `(β₁, ω₁)` is simultaneously
similar to `(β₂, ω₂)`. -/
theorem thm_isomorphism_typeII_concrete (F : Type*) [Field F]
    (hasIdem₁ hasIdem₂ : Bool)
    (Z₁ : Type w₁) (V₁ : Type u₁) [AddCommGroup Z₁] [Module F Z₁]
    [AddCommGroup V₁] [Module F V₁] [Nontrivial V₁]
    (Z₂ : Type w₂) (V₂ : Type u₂) [AddCommGroup Z₂] [Module F Z₂]
    [AddCommGroup V₂] [Module F V₂] [Nontrivial V₂]
    (β₁ ω₁ : LinearMap.BilinForm F V₁) (hβ₁ : β₁.IsSymm)
    (hβ₁_aniso : ∀ v : V₁, v ≠ 0 → β₁ v v ≠ 0)
    (β₂ ω₂ : LinearMap.BilinForm F V₂) (hβ₂ : β₂.IsSymm)
    (hβ₂_aniso : ∀ v : V₂, v ≠ 0 → β₂ v v ≠ 0) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem₁ Z₁ V₁) := typeIIMul F hasIdem₁ Z₁ V₁ β₁ hβ₁
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem₂ Z₂ V₂) := typeIIMul F hasIdem₂ Z₂ V₂ β₂ hβ₂
    (∃ e : TypeIISpace F hasIdem₁ Z₁ V₁ ≃ₙₐ[F] TypeIISpace F hasIdem₂ Z₂ V₂,
      LinearMap.IsNonUnitalPoissonAlgHom
        (typeIIBracket F hasIdem₁ Z₁ V₁ ω₁) (typeIIBracket F hasIdem₂ Z₂ V₂ ω₂)
        e.toNonUnitalAlgHom) ↔
      hasIdem₁ = hasIdem₂ ∧
        Cardinal.lift.{w₂} (Module.rank F Z₁) = Cardinal.lift.{w₁} (Module.rank F Z₂) ∧
        SimultaneouslySimilar β₁ ω₁ β₂ ω₂ := by
  let : NonUnitalCommRing (TypeIISpace F hasIdem₁ Z₁ V₁) := typeIIMul F hasIdem₁ Z₁ V₁ β₁ hβ₁
  let : NonUnitalCommRing (TypeIISpace F hasIdem₂ Z₂ V₂) := typeIIMul F hasIdem₂ Z₂ V₂ β₂ hβ₂
  have : IsScalarTower F (TypeIISpace F hasIdem₁ Z₁ V₁) (TypeIISpace F hasIdem₁ Z₁ V₁) :=
    typeIIMul_isScalarTower F hasIdem₁ Z₁ V₁ β₁ hβ₁
  have : SMulCommClass F (TypeIISpace F hasIdem₁ Z₁ V₁) (TypeIISpace F hasIdem₁ Z₁ V₁) :=
    typeIIMul_smulCommClass F hasIdem₁ Z₁ V₁ β₁ hβ₁
  have : IsScalarTower F (TypeIISpace F hasIdem₂ Z₂ V₂) (TypeIISpace F hasIdem₂ Z₂ V₂) :=
    typeIIMul_isScalarTower F hasIdem₂ Z₂ V₂ β₂ hβ₂
  have : SMulCommClass F (TypeIISpace F hasIdem₂ Z₂ V₂) (TypeIISpace F hasIdem₂ Z₂ V₂) :=
    typeIIMul_smulCommClass F hasIdem₂ Z₂ V₂ β₂ hβ₂
  rcases typeIISpace_submodules_spec F hasIdem₁ Z₁ V₁ β₁ ω₁ hβ₁ hβ₁_aniso with
    ⟨E₁, Zsub₁, Vsub₁, c₁, β₁', ω₁', hc₁0, hZ₁_inf, hV₁_inf, hcomp₁, _, hE₁, hβ₁',
      hVops₁, hZops₁, hcops₁, hE₁_iff, ⟨eZ₁⟩, eV₁, heV₁β, heV₁ω⟩
  rcases typeIISpace_submodules_spec F hasIdem₂ Z₂ V₂ β₂ ω₂ hβ₂ hβ₂_aniso with
    ⟨E₂, Zsub₂, Vsub₂, c₂, β₂', ω₂', hc₂0, hZ₂_inf, hV₂_inf, hcomp₂, _, hE₂, hβ₂',
      hVops₂, hZops₂, hcops₂, hE₂_iff, ⟨eZ₂⟩, eV₂, heV₂β, heV₂ω⟩
  have hmain := thm_isomorphism_typeII hc₁0 hZ₁_inf hV₁_inf hcomp₁ hE₁ hβ₁'
    hVops₁ hZops₁ hcops₁ hc₂0 hZ₂_inf hV₂_inf hcomp₂ hE₂ hβ₂' hVops₂ hZops₂ hcops₂
  have hId : (E₁ = ⊥ ↔ E₂ = ⊥) ↔ hasIdem₁ = hasIdem₂ := by
    rw [hE₁_iff, hE₂_iff]
    cases hasIdem₁ <;> cases hasIdem₂ <;> simp
  have hSim : SimultaneouslySimilar β₁' ω₁' β₂' ω₂' ↔ SimultaneouslySimilar β₁ ω₁ β₂ ω₂ := by
    constructor
    · rintro ⟨φ', lam, hβ', hω'⟩
      refine ⟨(eV₁.trans φ').trans eV₂.symm, lam, fun u v ↦ ?_, fun u v ↦ ?_⟩
      · simp only [LinearEquiv.trans_apply]
        rw [← heV₂β (eV₂.symm (φ' (eV₁ u))) (eV₂.symm (φ' (eV₁ v))),
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hβ', heV₁β]
      · simp only [LinearEquiv.trans_apply]
        rw [← heV₂ω (eV₂.symm (φ' (eV₁ u))) (eV₂.symm (φ' (eV₁ v))),
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hω', heV₁ω]
    · rintro ⟨φ, lam, hβ, hω⟩
      refine ⟨(eV₁.symm.trans φ).trans eV₂, lam, fun u v ↦ ?_, fun u v ↦ ?_⟩
      · simp only [LinearEquiv.trans_apply]
        rw [heV₂β, hβ, ← heV₁β, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      · simp only [LinearEquiv.trans_apply]
        rw [heV₂ω, hω, ← heV₁ω, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  constructor
  · intro hex
    obtain ⟨hE, hZr, hS⟩ := hmain.mp hex
    obtain ⟨θ⟩ := Module.nonempty_linearEquiv_iff_lift_rank_eq.mpr hZr
    exact ⟨hId.mp hE,
      Module.nonempty_linearEquiv_iff_lift_rank_eq.mp ⟨(eZ₁.trans θ).trans eZ₂.symm⟩,
      hSim.mp hS⟩
  · rintro ⟨hIdem, hZr, hS⟩
    obtain ⟨θ⟩ := Module.nonempty_linearEquiv_iff_lift_rank_eq.mpr hZr
    exact hmain.mpr ⟨hId.mpr hIdem,
      Module.nonempty_linearEquiv_iff_lift_rank_eq.mp ⟨(eZ₁.symm.trans θ).trans eZ₂⟩,
      hSim.mpr hS⟩

end ConcreteTypeII

end Papers.arxiv_2609_13767

end
