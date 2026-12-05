module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Mauricio Montes, "Categorical
   Perspectives on Chemical Reaction Networks", arXiv:2604.04919,
   https://arxiv.org/abs/2604.04919v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Papers.arxiv_2604_04919.Reconstruction

/-!
# Strict CRN Reconstruction Functoriality and Adjunction

This file formalizes the sign-disjoint characterization for lifting morphisms in
$[\mathbf{A}_2, \mathbf{Vect}]_R$ (`BasedArrow`) to strict $\mathbf{CRN}$ morphisms between
reconstructed networks, the strict reconstruction functor on species-injective morphisms
(`injReconFunctor`), the categorical adjunction $\mathrm{Stoich} \dashv \mathrm{Recon}$ between
catalyst-free CRNs and based arrows with species-injective morphisms (`stoichInjReconAdjunction`),
and the natural Hom-bijection for sign-disjoint morphisms (`signDisjointHomEquiv`) in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_04919.BasedArrow.Hom.speciesPushforwardLin_comm_pointedStoich`:
  compatibility of `(speciesPushforwardLin f.f₀, f.φ₁)` with net stoichiometry.
- `Papers.arxiv_2604_04919.BasedArrow.Hom.IsSignDisjoint`,
  `Papers.arxiv_2604_04919.BasedArrow.Hom.exists_crnHom_reconCRN_iff_isSignDisjoint`,
  `Papers.arxiv_2604_04919.BasedArrow.Hom.toReconCRNHom`,
  `Papers.arxiv_2604_04919.BasedArrow.Hom.isSignDisjoint_of_injective`: necessary and sufficient
  sign-disjointness criterion for strict `CRN.Hom` functoriality.
- `Papers.arxiv_2604_04919.InjBasedArrow`, `Papers.arxiv_2604_04919.injReconFunctor`,
  `Papers.arxiv_2604_04919.CatalystFreeInjCRN`,
  `Papers.arxiv_2604_04919.stoichInjBasedFunctor`,
  `Papers.arxiv_2604_04919.injReconCatalystFreeFunctor`,
  `Papers.arxiv_2604_04919.stoichInjReconAdjunction`,
  `Papers.arxiv_2604_04919.signDisjointHomEquiv`: strict $\mathbf{CRN}$ reconstruction functor,
  categorical adjunction, and sign-disjoint Hom-equivalence.

## Source correspondence

- Chapter 4, Definition of $\mathrm{Recon}$ and Proposition $\mathrm{Stoich} \dashv \mathrm{Recon}$
  (`cat_crn.tex`, lines 655–782): `BasedArrow.Hom.IsSignDisjoint`, `injReconFunctor`,
  `CatalystFreeInjCRN`, `stoichInjReconAdjunction`, `signDisjointHomEquiv`.

## Formalization Notes

In `arXiv:2604.04919` (`cat_crn.tex`, Chapter 4, lines 655–782):
- Positive and negative parts of matrices commute with a species pushforward $(\phi_0)_*$ on
  `A.reconCRN` if and only if the morphism is sign-disjoint
  (`BasedArrow.Hom.exists_crnHom_reconCRN_iff_isSignDisjoint`), which holds automatically for
  injective species maps (`BasedArrow.Hom.isSignDisjoint_of_injective`), yielding the strict
  functor `injReconFunctor` and adjunction `stoichInjReconAdjunction` on catalyst-free CRNs.
-/

@[expose] public section

namespace Papers.arxiv_2604_04919

open CategoryTheory

universe u

/-! ### Repaired Theorem 2: Sign-disjoint / injective strict `CRN` functoriality and adjunction -/

namespace BasedArrow.Hom

/-- `(speciesPushforwardLin f.f₀, f.φ₁)` intertwines net stoichiometry on reconstructed CRNs. -/
theorem speciesPushforwardLin_comm_pointedStoich {A A' : BasedArrow.{u}} [Finite A.IW]
    (f : Hom A A') (o : Option A.IV) :
    speciesPushforwardLin f.f₀ (A.reconCRN.pointedStoich o) =
      A'.reconCRN.pointedStoich (f.φ₁.toFun o) := by
  cases o with
  | none =>
    exact (congrArg (speciesPushforwardLin f.f₀) (CRN.pointedStoich_none A.reconCRN)).trans <|
      (map_zero (speciesPushforwardLin f.f₀)).trans <|
        (CRN.pointedStoich_none A'.reconCRN).symm.trans
          (congrArg A'.reconCRN.pointedStoich f.φ₁.map_point.symm)
  | some i =>
    ext j'; rw [speciesPushforwardLin_apply_eq_lmapDomain]
    have hcoord : (Pi.basisFun ℝ A.IW).repr (A.reconCRN.pointedStoich (some i)) =
        A.bW.repr (A.hom (A.bV i)) := by
      ext j; rw [Pi.basisFun_repr, CRN.ofStoichMatrix_pointedStoich_some]; rfl
    rw [hcoord, ← repr_basisSetPushforward A.bW A'.bW f.f₀, ← f.β_eq_basisSetPushforward]
    have hc := LinearMap.congr_fun f.comm (A.bV i); simp only [LinearMap.comp_apply] at hc
    rw [hc, f.α_eq_basisPointedPushforward, basisPointedPushforward_basis]
    change A'.bW.repr (A'.hom ((f.φ₁.toFun (some i)).elim 0 fun i' ↦ A'.bV i')) j' =
      A'.reconCRN.pointedStoich (f.φ₁.toFun (some i)) j'
    cases f.φ₁.toFun (some i) with
    | none => simp
    | some i' => exact (CRN.ofStoichMatrix_pointedStoich_some A'.stoichMatrix i' j').symm

/-- A morphism $f : A \to A'$ in `BasedArrow` (with `[Finite A.IW]`) is sign-disjoint if for each
reaction $i$, `speciesPushforwardLin f.f₀` preserves disjointness of input/output supports when
$\varphi_1(\mathrm{some}\,i) = \mathrm{some}\,i'$ and annihilates both when
$\varphi_1(\mathrm{some}\,i) = \mathrm{none}$. -/
def IsSignDisjoint {A A' : BasedArrow.{u}} [Finite A.IW] (f : Hom A A') : Prop :=
  ∀ i : A.IV,
    ((∃ i' : A'.IV, f.φ₁.toFun (some i) = some i') →
      ∀ j' : A'.IW,
        speciesPushforwardLin f.f₀ (A.reconCRN.s (some i)) j' = 0 ∨
          speciesPushforwardLin f.f₀ (A.reconCRN.t (some i)) j' = 0) ∧
    (f.φ₁.toFun (some i) = none →
      speciesPushforwardLin f.f₀ (A.reconCRN.s (some i)) = 0 ∧
        speciesPushforwardLin f.f₀ (A.reconCRN.t (some i)) = 0)

/-- Unfolding definition of `BasedArrow.Hom.IsSignDisjoint`. -/
theorem isSignDisjoint_def {A A' : BasedArrow.{u}} [Finite A.IW] (f : Hom A A') :
    f.IsSignDisjoint = ∀ i : A.IV,
      ((∃ i' : A'.IV, f.φ₁.toFun (some i) = some i') →
        ∀ j' : A'.IW,
          speciesPushforwardLin f.f₀ (A.reconCRN.s (some i)) j' = 0 ∨
            speciesPushforwardLin f.f₀ (A.reconCRN.t (some i)) j' = 0) ∧
      (f.φ₁.toFun (some i) = none →
        speciesPushforwardLin f.f₀ (A.reconCRN.s (some i)) = 0 ∧
          speciesPushforwardLin f.f₀ (A.reconCRN.t (some i)) = 0) := rfl

/-- Uniform pointwise support-disjointness equivalence for `BasedArrow.Hom.IsSignDisjoint`. -/
@[simp, grind =]
theorem isSignDisjoint_iff_forall {A A' : BasedArrow.{u}} [Finite A.IW] (f : Hom A A') :
    f.IsSignDisjoint ↔ ∀ (i : A.IV) (j' : A'.IW),
      speciesPushforwardLin f.f₀ (A.reconCRN.s (some i)) j' = 0 ∨
        speciesPushforwardLin f.f₀ (A.reconCRN.t (some i)) j' = 0 := by
  constructor
  · intro hf i j'
    cases h : f.φ₁.toFun (some i) with
    | some i' => exact (hf i).1 ⟨i', h⟩ j'
    | none => exact Or.inl (congrFun ((hf i).2 h).1 j')
  · intro hf i
    refine ⟨fun _ j' ↦ hf i j', fun hnone ↦ ?_⟩
    have hdiff : speciesPushforwardLin f.f₀ (A.reconCRN.t (some i)) -
        speciesPushforwardLin f.f₀ (A.reconCRN.s (some i)) = 0 := by
      rw [← map_sub]
      have hp := f.speciesPushforwardLin_comm_pointedStoich (some i)
      rwa [hnone, CRN.pointedStoich_none] at hp
    have heq : ∀ j', speciesPushforwardLin f.f₀ (A.reconCRN.t (some i)) j' =
        speciesPushforwardLin f.f₀ (A.reconCRN.s (some i)) j' :=
      fun j' ↦ sub_eq_zero.mp (congrFun hdiff j')
    constructor <;> · ext j'; rcases hf i j' with hs | ht
                      · first | exact hs | exact (heq j').trans hs
                      · first | exact (heq j').symm.trans ht | exact ht

/-- Necessary and sufficient condition for $f : A \to A'$ to induce a strict `CRN.Hom`
`A.reconCRN ⟶ A'.reconCRN` with species map `speciesPushforwardLin f.f₀` and reaction map
`f.φ₁`. -/
theorem exists_crnHom_reconCRN_iff_isSignDisjoint {A A' : BasedArrow.{u}} [Finite A.IW]
    (f : Hom A A') :
    (∃ φ : A.reconCRN ⟶ A'.reconCRN,
        φ.φ₀ = speciesPushforwardLin f.f₀ ∧ φ.φ₁ = f.φ₁) ↔ f.IsSignDisjoint := by
  rw [isSignDisjoint_iff_forall]
  constructor
  · rintro ⟨φ, hφ₀, hφ₁⟩ i j'
    have hs := congrFun (φ.comm_s (some i)) j'; have ht := congrFun (φ.comm_t (some i)) j'
    rw [hφ₀, hφ₁] at hs ht; rw [hs, ht]
    cases f.φ₁.toFun (some i) with
    | none => exact Or.inl rfl
    | some i' => exact CRN.ofStoichMatrix_disjoint_support A'.stoichMatrix i' j'
  · intro hf
    have hst : ∀ (i : A.IV) (j' : A'.IW),
        speciesPushforwardLin f.f₀ (A.reconCRN.s (some i)) j' =
          A'.reconCRN.s (f.φ₁.toFun (some i)) j' ∧
        speciesPushforwardLin f.f₀ (A.reconCRN.t (some i)) j' =
          A'.reconCRN.t (f.φ₁.toFun (some i)) j' := by
      intro i j'
      have hs_nn := speciesPushforwardLin_nonneg f.f₀
        (CRN.ofStoichMatrix_s_nonneg A.stoichMatrix (some i)) j'
      have ht_nn := speciesPushforwardLin_nonneg f.f₀
        (CRN.ofStoichMatrix_t_nonneg A.stoichMatrix (some i)) j'
      have hsub : speciesPushforwardLin f.f₀ (A.reconCRN.t (some i)) j' -
          speciesPushforwardLin f.f₀ (A.reconCRN.s (some i)) j' =
          A'.reconCRN.pointedStoich (f.φ₁.toFun (some i)) j' := by
        rw [← Pi.sub_apply, ← map_sub]
        exact congrFun (f.speciesPushforwardLin_comm_pointedStoich (some i)) j'
      have hm := max_neg_sub_and_max_sub_eq_iff.mpr ⟨hs_nn, ht_nn, hf i j'⟩
      rw [hsub] at hm
      cases hφ : f.φ₁.toFun (some i) with
      | none => rw [hφ] at hm; exact ⟨hm.1.symm.trans (by simp), hm.2.symm.trans (by simp)⟩
      | some i' =>
        rw [hφ, CRN.ofStoichMatrix_pointedStoich_some] at hm; exact ⟨hm.1.symm, hm.2.symm⟩
    refine ⟨⟨speciesPushforwardLin f.f₀, f.φ₁,
      fun o ↦ by
        cases o with
        | none => rw [f.φ₁.map_point, A.reconCRN.s_none, A'.reconCRN.s_none, map_zero]
        | some i => ext j'; exact (hst i j').1,
      fun o ↦ by
        cases o with
        | none => rw [f.φ₁.map_point, A.reconCRN.t_none, A'.reconCRN.t_none, map_zero]
        | some i => ext j'; exact (hst i j').2⟩, rfl, rfl⟩

/-- Strict `CRN.Hom` `A.reconCRN ⟶ A'.reconCRN` induced by a sign-disjoint `BasedArrow` morphism.
-/
noncomputable def toReconCRNHom {A A' : BasedArrow.{u}} [Finite A.IW] (f : Hom A A')
    (hf : f.IsSignDisjoint) : A.reconCRN ⟶ A'.reconCRN :=
  ((exists_crnHom_reconCRN_iff_isSignDisjoint f).mpr hf).choose

/-- Species component of `toReconCRNHom`. -/
@[simp, grind =]
theorem toReconCRNHom_φ₀ {A A' : BasedArrow.{u}} [Finite A.IW] (f : Hom A A')
    (hf : f.IsSignDisjoint) : (f.toReconCRNHom hf).φ₀ = speciesPushforwardLin f.f₀ :=
  ((exists_crnHom_reconCRN_iff_isSignDisjoint f).mpr hf).choose_spec.1

/-- Reaction component of `toReconCRNHom`. -/
@[simp, grind =]
theorem toReconCRNHom_φ₁ {A A' : BasedArrow.{u}} [Finite A.IW] (f : Hom A A')
    (hf : f.IsSignDisjoint) : (f.toReconCRNHom hf).φ₁ = f.φ₁ :=
  ((exists_crnHom_reconCRN_iff_isSignDisjoint f).mpr hf).choose_spec.2

/-- Every morphism in `BasedArrow` with injective species map `f.f₀` is sign-disjoint. -/
theorem isSignDisjoint_of_injective {A A' : BasedArrow.{u}} [Finite A.IW] {f : Hom A A'}
    (hf₀ : Function.Injective f.f₀) : f.IsSignDisjoint := by
  rw [isSignDisjoint_iff_forall]; intro i j'
  by_cases hj' : ∃ j : A.IW, f.f₀ j = j'
  · rcases hj' with ⟨j, rfl⟩
    rw [speciesPushforwardLin_apply_of_injective hf₀,
      speciesPushforwardLin_apply_of_injective hf₀]
    exact CRN.ofStoichMatrix_disjoint_support A.stoichMatrix i j
  · push Not at hj'; exact Or.inl (speciesPushforwardLin_apply_of_forall_ne f.f₀ _ hj')

/-- Identity morphisms in `BasedArrow` (on finite species) are sign-disjoint. -/
theorem isSignDisjoint_id (A : BasedArrow.{u}) [Finite A.IW] : IsSignDisjoint (𝟙 A : A ⟶ A) := by
  apply isSignDisjoint_of_injective; rw [basedArrow_id_f₀]; exact Function.injective_id

/-- Sign-disjoint morphisms in `BasedArrow` are closed under composition. -/
theorem isSignDisjoint_comp {A A' A'' : BasedArrow.{u}} [Finite A.IW] [Finite A'.IW]
    {f : A ⟶ A'} {g : A' ⟶ A''} (hf : IsSignDisjoint f) (hg : IsSignDisjoint g) :
    IsSignDisjoint (f ≫ g) := by
  rw [← exists_crnHom_reconCRN_iff_isSignDisjoint]
  refine ⟨toReconCRNHom f hf ≫ toReconCRNHom g hg, by simp [basedArrow_comp_f₀], ?_⟩
  simp [basedArrow_comp_φ₁]; rfl

end BasedArrow.Hom

/-- Category of finite-species `BasedArrow`s with species-injective morphisms. -/
structure InjBasedArrow : Type (u + 1) where
  /-- Underlying `BasedArrow`. -/
  toBasedArrow : BasedArrow.{u}
  /-- Finiteness of species index `IW`. -/
  [finiteIW : Finite toBasedArrow.IW]

attribute [scoped instance] InjBasedArrow.finiteIW

/-- Morphisms in `InjBasedArrow`. -/
@[ext]
structure InjBasedArrow.Hom (A A' : InjBasedArrow.{u}) : Type u where
  /-- Underlying morphism in `BasedArrow`. -/
  toHom : A.toBasedArrow ⟶ A'.toBasedArrow
  /-- Injectivity of `toHom.f₀`. -/
  injective_f₀ : Function.Injective (BasedArrow.Hom.f₀ toHom)

/-- Large category structure on `InjBasedArrow`. -/
noncomputable instance instLargeCategoryInjBasedArrow : LargeCategory InjBasedArrow.{u} where
  Hom := InjBasedArrow.Hom
  id A := ⟨𝟙 A.toBasedArrow, by rw [basedArrow_id_f₀]; exact Function.injective_id⟩
  comp f g := ⟨f.toHom ≫ g.toHom, by
    rw [basedArrow_comp_f₀]; exact g.injective_f₀.comp f.injective_f₀⟩
  id_comp f := by exact InjBasedArrow.Hom.ext (Category.id_comp f.toHom)
  comp_id f := by exact InjBasedArrow.Hom.ext (Category.comp_id f.toHom)
  assoc f g h := by exact InjBasedArrow.Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

/-- Strict reconstruction functor `InjBasedArrow ⥤ CRN` landing genuinely in `CRN`. -/
noncomputable def injReconFunctor : InjBasedArrow.{u} ⥤ CRN.{u} where
  obj A := A.toBasedArrow.reconCRN
  map f := BasedArrow.Hom.toReconCRNHom f.toHom
    (BasedArrow.Hom.isSignDisjoint_of_injective f.injective_f₀)
  map_id A := by
    refine CRN.Hom.ext ?_ ?_
    · change (BasedArrow.Hom.toReconCRNHom (𝟙 A.toBasedArrow) _).φ₀ = LinearMap.id
      rw [BasedArrow.Hom.toReconCRNHom_φ₀, basedArrow_id_f₀, speciesPushforwardLin_id]
    · change (BasedArrow.Hom.toReconCRNHom (𝟙 A.toBasedArrow) _).φ₁ = _
      rw [BasedArrow.Hom.toReconCRNHom_φ₁, basedArrow_id_φ₁]; rfl
  map_comp f g := by
    refine CRN.Hom.ext ?_ ?_
    · change (BasedArrow.Hom.toReconCRNHom (f.toHom ≫ g.toHom) _).φ₀ = _
      simp [basedArrow_comp_f₀]
    · change (BasedArrow.Hom.toReconCRNHom (f.toHom ≫ g.toHom) _).φ₁ = _
      simp [basedArrow_comp_φ₁]; rfl

/-- Category of finite-species catalyst-free CRNs with species-injective `CRN.Hom`s. -/
structure CatalystFreeInjCRN : Type (u + 1) where
  /-- Underlying chemical reaction network. -/
  toCRN : CRN.{u}
  /-- Finiteness of species `toCRN.V`. -/
  [finiteV : Finite toCRN.V]
  /-- Catalyst-freeness of `toCRN`. -/
  isCatalystFree : toCRN.IsCatalystFree

attribute [scoped instance] CatalystFreeInjCRN.finiteV

/-- Morphisms in `CatalystFreeInjCRN`. -/
@[ext]
structure CatalystFreeInjCRN.Hom (Γ Γ' : CatalystFreeInjCRN.{u}) : Type u where
  /-- Underlying strict `CRN` morphism. -/
  toHom : Γ.toCRN ⟶ Γ'.toCRN
  /-- Existence of an injective species set map inducing `toHom.φ₀`. -/
  exists_injective_f₀ :
    ∃ f₀ : Γ.toCRN.V → Γ'.toCRN.V, Function.Injective f₀ ∧ toHom.φ₀ = speciesPushforwardLin f₀

/-- Unique underlying species set map $f_0$ of a morphism in `CatalystFreeInjCRN`. -/
noncomputable def CatalystFreeInjCRN.Hom.f₀ {Γ Γ' : CatalystFreeInjCRN.{u}}
    (φ : CatalystFreeInjCRN.Hom Γ Γ') : Γ.toCRN.V → Γ'.toCRN.V := φ.exists_injective_f₀.choose

/-- Injectivity of `φ.f₀`. -/
theorem CatalystFreeInjCRN.Hom.injective_f₀ {Γ Γ' : CatalystFreeInjCRN.{u}}
    (φ : CatalystFreeInjCRN.Hom Γ Γ') : Function.Injective φ.f₀ :=
  φ.exists_injective_f₀.choose_spec.1

/-- `φ.toHom.φ₀` equals `speciesPushforwardLin φ.f₀`. -/
theorem CatalystFreeInjCRN.Hom.φ₀_eq_speciesPushforwardLin {Γ Γ' : CatalystFreeInjCRN.{u}}
    (φ : CatalystFreeInjCRN.Hom Γ Γ') : φ.toHom.φ₀ = speciesPushforwardLin φ.f₀ :=
  φ.exists_injective_f₀.choose_spec.2

private theorem catalystFreeInjHom_mk_f₀ {Γ Γ' : CatalystFreeInjCRN.{u}}
    (toHom : Γ.toCRN ⟶ Γ'.toCRN) (f₀ : Γ.toCRN.V → Γ'.toCRN.V)
    (hf₀ : toHom.φ₀ = speciesPushforwardLin f₀) (hex) :
    (CatalystFreeInjCRN.Hom.mk toHom hex).f₀ = f₀ :=
  speciesPushforwardLin_injective (hex.choose_spec.2.symm.trans hf₀)

/-- Large category structure on `CatalystFreeInjCRN`. -/
noncomputable instance instLargeCategoryCatalystFreeInjCRN :
    LargeCategory CatalystFreeInjCRN.{u} where
  Hom := CatalystFreeInjCRN.Hom
  id Γ := ⟨𝟙 Γ.toCRN, ⟨id, Function.injective_id, (speciesPushforwardLin_id Γ.toCRN.V).symm⟩⟩
  comp φ ψ := ⟨φ.toHom ≫ ψ.toHom, ⟨ψ.f₀ ∘ φ.f₀, ψ.injective_f₀.comp φ.injective_f₀, by
    change ψ.toHom.φ₀.comp φ.toHom.φ₀ = speciesPushforwardLin (ψ.f₀ ∘ φ.f₀)
    rw [φ.φ₀_eq_speciesPushforwardLin, ψ.φ₀_eq_speciesPushforwardLin, speciesPushforwardLin_comp]⟩⟩
  id_comp φ := by exact CatalystFreeInjCRN.Hom.ext (Category.id_comp φ.toHom)
  comp_id φ := by exact CatalystFreeInjCRN.Hom.ext (Category.comp_id φ.toHom)
  assoc φ ψ χ := by exact CatalystFreeInjCRN.Hom.ext (Category.assoc φ.toHom ψ.toHom χ.toHom)

/-- Underlying `InjBasedArrow` of `Γ : CatalystFreeInjCRN`. -/
@[reducible]
noncomputable def CatalystFreeInjCRN.toInjBasedArrow (Γ : CatalystFreeInjCRN.{u}) :
    InjBasedArrow.{u} := ⟨Γ.toCRN.basedStoichArrow⟩

/-- Underlying `CatalystFreeInjCRN` of `A : InjBasedArrow`. -/
@[reducible]
noncomputable def InjBasedArrow.toCatalystFreeInjCRN (A : InjBasedArrow.{u}) :
    CatalystFreeInjCRN.{u} := ⟨A.toBasedArrow.reconCRN, A.toBasedArrow.isCatalystFree_reconCRN⟩

/-- Stoichiometry functor `CatalystFreeInjCRN ⥤ InjBasedArrow`. -/
noncomputable def stoichInjBasedFunctor : CatalystFreeInjCRN.{u} ⥤ InjBasedArrow.{u} where
  obj Γ := Γ.toInjBasedArrow
  map {Γ Γ'} φ :=
    let h : BasedArrow.Hom Γ.toCRN.basedStoichArrow Γ'.toCRN.basedStoichArrow :=
      ⟨pointedPushforward φ.toHom.φ₁, φ.toHom.φ₀, CRN.Hom.stoichLin_comm φ.toHom,
        ⟨φ.toHom.φ₁, (basisPointedPushforward_basisSingleOne φ.toHom.φ₁).symm⟩, by
          rcases φ.exists_injective_f₀ with ⟨f₀, _, hf₀⟩
          exact ⟨f₀, hf₀.trans (speciesPushforwardLin_eq_basisSetPushforward f₀)⟩⟩
    ⟨h, by
      rcases φ.exists_injective_f₀ with ⟨f₀, hinj, hf₀⟩
      rwa [(h.f₀_eq_iff f₀).mpr (hf₀.trans (speciesPushforwardLin_eq_basisSetPushforward f₀))]⟩
  map_id _ := by exact InjBasedArrow.Hom.ext <| BasedArrow.Hom.ext (pointedPushforward_id _) rfl
  map_comp φ ψ := by
    exact InjBasedArrow.Hom.ext <| BasedArrow.Hom.ext
      (pointedPushforward_comp φ.toHom.φ₁ ψ.toHom.φ₁) rfl

/-- Reconstruction functor `InjBasedArrow ⥤ CatalystFreeInjCRN`. -/
noncomputable def injReconCatalystFreeFunctor : InjBasedArrow.{u} ⥤ CatalystFreeInjCRN.{u} where
  obj A := A.toCatalystFreeInjCRN
  map f := ⟨injReconFunctor.map f, ⟨BasedArrow.Hom.f₀ f.toHom, f.injective_f₀,
    BasedArrow.Hom.toReconCRNHom_φ₀ f.toHom
      (BasedArrow.Hom.isSignDisjoint_of_injective f.injective_f₀)⟩⟩
  map_id A := by apply CatalystFreeInjCRN.Hom.ext; exact injReconFunctor.map_id A
  map_comp f g := by apply CatalystFreeInjCRN.Hom.ext; exact injReconFunctor.map_comp f g

/-- Convert a `CRN.Hom` `Γ ⟶ A.reconCRN` with species pushforward `f₀` into a `BasedArrow.Hom`
`Γ.basedStoichArrow ⟶ A`. -/
noncomputable def crnHomOfPushforwardToBasedHom {Γ : CRN.{u}} [Finite Γ.V] {A : BasedArrow.{u}}
    (φ : Γ ⟶ A.reconCRN) (f₀ : Γ.V → A.IW) (hf₀ : φ.φ₀ = speciesPushforwardLin f₀) :
    BasedArrow.Hom Γ.basedStoichArrow A :=
  let f₁ : (⟨Option Γ.E, none⟩ : Pointed.{u}) ⟶ ⟨Option A.IV, none⟩ := φ.φ₁
  BasedArrow.Hom.ofPushforwards (A := Γ.basedStoichArrow) (A' := A) f₁ f₀ (by
    refine Finsupp.basisSingleOne.ext fun e ↦ A.bW.repr.injective ?_
    change A.bW.repr (basisSetPushforward (Pi.basisFun ℝ Γ.V) A.bW f₀
        (Γ.stoichLin (Finsupp.single e 1))) =
      A.bW.repr (A.hom (basisPointedPushforward Finsupp.basisSingleOne A.bV f₁
        (Finsupp.basisSingleOne e)))
    rw [CRN.stoichLin_single, one_smul, repr_basisSetPushforward, basisPointedPushforward_basis]
    have hstoich := φ.comm_pointedStoich (some e); rw [hf₀] at hstoich
    ext j'; have hj' := congrFun hstoich j'
    rw [speciesPushforwardLin_apply_eq_lmapDomain] at hj'; rw [hj']
    change A.reconCRN.pointedStoich (f₁.toFun (some e)) j' =
      A.bW.repr (A.hom ((f₁.toFun (some e)).elim 0 fun i' ↦ A.bV i')) j'
    cases f₁.toFun (some e) with
    | none => simp
    | some i' => exact CRN.ofStoichMatrix_pointedStoich_some A.stoichMatrix i' j')

@[simp]
private theorem crnHomOfPushforward_α {Γ : CRN.{u}} [Finite Γ.V] {A : BasedArrow.{u}}
    (φ : Γ ⟶ A.reconCRN) (f₀ : Γ.V → A.IW) (hf₀ : φ.φ₀ = speciesPushforwardLin f₀) :
    (crnHomOfPushforwardToBasedHom φ f₀ hf₀).α =
      basisPointedPushforward Finsupp.basisSingleOne A.bV φ.φ₁ := rfl

@[simp]
private theorem crnHomOfPushforward_β {Γ : CRN.{u}} [Finite Γ.V] {A : BasedArrow.{u}}
    (φ : Γ ⟶ A.reconCRN) (f₀ : Γ.V → A.IW) (hf₀ : φ.φ₀ = speciesPushforwardLin f₀) :
    (crnHomOfPushforwardToBasedHom φ f₀ hf₀).β =
      basisSetPushforward (Pi.basisFun ℝ Γ.V) A.bW f₀ := rfl

@[simp]
private theorem crnHomOfPushforward_φ₁ {Γ : CRN.{u}} [Finite Γ.V] {A : BasedArrow.{u}}
    (φ : Γ ⟶ A.reconCRN) (f₀ : Γ.V → A.IW) (hf₀ : φ.φ₀ = speciesPushforwardLin f₀) :
    (crnHomOfPushforwardToBasedHom φ f₀ hf₀).φ₁ = φ.φ₁ := BasedArrow.Hom.ofPushforwards_φ₁ _ _ _

@[simp]
private theorem crnHomOfPushforward_f₀ {Γ : CRN.{u}} [Finite Γ.V] {A : BasedArrow.{u}}
    (φ : Γ ⟶ A.reconCRN) (f₀ : Γ.V → A.IW) (hf₀ : φ.φ₀ = speciesPushforwardLin f₀) :
    (crnHomOfPushforwardToBasedHom φ f₀ hf₀).f₀ = f₀ := BasedArrow.Hom.ofPushforwards_f₀ _ _ _

private theorem basisPointedPushforward_inv_comp_toReconCRNHom {Γ : CRN.{u}} [Finite Γ.V]
    (hΓ : Γ.IsCatalystFree) {A : BasedArrow.{u}} (g : BasedArrow.Hom Γ.basedStoichArrow A)
    (hg : g.IsSignDisjoint) :
    basisPointedPushforward Finsupp.basisSingleOne A.bV
      ((CRN.basedStoichReconIsoOfCatalystFree hΓ).inv ≫ BasedArrow.Hom.toReconCRNHom g hg).φ₁ =
      g.α := by
  have hφ :
      (((CRN.basedStoichReconIsoOfCatalystFree hΓ).inv ≫
          BasedArrow.Hom.toReconCRNHom g hg).φ₁ :
        (⟨Option Γ.E, none⟩ : Pointed.{u}) ⟶ ⟨Option A.IV, none⟩) = g.φ₁ :=
    Pointed.Hom.ext (congrArg Pointed.Hom.toFun (BasedArrow.Hom.toReconCRNHom_φ₁ g hg))
  exact (congrArg (basisPointedPushforward Finsupp.basisSingleOne A.bV) hφ).trans
    g.α_eq_basisPointedPushforward.symm

/-- Strict categorical adjunction $\mathrm{Stoich} \dashv \mathrm{Recon}$ between
`CatalystFreeInjCRN` and `InjBasedArrow`. -/
noncomputable def stoichInjReconAdjunction :
    stoichInjBasedFunctor.{u} ⊣ injReconCatalystFreeFunctor.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun Γ A ↦ {
      toFun := fun (f : Γ.toInjBasedArrow ⟶ A) ↦
        let f' : InjBasedArrow.Hom Γ.toInjBasedArrow A := f
        (⟨(CRN.basedStoichReconIsoOfCatalystFree Γ.isCatalystFree).inv ≫
            BasedArrow.Hom.toReconCRNHom f'.toHom
              (BasedArrow.Hom.isSignDisjoint_of_injective f'.injective_f₀),
          ⟨BasedArrow.Hom.f₀ f'.toHom, f'.injective_f₀, by simp⟩⟩ : Γ ⟶ A.toCatalystFreeInjCRN)
      invFun := fun (g : Γ ⟶ A.toCatalystFreeInjCRN) ↦
        let g' : CatalystFreeInjCRN.Hom Γ A.toCatalystFreeInjCRN := g
        (⟨crnHomOfPushforwardToBasedHom g'.toHom g'.f₀ g'.φ₀_eq_speciesPushforwardLin, by
          rw [crnHomOfPushforward_f₀]; exact g'.injective_f₀⟩ : Γ.toInjBasedArrow ⟶ A)
      left_inv := fun f ↦ by
        dsimp only
        refine InjBasedArrow.Hom.ext (BasedArrow.Hom.ext ?_ ?_)
        · rw [crnHomOfPushforward_α]
          exact basisPointedPushforward_inv_comp_toReconCRNHom Γ.isCatalystFree f.toHom _
        · rw [crnHomOfPushforward_β,
            catalystFreeInjHom_mk_f₀ _ (BasedArrow.Hom.f₀ f.toHom) (by simp; rfl)]
          exact (BasedArrow.Hom.β_eq_basisSetPushforward f.toHom).symm
      right_inv := fun g ↦ by
        refine CatalystFreeInjCRN.Hom.ext (CRN.Hom.ext ?_ ?_)
        · dsimp only; simp [g.φ₀_eq_speciesPushforwardLin]; rfl
        · dsimp only
          change (CRN.basedStoichReconIsoOfCatalystFree Γ.isCatalystFree).inv.φ₁ ≫
            (BasedArrow.Hom.toReconCRNHom _ _).φ₁ = g.toHom.φ₁
          rw [basedStoichReconIso_inv_φ₁_comp, BasedArrow.Hom.toReconCRNHom_φ₁,
            crnHomOfPushforward_φ₁] }
    homEquiv_naturality_left_symm := fun {Γ' Γ A} φ g ↦ by
      refine InjBasedArrow.Hom.ext (BasedArrow.Hom.ext ?_ ?_)
      · let φ₁ : (⟨Option Γ'.toCRN.E, none⟩ : Pointed.{u}) ⟶ ⟨Option Γ.toCRN.E, none⟩ := φ.toHom.φ₁
        let g₁ : (⟨Option Γ.toCRN.E, none⟩ : Pointed.{u}) ⟶ ⟨Option A.toBasedArrow.IV, none⟩ :=
          g.toHom.φ₁
        change basisPointedPushforward Finsupp.basisSingleOne A.toBasedArrow.bV (φ₁ ≫ g₁) =
          (basisPointedPushforward Finsupp.basisSingleOne A.toBasedArrow.bV g₁).comp
            (pointedPushforward φ₁)
        rw [basisPointedPushforward_comp _ Finsupp.basisSingleOne A.toBasedArrow.bV,
          basisPointedPushforward_basisSingleOne]
      · have hf : (φ ≫ g).f₀ = g.f₀ ∘ φ.f₀ := speciesPushforwardLin_injective <| by
          rw [← (φ ≫ g).φ₀_eq_speciesPushforwardLin, speciesPushforwardLin_comp,
            ← φ.φ₀_eq_speciesPushforwardLin, ← g.φ₀_eq_speciesPushforwardLin]; rfl
        change basisSetPushforward (Pi.basisFun ℝ Γ'.toCRN.V) A.toBasedArrow.bW (φ ≫ g).f₀ =
          (basisSetPushforward (Pi.basisFun ℝ Γ.toCRN.V) A.toBasedArrow.bW g.f₀).comp φ.toHom.φ₀
        rw [hf, φ.φ₀_eq_speciesPushforwardLin, speciesPushforwardLin_eq_basisSetPushforward]
        exact basisSetPushforward_comp _ (Pi.basisFun ℝ Γ.toCRN.V) A.toBasedArrow.bW _ _
    homEquiv_naturality_right := fun {Γ A A'} f g ↦ by
      apply CatalystFreeInjCRN.Hom.ext
      exact (congrArg ((CRN.basedStoichReconIsoOfCatalystFree Γ.isCatalystFree).inv ≫ ·)
        (injReconFunctor.map_comp f g)).trans (Category.assoc _ _ _).symm }

private theorem choose_speciesPushforwardLin_eq {V V' : Type u} [Finite V]
    {φ₀ : (V → ℝ) →ₗ[ℝ] (V' → ℝ)} (f₀ : V → V') (hf₀ : φ₀ = speciesPushforwardLin f₀)
    (hex : ∃ g₀ : V → V', φ₀ = speciesPushforwardLin g₀) : hex.choose = f₀ :=
  speciesPushforwardLin_injective (hex.choose_spec.symm.trans hf₀)

/-- Natural Hom-bijection between sign-disjoint `BasedArrow` morphisms `Γ.basedStoichArrow ⟶ A`
and strict `CRN.Hom`s `Γ ⟶ A.reconCRN` with set-map species pushforwards when `Γ.IsCatalystFree`.
-/
noncomputable def signDisjointHomEquiv (Γ : CRN.{u}) [Finite Γ.V] (hΓ : Γ.IsCatalystFree)
    (A : BasedArrow.{u}) :
    {f : Γ.basedStoichArrow ⟶ A // BasedArrow.Hom.IsSignDisjoint f} ≃
      {φ : Γ ⟶ A.reconCRN // ∃ f₀ : Γ.V → A.IW, φ.φ₀ = speciesPushforwardLin f₀} where
  toFun f :=
    ⟨(CRN.basedStoichReconIsoOfCatalystFree hΓ).inv ≫ BasedArrow.Hom.toReconCRNHom f.1 f.2,
      ⟨BasedArrow.Hom.f₀ f.1, by simp⟩⟩
  invFun φ :=
    let f := crnHomOfPushforwardToBasedHom φ.1 φ.2.choose φ.2.choose_spec
    ⟨f, (BasedArrow.Hom.exists_crnHom_reconCRN_iff_isSignDisjoint f).mp
      ⟨(CRN.basedStoichReconIsoOfCatalystFree hΓ).hom ≫ φ.1,
        by
          change φ.1.φ₀.comp (CRN.basedStoichReconIsoOfCatalystFree hΓ).hom.φ₀ =
            speciesPushforwardLin f.f₀
          rw [basedStoichReconIso_hom_φ₀, LinearMap.comp_id, φ.2.choose_spec,
            crnHomOfPushforward_f₀],
        by
          change (CRN.basedStoichReconIsoOfCatalystFree hΓ).hom.φ₁ ≫ φ.1.φ₁ = f.φ₁
          rw [basedStoichReconIso_hom_φ₁_comp, crnHomOfPushforward_φ₁]⟩⟩
  left_inv f := by
    dsimp only
    refine Subtype.ext (BasedArrow.Hom.ext ?_ ?_)
    · rw [crnHomOfPushforward_α]
      exact basisPointedPushforward_inv_comp_toReconCRNHom hΓ f.1 f.2
    · rw [crnHomOfPushforward_β,
        choose_speciesPushforwardLin_eq (BasedArrow.Hom.f₀ f.1) (by simp)]
      exact (BasedArrow.Hom.β_eq_basisSetPushforward f.1).symm
  right_inv φ := by
    refine Subtype.ext (CRN.Hom.ext (by dsimp only; simp [← φ.2.choose_spec]) ?_)
    dsimp only
    change (CRN.basedStoichReconIsoOfCatalystFree hΓ).inv.φ₁ ≫
      (BasedArrow.Hom.toReconCRNHom _ _).φ₁ = φ.1.φ₁
    rw [basedStoichReconIso_inv_φ₁_comp, BasedArrow.Hom.toReconCRNHom_φ₁, crnHomOfPushforward_φ₁]

end Papers.arxiv_2604_04919
