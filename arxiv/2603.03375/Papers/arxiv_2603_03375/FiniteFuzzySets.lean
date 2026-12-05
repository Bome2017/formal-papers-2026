module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Wegmann, "The Theory behind UMAP?",
   arXiv:2603.03375 (v1), https://arxiv.org/abs/2603.03375v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard
public import Papers.arxiv_2603_03375.ClassicalRealization

/-!
# Finite Fuzzy Sets and Restricted Equivalences (Section 4.5, Part 1)

Formalizes the finite category definitions and sheaf/classical equivalences from Section 4.5
(`Sec:FinMetRe`) of David Wegmann, *"The Theory behind UMAP?"* (`arXiv:2603.03375v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `FinEPMetCat`, `IsFiniteFuzzySet`, `FinFuzCat`, `IsFiniteSFuz`, `FinSFuzCat`, `FinSFuzNoBotCat`:
  finite extended pseudometric spaces and finite (simplicial) fuzzy sets.
* `finFuzzyMaxCard`, `finFuzzyMinLevel`, `res_bijective_of_le_finFuzzyMinLevel`, `finYoneda`:
  level cardinality bound `L_X`, minimal stabilizing level `l_X`, and finite Yoneda embedding.
* `FinCFuzCat`, `SimpFinCFuzCat`, `finEquivCFuzFinFuz`, `finEquivSimpCFuzSFuz`: finite classical
  fuzzy sets and restricted equivalences `FinCFuz ≌ FinFuz` and `SimpFinCFuz ≌ FinSFuz`.

## Source correspondence

* `Def:FinEpMet`, `Rem:FinEPMetCocompleteness`, `Def:FinSFuz`, `Def:FinSFuzBounds`,
  `Lem:FinSFuzIso` (`sections/EPMetAndMetRe.tex:726–787`)
* `Def:FinClassical`, `Thm:FinEquivCM`, `Cor:RestrictedEquiv`
  (`sections/EPMetAndMetRe.tex:873–932`)

## Formalization Notes

* `Thm:FinEquivCM` proof (`sections/EPMetAndMetRe.tex:904–906`): exact levels vanish strictly below
  `l_Y` (`a < l_Y`, `isEmpty_exactLevel_of_lt_finFuzzyMinLevel`) while `Y^{= l_Y}` is nonempty on
  nonempty finite fuzzy sets, so the restricted coproduct ranges over `[l_Y, 1]`
  (`finCValCarrierEquivUpperLevels`, `ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2603_03375

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Prod Simplicial

universe u v

noncomputable section

/-- Local instance witnessing `0 ≤ (1 : ℝ)` for `Set.Icc` complete-lattice instances on
`unitInterval`. -/
local instance instFactZeroLeOneFiniteFuzzySets : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-! ## Finite Extended Pseudometric Spaces (`Def:FinEpMet`, `Rem:FinEPMetCocompleteness`) -/

section FinEPMetSection

/-- `Def:FinEpMet`: `FinEPMetCat` embeds fully and faithfully into `EPMetCat`. -/
theorem finEPMet_embedding_full_faithful :
    (finitePseudoEMetricProp.{u}.ι).Full ∧ (finitePseudoEMetricProp.{u}.ι).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- `Rem:FinEPMetCocompleteness` (1): `FinEPMetCat` is finitely cocomplete (has coequalizers and
finite coproducts). -/
theorem finEPMet_hasFiniteColimits :
    HasFiniteColimits FinEPMetCat.{u} ∧ HasCoequalizers FinEPMetCat.{u} ∧
      HasFiniteCoproducts FinEPMetCat.{u} :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- `Rem:FinEPMetCocompleteness` (2): `FinEPMetCat` is not cocomplete; countable coproducts of
singletons fail to exist. -/
theorem finEPMet_not_cocomplete :
    ¬ HasColimit (Discrete.functor fun _ : ℕ ↦ FinPseudoEMetricCat.of (ULift.{u, 0} PUnit.{1})) :=
  FinPseudoEMetricCat.not_hasColimit_countable_punit

/-- `Rem:FinEPMetCocompleteness` (2): `FinEPMetCat` is not cocomplete (lacks small colimits). -/
theorem finEPMet_not_hasColimits : ¬ HasColimitsOfSize.{0, 0} FinEPMetCat.{u} :=
  fun _ ↦ finEPMet_not_cocomplete.{u} inferInstance

end FinEPMetSection

/-! ## Finite Fuzzy Sets and Finite Simplicial Fuzzy Sets (`Def:FinSFuz`) -/

section FinSFuzDefs

/-- A fuzzy set `X : FuzCat` is finite if there exists `B : ℕ` bounding the cardinalities of
`X^{\ge a}` uniformly for all `a : NonBot unitInterval` (`Def:FinSFuz`). -/
def IsFiniteFuzzySet (X : FuzCat.{v}) : Prop :=
  ∃ B : ℕ, ∀ a : NonBot unitInterval,
    Finite (X.obj.obj.obj (op a.1)) ∧ Nat.card (X.obj.obj.obj (op a.1)) < B

theorem isFiniteFuzzySet_iff (X : FuzCat.{v}) :
    IsFiniteFuzzySet X ↔
      ∃ B : ℕ, ∀ a : NonBot unitInterval,
        Finite (X.obj.obj.obj (op a.1)) ∧ Nat.card (X.obj.obj.obj (op a.1)) < B :=
  Iff.rfl

theorem IsFiniteFuzzySet.finite_level {X : FuzCat.{v}} (hX : IsFiniteFuzzySet X)
    (a : NonBot unitInterval) : Finite (X.obj.obj.obj (op a.1)) :=
  (hX.choose_spec a).1

/-- `ObjectProperty` carving out `FinFuzCat` inside `FuzCat`. -/
def isFiniteFuzzySetProp : ObjectProperty FuzCat.{v} := IsFiniteFuzzySet

/-- Category `Fin(Fuz)` of finite fuzzy sets (`Def:FinSFuz`). -/
abbrev FinFuzCat : Type (v + 1) := (isFiniteFuzzySetProp.{v}).FullSubcategory

/-- Bottomless finite fuzzy set predicate on `ValNoBotCat unitInterval`. -/
def IsFiniteFuzzySetNoBot (X : ValNoBotCat.{0, v} unitInterval) : Prop :=
  ∃ B : ℕ, ∀ a : NonBot unitInterval,
    Finite (X.obj.obj.obj (op a)) ∧ Nat.card (X.obj.obj.obj (op a)) < B

/-- `ObjectProperty` carving out `FinFuzNoBotCat` inside `ValNoBotCat unitInterval`. -/
def isFiniteFuzzySetNoBotProp : ObjectProperty (ValNoBotCat.{0, v} unitInterval) :=
  IsFiniteFuzzySetNoBot

/-- Category of bottomless finite fuzzy sets. -/
abbrev FinFuzNoBotCat : Type (v + 1) := (isFiniteFuzzySetNoBotProp.{v}).FullSubcategory

/-- Finite uncurried simplicial fuzzy set predicate: every slice `S([n], -)` is a finite fuzzy
set (`Def:FinSFuz`). -/
def IsFiniteSFuz (S : SFuzCat.{v}) : Prop :=
  ∀ n : SimplexCategory, IsFiniteFuzzySet (usvalSliceVal S n)

theorem isFiniteSFuz_iff (S : SFuzCat.{v}) :
    IsFiniteSFuz S ↔
      ∀ n : SimplexCategory, ∃ B : ℕ, ∀ a : NonBot unitInterval,
        Finite (S.obj.obj (op (n, a.1))) ∧ Nat.card (S.obj.obj (op (n, a.1))) < B :=
  Iff.rfl

/-- `ObjectProperty` carving out `FinSFuzCat` inside `SFuzCat`. -/
def isFiniteSFuzProp : ObjectProperty SFuzCat.{v} := IsFiniteSFuz

/-- Category `Fin(SFuz)` of finite uncurried simplicial fuzzy sets (`Def:FinSFuz`). -/
abbrev FinSFuzCat : Type (v + 1) := (isFiniteSFuzProp.{v}).FullSubcategory

/-- Finite bottomless uncurried simplicial fuzzy set predicate. -/
def IsFiniteSFuzNoBot (S : SFuzNoBotCat.{v}) : Prop :=
  ∀ n : SimplexCategory, ∃ B : ℕ, ∀ a : NonBot unitInterval,
    Finite (S.obj.obj (op (n, a))) ∧ Nat.card (S.obj.obj (op (n, a))) < B

/-- `ObjectProperty` carving out `FinSFuzNoBotCat` inside `SFuzNoBotCat`. -/
def isFiniteSFuzNoBotProp : ObjectProperty SFuzNoBotCat.{v} := IsFiniteSFuzNoBot

/-- Category of bottomless finite uncurried simplicial fuzzy sets. -/
abbrev FinSFuzNoBotCat : Type (v + 1) := (isFiniteSFuzNoBotProp.{v}).FullSubcategory

/-- Presheaf-level `ObjectProperty` carving out `FinSFuzNoBotCat` directly inside presheaves on
`SimplexCategory × NonBot unitInterval` (for `subcatYoneda`). -/
def isFinSFuzPresheafProp :
    ObjectProperty ((SimplexCategory × NonBot unitInterval)ᵒᵖ ⥤ Type v) :=
  fun P ↦ IsUSValNoBot (L := unitInterval) P ∧
    ∀ n : SimplexCategory, ∃ B : ℕ, ∀ a : NonBot unitInterval,
      Finite (P.obj (op (n, a))) ∧ Nat.card (P.obj (op (n, a))) < B

/-- Isomorphism between `FinSFuzNoBotCat` and `isFinSFuzPresheafProp.FullSubcategory`. -/
@[implicit_reducible]
def finSFuzNoBotEquivPresheaf :
    FinSFuzNoBotCat.{v} ≌ (isFinSFuzPresheafProp.{v}).FullSubcategory where
  functor :=
    { obj S := ⟨S.obj.obj, ⟨S.obj.property, S.property⟩⟩
      map α := ObjectProperty.homMk α.hom.hom }
  inverse :=
    { obj P := ⟨⟨P.obj, P.property.1⟩, P.property.2⟩
      map α := ObjectProperty.homMk (ObjectProperty.homMk α.hom) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Equivalence `FinSFuzCat ≌ FinSFuzNoBotCat` restricting `sfuzEquivSFuzNoBot`. -/
@[implicit_reducible]
def finSFuzEquivFinSFuzNoBot : FinSFuzCat.{v} ≌ FinSFuzNoBotCat.{v} where
  functor :=
    { obj S := ⟨sfuzEquivSFuzNoBot.functor.obj S.obj, fun n ↦ S.property n⟩
      map α := ObjectProperty.homMk (sfuzEquivSFuzNoBot.functor.map α.hom) }
  inverse :=
    { obj T := ⟨sfuzEquivSFuzNoBot.inverse.obj T.obj, fun n ↦ by
        obtain ⟨B, hB⟩ := T.property n
        refine ⟨B, fun a ↦ ?_⟩
        let e : (usvalSliceVal (sfuzEquivSFuzNoBot.inverse.obj T.obj) n).obj.obj.obj (op a.1) ≃
            T.obj.obj.obj (op (n, a)) :=
          liftBotValNeBotEquiv (usvalSlice T.obj.obj n) a.2
        exact ⟨(Equiv.finite_iff e).mpr (hB a).1,
          (Nat.card_congr e).symm ▸ (hB a).2⟩⟩
      map α := ObjectProperty.homMk (sfuzEquivSFuzNoBot.inverse.map α.hom)
      map_id _ := ObjectProperty.hom_ext _ (sfuzEquivSFuzNoBot.inverse.map_id _)
      map_comp _ _ := ObjectProperty.hom_ext _ (sfuzEquivSFuzNoBot.inverse.map_comp _ _) }
  unitIso := NatIso.ofComponents
    (fun S ↦ ⟨ObjectProperty.homMk (sfuzEquivSFuzNoBot.unitIso.hom.app S.obj),
      ObjectProperty.homMk (sfuzEquivSFuzNoBot.unitIso.inv.app S.obj),
      ObjectProperty.hom_ext _ (sfuzEquivSFuzNoBot.unitIso.hom_inv_id_app S.obj),
      ObjectProperty.hom_ext _ (sfuzEquivSFuzNoBot.unitIso.inv_hom_id_app S.obj)⟩)
    fun α ↦ ObjectProperty.hom_ext _ (sfuzEquivSFuzNoBot.unitIso.hom.naturality α.hom)
  counitIso := NatIso.ofComponents
    (fun T ↦ ⟨ObjectProperty.homMk (sfuzEquivSFuzNoBot.counitIso.hom.app T.obj),
      ObjectProperty.homMk (sfuzEquivSFuzNoBot.counitIso.inv.app T.obj),
      ObjectProperty.hom_ext _ (sfuzEquivSFuzNoBot.counitIso.hom_inv_id_app T.obj),
      ObjectProperty.hom_ext _ (sfuzEquivSFuzNoBot.counitIso.inv_hom_id_app T.obj)⟩)
    fun α ↦ ObjectProperty.hom_ext _ (sfuzEquivSFuzNoBot.counitIso.hom.naturality α.hom)
  functor_unitIso_comp S :=
    ObjectProperty.hom_ext _ (sfuzEquivSFuzNoBot.functor_unitIso_comp S.obj)

end FinSFuzDefs

/-! ## Cardinality Bounds and Stabilizing Levels (`Def:FinSFuzBounds`, `Lem:FinSFuzIso`) -/

section FinSFuzBoundsAndIso

/-- Set `{ |X^{\ge a}| | a ∈ (0, 1] }` of level cardinalities (`Def:FinSFuzBounds`). -/
def finFuzzyCardSet (X : FuzCat.{v}) : Set ℕ :=
  Set.ofPred fun n : ℕ ↦ ∃ a : NonBot unitInterval, n = Nat.card (X.obj.obj.obj (op a.1))

/-- Maximum level cardinality `L_X := max { |X^{\ge a}| | a ∈ (0, 1] }` (`Def:FinSFuzBounds`). -/
def finFuzzyMaxCard (X : FuzCat.{v}) : ℕ :=
  sSup (finFuzzyCardSet X)

theorem finFuzzyCardSet_nonempty (X : FuzCat.{v}) : (finFuzzyCardSet X).Nonempty :=
  ⟨Nat.card (X.obj.obj.obj (op 1)), ⟨⟨1, (one_ne_zero : (1 : unitInterval) ≠ 0)⟩, rfl⟩⟩

theorem finFuzzyCardSet_bddAbove {X : FuzCat.{v}} (hX : IsFiniteFuzzySet X) :
    BddAbove (finFuzzyCardSet X) := by
  obtain ⟨B, hB⟩ := hX
  exact ⟨B, by rintro n ⟨a, rfl⟩; exact (hB a).2.le⟩

/-- `finFuzzyMaxCard X` is attained at some `a : NonBot unitInterval`. -/
theorem finFuzzyMaxCard_mem {X : FuzCat.{v}} (hX : IsFiniteFuzzySet X) :
    finFuzzyMaxCard X ∈ finFuzzyCardSet X :=
  Nat.sSup_mem (finFuzzyCardSet_nonempty X) (finFuzzyCardSet_bddAbove hX)

theorem card_le_finFuzzyMaxCard {X : FuzCat.{v}} (hX : IsFiniteFuzzySet X)
    (a : NonBot unitInterval) : Nat.card (X.obj.obj.obj (op a.1)) ≤ finFuzzyMaxCard X :=
  le_csSup (finFuzzyCardSet_bddAbove hX) ⟨a, rfl⟩

/-- Set `{ a ∈ (0, 1] | |X^{\ge a}| = L_X }` (`Def:FinSFuzBounds`). -/
def finFuzzyMinLevelSet (X : FuzCat.{v}) : Set unitInterval :=
  Set.ofPred fun a : unitInterval ↦
    ∃ _ha : a ≠ ⊥, Nat.card (X.obj.obj.obj (op a)) = finFuzzyMaxCard X

/-- Largest stabilizing level `l_X := max { a ∈ (0, 1] | |X^{\ge a}| = L_X }`
(`Def:FinSFuzBounds`). -/
def finFuzzyMinLevel {X : FuzCat.{v}} (hX : IsFiniteFuzzySet X) : NonBot unitInterval :=
  ⟨sSup (finFuzzyMinLevelSet X), by
    obtain ⟨a₀, ha₀⟩ := finFuzzyMaxCard_mem hX
    have hm : a₀.1 ∈ finFuzzyMinLevelSet X := ⟨a₀.2, ha₀.symm⟩
    intro hbot
    exact a₀.2 (le_bot_iff.mp ((le_sSup hm).trans_eq hbot))⟩

/-- `finFuzzyMinLevel X` is a true maximum: `|X^{\ge l_X}| = L_X`, proved by sheaf gluing on the
compatible family of bijective fibers over `{ a ≥ a₀ | |X^{\ge a}| = L_X }`
(`Def:FinSFuzBounds`). -/
theorem card_finFuzzyMinLevel_eq {X : FuzCat.{v}} (hX : IsFiniteFuzzySet X) :
    Nat.card (X.obj.obj.obj (op (finFuzzyMinLevel hX).1)) = finFuzzyMaxCard X := by
  classical
  let l := finFuzzyMinLevel hX
  obtain ⟨a₀, ha₀⟩ := finFuzzyMaxCard_mem hX
  have hm₀ : a₀.1 ∈ finFuzzyMinLevelSet X := ⟨a₀.2, ha₀.symm⟩
  have ha₀_le_l : a₀.1 ≤ l.1 := le_sSup hm₀
  have hle : Nat.card (X.obj.obj.obj (op l.1)) ≤ finFuzzyMaxCard X :=
    card_le_finFuzzyMaxCard hX l
  let ι : Type := { a : NonBot unitInterval //
    a₀.1 ≤ a.1 ∧ Nat.card (X.obj.obj.obj (op a.1)) = finFuzzyMaxCard X }
  let c : ι → unitInterval := fun i ↦ i.1.1
  have hcov : IsLocaleCover l.1 c := by
    rw [isLocaleCover_iff]
    refine le_antisymm ?_ (iSup_le fun i ↦ le_sSup ⟨i.1.2, i.2.2⟩)
    refine sSup_le fun b ⟨hb_ne, hb_card⟩ ↦ ?_
    let b' : NonBot unitInterval := ⟨b, hb_ne⟩
    rcases le_total b a₀.1 with hba | hab
    · exact hba.trans (le_iSup c ⟨a₀, le_rfl, ha₀.symm⟩)
    · exact le_iSup c ⟨b', hab, hb_card⟩
  have hbij : ∀ i : ι, Function.Bijective (res X.obj.obj i.2.1) := fun i ↦ by
    have _instL := hX.finite_level i.1
    have _instR := hX.finite_level a₀
    exact (Nat.bijective_iff_injective_and_card (res X.obj.obj i.2.1)).mpr
      ⟨X.property i.2.1 a₀.2, i.2.2.trans ha₀⟩
  have hsurj : Function.Surjective (res X.obj.obj ha₀_le_l) := fun x ↦ by
    let y : ∀ i : ι, X.obj.obj.obj (op (c i)) := fun i ↦
      Classical.choose ((hbij i).2 x)
    have hy : ∀ i : ι, res X.obj.obj i.2.1 (y i) = x := fun i ↦
      Classical.choose_spec ((hbij i).2 x)
    have hcomp : IsCompatibleFamily X.obj.obj c y := fun i j ↦ by
      have ha_le : a₀.1 ≤ c i ⊓ c j := le_inf i.2.1 j.2.1
      apply X.property ha_le a₀.2
      rw [res_comp, res_comp, hy i, hy j]
    obtain ⟨g, hg, _⟩ := IsLocaleSheaf.gluing X.obj.property l.1 c hcov y hcomp
    let i₀ : ι := ⟨a₀, le_rfl, ha₀.symm⟩
    refine ⟨g, ?_⟩
    have hgi₀ : res X.obj.obj ha₀_le_l g = y i₀ := hg i₀
    have hy₀ : y i₀ = x := (res_refl X.obj.obj a₀.1 (y i₀)).symm.trans (hy i₀)
    exact hgi₀.trans hy₀
  have _instL := hX.finite_level l
  have _instR := hX.finite_level a₀
  have hinj : Function.Injective (res X.obj.obj ha₀_le_l) := X.property ha₀_le_l a₀.2
  exact le_antisymm hle (ha₀.symm ▸ le_of_eq (Nat.card_eq_of_bijective _ ⟨hinj, hsurj⟩).symm)

/-- Every `a` achieving `|X^{\ge a}| = L_X` satisfies `a ≤ l_X` (`Def:FinSFuzBounds`). -/
theorem le_finFuzzyMinLevel_of_card_eq {X : FuzCat.{v}} (hX : IsFiniteFuzzySet X)
    {a : NonBot unitInterval} (ha : Nat.card (X.obj.obj.obj (op a.1)) = finFuzzyMaxCard X) :
    a ≤ finFuzzyMinLevel hX := by
  have hm : a.1 ∈ finFuzzyMinLevelSet X := ⟨a.2, ha⟩
  exact le_sSup hm

/-- `Lem:FinSFuzIso`: for every finite fuzzy set `X` and `a ≤ l_X`, the restriction map
`X(l_X) → X(a)` is bijective. -/
theorem res_bijective_of_le_finFuzzyMinLevel {X : FuzCat.{v}} (hX : IsFiniteFuzzySet X)
    {a : NonBot unitInterval} (ha : a ≤ finFuzzyMinLevel hX) :
    Function.Bijective (res X.obj.obj (Subtype.coe_le_coe.mpr ha)) := by
  have _instL := hX.finite_level (finFuzzyMinLevel hX)
  have _instR := hX.finite_level a
  have hinj : Function.Injective (res X.obj.obj (Subtype.coe_le_coe.mpr ha)) :=
    X.property (Subtype.coe_le_coe.mpr ha) a.2
  have hle₁ : Nat.card (X.obj.obj.obj (op (finFuzzyMinLevel hX).1)) ≤
      Nat.card (X.obj.obj.obj (op a.1)) :=
    Nat.card_le_card_of_injective _ hinj
  have hle₂ : Nat.card (X.obj.obj.obj (op a.1)) ≤
      Nat.card (X.obj.obj.obj (op (finFuzzyMinLevel hX).1)) :=
    (card_le_finFuzzyMaxCard hX a).trans_eq (card_finFuzzyMinLevel_eq hX).symm
  exact (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, le_antisymm hle₁ hle₂⟩

/-- Explicit equivalence `X(l_X) ≃ X(a)` for `a ≤ l_X` (`Lem:FinSFuzIso`). -/
def resEquivOfLeFinFuzzyMinLevel {X : FuzCat.{v}} (hX : IsFiniteFuzzySet X)
    {a : NonBot unitInterval} (ha : a ≤ finFuzzyMinLevel hX) :
    X.obj.obj.obj (op (finFuzzyMinLevel hX).1) ≃ X.obj.obj.obj (op a.1) :=
  Equiv.ofBijective _ (res_bijective_of_le_finFuzzyMinLevel hX ha)

@[simp]
theorem resEquivOfLeFinFuzzyMinLevel_apply {X : FuzCat.{v}} (hX : IsFiniteFuzzySet X)
    {a : NonBot unitInterval} (ha : a ≤ finFuzzyMinLevel hX)
    (x : X.obj.obj.obj (op (finFuzzyMinLevel hX).1)) :
    resEquivOfLeFinFuzzyMinLevel hX ha x = res X.obj.obj (Subtype.coe_le_coe.mpr ha) x :=
  rfl

/-- Stabilizing level `l_{S([0], -)}` of the 0-simplex slice of `S : FinSFuzCat`
(`Def:FinMetRe`). -/
def finSFuzZeroMinLevel (S : FinSFuzCat.{v}) : NonBot unitInterval :=
  finFuzzyMinLevel (S.property ⦋0⦌)

/-- `Lem:FinSFuzIso` applied to the 0-simplex slice of `S : FinSFuzCat`. -/
theorem finSFuzZero_res_bijective (S : FinSFuzCat.{v}) {a : NonBot unitInterval}
    (ha : a ≤ finSFuzZeroMinLevel S) :
    Function.Bijective
      (res (usvalSliceVal S.obj ⦋0⦌).obj.obj (Subtype.coe_le_coe.mpr ha)) :=
  res_bijective_of_le_finFuzzyMinLevel (S.property ⦋0⦌) ha

end FinSFuzBoundsAndIso

/-! ## Yoneda Embedding into `FinSFuzCat` (`EPMetAndMetRe.tex:783-787`) -/

section FinYoneda

/-- Representable presheaves on `SimplexCategory × NonBot unitInterval` satisfy the uniform
level-cardinality bound. -/
theorem isFinSFuzPresheaf_uliftYoneda (X : SimplexCategory × NonBot unitInterval) :
    isFinSFuzPresheafProp.{v} (uliftYoneda.{v}.obj X) := by
  refine ⟨isUSValNoBotProp_uliftYoneda.{0, v} isTotallyConnected_unitInterval X, fun n ↦ ?_⟩
  refine ⟨Nat.card (n ⟶ X.1) + 1, fun a ↦ ?_⟩
  let e : (uliftYoneda.{v}.obj X).obj (op (n, a)) ≃ (n ⟶ X.1) × PLift (a ≤ X.2) :=
    Equiv.ulift.trans
      { toFun := fun φ ↦ (φ.1, PLift.up (leOfHom φ.2))
        invFun := fun p ↦ p.1 ×ₘ homOfLE p.2.down
        left_inv := fun _ ↦ Prod.hom_ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ ↦ rfl }
  have _instHom : Finite (n ⟶ X.1) :=
    Finite.of_injective (fun f : n ⟶ X.1 ↦ (f.toOrderHom : Fin (n.len + 1) → Fin (X.1.len + 1)))
      fun f g h ↦ SimplexCategory.Hom.ext f g (DFunLike.coe_injective h)
  have _instSub : Finite (PLift (a ≤ X.2)) := inferInstance
  have _instE : Finite ((n ⟶ X.1) × PLift (a ≤ X.2)) := inferInstance
  have hfin : Finite _ := (Equiv.finite_iff e).mpr _instE
  have hle : Nat.card ((n ⟶ X.1) × PLift (a ≤ X.2)) ≤ Nat.card (n ⟶ X.1) := by
    rw [Nat.card_prod]
    have hsub : Nat.card (PLift (a ≤ X.2)) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    exact (Nat.mul_le_mul_left _ hsub).trans_eq (mul_one _)
  exact ⟨hfin, Nat.lt_succ_of_le ((Nat.card_congr e).le.trans hle)⟩

/-- Representable presheaves on `SimplexCategory × NonBot unitInterval` have uniformly bounded
finite levels (`EPMetAndMetRe.tex:783-787`). -/
theorem isFiniteSFuz_uliftYoneda (X : SimplexCategory × NonBot unitInterval) :
    IsFiniteSFuz ((usvalYoneda.{0, v} unitInterval isTotallyConnected_unitInterval).obj X) := by
  intro n
  obtain ⟨B, hB⟩ := (isFinSFuzPresheaf_uliftYoneda.{v} X).2 n
  refine ⟨B, fun a ↦ ?_⟩
  let e := liftBotValNeBotEquiv (usvalSlice
    ((usvalYonedaNoBot.{0, v} unitInterval isTotallyConnected_unitInterval).obj X).obj n) a.2
  exact ⟨(Equiv.finite_iff e).mpr (hB a).1, (Nat.card_congr e).symm ▸ (hB a).2⟩

/-- Finite bottomless Yoneda embedding `y_fin : Δ × (0, 1] ⥤ FinSFuzNoBotCat`
(`EPMetAndMetRe.tex:783-787`). -/
@[implicit_reducible]
def finYonedaNoBot : SimplexCategory × NonBot unitInterval ⥤ FinSFuzNoBotCat.{v} :=
  subcatYoneda isFinSFuzPresheafProp.{v} isFinSFuzPresheaf_uliftYoneda.{v} ⋙
    finSFuzNoBotEquivPresheaf.{v}.inverse

/-- Finite Yoneda embedding `y_fin : Δ × (0, 1] ⥤ FinSFuzCat` (`EPMetAndMetRe.tex:783-787`). -/
@[implicit_reducible]
def finYoneda : SimplexCategory × NonBot unitInterval ⥤ FinSFuzCat.{v} :=
  isFiniteSFuzProp.{v}.lift (usvalYoneda.{0, v} unitInterval isTotallyConnected_unitInterval)
    isFiniteSFuz_uliftYoneda

end FinYoneda

/-! ## Finite Classical Fuzzy Sets and Restricted Equivalences (`Def:FinClassical`,
`Thm:FinEquivCM`, `Cor:RestrictedEquiv`) -/

section FinClassicalEquivalences

/-- A classical fuzzy set is finite if its underlying carrier type is finite (`Def:FinClassical`).
-/
def IsFiniteCFuz (X : CFuzCat.{v}) : Prop := Finite X.carrier

/-- `ObjectProperty` carving out `FinCFuzCat` inside `CFuzCat`. -/
def isFiniteCFuzProp : ObjectProperty CFuzCat.{v} := IsFiniteCFuz

/-- Category `Fin(CFuz)` of finite classical fuzzy sets (`Def:FinClassical`). -/
abbrev FinCFuzCat : Type (v + 1) := (isFiniteCFuzProp.{v}).FullSubcategory

/-- Category `Fin(CFuz)^{Δᵒᵖ}` of simplicial finite classical fuzzy sets (`Def:FinClassical`). -/
abbrev SimpFinCFuzCat : Type (v + 1) := SimplicialObject FinCFuzCat.{v}

/-- Every `X : FinCFuzCat` maps under Barr's `M` to a finite fuzzy set (`Thm:FinEquivCM`). -/
theorem isFiniteFuzzySet_mValObj (X : FinCFuzCat.{v}) :
    IsFiniteFuzzySet ((mValFunctor isTotallyConnected_unitInterval).obj X.obj) := by
  have _instFin : Finite X.obj.carrier := X.property
  refine ⟨Nat.card X.obj.carrier + 1, fun a ↦ ?_⟩
  let e : ((mValFunctor isTotallyConnected_unitInterval).obj X.obj).obj.obj.obj (op a.1) ≃
      { x : X.obj.carrier // a.1 ≤ (X.obj.val x).1 } :=
    { toFun := fun s ↦ ⟨mSectionGet a.2 s, mSectionGet_le a.2 s⟩
      invFun := fun p ↦ .elem a.2 p.1 p.2
      left_inv := fun s ↦ mSection_elem_get a.2 s
      right_inv := fun _ ↦ rfl }
  have _instSub : Finite { x : X.obj.carrier // a.1 ≤ (X.obj.val x).1 } := inferInstance
  exact ⟨(Equiv.finite_iff e).mpr _instSub, Nat.lt_succ_of_le
    ((Nat.card_congr e).le.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective))⟩

/-- For any finite fuzzy set `Y`, every exact-level set `Y^{= a}` with `a < l_Y` is empty
(repairing the statement in `Thm:FinEquivCM`, which wrote `a ≤ l_Y` while `Y^{= l_Y}` is nonempty
for nonempty `Y`). -/
theorem isEmpty_exactLevel_of_lt_finFuzzyMinLevel {Y : FuzCat.{v}} (hY : IsFiniteFuzzySet Y)
    {a : NonBot unitInterval} (ha : a < finFuzzyMinLevel hY) :
    IsEmpty (exactLevel Y a) := ⟨fun x ↦ by
  obtain ⟨y, hy⟩ := (res_bijective_of_le_finFuzzyMinLevel hY ha.le).2 x.1
  exact x.2 ha y hy⟩

/-- Every section `x ∈ Y^{= a}` of a finite fuzzy set `Y` lies at level `a ∈ [l_Y, 1]`
(`Thm:FinEquivCM`, repaired from `(l_Y, 1]` to `[l_Y, 1]`). -/
theorem finFuzzyMinLevel_le_of_exactLevel {Y : FuzCat.{v}} (hY : IsFiniteFuzzySet Y)
    {a : NonBot unitInterval} (x : exactLevel Y a) : finFuzzyMinLevel hY ≤ a :=
  le_of_not_gt fun hlt ↦ (isEmpty_exactLevel_of_lt_finFuzzyMinLevel hY hlt).false x

/-- Bijection `C(Y) ≃ Σ a ∈ [l_Y, 1], Y^{= a}` (`Thm:FinEquivCM`, repaired range). -/
def finCValCarrierEquivUpperLevels {Y : FuzCat.{v}} (hY : IsFiniteFuzzySet Y) :
    (cValObj Y).carrier ≃ Σ a : { a : NonBot unitInterval // finFuzzyMinLevel hY ≤ a },
      exactLevel Y a.1 where
  toFun p := ⟨⟨p.1, finFuzzyMinLevel_le_of_exactLevel hY p.2⟩, p.2⟩
  invFun q := ⟨q.1.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bijection `C(Y) ≃ Y^{\ge l_Y}` (`Thm:FinEquivCM`). -/
def finCValEquivMinLevel {Y : FuzCat.{v}} (hY : IsFiniteFuzzySet Y) :
    (cValObj Y).carrier ≃ Y.obj.obj.obj (op (finFuzzyMinLevel hY).1) where
  toFun p := res Y.obj.obj (Subtype.coe_le_coe.mpr (finFuzzyMinLevel_le_of_exactLevel hY p.2)) p.2.1
  invFun y := liftToTrueLevel Y (finFuzzyMinLevel hY) y
  left_inv p := (eq_liftToTrueLevel_of_exactLevel Y
    (Subtype.coe_le_coe.mpr (finFuzzyMinLevel_le_of_exactLevel hY p.2)) _ p.2.1 p.2.2 rfl).symm
  right_inv y := liftToTrueLevel_res_eq Y (finFuzzyMinLevel hY) y

/-- Converse functor `C` maps `FinFuzCat` into `FinCFuzCat` (`Thm:FinEquivCM`). -/
theorem isFiniteCFuz_cValObj (Y : FinFuzCat.{v}) :
    IsFiniteCFuz ((cValFunctor unitInterval).obj Y.obj) :=
  (Equiv.finite_iff (finCValEquivMinLevel Y.property)).mpr
    (Y.property.finite_level (finFuzzyMinLevel Y.property))

/-- Restricted functor `Fin(M) : FinCFuzCat ⥤ FinFuzCat` (`Thm:FinEquivCM`). -/
@[implicit_reducible]
def finMValFunctor : FinCFuzCat.{v} ⥤ FinFuzCat.{v} where
  obj X := ⟨(mValFunctor isTotallyConnected_unitInterval).obj X.obj, isFiniteFuzzySet_mValObj X⟩
  map f := ObjectProperty.homMk ((mValFunctor isTotallyConnected_unitInterval).map f.hom)

/-- Restricted functor `Fin(C) : FinFuzCat ⥤ FinCFuzCat` (`Thm:FinEquivCM`). -/
@[implicit_reducible]
def finCValFunctor : FinFuzCat.{v} ⥤ FinCFuzCat.{v} where
  obj Y := ⟨(cValFunctor unitInterval).obj Y.obj, isFiniteCFuz_cValObj Y⟩
  map α := ObjectProperty.homMk ((cValFunctor unitInterval).map α.hom)

/-- `Thm:FinEquivCM`: equivalence of categories `FinCFuzCat ≌ FinFuzCat` restricting
`equivCFuzFuz`. -/
@[implicit_reducible]
def finEquivCFuzFinFuz : FinCFuzCat.{v} ≌ FinFuzCat.{v} where
  functor := finMValFunctor
  inverse := finCValFunctor
  unitIso := NatIso.ofComponents
    (fun X ↦ ⟨ObjectProperty.homMk (equivCFuzFuz.unitIso.hom.app X.obj),
      ObjectProperty.homMk (equivCFuzFuz.unitIso.inv.app X.obj),
      ObjectProperty.hom_ext _ (equivCFuzFuz.unitIso.hom_inv_id_app X.obj),
      ObjectProperty.hom_ext _ (equivCFuzFuz.unitIso.inv_hom_id_app X.obj)⟩)
    fun f ↦ ObjectProperty.hom_ext _ (equivCFuzFuz.unitIso.hom.naturality f.hom)
  counitIso := NatIso.ofComponents
    (fun Y ↦ ⟨ObjectProperty.homMk (equivCFuzFuz.counitIso.hom.app Y.obj),
      ObjectProperty.homMk (equivCFuzFuz.counitIso.inv.app Y.obj),
      ObjectProperty.hom_ext _ (equivCFuzFuz.counitIso.hom_inv_id_app Y.obj),
      ObjectProperty.hom_ext _ (equivCFuzFuz.counitIso.inv_hom_id_app Y.obj)⟩)
    fun α ↦ ObjectProperty.hom_ext _ (equivCFuzFuz.counitIso.hom.naturality α.hom)
  functor_unitIso_comp X :=
    ObjectProperty.hom_ext _ (equivCFuzFuz.functor_unitIso_comp X.obj)

/-- Inclusion functor `SimpFinCFuzCat ⥤ SimpCFuzCat` forgetting finiteness levelwise. -/
@[implicit_reducible]
def simpFinCFuzInclusion : SimpFinCFuzCat.{v} ⥤ SimpCFuzCat.{v} :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ FinCFuzCat.{v} CFuzCat.{v}).obj
    isFiniteCFuzProp.{v}.ι

/-- Equivalence `SimpFinCFuzCat ≌ SimplicialObject FinFuzCat` induced by `finEquivCFuzFinFuz`
(`Cor:RestrictedEquiv`). -/
@[implicit_reducible]
def simpFinCFuzEquivSimpFinFuz : SimpFinCFuzCat.{v} ≌ SimplicialObject FinFuzCat.{v} :=
  finEquivCFuzFinFuz.congrRight

/-- Every simplicial finite classical fuzzy set maps under `SM` into `FinSFuzCat`
(`Cor:RestrictedEquiv`). -/
theorem isFiniteSFuz_smFunctor (S : SimpFinCFuzCat.{v}) :
    IsFiniteSFuz (equivSimpCFuzSFuz.functor.obj (simpFinCFuzInclusion.obj S)) := by
  intro n
  obtain ⟨B, hB⟩ := isFiniteFuzzySet_mValObj (S.obj (op n))
  refine ⟨B, fun a ↦ ?_⟩
  have heq :
      (usvalSliceVal (equivSimpCFuzSFuz.functor.obj (simpFinCFuzInclusion.obj S)) n).obj.obj.obj
          (op a.1) =
        ((mValFunctor isTotallyConnected_unitInterval).obj (S.obj (op n)).obj).obj.obj.obj
          (op a.1) := by
    rw [usvalSliceVal_obj_obj]
    exact (smFunctor_obj_obj isTotallyConnected_unitInterval
        (simpFinCFuzInclusion.obj S) n a.1).trans
      (mValFunctor_obj_obj isTotallyConnected_unitInterval (S.obj (op n)).obj (op a.1)).symm
  exact heq ▸ hB a

/-- Restricted functor `Fin(SM) : SimpFinCFuzCat ⥤ FinSFuzCat` (`Cor:RestrictedEquiv`). -/
@[implicit_reducible]
def finSMFunctor : SimpFinCFuzCat.{v} ⥤ FinSFuzCat.{v} where
  obj S := ⟨equivSimpCFuzSFuz.functor.obj (simpFinCFuzInclusion.obj S), isFiniteSFuz_smFunctor S⟩
  map α := ObjectProperty.homMk (equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusion.map α))
  map_id S := ObjectProperty.hom_ext isFiniteSFuzProp
    (equivSimpCFuzSFuz.functor.map_id (simpFinCFuzInclusion.obj S))
  map_comp α β := ObjectProperty.hom_ext isFiniteSFuzProp
    (equivSimpCFuzSFuz.functor.map_comp (simpFinCFuzInclusion.map α)
      (simpFinCFuzInclusion.map β))

/-- Restricted functor `Fin(SC) : FinSFuzCat ⥤ SimpFinCFuzCat` (`Cor:RestrictedEquiv`). -/
@[implicit_reducible]
def finSCFunctor : FinSFuzCat.{v} ⥤ SimpFinCFuzCat.{v} where
  obj S :=
    { obj := fun n ↦
        ⟨(equivSimpCFuzSFuz.inverse.obj S.obj).obj n,
          isFiniteCFuz_cValObj ⟨usvalSliceVal S.obj n.unop, S.property n.unop⟩⟩
      map := fun g ↦ ObjectProperty.homMk ((equivSimpCFuzSFuz.inverse.obj S.obj).map g)
      map_id := fun n ↦ ObjectProperty.hom_ext isFiniteCFuzProp
        ((equivSimpCFuzSFuz.inverse.obj S.obj).map_id n)
      map_comp := fun g h ↦ ObjectProperty.hom_ext isFiniteCFuzProp
        ((equivSimpCFuzSFuz.inverse.obj S.obj).map_comp g h) }
  map α :=
    { app := fun n ↦ ObjectProperty.homMk ((equivSimpCFuzSFuz.inverse.map α.hom).app n)
      naturality := fun {_ _} g ↦
        ObjectProperty.hom_ext isFiniteCFuzProp
          ((equivSimpCFuzSFuz.inverse.map α.hom).naturality g) }
  map_id S := NatTrans.ext (funext fun n ↦ ObjectProperty.hom_ext isFiniteCFuzProp
    (congrArg (fun η : equivSimpCFuzSFuz.inverse.obj S.obj ⟶
        equivSimpCFuzSFuz.inverse.obj S.obj ↦ η.app n)
      (equivSimpCFuzSFuz.inverse.map_id S.obj)))
  map_comp {S _ U} α β := NatTrans.ext (funext fun n ↦ ObjectProperty.hom_ext isFiniteCFuzProp
    (congrArg (fun η : equivSimpCFuzSFuz.inverse.obj S.obj ⟶
        equivSimpCFuzSFuz.inverse.obj U.obj ↦ η.app n)
      (equivSimpCFuzSFuz.inverse.map_comp α.hom β.hom)))

@[simp]
theorem finSMFunctor_obj_obj (S : SimpFinCFuzCat.{v}) :
    (finSMFunctor.obj S).obj = equivSimpCFuzSFuz.functor.obj (simpFinCFuzInclusion.obj S) :=
  rfl

@[simp]
theorem finSMFunctor_map_hom {S T : SimpFinCFuzCat.{v}} (α : S ⟶ T) :
    (finSMFunctor.map α).hom = equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusion.map α) :=
  rfl

@[simp]
theorem finSCFunctor_obj_obj (S : FinSFuzCat.{v}) (n : SimplexCategoryᵒᵖ) :
    ((finSCFunctor.obj S).obj n).obj = (equivSimpCFuzSFuz.inverse.obj S.obj).obj n :=
  rfl

@[simp]
theorem finSCFunctor_map_app_hom {S T : FinSFuzCat.{v}} (α : S ⟶ T) (n : SimplexCategoryᵒᵖ) :
    ((finSCFunctor.map α).app n).hom = (equivSimpCFuzSFuz.inverse.map α.hom).app n :=
  rfl

/-- Canonical componentwise identity `simpFinCFuzInclusion.obj (finSCFunctor.obj S) ≅`
`equivSimpCFuzSFuz.inverse.obj S.obj`. -/
def simpFinCFuzInclusionFinSCIso (S : FinSFuzCat.{v}) :
    simpFinCFuzInclusion.obj (finSCFunctor.obj S) ≅ equivSimpCFuzSFuz.inverse.obj S.obj :=
  NatIso.ofComponents (fun n ↦ Iso.refl ((equivSimpCFuzSFuz.inverse.obj S.obj).obj n))
    fun {_ _} g ↦ by
      change (equivSimpCFuzSFuz.inverse.obj S.obj).map g ≫ 𝟙 _ =
        𝟙 _ ≫ (equivSimpCFuzSFuz.inverse.obj S.obj).map g
      rw [Category.comp_id, Category.id_comp]

/-- Unit isomorphism of `finEquivSimpCFuzSFuz`. -/
def finEquivUnitIso :
    𝟭 SimpFinCFuzCat.{v} ≅ finSMFunctor.{v} ⋙ finSCFunctor.{v} :=
  NatIso.ofComponents
    (fun S ↦ NatIso.ofComponents
      (fun n ↦
        ⟨ObjectProperty.homMk
            ((equivSimpCFuzSFuz.unitIso.hom.app (simpFinCFuzInclusion.obj S)).app n),
          ObjectProperty.homMk
            ((equivSimpCFuzSFuz.unitIso.inv.app (simpFinCFuzInclusion.obj S)).app n),
          ObjectProperty.hom_ext isFiniteCFuzProp
            (congrArg (fun η : simpFinCFuzInclusion.obj S ⟶ simpFinCFuzInclusion.obj S ↦ η.app n)
              (equivSimpCFuzSFuz.unitIso.hom_inv_id_app (simpFinCFuzInclusion.obj S))),
          ObjectProperty.hom_ext isFiniteCFuzProp
            (congrArg (fun η : equivSimpCFuzSFuz.inverse.obj
                (equivSimpCFuzSFuz.functor.obj (simpFinCFuzInclusion.obj S)) ⟶ _ ↦ η.app n)
              (equivSimpCFuzSFuz.unitIso.inv_hom_id_app (simpFinCFuzInclusion.obj S)))⟩)
      fun {_ _} f ↦ ObjectProperty.hom_ext isFiniteCFuzProp
        ((equivSimpCFuzSFuz.unitIso.hom.app (simpFinCFuzInclusion.obj S)).naturality f))
    fun {S _} α ↦ NatTrans.ext (funext fun n ↦ ObjectProperty.hom_ext isFiniteCFuzProp
      (congrArg (fun η : simpFinCFuzInclusion.obj S ⟶ _ ↦ η.app n)
        (equivSimpCFuzSFuz.unitIso.hom.naturality (simpFinCFuzInclusion.map α))))

/-- Counit isomorphism of `finEquivSimpCFuzSFuz`. -/
def finEquivCounitIso :
    finSCFunctor.{v} ⋙ finSMFunctor.{v} ≅ 𝟭 FinSFuzCat.{v} :=
  NatIso.ofComponents
    (fun S ↦
      ⟨ObjectProperty.homMk (equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso S).hom ≫
          equivSimpCFuzSFuz.counitIso.hom.app S.obj),
        ObjectProperty.homMk (equivSimpCFuzSFuz.counitIso.inv.app S.obj ≫
          equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso S).inv),
        ObjectProperty.hom_ext isFiniteSFuzProp (by
          change (equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso S).hom ≫
              equivSimpCFuzSFuz.counitIso.hom.app S.obj) ≫
            (equivSimpCFuzSFuz.counitIso.inv.app S.obj ≫
              equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso S).inv) = 𝟙 _
          rw [Category.assoc, Iso.hom_inv_id_app_assoc, ← equivSimpCFuzSFuz.functor.map_comp,
            Iso.hom_inv_id, equivSimpCFuzSFuz.functor.map_id]),
        ObjectProperty.hom_ext isFiniteSFuzProp (by
          change (equivSimpCFuzSFuz.counitIso.inv.app S.obj ≫
              equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso S).inv) ≫
            (equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso S).hom ≫
              equivSimpCFuzSFuz.counitIso.hom.app S.obj) = 𝟙 _
          rw [Category.assoc, ← equivSimpCFuzSFuz.functor.map_comp_assoc, Iso.inv_hom_id,
            equivSimpCFuzSFuz.functor.map_id, Category.id_comp, Iso.inv_hom_id_app])⟩)
    fun {S T} α ↦ ObjectProperty.hom_ext isFiniteSFuzProp (by
      change equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusion.map (finSCFunctor.map α)) ≫
          (equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso T).hom ≫
            equivSimpCFuzSFuz.counitIso.hom.app T.obj) =
        (equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso S).hom ≫
          equivSimpCFuzSFuz.counitIso.hom.app S.obj) ≫ α.hom
      have hnat : simpFinCFuzInclusion.map (finSCFunctor.map α) ≫
            (simpFinCFuzInclusionFinSCIso T).hom =
          (simpFinCFuzInclusionFinSCIso S).hom ≫ equivSimpCFuzSFuz.inverse.map α.hom := by
        refine NatTrans.ext (funext fun n ↦ ?_)
        change (equivSimpCFuzSFuz.inverse.map α.hom).app n ≫ 𝟙 _ =
          𝟙 _ ≫ (equivSimpCFuzSFuz.inverse.map α.hom).app n
        rw [Category.comp_id, Category.id_comp]
      have hmap := congrArg equivSimpCFuzSFuz.functor.map hnat
      rw [equivSimpCFuzSFuz.functor.map_comp, equivSimpCFuzSFuz.functor.map_comp] at hmap
      calc
        equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusion.map (finSCFunctor.map α)) ≫
            (equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso T).hom ≫
              equivSimpCFuzSFuz.counitIso.hom.app T.obj)
            = (equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusion.map (finSCFunctor.map α)) ≫
                equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso T).hom) ≫
              equivSimpCFuzSFuz.counitIso.hom.app T.obj := (Category.assoc _ _ _).symm
        _ = (equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso S).hom ≫
                equivSimpCFuzSFuz.functor.map (equivSimpCFuzSFuz.inverse.map α.hom)) ≫
              equivSimpCFuzSFuz.counitIso.hom.app T.obj := by rw [hmap]
        _ = equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso S).hom ≫
              (equivSimpCFuzSFuz.functor.map (equivSimpCFuzSFuz.inverse.map α.hom) ≫
                equivSimpCFuzSFuz.counitIso.hom.app T.obj) := Category.assoc _ _ _
        _ = (equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso S).hom ≫
              equivSimpCFuzSFuz.counitIso.hom.app S.obj) ≫ α.hom := by
            have hnat₂ : equivSimpCFuzSFuz.functor.map (equivSimpCFuzSFuz.inverse.map α.hom) ≫
                equivSimpCFuzSFuz.counitIso.hom.app T.obj =
              equivSimpCFuzSFuz.counitIso.hom.app S.obj ≫ α.hom :=
              equivSimpCFuzSFuz.counitIso.hom.naturality α.hom
            rw [hnat₂, Category.assoc])

/-- `Cor:RestrictedEquiv`: equivalence of categories `SimpFinCFuzCat ≌ FinSFuzCat` restricting
`equivSimpCFuzSFuz`. -/
@[implicit_reducible]
def finEquivSimpCFuzSFuz : SimpFinCFuzCat.{v} ≌ FinSFuzCat.{v} where
  functor := finSMFunctor
  inverse := finSCFunctor
  unitIso := finEquivUnitIso
  counitIso := finEquivCounitIso
  functor_unitIso_comp S := ObjectProperty.hom_ext isFiniteSFuzProp (by
    change equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusion.map (finEquivUnitIso.hom.app S)) ≫
        (equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso (finSMFunctor.obj S)).hom ≫
          equivSimpCFuzSFuz.counitIso.hom.app (finSMFunctor.obj S).obj) = 𝟙 _
    have hcomp : simpFinCFuzInclusion.map (finEquivUnitIso.hom.app S) ≫
          (simpFinCFuzInclusionFinSCIso (finSMFunctor.obj S)).hom =
        equivSimpCFuzSFuz.unitIso.hom.app (simpFinCFuzInclusion.obj S) := by
      refine NatTrans.ext (funext fun n ↦ ?_)
      change (equivSimpCFuzSFuz.unitIso.hom.app (simpFinCFuzInclusion.obj S)).app n ≫ 𝟙 _ =
        (equivSimpCFuzSFuz.unitIso.hom.app (simpFinCFuzInclusion.obj S)).app n
      exact Category.comp_id _
    calc
      equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusion.map (finEquivUnitIso.hom.app S)) ≫
          (equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusionFinSCIso (finSMFunctor.obj S)).hom ≫
            equivSimpCFuzSFuz.counitIso.hom.app (finSMFunctor.obj S).obj)
          = (equivSimpCFuzSFuz.functor.map (simpFinCFuzInclusion.map (finEquivUnitIso.hom.app S)) ≫
              equivSimpCFuzSFuz.functor.map
                (simpFinCFuzInclusionFinSCIso (finSMFunctor.obj S)).hom) ≫
            equivSimpCFuzSFuz.counitIso.hom.app (finSMFunctor.obj S).obj :=
          (Category.assoc _ _ _).symm
      _ = equivSimpCFuzSFuz.functor.map
            (equivSimpCFuzSFuz.unitIso.hom.app (simpFinCFuzInclusion.obj S)) ≫
            equivSimpCFuzSFuz.counitIso.hom.app (finSMFunctor.obj S).obj := by
          rw [← equivSimpCFuzSFuz.functor.map_comp, hcomp]
      _ = 𝟙 _ := equivSimpCFuzSFuz.functor_unitIso_comp (simpFinCFuzInclusion.obj S))

end FinClassicalEquivalences

end

end Papers.arxiv_2603_03375
