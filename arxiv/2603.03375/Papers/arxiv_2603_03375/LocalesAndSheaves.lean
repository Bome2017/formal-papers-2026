module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Wegmann, "The Theory behind UMAP?",
   arXiv:2603.03375 (v1), https://arxiv.org/abs/2603.03375v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Order.Category.Frm
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Topology.Category.Locale
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.UnitInterval

/-!
# Locales and Sheaves on Locales (Sections 2.6–2.7)

Formalizes Sections 2.6–2.7 of David Wegmann, *"The Theory behind UMAP?"* (`arXiv:2603.03375v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `posetFunctorEquivOrderHom`, `localeHom_iff_preservesFiniteProducts_and_coproducts`: functor
  monotonicity equivalence and repaired categorical limit/colimit characterization of locale
  morphisms (`Rem:MorphismOfLocales`).
* `constIccLeft`, `constIccLeft_isFrameHom_iff`, `constIccLeft_counterexample_unitInterval`:
  constant interval map characterization (`Example:MorphismsOfLocales` bullet 1).
* `expNegUnit`, `negLogOrderIso`, `negLogLocaleIso`, `negLogDualOrderIso`, `negLogDualLocaleIso`:
  `-log` and `exp(-·)` frame/locale isomorphisms (`Example:MorphismsOfLocales` bullet 2).
* `NonBot`, `IsTotallyConnected`, `isTotallyConnected_unitInterval`,
  `isTotallyConnected_ennreal_dual`, `prod_sSup_eq`, `prod_sInf_eq`: non-bottom preservation
  (`Rem:IsoBottom`), totally connected locales, and product locale joins/meets.
* `IsLocaleSheaf`, `SheafCat`, `SheafNoBotCat`, `extendBot`, `sheafEquivSheafNoBot`,
  `sheafPushforward`, `sheafFunctor`, `sheafCatIsoOfLocaleIso`: Barr's sheaves on locales,
  bottomless sheaf equivalence, and functoriality.

## Source correspondence

* `Example:Locales` (`sections/Preliminaries.tex:514–522`)
* `Rem:MorphismOfLocales` (`sections/Preliminaries.tex:537–539`)
* `Example:MorphismsOfLocales` (`sections/Preliminaries.tex:541–550`)
* `Rem:IsoBottom` (`sections/Preliminaries.tex:554–560`)
* `Def:SheavesOnLocales`, `Rem:SheafEmptyCover`, `Def:LiftBot`, `Lem:ExtendToSheaf`,
  `Def:SheavesOnLocalesNoBot`, `Cor:EquivSheafStSheaf`, `Def:GeometricMorphism`,
  `Def:SheafFunctor`, `Cor:SheafIso` (`sections/Preliminaries.tex:636–750`)

## Formalization Notes

* `Rem:MorphismOfLocales` (`sections/Preliminaries.tex:537–539`) swaps finite products (meets) and
  arbitrary coproducts (joins) on poset categories; repaired in
  `localeHom_iff_preservesFiniteProducts_and_coproducts` with counterexample in
  `ErrataWitnesses.lean`.
* `Example:MorphismsOfLocales` bullet 1 (`sections/Preliminaries.tex:543`): the constant map
  `[c, d] → [a, b]`, `x ↦ a`, preserves `⊤` iff `a = b` (`constIccLeft_isFrameHom_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2603_03375

open CategoryTheory CategoryTheory.Limits Opposite Order

universe u v w

noncomputable section

/-! ### Section 2.6: Locales -/

/-- Local instance witnessing `0 ≤ (1 : ℝ)` for `Set.Icc` complete-lattice instances on
`unitInterval`. -/
local instance instFactZeroLeOne : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-- A poset `(P, ≤)` inherits a category structure whose morphisms witness `p ≤ q`. -/
@[instance_reducible]
def posetCategory (P : Type u) [PartialOrder P] : Category P := inferInstance

theorem posetHom_nonempty_iff {P : Type u} [PartialOrder P] {p q : P} :
    Nonempty (p ⟶ q) ↔ p ≤ q := ⟨fun ⟨h⟩ ↦ leOfHom h, fun h ↦ ⟨homOfLE h⟩⟩

theorem posetHom_subsingleton {P : Type u} [PartialOrder P] {p q : P} :
    Subsingleton (p ⟶ q) := inferInstance

theorem frame_inf_iSup_eq {L : Type u} [Order.Frame L] {ι : Sort*} (b : L) (a : ι → L) :
    b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i := inf_iSup_eq b a
theorem top_eq_sSup_univ {L : Type u} [Order.Frame L] : (⊤ : L) = sSup Set.univ := sSup_univ.symm
theorem bot_eq_sSup_empty {L : Type u} [Order.Frame L] : (⊥ : L) = sSup (∅ : Set L) :=
  sSup_empty.symm

/-- Open subsets of a space, closed intervals `[a, b]` and `[a, b]ᵒᵈ`, `unitInterval`,
`unitIntervalᵒᵈ`, `ℝ≥0∞`, and `ℝ≥0∞ᵒᵈ` all form locales (`Order.Frame`). In `αᵒᵈ`, `≤` reverses
so joins (`sSup`, `⨆`) and meets (`sInf`, `⨅`) become infima and suprema in `α`. -/
@[instance_reducible] def opensFrame (X : Type u) [TopologicalSpace X] :
    Order.Frame (TopologicalSpace.Opens X) := inferInstance
/-- Closed intervals `[a, b]` form a frame (`Order.Frame`). -/
@[instance_reducible] def iccFrame (a b : ℝ) [Fact (a ≤ b)] :
    Order.Frame (Set.Icc a b) := inferInstance
/-- Order-dual closed intervals `[a, b]ᵒᵈ` form a frame (`Order.Frame`). -/
@[instance_reducible] def iccDualFrame (a b : ℝ) [Fact (a ≤ b)] :
    Order.Frame (Set.Icc a b)ᵒᵈ := inferInstance
/-- The unit interval `[0, 1]` forms a frame (`Order.Frame`). -/
@[instance_reducible] def unitIntervalFrame : Order.Frame unitInterval := inferInstance
/-- The order-dual unit interval `[0, 1]ᵒᵈ` forms a frame (`Order.Frame`). -/
@[instance_reducible] def unitIntervalDualFrame : Order.Frame unitIntervalᵒᵈ := inferInstance
/-- Extended non-negative reals `ℝ≥0∞` form a frame (`Order.Frame`). -/
@[instance_reducible] def ennrealFrame : Order.Frame ENNReal := inferInstance
/-- The order-dual extended non-negative reals `ℝ≥0∞ᵒᵈ` form a frame (`Order.Frame`). -/
@[instance_reducible] def ennrealDualFrame : Order.Frame ENNRealᵒᵈ := inferInstance

theorem orderDual_sSup_eq {α : Type u} [CompleteLattice α] (S : Set αᵒᵈ) :
    OrderDual.ofDual (sSup S) = sInf (OrderDual.toDual ⁻¹' S) := ofDual_sSup S
theorem orderDual_sInf_eq {α : Type u} [CompleteLattice α] (S : Set αᵒᵈ) :
    OrderDual.ofDual (sInf S) = sSup (OrderDual.toDual ⁻¹' S) := ofDual_sInf S
theorem orderDual_iSup_eq {α : Type u} [CompleteLattice α] {ι : Sort*} (f : ι → αᵒᵈ) :
    OrderDual.ofDual (⨆ i, f i) = ⨅ i, OrderDual.ofDual (f i) := ofDual_iSup f
theorem orderDual_iInf_eq {α : Type u} [CompleteLattice α] {ι : Sort*} (f : ι → αᵒᵈ) :
    OrderDual.ofDual (⨅ i, f i) = ⨆ i, OrderDual.ofDual (f i) := ofDual_iInf f
theorem orderDual_top_bot_eq {α : Type u} [LE α] [OrderBot α] [OrderTop α] :
    (⊤ : αᵒᵈ) = OrderDual.toDual (⊥ : α) ∧ (⊥ : αᵒᵈ) = OrderDual.toDual (⊤ : α) := ⟨rfl, rfl⟩

/-- Underlying inverse-image frame homomorphism `L' → L` of a locale morphism `φ : L ⟶ L'`. -/
def localeHomFun {L L' : Locale.{u}} (φ : L ⟶ L') : FrameHom L' L := φ.unop.hom

/-- Package a frame homomorphism `f : FrameHom L' L` as a locale morphism
`Locale.of L ⟶ Locale.of L'`. -/
def mkLocaleHom {L L' : Type u} [Order.Frame L] [Order.Frame L']
    (f : FrameHom L' L) : Locale.of L ⟶ Locale.of L' := (Frm.ofHom f).op

@[simp] theorem localeHomFun_id (L : Locale.{u}) : localeHomFun (𝟙 L) = FrameHom.id L := rfl
@[simp] theorem localeHomFun_comp {L₁ L₂ L₃ : Locale.{u}} (φ : L₁ ⟶ L₂) (ψ : L₂ ⟶ L₃) :
    localeHomFun (φ ≫ ψ) = (localeHomFun φ).comp (localeHomFun ψ) := rfl
@[simp] theorem localeHomFun_mkLocaleHom {L L' : Type u} [Order.Frame L] [Order.Frame L']
    (f : FrameHom L' L) : localeHomFun (mkLocaleHom f) = f := rfl
@[simp] theorem mkLocaleHom_localeHomFun {L L' : Type u} [Order.Frame L] [Order.Frame L']
    (φ : Locale.of L ⟶ Locale.of L') : mkLocaleHom (localeHomFun φ) = φ := rfl
theorem localeHomFun_mono {L L' : Locale.{u}} (φ : L ⟶ L') : Monotone (localeHomFun φ) :=
  OrderHomClass.mono (localeHomFun φ)

/-- Poset-category functor `L' ⥤ L` induced by `φ : L ⟶ L'` (`Rem:MorphismOfLocales`). -/
def localeHomFunctor {L L' : Locale.{u}} (φ : L ⟶ L') : L' ⥤ L := (localeHomFun_mono φ).functor

@[simp]
theorem localeHomFunctor_obj {L L' : Locale.{u}} (φ : L ⟶ L') (x : L') :
    (localeHomFunctor φ).obj x = localeHomFun φ x := rfl

/-- Equivalence between functors `P ⥤ Q` on poset categories and monotone maps `P →o Q`
(`Rem:MorphismOfLocales`: the functor axioms correspond to monotonicity). -/
def posetFunctorEquivOrderHom (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] :
    (P ⥤ Q) ≃ (P →o Q) :=
  OrderHom.equivFunctor.symm

/-- A map `f : P → Q` between posets is the object map of a functor `P ⥤ Q` iff `f` is monotone
(`Rem:MorphismOfLocales`). -/
theorem monotone_iff_exists_functor {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) : Monotone f ↔ ∃ F : P ⥤ Q, F.obj = f :=
  ⟨fun hf ↦ ⟨hf.functor, rfl⟩, fun ⟨F, hF⟩ ↦ hF ▸ F.monotone⟩

theorem localeHomFunctor_map_top {L L' : Locale.{u}} (φ : L ⟶ L') :
    (localeHomFunctor φ).obj (⊤ : L') = (⊤ : L) := map_top (localeHomFun φ)
theorem localeHomFunctor_map_inf {L L' : Locale.{u}} (φ : L ⟶ L') (x y : L') :
    (localeHomFunctor φ).obj (x ⊓ y) =
      (localeHomFunctor φ).obj x ⊓ (localeHomFunctor φ).obj y := map_inf (localeHomFun φ) x y
theorem localeHomFunctor_map_sSup {L L' : Locale.{u}} (φ : L ⟶ L') (S : Set L') :
    (localeHomFunctor φ).obj (sSup S) = sSup ((localeHomFunctor φ).obj '' S) :=
  map_sSup (localeHomFun φ) S

private lemma lattice_iInf_fin_succ {α : Type*} [CompleteLattice α] {n : ℕ}
    (h : Discrete (Fin (n + 1)) → α) :
    (⨅ j : Discrete (Fin (n + 1)), h j) =
      h ⟨0⟩ ⊓ ⨅ i : Discrete (Fin n), h ⟨i.as.succ⟩ := by
  refine le_antisymm
    (le_inf (iInf_le h ⟨0⟩) (le_iInf fun i ↦ iInf_le h ⟨i.as.succ⟩))
    (le_iInf fun j ↦ ?_)
  rcases Fin.eq_zero_or_eq_succ j.as with h0 | ⟨k, hk⟩
  · have hj : j = ⟨0⟩ := Discrete.ext h0
    rw [hj]; exact inf_le_left
  · have hj : j = ⟨k.succ⟩ := Discrete.ext hk
    rw [hj]; exact inf_le_of_right_le (iInf_le (fun i : Discrete (Fin n) ↦ h ⟨i.as.succ⟩) ⟨k⟩)

private lemma frameHom_map_iInf_fin {L L' : Type*} [Order.Frame L] [Order.Frame L']
    (f : FrameHom L' L) : ∀ {n : ℕ} (g : Discrete (Fin n) → L'),
      f (⨅ j : Discrete (Fin n), g j) = ⨅ j : Discrete (Fin n), f (g j)
  | 0, g => by
    have h1 : (⨅ j : Discrete (Fin 0), g j) = ⊤ :=
      eq_top_iff.mpr (le_iInf fun j ↦ Fin.elim0 j.as)
    have h2 : (⨅ j : Discrete (Fin 0), f (g j)) = ⊤ :=
      eq_top_iff.mpr (le_iInf fun j ↦ Fin.elim0 j.as)
    rw [h1, h2, map_top]
  | n + 1, g => by
    rw [lattice_iInf_fin_succ g, map_inf, frameHom_map_iInf_fin f (fun i ↦ g ⟨i.as.succ⟩),
      ← lattice_iInf_fin_succ (fun j ↦ f (g j))]

/-- Every locale morphism `φ : L ⟶ L'` induces a functor `L' ⥤ L` preserving finite products
(meets) (`Rem:MorphismOfLocales`, repaired). -/
theorem preservesFiniteProducts_localeHomFunctor {L L' : Type u}
    [Order.Frame L] [Order.Frame L'] (φ : Locale.of L ⟶ Locale.of L') :
    PreservesFiniteProducts (localeHomFunctor φ) := by
  refine ⟨fun n ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  have hglb : IsGLB (Set.range K.obj) c.pt := Preorder.isGLB_of_isLimit K hc
  have hpt : c.pt = ⨅ j : Discrete (Fin n), K.obj j := hglb.iInf_eq.symm
  refine Preorder.isLimitOfIsGLB (K ⋙ localeHomFunctor φ) _ ?_
  have hrange : Set.range ((K ⋙ localeHomFunctor φ).obj) =
      Set.range (fun j : Discrete (Fin n) ↦ localeHomFun φ (K.obj j)) := by
    ext y; exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj⟩⟩
  rw [hrange]
  have hmap : ((localeHomFunctor φ).mapCone c).pt =
      ⨅ j : Discrete (Fin n), localeHomFun φ (K.obj j) := by
    change localeHomFun φ c.pt = _
    rw [hpt, frameHom_map_iInf_fin (localeHomFun φ)]
  rw [hmap]
  exact isGLB_iInf

/-- Every locale morphism `φ : L ⟶ L'` induces a functor `L' ⥤ L` preserving arbitrary small
coproducts (joins) (`Rem:MorphismOfLocales`, repaired). -/
theorem preservesCoproducts_localeHomFunctor {L L' : Type u}
    [Order.Frame L] [Order.Frame L'] (φ : Locale.of L ⟶ Locale.of L') (ι : Type v) :
    PreservesColimitsOfShape (Discrete ι) (localeHomFunctor φ) := by
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have hlub : IsLUB (Set.range K.obj) c.pt := Preorder.isLUB_of_isColimit K hc
  have hpt : c.pt = ⨆ j : Discrete ι, K.obj j := hlub.iSup_eq.symm
  refine Preorder.isColimitOfIsLUB (K ⋙ localeHomFunctor φ) _ ?_
  have hrange : Set.range ((K ⋙ localeHomFunctor φ).obj) =
      Set.range (fun j : Discrete ι ↦ localeHomFun φ (K.obj j)) := by
    ext y; exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj⟩⟩
  rw [hrange]
  have hmap : ((localeHomFunctor φ).mapCocone c).pt =
      ⨆ j : Discrete ι, localeHomFun φ (K.obj j) := by
    change localeHomFun φ c.pt = _
    rw [hpt, map_iSup (localeHomFun φ)]
  rw [hmap]
  exact isLUB_iSup

/-- Repaired `Rem:MorphismOfLocales` (`sections/Preliminaries.tex:537–539`): a functor `F : L' ⥤ L`
between locales arises from a morphism of locales `Locale.of L ⟶ Locale.of L'` if and only if `F`
preserves finite products (meets, including the terminal object `⊤`) and arbitrary coproducts
(joins). -/
theorem localeHom_iff_preservesFiniteProducts_and_coproducts {L L' : Type u}
    [Order.Frame L] [Order.Frame L'] (F : L' ⥤ L) :
    (∃ φ : Locale.of L ⟶ Locale.of L', localeHomFunctor φ = F) ↔
      (PreservesFiniteProducts F ∧ ∀ (ι : Type u), PreservesColimitsOfShape (Discrete ι) F) := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨preservesFiniteProducts_localeHomFunctor φ,
      fun ι ↦ preservesCoproducts_localeHomFunctor φ ι⟩
  · rintro ⟨hfin, hcoprod⟩
    have _ : PreservesFiniteProducts F := hfin
    have htop : F.obj (⊤ : L') = (⊤ : L) := by
      let emp : Fin 0 → L' := Fin.elim0
      let c₀ : Cone (Discrete.functor emp) :=
        Fan.mk (⨅ i, emp i) fun j : Fin 0 ↦ homOfLE (iInf_le emp j)
      have hc : IsLimit (F.mapCone c₀) :=
        isLimitOfPreserves F (Preorder.isLimitIInf emp)
      have hglb := Preorder.isGLB_of_isLimit (Discrete.functor emp ⋙ F) hc
      have hemp : Set.range ((Discrete.functor emp ⋙ F).obj) = ∅ := by
        ext y; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨j⟩, _⟩; exact Fin.elim0 j
      rw [hemp] at hglb
      have hpt : (F.mapCone c₀).pt = F.obj (⊤ : L') := by
        change F.obj (⨅ i : Fin 0, emp i) = F.obj (⊤ : L')
        congr 1; exact eq_top_iff.mpr (le_iInf fun i ↦ Fin.elim0 i)
      rw [hpt] at hglb
      simpa only [sInf_empty] using hglb.sInf_eq.symm
    have hinf : ∀ x y : L', F.obj (x ⊓ y) = F.obj x ⊓ F.obj y := fun x y ↦ by
      let pairFun : Fin 2 → L' := fun j ↦ if j = 0 then x else y
      have hle_pair : ∀ j : Fin 2, x ⊓ y ≤ pairFun j := fun j ↦ by
        dsimp only [pairFun]; split_ifs <;> simp
      let c₂ : Cone (Discrete.functor pairFun) :=
        Fan.mk (x ⊓ y) fun j : Fin 2 ↦ homOfLE (hle_pair j)
      have hlim : IsLimit c₂ := by
        refine Preorder.isLimitOfIsGLB (Discrete.functor pairFun) c₂ ?_
        have hr : Set.range (Discrete.functor pairFun).obj = {x, y} := by
          ext z; simp only [Set.mem_range, Discrete.functor_obj_eq_as, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          refine ⟨fun ⟨⟨j⟩, hj⟩ ↦ ?_, fun hz ↦ ?_⟩
          · fin_cases j <;> simp [pairFun] at hj <;> simp [hj]
          · exact hz.elim (fun h ↦ ⟨⟨0⟩, h.symm⟩) (fun h ↦ ⟨⟨1⟩, h.symm⟩)
        rw [hr]; exact isGLB_pair
      have hc : IsLimit (F.mapCone c₂) := isLimitOfPreserves F hlim
      have hglb := Preorder.isGLB_of_isLimit (Discrete.functor pairFun ⋙ F) hc
      have hrF : Set.range ((Discrete.functor pairFun ⋙ F).obj) = {F.obj x, F.obj y} := by
        ext z; simp only [Functor.comp_obj, Set.mem_range, Discrete.functor_obj_eq_as,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨⟨j⟩, hj⟩ ↦ ?_, fun hz ↦ ?_⟩
        · fin_cases j <;> simp [pairFun] at hj <;> simp [hj]
        · exact hz.elim (fun h ↦ ⟨⟨0⟩, h.symm⟩) (fun h ↦ ⟨⟨1⟩, h.symm⟩)
      rw [hrF] at hglb
      exact hglb.unique isGLB_pair
    have hsSup : ∀ S : Set L', F.obj (sSup S) = sSup (F.obj '' S) := fun S ↦ by
      have _ : PreservesColimitsOfShape (Discrete S) F := hcoprod S
      let fam : S → L' := Subtype.val
      let cc : Cocone (Discrete.functor fam) :=
        Cofan.mk (sSup S) fun s : S ↦ homOfLE (le_sSup s.2)
      have hcolim : IsColimit cc := by
        refine Preorder.isColimitOfIsLUB (Discrete.functor fam) cc ?_
        have hr : Set.range (Discrete.functor fam).obj = S := by
          ext z; exact ⟨fun ⟨⟨s⟩, hs⟩ ↦ hs ▸ s.2, fun hz ↦ ⟨⟨⟨z, hz⟩⟩, rfl⟩⟩
        rw [hr]; exact isLUB_sSup S
      have hc : IsColimit (F.mapCocone cc) := isColimitOfPreserves F hcolim
      have hlub := Preorder.isLUB_of_isColimit (Discrete.functor fam ⋙ F) hc
      have hrF : Set.range ((Discrete.functor fam ⋙ F).obj) = F.obj '' S := by
        ext z; exact ⟨fun ⟨⟨s⟩, hs⟩ ↦ ⟨s.1, s.2, hs⟩, fun ⟨a, ha, hz⟩ ↦ ⟨⟨⟨a, ha⟩⟩, hz⟩⟩
      rw [hrF] at hlub
      exact hlub.unique (isLUB_sSup (F.obj '' S))
    let fh : FrameHom L' L :=
      { toFun := F.obj
        map_inf' := hinf
        map_top' := htop
        map_sSup' := hsSup }
    refine ⟨mkLocaleHom fh, ?_⟩
    exact OrderHom.equivFunctor.symm.injective (OrderHom.ext _ _ rfl)

/-- Constant map `[c, d] → [a, b]` taking every element to the left endpoint `a`. -/
def constIccLeft (a b c d : ℝ) (hab : a ≤ b) : Set.Icc c d → Set.Icc a b :=
  fun _ ↦ ⟨a, le_rfl, hab⟩

theorem constIccLeft_map_inf (a b c d : ℝ) [Fact (a ≤ b)] (x y : Set.Icc c d) :
    constIccLeft a b c d Fact.out (x ⊓ y) =
      constIccLeft a b c d Fact.out x ⊓ constIccLeft a b c d Fact.out y := by simp [constIccLeft]

theorem constIccLeft_map_sSup (a b c d : ℝ) [Fact (a ≤ b)] [Fact (c ≤ d)]
    (S : Set (Set.Icc c d)) :
    constIccLeft a b c d Fact.out (sSup S) = sSup (constIccLeft a b c d Fact.out '' S) := by
  by_cases hS : S.Nonempty
  · exact le_antisymm (le_sSup ⟨hS.some, hS.some_mem, rfl⟩)
      (sSup_le fun _ ⟨_, _, h⟩ ↦ h ▸ le_rfl)
  · obtain rfl := Set.not_nonempty_iff_eq_empty.mp hS
    rw [Set.image_empty, sSup_empty (α := Set.Icc a b)]; exact Subtype.ext rfl

theorem constIccLeft_map_top_iff (a b c d : ℝ) [hab : Fact (a ≤ b)] [Fact (c ≤ d)] :
    constIccLeft a b c d hab.out (⊤ : Set.Icc c d) = (⊤ : Set.Icc a b) ↔ a = b :=
  ⟨fun h ↦ le_antisymm hab.out (congrArg Subtype.val h).ge,
    fun h ↦ by subst h; exact Subtype.ext rfl⟩

/-- The constant map `x ↦ a` from `[c, d]` to `[a, b]` preserves finite meets and arbitrary
joins if and only if `a = b`. -/
theorem constIccLeft_isFrameHom_iff (a b c d : ℝ) [hab : Fact (a ≤ b)] [Fact (c ≤ d)] :
    (constIccLeft a b c d hab.out ⊤ = ⊤ ∧
      (∀ x y : Set.Icc c d,
        constIccLeft a b c d hab.out (x ⊓ y) =
          constIccLeft a b c d hab.out x ⊓ constIccLeft a b c d hab.out y) ∧
      (∀ S : Set (Set.Icc c d),
        constIccLeft a b c d hab.out (sSup S) =
          sSup (constIccLeft a b c d hab.out '' S))) ↔ a = b :=
  ⟨fun h ↦ (constIccLeft_map_top_iff a b c d).mp h.1, fun h ↦
    ⟨(constIccLeft_map_top_iff a b c d).mpr h,
      constIccLeft_map_inf a b c d, constIccLeft_map_sSup a b c d⟩⟩

theorem constIccLeft_not_frameHom_of_lt {a b c d : ℝ} (hlt : a < b) [Fact (a ≤ b)]
    [Fact (c ≤ d)] :
    ¬ ∃ f : FrameHom (Set.Icc c d) (Set.Icc a b),
      (f : Set.Icc c d → Set.Icc a b) = constIccLeft a b c d hlt.le := by
  rintro ⟨f, hf⟩; have htop : f ⊤ = ⊤ := map_top f; rw [hf] at htop
  exact hlt.ne ((constIccLeft_map_top_iff a b c d).mp htop)

/-- Concrete counterexample: for `[0, 1]`, `constIccLeft 0 1 0 1` sends `⊤ = 1` to `0 ≠ 1 = ⊤`. -/
theorem constIccLeft_counterexample_unitInterval :
    constIccLeft 0 1 0 1 zero_le_one (⊤ : unitInterval) ≠ (⊤ : unitInterval) :=
  fun h ↦ absurd ((constIccLeft_map_top_iff 0 1 0 1).mp h) zero_ne_one

/-- When `a = b`, `x ↦ a` defines a locale morphism `Locale.of [a, b] ⟶ Locale.of [c, d]`. -/
def constIccLeftLocaleHom (a b c d : ℝ) [hab : Fact (a ≤ b)] [Fact (c ≤ d)] (h : a = b) :
    Locale.of (Set.Icc a b) ⟶ Locale.of (Set.Icc c d) :=
  mkLocaleHom
    { toFun := constIccLeft a b c d hab.out
      map_inf' := constIccLeft_map_inf a b c d
      map_top' := (constIccLeft_map_top_iff a b c d).mpr h
      map_sSup' := constIccLeft_map_sSup a b c d }

/-- Exponential map `t ↦ exp(-t) : [0, ∞] → [0, 1]` sending `⊤` (`∞`) to `0` and finite `t` to
`exp(-t.toReal)` (`Example:MorphismsOfLocales`). -/
def expNegUnit (t : ENNReal) : unitInterval :=
  if t = ⊤ then 0
  else ⟨Real.exp (-t.toReal), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

@[simp] theorem expNegUnit_top : expNegUnit ⊤ = 0 := by simp [expNegUnit]

theorem expNegUnit_ne_zero {t : ENNReal} (ht : t ≠ ⊤) : expNegUnit t ≠ 0 := by
  simp only [expNegUnit, ht, ↓reduceIte]
  exact fun h ↦ (Real.exp_pos (-t.toReal)).ne' (congrArg Subtype.val h)

@[simp] theorem coe_expNegUnit {t : ENNReal} (ht : t ≠ ⊤) :
    (expNegUnit t : ℝ) = Real.exp (-t.toReal) := by
  simp [expNegUnit, ht]

/-- Order isomorphism `unitIntervalᵒᵈ ≃o ENNReal` sending `x ↦ -log x` (`0 ↦ ∞`) and inverse
`t ↦ exp(-t)` (`∞ ↦ 0`). -/
def negLogOrderIso : unitIntervalᵒᵈ ≃o ENNReal where
  toFun x :=
    if OrderDual.ofDual x = 0 then ⊤ else ENNReal.ofReal (-Real.log (OrderDual.ofDual x).1)
  invFun t := OrderDual.toDual (expNegUnit t)
  left_inv x := by
    dsimp only; let y := OrderDual.ofDual x; by_cases hx : y = 0
    · simp only [y, hx, ↓reduceIte, expNegUnit_top]
      exact (OrderDual.ofDual_inj.mp hx.symm).trans rfl
    · have hy_pos : (0 : ℝ) < y.1 := lt_of_le_of_ne y.2.1 (unitInterval.coe_ne_zero.mpr hx).symm
      have hnn : 0 ≤ -Real.log y.1 := neg_nonneg.mpr (Real.log_nonpos y.2.1 y.2.2)
      simp only [y, hx, ↓reduceIte, expNegUnit, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hnn,
        neg_neg, Real.exp_log hy_pos]
      exact congrArg OrderDual.toDual (Subtype.ext rfl)
  right_inv t := by
    dsimp only; by_cases ht : t = ⊤
    · simp [ht]
    · simp [ht, expNegUnit_ne_zero ht]
  map_rel_iff' {a b} := by
    let a' := OrderDual.ofDual a; let b' := OrderDual.ofDual b
    change (if a' = 0 then ⊤ else ENNReal.ofReal (-Real.log a'.1)) ≤
      (if b' = 0 then ⊤ else ENNReal.ofReal (-Real.log b'.1)) ↔ b' ≤ a'
    by_cases ha : a' = 0 <;> by_cases hb : b' = 0
    · simp [ha, hb]
    · have hb_pos : (0 : ℝ) < b'.1 := lt_of_le_of_ne b'.2.1 (unitInterval.coe_ne_zero.mpr hb).symm
      simp only [ha, hb, ↓reduceIte, top_le_iff, ENNReal.ofReal_ne_top, false_iff, not_le]
      exact Subtype.coe_lt_coe.mp hb_pos
    · simp only [ha, hb, ↓reduceIte, le_top, true_iff]; exact bot_le
    · have ha_pos : (0 : ℝ) < a'.1 := lt_of_le_of_ne a'.2.1 (unitInterval.coe_ne_zero.mpr ha).symm
      have hb_pos : (0 : ℝ) < b'.1 := lt_of_le_of_ne b'.2.1 (unitInterval.coe_ne_zero.mpr hb).symm
      have hnn : 0 ≤ -Real.log b'.1 := neg_nonneg.mpr (Real.log_nonpos b'.2.1 b'.2.2)
      simp only [ha, hb, ↓reduceIte, ENNReal.ofReal_le_ofReal_iff hnn, neg_le_neg_iff,
        Real.log_le_log_iff hb_pos ha_pos, Subtype.coe_le_coe]

theorem negLogOrderIso_toDual_zero :
    negLogOrderIso (OrderDual.toDual (0 : unitInterval)) = ⊤ := by simp [negLogOrderIso]
theorem negLogOrderIso_top :
    negLogOrderIso (⊤ : unitIntervalᵒᵈ) = ⊤ := negLogOrderIso_toDual_zero
theorem negLogOrderIso_toDual_one :
    negLogOrderIso (OrderDual.toDual (1 : unitInterval)) = 0 := by simp [negLogOrderIso]
theorem negLogOrderIso_bot :
    negLogOrderIso (⊥ : unitIntervalᵒᵈ) = 0 := negLogOrderIso_toDual_one
@[simp] theorem negLogOrderIso_apply_of_pos {x : unitInterval} (hx : 0 < x) :
    negLogOrderIso (OrderDual.toDual x) = ENNReal.ofReal (-Real.log (x : ℝ)) := by
  simp [negLogOrderIso, hx.ne']
theorem negLogOrderIso_symm_top :
    negLogOrderIso.symm ⊤ = OrderDual.toDual (0 : unitInterval) :=
  negLogOrderIso.symm_apply_eq.mpr negLogOrderIso_toDual_zero.symm
@[simp] theorem negLogOrderIso_symm_zero :
    negLogOrderIso.symm 0 = OrderDual.toDual (1 : unitInterval) :=
  negLogOrderIso.symm_apply_eq.mpr negLogOrderIso_toDual_one.symm
@[simp] theorem negLogOrderIso_symm_apply_coe_of_ne_top {t : ENNReal} (ht : t ≠ ⊤) :
    ((OrderDual.ofDual (negLogOrderIso.symm t) : unitInterval) : ℝ) = Real.exp (-t.toReal) := by
  simp [negLogOrderIso, coe_expNegUnit ht]

/-- Frame isomorphism `unitIntervalᵒᵈ ≅ ENNReal` induced by `-log` and `exp(-·)`. -/
def negLogFrameIso : Frm.of unitIntervalᵒᵈ ≅ Frm.of ENNReal :=
  Frm.Iso.mk (α := Frm.of unitIntervalᵒᵈ) (β := Frm.of ENNReal) negLogOrderIso
/-- Locale isomorphism `Locale.of ENNReal ≅ Locale.of unitIntervalᵒᵈ` via `-log` and `exp(-·)`. -/
def negLogLocaleIso : Locale.of ENNReal ≅ Locale.of unitIntervalᵒᵈ := negLogFrameIso.op

theorem localeHomFun_negLogLocaleIso_hom (x : unitIntervalᵒᵈ) :
    localeHomFun negLogLocaleIso.hom x = negLogOrderIso x := rfl
theorem localeHomFun_negLogLocaleIso_inv (t : ENNReal) :
    localeHomFun negLogLocaleIso.inv t = negLogOrderIso.symm t := rfl

/-- Dual order isomorphism `unitInterval ≃o ENNRealᵒᵈ` induced by `-log` and `exp(-·)`,
sending `(0, 1]` onto `[0, ∞)`. -/
def negLogDualOrderIso : unitInterval ≃o ENNRealᵒᵈ where
  toFun x := OrderDual.toDual (negLogOrderIso (OrderDual.toDual x))
  invFun t := OrderDual.ofDual (negLogOrderIso.symm (OrderDual.ofDual t))
  left_inv x := negLogOrderIso.left_inv (OrderDual.toDual x)
  right_inv t := negLogOrderIso.right_inv (OrderDual.ofDual t)
  map_rel_iff' {a b} :=
    negLogOrderIso.map_rel_iff (a := OrderDual.toDual b) (b := OrderDual.toDual a)

@[simp] theorem negLogDualOrderIso_zero : negLogDualOrderIso (0 : unitInterval) = ⊥ :=
  congrArg OrderDual.toDual negLogOrderIso_toDual_zero
theorem negLogDualOrderIso_one : negLogDualOrderIso (1 : unitInterval) = ⊤ :=
  congrArg OrderDual.toDual negLogOrderIso_toDual_one
@[simp] theorem negLogDualOrderIso_apply_of_pos {x : unitInterval} (hx : 0 < x) :
    negLogDualOrderIso x = OrderDual.toDual (ENNReal.ofReal (-Real.log (x : ℝ))) :=
  congrArg OrderDual.toDual (negLogOrderIso_apply_of_pos hx)
theorem negLogDualOrderIso_symm_bot : negLogDualOrderIso.symm (⊥ : ENNRealᵒᵈ) = 0 :=
  congrArg OrderDual.ofDual negLogOrderIso_symm_top
theorem negLogDualOrderIso_symm_top : negLogDualOrderIso.symm (⊤ : ENNRealᵒᵈ) = 1 :=
  congrArg OrderDual.ofDual negLogOrderIso_symm_zero
@[simp] theorem negLogDualOrderIso_symm_apply_coe_of_ne_bot {t : ENNRealᵒᵈ} (ht : t ≠ ⊥) :
    (negLogDualOrderIso.symm t : ℝ) = Real.exp (-(OrderDual.ofDual t).toReal) :=
  negLogOrderIso_symm_apply_coe_of_ne_top (fun h ↦ ht (by simpa using congrArg OrderDual.toDual h))

/-- Frame isomorphism `unitInterval ≅ ENNRealᵒᵈ` induced by `-log` and `exp(-·)`. -/
def negLogDualFrameIso : Frm.of unitInterval ≅ Frm.of ENNRealᵒᵈ :=
  Frm.Iso.mk (α := Frm.of unitInterval) (β := Frm.of ENNRealᵒᵈ) negLogDualOrderIso
/-- Locale isomorphism `Locale.of ENNRealᵒᵈ ≅ Locale.of unitInterval` via `-log` and `exp(-·)`. -/
def negLogDualLocaleIso : Locale.of ENNRealᵒᵈ ≅ Locale.of unitInterval := negLogDualFrameIso.op

theorem localeHomFun_negLogDualLocaleIso_hom (x : unitInterval) :
    localeHomFun negLogDualLocaleIso.hom x = negLogDualOrderIso x := rfl
theorem localeHomFun_negLogDualLocaleIso_inv (t : ENNRealᵒᵈ) :
    localeHomFun negLogDualLocaleIso.inv t = negLogDualOrderIso.symm t := rfl

/-- Subtype of non-bottom elements `L_{≠ ⊥}` of a bounded-below partial order. -/
abbrev NonBot (L : Type u) [PartialOrder L] [OrderBot L] : Type u := { a : L // a ≠ ⊥ }

/-- An isomorphism of locales `φ : L ≅ L'` maps non-bottom elements of `L'` to non-bottom
elements of `L`. -/
theorem localeIso_map_ne_bot {L L' : Locale.{u}} (φ : L ≅ L') {a : L'} (ha : a ≠ ⊥) :
    localeHomFun φ.hom a ≠ ⊥ := by
  intro hbot
  have hinv : localeHomFun (φ.inv ≫ φ.hom) a = a := by rw [φ.inv_hom_id]; rfl
  simp only [localeHomFun_comp, FrameHom.comp_apply, hbot, map_bot] at hinv; exact ha hinv.symm

/-- Non-bottom restriction `NonBot L' → NonBot L` induced by a locale isomorphism `φ : L ≅ L'`. -/
def localeIsoMapNonBot {L L' : Locale.{u}} (φ : L ≅ L') : NonBot L' → NonBot L :=
  fun a ↦ ⟨localeHomFun φ.hom a.1, localeIso_map_ne_bot φ a.2⟩

/-- A locale is totally connected if the meet of any two non-bottom elements is non-bottom. -/
def IsTotallyConnected (L : Type u) [SemilatticeInf L] [OrderBot L] : Prop :=
  ∀ ⦃a b : L⦄, a ≠ ⊥ → b ≠ ⊥ → a ⊓ b ≠ ⊥

theorem isTotallyConnected_of_linearOrder {L : Type u} [LinearOrder L] [OrderBot L] :
    IsTotallyConnected L := fun a b ha hb ↦ by
  rcases le_total a b with h | h <;> [rwa [inf_eq_left.mpr h]; rwa [inf_eq_right.mpr h]]

theorem isTotallyConnected_Icc (a b : ℝ) [Fact (a ≤ b)] :
    IsTotallyConnected (Set.Icc a b) := isTotallyConnected_of_linearOrder
theorem isTotallyConnected_Icc_dual (a b : ℝ) [Fact (a ≤ b)] :
    IsTotallyConnected (Set.Icc a b)ᵒᵈ := isTotallyConnected_of_linearOrder
theorem isTotallyConnected_unitInterval :
    IsTotallyConnected unitInterval := isTotallyConnected_of_linearOrder
theorem isTotallyConnected_unitInterval_dual :
    IsTotallyConnected unitIntervalᵒᵈ := isTotallyConnected_of_linearOrder
theorem isTotallyConnected_ennreal :
    IsTotallyConnected ENNReal := isTotallyConnected_of_linearOrder
theorem isTotallyConnected_ennreal_dual :
    IsTotallyConnected ENNRealᵒᵈ := isTotallyConnected_of_linearOrder

theorem prod_sSup_eq {α β : Type*} [CompleteLattice α] [CompleteLattice β] (S : Set (α × β)) :
    sSup S = (sSup (Prod.fst '' S), sSup (Prod.snd '' S)) :=
  Prod.ext (Prod.fst_sSup S) (Prod.snd_sSup S)

theorem prod_sInf_eq {α β : Type*} [CompleteLattice α] [CompleteLattice β] (S : Set (α × β)) :
    sInf S = (sInf (Prod.fst '' S), sInf (Prod.snd '' S)) :=
  Prod.ext (Prod.fst_sInf S) (Prod.snd_sInf S)

/-- The product locale `[0, 1] × [0, 1]` is not totally connected (`(0, 1) ⊓ (1, 0) = (0, 0)`). -/
theorem not_isTotallyConnected_unitInterval_prod :
    ¬ IsTotallyConnected (unitInterval × unitInterval) := fun htc ↦ by
  have h1 : ((0 : unitInterval), (1 : unitInterval)) ≠ ⊥ :=
    fun h ↦ one_ne_zero (congrArg (fun p : unitInterval × unitInterval ↦ (p.2 : ℝ)) h)
  have h2 : ((1 : unitInterval), (0 : unitInterval)) ≠ ⊥ :=
    fun h ↦ one_ne_zero (congrArg (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ)) h)
  apply htc h1 h2; ext <;> simp

/-! ### Section 2.7: Sheaves on Locales -/

/-- Restriction map `F_{a ≥ b} : F(a) → F(b)` of a presheaf `F : Pᵒᵖ ⥤ Type v` on a preorder. -/
def res {P : Type u} [Preorder P] (F : Pᵒᵖ ⥤ Type v) {a b : P} (h : b ≤ a) :
    F.obj (op a) → F.obj (op b) := F.map (homOfLE h).op

@[simp] theorem res_refl {P : Type u} [Preorder P] (F : Pᵒᵖ ⥤ Type v) (a : P)
    (x : F.obj (op a)) : res F (le_refl a) x = x := by simp [res]
@[simp] theorem res_comp {P : Type u} [Preorder P] (F : Pᵒᵖ ⥤ Type v) {a b c : P}
    (hbc : c ≤ b) (hab : b ≤ a) (x : F.obj (op a)) :
    res F hbc (res F hab x) = res F (hbc.trans hab) x := by
  dsimp only [res]; rw [← types_comp_apply, ← F.map_comp, ← op_comp, homOfLE_comp]
theorem res_naturality {P : Type u} [Preorder P] {F G : Pᵒᵖ ⥤ Type v} (α : F ⟶ G)
    {a b : P} (h : b ≤ a) (x : F.obj (op a)) :
    α.app (op b) (res F h x) = res G h (α.app (op a) x) :=
  ConcreteCategory.congr_hom (α.naturality (homOfLE h).op) x

/-- Cover condition `a = ⨆ i, c i`, compatibility on `c i ⊓ c j`, and Barr's sheaf condition. -/
def IsLocaleCover {L : Type u} [Order.Frame L] {ι : Sort*} (a : L) (c : ι → L) : Prop :=
  a = ⨆ i, c i
theorem isLocaleCover_iff {L : Type u} [Order.Frame L] {ι : Sort*} (a : L) (c : ι → L) :
    IsLocaleCover a c ↔ a = ⨆ i, c i := Iff.rfl
/-- Compatibility condition `res (x i) = res (x j)` on pairwise meets `c i ⊓ c j`. -/
def IsCompatibleFamily {L : Type u} [Order.Frame L] (F : Lᵒᵖ ⥤ Type v) {ι : Sort*}
    (c : ι → L) (x : ∀ i, F.obj (op (c i))) : Prop :=
  ∀ i j, res F inf_le_left (x i) = res F inf_le_right (x j)
/-- Barr's sheaf condition for a presheaf `F : Lᵒᵖ ⥤ Type v` on a locale `L`. -/
def IsLocaleSheaf {L : Type u} [Order.Frame L] (F : Lᵒᵖ ⥤ Type v) : Prop :=
  ∀ {ι : Type u} (a : L) (c : ι → L) (hc : IsLocaleCover a c)
    (x : ∀ i, F.obj (op (c i))), IsCompatibleFamily F c x →
    ∃! g : F.obj (op a), ∀ i, res F ((le_iSup c i).trans_eq hc.symm) g = x i

/-- Gluing along covers indexed by an arbitrary universe `Type w` follows from `IsLocaleSheaf`. -/
theorem IsLocaleSheaf.gluing {L : Type u} [Order.Frame L] {F : Lᵒᵖ ⥤ Type v}
    (hF : IsLocaleSheaf F) {ι : Type w} (a : L) (c : ι → L) (hc : IsLocaleCover a c)
    (x : ∀ i, F.obj (op (c i))) (hx : IsCompatibleFamily F c x) :
    ∃! g : F.obj (op a), ∀ i, res F ((le_iSup c i).trans_eq hc.symm) g = x i := by
  let J : Type u := Set.range c; let c' : J → L := Subtype.val
  have hc' : IsLocaleCover a c' := by
    rw [IsLocaleCover, hc]
    refine le_antisymm (iSup_le fun i ↦ le_iSup c' ⟨c i, i, rfl⟩) (iSup_le fun j ↦ ?_)
    rcases j.2 with ⟨i, hi⟩; dsimp only [c']; rw [← hi]; exact le_iSup c i
  let idx : J → ι := fun j ↦ Classical.choose j.2
  have hidx (j : J) : c (idx j) = c' j := Classical.choose_spec j.2
  let x' : ∀ j : J, F.obj (op (c' j)) := fun j ↦ res F (hidx j).symm.le (x (idx j))
  have hx' : IsCompatibleFamily F c' x' := fun j₁ j₂ ↦ by
    have hinf := inf_le_inf (hidx j₁).symm.le (hidx j₂).symm.le
    simpa only [x', res_comp] using congrArg (res F hinf) (hx (idx j₁) (idx j₂))
  have hx_eq (i : ι) : x' ⟨c i, i, rfl⟩ = x i := by
    let j : J := ⟨c i, i, rfl⟩
    simpa only [x', j, res_comp, res_refl] using
      (congrArg (res F (le_inf le_rfl (hidx j).symm.le)) (hx i (idx j))).symm
  obtain ⟨g, hg, huniq⟩ := hF a c' hc' x' hx'
  exact ⟨g, fun i ↦ by simpa [hx_eq i, res_comp] using hg ⟨c i, i, rfl⟩,
    fun g' hg' ↦ huniq g' fun j ↦ by simp [x', res_comp, ← hg' (idx j)]⟩

/-- `IsLocaleSheaf F` is equivalent to the sheaf condition over covers indexed by
`Type (max u w)`. -/
theorem isLocaleSheaf_iff_forall {L : Type u} [Order.Frame L] (F : Lᵒᵖ ⥤ Type v) :
    IsLocaleSheaf F ↔
      ∀ {ι : Type (max u w)} (a : L) (c : ι → L) (hc : IsLocaleCover a c)
        (x : ∀ i, F.obj (op (c i))), IsCompatibleFamily F c x →
        ∃! g : F.obj (op a), ∀ i, res F ((le_iSup c i).trans_eq hc.symm) g = x i := by
  refine ⟨fun hF _ ↦ hF.gluing, fun h ι a c hc x hx ↦ ?_⟩
  let c' : ULift.{w} ι → L := fun i ↦ c i.down
  have hc' : IsLocaleCover a c' := by
    rw [IsLocaleCover, hc]
    exact le_antisymm (iSup_le fun i ↦ le_iSup c' ⟨i⟩) (iSup_le fun j ↦ le_iSup c j.down)
  obtain ⟨g, hg, huniq⟩ := h a c' hc' (fun j ↦ x j.down) (fun j₁ j₂ ↦ hx j₁.down j₂.down)
  exact ⟨g, fun i ↦ hg ⟨i⟩, fun g' hg' ↦ huniq g' fun j ↦ hg' j.down⟩

/-- The `ObjectProperty` carving out sheaves on a locale `L`, and category `Sh(L)`. -/
def isLocaleSheafProp (L : Type u) [Order.Frame L] : ObjectProperty (Lᵒᵖ ⥤ Type v) :=
  IsLocaleSheaf
/-- Category `Sh(L)` of sheaves on a locale `L`. -/
abbrev SheafCat (L : Type u) [Order.Frame L] : Type (max u (v + 1)) :=
  (isLocaleSheafProp.{u, v} L).FullSubcategory

/-- Empty-cover remark: for any sheaf `F` on `L`, `F(⊥)` has a unique element. -/
@[instance_reducible]
def isLocaleSheaf_bot_unique {L : Type u} [Order.Frame L] {F : Lᵒᵖ ⥤ Type v}
    (hF : IsLocaleSheaf F) : Unique (F.obj (op ⊥)) := by
  have hc : IsLocaleCover (⊥ : L) (PEmpty.elim : PEmpty.{u + 1} → L) := by simp [IsLocaleCover]
  have hx : IsCompatibleFamily F (PEmpty.elim : PEmpty.{u + 1} → L)
      (fun i ↦ PEmpty.elim i) := fun i ↦ PEmpty.elim i
  have hex := hF ⊥ PEmpty.elim hc (fun i ↦ PEmpty.elim i) hx
  exact ⟨⟨Classical.choose hex⟩, fun y ↦ (Classical.choose_spec hex).2 y fun i ↦ PEmpty.elim i⟩

theorem isLocaleSheaf_bot_equiv_punit {L : Type u} [Order.Frame L] {F : Lᵒᵖ ⥤ Type v}
    (hF : IsLocaleSheaf F) : Nonempty (F.obj (op ⊥) ≃ PUnit) :=
  ⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ (isLocaleSheaf_bot_unique hF).default,
    fun x ↦ ((isLocaleSheaf_bot_unique hF).uniq x).symm, fun _ ↦ rfl⟩⟩

theorem isLocaleSheaf_subsingleton_of_eq_bot {L : Type u} [Order.Frame L] {F : Lᵒᵖ ⥤ Type v}
    (hF : IsLocaleSheaf F) {b : L} (hb : b = ⊥) (u v : F.obj (op b)) : u = v := by
  subst hb; exact (isLocaleSheaf_bot_unique hF).uniq u ▸ (isLocaleSheaf_bot_unique hF).uniq v ▸ rfl

/-- Alias for the non-bottom poset `L_{≠ ⊥}` of a locale `L`. -/
abbrev NonBotPoset (L : Type u) [PartialOrder L] [OrderBot L] : Type u := NonBot L

section
variable {L : Type u} [PartialOrder L] [OrderBot L]

/-- Carrier type of the bottom-extension `F^⊥` of `F : (NonBot L)ᵒᵖ ⥤ Type v` at `a`. -/
inductive LiftBotVal (F : (NonBot L)ᵒᵖ ⥤ Type v) (a : L) : Type v
  | bot : a = ⊥ → LiftBotVal F a
  | val (ha : a ≠ ⊥) : F.obj (op ⟨a, ha⟩) → LiftBotVal F a

/-- Extract the value in `F a` from `LiftBotVal F a` given `a ≠ ⊥`. -/
def liftBotValGet {F : (NonBot L)ᵒᵖ ⥤ Type v} {a : L} (ha : a ≠ ⊥) :
    LiftBotVal F a → F.obj (op ⟨a, ha⟩)
  | .bot h => False.elim (ha h)
  | .val _ x => x

@[simp] theorem liftBotValGet_val {F : (NonBot L)ᵒᵖ ⥤ Type v} {a : L} (ha ha' : a ≠ ⊥)
    (x : F.obj (op ⟨a, ha'⟩)) : liftBotValGet ha (.val ha' x) = x := rfl
@[simp] theorem val_liftBotValGet {F : (NonBot L)ᵒᵖ ⥤ Type v} {a : L} (ha : a ≠ ⊥)
    (x : LiftBotVal F a) : LiftBotVal.val ha (liftBotValGet ha x) = x := by
  cases x with | bot h => exact False.elim (ha h) | val _ _ => rfl
theorem liftBotVal_val_inj {F : (NonBot L)ᵒᵖ ⥤ Type v} {a : L} {ha₁ ha₂ : a ≠ ⊥}
    {x₁ : F.obj (op ⟨a, ha₁⟩)} {x₂ : F.obj (op ⟨a, ha₂⟩)}
    (h : LiftBotVal.val ha₁ x₁ = LiftBotVal.val ha₂ x₂) : x₁ = x₂ :=
  congrArg (liftBotValGet ha₁) h
theorem liftBotVal_subsingleton_of_eq_bot {F : (NonBot L)ᵒᵖ ⥤ Type v} {a : L} (ha : a = ⊥)
    (x y : LiftBotVal F a) : x = y := by
  cases x with
  | bot _ => cases y with | bot _ => rfl | val hb _ => exact False.elim (hb ha)
  | val ha' _ => exact False.elim (ha' ha)

/-- Equivalence `LiftBotVal F a ≃ PUnit` when `a = ⊥`. -/
def liftBotValBotEquiv (F : (NonBot L)ᵒᵖ ⥤ Type v) {a : L} (ha : a = ⊥) :
    LiftBotVal F a ≃ PUnit :=
  ⟨fun _ ↦ PUnit.unit, fun _ ↦ .bot ha, fun _ ↦ liftBotVal_subsingleton_of_eq_bot ha _ _,
    fun _ ↦ rfl⟩
/-- Equivalence `LiftBotVal F a ≃ F a` when `a ≠ ⊥`. -/
def liftBotValNeBotEquiv (F : (NonBot L)ᵒᵖ ⥤ Type v) {a : L} (ha : a ≠ ⊥) :
    LiftBotVal F a ≃ F.obj (op ⟨a, ha⟩) :=
  ⟨liftBotValGet ha, .val ha, val_liftBotValGet ha, fun _ ↦ rfl⟩

/-- Restriction map on `LiftBotVal F` along `b ≤ a`. -/
def liftBotMap (F : (NonBot L)ᵒᵖ ⥤ Type v) {a b : L} (h : b ≤ a) :
    LiftBotVal F a → LiftBotVal F b
  | .bot ha => .bot (le_bot_iff.mp (h.trans_eq ha))
  | .val ha x => @dite _ (b = ⊥) (Classical.propDecidable _) (fun hb ↦ .bot hb)
      (fun hb ↦ .val hb (res F (show (⟨b, hb⟩ : NonBot L) ≤ ⟨a, ha⟩ from h) x))

@[simp] theorem liftBotMap_bot (F : (NonBot L)ᵒᵖ ⥤ Type v) {a b : L} (h : b ≤ a) (ha : a = ⊥)
    (x : LiftBotVal F a) : liftBotMap F h x = .bot (le_bot_iff.mp (h.trans_eq ha)) :=
  liftBotVal_subsingleton_of_eq_bot (le_bot_iff.mp (h.trans_eq ha)) _ _
@[simp] theorem liftBotMap_val_of_ne_bot (F : (NonBot L)ᵒᵖ ⥤ Type v) {a b : L} (h : b ≤ a)
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) (x : F.obj (op ⟨a, ha⟩)) :
    liftBotMap F h (.val ha x) =
      .val hb (res F (show (⟨b, hb⟩ : NonBot L) ≤ ⟨a, ha⟩ from h) x) := by
  simp [liftBotMap, hb]

/-- The bottom-adjoining presheaf `F^⊥ : Lᵒᵖ ⥤ Type v` of `F : (NonBot L)ᵒᵖ ⥤ Type v`. -/
@[reducible]
def extendBotObj (F : (NonBot L)ᵒᵖ ⥤ Type v) : Lᵒᵖ ⥤ Type v where
  obj a := LiftBotVal F a.unop
  map f := ↾(liftBotMap F (leOfHom f.unop))
  map_id a := by ext x; cases x with | bot _ => rfl | val ha _ => simp [liftBotMap, ha]
  map_comp {a b c} f g := by
    ext x; cases x with | bot _ => rfl | val ha _ =>
      by_cases hc : c.unop = ⊥
      · exact liftBotVal_subsingleton_of_eq_bot hc _ _
      · have hb : b.unop ≠ ⊥ := fun h ↦ hc (le_bot_iff.mp ((leOfHom g.unop).trans_eq h))
        simp [liftBotMap, hb, hc, res_comp]

@[simp] theorem extendBotObj_res_val (F : (NonBot L)ᵒᵖ ⥤ Type v) {a b : L} (h : b ≤ a)
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) (x : F.obj (op ⟨a, ha⟩)) :
    res (extendBotObj F) h (LiftBotVal.val ha x) =
      LiftBotVal.val hb (res F (show (⟨b, hb⟩ : NonBot L) ≤ ⟨a, ha⟩ from h) x) :=
  liftBotMap_val_of_ne_bot F h ha hb x

/-- Natural transformation component `(extendBot α)_a : F^⊥ a → G^⊥ a`. -/
def extendBotNatApp {F G : (NonBot L)ᵒᵖ ⥤ Type v} (α : F ⟶ G) (a : Lᵒᵖ) :
    LiftBotVal F a.unop → LiftBotVal G a.unop
  | .bot ha => .bot ha
  | .val ha x => .val ha (α.app (op ⟨a.unop, ha⟩) x)

@[simp] theorem extendBotNatApp_bot {F G : (NonBot L)ᵒᵖ ⥤ Type v} (α : F ⟶ G) (a : Lᵒᵖ)
    (ha : a.unop = ⊥) : extendBotNatApp α a (.bot ha) = .bot ha := rfl
@[simp] theorem extendBotNatApp_val {F G : (NonBot L)ᵒᵖ ⥤ Type v} (α : F ⟶ G) (a : Lᵒᵖ)
    (ha : a.unop ≠ ⊥) (x : F.obj (op ⟨a.unop, ha⟩)) :
    extendBotNatApp α a (.val ha x) = .val ha (α.app (op ⟨a.unop, ha⟩) x) := rfl

end

/-- The bottom-adjoining functor `(-)^⊥ : ((NonBot L)ᵒᵖ ⥤ Type v) ⥤ (Lᵒᵖ ⥤ Type v)`. -/
def extendBot (L : Type u) [PartialOrder L] [OrderBot L] :
    ((NonBot L)ᵒᵖ ⥤ Type v) ⥤ (Lᵒᵖ ⥤ Type v) where
  obj := extendBotObj
  map α :=
    { app := fun a ↦ ↾(extendBotNatApp α a)
      naturality := fun {a b} f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        simp only [types_comp_apply, TypeCat.ofHom_apply]
        rcases x with ha | ⟨ha, x⟩
        · rfl
        · by_cases hb : b.unop = ⊥
          · exact liftBotVal_subsingleton_of_eq_bot hb _ _
          · change extendBotNatApp α b (liftBotMap _ (leOfHom f.unop) (.val ha x)) =
              liftBotMap _ (leOfHom f.unop) (extendBotNatApp α a (.val ha x))
            rw [liftBotMap_val_of_ne_bot (hb := hb), extendBotNatApp_val,
              extendBotNatApp_val, liftBotMap_val_of_ne_bot (hb := hb), res_naturality] }
  map_id F := by ext a x; rcases x with ha | ⟨ha, x⟩ <;> rfl
  map_comp α β := by ext a x; rcases x with ha | ⟨ha, x⟩ <;> rfl

section
variable {L : Type u} [Order.Frame L]

/-- Cover condition in `NonBot L` and compatibility on non-bottom intersections. -/
def IsBottomlessCover {ι : Sort*} (a : NonBot L) (c : ι → NonBot L) : Prop :=
  a.1 = ⨆ i, (c i).1
theorem isBottomlessCover_iff {ι : Sort*} (a : NonBot L) (c : ι → NonBot L) :
    IsBottomlessCover a c ↔ a.1 = ⨆ i, (c i).1 := Iff.rfl

/-- Compatibility of a family of sections on `NonBot L` over non-bottom meets. -/
def IsBottomlessCompatible (F : (NonBot L)ᵒᵖ ⥤ Type v) {ι : Sort*}
    (c : ι → NonBot L) (x : ∀ i, F.obj (op (c i))) : Prop :=
  ∀ i j (h : (c i).1 ⊓ (c j).1 ≠ ⊥),
    res F (show (⟨(c i).1 ⊓ (c j).1, h⟩ : NonBot L) ≤ c i from inf_le_left) (x i) =
      res F (show (⟨(c i).1 ⊓ (c j).1, h⟩ : NonBot L) ≤ c j from inf_le_right) (x j)

theorem isBottomlessCompatible_of_totallyConnected (htc : IsTotallyConnected L)
    (F : (NonBot L)ᵒᵖ ⥤ Type v) {ι : Sort*} (c : ι → NonBot L) (x : ∀ i, F.obj (op (c i))) :
    IsBottomlessCompatible F c x ↔
      ∀ i j,
        res F (show (⟨(c i).1 ⊓ (c j).1, htc (c i).2 (c j).2⟩ : NonBot L) ≤ c i from
          inf_le_left) (x i) =
        res F (show (⟨(c i).1 ⊓ (c j).1, htc (c i).2 (c j).2⟩ : NonBot L) ≤ c j from
          inf_le_right) (x j) :=
  ⟨fun h i j ↦ h i j _, fun h i j _ ↦ h i j⟩

/-- The bottomless sheaf condition on `L_{≠ ⊥}`. -/
def IsBottomlessSheaf (F : (NonBot L)ᵒᵖ ⥤ Type v) : Prop :=
  ∀ {ι : Type u} (a : NonBot L) (c : ι → NonBot L) (hc : IsBottomlessCover a c)
    (x : ∀ i, F.obj (op (c i))), IsBottomlessCompatible F c x →
    ∃! g : F.obj (op a),
      ∀ i, res F (show c i ≤ a from (le_iSup (fun k ↦ (c k).1) i).trans_eq hc.symm) g = x i

/-- Lemma (`Lem:ExtendToSheaf`): `F^⊥` is a sheaf on `L` iff `F` is a bottomless sheaf. -/
theorem isLocaleSheaf_extendBot_iff (F : (NonBot L)ᵒᵖ ⥤ Type v) :
    IsLocaleSheaf (extendBotObj F) ↔ IsBottomlessSheaf F := by
  constructor
  · intro hF ι a c hc x hx
    let c' : ι → L := fun i ↦ (c i).1
    let x' : ∀ i, (extendBotObj F).obj (op (c' i)) := fun i ↦ LiftBotVal.val (c i).2 (x i)
    have hx' : IsCompatibleFamily (extendBotObj F) c' x' := fun i j ↦ by
      by_cases hij : c' i ⊓ c' j = ⊥
      · exact liftBotVal_subsingleton_of_eq_bot hij _ _
      · rw [extendBotObj_res_val (hb := hij), extendBotObj_res_val (hb := hij)]
        exact congrArg (LiftBotVal.val hij) (hx i j hij)
    obtain ⟨g', hg', huniq'⟩ := hF a.1 c' hc x' hx'
    refine ⟨liftBotValGet a.2 g', fun i ↦ ?_, fun g₀ hg₀ ↦ ?_⟩
    · have h := hg' i; rw [← val_liftBotValGet a.2 g', extendBotObj_res_val (hb := (c i).2)] at h
      exact liftBotVal_val_inj h
    · have h := huniq' (LiftBotVal.val a.2 g₀) fun i ↦ by
        rw [extendBotObj_res_val (hb := (c i).2)]; exact congrArg (LiftBotVal.val (c i).2) (hg₀ i)
      exact liftBotVal_val_inj (h.trans (val_liftBotValGet a.2 g').symm)
  · intro hF ι a c hc x hx
    by_cases ha : a = ⊥
    · refine ⟨LiftBotVal.bot ha, fun i ↦ ?_, fun _ _ ↦ liftBotVal_subsingleton_of_eq_bot ha _ _⟩
      exact liftBotVal_subsingleton_of_eq_bot
        (le_bot_iff.mp ((le_iSup c i).trans_eq (hc.symm.trans ha))) _ _
    · let J : Type u := { i : ι // c i ≠ ⊥ }; let c' : J → NonBot L := fun j ↦ ⟨c j.1, j.2⟩
      have hc' : IsBottomlessCover ⟨a, ha⟩ c' := by
        change a = ⨆ j : J, (c' j).1; rw [hc]
        refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun j ↦ le_iSup c j.1)
        by_cases hi : c i = ⊥ <;> [simp [hi]; exact le_iSup (fun j : J ↦ (c' j).1) ⟨i, hi⟩]
      let x' : ∀ j : J, F.obj (op (c' j)) := fun j ↦ liftBotValGet j.2 (x j.1)
      have hx' : IsBottomlessCompatible F c' x' := fun j₁ j₂ hij ↦ by
        have hcomp := hx j₁.1 j₂.1
        rw [← val_liftBotValGet j₁.2 (x j₁.1), ← val_liftBotValGet j₂.2 (x j₂.1),
          extendBotObj_res_val (hb := hij), extendBotObj_res_val (hb := hij)] at hcomp
        exact liftBotVal_val_inj hcomp
      obtain ⟨g, hg, huniq⟩ := hF ⟨a, ha⟩ c' hc' x' hx'
      refine ⟨LiftBotVal.val ha g, fun i ↦ ?_, fun g' hg' ↦ ?_⟩
      · by_cases hi : c i = ⊥
        · exact liftBotVal_subsingleton_of_eq_bot hi _ _
        · rw [extendBotObj_res_val (hb := hi), ← val_liftBotValGet hi (x i)]
          exact congrArg (LiftBotVal.val hi) (hg ⟨i, hi⟩)
      · rw [← val_liftBotValGet ha g']
        refine congrArg (LiftBotVal.val ha) (huniq (liftBotValGet ha g') fun j ↦ ?_)
        have h := hg' j.1; rw [← val_liftBotValGet ha g', extendBotObj_res_val (hb := j.2)] at h
        exact liftBotVal_val_inj (h.trans (val_liftBotValGet j.2 (x j.1)).symm)

end

/-- The `ObjectProperty` carving out bottomless sheaves on `L_{≠ ⊥}`, and category `Sh*(L)`. -/
def isBottomlessSheafProp (L : Type u) [Order.Frame L] :
    ObjectProperty ((NonBot L)ᵒᵖ ⥤ Type v) := IsBottomlessSheaf
/-- Category `Sh*(L)` of bottomless sheaves on `L_{≠ ⊥}`. -/
abbrev SheafNoBotCat (L : Type u) [Order.Frame L] : Type (max u (v + 1)) :=
  (isBottomlessSheafProp.{u, v} L).FullSubcategory

/-- Functor `(-)^⊥ : Sh*(L) ⥤ Sh(L)` lifting bottomless sheaves to sheaves on `L`. -/
def extendBotSheafFunctor (L : Type u) [Order.Frame L] :
    SheafNoBotCat.{u, v} L ⥤ SheafCat.{u, v} L :=
  (isLocaleSheafProp L).lift ((isBottomlessSheafProp L).ι ⋙ extendBot L)
    fun F ↦ (isLocaleSheaf_extendBot_iff F.obj).mpr F.property

/-- Restriction of a presheaf on `L` to `L_{≠ ⊥}`. -/
@[reducible]
def restrictNoBotObj {L : Type u} [PartialOrder L] [OrderBot L]
    (F : Lᵒᵖ ⥤ Type v) : (NonBot L)ᵒᵖ ⥤ Type v where
  obj a := F.obj (op a.unop.1)
  map f := F.map (homOfLE (Subtype.coe_le_coe.mpr (leOfHom f.unop))).op
  map_id a := by rw [Subsingleton.elim (homOfLE _).op (𝟙 (op a.unop.1)), F.map_id]
  map_comp f g := by rw [← F.map_comp, ← op_comp]; exact congrArg F.map (Subsingleton.elim _ _)

/-- Restriction functor `(Lᵒᵖ ⥤ Type v) ⥤ ((NonBot L)ᵒᵖ ⥤ Type v)` forgetting `⊥`. -/
def restrictNoBot (L : Type u) [PartialOrder L] [OrderBot L] :
    (Lᵒᵖ ⥤ Type v) ⥤ ((NonBot L)ᵒᵖ ⥤ Type v) where
  obj := restrictNoBotObj
  map α :=
    { app := fun a ↦ α.app (op a.unop.1)
      naturality := fun {_ _} f ↦
        α.naturality (homOfLE (Subtype.coe_le_coe.mpr (leOfHom f.unop))).op }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem isBottomlessSheaf_restrictNoBot {L : Type u} [Order.Frame L]
    {F : Lᵒᵖ ⥤ Type v} (hF : IsLocaleSheaf F) : IsBottomlessSheaf (restrictNoBotObj F) := by
  intro ι a c hc x hx
  refine hF a.1 (fun i ↦ (c i).1) hc x fun i j ↦ ?_
  by_cases hij : (c i).1 ⊓ (c j).1 = ⊥
  · exact isLocaleSheaf_subsingleton_of_eq_bot hF hij _ _
  · exact hx i j hij

/-- Restriction functor `(-)|_{L_{≠ ⊥}} : Sh(L) ⥤ Sh*(L)`. -/
def restrictNoBotFunctor (L : Type u) [Order.Frame L] :
    SheafCat.{u, v} L ⥤ SheafNoBotCat.{u, v} L :=
  (isBottomlessSheafProp L).lift ((isLocaleSheafProp L).ι ⋙ restrictNoBot L)
    fun F ↦ isBottomlessSheaf_restrictNoBot F.property

section
variable {L : Type u} [Order.Frame L]

/-- Map `(restrictNoBotObj F)^⊥ a → F a` filling `⊥` with the unique section of a sheaf. -/
def sheafBotElim {F : Lᵒᵖ ⥤ Type v} (hF : IsLocaleSheaf F) {a : L} :
    LiftBotVal (restrictNoBotObj F) a → F.obj (op a)
  | .bot ha => Eq.rec (motive := fun b _ ↦ F.obj (op b))
      (isLocaleSheaf_bot_unique hF).default ha.symm
  | .val _ x => x

@[simp] theorem sheafBotElim_val {F : Lᵒᵖ ⥤ Type v} (hF : IsLocaleSheaf F) {a : L} (ha : a ≠ ⊥)
    (x : F.obj (op a)) : sheafBotElim hF (.val ha x) = x := rfl

end

section
variable {L : Type u} [PartialOrder L] [OrderBot L]

/-- Unit map component `F a → (restrictNoBotObj F)^⊥ a`. -/
noncomputable def presheafUnitApp (F : Lᵒᵖ ⥤ Type v) (a : Lᵒᵖ) (x : F.obj a) :
    LiftBotVal (restrictNoBotObj F) a.unop :=
  @dite _ (a.unop = ⊥) (Classical.propDecidable _) (fun ha ↦ .bot ha) (fun ha ↦ .val ha x)

@[simp] theorem presheafUnitApp_of_ne_bot (F : Lᵒᵖ ⥤ Type v) {a : Lᵒᵖ} (ha : a.unop ≠ ⊥)
    (x : F.obj a) : presheafUnitApp F a x = .val ha x := by
  simp only [presheafUnitApp]
  split_ifs with h
  · exact False.elim (ha h)
  · rfl

end

/-- Unit isomorphism `F ≅ (restrictNoBotObj F)^⊥` for a sheaf `F` on `L`. -/
noncomputable def presheafUnitIso {L : Type u} [Order.Frame L] {F : Lᵒᵖ ⥤ Type v}
    (hF : IsLocaleSheaf F) : F ≅ extendBotObj (restrictNoBotObj F) where
  hom :=
    { app := fun a ↦ ↾(presheafUnitApp F a)
      naturality := fun {a b} f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        simp only [types_comp_apply, TypeCat.ofHom_apply]
        by_cases ha : a.unop = ⊥
        · exact liftBotVal_subsingleton_of_eq_bot
            (le_bot_iff.mp ((leOfHom f.unop).trans_eq ha)) _ _
        · by_cases hb : b.unop = ⊥
          · exact liftBotVal_subsingleton_of_eq_bot hb _ _
          · change presheafUnitApp F b (F.map f x) =
              liftBotMap (restrictNoBotObj F) (leOfHom f.unop) (presheafUnitApp F a x)
            rw [presheafUnitApp_of_ne_bot F ha, presheafUnitApp_of_ne_bot F hb,
              liftBotMap_val_of_ne_bot (hb := hb)]
            exact congrArg (LiftBotVal.val hb)
              (congrArg (fun g : a ⟶ b ↦ F.map g x) (Subsingleton.elim _ f)) }
  inv :=
    { app := fun a ↦ ↾(sheafBotElim hF)
      naturality := fun {a b} f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        simp only [types_comp_apply, TypeCat.ofHom_apply]
        rcases x with ha | ⟨ha, x⟩
        · exact isLocaleSheaf_subsingleton_of_eq_bot hF
            (le_bot_iff.mp ((leOfHom f.unop).trans_eq ha)) _ _
        · by_cases hb : b.unop = ⊥
          · exact isLocaleSheaf_subsingleton_of_eq_bot hF hb _ _
          · change sheafBotElim hF (liftBotMap (restrictNoBotObj F) (leOfHom f.unop)
              (.val ha x)) = F.map f (sheafBotElim hF (.val ha x))
            rw [liftBotMap_val_of_ne_bot (hb := hb), sheafBotElim_val, sheafBotElim_val]
            exact congrArg (fun g : a ⟶ b ↦ F.map g x) (Subsingleton.elim _ f) }
  hom_inv_id := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    simp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, TypeCat.ofHom_apply,
      CategoryTheory.types_id_apply]
    by_cases ha : a.unop = ⊥
    · exact isLocaleSheaf_subsingleton_of_eq_bot hF ha _ _
    · rw [presheafUnitApp_of_ne_bot F ha, sheafBotElim_val])
  inv_hom_id := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    simp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, TypeCat.ofHom_apply,
      CategoryTheory.types_id_apply]
    rcases x with ha | ⟨ha, x⟩
    · exact liftBotVal_subsingleton_of_eq_bot ha _ _
    · rw [sheafBotElim_val, presheafUnitApp_of_ne_bot F ha])

/-- Counit isomorphism `restrictNoBotObj (extendBotObj F) ≅ F` on bottomless presheaves. -/
def presheafCounitIso {L : Type u} [PartialOrder L] [OrderBot L]
    (F : (NonBot L)ᵒᵖ ⥤ Type v) : restrictNoBotObj (extendBotObj F) ≅ F where
  hom :=
    { app := fun a ↦ ↾(liftBotValGet a.unop.2)
      naturality := fun {a b} f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        simp only [types_comp_apply, TypeCat.ofHom_apply]
        change liftBotValGet b.unop.2 (liftBotMap F (Subtype.coe_le_coe.mpr (leOfHom f.unop)) x) =
          F.map f (liftBotValGet a.unop.2 x)
        rw [← val_liftBotValGet a.unop.2 x, liftBotMap_val_of_ne_bot (hb := b.unop.2),
          liftBotValGet_val, liftBotValGet_val]
        exact congrArg (fun g : a ⟶ b ↦ F.map g (liftBotValGet a.unop.2 x))
          (Subsingleton.elim _ f) }
  inv :=
    { app := fun a ↦ ↾(LiftBotVal.val a.unop.2)
      naturality := fun {a b} f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        simp only [types_comp_apply, TypeCat.ofHom_apply]
        change LiftBotVal.val b.unop.2 (F.map f x) =
          liftBotMap F (Subtype.coe_le_coe.mpr (leOfHom f.unop)) (.val a.unop.2 x)
        rw [liftBotMap_val_of_ne_bot (hb := b.unop.2)]
        exact congrArg (LiftBotVal.val b.unop.2)
          (congrArg (fun g : a ⟶ b ↦ F.map g x) (Subsingleton.elim _ f)).symm }
  hom_inv_id := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    simp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, TypeCat.ofHom_apply,
      CategoryTheory.types_id_apply, val_liftBotValGet])
  inv_hom_id := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    simp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, TypeCat.ofHom_apply,
      CategoryTheory.types_id_apply]; rfl)

/-- Unit natural isomorphism component `F ≅ (restrictNoBotFunctor ⋙ extendBotSheafFunctor) F`. -/
noncomputable def sheafUnitIso (L : Type u) [Order.Frame L] (F : SheafCat.{u, v} L) :
    F ≅ (restrictNoBotFunctor L ⋙ extendBotSheafFunctor L).obj F where
  hom := ObjectProperty.homMk (presheafUnitIso F.property).hom
  inv := ObjectProperty.homMk (presheafUnitIso F.property).inv
  hom_inv_id := ObjectProperty.hom_ext _ (presheafUnitIso F.property).hom_inv_id
  inv_hom_id := ObjectProperty.hom_ext _ (presheafUnitIso F.property).inv_hom_id

/-- Counit natural isomorphism component `(extendBotSheafFunctor ⋙ restrictNoBotFunctor) F ≅ F`. -/
def sheafCounitIso (L : Type u) [Order.Frame L] (F : SheafNoBotCat.{u, v} L) :
    (extendBotSheafFunctor L ⋙ restrictNoBotFunctor L).obj F ≅ F where
  hom := ObjectProperty.homMk (presheafCounitIso F.obj).hom
  inv := ObjectProperty.homMk (presheafCounitIso F.obj).inv
  hom_inv_id := ObjectProperty.hom_ext _ (presheafCounitIso F.obj).hom_inv_id
  inv_hom_id := ObjectProperty.hom_ext _ (presheafCounitIso F.obj).inv_hom_id

/-- Equivalence of categories `Sh(L) ≌ Sh*(L)` between sheaves on `L` and bottomless sheaves
on `L_{≠ ⊥}` (`Cor:EquivSheafStSheaf`). -/
noncomputable def sheafEquivSheafNoBot (L : Type u) [Order.Frame L] :
    SheafCat.{u, v} L ≌ SheafNoBotCat.{u, v} L where
  functor := restrictNoBotFunctor L
  inverse := extendBotSheafFunctor L
  unitIso := NatIso.ofComponents (sheafUnitIso L) fun {F G} α ↦ ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      change presheafUnitApp G.obj a (α.hom.app a x) =
        extendBotNatApp ((restrictNoBotFunctor L).map α).hom a (presheafUnitApp F.obj a x)
      by_cases ha : a.unop = ⊥
      · exact liftBotVal_subsingleton_of_eq_bot ha _ _
      · rw [presheafUnitApp_of_ne_bot G.obj ha, presheafUnitApp_of_ne_bot F.obj ha]; rfl))
  counitIso := NatIso.ofComponents (sheafCounitIso L) fun {F G} α ↦ ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      change liftBotValGet a.unop.2 (extendBotNatApp α.hom (op a.unop.1) x) =
        α.hom.app a (liftBotValGet a.unop.2 x)
      rw [← val_liftBotValGet a.unop.2 x, extendBotNatApp_val, liftBotValGet_val,
        liftBotValGet_val]))
  functor_unitIso_comp F := ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      let y : F.obj.obj (op a.unop.1) := x
      change liftBotValGet a.unop.2 (presheafUnitApp F.obj (op a.unop.1) y) = y
      rw [presheafUnitApp_of_ne_bot F.obj a.unop.2, liftBotValGet_val]))

/-- A morphism of locales `φ : X ⟶ Y` pulls back sheaves on `X` to sheaves on `Y` via
precomposition with `localeHomFun φ : Y → X` (`Def:GeometricMorphism`). -/
theorem isLocaleSheaf_pushforward {X Y : Locale.{u}} (φ : X ⟶ Y)
    {F : Xᵒᵖ ⥤ Type v} (hF : IsLocaleSheaf F) :
    IsLocaleSheaf ((localeHomFunctor φ).op ⋙ F) := fun {ι} a c hc x hx ↦ by
  have hcov : IsLocaleCover (localeHomFun φ a) (fun i ↦ localeHomFun φ (c i)) := by
    rw [IsLocaleCover, hc, map_iSup]
  have hcomp : IsCompatibleFamily F (fun i ↦ localeHomFun φ (c i)) x := fun i j ↦ by
    have hinf := (localeHomFunctor_map_inf φ (c i) (c j)).symm.le
    exact (res_comp F hinf (localeHomFun_mono φ inf_le_left) (x i)).symm.trans
      ((congrArg (res F hinf) (hx i j)).trans
        (res_comp F hinf (localeHomFun_mono φ inf_le_right) (x j)))
  obtain ⟨g, hg, huniq⟩ := hF (localeHomFun φ a) (fun i ↦ localeHomFun φ (c i)) hcov x hcomp
  exact ⟨g, fun i ↦ hg i, fun g' hg' ↦ huniq g' fun i ↦ hg' i⟩

/-- Pushforward functor `Sh(φ) : Sh(X) ⥤ Sh(Y)` induced by `φ : X ⟶ Y`
(`Def:GeometricMorphism`). -/
def sheafPushforward {X Y : Locale.{u}} (φ : X ⟶ Y) :
    SheafCat.{u, v} X ⥤ SheafCat.{u, v} Y where
  obj F := ⟨(localeHomFunctor φ).op ⋙ F.obj, isLocaleSheaf_pushforward φ F.property⟩
  map α := ObjectProperty.homMk (Functor.whiskerLeft (localeHomFunctor φ).op α.hom)
  map_id _ := by ext a; rfl
  map_comp _ _ := by ext a; rfl

@[simp] theorem sheafPushforward_obj_obj {X Y : Locale.{u}} (φ : X ⟶ Y)
    (F : SheafCat.{u, v} X) (a : Yᵒᵖ) :
    ((sheafPushforward φ).obj F).obj.obj a = F.obj.obj (op (localeHomFun φ a.unop)) := rfl
@[simp] theorem sheafPushforward_map_app {X Y : Locale.{u}} (φ : X ⟶ Y)
    {F G : SheafCat.{u, v} X} (α : F ⟶ G) (a : Yᵒᵖ) :
    ((sheafPushforward φ).map α).hom.app a = α.hom.app (op (localeHomFun φ a.unop)) := rfl

private theorem sheafFunctor_eq_of_rfl {L : Type u} [Order.Frame L]
    {F₁ F₂ : SheafCat.{u, v} L} (h₁ : F₁ = F₂) {G₁ G₂ : SheafCat.{u, v} L} (h₂ : G₁ = G₂)
    (α₁ : F₁ ⟶ G₁) (α₂ : F₂ ⟶ G₂)
    (h : ∀ a : Lᵒᵖ, ∃ (hf : F₁.obj.obj a = F₂.obj.obj a)
      (hg : G₁.obj.obj a = G₂.obj.obj a),
      α₁.hom.app a = eqToHom hf ≫ α₂.hom.app a ≫ eqToHom hg.symm) :
    α₁ = eqToHom h₁ ≫ α₂ ≫ eqToHom h₂.symm := by
  subst h₁ h₂; apply ObjectProperty.hom_ext; refine NatTrans.ext (funext fun a ↦ ?_)
  obtain ⟨hf, hg, ha⟩ := h a; simpa using ha

theorem sheafPushforward_id (X : Locale.{u}) :
    sheafPushforward.{u, v} (𝟙 X) = 𝟭 (SheafCat.{u, v} X) := by
  have hobj (F : SheafCat.{u, v} X) : (sheafPushforward.{u, v} (𝟙 X)).obj F = F := by
    ext : 1; refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {a b} f ↦
      ConcreteCategory.hom_ext _ _ fun x ↦
        congrArg (fun g : a ⟶ b ↦ F.obj.map g x) (Subsingleton.elim _ f)
  refine CategoryTheory.Functor.ext hobj fun {F G} α ↦
    sheafFunctor_eq_of_rfl (hobj F) (hobj G) _ α fun a ↦
      ⟨rfl, rfl, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩

theorem sheafPushforward_comp {X Y Z : Locale.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    sheafPushforward.{u, v} (φ ≫ ψ) =
      sheafPushforward.{u, v} φ ⋙ sheafPushforward.{u, v} ψ := by
  have hobj (F : SheafCat.{u, v} X) :
      (sheafPushforward.{u, v} (φ ≫ ψ)).obj F =
        (sheafPushforward.{u, v} φ ⋙ sheafPushforward.{u, v} ψ).obj F := by
    ext : 1; refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {a b} f ↦
      ConcreteCategory.hom_ext _ _ fun x ↦
        congrArg (fun g : _ ⟶ _ ↦ F.obj.map g x) (Subsingleton.elim _ _)
  refine CategoryTheory.Functor.ext hobj fun {F G} α ↦
    sheafFunctor_eq_of_rfl (hobj F) (hobj G) _ _ fun a ↦
      ⟨rfl, rfl, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩

/-- The sheaf functor `Sh : Locale ⥤ Cat` assigning `Sh(L)` to each locale `L` and
`sheafPushforward φ` to each locale morphism `φ` (`Def:SheafFunctor`). -/
def sheafFunctor : Locale.{u} ⥤ Cat.{max u v, max u (v + 1)} where
  obj X := Cat.of (SheafCat.{u, v} X)
  map φ := (sheafPushforward.{u, v} φ).toCatHom
  map_id X := congrArg Functor.toCatHom (sheafPushforward_id X)
  map_comp φ ψ := congrArg Functor.toCatHom (sheafPushforward_comp φ ψ)

/-- An isomorphism of locales `φ : X ≅ Y` induces an isomorphism `Sh(X) ≅ Sh(Y)` in `Cat` and
an equivalence of sheaf categories `Sh(X) ≌ Sh(Y)` (`Cor:SheafIso`). -/
def sheafCatIsoOfLocaleIso {X Y : Locale.{u}} (φ : X ≅ Y) :
    Cat.of (SheafCat.{u, v} X) ≅ Cat.of (SheafCat.{u, v} Y) := sheafFunctor.{u, v}.mapIso φ
/-- Equivalence of sheaf categories `Sh(X) ≌ Sh(Y)` induced by a locale isomorphism
`φ : X ≅ Y` (`Cor:SheafIso`). -/
def sheafEquivOfLocaleIso {X Y : Locale.{u}} (φ : X ≅ Y) :
    SheafCat.{u, v} X ≌ SheafCat.{u, v} Y := Cat.equivOfIso (sheafCatIsoOfLocaleIso φ)

end

end Papers.arxiv_2603_03375
