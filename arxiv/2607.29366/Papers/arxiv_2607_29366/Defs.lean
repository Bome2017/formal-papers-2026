module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Stannett, "Definability from
   Factorised Symmetry in Ultrapowers", arXiv:2607.29366 (v1), https://arxiv.org/abs/2607.29366v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Incidence.AffineSemilinear
public import PaperLib.ModelTheory.Algebra.IsRealClosed.Defs
public import PaperLib.ModelTheory.Definability.UltrapowerInvariance
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.ModelTheory.Algebra.Field.Basic

import Mathlib.Analysis.Convex.Between

/-!
# Ambient Base Theories, Coordinate Packing, and Key Geometric Relations

This module formalizes Sections 2.1–2.2 of Mike Stannett, *"Definability from Factorised
Symmetry in Ultrapowers (Affine Geometries and Beyond)"* (`arXiv:2607.29366v1`).

## Main declarations

- `Papers.arxiv_2607_29366.BaseKind`: the ambient base-theory selector (`.field` vs
  `.orderedField`), with `BaseKind.lang`, `BaseKind.theory`, `BaseKind.ultrapower_model`,
  and local field/order structure extraction on arbitrary models and their ultrapowers.
- `Papers.arxiv_2607_29366.coordPack`, `Papers.arxiv_2607_29366.coordUnpack`: canonical
  identification `(Fin d → F)^n ≃ F^{n·d}` via `finProdFinEquiv`, plus parameter-free base
  definability `IsBaseDefinable`.
- `Papers.arxiv_2607_29366.keyRel`: the distinguished key ternary relation $\mathsf{K}$ on
  `Fin d → F` (`Collinear` triple in `.field`; `Wbtw` in `.orderedField`), its parameter-free
  definability `keyRel_isBaseDefinable`, and invariance under base-language equivalences and
  affine equivalences.

## Source correspondence

- Compiled source:
  `stannett_-_factorised_symmetry_in_ultrapowers.tex`,
  Sections 2.1–2.2.

## Formalization Notes

None.
-/

public section

open Filter FirstOrder FirstOrder.Language

namespace Papers.arxiv_2607_29366

universe u v u₁ v₁ w z

section AmbientBase

/-- Selector distinguishing the two ambient base settings of Section 2.1: pure field expansions
(`.field`) and ordered-field expansions (`.orderedField`). -/
inductive BaseKind : Type
  | field : BaseKind
  | orderedField : BaseKind
  deriving DecidableEq

/-- The underlying first-order base language corresponding to a `BaseKind`: `Language.ring` for
`.field` and `Language.ring.sum Language.order` for `.orderedField`. -/
abbrev BaseKind.lang : BaseKind → Language
  | .field => Language.ring
  | .orderedField => Language.ring.sum Language.order

/-- Evaluates `BaseKind.lang` in the `.field` case. -/
theorem BaseKind.lang_field : BaseKind.field.lang = Language.ring :=
  rfl

/-- Evaluates `BaseKind.lang` in the `.orderedField` case. -/
theorem BaseKind.lang_orderedField :
    BaseKind.orderedField.lang = Language.ring.sum Language.order :=
  rfl

/-- The first-order base theory corresponding to a `BaseKind`: `Theory.field` for `.field` and
`Theory.orderedField` for `.orderedField`. -/
abbrev BaseKind.theory (k : BaseKind) : k.lang.Theory :=
  match k with
  | .field => Theory.field
  | .orderedField => Theory.orderedField

/-- Evaluates `BaseKind.theory` in the `.field` case. -/
theorem BaseKind.theory_field : BaseKind.field.theory = Theory.field :=
  rfl

/-- Evaluates `BaseKind.theory` in the `.orderedField` case. -/
theorem BaseKind.theory_orderedField : BaseKind.orderedField.theory = Theory.orderedField :=
  rfl

/-- Extracts `Field F` canonically from any model of `(k : BaseKind).theory`. -/
@[expose, instance_reducible]
noncomputable def BaseKind.toField :
    (k : BaseKind) → (F : Type w) → [k.lang.Structure F] → [F ⊨ k.theory] → Field F
  | .field, F, inst, h => @FirstOrder.Field.fieldOfModelField F inst h
  | .orderedField, F, inst, h => @FirstOrder.OrderedRing.fieldOfModelOrderedField F inst h

/-- Every model of `(k : BaseKind).theory` is nonempty. -/
theorem BaseKind.nonempty_of_model (k : BaseKind) (F : Type w)
    [k.lang.Structure F] [F ⊨ k.theory] : Nonempty F :=
  let _ : Field F := k.toField F
  inferInstance

/-- Extracts `LinearOrder F` canonically from any model of `BaseKind.orderedField.theory`. -/
@[expose, instance_reducible]
noncomputable def BaseKind.toLinearOrder (F : Type w)
    [inst : (BaseKind.orderedField.lang).Structure F] [h : F ⊨ BaseKind.orderedField.theory] :
    LinearOrder F :=
  @FirstOrder.OrderedRing.linearOrderOfModelOrderedField F inst h

/-- Compatibility of `BaseKind.toField .orderedField F` and `BaseKind.toLinearOrder F` as an
`IsStrictOrderedRing`. -/
theorem BaseKind.isStrictOrderedRing (F : Type w)
    [inst : (BaseKind.orderedField.lang).Structure F] [h : F ⊨ BaseKind.orderedField.theory] :
    @IsStrictOrderedRing F (BaseKind.toField .orderedField F).toSemiring
      (BaseKind.toLinearOrder F).toPartialOrder :=
  @FirstOrder.OrderedRing.isStrictOrderedRing_of_model_orderedField F inst h

/-- Extracts a `RingEquiv` from a `(Language.ring)`-equivalence on models of `Theory.field`. -/
noncomputable def langEquivToRingEquiv {F : Type u} {G : Type v}
    [(Language.ring).Structure F] [F ⊨ Theory.field]
    [(Language.ring).Structure G] [G ⊨ Theory.field]
    (σ : F ≃[Language.ring] G) :
    let _ := FirstOrder.Field.fieldOfModelField F
    let _ := FirstOrder.Field.fieldOfModelField G
    F ≃+* G :=
  let _ := FirstOrder.Field.fieldOfModelField F
  let _ := FirstOrder.Field.fieldOfModelField G
  let _ := FirstOrder.Field.compatibleRingOfModelField F
  let _ := FirstOrder.Field.compatibleRingOfModelField G
  FirstOrder.Ring.languageEquivEquivRingEquiv σ

/-- Evaluates `langEquivToRingEquiv` pointwise on elements. -/
@[simp]
theorem langEquivToRingEquiv_apply {F : Type u} {G : Type v}
    [(Language.ring).Structure F] [F ⊨ Theory.field]
    [(Language.ring).Structure G] [G ⊨ Theory.field]
    (σ : F ≃[Language.ring] G) (x : F) :
    langEquivToRingEquiv σ x = σ x := by
  unfold langEquivToRingEquiv
  rfl

/-- Builds a `(Language.ring)`-isomorphism from a `RingEquiv` on models of `Theory.field`. -/
noncomputable def ringEquivToLangEquiv {F : Type u} {G : Type v}
    [(Language.ring).Structure F] [F ⊨ Theory.field]
    [(Language.ring).Structure G] [G ⊨ Theory.field]
    (σ : let _ := FirstOrder.Field.fieldOfModelField F
         let _ := FirstOrder.Field.fieldOfModelField G
         F ≃+* G) :
    F ≃[Language.ring] G :=
  let _ := FirstOrder.Field.fieldOfModelField F
  let _ := FirstOrder.Field.fieldOfModelField G
  let _ := FirstOrder.Field.compatibleRingOfModelField F
  let _ := FirstOrder.Field.compatibleRingOfModelField G
  (FirstOrder.Ring.languageEquivEquivRingEquiv).symm σ

/-- Evaluates `ringEquivToLangEquiv` pointwise on elements. -/
@[simp]
theorem ringEquivToLangEquiv_apply {F : Type u} {G : Type v}
    [(Language.ring).Structure F] [F ⊨ Theory.field]
    [(Language.ring).Structure G] [G ⊨ Theory.field]
    (σ : let _ := FirstOrder.Field.fieldOfModelField F
         let _ := FirstOrder.Field.fieldOfModelField G
         F ≃+* G) (x : F) :
    ringEquivToLangEquiv σ x = σ x := by
  unfold ringEquivToLangEquiv
  rfl

/-- Extracts an `OrderRingIso` from a `(Language.ring.sum Language.order)`-equivalence on
models of `Theory.orderedField`. -/
noncomputable def langEquivToOrderRingIso {F : Type u} {G : Type v}
    [instF : (Language.ring.sum Language.order).Structure F] [hF : F ⊨ Theory.orderedField]
    [instG : (Language.ring.sum Language.order).Structure G] [hG : G ⊨ Theory.orderedField]
    (σ : F ≃[Language.ring.sum Language.order] G) :
    let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField F instF hF
    let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField F instF hF
    let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField G instG hG
    let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField G instG hG
    F ≃+*o G :=
  let rF := FirstOrder.OrderedRing.ringStructureOfOrderedRingStructure F
  let rG := FirstOrder.OrderedRing.ringStructureOfOrderedRingStructure G
  let mfF := FirstOrder.OrderedRing.modelField_of_model_orderedField F
  let mfG := FirstOrder.OrderedRing.modelField_of_model_orderedField G
  let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField F instF hF
  let ordF := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField F instF hF
  let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField G instG hG
  let ordG := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField G instG hG
  let σr : @Language.Equiv Language.ring F G rF rG :=
    { toEquiv := σ.toEquiv
      map_fun' := fun {_} f xs ↦ σ.map_fun' (Sum.inl f) xs
      map_rel' := fun {_} r _ ↦ isEmptyElim r }
  let eR := @langEquivToRingEquiv F G rF mfF rG mfG σr
  { toRingEquiv := eR
    map_le_map_iff' := fun {x y} ↦ by
      have hoF := @FirstOrder.OrderedRing.orderedStructure_of_model_orderedField F instF hF
      have hoG := @FirstOrder.OrderedRing.orderedStructure_of_model_orderedField G instG hG
      have hrel := σ.map_rel' (Sum.inr Language.orderRel.le) ![x, y]
      have hGx : σ.toFun ∘ ![x, y] = ![σ x, σ y] := funext fun i ↦ by fin_cases i <;> rfl
      change Structure.RelMap (leSymb : (Language.ring.sum Language.order).Relations 2)
          (σ.toFun ∘ ![x, y]) ↔
        Structure.RelMap (leSymb : (Language.ring.sum Language.order).Relations 2)
          ![x, y] at hrel
      rw [hGx] at hrel
      have hleF := @OrderedStructure.relMap_leSymb (Language.ring.sum Language.order) F _
        ordF.toLE instF hoF ![x, y]
      have hleG := @OrderedStructure.relMap_leSymb (Language.ring.sum Language.order) G _
        ordG.toLE instG hoG ![σ x, σ y]
      exact hleG.symm.trans (hrel.trans hleF) }

/-- Evaluates `langEquivToOrderRingIso` pointwise on elements. -/
@[simp]
theorem langEquivToOrderRingIso_apply {F : Type u} {G : Type v}
    [instF : (Language.ring.sum Language.order).Structure F] [hF : F ⊨ Theory.orderedField]
    [instG : (Language.ring.sum Language.order).Structure G] [hG : G ⊨ Theory.orderedField]
    (σ : F ≃[Language.ring.sum Language.order] G) (x : F) :
    langEquivToOrderRingIso σ x = σ x := by
  unfold langEquivToOrderRingIso
  rfl

/-- Builds an `(Language.ring.sum Language.order)`-isomorphism from an `OrderRingIso` on models
of `Theory.orderedField`. -/
noncomputable def orderRingIsoToLangEquiv {F : Type u} {G : Type v}
    [instF : (Language.ring.sum Language.order).Structure F] [hF : F ⊨ Theory.orderedField]
    [instG : (Language.ring.sum Language.order).Structure G] [hG : G ⊨ Theory.orderedField]
    (σ : let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField F instF hF
         let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField F instF hF
         let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField G instG hG
         let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField G instG hG
         F ≃+*o G) :
    F ≃[Language.ring.sum Language.order] G :=
  let rF := FirstOrder.OrderedRing.ringStructureOfOrderedRingStructure F
  let rG := FirstOrder.OrderedRing.ringStructureOfOrderedRingStructure G
  let mfF := FirstOrder.OrderedRing.modelField_of_model_orderedField F
  let mfG := FirstOrder.OrderedRing.modelField_of_model_orderedField G
  let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField F instF hF
  let ordF := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField F instF hF
  let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField G instG hG
  let ordG := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField G instG hG
  let σr := @ringEquivToLangEquiv F G rF mfF rG mfG σ.toRingEquiv
  { toEquiv := σ.toEquiv
    map_fun' := fun {_} f xs ↦ by
      rcases f with f | f
      · exact σr.map_fun' f xs
      · exact isEmptyElim f
    map_rel' := fun {_} r xs ↦ by
      rcases r with r | r
      · exact isEmptyElim r
      · cases r
        have hoF := @FirstOrder.OrderedRing.orderedStructure_of_model_orderedField F instF hF
        have hoG := @FirstOrder.OrderedRing.orderedStructure_of_model_orderedField G instG hG
        have hxs : xs = ![xs 0, xs 1] := funext fun i ↦ by fin_cases i <;> rfl
        have hGxs : σ.toFun ∘ xs = ![σ (xs 0), σ (xs 1)] :=
          funext fun i ↦ by fin_cases i <;> rfl
        have hleF := @OrderedStructure.relMap_leSymb (Language.ring.sum Language.order) F _
          ordF.toLE instF hoF ![xs 0, xs 1]
        have hleG := @OrderedStructure.relMap_leSymb (Language.ring.sum Language.order) G _
          ordG.toLE instG hoG ![σ (xs 0), σ (xs 1)]
        change Structure.RelMap (leSymb : (Language.ring.sum Language.order).Relations 2)
            (σ.toFun ∘ xs) ↔
          Structure.RelMap (leSymb : (Language.ring.sum Language.order).Relations 2) xs
        rw [hGxs, hleG]
        conv_rhs => rw [hxs, hleF]
        exact σ.map_le_map_iff' }

/-- Evaluates `orderRingIsoToLangEquiv` pointwise on elements. -/
@[simp]
theorem orderRingIsoToLangEquiv_apply {F : Type u} {G : Type v}
    [instF : (Language.ring.sum Language.order).Structure F] [hF : F ⊨ Theory.orderedField]
    [instG : (Language.ring.sum Language.order).Structure G] [hG : G ⊨ Theory.orderedField]
    (σ : let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField F instF hF
         let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField F instF hF
         let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField G instG hG
         let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField G instG hG
         F ≃+*o G) (x : F) :
    orderRingIsoToLangEquiv σ x = σ x := by
  unfold orderRingIsoToLangEquiv
  rfl

/-- Extracts the `RingEquiv` between two `BaseKind.lang`-structures from a first-order language
equivalence. -/
noncomputable def BaseKind.equivToRingEquiv :
    (k : BaseKind) → {F : Type u} → {G : Type v} →
      [instF : k.lang.Structure F] → [hF : F ⊨ k.theory] →
      [instG : k.lang.Structure G] → [hG : G ⊨ k.theory] →
      (F ≃[k.lang] G) →
      let _ := @BaseKind.toField k F instF hF
      let _ := @BaseKind.toField k G instG hG
      F ≃+* G
  | .field, _, _, instF, hF, instG, hG, σ =>
      @langEquivToRingEquiv _ _ instF hF instG hG σ
  | .orderedField, F, G, instF, hF, instG, hG, σ =>
      let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField F instF hF
      let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField F instF hF
      let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField G instG hG
      let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField G instG hG
      (@langEquivToOrderRingIso F G instF hF instG hG σ).toRingEquiv

/-- Evaluates `BaseKind.equivToRingEquiv` pointwise on elements. -/
@[simp]
theorem BaseKind.equivToRingEquiv_apply {k : BaseKind} {F : Type u} {G : Type v}
    [instF : k.lang.Structure F] [hF : F ⊨ k.theory]
    [instG : k.lang.Structure G] [hG : G ⊨ k.theory]
    (σ : F ≃[k.lang] G) (x : F) :
    k.equivToRingEquiv σ x = σ x := by
  cases k
  · exact langEquivToRingEquiv_apply σ x
  · exact langEquivToOrderRingIso_apply σ x

/-- Every `LHom.IsExpansionOn F` lifts automatically to `LHom.IsExpansionOn (Ultrapower U F)`
for any ultrafilter `U` on any index type `I`. -/
theorem LHom.isExpansionOn_ultrapower {L₀ : Language.{u, v}} {L : Language.{u₁, v₁}}
    (φ : L₀ →ᴸ L) {F : Type w} [Language.Structure L₀ F] [Language.Structure L F]
    [φ.IsExpansionOn F] {I : Type z} (U : Ultrafilter I) :
    φ.IsExpansionOn (Ultrapower U F) where
  map_onFunction {n} f xs := by
    refine Quotient.induction_on_pi xs fun g ↦ ?_
    change Structure.funMap (φ.onFunction f) (fun k ↦ (g k : Ultrapower U F)) =
      Structure.funMap f (fun k ↦ (g k : Ultrapower U F))
    rw [Ultraproduct.funMap_cast, Ultraproduct.funMap_cast]
    congr 1
    funext i
    exact φ.map_onFunction f (fun k ↦ g k i)
  map_onRelation {n} r xs := by
    refine Quotient.induction_on_pi xs fun g ↦ ?_
    have h₁ : @Structure.RelMap L (Ultrapower U F) _ n (φ.onRelation r)
        (fun k ↦ (g k : Ultrapower U F)) ↔
        ∀ᶠ i in U, Structure.RelMap (φ.onRelation r) (fun k ↦ g k i) :=
      relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ F) (φ.onRelation r) g
    have h₂ : @Structure.RelMap L₀ (Ultrapower U F) _ n r
        (fun k ↦ (g k : Ultrapower U F)) ↔
        ∀ᶠ i in U, Structure.RelMap r (fun k ↦ g k i) :=
      relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ F) r g
    change (@Structure.RelMap L (Ultrapower U F) _ n (φ.onRelation r)
        (fun k ↦ (g k : Ultrapower U F))) =
      (@Structure.RelMap L₀ (Ultrapower U F) _ n r
        (fun k ↦ (g k : Ultrapower U F)))
    rw [eq_iff_iff, h₁, h₂]
    refine eventually_congr (Eventually.of_forall fun i ↦ ?_)
    exact (φ.map_onRelation r (fun k ↦ g k i)).to_iff

/-- A model of `k.theory` satisfies `k.theory` in its ultrapower `Ultrapower U F`. -/
theorem BaseKind.ultrapower_model {k : BaseKind} {F : Type w}
    [k.lang.Structure F] [hF : F ⊨ k.theory] {I : Type z} (U : Ultrafilter I) :
    Ultrapower U F ⊨ k.theory := by
  let _ := k.nonempty_of_model F
  exact (Ultrapower.theory_model_iff U k.theory).mpr hF

/-- A model of `k.theory` with `|F| > 2` satisfies `|F^U| > 2`. -/
theorem BaseKind.two_lt_mk_ultrapower {k : BaseKind} {F : Type w}
    [k.lang.Structure F] [F ⊨ k.theory] (hcard : 2 < Cardinal.mk F)
    {I : Type z} (U : Ultrafilter I) :
    2 < Cardinal.mk (Ultrapower U F) := by
  let _ := k.nonempty_of_model F
  have hsent : F ⊨ Sentence.cardGe (k.lang) 3 :=
    (Sentence.realize_cardGe (k.lang) 3).mpr (by
      simpa [show (2 : Cardinal) + 1 = 3 by norm_num] using Cardinal.add_one_le_of_lt hcard)
  have husent : Ultrapower U F ⊨ Sentence.cardGe (k.lang) 3 :=
    (Ultrapower.sentence_realize_iff U (Sentence.cardGe (k.lang) 3)).mpr hsent
  have hle : (3 : Cardinal) ≤ Cardinal.mk (Ultrapower U F) :=
    (Sentence.realize_cardGe (k.lang) 3).mp husent
  exact lt_of_lt_of_le (by norm_num) hle

/-- Every ordered field satisfies `2 < Cardinal.mk F`. -/
theorem BaseKind.two_lt_mk_of_orderedField (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [F ⊨ BaseKind.orderedField.theory] :
    2 < Cardinal.mk F := by
  let _ := BaseKind.toField .orderedField F
  let _ := BaseKind.toLinearOrder F
  let _ := BaseKind.isStrictOrderedRing F
  have _ : Infinite F := inferInstance
  exact lt_of_lt_of_le (by norm_num) (Cardinal.aleph0_le_mk F)

end AmbientBase

section CoordPacking

/-- Canonical identification `(Fin n → Fin d → F) ≃ (Fin (n * d) → F)` used to interpret
$n$-tuples of $d$-dimensional points as $(n \cdot d)$-tuples over the scalar base (Remark 2.3). -/
def coordPackEquiv (n d : ℕ) (F : Type w) :
    (Fin n → Fin d → F) ≃ (Fin (n * d) → F) :=
  (Equiv.curry (Fin n) (Fin d) F).symm.trans (Equiv.piCongrLeft' (fun _ ↦ F) finProdFinEquiv)

/-- Packs a tuple of coordinate vectors `xs : Fin n → Fin d → F` into `Fin (n * d) → F`. -/
@[expose] def coordPack {n d : ℕ} {F : Type w} (xs : Fin n → Fin d → F) : Fin (n * d) → F :=
  coordPackEquiv n d F xs

/-- Unpacks a flat scalar tuple `v : Fin (n * d) → F` into `Fin n → Fin d → F`. -/
@[expose] def coordUnpack {n d : ℕ} {F : Type w} (v : Fin (n * d) → F) : Fin n → Fin d → F :=
  (coordPackEquiv n d F).symm v

/-- Pointwise evaluation of `coordPack`. -/
@[simp]
theorem coordPack_apply {n d : ℕ} {F : Type w} (xs : Fin n → Fin d → F) (k : Fin (n * d)) :
    coordPack xs k = xs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp [coordPack, coordPackEquiv]

/-- Evaluating `coordPack xs` at `finProdFinEquiv (i, j)` gives `xs i j`. -/
theorem coordPack_finProd {n d : ℕ} {F : Type w} (xs : Fin n → Fin d → F)
    (i : Fin n) (j : Fin d) :
    coordPack xs (finProdFinEquiv (i, j)) = xs i j := by
  simp [coordPack_apply]

/-- Pointwise evaluation of `coordUnpack`. -/
@[simp]
theorem coordUnpack_apply {n d : ℕ} {F : Type w} (v : Fin (n * d) → F)
    (i : Fin n) (j : Fin d) :
    coordUnpack v i j = v (finProdFinEquiv (i, j)) := by
  simp [coordUnpack, coordPackEquiv]

/-- Left inverse for `coordPack` and `coordUnpack`. -/
@[simp]
theorem coordUnpack_coordPack {n d : ℕ} {F : Type w} (xs : Fin n → Fin d → F) :
    coordUnpack (coordPack xs) = xs :=
  (coordPackEquiv n d F).symm_apply_apply xs

/-- Right inverse for `coordPack` and `coordUnpack`. -/
@[simp]
theorem coordPack_coordUnpack {n d : ℕ} {F : Type w} (v : Fin (n * d) → F) :
    coordPack (coordUnpack v) = v :=
  (coordPackEquiv n d F).apply_symm_apply v

/-- Postcomposition commutes with `coordPack`. -/
@[simp]
theorem coordPack_comp_left {n d : ℕ} {F : Type u} {G : Type v}
    (σ : F → G) (xs : Fin n → Fin d → F) :
    coordPack (fun i j ↦ σ (xs i j)) = σ ∘ coordPack xs := by
  ext k
  simp [coordPack_apply]

/-- Precomposition commutes with `coordPack`. -/
@[simp]
theorem coordPack_comp_right {m n d : ℕ} {F : Type w}
    (f : Fin m → Fin n) (xs : Fin n → Fin d → F) :
    coordPack (xs ∘ f) =
      coordPack xs ∘ fun k ↦ finProdFinEquiv (f (finProdFinEquiv.symm k).1,
        (finProdFinEquiv.symm k).2) := by
  ext k
  simp [coordPack_apply]

/-- Parameter-free `L`-definability of a relation `R ⊆ (Fin d → F)^n` means `∅`-definability of
its packed coordinate image `(coordPackEquiv n d F) '' R ⊆ F^{n * d}` (Section 2.1,
Remark 2.3). -/
@[expose] def IsBaseDefinable (L : Language.{u, v}) (F : Type w) [L.Structure F]
    {n d : ℕ} (R : Set (Fin n → Fin d → F)) : Prop :=
  (∅ : Set F).Definable L ((coordPackEquiv n d F) '' R)

/-- Unfolding characterization of `IsBaseDefinable`. -/
theorem isBaseDefinable_iff {L : Language.{u, v}} {F : Type w} [L.Structure F]
    {n d : ℕ} {R : Set (Fin n → Fin d → F)} :
    IsBaseDefinable L F R ↔ (∅ : Set F).Definable L ((coordPackEquiv n d F) '' R) :=
  Iff.rfl

/-- Membership in the packed image of `R` corresponds directly to membership in `R`. -/
theorem mem_image_coordPackEquiv {n d : ℕ} {F : Type w} (R : Set (Fin n → Fin d → F))
    (v : Fin (n * d) → F) :
    v ∈ (coordPackEquiv n d F) '' R ↔ coordUnpack v ∈ R :=
  ⟨fun ⟨xs, hxs, h⟩ ↦ h ▸ (coordUnpack_coordPack xs).symm ▸ hxs,
   fun h ↦ ⟨coordUnpack v, h, coordPack_coordUnpack v⟩⟩

/-- Lifting parameter-free base-definability along a language expansion `φ : L₀ →ᴸ L`. -/
theorem IsBaseDefinable.map_expansion {L₀ : Language.{u, v}} {L : Language.{u₁, v₁}}
    {F : Type w} [Language.Structure L₀ F] [Language.Structure L F] (φ : L₀ →ᴸ L)
    [φ.IsExpansionOn F] {n d : ℕ} {R : Set (Fin n → Fin d → F)} (hR : IsBaseDefinable L₀ F R) :
    IsBaseDefinable L F R :=
  Set.Definable.map_expansion hR φ

end CoordPacking

section KeyRelation

/-- The distinguished key ternary relation `K` on `Fin d → F` (Section 2.2):
collinearity `Col(a, b, c)` in the `.field` setting and weak betweenness `Bw(a, b, c)` in the
`.orderedField` setting. -/
@[expose] noncomputable def keyRel (k : BaseKind) (d : ℕ) (F : Type w)
    [inst : k.lang.Structure F] [h : F ⊨ k.theory] : Set (Fin 3 → Fin d → F) :=
  match k, inst, h with
  | .field, inst, h => {xs : Fin 3 → Fin d → F |
      let _ := @BaseKind.toField .field F inst h
      Collinear F ({xs 0, xs 1, xs 2} : Set (Fin d → F))}
  | .orderedField, inst, h => {xs : Fin 3 → Fin d → F |
      let _ := @BaseKind.toField .orderedField F inst h
      let _ := @BaseKind.toLinearOrder F inst h
      Wbtw F (xs 0) (xs 1) (xs 2)}

/-- Evaluation of `keyRel` in the `.field` case. -/
@[simp]
theorem keyRel_field_iff {d : ℕ} {F : Type w}
    [inst : (BaseKind.field.lang).Structure F] [h : F ⊨ BaseKind.field.theory]
    (xs : Fin 3 → Fin d → F) :
    xs ∈ @keyRel .field d F inst h ↔
      let _ := @FirstOrder.Field.fieldOfModelField F inst h
      Collinear F ({xs 0, xs 1, xs 2} : Set (Fin d → F)) :=
  Iff.rfl

/-- Evaluation of `keyRel` in the `.orderedField` case. -/
@[simp]
theorem keyRel_orderedField_iff {d : ℕ} {F : Type w}
    [inst : (BaseKind.orderedField.lang).Structure F] [h : F ⊨ BaseKind.orderedField.theory]
    (xs : Fin 3 → Fin d → F) :
    xs ∈ @keyRel .orderedField d F inst h ↔
      let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField F inst h
      let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField F inst h
      Wbtw F (xs 0) (xs 1) (xs 2) :=
  Iff.rfl

private noncomputable def ringPointEqFormula (d : ℕ) (i j : Fin 3) :
    Language.ring.BoundedFormula (Fin (3 * d)) 1 :=
  BoundedFormula.iInf fun r : Fin d ↦
    let vi : Language.ring.Term (Fin (3 * d) ⊕ Fin 1) :=
      Term.var (Sum.inl (finProdFinEquiv (i, r)))
    let vj : Language.ring.Term (Fin (3 * d) ⊕ Fin 1) :=
      Term.var (Sum.inl (finProdFinEquiv (j, r)))
    vi.bdEqual vj

private theorem realize_ringPointEqFormula {d : ℕ} {F : Type w}
    [(Language.ring).Structure F] (i j : Fin 3)
    (v : Fin (3 * d) → F) (t : F) :
    (ringPointEqFormula d i j).Realize v ![t] ↔ coordUnpack v i = coordUnpack v j := by
  simp only [ringPointEqFormula, BoundedFormula.realize_iInf, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inl, coordUnpack_apply, funext_iff]

private noncomputable def ringLineCombFormula (d : ℕ) :
    Language.ring.BoundedFormula (Fin (3 * d)) 1 :=
  BoundedFormula.iInf fun r : Fin d ↦
    let a : Language.ring.Term (Fin (3 * d) ⊕ Fin 1) :=
      Term.var (Sum.inl (finProdFinEquiv (0, r)))
    let b : Language.ring.Term (Fin (3 * d) ⊕ Fin 1) :=
      Term.var (Sum.inl (finProdFinEquiv (1, r)))
    let c : Language.ring.Term (Fin (3 * d) ⊕ Fin 1) :=
      Term.var (Sum.inl (finProdFinEquiv (2, r)))
    let t : Language.ring.Term (Fin (3 * d) ⊕ Fin 1) := Term.var (Sum.inr 0)
    b.bdEqual ((((1 : Language.ring.Term (Fin (3 * d) ⊕ Fin 1)) + (-t)) * a) + (t * c))

private theorem realize_ringLineCombFormula {d : ℕ} {F : Type w}
    [(Language.ring).Structure F] [F ⊨ Theory.field]
    (v : Fin (3 * d) → F) (t : F) :
    (ringLineCombFormula d).Realize v ![t] ↔
      let _ := FirstOrder.Field.fieldOfModelField F
      coordUnpack v 1 = (1 - t) • coordUnpack v 0 + t • coordUnpack v 2 := by
  let _ := FirstOrder.Field.fieldOfModelField F
  let _ := FirstOrder.Field.compatibleRingOfModelField F
  simp only [ringLineCombFormula, BoundedFormula.realize_iInf, BoundedFormula.realize_bdEqual,
    FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_mul, FirstOrder.Ring.realize_neg,
    FirstOrder.Ring.realize_one, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, coordUnpack_apply, funext_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← sub_eq_add_neg]

/-- Parameter-free `Language.ring`-formula on `Fin (3 * d)` defining ternary collinearity `Col`
on `Fin d → F`. -/
noncomputable def colFormula (d : ℕ) : Language.ring.Formula (Fin (3 * d)) :=
  (ringPointEqFormula d 0 1 ⊔ ringPointEqFormula d 1 2 ⊔ ringPointEqFormula d 0 2 ⊔
    ringLineCombFormula d).exs

private theorem realize_colFormula {d : ℕ} {F : Type w}
    [(Language.ring).Structure F] [F ⊨ Theory.field] (v : Fin (3 * d) → F) :
    (colFormula d).Realize v ↔
      let _ := FirstOrder.Field.fieldOfModelField F
      Collinear F ({coordUnpack v 0, coordUnpack v 1, coordUnpack v 2} : Set (Fin d → F)) := by
  let _ := FirstOrder.Field.fieldOfModelField F
  rw [colFormula, BoundedFormula.realize_exs, Collinear.triple_iff_exists_smul_add]
  have hEq : ∀ i j (x : Fin 1 → F),
      (ringPointEqFormula d i j).Realize v x ↔ coordUnpack v i = coordUnpack v j := by
    intro i j x
    have hx : x = ![x 0] := by ext k; fin_cases k; rfl
    rw [hx]
    exact realize_ringPointEqFormula i j v (x 0)
  have hLine : ∀ (x : Fin 1 → F),
      (ringLineCombFormula d).Realize v x ↔
        coordUnpack v 1 = (1 - x 0) • coordUnpack v 0 + x 0 • coordUnpack v 2 := by
    intro x
    have hx : x = ![x 0] := by ext k; fin_cases k; rfl
    rw [hx]
    exact realize_ringLineCombFormula v (x 0)
  constructor
  · rintro ⟨x, hx⟩
    simp only [BoundedFormula.realize_sup] at hx
    rcases hx with ((h01 | h12) | h02) | ht
    · exact Or.inl ((hEq 0 1 x).mp h01)
    · exact Or.inr (Or.inl ((hEq 1 2 x).mp h12))
    · exact Or.inr (Or.inr (Or.inl ((hEq 0 2 x).mp h02)))
    · exact Or.inr (Or.inr (Or.inr ⟨x 0, (hLine x).mp ht⟩))
  · rintro (h01 | h12 | h02 | ⟨t, ht⟩)
    · refine ⟨![0], ?_⟩
      simp only [BoundedFormula.realize_sup]
      exact Or.inl (Or.inl (Or.inl ((hEq 0 1 ![0]).mpr h01)))
    · refine ⟨![0], ?_⟩
      simp only [BoundedFormula.realize_sup]
      exact Or.inl (Or.inl (Or.inr ((hEq 1 2 ![0]).mpr h12)))
    · refine ⟨![0], ?_⟩
      simp only [BoundedFormula.realize_sup]
      exact Or.inl (Or.inr ((hEq 0 2 ![0]).mpr h02))
    · refine ⟨![t], ?_⟩
      simp only [BoundedFormula.realize_sup]
      exact Or.inr ((hLine ![t]).mpr ht)

/-- Parameter-free `BaseKind.orderedField.lang`-formula on `Fin (3 * d)` defining weak
betweenness `Bw` on `Fin d → F`. -/
noncomputable def wbtwFormula (d : ℕ) :
    (Language.ring.sum Language.order).Formula (Fin (3 * d)) :=
  let t : (Language.ring.sum Language.order).Term (Fin (3 * d) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let zeroT : (Language.ring.sum Language.order).Term (Fin (3 * d) ⊕ Fin 1) :=
    LHom.sumInl.onTerm (0 : Language.ring.Term (Fin (3 * d) ⊕ Fin 1))
  let oneT : (Language.ring.sum Language.order).Term (Fin (3 * d) ⊕ Fin 1) :=
    LHom.sumInl.onTerm (1 : Language.ring.Term (Fin (3 * d) ⊕ Fin 1))
  ((zeroT.le t) ⊓ (t.le oneT) ⊓ LHom.sumInl.onBoundedFormula (ringLineCombFormula d)).exs

private theorem realize_wbtwFormula {d : ℕ} {F : Type w}
    [instF : (Language.ring.sum Language.order).Structure F] [hF : F ⊨ Theory.orderedField]
    (v : Fin (3 * d) → F) :
    (wbtwFormula d).Realize v ↔
      let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField F instF hF
      let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField F instF hF
      Wbtw F (coordUnpack v 0) (coordUnpack v 1) (coordUnpack v 2) := by
  let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField F instF hF
  let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField F instF hF
  let rF := FirstOrder.OrderedRing.ringStructureOfOrderedRingStructure F
  have _ := FirstOrder.OrderedRing.modelField_of_model_orderedField F
  have _ : Language.OrderedStructure (Language.ring.sum Language.order) F :=
    @FirstOrder.OrderedRing.orderedStructure_of_model_orderedField F instF hF
  let _ := @FirstOrder.OrderedRing.compatibleRingOfModelOrderedField F instF hF
  have hExp : @LHom.IsExpansionOn Language.ring (Language.ring.sum Language.order)
      LHom.sumInl F rF instF :=
    ⟨fun _ _ ↦ rfl, fun R _ ↦ isEmptyElim R⟩
  have hzero : ∀ s : F, Term.realize (Sum.elim v ![s])
      (LHom.sumInl.onTerm (0 : Language.ring.Term (Fin (3 * d) ⊕ Fin 1))) = 0 := fun s ↦ by
    have hz := @LHom.realize_onTerm Language.ring (Language.ring.sum Language.order) F
      rF (Fin (3 * d) ⊕ Fin 1) instF LHom.sumInl hExp
      (0 : Language.ring.Term (Fin (3 * d) ⊕ Fin 1)) (Sum.elim v ![s])
    rw [hz]
    exact FirstOrder.Ring.realize_zero (Sum.elim v ![s])
  have hone : ∀ s : F, Term.realize (Sum.elim v ![s])
      (LHom.sumInl.onTerm (1 : Language.ring.Term (Fin (3 * d) ⊕ Fin 1))) = 1 := fun s ↦ by
    have ho := @LHom.realize_onTerm Language.ring (Language.ring.sum Language.order) F
      rF (Fin (3 * d) ⊕ Fin 1) instF LHom.sumInl hExp
      (1 : Language.ring.Term (Fin (3 * d) ⊕ Fin 1)) (Sum.elim v ![s])
    rw [ho]
    exact FirstOrder.Ring.realize_one (Sum.elim v ![s])
  have hline : ∀ s : F,
      (@BoundedFormula.Realize (Language.ring.sum Language.order) F instF _ _
        (LHom.sumInl.onBoundedFormula (ringLineCombFormula d)) v ![s]) ↔
      coordUnpack v 1 = (1 - s) • coordUnpack v 0 + s • coordUnpack v 2 := fun s ↦ by
    rw [@LHom.realize_onBoundedFormula Language.ring (Language.ring.sum Language.order) F
      rF (Fin (3 * d)) instF LHom.sumInl hExp]
    exact realize_ringLineCombFormula v s
  rw [wbtwFormula, BoundedFormula.realize_exs, Wbtw.iff_exists_smul_add]
  constructor
  · rintro ⟨x, hx⟩
    have hx' : x = ![x 0] := by ext k; fin_cases k; rfl
    rw [hx'] at hx
    simp only [BoundedFormula.realize_inf, Language.Term.realize_le, Term.realize_var,
      Sum.elim_inr, Matrix.cons_val_zero] at hx
    refine ⟨x 0, ?_, ?_, (hline (x 0)).mp hx.2⟩
    · simpa [hzero (x 0)] using hx.1.1
    · simpa [hone (x 0)] using hx.1.2
  · rintro ⟨t, ht0, ht1, htline⟩
    refine ⟨![t], ?_⟩
    simp only [BoundedFormula.realize_inf, Language.Term.realize_le, Term.realize_var,
      Sum.elim_inr, Matrix.cons_val_zero]
    exact ⟨⟨by simpa [hzero t] using ht0, by simpa [hone t] using ht1⟩, (hline t).mpr htline⟩

/-- Uniform parameter-free `k.lang`-formula defining `keyRel k d F` in every model `F` of
`k.theory` (Section 2.2). -/
noncomputable def keyFormula (k : BaseKind) (d : ℕ) : k.lang.Formula (Fin (3 * d)) :=
  match k with
  | .field => colFormula d
  | .orderedField => wbtwFormula d

/-- Realization of `keyFormula k d` in any model `F` of `k.theory`. -/
theorem realize_keyFormula {k : BaseKind} {d : ℕ} {F : Type w}
    [k.lang.Structure F] [F ⊨ k.theory] (v : Fin (3 * d) → F) :
    (keyFormula k d).Realize v ↔ coordUnpack v ∈ keyRel k d F := by
  cases k
  · rw [keyFormula, realize_colFormula, keyRel_field_iff]
  · rw [keyFormula, realize_wbtwFormula, keyRel_orderedField_iff]

/-- The key ternary relation `keyRel k d F` is parameter-free definable in the base language
`k.lang` (Section 2.2). -/
theorem keyRel_isBaseDefinable (k : BaseKind) (d : ℕ) (F : Type w)
    [k.lang.Structure F] [F ⊨ k.theory] :
    IsBaseDefinable k.lang F (keyRel k d F) := by
  rw [IsBaseDefinable, Set.empty_definable_iff]
  refine ⟨keyFormula k d, ?_⟩
  ext v
  change v ∈ (coordPackEquiv 3 d F) '' keyRel k d F ↔ (keyFormula k d).Realize v
  rw [mem_image_coordPackEquiv, realize_keyFormula]

/-- Any `k.lang`-isomorphism `σ : F ≃[k.lang] G` preserves `keyRel` componentwise. -/
theorem BaseKind.equiv_map_keyRel_iff {k : BaseKind} {d : ℕ} {F : Type u} {G : Type v}
    [instF : k.lang.Structure F] [hF : F ⊨ k.theory]
    [instG : k.lang.Structure G] [hG : G ⊨ k.theory]
    (σ : F ≃[k.lang] G) (xs : Fin 3 → Fin d → F) :
    (fun i j ↦ σ (xs i j)) ∈ keyRel k d G ↔ xs ∈ keyRel k d F := by
  cases k
  · simp only [keyRel_field_iff]
    let _ := @BaseKind.toField .field F instF hF
    let _ := @BaseKind.toField .field G instG hG
    let e := @langEquivToRingEquiv F G instF hF instG hG σ
    have h0 : (fun j ↦ σ (xs 0 j)) = fun j ↦ e (xs 0 j) := funext fun j ↦ rfl
    have h1 : (fun j ↦ σ (xs 1 j)) = fun j ↦ e (xs 1 j) := funext fun j ↦ rfl
    have h2 : (fun j ↦ σ (xs 2 j)) = fun j ↦ e (xs 2 j) := funext fun j ↦ rfl
    change Collinear G {fun j ↦ σ (xs 0 j), fun j ↦ σ (xs 1 j), fun j ↦ σ (xs 2 j)} ↔
      Collinear F {xs 0, xs 1, xs 2}
    rw [h0, h1, h2]
    exact RingEquiv.pi_map_collinear_triple_iff e (xs 0) (xs 1) (xs 2)
  · simp only [keyRel_orderedField_iff]
    let _ := @BaseKind.toField .orderedField F instF hF
    let _ := @BaseKind.toLinearOrder F instF hF
    let _ := @BaseKind.toField .orderedField G instG hG
    let _ := @BaseKind.toLinearOrder G instG hG
    let e := @langEquivToOrderRingIso F G instF hF instG hG σ
    have h0 : (fun j ↦ σ (xs 0 j)) = fun j ↦ e (xs 0 j) := funext fun j ↦ rfl
    have h1 : (fun j ↦ σ (xs 1 j)) = fun j ↦ e (xs 1 j) := funext fun j ↦ rfl
    have h2 : (fun j ↦ σ (xs 2 j)) = fun j ↦ e (xs 2 j) := funext fun j ↦ rfl
    change Wbtw G (fun j ↦ σ (xs 0 j)) (fun j ↦ σ (xs 1 j)) (fun j ↦ σ (xs 2 j)) ↔
      Wbtw F (xs 0) (xs 1) (xs 2)
    rw [h0, h1, h2]
    exact OrderRingIso.pi_map_wbtw_iff e (xs 0) (xs 1) (xs 2)

/-- Every affine equivalence on `Fin d → F` preserves `keyRel`. -/
theorem AffineEquiv.map_keyRel_iff {k : BaseKind} {d : ℕ} {F : Type w}
    [instF : k.lang.Structure F] [hF : F ⊨ k.theory]
    (A : let _ := k.toField F; (Fin d → F) ≃ᵃ[F] (Fin d → F))
    (xs : Fin 3 → Fin d → F) :
    (A ∘ xs) ∈ keyRel k d F ↔ xs ∈ keyRel k d F := by
  let _ := k.toField F
  cases k
  · simp only [keyRel_field_iff]
    change Collinear F {(A ∘ xs) 0, (A ∘ xs) 1, (A ∘ xs) 2} ↔ Collinear F {xs 0, xs 1, xs 2}
    rw [Collinear.triple_iff_exists_smul_add, Collinear.triple_iff_exists_smul_add]
    have h01 : A (xs 0) = A (xs 1) ↔ xs 0 = xs 1 := A.injective.eq_iff
    have h12 : A (xs 1) = A (xs 2) ↔ xs 1 = xs 2 := A.injective.eq_iff
    have h02 : A (xs 0) = A (xs 2) ↔ xs 0 = xs 2 := A.injective.eq_iff
    have hline : (∃ t : F, A (xs 1) = (1 - t) • A (xs 0) + t • A (xs 2)) ↔
        (∃ t : F, xs 1 = (1 - t) • xs 0 + t • xs 2) := by
      refine exists_congr fun t ↦ ?_
      have hlm := A.apply_lineMap (xs 0) (xs 2) t
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hlm
      rw [← hlm, A.injective.eq_iff]
    simp only [Function.comp_apply, h01, h12, h02, hline]
  · simp only [keyRel_orderedField_iff]
    let _ := BaseKind.toLinearOrder F
    let _ := BaseKind.isStrictOrderedRing F
    change Wbtw F (A (xs 0)) (A (xs 1)) (A (xs 2)) ↔ Wbtw F (xs 0) (xs 1) (xs 2)
    rw [Wbtw.iff_exists_lineMap, Wbtw.iff_exists_lineMap]
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [← A.apply_lineMap (xs 0) (xs 2) t, A.injective.eq_iff]

end KeyRelation

end Papers.arxiv_2607_29366
