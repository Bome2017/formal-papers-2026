/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Earnshaw, Chad Nester, Mario
   Román, "Monoidal categories graded by partial commutative monoids", arXiv:2603.16375,
   https://arxiv.org/abs/2603.16375, DOI: https://doi.org/10.46298/entics.19580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2603_16375.JeffreyTriplesEquiv
public import Mathlib.Data.ZMod.Basic

/-!
# Concrete Non-Degenerate Witness for Jeffrey Triples and Cartesian 3-Graded Categories

Construction of a non-degenerate strict Jeffrey triple `(V, S, C, J : V → S, K : S → C)` with
strictly increasing stages `V ⊊ S ⊊ C`, obtained by adjoining a commutative writer monoid `M` to a
Freyd category `F` (`writerJeffreyTriple`), and instantiating it with `finBoolStateFreydCat` and
`Multiplicative (ZMod 2)` (`finBoolWriterStateJeffreyTriple`).

## Main declarations

* `writerJeffreyTriple`: strict Jeffrey triple `(F.pureStr, M × F.pureStr, M × F.effStr)`
  obtained from any Freyd category `F` and commutative monoid `M`.
* `finBoolWriterStateJeffreyTriple`: concrete strict Jeffrey triple combining `FinSet` values,
  `ZMod 2` pure writer effects, and mutable `Bool` state effects.
* `finBoolWriterStateCartThreeGradMonCat`: corresponding cartesian `3`-graded monoidal category
  in `CartEGradMonCat pcmThree`.
* `finBoolWriterStateJeffreyTriple_nondegenerate`,
  `finBoolWriterStateCartThreeGradMonCat_nondegenerate`: proofs of nontrivial cartesian projections
  in `V = C_0`, non-surjectivity of `J = (-)_0^1`, non-centrality in `C = C_2`, and
  non-surjectivity of `K = (-)_1^2`.

## Source correspondence

* Supports Corollary (`arxivmain.tex` L1384–1388) with a non-degenerate three-stage instantiation.
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

universe v u

/-! ### Writer-graded Jeffrey triple over a Freyd category -/

@[instance_reducible]
private def writerCat (Obj : Type u) (str : Category.{v} Obj) (M : Type v) [Monoid M] :
    Category.{v} Obj where
  Hom X Y := M × str.Hom X Y
  id X := (1, str.id X)
  comp f g := (f.1 * g.1, str.comp f.2 g.2)
  id_comp f := Prod.ext (one_mul f.1) (str.id_comp f.2)
  comp_id f := Prod.ext (mul_one f.1) (str.comp_id f.2)
  assoc f g h := Prod.ext (mul_assoc f.1 g.1 h.1) (str.assoc f.2 g.2 h.2)

private lemma pair_heq {Obj : Type u} {Hom : Obj → Obj → Type v} {M : Type v}
    {m₁ m₂ : M} (hm : m₁ = m₂) {X₁ X₂ Y₁ Y₂ : Obj} (hx : X₁ = X₂) (hy : Y₁ = Y₂)
    {f₁ : Hom X₁ Y₁} {f₂ : Hom X₂ Y₂} (hf : HEq f₁ f₂) :
    HEq ((m₁, f₁) : M × Hom X₁ Y₁) ((m₂, f₂) : M × Hom X₂ Y₂) := by
  subst hm; subst hx; subst hy
  cases eq_of_heq hf
  rfl

private lemma writer_assoc_heq {Obj : Type u} (str : Category.{v} Obj) (M : Type v) [Monoid M]
    {A B C D D' E : Obj} (hBC : B = C) (hAE : A = E) (hDD' : D = D')
    {m₁ m₂ : M} (hm₁ : m₁ = 1) (hm₂ : m₂ = 1)
    (f : str.Hom A B) (g : str.Hom C D) (k : str.Hom E D')
    (h : let _ := str; HEq (f ≫ eqToHom hBC ≫ g) k) :
    let _ := writerCat Obj str M
    HEq (((m₁, f) : (writerCat Obj str M).Hom A B) ≫ eqToHom hBC ≫
        ((m₂, g) : (writerCat Obj str M).Hom C D))
      ((1, k) : (writerCat Obj str M).Hom E D') := by
  subst hBC; subst hAE; subst hDD'; subst hm₁; subst hm₂
  have h1 : @eqToHom Obj (writerCat Obj str M).toCategoryStruct B B rfl =
      ((1 : M), str.id B) := rfl
  have h2 : @eqToHom Obj str.toCategoryStruct B B rfl = str.id B := rfl
  change HEq ((writerCat Obj str M).comp (1, f)
      ((writerCat Obj str M).comp
        (@eqToHom Obj (writerCat Obj str M).toCategoryStruct B B rfl) (1, g)))
    (1, k)
  rw [h1]
  change HEq ((1 : M) * ((1 : M) * (1 : M)), str.comp f (str.comp (str.id B) g)) (1, k)
  dsimp only at h
  change HEq (str.comp f (str.comp (@eqToHom Obj str.toCategoryStruct B B rfl) g)) k at h
  rw [h2, str.id_comp] at h
  rw [one_mul, one_mul, str.id_comp]
  exact pair_heq rfl rfl rfl h

/-- Given any Freyd category `F = (V, C, η)` and any commutative monoid `M`, adjoining `M`-valued
writer effects to both pure and effectful computations yields a strict Jeffrey triple:
* values `V = F.pureStr` (cartesian strict monoidal),
* pure computations `S = M × F.pureStr` (symmetric strict monoidal via `mul_mul_mul_comm`),
* effectful computations `C = M × F.effStr` (symmetric strict premonoidal),
* inclusions `J(f) = (1, f)` and `K(m, f) = (m, η f)` (central via `mul_comm` and `η`). -/
def writerJeffreyTriple (F : FreydCat.{v, u}) (M : Type v) [CommMonoid M] :
    JeffreyTriple.{v, u} where
  Obj := F.Obj
  valStr := F.pureStr
  pureStr := writerCat F.Obj F.pureStr M
  effStr := writerCat F.Obj F.effStr M
  tensorObj := F.tensorObj
  tensorUnit := F.tensorUnit
  tensor_assoc := F.tensor_assoc
  unit_tensor := F.unit_tensor
  tensor_unit := F.tensor_unit
  valTensorHom := F.pureTensorHom
  valTensorHom_id_id := F.pureTensorHom_id_id
  valTensorHom_comp := F.pureTensorHom_comp
  valTensorHom_unit_right := F.pureTensorHom_unit_right
  valTensorHom_unit_left := F.pureTensorHom_unit_left
  valTensorHom_assoc := F.pureTensorHom_assoc
  isTerminalUnit := F.isTerminalUnit
  fst := F.fst
  snd := F.snd
  fst_def := F.fst_def
  snd_def := F.snd_def
  isBinaryProduct := F.isBinaryProduct
  pureTensorHom f g := (f.1 * g.1, F.pureTensorHom f.2 g.2)
  pureTensorHom_id_id X Y := Prod.ext (one_mul 1) (F.pureTensorHom_id_id X Y)
  pureTensorHom_comp f₁ g₁ f₂ g₂ :=
    Prod.ext (mul_mul_mul_comm f₁.1 g₁.1 f₂.1 g₂.1) (F.pureTensorHom_comp f₁.2 g₁.2 f₂.2 g₂.2)
  pureTensorHom_unit_right f :=
    pair_heq (mul_one f.1) (F.tensor_unit _) (F.tensor_unit _) (F.pureTensorHom_unit_right f.2)
  pureTensorHom_unit_left f :=
    pair_heq (one_mul f.1) (F.unit_tensor _) (F.unit_tensor _) (F.pureTensorHom_unit_left f.2)
  pureTensorHom_assoc f g h :=
    pair_heq (mul_assoc f.1 g.1 h.1) (F.tensor_assoc _ _ _) (F.tensor_assoc _ _ _)
      (F.pureTensorHom_assoc f.2 g.2 h.2)
  pureBraiding X Y := (1, F.braiding X Y)
  pureBraiding_naturality f g :=
    Prod.ext (((mul_one _).trans (mul_comm f.1 g.1)).trans (one_mul _).symm)
      (F.braiding_naturality f.2 g.2)
  pureBraiding_symm X Y := Prod.ext (one_mul 1) (F.braiding_symm X Y)
  pureBraiding_assoc X Y Z :=
    writer_assoc_heq F.pureStr M (F.tensor_assoc Y X Z) (F.tensor_assoc X Y Z)
      (F.tensor_assoc Y Z X).symm (one_mul 1) (one_mul 1)
      (F.pureTensorHom (F.braiding X Y) (F.pureStr.id Z))
      (F.pureTensorHom (F.pureStr.id Y) (F.braiding X Z))
      (F.braiding X (F.tensorObj Y Z))
      (F.braiding_assoc X Y Z)
  pureBraiding_unit X :=
    pair_heq rfl (F.tensor_unit X) (F.unit_tensor X) (F.braiding_unit X)
  effWhiskerLeft A {_ _} f := (f.1, F.effWhiskerLeft A f.2)
  effWhiskerLeft_id A X := Prod.ext rfl (F.effWhiskerLeft_id A X)
  effWhiskerLeft_comp A {_ _ _} f g := Prod.ext rfl (F.effWhiskerLeft_comp A f.2 g.2)
  effWhiskerRight f A := (f.1, F.effWhiskerRight f.2 A)
  effId_whiskerRight X A := Prod.ext rfl (F.effId_whiskerRight X A)
  effComp_whiskerRight f g A := Prod.ext rfl (F.effComp_whiskerRight f.2 g.2 A)
  effWhiskerLeft_whiskerRight A {_ _} f B :=
    pair_heq rfl (F.tensor_assoc _ _ _) (F.tensor_assoc _ _ _)
      (F.effWhiskerLeft_whiskerRight A f.2 B)
  effTensor_whiskerLeft A B {_ _} f :=
    pair_heq rfl (F.tensor_assoc _ _ _) (F.tensor_assoc _ _ _)
      (F.effTensor_whiskerLeft A B f.2)
  effWhiskerRight_tensor f A B :=
    pair_heq rfl (F.tensor_assoc _ _ _).symm (F.tensor_assoc _ _ _).symm
      (F.effWhiskerRight_tensor f.2 A B)
  effUnit_whiskerLeft f :=
    pair_heq rfl (F.unit_tensor _) (F.unit_tensor _) (F.effUnit_whiskerLeft f.2)
  effWhiskerRight_unit f :=
    pair_heq rfl (F.tensor_unit _) (F.tensor_unit _) (F.effWhiskerRight_unit f.2)
  effBraiding X Y := (1, F.effBraiding X Y)
  effBraiding_central_left A B {_ _} g :=
    Prod.ext ((mul_one _).trans (one_mul _).symm) (F.effBraiding_central_left A B g.2)
  effBraiding_central_right A B {_ _} g :=
    Prod.ext ((mul_one _).trans (one_mul _).symm) (F.effBraiding_central_right A B g.2)
  effBraiding_naturality_left f Z :=
    Prod.ext ((mul_one _).trans (one_mul _).symm) (F.effBraiding_naturality_left f.2 Z)
  effBraiding_naturality_right Z {_ _} f :=
    Prod.ext ((mul_one _).trans (one_mul _).symm) (F.effBraiding_naturality_right Z f.2)
  effBraiding_symm X Y := Prod.ext (one_mul 1) (F.effBraiding_symm X Y)
  effBraiding_assoc X Y Z :=
    writer_assoc_heq F.effStr M (F.tensor_assoc Y X Z) (F.tensor_assoc X Y Z)
      (F.tensor_assoc Y Z X).symm rfl rfl
      (F.effWhiskerRight (F.effBraiding X Y) Z)
      (F.effWhiskerLeft Y (F.effBraiding X Z))
      (F.effBraiding X (F.tensorObj Y Z))
      (F.effBraiding_assoc X Y Z)
  effBraiding_unit X :=
    pair_heq rfl (F.tensor_unit X) (F.unit_tensor X) (F.effBraiding_unit X)
  jMap f := (1, f)
  jMap_id _ := rfl
  jMap_comp _ _ := Prod.ext (one_mul 1).symm rfl
  jMap_tensorHom _ _ := Prod.ext (one_mul 1).symm rfl
  jMap_braiding X Y := Prod.ext rfl (F.braiding_eq_lift X Y).symm
  kMap f := (f.1, F.eta f.2)
  kMap_id X := Prod.ext rfl (F.eta_id X)
  kMap_comp f g := Prod.ext rfl (F.eta_comp f.2 g.2)
  kMap_whiskerLeft A {_ _} f := Prod.ext (one_mul f.1) (F.eta_whiskerLeft A f.2)
  kMap_whiskerRight f A := Prod.ext (mul_one f.1) (F.eta_whiskerRight f.2 A)
  kMap_central_left f g := Prod.ext (mul_comm g.1 f.1) (F.eta_central_left f.2 g.2)
  kMap_central_right f g := Prod.ext (mul_comm g.1 f.1) (F.eta_central_right f.2 g.2)
  kMap_braiding X Y := Prod.ext rfl (F.eta_braiding X Y)

/-! ### Non-degenerate concrete instantiation (`FinSet` + `ZMod 2` writer + `Bool` state) -/

/-- Concrete strict Jeffrey triple with `FinSet` values `V`, `ZMod 2` commutative writer pure
computations `S`, and `ZMod 2`-writer plus mutable `Bool`-state effectful computations `C`. -/
noncomputable def finBoolWriterStateJeffreyTriple : JeffreyTriple.{0, 0} :=
  writerJeffreyTriple finBoolStateFreydCat (Multiplicative (ZMod 2))

/-- The corresponding non-degenerate cartesian `3`-graded monoidal category in
`CartEGradMonCat pcmThree`. -/
noncomputable def finBoolWriterStateCartThreeGradMonCat :
    CartEGradMonCat.{0, 0, 0} pcmThree.{0} :=
  jeffreyTripleToCartThreeGradMon.{0, 0, 0}.obj finBoolWriterStateJeffreyTriple

/-- Verification that `finBoolWriterStateJeffreyTriple` has nontrivial cartesian projections in
`V`, strictly larger pure computations (`J : V → S` is non-surjective), genuinely non-central
effectful morphisms in `C`, and strictly larger effectful computations (`K : S → C` is
non-surjective). -/
theorem finBoolWriterStateJeffreyTriple_nondegenerate :
    (∃ X : finBoolWriterStateJeffreyTriple.Obj,
        finBoolWriterStateJeffreyTriple.fst X X ≠
          finBoolWriterStateJeffreyTriple.snd X X) ∧
      (∃ p : finBoolWriterStateJeffreyTriple.pureStr.Hom
          finBoolWriterStateJeffreyTriple.tensorUnit
          finBoolWriterStateJeffreyTriple.tensorUnit,
        ∀ v : finBoolWriterStateJeffreyTriple.valStr.Hom
            finBoolWriterStateJeffreyTriple.tensorUnit
            finBoolWriterStateJeffreyTriple.tensorUnit,
          finBoolWriterStateJeffreyTriple.jMap v ≠ p) ∧
      (∃ e : finBoolWriterStateJeffreyTriple.effStr.Hom
          finBoolWriterStateJeffreyTriple.tensorUnit
          finBoolWriterStateJeffreyTriple.tensorUnit,
        ¬ finBoolWriterStateJeffreyTriple.toEffSymStrictPremonCat.toStrictPremonCat.IsCentral e ∧
          ∀ p : finBoolWriterStateJeffreyTriple.pureStr.Hom
              finBoolWriterStateJeffreyTriple.tensorUnit
              finBoolWriterStateJeffreyTriple.tensorUnit,
            finBoolWriterStateJeffreyTriple.kMap p ≠ e) := by
  let T := finBoolWriterStateJeffreyTriple
  have hproj : ∃ X : T.Obj, T.fst X X ≠ T.snd X X := finBoolState_fst_ne_snd
  let p : T.pureStr.Hom T.tensorUnit T.tensorUnit :=
    (Multiplicative.ofAdd (1 : ZMod 2), finBoolStateFreydCat.pureStr.id T.tensorUnit)
  have hp : ∀ v : T.valStr.Hom T.tensorUnit T.tensorUnit, T.jMap v ≠ p := by
    intro v hv
    have hm : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) :=
      congrArg Prod.fst hv
    have ha : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd hm
    exact absurd ha (by decide)
  rcases finBoolState_not_isCentral with ⟨f, hf⟩
  let e : T.effStr.Hom T.tensorUnit T.tensorUnit :=
    ((1 : Multiplicative (ZMod 2)), f)
  have he_nc : ¬ T.toEffSymStrictPremonCat.toStrictPremonCat.IsCentral e := by
    intro hc
    refine hf ⟨fun {A B} g ↦ ?_, fun {A B} g ↦ ?_⟩
    · exact congrArg Prod.snd (hc.central_left ((1 : Multiplicative (ZMod 2)), g))
    · exact congrArg Prod.snd (hc.central_right ((1 : Multiplicative (ZMod 2)), g))
  have he_ns : ∀ p' : T.pureStr.Hom T.tensorUnit T.tensorUnit, T.kMap p' ≠ e := by
    intro p' hk
    apply he_nc
    rw [← hk]
    exact T.kMap_isCentral p'
  exact ⟨hproj, ⟨p, hp⟩, ⟨e, he_nc, he_ns⟩⟩

/-- Verification that `finBoolWriterStateCartThreeGradMonCat` has nontrivial cartesian projections
at grade `0`, non-surjective regrading `(-)_0^1`, a genuinely non-central grade-`2` morphism, and
non-surjective regrading `(-)_1^2`. -/
theorem finBoolWriterStateCartThreeGradMonCat_nondegenerate :
    (∃ X : finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.Obj,
        finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.fst X X ≠
          finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.snd X X) ∧
      (∃ p : finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.Hom pcmThreeOne
          finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.tensorUnit
          finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.tensorUnit,
        ∀ v : finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.Hom pcmThreeZero
            finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.tensorUnit
            finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.tensorUnit,
          finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.regrade
            (pcmThree.zero_extLE pcmThreeOne) v ≠ p) ∧
      (∃ e : finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.Hom pcmThreeTwo
          finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.tensorUnit
          finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.tensorUnit,
        ¬ (finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.fiberStrictPremonCat
            pcmThreeTwo).IsCentral e ∧
          ∀ p : finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.Hom pcmThreeOne
              finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.tensorUnit
              finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.tensorUnit,
            finBoolWriterStateCartThreeGradMonCat.toCartGradedMonCat.regrade
              pcmThree_one_extLE_two p ≠ e) := by
  let T' := cartThreeGradMonToJeffreyTriple.{0, 0, 0}.obj
    finBoolWriterStateCartThreeGradMonCat
  have hinv : T' = finBoolWriterStateJeffreyTriple :=
    cartThreeGradMon_right_inv finBoolWriterStateJeffreyTriple
  change (∃ X : T'.Obj, T'.fst X X ≠ T'.snd X X) ∧
      (∃ p : T'.pureStr.Hom T'.tensorUnit T'.tensorUnit,
        ∀ v : T'.valStr.Hom T'.tensorUnit T'.tensorUnit, T'.jMap v ≠ p) ∧
      (∃ e : T'.effStr.Hom T'.tensorUnit T'.tensorUnit,
        ¬ T'.toEffSymStrictPremonCat.toStrictPremonCat.IsCentral e ∧
          ∀ p : T'.pureStr.Hom T'.tensorUnit T'.tensorUnit, T'.kMap p ≠ e)
  rw [hinv]
  exact finBoolWriterStateJeffreyTriple_nondegenerate

end Papers.arxiv_2603_16375

end
