module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing He, Panyue Zhou, "A negative answer to
   a question on tilting objects and two-term complexes", arXiv:2609.02023,
   https://arxiv.org/abs/2609.02023v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SiltingMutation.ShiftedHom
public import PaperLib.RingTheory.DerivedMorita.PerfectEquivalence
public import Papers.arxiv_2609_02023.CounterexampleAlgebra

import Mathlib.Algebra.Homology.ShortComplex.Exact
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.MappingCone

/-!
# Silting Object $M = X \oplus Y \oplus Z \oplus W$ and Non-Tilting Witness in Degree $-1$

Over a field $k$ and the $9$-dimensional bound quiver algebra
$\Lambda = k(1 \xrightarrow{\alpha} 2 \xrightarrow{\beta} 3 \xrightarrow{\gamma} 4) /
(\alpha\beta\gamma)$, this module formalizes in $K^b(\mathrm{proj}\,\Lambda)$:

1. General bounded two-term biproduct and single-to-two-term mapping-cone triangle helpers
   (`boundedSingleZeroIsoTwoTermZero`, `twoTermBiprodIso`,
   `singleToTwoTermDistinguishedTriangle`).
2. The two-term complexes $X = (P_2 \xrightarrow{\alpha} P_1)$,
   $Y = (P_4 \xrightarrow{\gamma} P_3)$, $Z = P_3$, $W = \Sigma P_2$, and
   $M = (X \oplus Y) \oplus (Z \oplus W)$, proving that $M$ is silting
   (`isSilting_siltingM`) while $\beta : P_3 \to P_2$ induces a nonzero degree-$(-1)$
   self-extension so $M$ is neither pretilting nor tilting (`not_isPretilting_siltingM`,
   `not_isTilting_siltingM`).

## Main declarations

* `Papers.arxiv_2609_02023.boundedSingleZeroIsoTwoTermZero`,
  `Papers.arxiv_2609_02023.twoTermBiprodIso`,
  `Papers.arxiv_2609_02023.singleToTwoTermDistinguishedTriangle`: general bounded two-term
  single, biproduct, and mapping-cone triangle equivalences in `TauCeti.HomotopyCategory.Bounded C`.
* `Papers.arxiv_2609_02023.KbProj`, `Papers.arxiv_2609_02023.isIdempotentComplete_kbProj`,
  `Papers.arxiv_2609_02023.shiftFunctor_linear_kbProj`,
  `Papers.arxiv_2609_02023.complexX`, `Papers.arxiv_2609_02023.complexY`,
  `Papers.arxiv_2609_02023.complexZ`, `Papers.arxiv_2609_02023.complexW`,
  `Papers.arxiv_2609_02023.siltingM`, `Papers.arxiv_2609_02023.complexZIsoTwoTerm`,
  `Papers.arxiv_2609_02023.complexWIsoTwoTerm`: ambient bounded homotopy category
  $K^b(\mathrm{proj}\,\Lambda)$ and two-term summands of $M$.
* `Papers.arxiv_2609_02023.hom_siltingM_shift_one_eq_zero`,
  `Papers.arxiv_2609_02023.hom_siltingM_shift_eq_zero_of_ge_two`,
  `Papers.arxiv_2609_02023.isPresilting_siltingM`,
  `Papers.arxiv_2609_02023.generates_siltingM`,
  `Papers.arxiv_2609_02023.isSilting_siltingM`,
  `Papers.arxiv_2609_02023.betaNegExtZToW`,
  `Papers.arxiv_2609_02023.betaNegExtZToW_ne_zero`,
  `Papers.arxiv_2609_02023.nontrivial_hom_siltingM_shift_neg_one`,
  `Papers.arxiv_2609_02023.not_isPretilting_siltingM`,
  `Papers.arxiv_2609_02023.not_isTilting_siltingM`: siltingness of $M$ and non-tilting witness
  in degree $-1$.

## Source correspondence

* Section 3.2 (`tilting-silting.tex`, lines 313–389):
  - Ambient category and complexes (lines 313–326): `KbProj`, `isIdempotentComplete_kbProj`,
    `shiftFunctor_linear_kbProj`, `complexX`, `complexY`, `complexZ`, `complexW`, `siltingM`,
    `complexZIsoTwoTerm`, `complexWIsoTwoTerm`, `isTwoTerm_complexX`, `isTwoTerm_complexY`,
    `isTwoTerm_complexZ`, `isTwoTerm_complexW`, `isTwoTerm_siltingM`.
  - `\label{prop:M-silting}` (lines 327–380): `hom_complexX_complexX_shift_one_eq_zero`..
    `hom_complexW_complexW_shift_one_eq_zero`, `hom_siltingM_shift_one_eq_zero`,
    `hom_siltingM_shift_eq_zero_of_ge_two`, `isPresilting_siltingM`, `generates_siltingM`,
    `isSilting_siltingM`.
  - `\label{rem:M-not-tilting}` (lines 382–389): `betaNegExtZToW`, `betaNegExtZToW_ne_zero`,
    `instNontrivialHomSiltingMShiftNegOne`, `nontrivial_hom_siltingM_shift_neg_one`,
    `not_isPretilting_siltingM`, `not_isTilting_siltingM`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_02023

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated ZeroObject

universe u

/-! ### 1. General Two-Term Biproduct and Single-to-Two-Term Cone Helpers -/

section BoundedTwoTermHelpers
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

private noncomputable abbrev twoTermBounded {P₁ P₀ : C} (d : P₁ ⟶ P₀) : CochainComplex.Bounded C :=
  ⟨CochainComplex.twoTerm d, CochainComplex.bounded_twoTerm d⟩

private lemma quotient_obj_twoTermBounded {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    (TauCeti.HomotopyCategory.Bounded.quotient C).obj (twoTermBounded d) =
      TauCeti.HomotopyCategory.Bounded.twoTerm d := by
  apply ObjectProperty.FullSubcategory.ext
  exact (TauCeti.HomotopyCategory.Bounded.quotient_obj_obj C (twoTermBounded d)).trans
    (HomotopyCategory.twoTerm_def d).symm

private noncomputable abbrev singleBounded (A : C) : CochainComplex.Bounded C :=
  ⟨(CochainComplex.singleFunctor C 0).obj A,
    (CochainComplex.bounded_iff C _).mpr ⟨0, 0, inferInstance, inferInstance⟩⟩

private noncomputable def singleBoundedIso (A : C) :
    (TauCeti.HomotopyCategory.Bounded.singleFunctor C 0).obj A ≅
      (TauCeti.HomotopyCategory.Bounded.quotient C).obj (singleBounded A) :=
  (TauCeti.HomotopyCategory.Bounded.fullyFaithfulι C).preimageIso
    (((TauCeti.HomotopyCategory.Bounded.singleFunctorCompιIso C 0).app A) ≪≫
      ((HomotopyCategory.singleFunctorPostcompQuotientIso C 0).app A) ≪≫
      ((TauCeti.HomotopyCategory.Bounded.quotientCompιIso C).app (singleBounded A)).symm)

/-- Explicit isomorphism $A[0] \cong \mathrm{twoTerm}(0 : 0 \to A)$ in
`TauCeti.HomotopyCategory.Bounded C`. -/
noncomputable def boundedSingleZeroIsoTwoTermZero (A : C) :
    (TauCeti.HomotopyCategory.Bounded.singleFunctor C 0).obj A ≅
      TauCeti.HomotopyCategory.Bounded.twoTerm (0 : (0 : C) ⟶ A) :=
  singleBoundedIso A ≪≫
    (TauCeti.HomotopyCategory.Bounded.quotient C).mapIso
      (ObjectProperty.isoMk (CochainComplex.bounded C)
        (CochainComplex.twoTermZeroIsoSingleZero A).symm :
        singleBounded A ≅ twoTermBounded (0 : (0 : C) ⟶ A)) ≪≫
    eqToIso (quotient_obj_twoTermBounded (0 : (0 : C) ⟶ A))

private noncomputable def singleToTwoTermCochain {A E₁ E₀ : C} (dE : E₁ ⟶ E₀) (e₀ : A ⟶ E₀) :
    (CochainComplex.singleFunctor C 0).obj A ⟶ CochainComplex.twoTerm dE :=
  (CochainComplex.twoTermZeroIsoSingleZero A).inv ≫
    CochainComplex.twoTermHom (0 : (0 : C) ⟶ A) dE 0 e₀ (by simp)

private lemma singleToTwoTermCochain_f_zero {A E₁ E₀ : C} (dE : E₁ ⟶ E₀) (e₀ : A ⟶ E₀) :
    (singleToTwoTermCochain dE e₀).f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom ≫ e₀ ≫
        eqToHom (CochainComplex.twoTerm_X_zero dE).symm := by
  have hne : ¬((0 : ℤ) = -1) := by omega
  simp [singleToTwoTermCochain, CochainComplex.twoTermHom_def, hne,
    Category.assoc, eqToHom_trans_assoc, -CochainComplex.twoTerm_X_zero]

private lemma quotient_map_twoTermHom {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ) :
    (TauCeti.HomotopyCategory.Bounded.quotient C).map
        (ObjectProperty.homMk (CochainComplex.twoTermHom dP dQ f₁ f₀ hf) :
          twoTermBounded dP ⟶ twoTermBounded dQ) =
      eqToHom (quotient_obj_twoTermBounded dP) ≫
        TauCeti.HomotopyCategory.Bounded.twoTermHom dP dQ f₁ f₀ hf ≫
        eqToHom (quotient_obj_twoTermBounded dQ).symm := by
  have heqHom : ∀ {X Y : TauCeti.HomotopyCategory.Bounded C} (h : X = Y),
      (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
    rintro X _ rfl; rfl
  apply (TauCeti.HomotopyCategory.Bounded.ι C).map_injective
  change ((TauCeti.HomotopyCategory.Bounded.quotient C).map _).hom =
    (eqToHom _ ≫ TauCeti.HomotopyCategory.Bounded.twoTermHom dP dQ f₁ f₀ hf ≫ eqToHom _).hom
  rw [TauCeti.HomotopyCategory.Bounded.quotient_map_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, heqHom, heqHom]
  rfl

section WithBiprod
variable [HasBinaryBiproducts C]

/-- Canonical biproduct isomorphism $\mathrm{twoTerm}(d_1) \oplus \mathrm{twoTerm}(d_2) \cong
\mathrm{twoTerm}(d_1 \oplus d_2)$ in `TauCeti.HomotopyCategory.Bounded C`. -/
noncomputable def twoTermBiprodIso {P₁ P₀ Q₁ Q₀ : C} (d₁ : P₁ ⟶ P₀) (d₂ : Q₁ ⟶ Q₀) :
    TauCeti.HomotopyCategory.Bounded.twoTerm d₁ ⊞ TauCeti.HomotopyCategory.Bounded.twoTerm d₂ ≅
      TauCeti.HomotopyCategory.Bounded.twoTerm (biprod.map d₁ d₂) where
  hom := biprod.desc
    (TauCeti.HomotopyCategory.Bounded.twoTermHom d₁ (biprod.map d₁ d₂) biprod.inl biprod.inl
      (by simp))
    (TauCeti.HomotopyCategory.Bounded.twoTermHom d₂ (biprod.map d₁ d₂) biprod.inr biprod.inr
      (by simp))
  inv := biprod.lift
    (TauCeti.HomotopyCategory.Bounded.twoTermHom (biprod.map d₁ d₂) d₁ biprod.fst biprod.fst
      (by simp))
    (TauCeti.HomotopyCategory.Bounded.twoTermHom (biprod.map d₁ d₂) d₂ biprod.snd biprod.snd
      (by simp))
  hom_inv_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
  inv_hom_id := by
    rw [biprod.lift_desc, TauCeti.HomotopyCategory.Bounded.twoTermHom_comp,
      TauCeti.HomotopyCategory.Bounded.twoTermHom_comp,
      TauCeti.HomotopyCategory.Bounded.twoTermHom_add]
    simp

private lemma isZero_mappingCone_singleToTwoTerm_of_ne {A E₁ E₀ : C}
    (dE : E₁ ⟶ E₀) (e₀ : A ⟶ E₀) {i : ℤ} (hi1 : i ≠ -1) (hi0 : i ≠ 0) :
    IsZero ((CochainComplex.mappingCone (singleToTwoTermCochain dE e₀)).X i) :=
  (CochainComplex.mappingCone.isZero_X_iff _ _).mpr
    ⟨HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 A (i + 1) (by omega),
      CochainComplex.isZero_twoTerm_X_of_ne dE hi1 hi0⟩

private noncomputable def mappingConeSingleToTwoTermNegOneIso {A E₁ E₀ : C}
    (dE : E₁ ⟶ E₀) (e₀ : A ⟶ E₀) :
    (CochainComplex.mappingCone (singleToTwoTermCochain dE e₀)).X (-1) ≅ E₁ ⊞ A :=
  let φ := singleToTwoTermCochain dE e₀
  { hom := biprod.lift
      ((CochainComplex.mappingCone.snd φ).v (-1) (-1) (add_zero (-1)) ≫
        (CochainComplex.twoTermXNegOneIso dE).hom)
      ((CochainComplex.mappingCone.fst φ).1.v (-1) 0 rfl ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom)
    inv := biprod.desc
      ((CochainComplex.twoTermXNegOneIso dE).inv ≫ (CochainComplex.mappingCone.inr φ).f (-1))
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).inv ≫
        (CochainComplex.mappingCone.inl φ).v 0 (-1) rfl)
    hom_inv_id := by
      rw [biprod.lift_desc, Category.assoc, Category.assoc,
        ← Category.assoc (CochainComplex.twoTermXNegOneIso dE).hom, Iso.hom_inv_id,
        Category.id_comp,
        ← Category.assoc (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom, Iso.hom_inv_id,
        Category.id_comp, add_comm]
      exact CochainComplex.mappingCone.id_X φ (-1) 0 rfl
    inv_hom_id := by
      apply biprod.hom_ext' <;> apply biprod.hom_ext
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.assoc,
          ← Category.assoc ((CochainComplex.mappingCone.inr φ).f (-1)),
          CochainComplex.mappingCone.inr_f_snd_v φ (-1), Category.id_comp, Iso.inv_hom_id,
          Category.comp_id, biprod.inl_fst]
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.assoc,
          ← Category.assoc ((CochainComplex.mappingCone.inr φ).f (-1)),
          CochainComplex.mappingCone.inr_f_fst_v φ (-1) 0 rfl, zero_comp, comp_zero,
          Category.comp_id, biprod.inl_snd]
      · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.assoc,
          ← Category.assoc ((CochainComplex.mappingCone.inl φ).v 0 (-1) rfl),
          CochainComplex.mappingCone.inl_v_snd_v φ 0 (-1) rfl, zero_comp, comp_zero,
          Category.comp_id, biprod.inr_fst]
      · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.assoc,
          ← Category.assoc ((CochainComplex.mappingCone.inl φ).v 0 (-1) rfl),
          CochainComplex.mappingCone.inl_v_fst_v φ 0 (-1) rfl, Category.id_comp, Iso.inv_hom_id,
          Category.comp_id, biprod.inr_snd] }

private noncomputable def mappingConeSingleToTwoTermZeroIso {A E₁ E₀ : C}
    (dE : E₁ ⟶ E₀) (e₀ : A ⟶ E₀) :
    (CochainComplex.mappingCone (singleToTwoTermCochain dE e₀)).X 0 ≅ E₀ :=
  let φ := singleToTwoTermCochain dE e₀
  { hom := (CochainComplex.mappingCone.snd φ).v 0 0 (add_zero 0) ≫
      (CochainComplex.twoTermXZeroIso dE).hom
    inv := (CochainComplex.twoTermXZeroIso dE).inv ≫
      (CochainComplex.mappingCone.inr φ).f 0
    hom_inv_id := by
      rw [Category.assoc, ← Category.assoc (CochainComplex.twoTermXZeroIso dE).hom,
        Iso.hom_inv_id, Category.id_comp]
      have hfst : (CochainComplex.mappingCone.fst φ).1.v 0 1 rfl = 0 :=
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 A 1 (by omega)).eq_of_tgt _ _
      simpa [hfst] using CochainComplex.mappingCone.id_X φ 0 1 rfl
    inv_hom_id := by
      rw [Category.assoc, ← Category.assoc ((CochainComplex.mappingCone.inr φ).f 0),
        CochainComplex.mappingCone.inr_f_snd_v φ 0, Category.id_comp, Iso.inv_hom_id] }

private lemma inl_comp_mappingConeSingleToTwoTermNegOneIso_hom {A E₁ E₀ : C}
    (dE : E₁ ⟶ E₀) (e₀ : A ⟶ E₀) :
    (CochainComplex.mappingCone.inl (singleToTwoTermCochain dE e₀)).v 0 (-1) rfl ≫
      (mappingConeSingleToTwoTermNegOneIso dE e₀).hom =
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom ≫ biprod.inr := by
  let φ := singleToTwoTermCochain dE e₀
  dsimp only [mappingConeSingleToTwoTermNegOneIso]
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.lift_fst,
      ← Category.assoc ((CochainComplex.mappingCone.inl φ).v 0 (-1) rfl),
      CochainComplex.mappingCone.inl_v_snd_v φ 0 (-1) rfl, zero_comp,
      Category.assoc, biprod.inr_fst, comp_zero]
  · rw [Category.assoc, biprod.lift_snd,
      ← Category.assoc ((CochainComplex.mappingCone.inl φ).v 0 (-1) rfl),
      CochainComplex.mappingCone.inl_v_fst_v φ 0 (-1) rfl, Category.id_comp,
      Category.assoc, biprod.inr_snd, Category.comp_id]

private lemma inr_comp_mappingConeSingleToTwoTermNegOneIso_hom {A E₁ E₀ : C}
    (dE : E₁ ⟶ E₀) (e₀ : A ⟶ E₀) :
    (CochainComplex.mappingCone.inr (singleToTwoTermCochain dE e₀)).f (-1) ≫
      (mappingConeSingleToTwoTermNegOneIso dE e₀).hom =
    (CochainComplex.twoTermXNegOneIso dE).hom ≫ biprod.inl := by
  let φ := singleToTwoTermCochain dE e₀
  dsimp only [mappingConeSingleToTwoTermNegOneIso]
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.lift_fst,
      ← Category.assoc ((CochainComplex.mappingCone.inr φ).f (-1)),
      CochainComplex.mappingCone.inr_f_snd_v φ (-1), Category.id_comp,
      Category.assoc, biprod.inl_fst, Category.comp_id]
  · rw [Category.assoc, biprod.lift_snd,
      ← Category.assoc ((CochainComplex.mappingCone.inr φ).f (-1)),
      CochainComplex.mappingCone.inr_f_fst_v φ (-1) 0 rfl, zero_comp,
      Category.assoc, biprod.inl_snd, comp_zero]

private lemma inr_comp_mappingConeSingleToTwoTermZeroIso_hom {A E₁ E₀ : C}
    (dE : E₁ ⟶ E₀) (e₀ : A ⟶ E₀) :
    (CochainComplex.mappingCone.inr (singleToTwoTermCochain dE e₀)).f 0 ≫
      (mappingConeSingleToTwoTermZeroIso dE e₀).hom =
    (CochainComplex.twoTermXZeroIso dE).hom := by
  let φ := singleToTwoTermCochain dE e₀
  dsimp only [mappingConeSingleToTwoTermZeroIso]
  rw [← Category.assoc, CochainComplex.mappingCone.inr_f_snd_v φ 0, Category.id_comp]

private noncomputable def mappingConeSingleToTwoTermCompIso {A E₁ E₀ : C}
    (dE : E₁ ⟶ E₀) (e₀ : A ⟶ E₀) (i : ℤ) :
    (CochainComplex.mappingCone (singleToTwoTermCochain dE e₀)).X i ≅
      (CochainComplex.twoTerm (biprod.desc dE e₀)).X i :=
  if hi1 : i = -1 then
    eqToIso (congrArg _ hi1) ≪≫ mappingConeSingleToTwoTermNegOneIso dE e₀ ≪≫
      (CochainComplex.twoTermXNegOneIso (biprod.desc dE e₀)).symm ≪≫
      eqToIso (congrArg _ hi1.symm)
  else if hi0 : i = 0 then
    eqToIso (congrArg _ hi0) ≪≫ mappingConeSingleToTwoTermZeroIso dE e₀ ≪≫
      (CochainComplex.twoTermXZeroIso (biprod.desc dE e₀)).symm ≪≫
      eqToIso (congrArg _ hi0.symm)
  else
    (isZero_mappingCone_singleToTwoTerm_of_ne dE e₀ hi1 hi0).iso
      (CochainComplex.isZero_twoTerm_X_of_ne (biprod.desc dE e₀) hi1 hi0)

private noncomputable def mappingConeSingleToTwoTermIso {A E₁ E₀ : C}
    (dE : E₁ ⟶ E₀) (e₀ : A ⟶ E₀) :
    CochainComplex.mappingCone (singleToTwoTermCochain dE e₀) ≅
      CochainComplex.twoTerm (biprod.desc dE e₀) :=
  HomologicalComplex.Hom.isoOfComponents (mappingConeSingleToTwoTermCompIso dE e₀) fun i j hij ↦ by
    have hj : i + 1 = j := hij
    by_cases hi1 : i = -1
    · subst hi1; obtain rfl : j = 0 := by omega
      have hne : ¬((0 : ℤ) = -1) := by omega
      simp only [mappingConeSingleToTwoTermCompIso, dite_true, hne, dite_false,
        Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToHom_refl, Category.id_comp, Category.comp_id,
        CochainComplex.twoTermXNegOneIso_inv, CochainComplex.twoTermXZeroIso_inv,
        CochainComplex.twoTerm_d_neg_one_zero_eq, Category.assoc, eqToHom_trans_assoc]
      apply CochainComplex.mappingCone.ext_from (singleToTwoTermCochain dE e₀) 0 (-1) rfl
      · rw [CochainComplex.mappingCone.inl_v_d_assoc _ 0 (-1) 1 rfl rfl]
        have hdA : ((CochainComplex.singleFunctor C 0).obj A).d 0 1 = 0 := rfl
        rw [hdA, zero_comp, sub_zero,
          ← Category.assoc ((CochainComplex.mappingCone.inl _).v 0 (-1) rfl),
          inl_comp_mappingConeSingleToTwoTermNegOneIso_hom, Category.assoc, biprod.inr_desc_assoc,
          Category.assoc, ← Category.assoc ((CochainComplex.mappingCone.inr _).f 0),
          inr_comp_mappingConeSingleToTwoTermZeroIso_hom, singleToTwoTermCochain_f_zero]
        simp
      · rw [CochainComplex.mappingCone.inr_f_d_assoc _ (-1) 0,
          ← Category.assoc ((CochainComplex.mappingCone.inr _).f (-1)),
          inr_comp_mappingConeSingleToTwoTermNegOneIso_hom, Category.assoc, biprod.inl_desc_assoc,
          ← Category.assoc ((CochainComplex.mappingCone.inr _).f 0),
          inr_comp_mappingConeSingleToTwoTermZeroIso_hom, CochainComplex.twoTerm_d_neg_one_zero_eq,
          CochainComplex.twoTermXNegOneIso_hom, CochainComplex.twoTermXZeroIso_hom]
        simp only [Int.reduceNeg, CochainComplex.twoTerm_X_neg_one,
          CochainComplex.twoTerm_X_zero, Category.assoc]
        change eqToHom (rfl : E₁ = E₁) ≫ dE ≫ eqToHom (rfl : E₀ = E₀) =
          eqToHom (rfl : E₁ = E₁) ≫ dE ≫ eqToHom (rfl : E₀ = E₀) ≫
            eqToHom (rfl : E₀ = E₀) ≫ eqToHom (rfl : E₀ = E₀)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    · by_cases hi0 : i = 0
      · subst hi0; obtain rfl : j = 1 := by omega
        exact (CochainComplex.isZero_twoTerm_X_of_ne (biprod.desc dE e₀)
          (by omega) (by omega)).eq_of_tgt _ _
      · exact (isZero_mappingCone_singleToTwoTerm_of_ne dE e₀ hi1 hi0).eq_of_src _ _

private lemma inr_comp_mappingConeSingleToTwoTermIso_hom {A E₁ E₀ : C}
    (dE : E₁ ⟶ E₀) (e₀ : A ⟶ E₀) :
    CochainComplex.mappingCone.inr (singleToTwoTermCochain dE e₀) ≫
      (mappingConeSingleToTwoTermIso dE e₀).hom =
    CochainComplex.twoTermHom dE (biprod.desc dE e₀) biprod.inl (𝟙 E₀) (by simp) := by
  ext i
  by_cases hi1 : i = -1
  · subst hi1
    simp only [HomologicalComplex.comp_f, mappingConeSingleToTwoTermIso,
      HomologicalComplex.Hom.isoOfComponents_hom_f, mappingConeSingleToTwoTermCompIso, dite_true,
      Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToHom_refl, Category.id_comp, Category.comp_id,
      CochainComplex.twoTermHom_def, CochainComplex.twoTermXNegOneIso_inv]
    rw [← Category.assoc, inr_comp_mappingConeSingleToTwoTermNegOneIso_hom, Category.assoc]
    rfl
  · by_cases hi0 : i = 0
    · subst hi0
      have hne : ¬((0 : ℤ) = -1) := by omega
      simp only [HomologicalComplex.comp_f, mappingConeSingleToTwoTermIso,
        HomologicalComplex.Hom.isoOfComponents_hom_f, mappingConeSingleToTwoTermCompIso,
        hne, dite_false, dite_true, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToHom_refl,
        Category.id_comp, Category.comp_id, CochainComplex.twoTermHom_def,
        CochainComplex.twoTermXZeroIso_inv]
      rw [← Category.assoc, inr_comp_mappingConeSingleToTwoTermZeroIso_hom]
      rfl
    · exact (CochainComplex.isZero_twoTerm_X_of_ne dE hi1 hi0).eq_of_src _ _

/-- Canonical mapping-cone distinguished triangle $A[0] \xrightarrow{e_0} \mathrm{twoTerm}(d_E)
\to \mathrm{twoTerm}((d_E, e_0)) \to A[0][1]$ in `TauCeti.HomotopyCategory.Bounded C`. -/
theorem singleToTwoTermDistinguishedTriangle {A E₁ E₀ : C}
    (dE : E₁ ⟶ E₀) (e₀ : A ⟶ E₀) :
    ∃ p : TauCeti.HomotopyCategory.Bounded.twoTerm (biprod.desc dE e₀) ⟶
        ((TauCeti.HomotopyCategory.Bounded.singleFunctor C 0).obj A)⟦(1 : ℤ)⟧,
      Triangle.mk
        ((boundedSingleZeroIsoTwoTermZero A).hom ≫
          TauCeti.HomotopyCategory.Bounded.twoTermHom (0 : (0 : C) ⟶ A) dE 0 e₀ (by simp))
        (TauCeti.HomotopyCategory.Bounded.twoTermHom dE (biprod.desc dE e₀) biprod.inl (𝟙 E₀)
          (by simp))
        p ∈ distTriang (TauCeti.HomotopyCategory.Bounded C) := by
  let Q := TauCeti.HomotopyCategory.Bounded.quotient C
  let φ_bdd : singleBounded A ⟶ twoTermBounded dE :=
    ObjectProperty.homMk (singleToTwoTermCochain dE e₀)
  have hTri :=
    TauCeti.HomotopyCategory.Bounded.quotient_mapTriangle_mappingConeTriangle_mem_distTriang φ_bdd
  let e₁ := singleBoundedIso A
  let e₂ : TauCeti.HomotopyCategory.Bounded.twoTerm dE ≅ Q.obj (twoTermBounded dE) :=
    eqToIso (quotient_obj_twoTermBounded dE).symm
  let eCone : CochainComplex.Bounded.mappingCone φ_bdd ≅ twoTermBounded (biprod.desc dE e₀) :=
    ObjectProperty.isoMk (CochainComplex.bounded C) (mappingConeSingleToTwoTermIso dE e₀)
  let e₃ : TauCeti.HomotopyCategory.Bounded.twoTerm (biprod.desc dE e₀) ≅
      Q.obj (CochainComplex.Bounded.mappingCone φ_bdd) :=
    eqToIso (quotient_obj_twoTermBounded (biprod.desc dE e₀)).symm ≪≫ Q.mapIso eCone.symm
  refine ⟨e₃.hom ≫ (Q.mapTriangle.obj (CochainComplex.Bounded.mappingConeTriangle φ_bdd)).mor₃ ≫
      e₁.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ hTri _ (Triangle.isoMk _ _ e₁ e₂ e₃ ?_ ?_ ?_)⟩
  · dsimp only [Functor.mapTriangle_obj, Triangle.mk,
      CochainComplex.Bounded.mappingConeTriangle_mor₁, e₁, e₂, boundedSingleZeroIsoTwoTermZero]
    have hm := quotient_map_twoTermHom (0 : (0 : C) ⟶ A) dE 0 e₀ (by simp)
    have hcomp : Q.map (ObjectProperty.isoMk (CochainComplex.bounded C)
          (CochainComplex.twoTermZeroIsoSingleZero A).symm :
          singleBounded A ≅ twoTermBounded (0 : (0 : C) ⟶ A)).hom ≫
        Q.map (ObjectProperty.homMk
          (CochainComplex.twoTermHom (0 : (0 : C) ⟶ A) dE 0 e₀ (by simp)) :
          twoTermBounded 0 ⟶ twoTermBounded dE) = Q.map φ_bdd := by
      rw [← Q.map_comp]; rfl
    simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
    rw [← hm, hcomp]
  · dsimp only [Functor.mapTriangle_obj, Triangle.mk,
      CochainComplex.Bounded.mappingConeTriangle_mor₂, e₂, e₃]
    have hm := quotient_map_twoTermHom dE (biprod.desc dE e₀) biprod.inl (𝟙 E₀) (by simp)
    have hinr : (ObjectProperty.homMk (CochainComplex.mappingCone.inr φ_bdd.hom) :
        twoTermBounded dE ⟶ CochainComplex.Bounded.mappingCone φ_bdd) =
        ObjectProperty.homMk (CochainComplex.twoTermHom dE (biprod.desc dE e₀) biprod.inl (𝟙 E₀)
          (by simp)) ≫ eCone.inv := by
      apply ObjectProperty.hom_ext
      change CochainComplex.mappingCone.inr _ =
        CochainComplex.twoTermHom dE (biprod.desc dE e₀) biprod.inl (𝟙 E₀) (by simp) ≫
          (mappingConeSingleToTwoTermIso dE e₀).inv
      rw [← inr_comp_mappingConeSingleToTwoTermIso_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Iso.symm_hom, hinr, Q.map_comp, hm]
    simp
  · dsimp only [Functor.mapTriangle_obj, Triangle.mk,
      CochainComplex.Bounded.mappingConeTriangle_obj₁, Q]
    have hshift : e₁.inv⟦(1 : ℤ)⟧' ≫ e₁.hom⟦(1 : ℤ)⟧' = 𝟙 _ := by
      rw [← (shiftFunctor _ (1 : ℤ)).map_comp, e₁.inv_hom_id, (shiftFunctor _ (1 : ℤ)).map_id]
    simp only [Category.assoc, hshift, Category.comp_id]
end WithBiprod
end BoundedTwoTermHelpers

/-! ### 2. Ambient Bounded Homotopy Category `KbProj k` and Complexes `X, Y, Z, W, M` -/

section AmbientAndSiltingSummands
variable (k : Type u) [Field k]

/-- Ambient bounded homotopy category $K^b(\mathrm{proj}\,\Lambda)$ of finitely generated
projective right $\Lambda$-modules over `CounterexampleAlg k`. -/
abbrev KbProj := TauCeti.HomotopyCategory.Bounded (ProjCat k)

/-- $K^b(\mathrm{proj}\,\Lambda)$ (`KbProj k`) is idempotent complete. -/
theorem isIdempotentComplete_kbProj : IsIdempotentComplete (KbProj k) :=
  TauCeti.instIsIdempotentCompleteBoundedFiniteProjectiveModules (CounterexampleAlg k)ᵐᵒᵖ

/-- Confirm $k$-linearity of every shift functor `shiftFunctor (KbProj k) n` on `KbProj k`. -/
theorem shiftFunctor_linear_kbProj (n : ℤ) : (shiftFunctor (KbProj k) n).Linear k := inferInstance

/-- Two-term complex $X = (P_2 \xrightarrow{\alpha} P_1)$ in `KbProj k`. -/
@[expose] noncomputable def complexX : KbProj k :=
  TauCeti.HomotopyCategory.Bounded.twoTerm (alphaHom k)

lemma complexX_def : complexX k = TauCeti.HomotopyCategory.Bounded.twoTerm (alphaHom k) := rfl

/-- Two-term complex $Y = (P_4 \xrightarrow{\gamma} P_3)$ in `KbProj k`. -/
@[expose] noncomputable def complexY : KbProj k :=
  TauCeti.HomotopyCategory.Bounded.twoTerm (gammaHom k)

lemma complexY_def : complexY k = TauCeti.HomotopyCategory.Bounded.twoTerm (gammaHom k) := rfl

/-- Degree-$0$ stalk complex $Z = P_3$ in `KbProj k`. -/
@[expose] noncomputable def complexZ : KbProj k :=
  (TauCeti.HomotopyCategory.Bounded.singleFunctor (ProjCat k) 0).obj (P3 k)

lemma complexZ_def :
    complexZ k = (TauCeti.HomotopyCategory.Bounded.singleFunctor (ProjCat k) 0).obj (P3 k) := rfl

/-- Shifted stalk complex $W = \Sigma P_2$ concentrated in degree $-1$ in `KbProj k`. -/
@[expose] noncomputable def complexW : KbProj k :=
  ((TauCeti.HomotopyCategory.Bounded.singleFunctor (ProjCat k) 0).obj (P2 k))⟦(1 : ℤ)⟧

lemma complexW_def : complexW k =
    ((TauCeti.HomotopyCategory.Bounded.singleFunctor (ProjCat k) 0).obj (P2 k))⟦(1 : ℤ)⟧ := rfl

/-- Silting object $M = (X \oplus Y) \oplus (Z \oplus W)$ in `KbProj k`. -/
@[expose] noncomputable def siltingM : KbProj k :=
  (complexX k ⊞ complexY k) ⊞ (complexZ k ⊞ complexW k)

lemma siltingM_def : siltingM k = ((complexX k ⊞ complexY k) ⊞ (complexZ k ⊞ complexW k)) := rfl

/-- Explicit isomorphism identifying $Z = P_3[0]$ with $\mathrm{twoTerm}(0 : 0 \to P_3)$ in
`KbProj k`. -/
@[expose] noncomputable def complexZIsoTwoTerm :
    complexZ k ≅ TauCeti.HomotopyCategory.Bounded.twoTerm (0 : (0 : ProjCat k) ⟶ P3 k) :=
  boundedSingleZeroIsoTwoTermZero (P3 k)

lemma complexZIsoTwoTerm_def : complexZIsoTwoTerm k = boundedSingleZeroIsoTwoTermZero (P3 k) := rfl

/-- Explicit isomorphism identifying $W = \Sigma P_2$ with $\mathrm{twoTerm}(0 : P_2 \to 0)$ in
`KbProj k`. -/
@[expose] noncomputable def complexWIsoTwoTerm :
    complexW k ≅ TauCeti.HomotopyCategory.Bounded.twoTerm (0 : P2 k ⟶ (0 : ProjCat k)) :=
  (TauCeti.HomotopyCategory.Bounded.twoTermZeroRightIsoSingleZeroShiftOne (P2 k)).symm

lemma complexWIsoTwoTerm_def : complexWIsoTwoTerm k =
    (TauCeti.HomotopyCategory.Bounded.twoTermZeroRightIsoSingleZeroShiftOne (P2 k)).symm := rfl

/-- `complexX k` belongs to the two-term subcategory `K^{[-1,0]}(proj Λ)`. -/
theorem isTwoTerm_complexX : TauCeti.HomotopyCategory.Bounded.IsTwoTerm (ProjCat k) (complexX k) :=
  TauCeti.HomotopyCategory.Bounded.isTwoTerm_twoTerm (alphaHom k)

/-- `complexY k` belongs to the two-term subcategory `K^{[-1,0]}(proj Λ)`. -/
theorem isTwoTerm_complexY : TauCeti.HomotopyCategory.Bounded.IsTwoTerm (ProjCat k) (complexY k) :=
  TauCeti.HomotopyCategory.Bounded.isTwoTerm_twoTerm (gammaHom k)

/-- `complexZ k` belongs to the two-term subcategory `K^{[-1,0]}(proj Λ)`. -/
theorem isTwoTerm_complexZ : TauCeti.HomotopyCategory.Bounded.IsTwoTerm (ProjCat k) (complexZ k) :=
  TauCeti.HomotopyCategory.Bounded.isTwoTerm_single_zero (P3 k)

/-- `complexW k` belongs to the two-term subcategory `K^{[-1,0]}(proj Λ)`. -/
theorem isTwoTerm_complexW : TauCeti.HomotopyCategory.Bounded.IsTwoTerm (ProjCat k) (complexW k) :=
  TauCeti.HomotopyCategory.Bounded.isTwoTerm_shift_one_single_zero (P2 k)

/-- `siltingM k` belongs to the two-term subcategory `K^{[-1,0]}(proj Λ)`. -/
theorem isTwoTerm_siltingM : TauCeti.HomotopyCategory.Bounded.IsTwoTerm (ProjCat k) (siltingM k) :=
  TauCeti.HomotopyCategory.Bounded.isTwoTerm_biprod
    (TauCeti.HomotopyCategory.Bounded.isTwoTerm_biprod (isTwoTerm_complexX k)
      (isTwoTerm_complexY k))
    (TauCeti.HomotopyCategory.Bounded.isTwoTerm_biprod (isTwoTerm_complexZ k)
      (isTwoTerm_complexW k))

end AmbientAndSiltingSummands

/-! ### 3. Siltingness of $M$ and Non-Tilting Witness in Degree $-1$ -/

section SiltingProof
variable {k : Type u} [Field k]

private lemma hom_shift_one_eq_zero_of_twoTermIso {U V : KbProj k}
    {T₁ T₀ U₁ U₀ : ProjCat k} {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    (eT : U ≅ TauCeti.HomotopyCategory.Bounded.twoTerm dT)
    (eU : V ≅ TauCeti.HomotopyCategory.Bounded.twoTerm dU)
    (h : ∀ w : T₁ ⟶ U₀, ∃ (f₁ : T₁ ⟶ U₁) (f₀ : T₀ ⟶ U₀), w = f₁ ≫ dU + dT ≫ f₀)
    (φ : U ⟶ V⟦(1 : ℤ)⟧) : φ = 0 := by
  have h0 : ∀ ψ : TauCeti.HomotopyCategory.Bounded.twoTerm dT ⟶
      (TauCeti.HomotopyCategory.Bounded.twoTerm dU)⟦(1 : ℤ)⟧, ψ = 0 :=
    (TauCeti.HomotopyCategory.Bounded.forall_hom_twoTerm_shift_one_eq_zero_iff dT dU).mpr h
  have hmid : eT.inv ≫ φ ≫ eU.hom⟦(1 : ℤ)⟧' = 0 := h0 _
  calc φ = (eT.hom ≫ eT.inv) ≫ φ ≫ (eU.hom ≫ eU.inv)⟦(1 : ℤ)⟧' := by simp
    _ = eT.hom ≫ (eT.inv ≫ φ ≫ eU.hom⟦(1 : ℤ)⟧') ≫ eU.inv⟦(1 : ℤ)⟧' := by
      rw [Functor.map_comp]; simp only [Category.assoc]
    _ = 0 := by rw [hmid, zero_comp, comp_zero]

private lemma hom_shift_one_eq_zero_of_hom_eq_zero {U V : KbProj k}
    {T₁ T₀ U₁ U₀ : ProjCat k} {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    (eT : U ≅ TauCeti.HomotopyCategory.Bounded.twoTerm dT)
    (eU : V ≅ TauCeti.HomotopyCategory.Bounded.twoTerm dU)
    (hw : ∀ w : T₁ ⟶ U₀, w = 0) (φ : U ⟶ V⟦(1 : ℤ)⟧) : φ = 0 :=
  hom_shift_one_eq_zero_of_twoTermIso eT eU
    (fun w ↦ ⟨0, 0, (hw w).trans (by rw [zero_comp, comp_zero, add_zero])⟩) φ

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(X, \Sigma X) = 0$ (`k\alpha / k\alpha = 0`). -/
theorem hom_complexX_complexX_shift_one_eq_zero (f : complexX k ⟶ (complexX k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_twoTermIso (Iso.refl _) (Iso.refl _) (fun w ↦ by
    obtain ⟨c, rfl⟩ := (existsUnique_smul_alphaHom k w).exists
    exact ⟨c • 𝟙 (P2 k), 0, by simp⟩) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(X, \Sigma Y) = 0$. -/
theorem hom_complexX_complexY_shift_one_eq_zero (f : complexX k ⟶ (complexY k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_hom_eq_zero (Iso.refl _) (Iso.refl _)
    (hom_projMod_eq_zero_of_lt (by decide)) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(X, \Sigma Z) = 0$. -/
theorem hom_complexX_complexZ_shift_one_eq_zero (f : complexX k ⟶ (complexZ k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_hom_eq_zero (Iso.refl _) (complexZIsoTwoTerm k)
    (hom_projMod_eq_zero_of_lt (by decide)) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(X, \Sigma W) = 0$. -/
theorem hom_complexX_complexW_shift_one_eq_zero (f : complexX k ⟶ (complexW k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_hom_eq_zero (Iso.refl _) (complexWIsoTwoTerm k)
    (fun w ↦ (isZero_zero _).eq_of_tgt w 0) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(Y, \Sigma X) = 0$ ($\mathrm{Hom}_\Lambda(P_4, P_1) =
0$). -/
theorem hom_complexY_complexX_shift_one_eq_zero (f : complexY k ⟶ (complexX k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_hom_eq_zero (Iso.refl _) (Iso.refl _) hom_P4_P1_eq_zero f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(Y, \Sigma Y) = 0$ (`k\gamma / k\gamma = 0`). -/
theorem hom_complexY_complexY_shift_one_eq_zero (f : complexY k ⟶ (complexY k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_twoTermIso (Iso.refl _) (Iso.refl _) (fun w ↦ by
    obtain ⟨c, rfl⟩ := (existsUnique_smul_gammaHom k w).exists
    exact ⟨c • 𝟙 (P4 k), 0, by simp⟩) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(Y, \Sigma Z) = 0$ (`k\gamma / k\gamma = 0`). -/
theorem hom_complexY_complexZ_shift_one_eq_zero (f : complexY k ⟶ (complexZ k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_twoTermIso (Iso.refl _) (complexZIsoTwoTerm k) (fun w ↦ by
    obtain ⟨c, rfl⟩ := (existsUnique_smul_gammaHom k w).exists
    exact ⟨0, c • 𝟙 (P3 k), by simp⟩) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(Y, \Sigma W) = 0$. -/
theorem hom_complexY_complexW_shift_one_eq_zero (f : complexY k ⟶ (complexW k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_hom_eq_zero (Iso.refl _) (complexWIsoTwoTerm k)
    (fun w ↦ (isZero_zero _).eq_of_tgt w 0) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(Z, \Sigma X) = 0$. -/
theorem hom_complexZ_complexX_shift_one_eq_zero (f : complexZ k ⟶ (complexX k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_hom_eq_zero (complexZIsoTwoTerm k) (Iso.refl _)
    (fun w ↦ (isZero_zero _).eq_of_src w 0) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(Z, \Sigma Y) = 0$. -/
theorem hom_complexZ_complexY_shift_one_eq_zero (f : complexZ k ⟶ (complexY k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_hom_eq_zero (complexZIsoTwoTerm k) (Iso.refl _)
    (fun w ↦ (isZero_zero _).eq_of_src w 0) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(Z, \Sigma Z) = 0$. -/
theorem hom_complexZ_complexZ_shift_one_eq_zero (f : complexZ k ⟶ (complexZ k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_hom_eq_zero (complexZIsoTwoTerm k) (complexZIsoTwoTerm k)
    (fun w ↦ (isZero_zero _).eq_of_src w 0) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(Z, \Sigma W) = 0$. -/
theorem hom_complexZ_complexW_shift_one_eq_zero (f : complexZ k ⟶ (complexW k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_hom_eq_zero (complexZIsoTwoTerm k) (complexWIsoTwoTerm k)
    (fun w ↦ (isZero_zero _).eq_of_src w 0) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(W, \Sigma X) = 0$ (`k\alpha / k\alpha = 0`). -/
theorem hom_complexW_complexX_shift_one_eq_zero (f : complexW k ⟶ (complexX k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_twoTermIso (complexWIsoTwoTerm k) (Iso.refl _) (fun w ↦ by
    obtain ⟨c, rfl⟩ := (existsUnique_smul_alphaHom k w).exists
    exact ⟨c • 𝟙 (P2 k), 0, by simp⟩) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(W, \Sigma Y) = 0$. -/
theorem hom_complexW_complexY_shift_one_eq_zero (f : complexW k ⟶ (complexY k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_hom_eq_zero (complexWIsoTwoTerm k) (Iso.refl _)
    (hom_projMod_eq_zero_of_lt (by decide)) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(W, \Sigma Z) = 0$. -/
theorem hom_complexW_complexZ_shift_one_eq_zero (f : complexW k ⟶ (complexZ k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_hom_eq_zero (complexWIsoTwoTerm k) (complexZIsoTwoTerm k)
    (hom_projMod_eq_zero_of_lt (by decide)) f

/-- Degree-$1$ shift vanishing $\mathrm{Hom}(W, \Sigma W) = 0$. -/
theorem hom_complexW_complexW_shift_one_eq_zero (f : complexW k ⟶ (complexW k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_shift_one_eq_zero_of_hom_eq_zero (complexWIsoTwoTerm k) (complexWIsoTwoTerm k)
    (fun w ↦ (isZero_zero _).eq_of_tgt w 0) f

private lemma hom_biprod_shift_eq_zero_aux {A₁ A₂ B₁ B₂ : KbProj k} {n : ℤ}
    (h11 : ∀ g : A₁ ⟶ B₁⟦n⟧, g = 0) (h12 : ∀ g : A₁ ⟶ B₂⟦n⟧, g = 0)
    (h21 : ∀ g : A₂ ⟶ B₁⟦n⟧, g = 0) (h22 : ∀ g : A₂ ⟶ B₂⟦n⟧, g = 0)
    (f : A₁ ⊞ A₂ ⟶ (B₁ ⊞ B₂)⟦n⟧) : f = 0 := by
  have htot : (biprod.fst : B₁ ⊞ B₂ ⟶ B₁)⟦n⟧' ≫ (biprod.inl : B₁ ⟶ B₁ ⊞ B₂)⟦n⟧' +
      (biprod.snd : B₁ ⊞ B₂ ⟶ B₂)⟦n⟧' ≫ (biprod.inr : B₂ ⟶ B₁ ⊞ B₂)⟦n⟧' =
      𝟙 ((B₁ ⊞ B₂)⟦n⟧) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_add, biprod.total, CategoryTheory.Functor.map_id]
  apply biprod.hom_ext'
  · have c1 : (biprod.inl ≫ f) ≫ (biprod.fst : B₁ ⊞ B₂ ⟶ B₁)⟦n⟧' = 0 := by
      rw [Category.assoc]; exact h11 _
    have c2 : (biprod.inl ≫ f) ≫ (biprod.snd : B₁ ⊞ B₂ ⟶ B₂)⟦n⟧' = 0 := by
      rw [Category.assoc]; exact h12 _
    rw [comp_zero, ← Category.comp_id (biprod.inl ≫ f), ← htot, Preadditive.comp_add,
      ← Category.assoc, ← Category.assoc, c1, c2, zero_comp, zero_comp, add_zero]
  · have c1 : (biprod.inr ≫ f) ≫ (biprod.fst : B₁ ⊞ B₂ ⟶ B₁)⟦n⟧' = 0 := by
      rw [Category.assoc]; exact h21 _
    have c2 : (biprod.inr ≫ f) ≫ (biprod.snd : B₁ ⊞ B₂ ⟶ B₂)⟦n⟧' = 0 := by
      rw [Category.assoc]; exact h22 _
    rw [comp_zero, ← Category.comp_id (biprod.inr ≫ f), ← htot, Preadditive.comp_add,
      ← Category.assoc, ← Category.assoc, c1, c2, zero_comp, zero_comp, add_zero]

/-- Rigidity $\mathrm{Hom}_{K^b(\mathrm{proj}\,\Lambda)}(M, \Sigma M) = 0$ of `siltingM k`. -/
theorem hom_siltingM_shift_one_eq_zero (f : siltingM k ⟶ (siltingM k)⟦(1 : ℤ)⟧) : f = 0 :=
  hom_biprod_shift_eq_zero_aux
    (hom_biprod_shift_eq_zero_aux hom_complexX_complexX_shift_one_eq_zero
      hom_complexX_complexY_shift_one_eq_zero hom_complexY_complexX_shift_one_eq_zero
      hom_complexY_complexY_shift_one_eq_zero)
    (hom_biprod_shift_eq_zero_aux hom_complexX_complexZ_shift_one_eq_zero
      hom_complexX_complexW_shift_one_eq_zero hom_complexY_complexZ_shift_one_eq_zero
      hom_complexY_complexW_shift_one_eq_zero)
    (hom_biprod_shift_eq_zero_aux hom_complexZ_complexX_shift_one_eq_zero
      hom_complexZ_complexY_shift_one_eq_zero hom_complexW_complexX_shift_one_eq_zero
      hom_complexW_complexY_shift_one_eq_zero)
    (hom_biprod_shift_eq_zero_aux hom_complexZ_complexZ_shift_one_eq_zero
      hom_complexZ_complexW_shift_one_eq_zero hom_complexW_complexZ_shift_one_eq_zero
      hom_complexW_complexW_shift_one_eq_zero) f

private noncomputable def siltingMIsoTwoTerm :
    siltingM k ≅ TauCeti.HomotopyCategory.Bounded.twoTerm
      (biprod.map (biprod.map (alphaHom k) (gammaHom k))
        (biprod.map (0 : (0 : ProjCat k) ⟶ P3 k) (0 : P2 k ⟶ (0 : ProjCat k)))) :=
  biprod.mapIso (twoTermBiprodIso (alphaHom k) (gammaHom k))
    (biprod.mapIso (complexZIsoTwoTerm k) (complexWIsoTwoTerm k) ≪≫
      twoTermBiprodIso (0 : (0 : ProjCat k) ⟶ P3 k) (0 : P2 k ⟶ (0 : ProjCat k))) ≪≫
    twoTermBiprodIso _ _

/-- Higher positive-shift vanishing $\mathrm{Hom}_{K^b(\mathrm{proj}\,\Lambda)}(M, \Sigma^n M) = 0$
for all $n \ge 2$. -/
theorem hom_siltingM_shift_eq_zero_of_ge_two {n : ℤ} (hn : 2 ≤ n)
    (f : siltingM k ⟶ (siltingM k)⟦n⟧) : f = 0 := by
  let e := siltingMIsoTwoTerm (k := k)
  have hmid : e.inv ≫ f ≫ e.hom⟦n⟧' = 0 :=
    TauCeti.HomotopyCategory.Bounded.hom_twoTerm_shift_eq_zero_of_ge_two hn _
  calc f = (e.hom ≫ e.inv) ≫ f ≫ (e.hom ≫ e.inv)⟦n⟧' := by simp
    _ = e.hom ≫ (e.inv ≫ f ≫ e.hom⟦n⟧') ≫ e.inv⟦n⟧' := by
      rw [Functor.map_comp]; simp only [Category.assoc]
    _ = 0 := by rw [hmid, zero_comp, comp_zero]

end SiltingProof

section SiltingAndRemark
variable (k : Type u) [Field k]

/-- `siltingM k` is a presilting object in `KbProj k`. -/
theorem isPresilting_siltingM : IsPresilting (siltingM k) := fun n hn f ↦ by
  by_cases hn1 : n = 1
  · subst hn1; exact hom_siltingM_shift_one_eq_zero f
  · exact hom_siltingM_shift_eq_zero_of_ge_two (by omega) f

/-- `{siltingM k}` is a classical triangulated generator of `KbProj k`
($\mathrm{thick}(M) = K^b(\mathrm{proj}\,\Lambda)$). -/
theorem generates_siltingM :
    (ObjectProperty.singleton (siltingM k)).IsClassicalTriangulatedGenerator := by
  let S₀ := TauCeti.HomotopyCategory.Bounded.singleFunctor (ProjCat k) 0
  let Env := (ObjectProperty.singleton (siltingM k)).triangEnvelope
  have : (ObjectProperty.singleton (siltingM k)).Nonempty :=
    ⟨siltingM k, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have hM : Env (siltingM k) :=
    (ObjectProperty.singleton _).le_triangEnvelope _ ((ObjectProperty.singleton_iff _ _).mpr rfl)
  have hXY : Env (complexX k ⊞ complexY k) :=
    Env.prop_of_retract (BinaryBiproduct.bicone _ _).retract_left hM
  have hZW : Env (complexZ k ⊞ complexW k) :=
    Env.prop_of_retract (BinaryBiproduct.bicone _ _).retract_right hM
  have hX : Env (complexX k) := Env.prop_of_retract (BinaryBiproduct.bicone _ _).retract_left hXY
  have hY : Env (complexY k) := Env.prop_of_retract (BinaryBiproduct.bicone _ _).retract_right hXY
  have hP3 : Env (S₀.obj (P3 k)) :=
    Env.prop_of_retract (BinaryBiproduct.bicone _ _).retract_left hZW
  have hW : Env (complexW k) := Env.prop_of_retract (BinaryBiproduct.bicone _ _).retract_right hZW
  have hP2 : Env (S₀.obj (P2 k)) := Env.prop_of_iso
    ((shiftFunctorCompIsoId (KbProj k) (1 : ℤ) (-1 : ℤ) (add_neg_cancel 1)).app (S₀.obj (P2 k)))
    (Env.le_shift (-1 : ℤ) (complexW k) hW)
  obtain ⟨_, _, hTriX⟩ :=
    TauCeti.HomotopyCategory.Bounded.twoTermDistinguishedTriangle (alphaHom k)
  have hP1 : Env (S₀.obj (P1 k)) := Env.ext_of_isTriangulatedClosed₂ _ hTriX hP2 hX
  obtain ⟨_, _, hTriY⟩ :=
    TauCeti.HomotopyCategory.Bounded.twoTermDistinguishedTriangle (gammaHom k)
  have hP4 : Env (S₀.obj (P4 k)) := Env.ext_of_isTriangulatedClosed₁ _ hTriY hP3 hY
  let _ : PreservesBinaryBiproducts S₀ := preservesBinaryBiproducts_of_preservesBiproducts S₀
  have h12 : Env (S₀.obj (P1 k) ⊞ S₀.obj (P2 k)) :=
    Env.prop_of_iso (biprod.isoProd _ _).symm (Env.prop_prod _ _ hP1 hP2)
  have h34 : Env (S₀.obj (P3 k) ⊞ S₀.obj (P4 k)) :=
    Env.prop_of_iso (biprod.isoProd _ _).symm (Env.prop_prod _ _ hP3 hP4)
  have h1234 : Env ((S₀.obj (P1 k) ⊞ S₀.obj (P2 k)) ⊞ (S₀.obj (P3 k) ⊞ S₀.obj (P4 k))) :=
    Env.prop_of_iso (biprod.isoProd _ _).symm (Env.prop_prod _ _ h12 h34)
  have hReg : Env (TauCeti.boundedProjectiveRegularGenerator (CounterexampleAlg k)ᵐᵒᵖ) := by
    rw [TauCeti.boundedProjectiveRegularGenerator_def]
    exact Env.prop_of_iso
      (S₀.mapIso (regularIsoBiprod k) ≪≫ S₀.mapBiprod _ _ ≪≫
        biprod.mapIso (S₀.mapBiprod _ _) (S₀.mapBiprod _ _)).symm h1234
  have hGenReg :=
    (TauCeti.isTilting_boundedProjectiveRegularGenerator (CounterexampleAlg k)ᵐᵒᵖ).generates
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hGenReg ⊢
  refine top_unique ?_
  rw [← hGenReg, ObjectProperty.triangEnvelope_le_iff]
  intro U hU
  rw [ObjectProperty.singleton_iff] at hU
  subst hU
  exact hReg

/-- `siltingM k` is a silting object in $K^b(\mathrm{proj}\,\Lambda)$ (`KbProj k`). -/
theorem isSilting_siltingM : IsSilting (siltingM k) :=
  ⟨isPresilting_siltingM k, generates_siltingM k⟩

/-- Explicit degree-$(-1)$ morphism $\beta : Z = P_3 \to P_2 = \Sigma^{-1} W$ in `KbProj k`. -/
@[expose] noncomputable def betaNegExtZToW : complexZ k ⟶ (complexW k)⟦(-1 : ℤ)⟧ :=
  (TauCeti.HomotopyCategory.Bounded.singleFunctor (ProjCat k) 0).map (betaHom k) ≫
    ((shiftFunctorCompIsoId (KbProj k) (1 : ℤ) (-1 : ℤ) (add_neg_cancel 1)).inv.app
      ((TauCeti.HomotopyCategory.Bounded.singleFunctor (ProjCat k) 0).obj (P2 k)))

lemma betaNegExtZToW_def : betaNegExtZToW k =
    (TauCeti.HomotopyCategory.Bounded.singleFunctor (ProjCat k) 0).map (betaHom k) ≫
      ((shiftFunctorCompIsoId (KbProj k) (1 : ℤ) (-1 : ℤ) (add_neg_cancel 1)).inv.app
        ((TauCeti.HomotopyCategory.Bounded.singleFunctor (ProjCat k) 0).obj (P2 k))) := rfl

/-- The morphism `betaNegExtZToW k : complexZ k ⟶ (complexW k)⟦-1⟧` induced by $\beta$ is
nonzero. -/
theorem betaNegExtZToW_ne_zero : betaNegExtZToW k ≠ 0 := by
  intro h0
  let S₀ := TauCeti.HomotopyCategory.Bounded.singleFunctor (ProjCat k) 0
  let e := (shiftFunctorCompIsoId (KbProj k) (1 : ℤ) (-1 : ℤ) (add_neg_cancel 1)).app
    (S₀.obj (P2 k))
  have hmap : S₀.map (betaHom k) = 0 := by
    have h1 : betaNegExtZToW k ≫ e.hom = 0 := (congrArg (· ≫ e.hom) h0).trans zero_comp
    rw [betaNegExtZToW_def] at h1
    change (S₀.map (betaHom k) ≫ e.inv) ≫ e.hom = 0 at h1
    rw [Category.assoc, e.inv_hom_id] at h1
    change S₀.map (betaHom k) ≫ 𝟙 (S₀.obj (P2 k)) = 0 at h1
    rwa [Category.comp_id] at h1
  exact betaHom_ne_zero k (S₀.map_injective (hmap.trans (S₀.map_zero _ _).symm))

/-- The negative self-extension space $\mathrm{Hom}_{K^b(\mathrm{proj}\,\Lambda)}(M, \Sigma^{-1} M)$
is nontrivial. -/
instance instNontrivialHomSiltingMShiftNegOne :
    Nontrivial (siltingM k ⟶ (siltingM k)⟦(-1 : ℤ)⟧) := by
  let pZ : siltingM k ⟶ complexZ k :=
    (biprod.snd : (complexX k ⊞ complexY k) ⊞ (complexZ k ⊞ complexW k) ⟶ _) ≫ biprod.fst
  let iW : complexW k ⟶ siltingM k :=
    (biprod.inr : complexW k ⟶ complexZ k ⊞ complexW k) ≫
      (biprod.inr : complexZ k ⊞ complexW k ⟶
        (complexX k ⊞ complexY k) ⊞ (complexZ k ⊞ complexW k))
  let jZ : complexZ k ⟶ siltingM k :=
    (biprod.inl : complexZ k ⟶ complexZ k ⊞ complexW k) ≫
      (biprod.inr : complexZ k ⊞ complexW k ⟶
        (complexX k ⊞ complexY k) ⊞ (complexZ k ⊞ complexW k))
  let qW : siltingM k ⟶ complexW k :=
    (biprod.snd : (complexX k ⊞ complexY k) ⊞ (complexZ k ⊞ complexW k) ⟶ _) ≫ biprod.snd
  let ψ : siltingM k ⟶ (siltingM k)⟦(-1 : ℤ)⟧ := pZ ≫ betaNegExtZToW k ≫ iW⟦(-1 : ℤ)⟧'
  refine ⟨⟨ψ, 0, fun hψ ↦ betaNegExtZToW_ne_zero k ?_⟩⟩
  have h1 : jZ ≫ ψ ≫ qW⟦(-1 : ℤ)⟧' = 0 := by
    rw [hψ]
    simp only [zero_comp, comp_zero]
  have hpZ : jZ ≫ pZ = 𝟙 (complexZ k) := by
    change ((biprod.inl : complexZ k ⟶ complexZ k ⊞ complexW k) ≫ biprod.inr) ≫
      (biprod.snd ≫ biprod.fst) = 𝟙 (complexZ k)
    simp only [Category.assoc, biprod.inr_snd_assoc, biprod.inl_fst]
  have hiW : iW⟦(-1 : ℤ)⟧' ≫ qW⟦(-1 : ℤ)⟧' = 𝟙 ((complexW k)⟦(-1 : ℤ)⟧) := by
    rw [← (shiftFunctor (KbProj k) (-1 : ℤ)).map_comp]
    have h2 : iW ≫ qW = 𝟙 (complexW k) := by
      change ((biprod.inr : complexW k ⟶ complexZ k ⊞ complexW k) ≫ biprod.inr) ≫
        (biprod.snd ≫ biprod.snd) = 𝟙 (complexW k)
      simp only [Category.assoc, biprod.inr_snd_assoc, biprod.inr_snd]
    rw [h2, CategoryTheory.Functor.map_id]
  dsimp only [ψ] at h1
  simp only [Category.assoc] at h1
  rw [← Category.assoc jZ pZ, hpZ, Category.id_comp, hiW, Category.comp_id] at h1
  exact h1

/-- Explicit theorem witness for `Nontrivial (siltingM k ⟶ (siltingM k)⟦-1⟧)`. -/
theorem nontrivial_hom_siltingM_shift_neg_one :
    Nontrivial (siltingM k ⟶ (siltingM k)⟦(-1 : ℤ)⟧) := inferInstance

/-- `siltingM k` is not pretilting in `KbProj k`. -/
theorem not_isPretilting_siltingM : ¬ IsPretilting (siltingM k) := fun hPre ↦ by
  obtain ⟨ψ₁, ψ₂, hne⟩ := exists_pair_ne (siltingM k ⟶ (siltingM k)⟦(-1 : ℤ)⟧)
  exact hne ((hPre (-1) (by omega) ψ₁).trans (hPre (-1) (by omega) ψ₂).symm)

/-- `siltingM k` is silting but not tilting in `KbProj k`. -/
theorem not_isTilting_siltingM : ¬ IsTilting (siltingM k) :=
  fun hTilt ↦ not_isPretilting_siltingM k hTilt.isPretilting

end SiltingAndRemark

end Papers.arxiv_2609_02023
