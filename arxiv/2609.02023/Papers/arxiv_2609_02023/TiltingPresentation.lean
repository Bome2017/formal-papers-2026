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

public import Papers.arxiv_2609_02023.SiltingObjects

import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Tilting Object $T = \Sigma \Lambda$, $M$-Presentation $E \xrightarrow{f} C \to T$, and $H^0(E)$

Over a field $k$ and the bound quiver algebra
$\Lambda = k(1 \xrightarrow{\alpha} 2 \xrightarrow{\beta} 3 \xrightarrow{\gamma} 4) /
(\alpha\beta\gamma)$, this module formalizes in $K^b(\mathrm{proj}\,\Lambda)$:

1. The shifted regular tilting object $T = \Sigma \Lambda$ (`isTilting_tiltingT`), the two-term
   model $E = X \oplus (Z \oplus Z) \cong (P_2 \xrightarrow{d_E} P_1 \oplus (P_3 \oplus P_3))$,
   the degree-$0$ morphism $e : \Lambda \to E$, the cone complex
   $C = (C^{-1} \xrightarrow{d_C} C^0)$, the distinguished cone and $M$-presentation triangles
   $\Lambda \xrightarrow{e} E \xrightarrow{f} C \to T$ (`coneTriangleT`) and
   $E \xrightarrow{f} C \to T \to \Sigma E$ (`presentationTriangleT`), the homotopy-category
   decomposition $C \cong (W \oplus W) \oplus Y$ (`complexCIso`), membership
   $E, C \in \mathrm{add}(M)$ (`additiveClosure_complexE`, `additiveClosure_complexC`), and the
   explicit $3 \times 3$ block matrix of $f$ under $C \cong (W \oplus W) \oplus Y$.
2. The degree-$0$ cohomology isomorphisms $H^0(X) \cong S_1$ (`homologyZeroXIsoSimpleOne`) and
   $H^0(E) \cong S_1 \oplus P_3 \oplus P_3$ (`homologyZeroEIso`), establishing
   $\mathrm{pd}\, H^0(E) = 2$ (`projectiveDimension_homologyZero_cochainEMod`).

## Main declarations

* `Papers.arxiv_2609_02023.regularComplex`, `Papers.arxiv_2609_02023.tiltingT`,
  `Papers.arxiv_2609_02023.isTilting_tiltingT`, `Papers.arxiv_2609_02023.complexE`,
  `Papers.arxiv_2609_02023.dE`, `Papers.arxiv_2609_02023.twoTermE`,
  `Papers.arxiv_2609_02023.complexEIsoTwoTerm`, `Papers.arxiv_2609_02023.eZeroHom`,
  `Papers.arxiv_2609_02023.mapSmallE`, `Papers.arxiv_2609_02023.dC`,
  `Papers.arxiv_2609_02023.complexC`, `Papers.arxiv_2609_02023.coneInclF`,
  `Papers.arxiv_2609_02023.coneProjP`, `Papers.arxiv_2609_02023.coneTriangleT`,
  `Papers.arxiv_2609_02023.presentationTriangleT`, `Papers.arxiv_2609_02023.complexCIso`,
  `Papers.arxiv_2609_02023.additiveClosure_complexE`,
  `Papers.arxiv_2609_02023.additiveClosure_complexC`: tilting object $T = \Sigma \Lambda$,
  explicit cone and $M$-presentation distinguished triangles, isomorphism
  $C \cong (W \oplus W) \oplus Y$, $\mathrm{add}(M)$-membership, and $3 \times 3$ block formulas.
* `Papers.arxiv_2609_02023.cochainXMod`, `Papers.arxiv_2609_02023.cochainEMod`,
  `Papers.arxiv_2609_02023.homologyZeroXIsoSimpleOne`,
  `Papers.arxiv_2609_02023.homologyZeroEIso`,
  `Papers.arxiv_2609_02023.projectiveDimension_homologyZero_cochainEMod`: right-$\Lambda$
  cochain models of $X$ and $E$, $H^0$ isomorphisms, and $\mathrm{pd}\, H^0(E) = 2$.

## Source correspondence

* Section 3.3 (`tilting-silting.tex`, lines 391–489):
  - Tilting object and cone setup (lines 391–455): `regularComplex`, `tiltingT`,
    `isPretilting_tiltingT`, `isTilting_tiltingT`, `complexE`, `dE`, `twoTermE`,
    `complexEIsoTwoTerm`, `eZeroHom`, `mapSmallE`, `dC`, `complexC`, `coneInclF`, `coneProjP`.
  - `\label{eq:cone-triangle}` (line 435) and `\label{eq:dC}` (line 447): `coneTriangleT`, `dC`.
  - `\label{lem:C-addM}` (lines 456–479): `complexCIso`, `additiveClosure_complexX`,
    `additiveClosure_complexY`, `additiveClosure_complexZ`, `additiveClosure_complexW`,
    `additiveClosure_complexE`, `additiveClosure_complexC`, plus $3 \times 3$ block lemmas for
    `coneInclF ≫ (complexCIso k).hom`.
  - `\label{eq:M-presentation-T}` (line 483): `presentationTriangleT`.
* Section 5 (`tilting-silting.tex`, lines 705–725): `cochainXMod`, `cochainEMod`,
  `homologyZeroXIsoSimpleOne`, `homologyZeroEIso`, `projectiveDimension_homologyZero_cochainEMod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_02023

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated ZeroObject

universe u

section TiltingAndPresentation
variable (k : Type u) [Field k]

/-! ### 1. Tilting Object $T = \Sigma \Lambda$, Presentation $E \xrightarrow{f} C \to T$, and
$C \cong W^{\oplus 2} \oplus Y$ -/

/-- Degree-$0$ regular stalk complex $\Lambda[0]$ in `KbProj k`. -/
noncomputable def regularComplex : KbProj k :=
  TauCeti.boundedProjectiveRegularGenerator (CounterexampleAlg k)ᵐᵒᵖ

lemma regularComplex_def :
    regularComplex k = TauCeti.boundedProjectiveRegularGenerator (CounterexampleAlg k)ᵐᵒᵖ := rfl

/-- Shifted regular tilting object $T = \Sigma \Lambda$ in `KbProj k`. -/
noncomputable def tiltingT : KbProj k := (regularComplex k)⟦(1 : ℤ)⟧

lemma tiltingT_def : tiltingT k = (regularComplex k)⟦(1 : ℤ)⟧ := rfl

/-- `tiltingT k` is pretilting in `KbProj k`. -/
theorem isPretilting_tiltingT : IsPretilting (tiltingT k) := fun n hn φ ↦ by
  dsimp only [tiltingT] at φ ⊢
  let U := regularComplex k
  let e : (U⟦(1 : ℤ)⟧)⟦n⟧ ≅ (U⟦n⟧)⟦(1 : ℤ)⟧ :=
    ((shiftFunctorAdd' (KbProj k) 1 n (1 + n) rfl).app U).symm ≪≫
      (shiftFunctorAdd' (KbProj k) n 1 (1 + n) (add_comm n 1)).app U
  obtain ⟨g, hg⟩ := (shiftFunctor (KbProj k) (1 : ℤ)).map_surjective (φ ≫ e.hom)
  have hg0 : g = 0 :=
    TauCeti.isPretilting_boundedProjectiveRegularGenerator (CounterexampleAlg k)ᵐᵒᵖ n hn g
  have hφe : φ ≫ e.hom = 0 := by rw [← hg, hg0, CategoryTheory.Functor.map_zero]
  have h1 := hφe =≫ e.inv
  rwa [Category.assoc, e.hom_inv_id, Category.comp_id, zero_comp] at h1

/-- $T = \Sigma \Lambda$ (`tiltingT k`) is a tilting object in `KbProj k`. -/
theorem isTilting_tiltingT : IsTilting (tiltingT k) := by
  refine ⟨isPretilting_tiltingT k, ?_⟩
  let Env := (ObjectProperty.singleton (tiltingT k)).triangEnvelope
  have : (ObjectProperty.singleton (tiltingT k)).Nonempty :=
    ⟨tiltingT k, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have hT : Env (tiltingT k) :=
    (ObjectProperty.singleton _).le_triangEnvelope _ ((ObjectProperty.singleton_iff _ _).mpr rfl)
  have hReg : Env (regularComplex k) := Env.prop_of_iso
    ((shiftFunctorCompIsoId (KbProj k) (1 : ℤ) (-1 : ℤ) (add_neg_cancel 1)).app (regularComplex k))
    (Env.le_shift (-1 : ℤ) (tiltingT k) hT)
  have hGenReg :=
    (TauCeti.isTilting_boundedProjectiveRegularGenerator (CounterexampleAlg k)ᵐᵒᵖ).generates
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hGenReg ⊢
  refine top_unique ?_
  rw [← hGenReg, ObjectProperty.triangEnvelope_le_iff]
  intro U hU
  rw [ObjectProperty.singleton_iff] at hU
  subst hU
  exact hReg

/-- Complex $E = X \oplus (Z \oplus Z)$ in `KbProj k`. -/
noncomputable abbrev complexE : KbProj k := complexX k ⊞ (complexZ k ⊞ complexZ k)

lemma complexE_def : complexE k = (complexX k ⊞ (complexZ k ⊞ complexZ k)) := rfl

/-- Differential $d_E = (\alpha, 0, 0)^T : P_2 \to P_1 \oplus (P_3 \oplus P_3)$ of the two-term
model of $E$. -/
noncomputable def dE : P2 k ⟶ P1 k ⊞ (P3 k ⊞ P3 k) := biprod.lift (alphaHom k) 0

lemma dE_def : dE k = biprod.lift (alphaHom k) 0 := rfl

@[simp, grind =] theorem dE_comp_fst : dE k ≫ biprod.fst = alphaHom k := by simp [dE_def]
@[simp, grind =] theorem dE_comp_snd : dE k ≫ biprod.snd = 0 := by simp [dE_def]
@[simp, grind =] theorem dE_comp_snd_assoc {Q : ProjCat k} (g : P3 k ⊞ P3 k ⟶ Q) :
    dE k ≫ biprod.snd ≫ g = 0 := by rw [← Category.assoc, dE_comp_snd, zero_comp]

/-- Explicit two-term model $\mathrm{twoTerm}(d_E)$ of $E$ in `KbProj k`. -/
noncomputable abbrev twoTermE : KbProj k := TauCeti.HomotopyCategory.Bounded.twoTerm (dE k)

lemma twoTermE_def : twoTermE k = TauCeti.HomotopyCategory.Bounded.twoTerm (dE k) := rfl

section TwoTermPresentations
open TauCeti.HomotopyCategory.Bounded (twoTerm twoTermHom)

lemma alphaHom_comp_inl_eq_dE :
    alphaHom k ≫ (biprod.inl : P1 k ⟶ P1 k ⊞ (P3 k ⊞ P3 k)) = 𝟙 (P2 k) ≫ dE k := by
  apply biprod.hom_ext <;> simp

/-- Raw biproduct isomorphism identifying $X \oplus (Z \oplus Z)$ with $\mathrm{twoTerm}(d_E)$. -/
noncomputable def complexETwoTermRawIso :
    twoTerm (alphaHom k) ⊞
      (twoTerm (0 : (0 : ProjCat k) ⟶ P3 k) ⊞ twoTerm (0 : (0 : ProjCat k) ⟶ P3 k)) ≅
      twoTerm (dE k) where
  hom := biprod.desc
    (twoTermHom (alphaHom k) (dE k) (𝟙 (P2 k)) biprod.inl (alphaHom_comp_inl_eq_dE k))
    (biprod.desc
      (twoTermHom (0 : (0 : ProjCat k) ⟶ P3 k) (dE k) 0 (biprod.inl ≫ biprod.inr) (by simp))
      (twoTermHom (0 : (0 : ProjCat k) ⟶ P3 k) (dE k) 0 (biprod.inr ≫ biprod.inr) (by simp)))
  inv := biprod.lift
    (twoTermHom (dE k) (alphaHom k) (𝟙 (P2 k)) biprod.fst (by simp))
    (biprod.lift
      (twoTermHom (dE k) (0 : (0 : ProjCat k) ⟶ P3 k) 0 (biprod.snd ≫ biprod.fst) (by simp))
      (twoTermHom (dE k) (0 : (0 : ProjCat k) ⟶ P3 k) 0 (biprod.snd ≫ biprod.snd) (by simp)))
  hom_inv_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp
      · apply biprod.hom_ext <;>
        · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
    · apply biprod.hom_ext'
      · apply biprod.hom_ext
        · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
        · apply biprod.hom_ext
          · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
            simpa using TauCeti.HomotopyCategory.Bounded.twoTermHom_id (0 : (0 : ProjCat k) ⟶ P3 k)
          · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
      · apply biprod.hom_ext
        · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
        · apply biprod.hom_ext
          · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
          · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
            simpa using TauCeti.HomotopyCategory.Bounded.twoTermHom_id (0 : (0 : ProjCat k) ⟶ P3 k)
  inv_hom_id := by
    simp only [biprod.lift_desc, TauCeti.HomotopyCategory.Bounded.twoTermHom_comp,
      TauCeti.HomotopyCategory.Bounded.twoTermHom_add]
    have h0 : biprod.fst ≫ (biprod.inl : P1 k ⟶ P1 k ⊞ (P3 k ⊞ P3 k)) +
        ((biprod.snd ≫ biprod.fst) ≫ (biprod.inl ≫ biprod.inr) +
          (biprod.snd ≫ biprod.snd) ≫ (biprod.inr ≫ biprod.inr)) =
        𝟙 (P1 k ⊞ (P3 k ⊞ P3 k)) := by
      apply biprod.hom_ext'
      · apply biprod.hom_ext
        · simp
        · apply biprod.hom_ext <;> simp
      · apply biprod.hom_ext' <;>
        · apply biprod.hom_ext
          · simp
          · apply biprod.hom_ext <;> simp
    have h1 : 𝟙 (P2 k) ≫ 𝟙 (P2 k) +
        ((0 : P2 k ⟶ (0 : ProjCat k)) ≫ 0 + (0 : P2 k ⟶ (0 : ProjCat k)) ≫ 0) = 𝟙 (P2 k) := by
      simp
    refine (?_ : twoTermHom (dE k) (dE k) _ _ _ = twoTermHom (dE k) (dE k) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp])).trans
      (TauCeti.HomotopyCategory.Bounded.twoTermHom_id (dE k))
    congr 1

/-- Explicit isomorphism $E = X \oplus (Z \oplus Z) \cong \mathrm{twoTerm}(d_E)$ in `KbProj k`. -/
noncomputable def complexEIsoTwoTerm : complexE k ≅ twoTermE k :=
  biprod.mapIso (eqToIso (complexX_def k))
    (biprod.mapIso (complexZIsoTwoTerm k) (complexZIsoTwoTerm k)) ≪≫ complexETwoTermRawIso k

@[simp, grind =] theorem inl_complexEIsoTwoTerm_hom :
    biprod.inl ≫ (complexEIsoTwoTerm k).hom =
      twoTermHom (alphaHom k) (dE k) (𝟙 (P2 k)) biprod.inl (alphaHom_comp_inl_eq_dE k) := by
  simp only [complexEIsoTwoTerm, Iso.trans_hom, biprod.mapIso_hom, biprod.inl_map_assoc,
    eqToIso.hom, complexETwoTermRawIso, biprod.inl_desc]
  exact Category.id_comp _

@[simp, grind =] theorem inl_inr_complexEIsoTwoTerm_hom :
    biprod.inl ≫ biprod.inr ≫ (complexEIsoTwoTerm k).hom =
      (complexZIsoTwoTerm k).hom ≫
        twoTermHom (0 : (0 : ProjCat k) ⟶ P3 k) (dE k) 0 (biprod.inl ≫ biprod.inr) (by simp) := by
  simp [complexEIsoTwoTerm, complexETwoTermRawIso]

@[simp, grind =] theorem inr_inr_complexEIsoTwoTerm_hom :
    biprod.inr ≫ biprod.inr ≫ (complexEIsoTwoTerm k).hom =
      (complexZIsoTwoTerm k).hom ≫
        twoTermHom (0 : (0 : ProjCat k) ⟶ P3 k) (dE k) 0 (biprod.inr ≫ biprod.inr) (by simp) := by
  simp [complexEIsoTwoTerm, complexETwoTermRawIso]

/-- Degree-$0$ morphism $e^0 : (P_1 \oplus P_2) \oplus (P_3 \oplus P_4) \to
P_1 \oplus (P_3 \oplus P_3)$ with matrix $(1_{P_1}, 0, 0, 0;\; 0, 0, 1_{P_3}, 0;\; 0, 0, 0,
\gamma)$. -/
noncomputable def eZeroHom :
    (P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k) ⟶ P1 k ⊞ (P3 k ⊞ P3 k) :=
  biprod.desc (biprod.desc biprod.inl 0)
    (biprod.desc (biprod.inl ≫ biprod.inr) (gammaHom k ≫ biprod.inr ≫ biprod.inr))

lemma eZeroHom_def : eZeroHom k = biprod.desc (biprod.desc biprod.inl 0)
    (biprod.desc (biprod.inl ≫ biprod.inr) (gammaHom k ≫ biprod.inr ≫ biprod.inr)) := rfl

@[simp, grind =] theorem inl_inl_eZeroHom :
    biprod.inl ≫ biprod.inl ≫ eZeroHom k = biprod.inl := by simp [eZeroHom_def]
@[simp, grind =] theorem inr_inl_eZeroHom :
    biprod.inr ≫ biprod.inl ≫ eZeroHom k = 0 := by simp [eZeroHom_def]
@[simp, grind =] theorem inl_inr_eZeroHom :
    biprod.inl ≫ biprod.inr ≫ eZeroHom k = biprod.inl ≫ biprod.inr := by simp [eZeroHom_def]
@[simp, grind =] theorem inr_inr_eZeroHom :
    biprod.inr ≫ biprod.inr ≫ eZeroHom k = gammaHom k ≫ biprod.inr ≫ biprod.inr := by
  simp [eZeroHom_def]

/-- Degree-$0$ morphism $e : \Lambda \to E$ (`regularComplex k ⟶ complexE k`) in `KbProj k`. -/
noncomputable def mapSmallE : regularComplex k ⟶ complexE k :=
  (TauCeti.HomotopyCategory.Bounded.singleFunctor (ProjCat k) 0).map (regularIsoBiprod k).hom ≫
    (boundedSingleZeroIsoTwoTermZero ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k))).hom ≫
    twoTermHom (0 : (0 : ProjCat k) ⟶ (P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) (dE k) 0 (eZeroHom k)
      (by simp) ≫
    (complexEIsoTwoTerm k).inv

lemma mapSmallE_def : mapSmallE k =
    (TauCeti.HomotopyCategory.Bounded.singleFunctor (ProjCat k) 0).map (regularIsoBiprod k).hom ≫
      (boundedSingleZeroIsoTwoTermZero ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k))).hom ≫
      twoTermHom (0 : (0 : ProjCat k) ⟶ (P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) (dE k) 0 (eZeroHom k)
        (by simp) ≫
      (complexEIsoTwoTerm k).inv := rfl

/-- Cone differential $d_C = (d_E, e^0) :
P_2 \oplus ((P_1 \oplus P_2) \oplus (P_3 \oplus P_4)) \to P_1 \oplus (P_3 \oplus P_3)$. -/
noncomputable def dC :
    P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) ⟶ P1 k ⊞ (P3 k ⊞ P3 k) :=
  biprod.desc (dE k) (eZeroHom k)

lemma dC_def : dC k = biprod.desc (dE k) (eZeroHom k) := rfl

@[simp, grind =] theorem inl_dC : biprod.inl ≫ dC k = dE k := by simp [dC_def]
@[simp, grind =] theorem inl_dC_assoc {Q : ProjCat k} (g : P1 k ⊞ (P3 k ⊞ P3 k) ⟶ Q) :
    biprod.inl ≫ dC k ≫ g = dE k ≫ g := by rw [← Category.assoc, inl_dC]
@[simp, grind =] theorem inr_dC : biprod.inr ≫ dC k = eZeroHom k := by simp [dC_def]
@[simp, grind =] theorem inr_dC_assoc {Q : ProjCat k} (g : P1 k ⊞ (P3 k ⊞ P3 k) ⟶ Q) :
    biprod.inr ≫ dC k ≫ g = eZeroHom k ≫ g := by rw [← Category.assoc, inr_dC]

/-- Explicit two-term cone complex $C = \mathrm{twoTerm}(d_C)$ in `KbProj k`. -/
noncomputable abbrev complexC : KbProj k := twoTerm (dC k)

lemma complexC_def : complexC k = twoTerm (dC k) := rfl

/-- Canonical cone inclusion $f : E \to C$ in `KbProj k`. -/
noncomputable def coneInclF : complexE k ⟶ complexC k :=
  (complexEIsoTwoTerm k).hom ≫ twoTermHom (dE k) (dC k) biprod.inl (𝟙 _) (by simp)

lemma coneInclF_def : coneInclF k =
    (complexEIsoTwoTerm k).hom ≫ twoTermHom (dE k) (dC k) biprod.inl (𝟙 _) (by simp) := rfl

lemma exists_coneProjP :
    ∃ p : complexC k ⟶ tiltingT k,
      Triangle.mk (mapSmallE k) (coneInclF k) p ∈ distTriang (KbProj k) := by
  let S₀ := TauCeti.HomotopyCategory.Bounded.singleFunctor (ProjCat k) 0
  obtain ⟨p₀, hTri₀⟩ := singleToTwoTermDistinguishedTriangle (dE k) (eZeroHom k)
  let e₁ : regularComplex k ≅ S₀.obj ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) :=
    S₀.mapIso (regularIsoBiprod k)
  let e₂ : complexE k ≅ twoTerm (dE k) := complexEIsoTwoTerm k
  let e₃ : complexC k ≅ twoTerm (biprod.desc (dE k) (eZeroHom k)) := Iso.refl _
  refine ⟨p₀ ≫ e₁.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ hTri₀ _ (Triangle.isoMk _ _ e₁ e₂ e₃ ?_ ?_ ?_)⟩
  · dsimp only [Triangle.mk, e₁, e₂, mapSmallE]
    have hinv : (twoTermHom (0 : (0 : ProjCat k) ⟶ (P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) (dE k)
        0 (eZeroHom k) (by simp) ≫ (complexEIsoTwoTerm k).inv) ≫ (complexEIsoTwoTerm k).hom =
        twoTermHom (0 : (0 : ProjCat k) ⟶ (P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) (dE k)
          0 (eZeroHom k) (by simp) := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hmain : (S₀.map (regularIsoBiprod k).hom ≫
        (boundedSingleZeroIsoTwoTermZero ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k))).hom ≫
        twoTermHom (0 : (0 : ProjCat k) ⟶ (P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) (dE k) 0 (eZeroHom k)
          (by simp) ≫ (complexEIsoTwoTerm k).inv) ≫ (complexEIsoTwoTerm k).hom =
      S₀.map (regularIsoBiprod k).hom ≫
        (boundedSingleZeroIsoTwoTermZero ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k))).hom ≫
        twoTermHom (0 : (0 : ProjCat k) ⟶ (P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) (dE k) 0 (eZeroHom k)
          (by simp) := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (S₀.map (regularIsoBiprod k).hom ≫ ·)
        (congrArg ((boundedSingleZeroIsoTwoTermZero ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k))).hom ≫ ·)
          hinv)
    exact hmain
  · dsimp only [Triangle.mk, e₂, e₃, coneInclF, dC, Iso.refl_hom]
    exact Category.comp_id _
  · dsimp only [Triangle.mk, e₃, dC, tiltingT, Iso.refl_hom]
    have hshift : e₁.inv⟦(1 : ℤ)⟧' ≫ e₁.hom⟦(1 : ℤ)⟧' = 𝟙 _ := by
      rw [← (shiftFunctor (KbProj k) (1 : ℤ)).map_comp, e₁.inv_hom_id,
        (shiftFunctor (KbProj k) (1 : ℤ)).map_id]
    exact (Category.assoc _ _ _).trans
      ((congrArg (p₀ ≫ ·) hshift).trans ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Connecting projection $C \to T = \Sigma \Lambda$ completing the mapping-cone triangle of $e :
\Lambda \to E$. -/
noncomputable def coneProjP : complexC k ⟶ tiltingT k := (exists_coneProjP k).choose

/-- Cone distinguished triangle $\Lambda \xrightarrow{e} E \xrightarrow{f} C \to \Sigma \Lambda$ in
`KbProj k`. -/
theorem coneTriangleT :
    Triangle.mk (mapSmallE k) (coneInclF k) (coneProjP k) ∈ distTriang (KbProj k) :=
  (exists_coneProjP k).choose_spec

/-- Rotated $M$-presentation distinguished triangle $E \xrightarrow{f} C \to T \to \Sigma E$ of $T =
\Sigma \Lambda$ in `KbProj k`. -/
theorem presentationTriangleT :
    Triangle.mk (coneInclF k) (coneProjP k) (-(mapSmallE k)⟦(1 : ℤ)⟧') ∈ distTriang (KbProj k) :=
  rot_of_distTriang _ (coneTriangleT k)

/-! ### 2. Explicit Decomposition $C \cong (W \oplus W) \oplus Y$, $\mathrm{add}(M)$-Membership,
and $3 \times 3$ Block Formulas -/

/-- Target differential $(0, 0, \gamma) : (P_2 \oplus P_2) \oplus P_3 \to P_3$ of
$(W \oplus W) \oplus Y$. -/
noncomputable abbrev dTargetC : (P2 k ⊞ P2 k) ⊞ P4 k ⟶ P3 k :=
  biprod.desc 0 (gammaHom k)

/-- Splitting of $\mathrm{twoTerm}(d_{\mathrm{target},C})$ into $(W \oplus W) \oplus Y$. -/
noncomputable def targetCTwoTermIso :
    twoTerm (dTargetC k) ≅
      (twoTerm (0 : P2 k ⟶ (0 : ProjCat k)) ⊞ twoTerm (0 : P2 k ⟶ (0 : ProjCat k))) ⊞
        twoTerm (gammaHom k) where
  hom := biprod.lift
    (biprod.lift
      (twoTermHom (dTargetC k) (0 : P2 k ⟶ 0) (biprod.fst ≫ biprod.fst) 0 (by simp))
      (twoTermHom (dTargetC k) (0 : P2 k ⟶ 0) (biprod.fst ≫ biprod.snd) 0 (by simp)))
    (twoTermHom (dTargetC k) (gammaHom k) biprod.snd (𝟙 (P3 k))
      (by apply biprod.hom_ext' <;> simp [dTargetC]))
  inv := biprod.desc
    (biprod.desc
      (twoTermHom (0 : P2 k ⟶ 0) (dTargetC k) (biprod.inl ≫ biprod.inl) 0 (by simp [dTargetC]))
      (twoTermHom (0 : P2 k ⟶ 0) (dTargetC k) (biprod.inr ≫ biprod.inl) 0 (by simp [dTargetC])))
    (twoTermHom (gammaHom k) (dTargetC k) biprod.inr (𝟙 (P3 k)) (by simp [dTargetC]))
  hom_inv_id := by
    simp only [biprod.lift_desc, TauCeti.HomotopyCategory.Bounded.twoTermHom_comp,
      TauCeti.HomotopyCategory.Bounded.twoTermHom_add]
    have h1 : ((biprod.fst ≫ biprod.fst) ≫ (biprod.inl ≫ biprod.inl) +
        (biprod.fst ≫ biprod.snd) ≫ (biprod.inr ≫ biprod.inl)) +
        biprod.snd ≫ biprod.inr = 𝟙 ((P2 k ⊞ P2 k) ⊞ P4 k) := by
      apply biprod.hom_ext'
      · apply biprod.hom_ext' <;>
        · apply biprod.hom_ext
          · apply biprod.hom_ext <;> simp
          · simp
      · apply biprod.hom_ext
        · apply biprod.hom_ext <;> simp
        · simp
    have h0 : ((0 : P3 k ⟶ (0 : ProjCat k)) ≫ 0 +
        (0 : P3 k ⟶ (0 : ProjCat k)) ≫ 0) + 𝟙 (P3 k) ≫ 𝟙 (P3 k) = 𝟙 (P3 k) := by
      simp
    refine (?_ : twoTermHom (dTargetC k) (dTargetC k) _ _ _ =
      twoTermHom (dTargetC k) (dTargetC k) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp])).trans
      (TauCeti.HomotopyCategory.Bounded.twoTermHom_id (dTargetC k))
    congr 1
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext'
      · apply biprod.hom_ext
        · apply biprod.hom_ext
          · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
            simpa using
              TauCeti.HomotopyCategory.Bounded.twoTermHom_id (0 : P2 k ⟶ (0 : ProjCat k))
          · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
        · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
      · apply biprod.hom_ext
        · apply biprod.hom_ext
          · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
          · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
            simpa using
              TauCeti.HomotopyCategory.Bounded.twoTermHom_id (0 : P2 k ⟶ (0 : ProjCat k))
        · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
    · apply biprod.hom_ext
      · apply biprod.hom_ext <;>
        · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
      · simp [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]

/-- Degree-$(-1)$ projection $C^{-1} \to (P_2 \oplus P_2) \oplus P_4$ in the homotopy
equivalence $C \simeq (W \oplus W) \oplus Y$. -/
noncomputable def cProjNegOne :
    P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) ⟶ (P2 k ⊞ P2 k) ⊞ P4 k :=
  biprod.desc (biprod.inl ≫ biprod.inl)
    (biprod.desc (biprod.desc 0 (biprod.inr ≫ biprod.inl)) (biprod.desc 0 biprod.inr))

/-- Degree-$0$ projection $C^0 \to P_3$ in $C \simeq (W \oplus W) \oplus Y$. -/
noncomputable def cProjZero : P1 k ⊞ (P3 k ⊞ P3 k) ⟶ P3 k :=
  biprod.snd ≫ biprod.snd

lemma dC_comp_cProjZero : dC k ≫ cProjZero k = cProjNegOne k ≫ dTargetC k := by
  apply biprod.hom_ext'
  · simp [cProjZero, cProjNegOne, dTargetC]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext' <;>
      simp [cProjZero, cProjNegOne, dTargetC, eZeroHom_def]

/-- Degree-$(-1)$ inclusion $(P_2 \oplus P_2) \oplus P_4 \to C^{-1}$ in the homotopy
equivalence $C \simeq (W \oplus W) \oplus Y$. -/
noncomputable def cInclNegOne :
    (P2 k ⊞ P2 k) ⊞ P4 k ⟶ P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) :=
  biprod.desc
    (biprod.desc (biprod.inl - alphaHom k ≫ biprod.inl ≫ biprod.inl ≫ biprod.inr)
      (biprod.inr ≫ biprod.inl ≫ biprod.inr))
    (biprod.inr ≫ biprod.inr ≫ biprod.inr)

/-- Degree-$0$ inclusion $P_3 \to C^0$ in $C \simeq (W \oplus W) \oplus Y$. -/
noncomputable def cInclZero : P3 k ⟶ P1 k ⊞ (P3 k ⊞ P3 k) :=
  biprod.inr ≫ biprod.inr

lemma dTargetC_comp_cInclZero : dTargetC k ≫ cInclZero k = cInclNegOne k ≫ dC k := by
  apply biprod.hom_ext'
  · apply biprod.hom_ext'
    · apply biprod.hom_ext <;> simp [dTargetC, cInclNegOne, Preadditive.sub_comp]
    · simp [dTargetC, cInclNegOne]
  · simp [dTargetC, cInclZero, cInclNegOne]

private noncomputable def cHomotopy :
    P1 k ⊞ (P3 k ⊞ P3 k) ⟶ P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) :=
  biprod.desc (biprod.inl ≫ biprod.inl ≫ biprod.inr)
    (biprod.desc (biprod.inl ≫ biprod.inr ≫ biprod.inr) 0)

/-- Homotopy equivalence $\mathrm{twoTerm}(d_C) \cong \mathrm{twoTerm}(d_{\mathrm{target},C})$. -/
noncomputable def complexCIsoTargetTwoTerm :
    twoTerm (dC k) ≅ twoTerm (dTargetC k) where
  hom := twoTermHom (dC k) (dTargetC k) (cProjNegOne k) (cProjZero k) (dC_comp_cProjZero k)
  inv := twoTermHom (dTargetC k) (dC k) (cInclNegOne k) (cInclZero k) (dTargetC_comp_cInclZero k)
  hom_inv_id := by
    rw [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp,
      ← TauCeti.HomotopyCategory.Bounded.twoTermHom_id (dC k),
      TauCeti.HomotopyCategory.Bounded.twoTermHom_eq_iff]
    refine ⟨-cHomotopy k, ?_, ?_⟩
    · apply biprod.hom_ext'
      · simp only [cProjNegOne, cInclNegOne, cHomotopy, dE_def, Category.assoc,
          biprod.inl_desc_assoc, biprod.inl_desc, biprod.lift_desc, Preadditive.comp_neg,
          Preadditive.comp_add, inl_dC_assoc, Category.comp_id, zero_comp, add_zero]
        exact sub_eq_neg_add
          (biprod.inl : P2 k ⟶ P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)))
          (alphaHom k ≫ biprod.inl ≫ biprod.inl ≫ biprod.inr)
      · apply biprod.hom_ext' <;> apply biprod.hom_ext' <;>
          simp [cProjNegOne, cInclNegOne, cHomotopy, eZeroHom_def]
    · apply biprod.hom_ext'
      · simp [cProjZero, cInclZero, cHomotopy]
      · apply biprod.hom_ext' <;> simp [cProjZero, cInclZero, cHomotopy]
  inv_hom_id := by
    rw [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
    have h1 : cInclNegOne k ≫ cProjNegOne k = 𝟙 ((P2 k ⊞ P2 k) ⊞ P4 k) := by
      apply biprod.hom_ext'
      · apply biprod.hom_ext' <;>
        · apply biprod.hom_ext
          · apply biprod.hom_ext <;> simp [cInclNegOne, cProjNegOne, Preadditive.sub_comp]
          · simp [cInclNegOne, cProjNegOne, Preadditive.sub_comp]
      · apply biprod.hom_ext
        · apply biprod.hom_ext <;> simp [cInclNegOne, cProjNegOne]
        · simp [cInclNegOne, cProjNegOne]
    have h0 : cInclZero k ≫ cProjZero k = 𝟙 (P3 k) := by simp [cInclZero, cProjZero]
    refine (?_ : twoTermHom (dTargetC k) (dTargetC k) _ _ _ =
      twoTermHom (dTargetC k) (dTargetC k) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp])).trans
      (TauCeti.HomotopyCategory.Bounded.twoTermHom_id (dTargetC k))
    congr 1

/-- Explicit isomorphism $C \cong (W \oplus W) \oplus Y$ in `KbProj k` removing the contractible
summands $(P_1 \xrightarrow{1} P_1)$ and $(P_3 \xrightarrow{1} P_3)$. -/
noncomputable def complexCIso : complexC k ≅ (complexW k ⊞ complexW k) ⊞ complexY k :=
  complexCIsoTargetTwoTerm k ≪≫ targetCTwoTermIso k ≪≫
    biprod.mapIso (biprod.mapIso (complexWIsoTwoTerm k).symm (complexWIsoTwoTerm k).symm)
      (eqToIso (complexY_def k).symm)

/-- `complexX k` belongs to $\mathrm{add}(M)$ (`TauCeti.additiveClosure (siltingM k)`). -/
theorem additiveClosure_complexX : TauCeti.additiveClosure (siltingM k) (complexX k) :=
  (TauCeti.additiveClosure (siltingM k)).prop_of_retract
    ⟨(biprod.inl : complexX k ⟶ complexX k ⊞ complexY k) ≫ biprod.inl,
      (biprod.fst : siltingM k ⟶ complexX k ⊞ complexY k) ≫ biprod.fst,
      by rw [Category.assoc, biprod.inl_fst_assoc, biprod.inl_fst]⟩
    (TauCeti.additiveClosure_self (siltingM k))

/-- `complexY k` belongs to $\mathrm{add}(M)$ (`TauCeti.additiveClosure (siltingM k)`). -/
theorem additiveClosure_complexY : TauCeti.additiveClosure (siltingM k) (complexY k) :=
  (TauCeti.additiveClosure (siltingM k)).prop_of_retract
    ⟨(biprod.inr : complexY k ⟶ complexX k ⊞ complexY k) ≫ biprod.inl,
      (biprod.fst : siltingM k ⟶ complexX k ⊞ complexY k) ≫ biprod.snd,
      by rw [Category.assoc, biprod.inl_fst_assoc, biprod.inr_snd]⟩
    (TauCeti.additiveClosure_self (siltingM k))

/-- `complexZ k` belongs to $\mathrm{add}(M)$ (`TauCeti.additiveClosure (siltingM k)`). -/
theorem additiveClosure_complexZ : TauCeti.additiveClosure (siltingM k) (complexZ k) :=
  (TauCeti.additiveClosure (siltingM k)).prop_of_retract
    ⟨(biprod.inl : complexZ k ⟶ complexZ k ⊞ complexW k) ≫ biprod.inr,
      (biprod.snd : siltingM k ⟶ complexZ k ⊞ complexW k) ≫ biprod.fst,
      by rw [Category.assoc, biprod.inr_snd_assoc, biprod.inl_fst]⟩
    (TauCeti.additiveClosure_self (siltingM k))

/-- `complexW k` belongs to $\mathrm{add}(M)$ (`TauCeti.additiveClosure (siltingM k)`). -/
theorem additiveClosure_complexW : TauCeti.additiveClosure (siltingM k) (complexW k) :=
  (TauCeti.additiveClosure (siltingM k)).prop_of_retract
    ⟨(biprod.inr : complexW k ⟶ complexZ k ⊞ complexW k) ≫ biprod.inr,
      (biprod.snd : siltingM k ⟶ complexZ k ⊞ complexW k) ≫ biprod.snd,
      by rw [Category.assoc, biprod.inr_snd_assoc, biprod.inr_snd]⟩
    (TauCeti.additiveClosure_self (siltingM k))

/-- $E = X \oplus (Z \oplus Z)$ belongs to $\mathrm{add}(M)$. -/
theorem additiveClosure_complexE : TauCeti.additiveClosure (siltingM k) (complexE k) :=
  TauCeti.additiveClosure_biprod (additiveClosure_complexX k)
    (TauCeti.additiveClosure_biprod (additiveClosure_complexZ k) (additiveClosure_complexZ k))

/-- $C \cong (W \oplus W) \oplus Y$ belongs to $\mathrm{add}(M)$. -/
theorem additiveClosure_complexC : TauCeti.additiveClosure (siltingM k) (complexC k) :=
  (TauCeti.additiveClosure (siltingM k)).prop_of_iso (complexCIso k).symm
    (TauCeti.additiveClosure_biprod
      (TauCeti.additiveClosure_biprod (additiveClosure_complexW k) (additiveClosure_complexW k))
      (additiveClosure_complexY k))

private lemma twoTermConeIncl_comp_complexCIsoTargetTwoTerm_hom :
    twoTermHom (dE k) (dC k) biprod.inl (𝟙 _) (by simp) ≫ (complexCIsoTargetTwoTerm k).hom =
    twoTermHom (dE k) (dTargetC k) (biprod.inl ≫ biprod.inl) (biprod.snd ≫ biprod.snd)
      (by simp [dTargetC]) := by
  dsimp only [complexCIsoTargetTwoTerm]
  rw [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp,
    TauCeti.HomotopyCategory.Bounded.twoTermHom_eq_iff]
  refine ⟨0, ?_, ?_⟩
  · dsimp only [cProjNegOne]; simp
  · dsimp only [cProjZero]; simp

/-- Row formula for `coneInclF k ≫ (complexCIso k).hom` on the $X$-summand of $E$: $X$ maps purely
into the first $W$-summand via $(1_{P_2}, 0)$. -/
theorem inl_coneInclF_complexCIso_hom :
    biprod.inl ≫ coneInclF k ≫ (complexCIso k).hom =
      twoTermHom (alphaHom k) (0 : P2 k ⟶ 0) (𝟙 (P2 k)) 0 (by simp) ≫
        (complexWIsoTwoTerm k).inv ≫ biprod.inl ≫ biprod.inl := by
  have hinl := inl_complexEIsoTwoTerm_hom k
  have h12 : (twoTermHom (alphaHom k) (dE k) (𝟙 (P2 k)) biprod.inl (alphaHom_comp_inl_eq_dE k) ≫
      twoTermHom (dE k) (dC k) biprod.inl (𝟙 _) (by simp)) ≫
      (complexCIsoTargetTwoTerm k).hom =
      twoTermHom (alphaHom k) (dTargetC k) (𝟙 (P2 k) ≫ (biprod.inl ≫ biprod.inl))
        ((biprod.inl : P1 k ⟶ P1 k ⊞ (P3 k ⊞ P3 k)) ≫ biprod.snd ≫ biprod.snd)
        (by simp [dTargetC]) := by
    rw [Category.assoc, twoTermConeIncl_comp_complexCIsoTargetTwoTerm_hom,
      TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
  have hstep : biprod.inl ≫ coneInclF k ≫ (complexCIso k).hom =
      ((twoTermHom (alphaHom k) (dE k) (𝟙 (P2 k)) biprod.inl (alphaHom_comp_inl_eq_dE k) ≫
        twoTermHom (dE k) (dC k) biprod.inl (𝟙 _) (by simp)) ≫
        (complexCIsoTargetTwoTerm k).hom) ≫
        (targetCTwoTermIso k).hom ≫
        (biprod.mapIso (biprod.mapIso (complexWIsoTwoTerm k).symm (complexWIsoTwoTerm k).symm)
          (eqToIso (complexY_def k).symm)).hom := by
    dsimp only [coneInclF, complexCIso]
    rw [Category.assoc, ← Category.assoc biprod.inl (complexEIsoTwoTerm k).hom, hinl]
    simp only [Iso.trans_hom, Category.assoc]
    rfl
  rw [hstep, h12]
  dsimp only [targetCTwoTermIso]
  apply biprod.hom_ext
  · apply biprod.hom_ext <;>
    · simp only [Category.assoc, biprod.lift_fst_assoc, biprod.mapIso_hom, biprod.map_fst,
        biprod.map_snd, biprod.lift_snd_assoc]
      rw [← Category.assoc (twoTermHom (alphaHom k) (dTargetC k) _ _ _),
        TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
      simp
  · simp only [Category.assoc, biprod.lift_snd_assoc, biprod.mapIso_hom, biprod.map_snd]
    rw [← Category.assoc (twoTermHom (alphaHom k) (dTargetC k) _ _ _),
      TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
    have hzero : twoTermHom (alphaHom k) (gammaHom k)
        ((𝟙 (P2 k) ≫ (biprod.inl : P2 k ⟶ P2 k ⊞ P2 k) ≫
          (biprod.inl : P2 k ⊞ P2 k ⟶ (P2 k ⊞ P2 k) ⊞ P4 k)) ≫ biprod.snd)
        (((biprod.inl : P1 k ⟶ P1 k ⊞ (P3 k ⊞ P3 k)) ≫ biprod.snd ≫ biprod.snd) ≫ 𝟙 (P3 k))
        (by simp) = 0 := by simp
    rw [hzero, zero_comp]
    simp only [biprod.inl_snd, comp_zero]

/-- Row formula for `coneInclF k ≫ (complexCIso k).hom` on the first $Z$-summand of $E$: it
vanishes identically. -/
theorem inl_inr_coneInclF_complexCIso_hom :
    biprod.inl ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom = 0 := by
  have hinl := inl_inr_complexEIsoTwoTerm_hom k
  have h1 : biprod.inl ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom =
      (biprod.inl ≫ biprod.inr ≫ (complexEIsoTwoTerm k).hom) ≫
        twoTermHom (dE k) (dC k) biprod.inl (𝟙 _) (by simp) ≫ (complexCIso k).hom := by
    dsimp only [coneInclF]
    simp only [Category.assoc]
  rw [h1, hinl]
  dsimp only [complexCIso]
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc (twoTermHom (dE k) (dC k) _ _ _),
    twoTermConeIncl_comp_complexCIsoTargetTwoTerm_hom,
    ← Category.assoc (twoTermHom 0 (dE k) _ _ _),
    TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
  have hz : twoTermHom (0 : (0 : ProjCat k) ⟶ P3 k) (dTargetC k)
      (0 ≫ (biprod.inl ≫ biprod.inl))
      (((biprod.inl : P3 k ⟶ P3 k ⊞ P3 k) ≫ (biprod.inr : P3 k ⊞ P3 k ⟶ P1 k ⊞ (P3 k ⊞ P3 k))) ≫
        (biprod.snd ≫ biprod.snd))
      (by simp [dTargetC]) = 0 := by simp
  rw [hz]
  simp

private noncomputable def twoTermGammaToComplexY :
    TauCeti.HomotopyCategory.Bounded.twoTerm (0 : (0 : ProjCat k) ⟶ P3 k) ⟶ complexY k :=
  twoTermHom (0 : (0 : ProjCat k) ⟶ P3 k) (gammaHom k) 0 (𝟙 (P3 k)) (by simp)

private lemma twoTermGammaToComplexY_comp_inr_fst_fst :
    ((twoTermGammaToComplexY k ≫
      (biprod.inr : complexY k ⟶ (complexW k ⊞ complexW k) ⊞ complexY k)) ≫
      biprod.fst) ≫ biprod.fst = 0 := by
  rw [Category.assoc, Category.assoc, biprod.inr_fst_assoc, zero_comp, comp_zero]

private lemma twoTermGammaToComplexY_comp_inr_fst_snd :
    ((twoTermGammaToComplexY k ≫
      (biprod.inr : complexY k ⟶ (complexW k ⊞ complexW k) ⊞ complexY k)) ≫
      biprod.fst) ≫ biprod.snd = 0 := by
  rw [Category.assoc, Category.assoc, biprod.inr_fst_assoc, zero_comp, comp_zero]

private lemma twoTermGammaToComplexY_comp_inr_snd :
    (twoTermGammaToComplexY k ≫
      (biprod.inr : complexY k ⟶ (complexW k ⊞ complexW k) ⊞ complexY k)) ≫
      biprod.snd =
      twoTermHom (0 : (0 : ProjCat k) ⟶ P3 k) (gammaHom k) 0 (𝟙 (P3 k)) (by simp) ≫
        (eqToIso (complexY_def k)).symm.hom := by
  rw [Category.assoc, biprod.inr_snd, Category.comp_id]
  rfl

/-- Row formula for `coneInclF k ≫ (complexCIso k).hom` on the second $Z$-summand of $E$: it maps
purely into the $Y$-summand via $(0, 1_{P_3})$. -/
theorem inr_inr_coneInclF_complexCIso_hom :
    biprod.inr ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom =
      (complexZIsoTwoTerm k).hom ≫
        twoTermHom (0 : (0 : ProjCat k) ⟶ P3 k) (gammaHom k) 0 (𝟙 (P3 k)) (by simp) ≫
        biprod.inr := by
  have hinr := inr_inr_complexEIsoTwoTerm_hom k
  have h1 : biprod.inr ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom =
      (biprod.inr ≫ biprod.inr ≫ (complexEIsoTwoTerm k).hom) ≫
        twoTermHom (dE k) (dC k) biprod.inl (𝟙 _) (by simp) ≫ (complexCIso k).hom := by
    dsimp only [coneInclF]
    simp only [Category.assoc]
  rw [h1, hinr]
  dsimp only [complexCIso]
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc (twoTermHom (dE k) (dC k) _ _ _),
    twoTermConeIncl_comp_complexCIsoTargetTwoTerm_hom,
    ← Category.assoc (twoTermHom 0 (dE k) _ _ _),
    TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
  dsimp only [targetCTwoTermIso]
  refine congrArg ((complexZIsoTwoTerm k).hom ≫ ·) ?_
  apply biprod.hom_ext
  · apply biprod.hom_ext
    · simp only [Category.assoc, biprod.lift_fst_assoc, biprod.mapIso_hom, biprod.map_fst]
      have hz : twoTermHom (0 : (0 : ProjCat k) ⟶ P3 k) (dTargetC k)
          (0 ≫ biprod.inl ≫ biprod.inl)
          ((biprod.inr : P3 k ⟶ P3 k ⊞ P3 k) ≫ (biprod.inr : P3 k ⊞ P3 k ⟶ P1 k ⊞ (P3 k ⊞ P3 k)) ≫
            biprod.snd ≫ biprod.snd)
          (by simp [dTargetC]) ≫
          twoTermHom (dTargetC k) (0 : P2 k ⟶ 0) (biprod.fst ≫ biprod.fst) 0
          (by simp [dTargetC]) = 0 := by
        rw [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
        simp
      rw [← Category.assoc (twoTermHom 0 (dTargetC k) (0 ≫ biprod.inl ≫ biprod.inl) _ _),
        hz, zero_comp]
      exact (twoTermGammaToComplexY_comp_inr_fst_fst k).symm
    · simp only [Category.assoc, biprod.lift_fst_assoc, biprod.mapIso_hom, biprod.map_fst,
        biprod.map_snd, biprod.lift_snd_assoc]
      have hz : twoTermHom (0 : (0 : ProjCat k) ⟶ P3 k) (dTargetC k)
          (0 ≫ biprod.inl ≫ biprod.inl)
          ((biprod.inr : P3 k ⟶ P3 k ⊞ P3 k) ≫ (biprod.inr : P3 k ⊞ P3 k ⟶ P1 k ⊞ (P3 k ⊞ P3 k)) ≫
            biprod.snd ≫ biprod.snd)
          (by simp [dTargetC]) ≫
          twoTermHom (dTargetC k) (0 : P2 k ⟶ 0) (biprod.fst ≫ biprod.snd) 0
          (by simp [dTargetC]) = 0 := by
        rw [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
        simp
      rw [← Category.assoc (twoTermHom 0 (dTargetC k) (0 ≫ biprod.inl ≫ biprod.inl) _ _),
        hz, zero_comp]
      exact (twoTermGammaToComplexY_comp_inr_fst_snd k).symm
  · simp only [Category.assoc, biprod.lift_snd_assoc, biprod.mapIso_hom,
      biprod.map_snd, eqToIso.hom]
    have hmid : twoTermHom (0 : (0 : ProjCat k) ⟶ P3 k) (dTargetC k)
        (0 ≫ biprod.inl ≫ biprod.inl)
        ((biprod.inr : P3 k ⟶ P3 k ⊞ P3 k) ≫ (biprod.inr : P3 k ⊞ P3 k ⟶ P1 k ⊞ (P3 k ⊞ P3 k)) ≫
          biprod.snd ≫ biprod.snd)
        (by simp [dTargetC]) ≫
        twoTermHom (dTargetC k) (gammaHom k) biprod.snd (𝟙 (P3 k))
        (by simp only [Category.comp_id]; apply biprod.hom_ext' <;> simp) =
        twoTermHom (0 : (0 : ProjCat k) ⟶ P3 k) (gammaHom k) 0 (𝟙 (P3 k)) (by simp) := by
      rw [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
      simp
    rw [← Category.assoc (twoTermHom 0 (dTargetC k) (0 ≫ biprod.inl ≫ biprod.inl) _ _), hmid]
    exact (twoTermGammaToComplexY_comp_inr_snd k).symm

private noncomputable def twoTermAlphaToComplexW :
    complexX k ⟶ TauCeti.HomotopyCategory.Bounded.twoTerm (0 : P2 k ⟶ 0) :=
  twoTermHom (alphaHom k) (0 : P2 k ⟶ 0) (𝟙 (P2 k)) 0 (by simp)

private theorem inl_coneInclF_complexCIso_hom' :
    (biprod.inl : complexX k ⟶ complexE k) ≫ coneInclF k ≫ (complexCIso k).hom =
      twoTermAlphaToComplexW k ≫
        (complexWIsoTwoTerm k).inv ≫
        (biprod.inl : complexW k ⟶ complexW k ⊞ complexW k) ≫
        (biprod.inl : complexW k ⊞ complexW k ⟶ (complexW k ⊞ complexW k) ⊞ complexY k) :=
  inl_coneInclF_complexCIso_hom k

@[simp, grind =] theorem inl_coneInclF_complexCIso_fst_fst :
    biprod.inl ≫ coneInclF k ≫ (complexCIso k).hom ≫ biprod.fst ≫ biprod.fst =
      twoTermHom (alphaHom k) (0 : P2 k ⟶ 0) (𝟙 (P2 k)) 0 (by simp) ≫
        (complexWIsoTwoTerm k).inv := by
  rw [← Category.assoc (coneInclF k) (complexCIso k).hom (biprod.fst ≫ biprod.fst),
    ← Category.assoc biprod.inl (coneInclF k ≫ (complexCIso k).hom) (biprod.fst ≫ biprod.fst),
    inl_coneInclF_complexCIso_hom', Category.assoc, Category.assoc,
    Category.assoc biprod.inl biprod.inl, biprod.inl_fst_assoc, biprod.inl_fst, Category.comp_id]
  rfl

@[simp, grind =] theorem inl_coneInclF_complexCIso_fst_snd :
    biprod.inl ≫ coneInclF k ≫ (complexCIso k).hom ≫ biprod.fst ≫ biprod.snd = 0 := by
  rw [← Category.assoc (coneInclF k) (complexCIso k).hom (biprod.fst ≫ biprod.snd),
    ← Category.assoc biprod.inl (coneInclF k ≫ (complexCIso k).hom) (biprod.fst ≫ biprod.snd),
    inl_coneInclF_complexCIso_hom', Category.assoc, Category.assoc,
    Category.assoc biprod.inl biprod.inl, biprod.inl_fst_assoc, biprod.inl_snd, comp_zero]
  rfl

@[simp, grind =] theorem inl_coneInclF_complexCIso_snd :
    biprod.inl ≫ coneInclF k ≫ (complexCIso k).hom ≫ biprod.snd = 0 := by
  rw [← Category.assoc (coneInclF k) (complexCIso k).hom biprod.snd,
    ← Category.assoc biprod.inl (coneInclF k ≫ (complexCIso k).hom) biprod.snd,
    inl_coneInclF_complexCIso_hom', Category.assoc, Category.assoc (complexWIsoTwoTerm k).inv,
    Category.assoc biprod.inl biprod.inl, biprod.inl_snd, comp_zero, comp_zero, comp_zero]

@[simp, grind =] theorem inl_inr_coneInclF_complexCIso_fst_fst :
    biprod.inl ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom ≫ biprod.fst ≫ biprod.fst = 0 := by
  have h : (biprod.inl : complexZ k ⟶ complexZ k ⊞ complexZ k) ≫
      (biprod.inr : complexZ k ⊞ complexZ k ⟶ complexE k) ≫
      coneInclF k ≫ (complexCIso k).hom ≫ biprod.fst ≫ biprod.fst =
      (biprod.inl ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom) ≫
        biprod.fst ≫ biprod.fst := by
    simp only [Category.assoc]
  refine h.trans ?_
  rw [inl_inr_coneInclF_complexCIso_hom]
  simp only [zero_comp]

@[simp, grind =] theorem inl_inr_coneInclF_complexCIso_fst_snd :
    biprod.inl ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom ≫ biprod.fst ≫ biprod.snd = 0 := by
  have h : (biprod.inl : complexZ k ⟶ complexZ k ⊞ complexZ k) ≫
      (biprod.inr : complexZ k ⊞ complexZ k ⟶ complexE k) ≫
      coneInclF k ≫ (complexCIso k).hom ≫ biprod.fst ≫ biprod.snd =
      (biprod.inl ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom) ≫
        biprod.fst ≫ biprod.snd := by
    simp only [Category.assoc]
  refine h.trans ?_
  rw [inl_inr_coneInclF_complexCIso_hom]
  simp only [zero_comp]

@[simp, grind =] theorem inl_inr_coneInclF_complexCIso_snd :
    biprod.inl ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom ≫ biprod.snd = 0 := by
  have h : (biprod.inl : complexZ k ⟶ complexZ k ⊞ complexZ k) ≫
      (biprod.inr : complexZ k ⊞ complexZ k ⟶ complexE k) ≫
      coneInclF k ≫ (complexCIso k).hom ≫ biprod.snd =
      (biprod.inl ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom) ≫ biprod.snd := by
    simp only [Category.assoc]
  refine h.trans ?_
  rw [inl_inr_coneInclF_complexCIso_hom]
  simp only [zero_comp]

private theorem inr_inr_coneInclF_complexCIso_hom' :
    biprod.inr ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom =
      (complexZIsoTwoTerm k).hom ≫
        twoTermGammaToComplexY k ≫
        (biprod.inr : complexY k ⟶ (complexW k ⊞ complexW k) ⊞ complexY k) :=
  inr_inr_coneInclF_complexCIso_hom k

@[simp, grind =] theorem inr_inr_coneInclF_complexCIso_fst_fst :
    biprod.inr ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom ≫ biprod.fst ≫ biprod.fst = 0 := by
  rw [← Category.assoc (coneInclF k) (complexCIso k).hom (biprod.fst ≫ biprod.fst),
    ← Category.assoc (biprod.inr : complexZ k ⊞ complexZ k ⟶ complexE k)
      (coneInclF k ≫ (complexCIso k).hom) (biprod.fst ≫ biprod.fst),
    ← Category.assoc (biprod.inr : complexZ k ⟶ complexZ k ⊞ complexZ k)
      (biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom) (biprod.fst ≫ biprod.fst),
    inr_inr_coneInclF_complexCIso_hom', Category.assoc, Category.assoc,
    biprod.inr_fst_assoc, zero_comp, comp_zero, comp_zero]

@[simp, grind =] theorem inr_inr_coneInclF_complexCIso_fst_snd :
    biprod.inr ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom ≫ biprod.fst ≫ biprod.snd = 0 := by
  rw [← Category.assoc (coneInclF k) (complexCIso k).hom (biprod.fst ≫ biprod.snd),
    ← Category.assoc (biprod.inr : complexZ k ⊞ complexZ k ⟶ complexE k)
      (coneInclF k ≫ (complexCIso k).hom) (biprod.fst ≫ biprod.snd),
    ← Category.assoc (biprod.inr : complexZ k ⟶ complexZ k ⊞ complexZ k)
      (biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom) (biprod.fst ≫ biprod.snd),
    inr_inr_coneInclF_complexCIso_hom', Category.assoc, Category.assoc,
    biprod.inr_fst_assoc, zero_comp, comp_zero, comp_zero]

@[simp, grind =] theorem inr_inr_coneInclF_complexCIso_snd :
    biprod.inr ≫ biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom ≫ biprod.snd =
      (complexZIsoTwoTerm k).hom ≫
        twoTermHom (0 : (0 : ProjCat k) ⟶ P3 k) (gammaHom k) 0 (𝟙 (P3 k)) (by simp) := by
  rw [← Category.assoc (coneInclF k) (complexCIso k).hom biprod.snd,
    ← Category.assoc (biprod.inr : complexZ k ⊞ complexZ k ⟶ complexE k)
      (coneInclF k ≫ (complexCIso k).hom) biprod.snd,
    ← Category.assoc (biprod.inr : complexZ k ⟶ complexZ k ⊞ complexZ k)
      (biprod.inr ≫ coneInclF k ≫ (complexCIso k).hom) biprod.snd,
    inr_inr_coneInclF_complexCIso_hom', Category.assoc, Category.assoc,
    biprod.inr_snd, Category.comp_id]
  rfl

end TwoTermPresentations

/-! ### 3. Section 5 Cohomology Bridge: $H^0(X) \cong S_1$, $H^0(E) \cong S_1 \oplus P_3^{\oplus
2}$, and $\mathrm{pd}\, H^0(E) = 2$ -/

/-- Underlying cochain complex of right $\Lambda$-modules representing $X = (P_2
\xrightarrow{\alpha} P_1)$. -/
noncomputable def cochainXMod : CochainComplex (ModuleCat (CounterexampleAlg k)ᵐᵒᵖ) ℤ :=
  ((TauCeti.finiteProjectiveModules (CounterexampleAlg k)ᵐᵒᵖ).ι.mapHomologicalComplex
    (.up ℤ)).obj (CochainComplex.twoTerm (alphaHom k))

lemma cochainXMod_def : cochainXMod k =
    ((TauCeti.finiteProjectiveModules (CounterexampleAlg k)ᵐᵒᵖ).ι.mapHomologicalComplex
      (.up ℤ)).obj (CochainComplex.twoTerm (alphaHom k)) := rfl

/-- Underlying cochain complex of right $\Lambda$-modules representing $E = (P_2 \xrightarrow{d_E}
P_1 \oplus (P_3 \oplus P_3))$. -/
noncomputable def cochainEMod : CochainComplex (ModuleCat (CounterexampleAlg k)ᵐᵒᵖ) ℤ :=
  ((TauCeti.finiteProjectiveModules (CounterexampleAlg k)ᵐᵒᵖ).ι.mapHomologicalComplex
    (.up ℤ)).obj (CochainComplex.twoTerm (dE k))

lemma cochainEMod_def : cochainEMod k =
    ((TauCeti.finiteProjectiveModules (CounterexampleAlg k)ᵐᵒᵖ).ι.mapHomologicalComplex
      (.up ℤ)).obj (CochainComplex.twoTerm (dE k)) := rfl

/-- Degree-$0$ homology isomorphism for a two-term complex of projectives from a cokernel
colimit in $\mathrm{Mod}\text{-}\Lambda$. -/
noncomputable def twoTermMapModHomologyZeroIso {Q₁ Q₀ : ProjCat k} (d : Q₁ ⟶ Q₀)
    {M : ModuleCat (CounterexampleAlg k)ᵐᵒᵖ} (π : Q₀.obj ⟶ M) (hw : d.hom ≫ π = 0)
    (hc : IsColimit (CokernelCofork.ofπ π hw)) :
    (((TauCeti.finiteProjectiveModules (CounterexampleAlg k)ᵐᵒᵖ).ι.mapHomologicalComplex
      (.up ℤ)).obj (CochainComplex.twoTerm d)).homology 0 ≅ M :=
  let ιP := (TauCeti.finiteProjectiveModules (CounterexampleAlg k)ᵐᵒᵖ).ι
  let K : CochainComplex (ModuleCat (CounterexampleAlg k)ᵐᵒᵖ) ℤ :=
    (ιP.mapHomologicalComplex (.up ℤ)).obj (CochainComplex.twoTerm d)
  have hg0 : (K.sc' (-1) 0 1).g = 0 :=
    (Functor.map_isZero ιP
      (CochainComplex.isZero_twoTerm_X_of_ne d (i := 1) (by omega) (by omega))).eq_of_tgt _ _
  have hd_eq : (K.sc' (-1) 0 1).f = d.hom := by
    change ιP.map ((CochainComplex.twoTerm d).d (-1) 0) = d.hom
    rw [CochainComplex.twoTerm_d_neg_one_zero_eq, ιP.map_comp, ιP.map_comp]
    change eqToHom (rfl : Q₁.obj = Q₁.obj) ≫ d.hom ≫ eqToHom (rfl : Q₀.obj = Q₀.obj) = d.hom
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  let c : CokernelCofork (K.sc' (-1) 0 1).f := CokernelCofork.ofπ π (by rw [hd_eq]; exact hw)
  have hc' : IsColimit c :=
    Cofork.IsColimit.mk c
      (fun s ↦ hc.desc (CokernelCofork.ofπ s.π
        (by rw [← hd_eq]; exact (Cofork.condition s).trans zero_comp)))
      (fun s ↦ hc.fac (CokernelCofork.ofπ s.π
        (by rw [← hd_eq]; exact (Cofork.condition s).trans zero_comp))
        WalkingParallelPair.one)
      (fun s m hm ↦ hc.uniq (CokernelCofork.ofπ s.π
        (by rw [← hd_eq]; exact (Cofork.condition s).trans zero_comp)) m
        fun j ↦ match j with
          | .zero => by
            dsimp [c, CokernelCofork.ofπ, Cofork.ofπ]
            rw [hw, zero_comp, ← hd_eq]
            exact ((Cofork.condition s).trans zero_comp).symm
          | .one => hm)
  K.homologyIsoSc' (-1) 0 1 (by simp) (by simp) ≪≫
    (ShortComplex.RightHomologyData.ofIsColimitCokernelCofork _ hg0 c hc').homologyIso

/-- Explicit isomorphism of right $\Lambda$-modules $H^0(X) \cong S_1$. -/
noncomputable def homologyZeroXIsoSimpleOne : (cochainXMod k).homology 0 ≅ simpleOne k :=
  twoTermMapModHomologyZeroIso k (alphaHom k) (piSimpleOne k) (alphaHom_comp_piSimpleOne k)
    (exact_alphaHom_piSimpleOne k).gIsCokernel

/-- Underlying $\Lambda$-module biproduct isomorphism for $(P_1 \oplus (P_3 \oplus P_3))^\circ$. -/
noncomputable def eTargetModBiprodIso :
    (P1 k ⊞ (P3 k ⊞ P3 k)).obj ≅ (P1 k).obj ⊞ (P3 k ⊞ P3 k).obj :=
  let ιP := (TauCeti.finiteProjectiveModules (CounterexampleAlg k)ᵐᵒᵖ).ι
  let _ : PreservesBinaryBiproducts ιP := preservesBinaryBiproducts_of_preservesBiproducts ιP
  ιP.mapBiprod (P1 k) (P3 k ⊞ P3 k)

lemma dE_hom_comp_eTargetModBiprodIso_hom :
    (dE k).hom ≫ (eTargetModBiprodIso k).hom = (alphaHom k).hom ≫ biprod.inl := by
  let ιP := (TauCeti.finiteProjectiveModules (CounterexampleAlg k)ᵐᵒᵖ).ι
  let _ : PreservesBinaryBiproducts ιP := preservesBinaryBiproducts_of_preservesBiproducts ιP
  dsimp only [eTargetModBiprodIso]
  have hfst : (ιP.mapBiprod (P1 k) (P3 k ⊞ P3 k)).hom ≫ biprod.fst = ιP.map biprod.fst := by
    rw [Functor.mapBiprod_hom]
    exact biprod.lift_fst _ _
  have hsnd : (ιP.mapBiprod (P1 k) (P3 k ⊞ P3 k)).hom ≫ biprod.snd = ιP.map biprod.snd := by
    rw [Functor.mapBiprod_hom]
    exact biprod.lift_snd _ _
  dsimp only [ιP] at hfst hsnd
  apply biprod.hom_ext
  · rw [Category.assoc]
    convert congrArg ((dE k).hom ≫ ·) hfst using 1
    · rfl
    · rw [Category.assoc, biprod.inl_fst, Category.comp_id]
      exact (congrArg (fun f : P2 k ⟶ P1 k ↦ f.hom) (dE_comp_fst k)).symm
  · rw [Category.assoc]
    convert congrArg ((dE k).hom ≫ ·) hsnd using 1
    · rfl
    · rw [Category.assoc, biprod.inl_snd, comp_zero]
      exact (congrArg (fun f : P2 k ⟶ P3 k ⊞ P3 k ↦ f.hom) (dE_comp_snd k)).symm

/-- Cokernel projection $(P_1 \oplus (P_3 \oplus P_3))^\circ \twoheadrightarrow
S_1 \oplus (P_3 \oplus P_3)^\circ$ of $(d_E)^\circ$. -/
noncomputable def piEModAux :
    (P1 k ⊞ (P3 k ⊞ P3 k)).obj ⟶ simpleOne k ⊞ (P3 k ⊞ P3 k).obj :=
  (eTargetModBiprodIso k).hom ≫ biprod.map (piSimpleOne k) (𝟙 (P3 k ⊞ P3 k).obj)

lemma dE_hom_comp_piEModAux : (dE k).hom ≫ piEModAux k = 0 := by
  dsimp only [piEModAux]
  rw [← Category.assoc, dE_hom_comp_eTargetModBiprodIso_hom, Category.assoc, biprod.inl_map,
    ← Category.assoc, alphaHom_comp_piSimpleOne, zero_comp]

/-- Colimit witness that `piEModAux` is the cokernel of $(d_E)^\circ$. -/
noncomputable def isColimitPiEModAux :
    IsColimit (CokernelCofork.ofπ (piEModAux k) (dE_hom_comp_piEModAux k)) := by
  let hc1 := (exact_alphaHom_piSimpleOne k).gIsCokernel
  refine Cofork.IsColimit.mk _
    (fun s ↦
      let u := (eTargetModBiprodIso k).inv ≫ s.π
      have hu0 : (alphaHom k).hom ≫ biprod.inl ≫ u = 0 := by
        rw [← Category.assoc, ← dE_hom_comp_eTargetModBiprodIso_hom k, Category.assoc,
          Iso.hom_inv_id_assoc]
        exact (Cofork.condition s).trans zero_comp
      biprod.desc (hc1.desc (CokernelCofork.ofπ (biprod.inl ≫ u) hu0)) (biprod.inr ≫ u))
    (fun s ↦ ?_)
    (fun s m hm ↦ ?_)
  · change piEModAux k ≫
      biprod.desc (hc1.desc (CokernelCofork.ofπ (biprod.inl ≫ (eTargetModBiprodIso k).inv ≫ s.π) _))
        (biprod.inr ≫ (eTargetModBiprodIso k).inv ≫ s.π) = s.π
    dsimp only [piEModAux]
    rw [Category.assoc, ← Iso.eq_inv_comp]
    apply biprod.hom_ext'
    · simpa [Category.assoc] using hc1.fac (CokernelCofork.ofπ _ _) WalkingParallelPair.one
    · simp
  · have hm' : biprod.map (piSimpleOne k) (𝟙 (P3 k ⊞ P3 k).obj) ≫ m =
        (eTargetModBiprodIso k).inv ≫ s.π := by
      rw [Iso.eq_inv_comp, ← Category.assoc]; exact hm
    apply biprod.hom_ext'
    · rw [biprod.inl_desc]
      refine hc1.uniq (CokernelCofork.ofπ _ _) (biprod.inl ≫ m) fun j ↦ ?_
      have h1 := biprod.inl ≫= hm'
      simp only [biprod.inl_map_assoc] at h1
      cases j with
      | zero =>
        dsimp [CokernelCofork.ofπ]
        rw [alphaHom_comp_piSimpleOne, zero_comp, ← Category.assoc,
          ← dE_hom_comp_eTargetModBiprodIso_hom k, Category.assoc, Iso.hom_inv_id_assoc]
        exact ((Cofork.condition s).trans zero_comp).symm
      | one => exact h1
    · simpa [Category.assoc] using biprod.inr ≫= hm'

/-- Explicit isomorphism of right $\Lambda$-modules $H^0(E) \cong S_1 \oplus P_3 \oplus P_3$. -/
noncomputable def homologyZeroEIso :
    (cochainEMod k).homology 0 ≅ simpleOne k ⊞ (P3 k).obj ⊞ (P3 k).obj :=
  let ιP := (TauCeti.finiteProjectiveModules (CounterexampleAlg k)ᵐᵒᵖ).ι
  let _ : PreservesBinaryBiproducts ιP := preservesBinaryBiproducts_of_preservesBiproducts ιP
  twoTermMapModHomologyZeroIso k (dE k) (piEModAux k) (dE_hom_comp_piEModAux k)
    (isColimitPiEModAux k) ≪≫ biprod.mapIso (Iso.refl (simpleOne k)) (ιP.mapBiprod (P3 k) (P3 k))

/-- The zeroth cohomology module $H^0(E)$ has projective dimension $2$. -/
theorem projectiveDimension_homologyZero_cochainEMod :
    projectiveDimension ((cochainEMod k).homology 0) = 2 :=
  (projectiveDimension_eq_of_iso (homologyZeroEIso k)).trans
    (projectiveDimension_simpleOne_biprod_P3_P3 k)

end TiltingAndPresentation

end Papers.arxiv_2609_02023
