module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Melodia, "Groupoid Homology and
   Classifying-Space Homology Are Not Isomorphic", arXiv:2602.13375 (v3),
   https://arxiv.org/abs/2602.13375v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialSpace.Basic
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.Data.Finsupp.Basic
public import TauCeti.Topology.CategoryTheory.Nerve

/-!
# Classifying Space of the Unit Groupoid and Singular Homology

This module formalizes Section `\label{sec:classifying}` of
`melodia-groupoid-homology-arxiv.tex` (`arXiv:2602.13375v3`),
identifying the classifying space `BG` of the unit groupoid `Discrete X` with `X` and computing
its singular homology with integer coefficients (proved in Lean with standard Lean axioms):

1. **Constant simplicial space and nerve isomorphism**:
   `constSimplicialSpace` defines the constant simplicial space `cY`, and `lem_iso` identifies the
   topological nerve `TauCeti.topologicalNerve (Discrete X)` isomorphically with
   `constSimplicialSpace X`.
2. **Realization functoriality and constant realization (`\label{lem:realfunct}`,
`\eqref{eq:BG}`)**: `classifyingSpace` defines `B C := |N_•(C)|`,
   `lem_realfunct` promotes an isomorphism `L ≅ L'` of simplicial spaces to a homeomorphism
   `|L| ≃ₜ |L'|`, `lem_const` establishes `|cY| ≃ₜ Y`, and
   `classifyingSpaceUnitGroupoidHomeomorph` composes them to give `B(Discrete X) ≃ₜ X`, inducing
   `singularHomologyClassifyingSpaceUnitGroupoidIso` in all degrees.
3. **Degree-zero singular homology (`\label{lem:H0}`, `\eqref{eq:H0-cantor}`)**:
   `singularHomologyZeroIsoFinsupp` identifies `H_0^{sing}(Y; ℤ)` with `ZerothHomotopy Y →₀ ℤ`,
   `zerothHomotopyEquivSelfOfTotallyDisconnected` identifies `ZerothHomotopy X ≃ X` for totally
   disconnected `X`, and `singularHomologyZeroClassifyingSpaceUnitGroupoid` identifies
   `H_0^{sing}(B(Discrete X); ℤ) ≅ (X →₀ ℤ)`.
4. **Vanishing in positive degrees (`\label{rem:onlydeg0}`, `\eqref{eq:sing-vanish}`)**:
   `toSSetIsoConstOfTotallyDisconnected` identifies the singular simplicial set of a totally
   disconnected space `X` with the constant simplicial set on `X`, and
   `singularHomology_higher_isZero_of_totallyDisconnected` together with
   `singularHomology_higher_isZero_classifyingSpaceUnitGroupoid` prove `H_n^{sing}(X; ℤ) = 0`
   and `H_n^{sing}(B(Discrete X); ℤ) = 0` for all `n ≥ 1`.

## Main declarations

- `Papers.arxiv_2602_13375.classifyingSpace`, `Papers.arxiv_2602_13375.classifyingSpace_def`.
- `Papers.arxiv_2602_13375.constSimplicialSpace`,
  `Papers.arxiv_2602_13375.constSimplicialSpace_def`,
  `Papers.arxiv_2602_13375.constSimplicialSpace_obj`,
  `Papers.arxiv_2602_13375.constSimplicialSpace_map`.
- `Papers.arxiv_2602_13375.lem_iso`,
  `Papers.arxiv_2602_13375.lem_iso_hom_app_apply`,
  `Papers.arxiv_2602_13375.lem_iso_inv_app_apply`.
- `Papers.arxiv_2602_13375.lem_realfunct`,
  `Papers.arxiv_2602_13375.lem_realfunct_apply_ι`,
  `Papers.arxiv_2602_13375.lem_const`, `Papers.arxiv_2602_13375.lem_const_apply_ι`,
  `Papers.arxiv_2602_13375.lem_const_symm_apply`,
  `Papers.arxiv_2602_13375.classifyingSpaceUnitGroupoidHomeomorph`,
  `Papers.arxiv_2602_13375.classifyingSpaceUnitGroupoidHomeomorph_apply_ι`,
  `Papers.arxiv_2602_13375.singularHomologyClassifyingSpaceUnitGroupoidIso`.
- `Papers.arxiv_2602_13375.coprodConstIntIsoFinsupp`,
  `Papers.arxiv_2602_13375.singularHomologyZeroIsoFinsupp`,
  `Papers.arxiv_2602_13375.zerothHomotopyEquivSelfOfTotallyDisconnected`,
  `Papers.arxiv_2602_13375.singularHomologyZeroClassifyingSpaceUnitGroupoid`.
- `Papers.arxiv_2602_13375.toSSetIsoConstOfTotallyDisconnected`,
  `Papers.arxiv_2602_13375.singularHomology_higher_isZero_of_totallyDisconnected`,
  `Papers.arxiv_2602_13375.singularHomology_higher_isZero_classifyingSpaceUnitGroupoid`.

## Source correspondence

Cites `melodia-groupoid-homology-arxiv.tex` (`arXiv:2602.13375v3`, lines 671--918):

- `\label{def:const}` (lines 679--681): `constSimplicialSpace`.
- `\label{lem:iso}` (lines 683--707): `lem_iso`.
- Geometric realization & `\label{lem:realfunct}` (lines 741--758): `classifyingSpace`,
  `lem_realfunct`.
- `\label{lem:const}` & `\eqref{eq:BG}` (lines 760--801): `lem_const`,
  `classifyingSpaceUnitGroupoidHomeomorph`, `singularHomologyClassifyingSpaceUnitGroupoidIso`.
- `\label{lem:H0}` & `\eqref{eq:H0-cantor}` (lines 855--906): `coprodConstIntIsoFinsupp`,
  `singularHomologyZeroIsoFinsupp`, `zerothHomotopyEquivSelfOfTotallyDisconnected`,
  `singularHomologyZeroClassifyingSpaceUnitGroupoid`.
- `\label{rem:onlydeg0}` & `\eqref{eq:sing-vanish}` (lines 908--917):
  `toSSetIsoConstOfTotallyDisconnected`,
  `singularHomology_higher_isZero_of_totallyDisconnected`,
  `singularHomology_higher_isZero_classifyingSpaceUnitGroupoid`.
-/

public section

namespace Papers.arxiv_2602_13375

open CategoryTheory CategoryTheory.Limits Opposite Topology

universe u

section ClassifyingSpaceHomeomorph

/-- The classifying space `BC = |N_•(C)|` of a topological category `C`, defined as the thin
geometric realization of its topological nerve `TauCeti.topologicalNerve C`. -/
@[expose] noncomputable def classifyingSpace (C : Type) [Category.{0} C]
    [TopologicalSpace (Quiver.Total C)] : TopCat.{0} :=
  SimplicialObject.geometricRealization (TauCeti.topologicalNerve C)

/-- Definitional unfolding of `classifyingSpace`. -/
theorem classifyingSpace_def (C : Type) [Category.{0} C] [TopologicalSpace (Quiver.Total C)] :
    classifyingSpace C = SimplicialObject.geometricRealization (TauCeti.topologicalNerve C) := by
  rfl

/-- The constant simplicial space `cY` on a topological space `Y`, with `Y` at every degree and
identity structure maps. -/
@[expose] def constSimplicialSpace (Y : Type u) [TopologicalSpace Y] :
    SimplicialObject TopCat.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of Y)

/-- Definitional unfolding of `constSimplicialSpace`. -/
theorem constSimplicialSpace_def (Y : Type u) [TopologicalSpace Y] :
    constSimplicialSpace Y = (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of Y) := by
  rfl

/-- Object evaluation of `constSimplicialSpace Y` at any simplex degree is `TopCat.of Y`. -/
@[simp]
theorem constSimplicialSpace_obj (Y : Type u) [TopologicalSpace Y] (Δ : SimplexCategoryᵒᵖ) :
    (constSimplicialSpace Y).obj Δ = TopCat.of Y := by
  rfl

/-- Every simplicial operator in `constSimplicialSpace Y` acts as the identity on `TopCat.of Y`. -/
@[simp]
theorem constSimplicialSpace_map (Y : Type u) [TopologicalSpace Y] {Δ Δ' : SimplexCategoryᵒᵖ}
    (f : Δ ⟶ Δ') :
    (constSimplicialSpace Y).map f = 𝟙 (TopCat.of Y) := by
  rfl

/-- Isomorphism `N_•(Discrete X) ≅ cX` of simplicial spaces between the topological nerve of the
unit groupoid `Discrete X` and the constant simplicial space `constSimplicialSpace X`. -/
def lem_iso (X : Type u) [TopologicalSpace X] :
    TauCeti.topologicalNerve (Discrete X) ≅ constSimplicialSpace X where
  hom :=
    { app := fun _ ↦ TopCat.ofHom
        ⟨fun F ↦ (F.obj 0).as,
          ((TauCeti.UnitGroupoid.objectHomeomorph X).continuous.comp
            (ComposableArrows.continuous_obj IsTopologicalCategory.continuous_source 0)).congr
            fun F ↦ TauCeti.UnitGroupoid.objectHomeomorph_apply X (F.obj 0)⟩
      naturality := fun _ _ _ ↦ TopCat.ext fun F ↦
        (Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le _)))).symm }
  inv :=
    { app := fun Δ ↦ TopCat.ofHom
        ⟨fun x ↦ (Functor.const (Fin (Δ.unop.len + 1))).obj (Discrete.mk x),
          ComposableArrows.continuous_iff.mpr fun _ _ _ ↦
            ((TauCeti.UnitGroupoid.arrowHomeomorph X).symm.continuous).congr fun _ ↦ by
              rw [ComposableArrows.totalArrow_def, TauCeti.UnitGroupoid.arrowHomeomorph_symm_apply]
              exact Quiver.Total.ext rfl rfl (by subsingleton)⟩
      naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl }
  hom_inv_id := NatTrans.ext <| funext fun _ ↦ TopCat.ext fun F ↦
    ComposableArrows.ext
      (fun i ↦ Discrete.ext (Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le i)))))
      (fun _ _ ↦ Subsingleton.elim _ _)
  inv_hom_id := NatTrans.ext (funext fun _ ↦ TopCat.ext fun _ ↦ rfl)

/-- Applying `(lem_iso X).hom.app Δ` to a composable simplex in `Discrete X` reads its initial
vertex. -/
@[simp]
theorem lem_iso_hom_app_apply {X : Type u} [TopologicalSpace X] (Δ : SimplexCategoryᵒᵖ)
    (F : ComposableArrows (Discrete X) Δ.unop.len) :
    ((lem_iso X).hom.app Δ) F = (F.obj 0).as := by
  rfl

/-- Applying `(lem_iso X).inv.app Δ` to `x : X` produces the constant simplex at `Discrete.mk x`. -/
@[simp]
theorem lem_iso_inv_app_apply {X : Type u} [TopologicalSpace X] (Δ : SimplexCategoryᵒᵖ)
    (x : X) :
    ((lem_iso X).inv.app Δ) x =
      (Functor.const (Fin (Δ.unop.len + 1))).obj (Discrete.mk x) := by
  rfl

/-- An isomorphism `f : L ≅ L'` of simplicial spaces induces a homeomorphism `|L| ≃ₜ |L'|` between
their geometric realizations. -/
noncomputable def lem_realfunct {L L' : SimplicialObject TopCat.{u}} (f : L ≅ L') :
    SimplicialObject.geometricRealization L ≃ₜ SimplicialObject.geometricRealization L' :=
  TopCat.homeoOfIso (SimplicialObject.geometricRealizationFunctor.{u}.mapIso f)

/-- Evaluation of `lem_realfunct f` on a characteristic image `[t, y]` gives `[t, f_k(y)]`. -/
@[simp]
theorem lem_realfunct_apply_ι {L L' : SimplicialObject TopCat.{u}} (f : L ≅ L')
    (k : SimplexCategory) (y : L.obj (op k)) (t : SimplexCategory.toTop.{u}.obj k) :
    lem_realfunct f (SimplicialObject.geometricRealization.ι L k (y, t)) =
      SimplicialObject.geometricRealization.ι L' k (f.hom.app (op k) y, t) :=
  SimplicialObject.geometricRealization.map_ι f.hom k y t

/-- The geometric realization `|cY|` of the constant simplicial space on `Y` is canonically
homeomorphic to `Y`. -/
noncomputable def lem_const (Y : Type u) [TopologicalSpace Y] :
    SimplicialObject.geometricRealization (constSimplicialSpace Y) ≃ₜ Y :=
  TopCat.homeoOfIso (SimplicialObject.geometricRealization.constIso (TopCat.of Y))

/-- The homeomorphism `lem_const Y` projects `[t, y]` to `y`. -/
@[simp]
theorem lem_const_apply_ι (Y : Type u) [TopologicalSpace Y] (k : SimplexCategory) (y : Y)
    (t : SimplexCategory.toTop.{u}.obj k) :
    lem_const Y (SimplicialObject.geometricRealization.ι (constSimplicialSpace Y) k (y, t)) =
      y :=
  SimplicialObject.geometricRealization.constIso_hom_ι (TopCat.of Y) k y t

open scoped Simplicial in
/-- The inverse `(lem_const Y).symm` sends `y : Y` to the `0`-simplex `[∗_0, y]`. -/
@[simp]
theorem lem_const_symm_apply (Y : Type u) [TopologicalSpace Y] (y : Y) :
    (lem_const Y).symm y =
      SimplicialObject.geometricRealization.ι (constSimplicialSpace Y) ⦋0⦌ (y, default) :=
  (SimplicialObject.geometricRealization.constIso_inv_apply (TopCat.of Y) y).trans
    (SimplicialObject.geometricRealization.vertex_apply (constSimplicialSpace Y) y)

/-- Canonical homeomorphism `B(Discrete X) ≃ₜ X` for the unit groupoid on `X`, obtained by
composing `lem_realfunct (lem_iso X)` with `lem_const X`. -/
noncomputable def classifyingSpaceUnitGroupoidHomeomorph (X : Type) [TopologicalSpace X] :
    classifyingSpace (Discrete X) ≃ₜ X :=
  (lem_realfunct (lem_iso X)).trans (lem_const X)

/-- Evaluation of `classifyingSpaceUnitGroupoidHomeomorph X` on a characteristic image
`ι _ k (F, t)` reads the initial vertex `(F.obj 0).as`. -/
@[simp]
theorem classifyingSpaceUnitGroupoidHomeomorph_apply_ι (X : Type) [TopologicalSpace X]
    (k : SimplexCategory) (F : (TauCeti.topologicalNerve (Discrete X)).obj (op k))
    (t : SimplexCategory.toTop.{0}.obj k) :
    classifyingSpaceUnitGroupoidHomeomorph X
      (SimplicialObject.geometricRealization.ι (TauCeti.topologicalNerve (Discrete X)) k (F, t)) =
      (F.obj 0).as := by
  let F' : ComposableArrows (Discrete X) k.len := F
  have h1 : ((lem_iso X).hom.app (op k)) F' = (F'.obj 0).as :=
    lem_iso_hom_app_apply (op k) F'
  change lem_const X
      (lem_realfunct (lem_iso X)
        (SimplicialObject.geometricRealization.ι (TauCeti.topologicalNerve (Discrete X)) k
          (F', t))) = (F'.obj 0).as
  rw [lem_realfunct_apply_ι]
  change lem_const X (SimplicialObject.geometricRealization.ι (constSimplicialSpace X) k
    (((lem_iso X).hom.app (op k)) F', t)) = (F'.obj 0).as
  rw [h1, lem_const_apply_ι]

/-- The homeomorphism `B(Discrete X) ≃ₜ X` induces isomorphisms
`H_n^{sing}(B(Discrete X); ℤ) ≅ H_n^{sing}(X; ℤ)` in every degree `n`. -/
noncomputable def singularHomologyClassifyingSpaceUnitGroupoidIso (X : Type) [TopologicalSpace X]
    (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} n).obj
      (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete X)) ≅
      ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} n).obj
        (AddCommGrpCat.of ℤ)).obj (TopCat.of X) :=
  ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} n).obj
    (AddCommGrpCat.of ℤ)).mapIso (TopCat.isoOfHomeo (classifyingSpaceUnitGroupoidHomeomorph X))

end ClassifyingSpaceHomeomorph

section SingularHomology

/-- Canonical isomorphism between the coproduct `∐_{α} ℤ` in `AddCommGrpCat` and `α →₀ ℤ`. -/
noncomputable def coprodConstIntIsoFinsupp (α : Type) :
    (∐ fun _ : α ↦ AddCommGrpCat.of ℤ) ≅ AddCommGrpCat.of (α →₀ ℤ) where
  hom := Sigma.desc fun a ↦ AddCommGrpCat.ofHom (Finsupp.singleAddHom a)
  inv := AddCommGrpCat.ofHom
    (Finsupp.liftAddHom fun a ↦ (Sigma.ι (fun _ : α ↦ AddCommGrpCat.of ℤ) a).hom)
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun a ↦ ?_
    rw [← Category.assoc, Sigma.ι_comp_desc]
    apply AddCommGrpCat.ext
    intro z
    simp
  inv_hom_id := by
    rw [← AddCommGrpCat.ofHom_id]
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro a z
    let f : α → (AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (α →₀ ℤ)) :=
      fun b ↦ AddCommGrpCat.ofHom (Finsupp.singleAddHom b)
    change (Sigma.desc f)
      (Finsupp.liftAddHom (fun b ↦ (Sigma.ι (fun _ : α ↦ AddCommGrpCat.of ℤ) b).hom)
        (Finsupp.single a z)) = Finsupp.single a z
    simp only [Finsupp.liftAddHom_apply, Finsupp.sum_single_index, map_zero]
    exact ConcreteCategory.congr_hom (Sigma.ι_comp_desc f a) z

/-- Precomposing `coprodConstIntIsoFinsupp α` with the `a`-th coproduct inclusion yields
`Finsupp.singleAddHom a`. -/
@[reassoc (attr := simp)]
theorem coprodConstIntIsoFinsupp_hom_ι (α : Type) (a : α) :
    Sigma.ι (fun _ : α ↦ AddCommGrpCat.of ℤ) a ≫ (coprodConstIntIsoFinsupp α).hom =
      AddCommGrpCat.ofHom (Finsupp.singleAddHom a) := by
  let f : α → (AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (α →₀ ℤ)) :=
    fun b ↦ AddCommGrpCat.ofHom (Finsupp.singleAddHom b)
  exact Sigma.ι_comp_desc f a

/-- Evaluating `(coprodConstIntIsoFinsupp α).hom` on a coproduct summand yields
`Finsupp.single a z`. -/
@[simp, grind =]
theorem coprodConstIntIsoFinsupp_hom_ι_apply (α : Type) (a : α) (z : ℤ) :
    (coprodConstIntIsoFinsupp α).hom (Sigma.ι (fun _ : α ↦ AddCommGrpCat.of ℤ) a z) =
      Finsupp.single a z :=
  ConcreteCategory.congr_hom (coprodConstIntIsoFinsupp_hom_ι α a) z

/-- Evaluating `(coprodConstIntIsoFinsupp α).inv` on `Finsupp.single a z` recovers the `a`-th
coproduct inclusion of `z`. -/
@[simp, grind =]
theorem coprodConstIntIsoFinsupp_inv_single (α : Type) (a : α) (z : ℤ) :
    (coprodConstIntIsoFinsupp α).inv (Finsupp.single a z) =
      Sigma.ι (fun _ : α ↦ AddCommGrpCat.of ℤ) a z := by
  change Finsupp.liftAddHom (fun b ↦ (Sigma.ι (fun _ : α ↦ AddCommGrpCat.of ℤ) b).hom)
    (Finsupp.single a z) = _
  simp

/-- Degree-zero singular homology of any topological space `Y` with integer coefficients is
isomorphic to `ZerothHomotopy Y →₀ ℤ`. -/
noncomputable def singularHomologyZeroIsoFinsupp (Y : TopCat.{0}) :
    ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
      (AddCommGrpCat.of ℤ)).obj Y ≅
      AddCommGrpCat.of (ZerothHomotopy Y →₀ ℤ) :=
  (TopCat.singularHomology₀Iso Y (AddCommGrpCat.of ℤ)).trans
    (coprodConstIntIsoFinsupp (ZerothHomotopy Y))

/-- Definitional unfolding of `singularHomologyZeroIsoFinsupp`. -/
theorem singularHomologyZeroIsoFinsupp_def (Y : TopCat.{0}) :
    singularHomologyZeroIsoFinsupp Y =
      (TopCat.singularHomology₀Iso Y (AddCommGrpCat.of ℤ)).trans
        (coprodConstIntIsoFinsupp (ZerothHomotopy Y)) := by
  rfl

/-- For any totally disconnected space `X`, the path-component quotient `ZerothHomotopy X` is
canonically equivalent to `X`. -/
noncomputable def zerothHomotopyEquivSelfOfTotallyDisconnected (X : Type) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] : ZerothHomotopy X ≃ X where
  toFun := ZerothHomotopy.lift id fun _ _ p ↦ by
    have hp : p 0 = p 1 := TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
    simpa using hp
  invFun := ZerothHomotopy.mk
  left_inv c := by
    induction c using ZerothHomotopy.rec with
    | mk x => rfl
  right_inv _ := rfl

/-- Evaluation of `zerothHomotopyEquivSelfOfTotallyDisconnected X` on `ZerothHomotopy.mk x`. -/
@[simp, grind =]
theorem zerothHomotopyEquivSelfOfTotallyDisconnected_mk (X : Type) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] (x : X) :
    zerothHomotopyEquivSelfOfTotallyDisconnected X (ZerothHomotopy.mk x) = x := by
  rfl

/-- Evaluation of `(zerothHomotopyEquivSelfOfTotallyDisconnected X).symm` at `x`. -/
@[simp, grind =]
theorem zerothHomotopyEquivSelfOfTotallyDisconnected_symm_apply (X : Type) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] (x : X) :
    (zerothHomotopyEquivSelfOfTotallyDisconnected X).symm x = ZerothHomotopy.mk x := by
  rfl

/-- Degree-zero singular homology of the classifying space `B(Discrete X)` of the unit groupoid on
a totally disconnected space `X` is isomorphic to `X →₀ ℤ`. -/
noncomputable def singularHomologyZeroClassifyingSpaceUnitGroupoid (X : Type) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] :
    ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
      (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete X)) ≅
      AddCommGrpCat.of (X →₀ ℤ) :=
  let eFinsupp : (ZerothHomotopy (TopCat.of X) →₀ ℤ) ≃+ (X →₀ ℤ) :=
    { Finsupp.equivCongrLeft (zerothHomotopyEquivSelfOfTotallyDisconnected X) with
      map_add' := fun f g ↦ by ext x; simp }
  (singularHomologyClassifyingSpaceUnitGroupoidIso X 0).trans <|
    (singularHomologyZeroIsoFinsupp (TopCat.of X)).trans eFinsupp.toAddCommGrpIso

/-- For any totally disconnected space `X`, every continuous singular simplex `Δ^n → X` is
constant because `Δ^n` is connected, so the singular simplicial set of `X` is isomorphic to the
constant simplicial set on `X`. -/
noncomputable def toSSetIsoConstOfTotallyDisconnected (X : Type) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] :
    TopCat.toSSet.obj (TopCat.of X) ≅ (Functor.const SimplexCategoryᵒᵖ).obj X :=
  TopCat.toSSetIsoConst (TopCat.of X)

/-- All positive-degree singular homology groups of a totally disconnected space `X` vanish. -/
theorem singularHomology_higher_isZero_of_totallyDisconnected (X : Type) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] :
    ∀ n : ℕ, 1 ≤ n →
      IsZero
        (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} n).obj
          (AddCommGrpCat.of ℤ)).obj (TopCat.of X)) :=
  fun n hn ↦
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      AddCommGrpCat.{0} n (AddCommGrpCat.of ℤ) (TopCat.of X) (Nat.one_le_iff_ne_zero.mp hn)

/-- All positive-degree singular homology groups of the classifying space `B(Discrete X)` of the
unit groupoid on a totally disconnected space `X` vanish. -/
theorem singularHomology_higher_isZero_classifyingSpaceUnitGroupoid (X : Type) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] :
    ∀ n : ℕ, 1 ≤ n →
      IsZero
        (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} n).obj
          (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete X))) :=
  fun n hn ↦
    (singularHomology_higher_isZero_of_totallyDisconnected X n hn).of_iso
      (singularHomologyClassifyingSpaceUnitGroupoidIso X n)

end SingularHomology

end Papers.arxiv_2602_13375
