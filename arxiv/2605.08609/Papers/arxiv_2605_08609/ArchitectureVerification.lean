module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Gibson, "Sheaves as a Means of
   Maintaining Consistency in Model-based Systems Engineering", arXiv:2605.08609 (v1),
   https://arxiv.org/abs/2605.08609. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Papers.arxiv_2605_08609.ArchitecturalSite
public import Papers.arxiv_2605_08609.SheafConsistency
public import Papers.arxiv_2605_08609.ThreeViewExample

/-!
# Implications for Architecture Verification and Composition

This module formalizes the architecture verification and composition guarantees of Section 7 of
Josh Gibson, *"Sheaves as a Means of Maintaining Consistency in Model-based Systems Engineering"*
(`arXiv:2605.08609v1`).

## Main declarations

* `pairwise_compatibility_iff_lt`, `edgePoint_out_ne`, `strictInterfacePairEquiv`,
  `card_strict_interface_pairs`: equivalence between pairwise compatibility over `n` views and
  compatibility on the `Nat.choose n 2` strict pairs `i < j`.
* `sheaf_unique_gluing_iff_pairwise`, `sheaf_unique_gluing_iff_pairwise_lt`,
  `sectionDesignPresheaf_unique_gluing_iff_pairwise`: for any sheaf of designs (and in particular
  `sectionDesignPresheaf`), unique gluing of a family of local designs over an open cover of a
  view `U` holds if and only if the local designs agree on all pairwise overlaps (equivalently, on
  all strict pairs `i < j`).
* `presheaf_fixed_cover_sheaf_iff_pairwise`, `presheaf_fixed_cover_unique_gluing_iff_pairwise`:
  fixed-cover equivalence between the sheaf/unique-gluing condition and the pairwise intersection
  limit condition for arbitrary design presheaves.
* `unique_global_design`, `unique_global_design_types`,
  `sectionDesignPresheaf_unique_global_design`: unique determination of global designs over an
  entire architectural site `X` from any compatible family over an open cover of `X`.
* `functorial_inheritance_of_consistency`, `functorial_inheritance_unique_global_design`:
  functorial inheritance of the sheaf condition, pairwise intersection consistency, and unique
  global gluing along any limit-preserving property functor `P : C ⥤ D`.
* `machine_checkable_consistency_certification`, `threeView_unique_global_design_witness`,
  `threeView_functorial_inheritance_witness`: bundled verification theorem and concrete
  intended-domain instantiations on `designSheaf`.

## Source correspondence

* `pairwise_compatibility_iff_lt`, `card_strict_interface_pairs`,
  `sheaf_unique_gluing_iff_pairwise`, `sheaf_unique_gluing_iff_pairwise_lt`,
  `sectionDesignPresheaf_unique_gluing_iff_pairwise`, `presheaf_fixed_cover_sheaf_iff_pairwise`,
  and `presheaf_fixed_cover_unique_gluing_iff_pairwise` formalize Proposition 7.1
  (`prop:pairwise`).
* `unique_global_design`, `unique_global_design_types`, and
  `sectionDesignPresheaf_unique_global_design` formalize Proposition 7.2 (`prop:unique-global`).
* `functorial_inheritance_of_consistency` and `functorial_inheritance_unique_global_design`
  formalize Proposition 7.3 (`prop:functorial`).
* `machine_checkable_consistency_certification` formalizes Proposition 7.4 (`prop:machine-check`).
-/

@[expose] public section

namespace Papers.arxiv_2605_08609

open CategoryTheory TopologicalSpace Opposite

universe u u' v v' w

private theorem compatibility_swap {C : Type u} [Category.{v} C]
    {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    {X : ArchitecturalSite.{w}} (F : DesignPresheaf X C)
    {ι : Type*} (U : ι → Opens X)
    (sf : ∀ i : ι, ToType (F.obj (op (U i))))
    {i j : ι}
    (h : F.map (Opens.infLELeft (U j) (U i)).op (sf j) =
      F.map (Opens.infLERight (U j) (U i)).op (sf i)) :
    F.map (Opens.infLELeft (U i) (U j)).op (sf i) =
      F.map (Opens.infLERight (U i) (U j)).op (sf j) := by
  let e : U i ⊓ U j ⟶ U j ⊓ U i := eqToHom (inf_comm (U i) (U j))
  have h1 : e ≫ Opens.infLERight (U j) (U i) = Opens.infLELeft (U i) (U j) :=
    Subsingleton.elim _ _
  have h2 : e ≫ Opens.infLELeft (U j) (U i) = Opens.infLERight (U i) (U j) :=
    Subsingleton.elim _ _
  have hmap := congrArg (F.map e.op) h.symm
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, h1] at hmap
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, h2] at hmap
  exact hmap

/-- Pairwise compatibility of a family of local designs `sf` over `n` views `U : Fin n → Opens X`
holds if and only if `sf i` and `sf j` agree on `U i ⊓ U j` for every strict pair `i < j`. -/
theorem pairwise_compatibility_iff_lt
    {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    {X : ArchitecturalSite.{w}} (F : DesignPresheaf X C)
    {n : ℕ} (U : Fin n → Opens X)
    (sf : ∀ i : Fin n, ToType (F.obj (op (U i)))) :
    F.IsCompatible U sf ↔
      ∀ i j : Fin n, i < j →
        F.map (Opens.infLELeft (U i) (U j)).op (sf i) =
          F.map (Opens.infLERight (U i) (U j)).op (sf j) := by
  refine ⟨fun h i j _ => h i j, fun h i j => ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h i j hij
  · rfl
  · exact compatibility_swap F U sf (h j i hji)

/-- Distinctness of the quotient-representative endpoints of an interface edge in `⊤`. -/
theorem edgePoint_out_ne {n : ℕ}
    (e : InterfacePoint (⊤ : SimpleGraph (Fin n))) :
    e.edge.out.1 ≠ e.edge.out.2 := by
  have hmem := e.mem_edgeSet
  rw [← Quot.out_eq e.edge] at hmem
  exact (⊤ : SimpleGraph (Fin n)).mem_edgeSet.mp hmem

/-- Explicit bijection between strict view-index pairs `(i, j)` with `i < j` and interface points
of the complete interaction graph on `Fin n`. -/
noncomputable def strictInterfacePairEquiv (n : ℕ) :
    {p : Fin n × Fin n // p.1 < p.2} ≃ InterfacePoint (⊤ : SimpleGraph (Fin n)) where
  toFun p := ⟨s(p.1.1, p.1.2), Fin.ne_of_lt p.2⟩
  invFun e :=
    if h : e.edge.out.1 < e.edge.out.2 then
      ⟨(e.edge.out.1, e.edge.out.2), h⟩
    else
      ⟨(e.edge.out.2, e.edge.out.1),
        lt_of_le_of_ne (not_lt.mp h) (edgePoint_out_ne e).symm⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    have hout : s(i, j).out = (i, j) ∨ s(i, j).out = (j, i) := by
      rcases Sym2.eq_iff.mp (Quot.out_eq s(i, j)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
    dsimp only
    rcases hout with hout | hout
    · split_ifs with hlt
      · ext <;> simp [hout]
      · exfalso
        rw [hout] at hlt
        exact hlt hij
    · split_ifs with hlt
      · exfalso
        rw [hout] at hlt
        exact hij.asymm hlt
      · ext <;> simp [hout]
  right_inv e := by
    refine InterfacePoint.ext ?_
    dsimp only
    split_ifs
    · exact Quot.out_eq e.edge
    · rw [Sym2.eq_swap]
      exact Quot.out_eq e.edge

/-- Evaluation of `strictInterfacePairEquiv` on a strict pair `⟨(i, j), hij⟩`. -/
@[simp]
theorem strictInterfacePairEquiv_apply (n : ℕ)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    strictInterfacePairEquiv n p = ⟨s(p.1.1, p.1.2), Fin.ne_of_lt p.2⟩ :=
  rfl

/-- Evaluation of the inverse of `strictInterfacePairEquiv` on an interface point of `⊤`. -/
@[simp]
theorem strictInterfacePairEquiv_symm_apply (n : ℕ)
    (e : InterfacePoint (⊤ : SimpleGraph (Fin n))) :
    (strictInterfacePairEquiv n).symm e =
      if h : e.edge.out.1 < e.edge.out.2 then
        ⟨(e.edge.out.1, e.edge.out.2), h⟩
      else
        ⟨(e.edge.out.2, e.edge.out.1),
          lt_of_le_of_ne (not_lt.mp h) (edgePoint_out_ne e).symm⟩ :=
  rfl

/-- The number of unordered pairs `(i, j)` of `n` views with `i < j` is `Nat.choose n 2`. -/
theorem card_strict_interface_pairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = Nat.choose n 2 := by
  rw [Fintype.card_congr (strictInterfacePairEquiv n), card_interfacePoint_complete]

/-- For any sheaf of designs `F` and any finite open cover `{U₁, ..., Uₙ}` of an open view `U`,
a family of local designs `(sᵢ ∈ F(Uᵢ))` glues to a unique section `s ∈ F(U)` if and only if
the family is compatible on all pairwise overlaps `Uᵢ ⊓ Uⱼ`. -/
theorem sheaf_unique_gluing_iff_pairwise
    {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [Limits.HasLimitsOfSize.{w, w} C] [(forget C).ReflectsIsomorphisms]
    [Limits.PreservesLimitsOfSize.{w, w} (forget C)]
    {X : ArchitecturalSite.{w}} (F : TopCat.Sheaf C X)
    {n : ℕ} (U_cov : Fin n → Opens X) (U : Opens X) (hcover : ⨆ i, U_cov i = U)
    (sf : ∀ i : Fin n, ToType (F.1.obj (op (U_cov i)))) :
    (∃! s : ToType (F.1.obj (op U)),
        ∀ i : Fin n,
          F.1.map (homOfLE ((le_iSup U_cov i).trans hcover.le)).op s = sf i) ↔
      F.presheaf.IsCompatible U_cov sf := by
  constructor
  · rintro ⟨s, hs, _⟩ i j
    have hi :
        F.1.map (Opens.infLELeft (U_cov i) (U_cov j)).op (sf i) =
          F.1.map (homOfLE (inf_le_left.trans ((le_iSup U_cov i).trans hcover.le))).op s := by
      rw [← hs i, ← ConcreteCategory.comp_apply, ← F.1.map_comp, ← op_comp]
      rfl
    have hj :
        F.1.map (Opens.infLERight (U_cov i) (U_cov j)).op (sf j) =
          F.1.map (homOfLE (inf_le_right.trans ((le_iSup U_cov j).trans hcover.le))).op s := by
      rw [← hs j, ← ConcreteCategory.comp_apply, ← F.1.map_comp, ← op_comp]
      rfl
    exact hi.trans hj.symm
  · intro hcompat
    exact F.existsUnique_gluing' U_cov U
      (fun i => homOfLE ((le_iSup U_cov i).trans hcover.le)) hcover.ge sf hcompat

/-- For any sheaf of designs `F` and any finite open cover `{U₁, ..., Uₙ}` of an open view `U`,
unique gluing of local designs `(sᵢ ∈ F(Uᵢ))` is equivalent to pairwise agreement on the
`Nat.choose n 2` strict pairs `i < j`. -/
theorem sheaf_unique_gluing_iff_pairwise_lt
    {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [Limits.HasLimitsOfSize.{w, w} C] [(forget C).ReflectsIsomorphisms]
    [Limits.PreservesLimitsOfSize.{w, w} (forget C)]
    {X : ArchitecturalSite.{w}} (F : TopCat.Sheaf C X)
    {n : ℕ} (U_cov : Fin n → Opens X) (U : Opens X) (hcover : ⨆ i, U_cov i = U)
    (sf : ∀ i : Fin n, ToType (F.1.obj (op (U_cov i)))) :
    (∃! s : ToType (F.1.obj (op U)),
        ∀ i : Fin n,
          F.1.map (homOfLE ((le_iSup U_cov i).trans hcover.le)).op s = sf i) ↔
      ∀ i j : Fin n, i < j →
        F.1.map (Opens.infLELeft (U_cov i) (U_cov j)).op (sf i) =
          F.1.map (Opens.infLERight (U_cov i) (U_cov j)).op (sf j) :=
  (sheaf_unique_gluing_iff_pairwise F U_cov U hcover sf).trans
    (pairwise_compatibility_iff_lt F.presheaf U_cov sf)

private theorem sheaf_unique_gluing_iff_pairwise_lt_types
    {X : ArchitecturalSite.{w}} (F : TopCat.Sheaf (Type w) X)
    {n : ℕ} (U_cov : Fin n → Opens X) (U : Opens X) (hcover : ⨆ i, U_cov i = U)
    (sf : ∀ i : Fin n, F.1.obj (op (U_cov i))) :
    (∃! s : F.1.obj (op U),
        ∀ i : Fin n,
          F.1.map (homOfLE ((le_iSup U_cov i).trans hcover.le)).op s = sf i) ↔
      ∀ i j : Fin n, i < j →
        F.1.map (Opens.infLELeft (U_cov i) (U_cov j)).op (sf i) =
          F.1.map (Opens.infLERight (U_cov i) (U_cov j)).op (sf j) :=
  sheaf_unique_gluing_iff_pairwise_lt F U_cov U hcover sf

/-- Specialization of pairwise sufficiency for global consistency to `sectionDesignPresheaf X P`:
over any finite cover `{U₁, ..., Uₙ}` of a view `U`, local design sections glue uniquely if and
only if they agree on all `Nat.choose n 2` strict pairwise overlaps `i < j`. -/
theorem sectionDesignPresheaf_unique_gluing_iff_pairwise
    {X : ArchitecturalSite.{w}} (P : X → Type w)
    {n : ℕ} (U_cov : Fin n → Opens X) (U : Opens X) (hcover : ⨆ i, U_cov i = U)
    (sf : ∀ i : Fin n, (sectionDesignPresheaf X P).obj (op (U_cov i))) :
    (∃! s : (sectionDesignPresheaf X P).obj (op U),
        ∀ i : Fin n,
          (sectionDesignPresheaf X P).map
            (homOfLE ((le_iSup U_cov i).trans hcover.le)).op s = sf i) ↔
      ∀ i j : Fin n, i < j →
        (sectionDesignPresheaf X P).map (Opens.infLELeft (U_cov i) (U_cov j)).op (sf i) =
          (sectionDesignPresheaf X P).map (Opens.infLERight (U_cov i) (U_cov j)).op (sf j) :=
  sheaf_unique_gluing_iff_pairwise_lt_types (sectionDesignSheaf X P) U_cov U hcover sf

/-- Fixed-cover form of the Sheaf Consistency Theorem: for any design presheaf `F` and any fixed
cover `U_cov : Fin n → Opens X`, the opens-le-cover limit condition holds if and only if the
pairwise intersection limit condition holds. -/
theorem presheaf_fixed_cover_sheaf_iff_pairwise
    {C : Type u} [Category.{v} C] {X : ArchitecturalSite.{w}} (F : DesignPresheaf X C)
    {n : ℕ} (U_cov : Fin n → Opens X) :
    Nonempty
        (Limits.IsLimit
          (F.mapCone (TopCat.Presheaf.SheafCondition.opensLeCoverCocone U_cov).op)) ↔
      Nonempty (Limits.IsLimit (F.mapCone (CategoryTheory.Pairwise.cocone U_cov).op)) :=
  (F.isLimitOpensLeCoverEquivPairwise U_cov).nonempty_congr

private theorem map_op_hom_congr {X : ArchitecturalSite.{w}} (F : DesignPresheaf X (Type w))
    {A B : (Opens X)ᵒᵖ} (f g : A ⟶ B) (x : F.obj A) :
    F.map f x = F.map g x := by
  rw [Subsingleton.elim f g]

private theorem existsUnique_gluing_congr_cover
    {X : ArchitecturalSite.{w}} (F : DesignPresheaf X (Type w))
    {n : ℕ} (U_cov : Fin n → Opens X) (U : Opens X) (hcover : ⨆ i, U_cov i = U)
    (sf : ∀ i : Fin n, F.obj (op (U_cov i))) :
    (∃! s : F.obj (op U),
        ∀ i : Fin n,
          F.map (homOfLE ((le_iSup U_cov i).trans hcover.le)).op s = sf i) ↔
      ∃! s : F.obj (op (iSup U_cov)), F.IsGluing U_cov sf s := by
  let e : F.obj (op U) ≃ F.obj (op (iSup U_cov)) :=
    (F.mapIso (eqToIso hcover).op).toEquiv
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, huniq⟩
    refine ⟨e s, fun i => ?_, fun s' hs' => ?_⟩
    · dsimp [e]
      rw [← types_comp_apply (F.map (eqToIso hcover).op.hom) (F.map (Opens.leSupr U_cov i).op)]
      rw [← F.map_comp]
      rw [map_op_hom_congr F _ (homOfLE ((le_iSup U_cov i).trans hcover.le)).op]
      exact hs i
    · have hs'' : ∀ i : Fin n,
          F.map (homOfLE ((le_iSup U_cov i).trans hcover.le)).op (e.symm s') = sf i := by
        intro i
        dsimp [e]
        rw [← types_comp_apply (F.map (eqToIso hcover).op.inv) (F.map _)]
        rw [← F.map_comp]
        rw [map_op_hom_congr F _ (Opens.leSupr U_cov i).op]
        exact hs' i
      exact e.symm.injective ((huniq (e.symm s') hs'').trans (e.symm_apply_apply s).symm)
  · rintro ⟨s, hs, huniq⟩
    refine ⟨e.symm s, fun i => ?_, fun s' hs' => ?_⟩
    · dsimp [e]
      rw [← types_comp_apply (F.map (eqToIso hcover).op.inv) (F.map _)]
      rw [← F.map_comp]
      rw [map_op_hom_congr F _ (Opens.leSupr U_cov i).op]
      exact hs i
    · have hs'' : F.IsGluing U_cov sf (e s') := by
        intro i
        dsimp [e]
        rw [← types_comp_apply (F.map (eqToIso hcover).op.hom) (F.map (Opens.leSupr U_cov i).op)]
        rw [← F.map_comp]
        rw [map_op_hom_congr F _ (homOfLE ((le_iSup U_cov i).trans hcover.le)).op]
        exact hs' i
      exact e.injective ((huniq (e s') hs'').trans (e.apply_symm_apply s).symm)

/-- Fixed-cover unique gluing equivalence for `Type`-valued design presheaves: every compatible
family over a finite cover `{U₁, ..., Uₙ}` of `U` glues to a unique section in `F(U)` if and
only if `F` sends the pairwise intersection diagram of `{U₁, ..., Uₙ}` to a limit cone. -/
theorem presheaf_fixed_cover_unique_gluing_iff_pairwise
    {X : ArchitecturalSite.{w}} (F : DesignPresheaf X (Type w))
    {n : ℕ} (U_cov : Fin n → Opens X) (U : Opens X) (hcover : ⨆ i, U_cov i = U) :
    (∀ sf : ∀ i : Fin n, F.obj (op (U_cov i)),
        F.IsCompatible U_cov sf →
        ∃! s : F.obj (op U),
          ∀ i : Fin n,
            F.map (homOfLE ((le_iSup U_cov i).trans hcover.le)).op s = sf i) ↔
      Nonempty (Limits.IsLimit (F.mapCone (CategoryTheory.Pairwise.cocone U_cov).op)) := by
  simp_rw [existsUnique_gluing_congr_cover F U_cov U hcover,
    TopCat.Presheaf.isGluing_iff_pairwise]
  refine ⟨fun h => (Limits.Types.isLimit_iff _).mpr fun s hs => ?_,
    fun h sf hcompat => (Limits.Types.isLimit_iff _).mp h _ hcompat.sectionPairwise.2⟩
  obtain ⟨gl, hgl, huniq⟩ := h (fun i => s (op (Pairwise.single i))) fun i j =>
    (hs (op (Pairwise.Hom.left i j))).trans (hs (op (Pairwise.Hom.right i j))).symm
  refine ⟨gl, ?_, ?_⟩
  · rintro (i | ⟨i, j⟩)
    · exact hgl (op (Pairwise.single i))
    · exact (hgl (op (Pairwise.pair i j))).trans (hs (op (Pairwise.Hom.left i j)))
  · intro y hy
    refine huniq y ?_
    rintro (i | ⟨i, j⟩)
    · exact hy (op (Pairwise.single i))
    · exact (hy (op (Pairwise.pair i j))).trans (hs (op (Pairwise.Hom.left i j))).symm

/-- Unique determination of global designs (concrete-category form): for any sheaf of designs `F`
over an architectural site `X` and any open cover `{Uᵢ}_{i ∈ ι}` of `X`, every compatible family
of local designs `(sᵢ ∈ F(Uᵢ))_{i ∈ ι}` glues to a unique global section `s ∈ F(X)` restricting
to `sᵢ` on each `Uᵢ`. -/
theorem unique_global_design
    {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [Limits.HasLimitsOfSize.{w, w} C] [(forget C).ReflectsIsomorphisms]
    [Limits.PreservesLimitsOfSize.{w, w} (forget C)]
    {X : ArchitecturalSite.{w}} (F : TopCat.Sheaf C X)
    {ι : Type*} (U : ι → Opens X) (hcover : iSup U = ⊤)
    (sf : ∀ i : ι, ToType (F.1.obj (op (U i))))
    (hcompat : F.presheaf.IsCompatible U sf) :
    ∃! s : ToType (F.1.obj (op ⊤)),
      ∀ i : ι, F.1.map (homOfLE le_top).op s = sf i :=
  F.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hcover.ge sf hcompat

/-- Unique determination of global designs (`Type`-valued form): for any `Type`-valued sheaf of
designs `F` over an architectural site `X` and any open cover `{Uᵢ}_{i ∈ ι}` of `X`, every
compatible family `(sᵢ ∈ F(Uᵢ))_{i ∈ ι}` glues to a unique global section `s ∈ F(X)`. -/
theorem unique_global_design_types
    {X : ArchitecturalSite.{w}} (F : TopCat.Sheaf (Type w) X)
    {ι : Type*} (U : ι → Opens X) (hcover : iSup U = ⊤)
    (sf : ∀ i : ι, F.1.obj (op (U i))) (hcompat : F.presheaf.IsCompatible U sf) :
    ∃! s : F.1.obj (op ⊤), ∀ i : ι, F.1.map (homOfLE le_top).op s = sf i :=
  unique_global_design F U hcover sf hcompat

/-- Unique determination of global designs for `sectionDesignPresheaf X P` over any open cover of
an architectural site `X`. -/
theorem sectionDesignPresheaf_unique_global_design
    {X : ArchitecturalSite.{w}} (P : X → Type w)
    {ι : Type*} (U : ι → Opens X) (hcover : iSup U = ⊤)
    (sf : ∀ i : ι, (sectionDesignPresheaf X P).obj (op (U i)))
    (hcompat : (sectionDesignPresheaf X P).IsCompatible U sf) :
    ∃! s : (sectionDesignPresheaf X P).obj (op ⊤),
      ∀ i : ι, (sectionDesignPresheaf X P).map (homOfLE le_top).op s = sf i :=
  unique_global_design_types (sectionDesignSheaf X P) U hcover sf hcompat

/-- Functorial inheritance of consistency: if `F` is a sheaf of designs over an architectural
site `X` and `P : C ⥤ D` preserves limits of size `(w, w)`, then the composite presheaf `F.1 ⋙ P`
is again a sheaf and satisfies the pairwise intersection consistency condition. -/
theorem functorial_inheritance_of_consistency
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {X : ArchitecturalSite.{w}} (F : TopCat.Sheaf C X) (P : C ⥤ D)
    [Limits.PreservesLimitsOfSize.{w, w} P] :
    TopCat.Presheaf.IsSheaf (F.1 ⋙ P) ∧
      TopCat.Presheaf.IsSheafPairwiseIntersections (F.1 ⋙ P) :=
  ⟨compositionality_sheaf F.1 F.2 P, compositionality_pairwise F.1 F.2 P⟩

/-- Functorial inheritance of unique global determination: if `F` is a sheaf of designs over `X`
and `P : C ⥤ D` preserves limits, then any compatible family of derived properties in
`(F.1 ⋙ P)(Uᵢ)` over an open cover `{Uᵢ}_{i ∈ ι}` of `X` glues to a unique global derived
property in `(F.1 ⋙ P)(X)`. -/
theorem functorial_inheritance_unique_global_design
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {FD : D → D → Type*} {CD : D → Type*}
    [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory D FD]
    [Limits.HasLimitsOfSize.{w, w} D] [(forget D).ReflectsIsomorphisms]
    [Limits.PreservesLimitsOfSize.{w, w} (forget D)]
    {X : ArchitecturalSite.{w}} (F : TopCat.Sheaf C X) (P : C ⥤ D)
    [Limits.PreservesLimitsOfSize.{w, w} P]
    {ι : Type*} (U : ι → Opens X) (hcover : iSup U = ⊤)
    (sf : ∀ i : ι, ToType ((F.1 ⋙ P).obj (op (U i))))
    (hcompat : (compositionalitySheaf F P).presheaf.IsCompatible U sf) :
    ∃! s : ToType ((F.1 ⋙ P).obj (op ⊤)),
      ∀ i : ι, (F.1 ⋙ P).map (homOfLE le_top).op s = sf i :=
  unique_global_design (compositionalitySheaf F P) U hcover sf hcompat

/-- Machine-checkable consistency certification: bundles the general Sheaf Consistency Theorem,
unique determination of global designs over covers of `X`, functorial inheritance of consistency
along limit-preserving functors, and the worked three-view consistency theorem in Lean with
standard axioms. -/
theorem machine_checkable_consistency_certification :
    (∀ {C : Type u} [Category.{v} C] {X : ArchitecturalSite.{w}} (F : DesignPresheaf X C),
      F.IsSheaf ↔ F.IsSheafPairwiseIntersections)
    ∧ (∀ {X : ArchitecturalSite.{w}} (F : TopCat.Sheaf (Type w) X)
        {ι : Type*} (U : ι → Opens X), iSup U = ⊤ →
        ∀ sf : ∀ i : ι, F.1.obj (op (U i)),
          F.presheaf.IsCompatible U sf →
          ∃! s : F.1.obj (op ⊤), ∀ i : ι, F.1.map (homOfLE le_top).op s = sf i)
    ∧ (∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
        {X : ArchitecturalSite.{w}} (F : TopCat.Sheaf C X) (P : C ⥤ D)
        [Limits.PreservesLimitsOfSize.{w, w} P],
        TopCat.Presheaf.IsSheaf (F.1 ⋙ P) ∧
          TopCat.Presheaf.IsSheafPairwiseIntersections (F.1 ⋙ P))
    ∧ (designPresheaf.IsSheaf
        ∧ (designPresheaf.IsSheaf ↔ designPresheaf.IsSheafPairwiseIntersections)
        ∧ (∀ (sf : (i : ViewIndex) → designPresheaf.obj (op (viewFamily i))),
             designPresheaf.IsCompatible viewFamily sf →
             ∃! s : designPresheaf.obj (op (iSup viewFamily)),
               designPresheaf.IsGluing viewFamily sf s)) :=
  ⟨fun F => sheaf_consistency F,
   fun {_} F {_} U hcover sf hcompat => unique_global_design_types F U hcover sf hcompat,
   fun F P => functorial_inheritance_of_consistency F P,
   three_view_main⟩

/-- Concrete intended-domain witness for `unique_global_design_types`: on the three-view
architectural site `Site`, the pairwise compatible local designs `(2, 1)`, `(1, 4)`, and `(2, 4)`
over `viewFamily` determine a unique global section over `⊤` with coordinates `(2, 1, 4)`. -/
theorem threeView_unique_global_design_witness :
    let sf := threeViewSectionFamily (2, 1) (1, 4) (2, 4)
    ∃! s : designSheaf.1.obj (op ⊤),
      (∀ i : ViewIndex, designSheaf.1.map (homOfLE le_top).op s = sf i) ∧
      globalSectionEquiv s = (2, 1, 4) := by
  have hcompat :
      designSheaf.presheaf.IsCompatible viewFamily (threeViewSectionFamily (2, 1) (1, 4) (2, 4)) :=
    threeViewSectionFamily_isCompatible (2, 1) (1, 4) (2, 4) rfl rfl rfl
  obtain ⟨s, hs, huniq⟩ :=
    unique_global_design_types designSheaf viewFamily viewFamily_covers
      (threeViewSectionFamily (2, 1) (1, 4) (2, 4)) hcompat
  have hglob : globalSectionEquiv s = (2, 1, 4) := by
    have hE := congrArg electricalSectionEquiv (hs .elec)
    have hT := congrArg thermalSectionEquiv (hs .therm)
    simp only [designSheaf_val, threeViewSectionFamily_elec, threeViewSectionFamily_therm,
      Equiv.apply_symm_apply] at hE hT
    have h0 : s ⟨0, trivial⟩ = (2 : Fin 4) := congrArg Prod.fst hE
    have h1 : s ⟨1, trivial⟩ = (1 : Fin 3) := congrArg Prod.snd hE
    have h2 : s ⟨2, trivial⟩ = (4 : Fin 5) := congrArg Prod.snd hT
    exact Prod.ext h0 (Prod.ext h1 h2)
  exact ⟨s, ⟨hs, hglob⟩, fun s' ⟨hs', _⟩ => huniq s' hs'⟩

/-- Concrete intended-domain witness for `functorial_inheritance_of_consistency`: postcomposing
`designSheaf` with the limit-preserving identity property functor `𝟭 Type` yields a sheaf
satisfying the pairwise intersection consistency condition. -/
theorem threeView_functorial_inheritance_witness :
    TopCat.Presheaf.IsSheaf (designSheaf.1 ⋙ 𝟭 Type) ∧
      TopCat.Presheaf.IsSheafPairwiseIntersections (designSheaf.1 ⋙ 𝟭 Type) :=
  functorial_inheritance_of_consistency designSheaf (𝟭 Type)

end Papers.arxiv_2605_08609
