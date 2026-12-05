module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "The factorization
   system of a radical on a homological category", arXiv:2607.23105,
   https://arxiv.org/abs/2607.23105. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.MorphismProperty.OrthogonalFactorization
public import PaperLib.CategoryTheory.MorphismProperty.UniqueLifting
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Subobject.WellPowered
public import Papers.arxiv_2607_23105.Defs

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Transport of Orthogonal Factorization Systems Along Functors and Adjunctions

This module formalizes Section 2 (Theorems 2.1, 2.3, 2.6, Corollaries 2.2, 2.4, Proposition 2.5,
Lemma 2.7, and Equation (2.6)) of Dali Zangurashvili's paper *The factorization system of a radical
on a homological category* (`arXiv:2607.23105`).

Given an orthogonal factorization system `(E, M)` on a category `D` and a functor `I : C ⥤ D`, we
establish criteria under which `(E.inverseImage I, (E.inverseImage I).urlp)` forms an orthogonal
factorization system on `C`, and characterize the transported right class in the fibered,
semi-left-exact reflective, and general pullback-cancellation settings.

## Main declarations
- `Papers.arxiv_2607_23105.isOrthogonalFactorization_of_sliceRightAdjoint_full` (Theorem 2.1)
- `Papers.arxiv_2607_23105.isOrthogonalFactorization_of_isFibered`,
  `Papers.arxiv_2607_23105.mem_urlp_inverseImage_iff_isCartesian_of_isFibered` (Corollary 2.2)
- `Papers.arxiv_2607_23105.inverseImage_eq_ullp_strictMap`,
  `Papers.arxiv_2607_23105.inverseImage_eq_ullp_map`,
  `Papers.arxiv_2607_23105.urlp_inverseImage_eq_urlp_ullp_map` (Equation (2.6))
- `Papers.arxiv_2607_23105.isOrthogonalFactorization_of_adjunction_sliceRightAdjoint_full`
  (Theorem 2.3)
- `Papers.arxiv_2607_23105.isSemiLeftExact_iff_forall_sliceRightAdjoint_full_faithful`
  (equivalence of semi-left-exact and admissible reflections)
- `Papers.arxiv_2607_23105.isOrthogonalFactorization_of_isSemiLeftExact` (Corollary 2.4)
- `Papers.arxiv_2607_23105.mem_urlp_ullp_of_isTrivialCovering`,
  `Papers.arxiv_2607_23105.mem_urlp_ullp_iff_isTrivialCovering_of_isSemiLeftExact`
  (Proposition 2.5)
- `Papers.arxiv_2607_23105.isOrthogonalFactorization_of_complete_wellPowered` (Theorem 2.6)
- `Papers.arxiv_2607_23105.urlp_le_right_of_left_le`,
  `Papers.arxiv_2607_23105.mem_urlp_iff_isIso_pullback` (Lemma 2.7)

## Source correspondence
- `Factorization_system.tex` Section 2 (lines 96--216): Theorem 2.1,
  Corollary 2.2, Equation (2.6), Theorem 2.3, semi-left-exact/admissible equivalence (line 175),
  Corollary 2.4, Proposition 2.5, Theorem 2.6, and
  Lemma 2.7.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_23105

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

universe w v₁ v₂ u₁ u₂

section SliceAdjunctionTransport

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

private lemma isIso_of_isIso_over_left {X : C} {a b : Over X} (f : a ⟶ b) [IsIso f.left] :
    IsIso f := by
  let e : a ≅ b := Over.isoMk (asIso f.left) (by simp)
  have he : f = e.hom := by
    ext
    simp [e]
  rw [he]
  infer_instance

private lemma isStableUnderRetracts_inverseImage {I : C ⥤ D} {W : MorphismProperty D}
    [W.IsStableUnderRetracts] : (W.inverseImage I).IsStableUnderRetracts where
  of_retract {X Y A B f g} hret hg := by
    have hmap : RetractArrow (I.map f) (I.map g) :=
      { i := Arrow.homMk (I.map hret.i.left) (I.map hret.i.right)
          (by
            dsimp only [Arrow.mk_hom]
            rw [← I.map_comp, ← I.map_comp, hret.i_w])
        r := Arrow.homMk (I.map hret.r.left) (I.map hret.r.right)
          (by
            dsimp only [Arrow.mk_hom]
            rw [← I.map_comp, ← I.map_comp, hret.r_w])
        retract := by
          ext
          · simp [← I.map_comp, hret.retract_left]
          · simp [← I.map_comp, hret.retract_right] }
    exact W.of_retract hmap hg

private lemma mem_urlp_inverseImage_of_sliceRightAdjoint {I : C ⥤ D}
    {E M : MorphismProperty D} [IsOrthogonalFactorization E M]
    {X : C} {H_X : Over (I.obj X) ⥤ Over X} (adjX : Over.post (X := X) I ⊣ H_X)
    {Z : D} (m : Z ⟶ I.obj X) (hm : M m) :
    (E.inverseImage I).urlp (H_X.obj (Over.mk m)).hom := by
  set P : Over X := H_X.obj (Over.mk m)
  intro U V i hi
  rw [hasUniqueLiftingProperty_iff]
  intro u v huv
  have hlift : HasUniqueLiftingProperty (I.map i) m :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem (I.map i) m hi hm
  let uOver : Over.mk (i ≫ v) ⟶ P := Over.homMk u huv
  let iOver : Over.mk (i ≫ v) ⟶ Over.mk v := Over.homMk i rfl
  let uBar : (Over.post (X := X) I).obj (Over.mk (i ≫ v)) ⟶ Over.mk m :=
    (adjX.homEquiv (Over.mk (i ≫ v)) (Over.mk m)).symm uOver
  have huBar_w : uBar.left ≫ m = I.map i ≫ I.map v := by
    simpa [uBar, Functor.map_comp] using Over.w uBar
  obtain ⟨dBar, ⟨hdBar₁, hdBar₂⟩, hdBar_uniq⟩ :=
    (hasUniqueLiftingProperty_iff (I.map i) m).mp hlift huBar_w
  let dBarOver : (Over.post (X := X) I).obj (Over.mk v) ⟶ Over.mk m :=
    Over.homMk dBar hdBar₂
  let dOver : Over.mk v ⟶ P := adjX.homEquiv (Over.mk v) (Over.mk m) dBarOver
  refine ⟨dOver.left, ⟨?_, Over.w dOver⟩, fun d ⟨hd₁, hd₂⟩ ↦ ?_⟩
  · have hcomp : iOver ≫ dOver = uOver := by
      apply (adjX.homEquiv (Over.mk (i ≫ v)) (Over.mk m)).symm.injective
      rw [adjX.homEquiv_naturality_left_symm]
      ext
      simpa [dOver, dBarOver, iOver, uBar] using hdBar₁
    exact congrArg CommaMorphism.left hcomp
  · let d'Over : Over.mk v ⟶ P := Over.homMk d hd₂
    have hcomp' : iOver ≫ d'Over = uOver := by
      ext
      exact hd₁
    let d'BarOver : (Over.post (X := X) I).obj (Over.mk v) ⟶ Over.mk m :=
      (adjX.homEquiv (Over.mk v) (Over.mk m)).symm d'Over
    have hd'Bar₁ : I.map i ≫ d'BarOver.left = uBar.left := by
      have h := congrArg (adjX.homEquiv (Over.mk (i ≫ v)) (Over.mk m)).symm hcomp'
      rw [adjX.homEquiv_naturality_left_symm] at h
      exact congrArg CommaMorphism.left h
    have hd'Bar₂ : d'BarOver.left ≫ m = I.map v := Over.w d'BarOver
    have heq_left : d'BarOver.left = dBar := hdBar_uniq d'BarOver.left ⟨hd'Bar₁, hd'Bar₂⟩
    have heq_bar : d'BarOver = dBarOver := by
      ext
      exact heq_left
    have heq_over : d'Over = dOver := by
      apply (adjX.homEquiv (Over.mk v) (Over.mk m)).symm.injective
      simpa [dOver] using heq_bar
    exact congrArg CommaMorphism.left heq_over

private noncomputable def sliceFactorizationData {I : C ⥤ D}
    {E M : MorphismProperty D} [IsOrthogonalFactorization E M]
    {A X : C} (f : A ⟶ X) {H_X : Over (I.obj X) ⥤ Over X}
    (adjX : Over.post (X := X) I ⊣ H_X) [H_X.Full]
    (d : MapFactorizationData E M (I.map f)) :
    MapFactorizationData (E.inverseImage I) (E.inverseImage I).urlp f :=
  let iOver : (Over.post (X := X) I).obj (Over.mk f) ⟶ Over.mk d.p :=
    Over.homMk d.i d.fac
  let eOver : Over.mk f ⟶ H_X.obj (Over.mk d.p) :=
    adjX.homEquiv (Over.mk f) (Over.mk d.p) iOver
  { Z := (H_X.obj (Over.mk d.p)).left
    i := eOver.left
    p := (H_X.obj (Over.mk d.p)).hom
    hi := by
      have : E.IsStableUnderRetracts := IsOrthogonalFactorization.isStableUnderRetracts_left E M
      have hcomp : (Over.post (X := X) I).map eOver ≫ adjX.counit.app (Over.mk d.p) = iOver := by
        simpa [eOver] using (adjX.homEquiv_counit (Over.mk f) (Over.mk d.p) eOver).symm.trans
          ((adjX.homEquiv (Over.mk f) (Over.mk d.p)).symm_apply_apply iOver)
      have hcomp_left : I.map eOver.left ≫ (adjX.counit.app (Over.mk d.p)).left = d.i :=
        congrArg CommaMorphism.left hcomp
      let sm : SplitMono (adjX.counit.app (Over.mk d.p)) :=
        adjX.counitSplitMonoOfRFull (Over.mk d.p)
      have hret_left : (adjX.counit.app (Over.mk d.p)).left ≫ sm.retraction.left =
          𝟙 (I.obj (H_X.obj (Over.mk d.p)).left) :=
        congrArg CommaMorphism.left sm.id
      have hret : RetractArrow (I.map eOver.left) d.i :=
        { i := Arrow.homMk (𝟙 (I.obj A)) (adjX.counit.app (Over.mk d.p)).left
            (by simpa using hcomp_left.symm)
          r := Arrow.homMk (𝟙 (I.obj A)) sm.retraction.left
            (by
              dsimp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
              rw [Category.id_comp, ← hcomp_left, Category.assoc, hret_left, Category.comp_id])
          retract := by
            ext
            · simp
            · exact hret_left }
      exact E.of_retract hret d.hi
    hp := mem_urlp_inverseImage_of_sliceRightAdjoint adjX d.p d.hp
    fac := Over.w eOver }

/-- **Theorem 2.1**: If `(E, M)` is an orthogonal factorization system on `D`
and for every `X : C` the induced slice functor `Over.post (X := X) I : Over X ⥤ Over (I.obj X)`
admits a full right adjoint `H_slice X`, then `(E.inverseImage I, (E.inverseImage I).urlp)` is an
orthogonal factorization system on `C`. -/
theorem isOrthogonalFactorization_of_sliceRightAdjoint_full
    (I : C ⥤ D) (E M : MorphismProperty D) [IsOrthogonalFactorization E M]
    (H_slice : ∀ X : C, Over (I.obj X) ⥤ Over X)
    (adj : ∀ X : C, Over.post (X := X) I ⊣ H_slice X)
    (hfull : ∀ X : C, (H_slice X).Full) :
    IsOrthogonalFactorization (E.inverseImage I) (E.inverseImage I).urlp := by
  have : E.IsStableUnderRetracts := IsOrthogonalFactorization.isStableUnderRetracts_left E M
  have : (E.inverseImage I).IsStableUnderRetracts := isStableUnderRetracts_inverseImage
  have : HasFactorization (E.inverseImage I) (E.inverseImage I).urlp :=
    { nonempty_mapFactorizationData := fun {A X} f ↦ by
        have := hfull X
        exact ⟨sliceFactorizationData f (adj X) (factorizationData E M (I.map f))⟩ }
  exact IsOrthogonalFactorization.mk' (E.inverseImage I) (E.inverseImage I).urlp
    fun _ _ hi hp ↦ mem_urlp_iff.mp hp _ hi

end SliceAdjunctionTransport

section FiberedTransport

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

private noncomputable def fiberedSliceRightAdjoint (I : C ⥤ D) [I.IsFibered] (X : C) :
    Over (I.obj X) ⥤ Over X where
  obj g := Over.mk (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom)
  map {g₁ g₂} u :=
    Over.homMk
      (Functor.IsStronglyCartesian.map I g₂.hom
        (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g₂.hom)
        u.w.symm (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g₁.hom))
      (Functor.IsStronglyCartesian.fac I g₂.hom
        (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g₂.hom)
        u.w.symm (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g₁.hom))
  map_id g := by
    ext
    dsimp
    exact Functor.IsStronglyCartesian.map_self I g.hom
      (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom)
  map_comp {g₁ g₂ g₃} u v := by
    ext
    dsimp
    exact (Functor.IsStronglyCartesian.map_comp_map I g₃.hom
      (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g₃.hom)
      v.w.symm u.w.symm
      (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g₂.hom)
      (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g₁.hom)).symm

private lemma isHomLift_comp_eqToHom_of_isFibered (I : C ⥤ D) {a b : C} {R : D}
    (h : I.obj b = R) (w : a ⟶ b) :
    I.IsHomLift (I.map w ≫ eqToHom h) w :=
  IsHomLift.of_fac I (I.map w ≫ eqToHom h) w rfl h (by simp)

private noncomputable def fiberedSliceAdjunction (I : C ⥤ D) [I.IsFibered] (X : C) :
    Over.post (X := X) I ⊣ fiberedSliceRightAdjoint I X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun a g ↦
        { toFun := fun v ↦
            have : I.IsHomLift ((Over.post (X := X) I).obj a).hom a.hom :=
              IsHomLift.map I a.hom
            Over.homMk
              (Functor.IsStronglyCartesian.map I g.hom
                (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom)
                v.w.symm a.hom)
              (Functor.IsStronglyCartesian.fac I g.hom
                (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom)
                v.w.symm a.hom)
          invFun := fun w ↦
            let wl : a.left ⟶ Functor.IsPreFibered.pullbackObj (p := I) (a := X) rfl g.hom :=
              w.left
            Over.homMk
              (I.map wl ≫
                eqToHom (Functor.IsPreFibered.pullbackObj_proj (p := I) (a := X) rfl g.hom))
              (by
                have hfac :
                    eqToHom (Functor.IsPreFibered.pullbackObj_proj (p := I) (a := X) rfl g.hom) ≫
                      g.hom =
                    I.map (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom) := by
                  simpa using
                    (IsHomLift.fac' I g.hom
                      (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom)).symm
                have hw : wl ≫
                    Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom = a.hom :=
                  Over.w w
                change (I.map wl ≫ _) ≫ g.hom = I.map a.hom
                rw [Category.assoc, hfac, ← I.map_comp, hw])
          left_inv := fun v ↦ by
            have : I.IsHomLift ((Over.post (X := X) I).obj a).hom a.hom :=
              IsHomLift.map I a.hom
            ext
            change I.map (Functor.IsStronglyCartesian.map I g.hom
              (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom)
              v.w.symm a.hom) ≫
              eqToHom (Functor.IsPreFibered.pullbackObj_proj (p := I) (a := X) rfl g.hom) = v.left
            simpa using
              (IsHomLift.fac I v.left
                (Functor.IsStronglyCartesian.map I g.hom
                  (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom)
                  v.w.symm a.hom)).symm
          right_inv := fun w ↦ by
            have : I.IsHomLift ((Over.post (X := X) I).obj a).hom a.hom :=
              IsHomLift.map I a.hom
            let wl : a.left ⟶ Functor.IsPreFibered.pullbackObj (p := I) (a := X) rfl g.hom :=
              w.left
            ext
            have : I.IsHomLift (I.map wl ≫
                eqToHom (Functor.IsPreFibered.pullbackObj_proj (p := I) (a := X) rfl g.hom))
                wl :=
              isHomLift_comp_eqToHom_of_isFibered I
                (Functor.IsPreFibered.pullbackObj_proj (p := I) (a := X) rfl g.hom) wl
            have hfac_w : I.map a.hom = (I.map wl ≫
                eqToHom (Functor.IsPreFibered.pullbackObj_proj (p := I) (a := X) rfl g.hom)) ≫
                g.hom := by
              have hfac :
                  eqToHom (Functor.IsPreFibered.pullbackObj_proj (p := I) (a := X) rfl g.hom) ≫
                    g.hom =
                  I.map (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom) := by
                simpa using
                  (IsHomLift.fac' I g.hom
                    (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom)).symm
              have hw : wl ≫
                  Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom = a.hom :=
                Over.w w
              rw [Category.assoc, hfac, ← I.map_comp, hw]
            symm
            exact Functor.IsStronglyCartesian.map_uniq I g.hom
              (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom)
              hfac_w a.hom wl (Over.w w) }
      homEquiv_naturality_left_symm := fun {a' a g} f w ↦ by
        let wl : a.left ⟶ Functor.IsPreFibered.pullbackObj (p := I) (a := X) rfl g.hom := w.left
        ext
        change I.map (f.left ≫ wl) ≫
            eqToHom (Functor.IsPreFibered.pullbackObj_proj (p := I) (a := X) rfl g.hom) =
          I.map f.left ≫ I.map wl ≫
            eqToHom (Functor.IsPreFibered.pullbackObj_proj (p := I) (a := X) rfl g.hom)
        rw [I.map_comp, Category.assoc]
      homEquiv_naturality_right := fun {a g g'} v u ↦ by
        have : I.IsHomLift ((Over.post (X := X) I).obj a).hom a.hom :=
          IsHomLift.map I a.hom
        ext
        dsimp
        exact (Functor.IsStronglyCartesian.map_comp_map I g'.hom
          (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g'.hom)
          u.w.symm v.w.symm
          (Functor.IsPreFibered.pullbackMap (p := I) (a := X) rfl g.hom)
          a.hom).symm }

private lemma fiberedSliceRightAdjoint_full (I : C ⥤ D) [I.IsFibered] (X : C) :
    (fiberedSliceRightAdjoint I X).Full := by
  have hiso : ∀ g : Over (I.obj X), IsIso ((fiberedSliceAdjunction I X).counit.app g) := fun g ↦ by
    have : IsIso ((fiberedSliceAdjunction I X).counit.app g).left := by
      change IsIso (I.map (𝟙 _) ≫
        eqToHom (Functor.IsPreFibered.pullbackObj_proj (p := I) (a := X) rfl g.hom))
      rw [I.map_id, Category.id_comp]
      infer_instance
    exact isIso_of_isIso_over_left _
  have : IsIso (fiberedSliceAdjunction I X).counit := NatIso.isIso_of_isIso_app _
  exact (fiberedSliceAdjunction I X).fullyFaithfulROfIsIsoCounit.full

private lemma isCartesian_of_isIso (I : C ⥤ D) {a b : C} (e : a ⟶ b) [IsIso e] :
    I.IsCartesian (I.map e) e where
  universal_property {a'} φ' hφ' := by
    refine ⟨φ' ≫ inv e, ⟨?_, by simp⟩, fun χ ⟨_, hχ⟩ ↦ ?_⟩
    · refine IsHomLift.of_fac' I (𝟙 (I.obj a)) (φ' ≫ inv e)
        (IsHomLift.domain_eq I (I.map e) φ') rfl ?_
      have hfac := IsHomLift.fac' I (I.map e) φ'
      simp only [Functor.map_comp, Functor.map_inv, eqToHom_refl, Category.comp_id] at hfac ⊢
      rw [hfac, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · rw [← cancel_mono e, hχ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private lemma isCartesian_map_of_isCartesian (I : C ⥤ D) {R S : D} (m : R ⟶ S) {a b : C}
    (φ : a ⟶ b) [I.IsCartesian m φ] : I.IsCartesian (I.map φ) φ := by
  subst_hom_lift I m φ
  infer_instance

/-- **Corollary 2.2 (part 1)**: If `I : C ⥤ D` is a fibration and `(E, M)` is
an orthogonal factorization system on `D`, then `(E.inverseImage I, (E.inverseImage I).urlp)` is
an orthogonal factorization system on `C`. -/
theorem isOrthogonalFactorization_of_isFibered
    (I : C ⥤ D) [I.IsFibered] (E M : MorphismProperty D) [IsOrthogonalFactorization E M] :
    IsOrthogonalFactorization (E.inverseImage I) (E.inverseImage I).urlp :=
  isOrthogonalFactorization_of_sliceRightAdjoint_full I E M
    (fiberedSliceRightAdjoint I) (fiberedSliceAdjunction I) (fiberedSliceRightAdjoint_full I)

/-- **Corollary 2.2 (part 2)**: When `I : C ⥤ D` is a fibration and `(E, M)`
is an orthogonal factorization system on `D`, a morphism `f : A ⟶ B` in `C` belongs to
`(E.inverseImage I).urlp` if and only if `f` is `I`-Cartesian over `I.map f` and `M (I.map f)`. -/
theorem mem_urlp_inverseImage_iff_isCartesian_of_isFibered
    (I : C ⥤ D) [I.IsFibered] (E M : MorphismProperty D) [IsOrthogonalFactorization E M]
    {A B : C} (f : A ⟶ B) :
    (E.inverseImage I).urlp f ↔ I.IsCartesian (I.map f) f ∧ M (I.map f) := by
  have : IsOrthogonalFactorization (E.inverseImage I) (E.inverseImage I).urlp :=
    isOrthogonalFactorization_of_isFibered I E M
  have : M.RespectsIso := IsOrthogonalFactorization.respectsIso_right E M
  constructor
  · intro hf
    have : (fiberedSliceRightAdjoint I B).Full := fiberedSliceRightAdjoint_full I B
    let d := factorizationData E M (I.map f)
    let df := sliceFactorizationData f (fiberedSliceAdjunction I B) d
    have hiso_i : IsIso df.i := (df.mem_right_iff_isIso_i).mp hf
    let p : Functor.IsPreFibered.pullbackObj (p := I) (a := B) rfl d.p ⟶ B :=
      Functor.IsPreFibered.pullbackMap (p := I) (a := B) rfl d.p
    let i : A ⟶ Functor.IsPreFibered.pullbackObj (p := I) (a := B) rfl d.p := df.i
    have hi_iso : IsIso i := hiso_i
    have hfac_ip : i ≫ p = f := df.fac
    have hp_cart : I.IsCartesian d.p p :=
      Functor.IsPreFibered.pullbackMap.IsCartesian (p := I) (a := B) rfl d.p
    have hp_cart' : I.IsCartesian (I.map p) p := isCartesian_map_of_isCartesian I d.p p
    have hi_cart : I.IsCartesian (I.map i) i := isCartesian_of_isIso I i
    have hf_cart : I.IsCartesian (I.map f) f := by
      rw [← hfac_ip, I.map_comp]
      exact Functor.IsFibered.comp (I.map i) (I.map p) i p
    have hM_f : M (I.map f) := by
      have hfac_p : I.map p =
          eqToHom (Functor.IsPreFibered.pullbackObj_proj (p := I) (a := B) rfl d.p) ≫ d.p := by
        simpa using IsHomLift.fac' I d.p p
      rw [← hfac_ip, I.map_comp, hfac_p, ← Category.assoc]
      exact (M.cancel_left_of_respectsIso
        (I.map i ≫ eqToHom (Functor.IsPreFibered.pullbackObj_proj (p := I) (a := B) rfl d.p))
        d.p).mpr d.hp
    exact ⟨hf_cart, hM_f⟩
  · rintro ⟨hcart, hM⟩
    set P : Over B := (fiberedSliceRightAdjoint I B).obj (Over.mk (I.map f))
    have hP_urlp : (E.inverseImage I).urlp P.hom :=
      mem_urlp_inverseImage_of_sliceRightAdjoint (fiberedSliceAdjunction I B) (I.map f) hM
    have : I.IsCartesian (I.map f) P.hom :=
      Functor.IsPreFibered.pullbackMap.IsCartesian (p := I) (a := B) rfl (I.map f)
    let e : A ≅ P.left := Functor.IsCartesian.domainUniqueUpToIso I (I.map f) P.hom f
    have he_w : e.hom ≫ P.hom = f := Functor.IsCartesian.fac I (I.map f) P.hom f
    have : (E.inverseImage I).urlp.RespectsIso :=
      IsOrthogonalFactorization.respectsIso_right (E.inverseImage I) (E.inverseImage I).urlp
    rw [← he_w]
    exact ((E.inverseImage I).urlp.cancel_left_of_respectsIso e.hom P.hom).mpr hP_urlp

end FiberedTransport

section AdjunctionAndSemiLeftExact

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {I : C ⥤ D} {H : D ⥤ C}

/-- **Equation (2.6) (strict image form)**: Under an adjunction `adj : I ⊣ H` and
an orthogonal factorization system `(E, M)` on `D`, `E.inverseImage I = (M.strictMap H).ullp`. -/
theorem inverseImage_eq_ullp_strictMap {E M : MorphismProperty D}
    [IsOrthogonalFactorization E M] (adj : I ⊣ H) :
    E.inverseImage I = (M.strictMap H).ullp := by
  rw [adj.ullp_strictMap M, ullp_eq_of_isOrthogonalFactorization E M]

/-- **Equation (2.6) (isomorphism-closed image form)**: Under an adjunction
`adj : I ⊣ H` and an orthogonal factorization system `(E, M)` on `D`,
`E.inverseImage I = (M.map H).ullp`. -/
theorem inverseImage_eq_ullp_map {E M : MorphismProperty D}
    [IsOrthogonalFactorization E M] (adj : I ⊣ H) :
    E.inverseImage I = (M.map H).ullp := by
  rw [adj.ullp_map M, ullp_eq_of_isOrthogonalFactorization E M]

/-- **Equation (2.6)**: Under an adjunction `adj : I ⊣ H` and an orthogonal
factorization system `(E, M)` on `D`, `(E.inverseImage I).urlp = (M.map H).ullp.urlp`. -/
theorem urlp_inverseImage_eq_urlp_ullp_map {E M : MorphismProperty D}
    [IsOrthogonalFactorization E M] (adj : I ⊣ H) :
    (E.inverseImage I).urlp = (M.map H).ullp.urlp := by
  rw [inverseImage_eq_ullp_map (E := E) (M := M) adj]

/-- **Theorem 2.3**: If `C` has pullbacks, `adj : I ⊣ H` is an adjunction,
`(E, M)` is an orthogonal factorization system on `D`, and every induced slice right adjoint
`sliceRightAdjoint adj X` is full, then `(E.inverseImage I, (M.map H).ullp.urlp)` is an
orthogonal factorization system on `C`. -/
theorem isOrthogonalFactorization_of_adjunction_sliceRightAdjoint_full
    [HasPullbacks C] {E M : MorphismProperty D} [IsOrthogonalFactorization E M]
    (adj : I ⊣ H) (hfull : ∀ X : C, (sliceRightAdjoint adj X).Full) :
    IsOrthogonalFactorization (E.inverseImage I) (M.map H).ullp.urlp := by
  rw [← urlp_inverseImage_eq_urlp_ullp_map (E := E) (M := M) adj]
  exact isOrthogonalFactorization_of_sliceRightAdjoint_full I E M
    (sliceRightAdjoint adj) (sliceAdjunction adj) hfull

private lemma sliceAdjunction_counit_app_left [HasPullbacks C] (adj : I ⊣ H) (X : C)
    (f : Over (I.obj X)) :
    ((sliceAdjunction adj X).counit.app f).left =
      I.map (pullback.fst (H.map f.hom) (adj.unit.app X)) ≫ adj.counit.app f.left := by
  rw [sliceAdjunction_def]
  simp [Over.postAdjunctionLeft]

/-- Equivalence of semi-left-exact reflections (Cassidy–Hébert–Kelly) and admissible reflections
(Janelidze), Section 2 (line 175): a reflection `adj : I ⊣ H` on a category `C` with pullbacks is
semi-left-exact if and only if every induced slice right adjoint `sliceRightAdjoint adj X` is full
and faithful. -/
theorem isSemiLeftExact_iff_forall_sliceRightAdjoint_full_faithful
    [HasPullbacks C] (adj : I ⊣ H) [H.Full] [H.Faithful] :
    IsSemiLeftExact adj ↔
      ∀ X : C, (sliceRightAdjoint adj X).Full ∧ (sliceRightAdjoint adj X).Faithful := by
  rw [isSemiLeftExact_iff]
  constructor
  · intro hsle X
    have hcounit : ∀ f : Over (I.obj X), IsIso ((sliceAdjunction adj X).counit.app f) := fun f ↦ by
      have hpb : IsPullback (pullback.snd (H.map f.hom) (adj.unit.app X))
          (pullback.fst (H.map f.hom) (adj.unit.app X))
          (adj.unit.app X) (H.map f.hom) :=
        (IsPullback.of_hasPullback (H.map f.hom) (adj.unit.app X)).flip
      have : IsIso (I.map (pullback.fst (H.map f.hom) (adj.unit.app X))) := hsle hpb
      have : IsIso ((sliceAdjunction adj X).counit.app f).left := by
        rw [sliceAdjunction_counit_app_left]
        infer_instance
      exact isIso_of_isIso_over_left _
    have : IsIso (sliceAdjunction adj X).counit := NatIso.isIso_of_isIso_app _
    let ff := (sliceAdjunction adj X).fullyFaithfulROfIsIsoCounit
    exact ⟨ff.full, ff.faithful⟩
  · intro hadm C₀ X A f f' g hpb
    have : (sliceRightAdjoint adj C₀).Full := (hadm C₀).1
    have : (sliceRightAdjoint adj C₀).Faithful := (hadm C₀).2
    have hcounit : IsIso ((sliceAdjunction adj C₀).counit.app (Over.mk f)) := inferInstance
    have hleft : IsIso ((sliceAdjunction adj C₀).counit.app (Over.mk f)).left :=
      inferInstanceAs
        (IsIso ((Over.forget (I.obj C₀)).map ((sliceAdjunction adj C₀).counit.app (Over.mk f))))
    rw [sliceAdjunction_counit_app_left] at hleft
    dsimp only [Over.mk_left, Over.mk_hom] at hleft
    have hfst : IsIso (I.map (pullback.fst (H.map f) (adj.unit.app C₀))) :=
      IsIso.of_isIso_comp_right (I.map (pullback.fst (H.map f) (adj.unit.app C₀)))
        (adj.counit.app X)
    let e : A ≅ pullback (H.map f) (adj.unit.app C₀) := hpb.flip.isoPullback
    have hg : g = e.hom ≫ pullback.fst (H.map f) (adj.unit.app C₀) := by
      simp [e]
    rw [hg, I.map_comp]
    infer_instance

/-- **Corollary 2.4**: If `C` has pullbacks, `adj : I ⊣ H` is a semi-left-exact
reflection, and `(E, M)` is an orthogonal factorization system on `D`, then
`(E.inverseImage I, (M.map H).ullp.urlp)` is an orthogonal factorization system on `C`. -/
theorem isOrthogonalFactorization_of_isSemiLeftExact
    [HasPullbacks C] {E M : MorphismProperty D} [IsOrthogonalFactorization E M]
    (adj : I ⊣ H) [H.Full] [H.Faithful] (hsle : IsSemiLeftExact adj) :
    IsOrthogonalFactorization (E.inverseImage I) (M.map H).ullp.urlp :=
  isOrthogonalFactorization_of_adjunction_sliceRightAdjoint_full adj
    fun X ↦ ((isSemiLeftExact_iff_forall_sliceRightAdjoint_full_faithful adj).mp hsle X).1

/-- **Proposition 2.5 (part 1)**: For any adjunction `adj : I ⊣ H` and
morphism class `M` on `D`, every trivial covering `f` in `C` with `M (I.map f)` lies in
`(M.map H).ullp.urlp`. -/
theorem mem_urlp_ullp_of_isTrivialCovering
    {M : MorphismProperty D} (adj : I ⊣ H) {A B : C} (f : A ⟶ B)
    (hcov : IsTrivialCovering adj f) (hM : M (I.map f)) :
    (M.map H).ullp.urlp f := by
  rw [isTrivialCovering_iff] at hcov
  have hHM : (M.map H).ullp.urlp (H.map (I.map f)) :=
    (M.map H).le_urlp_ullp _ (M.map_mem_map H _ hM)
  exact (M.map H).ullp.urlp.of_isPullback hcov.flip hHM

/-- **Proposition 2.5 (part 2)**: When `C` has pullbacks, `adj : I ⊣ H` is a
semi-left-exact reflection, and `(E, M)` is an orthogonal factorization system on `D`, a morphism
`f : A ⟶ B` in `C` lies in `(M.map H).ullp.urlp` if and only if `f` is a trivial covering and
`M (I.map f)`. -/
theorem mem_urlp_ullp_iff_isTrivialCovering_of_isSemiLeftExact
    [HasPullbacks C] {E M : MorphismProperty D} [IsOrthogonalFactorization E M]
    (adj : I ⊣ H) [H.Full] [H.Faithful] (hsle : IsSemiLeftExact adj)
    {A B : C} (f : A ⟶ B) :
    (M.map H).ullp.urlp f ↔ IsTrivialCovering adj f ∧ M (I.map f) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hcov, hM⟩ ↦ mem_urlp_ullp_of_isTrivialCovering adj f hcov hM⟩
  have : IsOrthogonalFactorization (E.inverseImage I) (E.inverseImage I).urlp := by
    rw [urlp_inverseImage_eq_urlp_ullp_map (E := E) (M := M) adj]
    exact isOrthogonalFactorization_of_isSemiLeftExact adj hsle
  have : M.RespectsIso := IsOrthogonalFactorization.respectsIso_right E M
  have : (sliceRightAdjoint adj B).Full :=
    ((isSemiLeftExact_iff_forall_sliceRightAdjoint_full_faithful adj).mp hsle B).1
  let d := factorizationData E M (I.map f)
  let df := sliceFactorizationData f (sliceAdjunction adj B) d
  have hf' : (E.inverseImage I).urlp f := by
    rwa [urlp_inverseImage_eq_urlp_ullp_map (E := E) (M := M) adj]
  have hiso_i : IsIso df.i := (df.mem_right_iff_isIso_i).mp hf'
  let e : A ⟶ pullback (H.map d.p) (adj.unit.app B) := df.i
  have he_iso : IsIso e := hiso_i
  let p₁ : pullback (H.map d.p) (adj.unit.app B) ⟶ H.obj d.Z :=
    pullback.fst (H.map d.p) (adj.unit.app B)
  let p₂ : pullback (H.map d.p) (adj.unit.app B) ⟶ B :=
    pullback.snd (H.map d.p) (adj.unit.app B)
  have he_fac : e ≫ p₂ = f := df.fac
  have hpb : IsPullback p₂ p₁ (adj.unit.app B) (H.map d.p) :=
    (IsPullback.of_hasPullback (H.map d.p) (adj.unit.app B)).flip
  have : IsIso (I.map p₁) := (isSemiLeftExact_iff adj).mp hsle hpb
  have hp₂_map : I.map p₂ = (I.map p₁ ≫ adj.counit.app d.Z) ≫ d.p := by
    have hcond : I.map p₁ ≫ I.map (H.map d.p) = I.map p₂ ≫ I.map (adj.unit.app B) := by
      rw [← I.map_comp, ← I.map_comp]
      exact congrArg I.map pullback.condition
    have hcounit_nat : I.map (H.map d.p) ≫ adj.counit.app (I.obj B) = adj.counit.app d.Z ≫ d.p :=
      adj.counit.naturality d.p
    calc
      I.map p₂ = I.map p₂ ≫ (I.map (adj.unit.app B) ≫ adj.counit.app (I.obj B)) := by
        rw [adj.left_triangle_components B, Category.comp_id]
      _ = (I.map p₂ ≫ I.map (adj.unit.app B)) ≫ adj.counit.app (I.obj B) := by
        rw [Category.assoc]
      _ = (I.map p₁ ≫ I.map (H.map d.p)) ≫ adj.counit.app (I.obj B) := by
        rw [hcond]
      _ = I.map p₁ ≫ (I.map (H.map d.p) ≫ adj.counit.app (I.obj B)) := by
        rw [Category.assoc]
      _ = I.map p₁ ≫ (adj.counit.app d.Z ≫ d.p) := by
        rw [hcounit_nat]
      _ = (I.map p₁ ≫ adj.counit.app d.Z) ≫ d.p := by
        rw [Category.assoc]
  let φ : I.obj A ⟶ d.Z := I.map e ≫ I.map p₁ ≫ adj.counit.app d.Z
  have : IsIso φ := by
    dsimp only [φ]
    infer_instance
  have hφ_comp : φ ≫ d.p = I.map f := by
    dsimp only [φ]
    rw [Category.assoc, Category.assoc, ← Category.assoc (I.map p₁), ← hp₂_map, ← I.map_comp,
      he_fac]
  have hM_f : M (I.map f) := by
    rw [← hφ_comp]
    exact (M.cancel_left_of_respectsIso φ d.p).mpr d.hp
  have htop : adj.unit.app A ≫ H.map φ = e ≫ p₁ := by
    have hnat_e : e ≫ adj.unit.app (pullback (H.map d.p) (adj.unit.app B)) =
        adj.unit.app A ≫ H.map (I.map e) := adj.unit.naturality e
    have hnat_p₁ : p₁ ≫ adj.unit.app (H.obj d.Z) =
        adj.unit.app (pullback (H.map d.p) (adj.unit.app B)) ≫ H.map (I.map p₁) :=
      adj.unit.naturality p₁
    dsimp only [φ]
    rw [H.map_comp, H.map_comp, ← Category.assoc, ← hnat_e, Category.assoc,
      ← Category.assoc (adj.unit.app _), ← hnat_p₁, Category.assoc,
      adj.right_triangle_components d.Z, Category.comp_id]
  have hcov : IsTrivialCovering adj f := by
    rw [isTrivialCovering_iff]
    exact IsPullback.of_iso hpb (asIso e).symm (Iso.refl B) (H.mapIso (asIso φ)).symm
      (Iso.refl (H.obj (I.obj B)))
      (by simp [he_fac])
      (by
        dsimp
        rw [IsIso.eq_inv_comp, ← Category.assoc, ← htop, Category.assoc, ← H.map_comp,
          IsIso.hom_inv_id, H.map_id]
        exact Category.comp_id _)
      (by simp)
      (by simp [← H.map_comp, hφ_comp])
  exact ⟨hcov, hM_f⟩

end AdjunctionAndSemiLeftExact

section CompleteWellPoweredTransport

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {I : C ⥤ D} {H : D ⥤ C}

private lemma subobject_eqToHom_arrow {X : C} {s₁ s₂ : Subobject X} (h : s₁ = s₂) :
    eqToHom (congrArg (fun s : Subobject X ↦ (s : C)) h) ≫ s₂.arrow = s₁.arrow := by
  subst h
  simp

private lemma mono_widePullback_base {J : Type w} {B : C} {objs : J → C}
    (arrows : ∀ j : J, objs j ⟶ B) [HasWidePullback B objs arrows]
    (hmono : ∀ j : J, Mono (arrows j)) :
    Mono (WidePullback.base arrows) where
  right_cancellation {Z} a b hab := by
    apply WidePullback.hom_ext
    · intro j
      have : Mono (arrows j) := hmono j
      rw [← cancel_mono (arrows j), Category.assoc, Category.assoc, WidePullback.π_arrow]
      exact hab
    · exact hab

private lemma urlp_widePullback_base {J : Type w} {T : MorphismProperty C} {B : C} {objs : J → C}
    (arrows : ∀ j : J, objs j ⟶ B) [HasWidePullback B objs arrows]
    (hmono : ∀ j : J, Mono (arrows j)) (hurlp : ∀ j : J, T.urlp (arrows j)) :
    T.urlp (WidePullback.base arrows) := by
  have : Mono (WidePullback.base arrows) := mono_widePullback_base arrows hmono
  intro U V i hi
  have : HasLiftingProperty i (WidePullback.base arrows) := ⟨fun {u v} sq ↦ by
    have hlift : ∀ j : J, ∃ l : V ⟶ objs j,
        i ≫ l = u ≫ WidePullback.π arrows j ∧ l ≫ arrows j = v := fun j ↦ by
      have : HasUniqueLiftingProperty i (arrows j) := hurlp j i hi
      have sq_j : CommSq (u ≫ WidePullback.π arrows j) i (arrows j) v :=
        ⟨by rw [Category.assoc, WidePullback.π_arrow, sq.w]⟩
      exact ⟨sq_j.lift, sq_j.fac_left, sq_j.fac_right⟩
    let d : V ⟶ widePullback B objs arrows :=
      WidePullback.lift v (fun j ↦ (hlift j).choose) (fun j ↦ (hlift j).choose_spec.2)
    refine ⟨⟨{ l := d, fac_left := ?_, fac_right := WidePullback.lift_base _ _ _ _ }⟩⟩
    apply WidePullback.hom_ext
    · intro j
      rw [Category.assoc, WidePullback.lift_π]
      exact (hlift j).choose_spec.1
    · rw [Category.assoc, WidePullback.lift_base, sq.w]⟩
  exact HasUniqueLiftingProperty.of_mono i (WidePullback.base arrows)

/-- **Theorem 2.6**: If `C` is complete and well-powered, `adj : I ⊣ H` is an
adjunction, and `(E, M)` is an orthogonal factorization system on `D` with
`M ≤ monomorphisms D`, then `(E.inverseImage I, (M.map H).ullp.urlp)` is an orthogonal
factorization system on `C`. -/
theorem isOrthogonalFactorization_of_complete_wellPowered
    [HasLimitsOfSize.{w, w} C] [LocallySmall.{w} C] [WellPowered.{w} C]
    {E M : MorphismProperty D} [IsOrthogonalFactorization E M]
    (adj : I ⊣ H) (hM : M ≤ monomorphisms D) :
    IsOrthogonalFactorization (E.inverseImage I) (M.map H).ullp.urlp := by
  have : HasLimitsOfSize.{0, 0} C := hasLimitsOfSizeShrink.{0, 0} C
  have : H.IsRightAdjoint := adj.isRightAdjoint
  have : HasFactorization (E.inverseImage I) (M.map H).ullp.urlp :=
    { nonempty_mapFactorizationData := fun {A C₀} f ↦ by
        let R : MorphismProperty C := (M.map H).ullp.urlp
        let S := { s : Subobject C₀ // R s.arrow ∧ ∃ u : A ⟶ (s : C), u ≫ s.arrow = f }
        let eJ : S ≃ Shrink.{w} S := equivShrink S
        let objs : Shrink.{w} S → C := fun j ↦ ((eJ.symm j).1 : C)
        let arrows : ∀ j : Shrink.{w} S, objs j ⟶ C₀ := fun j ↦ (eJ.symm j).1.arrow
        let W : C := widePullback C₀ objs arrows
        let m : W ⟶ C₀ := WidePullback.base arrows
        have hmono_arrows : ∀ j : Shrink.{w} S, Mono (arrows j) := fun j ↦ inferInstance
        have hmono_m : Mono m := mono_widePullback_base arrows hmono_arrows
        have hm_R : R m :=
          urlp_widePullback_base arrows hmono_arrows fun j ↦ (eJ.symm j).2.1
        let e : A ⟶ W :=
          WidePullback.lift f (fun j ↦ (eJ.symm j).2.2.choose)
            (fun j ↦ (eJ.symm j).2.2.choose_spec)
        have he_fac : e ≫ m = f := WidePullback.lift_base _ _ _ _
        have he_E : (E.inverseImage I) e := by
          let d := factorizationData E M (I.map e)
          let P : C := pullback (H.map d.p) (adj.unit.app W)
          let q₁ : P ⟶ H.obj d.Z := pullback.fst (H.map d.p) (adj.unit.app W)
          let q₂ : P ⟶ W := pullback.snd (H.map d.p) (adj.unit.app W)
          have hdp_mono : Mono d.p := hM d.p d.hp
          have hHdp_mono : Mono (H.map d.p) := H.map_mono d.p
          have hq₂_mono : Mono q₂ := pullback.snd_of_mono
          have hq₂m_mono : Mono (q₂ ≫ m) := mono_comp q₂ m
          have hHdp_R : R (H.map d.p) := (M.map H).le_urlp_ullp _ (M.map_mem_map H d.p d.hp)
          have hq₂_R : R q₂ := R.of_isPullback (IsPullback.of_hasPullback (H.map d.p)
            (adj.unit.app W)) hHdp_R
          have hq₂m_R : R (q₂ ≫ m) := R.comp_mem q₂ m hq₂_R hm_R
          have hs₀_R : R (Subobject.mk (q₂ ≫ m)).arrow := by
            have heq : (Subobject.mk (q₂ ≫ m)).arrow =
                (Subobject.underlyingIso (q₂ ≫ m)).hom ≫ (q₂ ≫ m) :=
              (Subobject.underlyingIso_hom_comp_eq_mk (q₂ ≫ m)).symm
            rw [heq]
            exact (R.cancel_left_of_respectsIso _ _).mpr hq₂m_R
          let e₀Tilde : A ⟶ H.obj d.Z := adj.homEquiv A d.Z d.i
          have he₀_sq : e₀Tilde ≫ H.map d.p = e ≫ adj.unit.app W := by
            have hnat_e : e ≫ adj.unit.app W = adj.unit.app A ≫ H.map (I.map e) :=
              adj.unit.naturality e
            dsimp only [e₀Tilde]
            rw [← adj.homEquiv_naturality_right, d.fac, adj.homEquiv_unit, ← hnat_e]
          let t : A ⟶ P := pullback.lift e₀Tilde e he₀_sq
          have ht_fac :
              (t ≫ (Subobject.underlyingIso (q₂ ≫ m)).inv) ≫ (Subobject.mk (q₂ ≫ m)).arrow =
                f := by
            rw [Category.assoc, Subobject.underlyingIso_arrow, ← Category.assoc,
              pullback.lift_snd, he_fac]
          let j₀ : Shrink.{w} S := eJ ⟨Subobject.mk (q₂ ≫ m), ⟨hs₀_R, ⟨_, ht_fac⟩⟩⟩
          have hj₀_eq : (eJ.symm j₀).1 = Subobject.mk (q₂ ≫ m) := by
            simp [j₀]
          let r : W ⟶ P :=
            WidePullback.π arrows j₀ ≫
              eqToHom (congrArg (fun s : Subobject C₀ ↦ (s : C)) hj₀_eq) ≫
              (Subobject.underlyingIso (q₂ ≫ m)).hom
          have hrq₂ : r ≫ q₂ = 𝟙 W := by
            rw [← cancel_mono m, Category.id_comp, Category.assoc]
            dsimp only [r]
            rw [Category.assoc, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk,
              subobject_eqToHom_arrow hj₀_eq]
            exact WidePullback.π_arrow arrows j₀
          let s : I.obj W ⟶ d.Z := (adj.homEquiv W d.Z).symm (r ≫ q₁)
          have hs_sec : s ≫ d.p = 𝟙 (I.obj W) := by
            apply (adj.homEquiv W (I.obj W)).injective
            rw [adj.homEquiv_naturality_right]
            dsimp only [s]
            rw [Equiv.apply_symm_apply, Category.assoc, pullback.condition, ← Category.assoc r,
              hrq₂, Category.id_comp, adj.homEquiv_unit, H.map_id]
            exact (Category.comp_id _).symm
          have : IsSplitEpi d.p := ⟨⟨⟨s, hs_sec⟩⟩⟩
          have : IsIso d.p := isIso_of_mono_of_isSplitEpi d.p
          exact (d.mem_left_iff_isIso_p).mpr inferInstance
        exact ⟨{ Z := W, i := e, p := m, hi := he_E, hp := hm_R, fac := he_fac }⟩ }
  rw [inverseImage_eq_ullp_map (E := E) (M := M) adj] at *
  exact IsOrthogonalFactorization.mk' (M.map H).ullp (M.map H).ullp.urlp
    fun _ _ hi hp ↦ mem_urlp_iff.mp hp _ hi

end CompleteWellPoweredTransport

section PullbackCancellationCharacterization

variable {C : Type u₁} [Category.{v₁} C]

/-- **Lemma 2.7 (part 1)**: If `(E', M')` is an orthogonal factorization system
on `C` and `E' ≤ N`, then `N.urlp ≤ M'`. -/
theorem urlp_le_right_of_left_le
    {N E' M' : MorphismProperty C} [IsOrthogonalFactorization E' M']
    (hE' : E' ≤ N) :
    N.urlp ≤ M' := by
  rw [← urlp_eq_of_isOrthogonalFactorization E' M']
  exact antitone_urlp hE'

/-- **Lemma 2.7 (part 2)**: Let `C` have pullbacks, `(E', M')` be an orthogonal
factorization system on `C`, and `N` be a class of morphisms containing `E'`, closed under
composition, and satisfying right cancellation (`N (g ≫ f) → N f`). Then a morphism `m : A ⟶ B`
lies in `N.urlp` if and only if every pullback of `m` along a morphism in `M'` that lies in `N` is
an isomorphism. -/
theorem mem_urlp_iff_isIso_pullback [HasPullbacks C]
    {N E' M' : MorphismProperty C} [IsOrthogonalFactorization E' M']
    [N.IsStableUnderComposition]
    (hcancel : ∀ ⦃X Y Z : C⦄ (g : X ⟶ Y) (f : Y ⟶ Z), N (g ≫ f) → N f)
    (hE' : E' ≤ N) {A B : C} (m : A ⟶ B) :
    N.urlp m ↔
      ∀ ⦃D P : C⦄ (k : D ⟶ B) (p₁ : P ⟶ D) (p₂ : P ⟶ A),
        M' k → IsPullback p₁ p₂ k m → N p₁ → IsIso p₁ := by
  constructor
  · intro hm D P k p₁ p₂ _ hpb hp₁
    have hp₁_urlp : N.urlp p₁ := N.urlp.of_isPullback hpb.flip hm
    exact inf_urlp_le_isomorphisms N p₁ ⟨hp₁, hp₁_urlp⟩
  · intro hpull X Y e he
    rw [hasUniqueLiftingProperty_iff]
    intro u v huv
    let d := factorizationData E' M' v
    let p₁ : pullback d.p m ⟶ d.Z := pullback.fst d.p m
    let p₂ : pullback d.p m ⟶ A := pullback.snd d.p m
    have hsq : (e ≫ d.i) ≫ d.p = u ≫ m := by
      rw [Category.assoc, d.fac, huv]
    let t : X ⟶ pullback d.p m := pullback.lift (e ≫ d.i) u hsq
    have hN_comp : N (e ≫ d.i) := N.comp_mem e d.i he (hE' d.i d.hi)
    have hN_tp₁ : N (t ≫ p₁) := by
      simpa [t, p₁] using hN_comp
    have hN_p₁ : N p₁ := hcancel t p₁ hN_tp₁
    have : IsIso p₁ := hpull d.p p₁ p₂ d.hp (IsPullback.of_hasPullback d.p m) hN_p₁
    let l₀ : Y ⟶ A := d.i ≫ inv p₁ ≫ p₂
    refine ⟨l₀, ⟨?_, ?_⟩, fun l ⟨_, hl₂⟩ ↦ ?_⟩
    · dsimp only [l₀]
      have ht₁ : t ≫ p₁ = e ≫ d.i := pullback.lift_fst _ _ _
      have ht₂ : t ≫ p₂ = u := pullback.lift_snd _ _ _
      rw [← Category.assoc, ← ht₁, Category.assoc, ← Category.assoc p₁, IsIso.hom_inv_id,
        Category.id_comp, ht₂]
    · dsimp only [l₀]
      rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc (inv p₁),
        IsIso.inv_hom_id, Category.id_comp, d.fac]
    · let w : Y ⟶ pullback d.p m := pullback.lift d.i l (d.fac.trans hl₂.symm)
      have hw₁ : w ≫ p₁ = d.i := pullback.lift_fst _ _ _
      have hw₂ : w ≫ p₂ = l := pullback.lift_snd _ _ _
      dsimp only [l₀]
      rw [← hw₂, ← hw₁, Category.assoc, ← Category.assoc p₁, IsIso.hom_inv_id, Category.id_comp]

end PullbackCancellationCharacterization

end Papers.arxiv_2607_23105
