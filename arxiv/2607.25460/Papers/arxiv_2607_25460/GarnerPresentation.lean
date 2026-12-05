module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, "Initial algebras from
   constructive ordinals", arXiv:2607.25460, https://arxiv.org/abs/2607.25460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Papers.arxiv_2607_25460.AlgebraicWFS
public import Papers.arxiv_2607_25460.Monadicity
public import Papers.arxiv_2607_25460.SpecialEndofunctor
public import Papers.arxiv_2607_25460.PointedSpecialMonadicity

/-!
# Garner's Special-Endofunctor Presentation for Right Lifting Algebras

This module formalizes Garner's special-endofunctor presentation (`(F, G, η, σ, τ)` on `Arrow C`)
used in the proof of Theorem  of Benno van den Berg, *Initial
algebras from constructive ordinals* (`arXiv:2607.25460`), showing that `RightLiftingAlg A` is
equivalent to `SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A)`.

## Main declarations

- `Papers.arxiv_2607_25460.LiftingProblem`, `Papers.arxiv_2607_25460.RelationProblem`:
  lifting problems and square/unit/composition coherence relations against a generating double
  functor `A : StrictDoubleFunctor J (SquareDouble C)`.
- `Papers.arxiv_2607_25460.garnerF`, `Papers.arxiv_2607_25460.garnerG`,
  `Papers.arxiv_2607_25460.garnerEta`, `Papers.arxiv_2607_25460.garnerSigma`,
  `Papers.arxiv_2607_25460.garnerTau`: Garner's special endofunctor data on `Arrow C`.
- `Papers.arxiv_2607_25460.specialAlgebraGarnerEquivRightLiftingAlg`: equivalence between
  special algebras for Garner's special endofunctor and `RightLiftingAlg A`.

## Source correspondence

All labels refer to `ordinals.tex` (`arXiv:2607.25460`):
- : `specialAlgebraGarnerEquivRightLiftingAlg`

## Formalization notes

None in this module.
-/

@[expose] public section

universe w v u

namespace Papers.arxiv_2607_25460

open CategoryTheory Limits Opposite

section GarnerPresentation
variable {C : Type u} [Category.{w} C] {J : Type w} [StrictDoubleCategory.{w, w, w} J]
/-- A lifting problem against the generating double functor `A` for an arrow `f : Arrow C`. -/
@[ext]
structure LiftingProblem (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) : Type w where
  /-- Source object in `J`. -/
  j : J
  /-- Target object in `J`. -/
  k : J
  /-- Horizontal morphism `m : j ↛ k` in `J`. -/
  m : StrictDoubleCategory.Pro j k
  /-- Top horizontal arrow `(A.obj j).as ⟶ f.left`. -/
  u : (A.obj j).as ⟶ f.left
  /-- Bottom horizontal arrow `(A.obj k).as ⟶ f.right`. -/
  v : (A.obj k).as ⟶ f.right
  /-- Commutativity of the lifting square. -/
  sq : u ≫ f.hom = (A.mapPro m : (A.obj j).as ⟶ (A.obj k).as) ≫ v
namespace LiftingProblem
variable {A : StrictDoubleFunctor J (SquareDouble C)}
/-- Push forward a lifting problem along a morphism `φ : f ⟶ g` in `Arrow C`. -/
def map {f g : Arrow C} (φ : f ⟶ g) (p : LiftingProblem A f) : LiftingProblem A g where
  j := p.j; k := p.k; m := p.m; u := p.u ≫ φ.left; v := p.v ≫ φ.right
  sq := by rw [Category.assoc, φ.w, ← Category.assoc, p.sq, Category.assoc]
@[simp] lemma map_j {f g : Arrow C} (φ : f ⟶ g) (p : LiftingProblem A f) :
    (p.map φ).j = p.j := rfl
@[simp] lemma map_k {f g : Arrow C} (φ : f ⟶ g) (p : LiftingProblem A f) :
    (p.map φ).k = p.k := rfl
@[simp] lemma map_m {f g : Arrow C} (φ : f ⟶ g) (p : LiftingProblem A f) :
    (p.map φ).m = p.m := rfl
@[simp] lemma map_u {f g : Arrow C} (φ : f ⟶ g) (p : LiftingProblem A f) :
    (p.map φ).u = p.u ≫ φ.left := rfl
@[simp] lemma map_v {f g : Arrow C} (φ : f ⟶ g) (p : LiftingProblem A f) :
    (p.map φ).v = p.v ≫ φ.right := rfl
@[simp] lemma map_id {f : Arrow C} (p : LiftingProblem A f) : p.map (𝟙 f) = p := by
  cases p; dsimp [map]; simp
@[simp] lemma map_comp {f g h : Arrow C} (φ : f ⟶ g) (ψ : g ⟶ h) (p : LiftingProblem A f) :
    p.map (φ ≫ ψ) = (p.map φ).map ψ := by cases p; dsimp [map]; simp
end LiftingProblem
section FunctorFG
variable [HasPushouts C] [HasCoproducts.{w} C]
/-- Coproduct of domains of all `A`-lifting problems against `f`. -/
noncomputable abbrev garnerDomCoprod (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    C := ∐ fun p : LiftingProblem A f ↦ (A.obj p.j).as
/-- Coproduct of codomains of all `A`-lifting problems against `f`. -/
noncomputable abbrev garnerCodCoprod (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    C := ∐ fun p : LiftingProblem A f ↦ (A.obj p.k).as
/-- Top attaching morphism from `garnerDomCoprod A f` into `f.left`. -/
noncomputable def garnerAttach (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    garnerDomCoprod A f ⟶ f.left := Sigma.desc fun p ↦ p.u
omit [HasPushouts C] in
@[reassoc (attr := simp)]
lemma garnerLiftDom_comp_garnerAttach (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C)
    (p : LiftingProblem A f) :
    Sigma.ι (fun q : LiftingProblem A f ↦ (A.obj q.j).as) p ≫ garnerAttach A f = p.u :=
  Sigma.ι_comp_desc _ _
/-- Cell morphism from `garnerDomCoprod A f` into `garnerCodCoprod A f`. -/
noncomputable def garnerCell (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    garnerDomCoprod A f ⟶ garnerCodCoprod A f :=
  Sigma.desc fun p ↦ (A.mapPro p.m : (A.obj p.j).as ⟶ (A.obj p.k).as) ≫
    Sigma.ι (fun q : LiftingProblem A f ↦ (A.obj q.k).as) p
omit [HasPushouts C] in
@[reassoc (attr := simp)]
lemma garnerLiftDom_comp_garnerCell (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C)
    (p : LiftingProblem A f) :
    Sigma.ι (fun q : LiftingProblem A f ↦ (A.obj q.j).as) p ≫ garnerCell A f =
      (A.mapPro p.m : (A.obj p.j).as ⟶ (A.obj p.k).as) ≫
        Sigma.ι (fun q : LiftingProblem A f ↦ (A.obj q.k).as) p :=
  Sigma.ι_comp_desc _ _
/-- Pushout object `Z₁(f)` of `garnerAttach A f` and `garnerCell A f`. -/
noncomputable def garnerMid (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) : C :=
  pushout (garnerAttach A f) (garnerCell A f)
/-- Left pushout injection `f.left ⟶ garnerMid A f`. -/
noncomputable def garnerInl (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    f.left ⟶ garnerMid A f :=
  pushout.inl (garnerAttach A f) (garnerCell A f)
/-- Right pushout injection `garnerCodCoprod A f ⟶ garnerMid A f`. -/
noncomputable def garnerInr (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    garnerCodCoprod A f ⟶ garnerMid A f :=
  pushout.inr (garnerAttach A f) (garnerCell A f)
/-- Canonical projection `garnerMid A f ⟶ f.right`. -/
noncomputable def garnerProj (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    garnerMid A f ⟶ f.right :=
  pushout.desc f.hom (Sigma.desc fun p ↦ p.v)
    (Sigma.hom_ext _ _ fun p ↦ by
      rw [← Category.assoc, garnerLiftDom_comp_garnerAttach, ← Category.assoc,
        garnerLiftDom_comp_garnerCell, Category.assoc, Sigma.ι_comp_desc, p.sq])
@[reassoc (attr := simp)]
lemma garnerInl_comp_garnerProj (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    garnerInl A f ≫ garnerProj A f = f.hom := pushout.inl_desc _ _ _
/-- Universal diagonal filler `(A.obj p.k).as ⟶ garnerMid A f` for `p : LiftingProblem A f`. -/
noncomputable def garnerLift
    (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) (p : LiftingProblem A f) :
    (A.obj p.k).as ⟶ garnerMid A f :=
  Sigma.ι (fun q : LiftingProblem A f ↦ (A.obj q.k).as) p ≫ garnerInr A f
@[reassoc (attr := simp)]
lemma mapPro_comp_garnerLift
    (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) (p : LiftingProblem A f) :
    (A.mapPro p.m : (A.obj p.j).as ⟶ (A.obj p.k).as) ≫ garnerLift A f p =
      p.u ≫ garnerInl A f := by
  have hcond := congrArg (fun k ↦ Sigma.ι (fun q : LiftingProblem A f ↦ (A.obj q.j).as) p ≫ k)
    (pushout.condition (f := garnerAttach A f) (g := garnerCell A f))
  rw [← Category.assoc, garnerLiftDom_comp_garnerAttach, ← Category.assoc,
    garnerLiftDom_comp_garnerCell, Category.assoc] at hcond
  exact hcond.symm
@[reassoc (attr := simp)]
lemma garnerInr_comp_garnerProj (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    garnerInr A f ≫ garnerProj A f = Sigma.desc fun p : LiftingProblem A f ↦ p.v :=
  pushout.inr_desc _ _ _
@[reassoc (attr := simp)]
lemma garnerLift_comp_garnerProj
    (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) (p : LiftingProblem A f) :
    garnerLift A f p ≫ garnerProj A f = p.v := by
  unfold garnerLift; rw [Category.assoc, garnerInr_comp_garnerProj, Sigma.ι_comp_desc]
lemma garnerLift_comp_desc_mk
    (A : StrictDoubleFunctor J (SquareDouble C)) {f g : Arrow C} (φ : f ⟶ g)
    (p : LiftingProblem A f) :
    Sigma.ι (fun q : LiftingProblem A f ↦ (A.obj q.k).as) p ≫
      Sigma.desc (f := fun q : LiftingProblem A f ↦ (A.obj q.k).as) (fun q ↦
        garnerLift A g (LiftingProblem.mk q.j q.k q.m (q.u ≫ φ.left) (q.v ≫ φ.right)
          (by rw [Category.assoc, φ.w, ← Category.assoc, q.sq, Category.assoc]))) =
      garnerLift A g (p.map φ) :=
  Sigma.ι_comp_desc _ _
/-- Functorial action `garnerMid A f ⟶ garnerMid A g` on pushout objects. -/
noncomputable def garnerMidMap
    (A : StrictDoubleFunctor J (SquareDouble C)) {f g : Arrow C} (φ : f ⟶ g) :
    garnerMid A f ⟶ garnerMid A g :=
  pushout.desc (φ.left ≫ garnerInl A g)
    (Sigma.desc (f := fun q : LiftingProblem A f ↦ (A.obj q.k).as) fun p ↦
      garnerLift A g (LiftingProblem.mk p.j p.k p.m (p.u ≫ φ.left) (p.v ≫ φ.right)
        (by rw [Category.assoc, φ.w, ← Category.assoc, p.sq, Category.assoc])))
    (Sigma.hom_ext _ _ fun p ↦ by
      rw [← Category.assoc, garnerLiftDom_comp_garnerAttach, ← Category.assoc, ← Category.assoc,
        garnerLiftDom_comp_garnerCell, Category.assoc (A.mapPro p.m), garnerLift_comp_desc_mk]
      exact (mapPro_comp_garnerLift A g (p.map φ)).symm)
@[reassoc (attr := simp)]
lemma garnerInl_comp_garnerMidMap
    (A : StrictDoubleFunctor J (SquareDouble C)) {f g : Arrow C} (φ : f ⟶ g) :
    garnerInl A f ≫ garnerMidMap A φ = φ.left ≫ garnerInl A g := pushout.inl_desc _ _ _
@[reassoc (attr := simp)]
lemma garnerInr_comp_garnerMidMap
    (A : StrictDoubleFunctor J (SquareDouble C)) {f g : Arrow C} (φ : f ⟶ g) :
    garnerInr A f ≫ garnerMidMap A φ =
      Sigma.desc (f := fun q : LiftingProblem A f ↦ (A.obj q.k).as) fun p ↦
        garnerLift A g (LiftingProblem.mk p.j p.k p.m (p.u ≫ φ.left) (p.v ≫ φ.right)
          (by rw [Category.assoc, φ.w, ← Category.assoc, p.sq, Category.assoc])) :=
  pushout.inr_desc _ _ _
@[reassoc (attr := simp)]
lemma garnerLift_comp_garnerMidMap
    (A : StrictDoubleFunctor J (SquareDouble C)) {f g : Arrow C} (φ : f ⟶ g)
    (p : LiftingProblem A f) :
    garnerLift A f p ≫ garnerMidMap A φ = garnerLift A g (p.map φ) := by
  unfold garnerLift; rw [Category.assoc, garnerInr_comp_garnerMidMap, garnerLift_comp_desc_mk]; rfl
lemma garnerMidMap_comp_garnerProj
    (A : StrictDoubleFunctor J (SquareDouble C)) {f g : Arrow C} (φ : f ⟶ g) :
    garnerMidMap A φ ≫ garnerProj A g = garnerProj A f ≫ φ.right := by
  apply pushout.hom_ext
  · change garnerInl A f ≫ garnerMidMap A φ ≫ garnerProj A g =
      garnerInl A f ≫ garnerProj A f ≫ φ.right
    rw [← Category.assoc, garnerInl_comp_garnerMidMap, Category.assoc, garnerInl_comp_garnerProj,
      φ.w, ← Category.assoc, garnerInl_comp_garnerProj]
  · apply Sigma.hom_ext; intro p
    change Sigma.ι (fun q : LiftingProblem A f ↦ (A.obj q.k).as) p ≫
        garnerInr A f ≫ garnerMidMap A φ ≫ garnerProj A g =
      Sigma.ι (fun q : LiftingProblem A f ↦ (A.obj q.k).as) p ≫
        garnerInr A f ≫ garnerProj A f ≫ φ.right
    rw [garnerInr_comp_garnerMidMap_assoc, Sigma.ι_comp_desc_assoc,
      garnerLift_comp_garnerProj, garnerInr_comp_garnerProj_assoc, Sigma.ι_comp_desc_assoc]
lemma garnerMidMap_id (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    garnerMidMap A (𝟙 f) = 𝟙 (garnerMid A f) := by
  apply pushout.hom_ext
  · change garnerInl A f ≫ garnerMidMap A (𝟙 f) = garnerInl A f ≫ 𝟙 (garnerMid A f)
    rw [garnerInl_comp_garnerMidMap, Category.comp_id, Arrow.id_left, Category.id_comp]
  · apply Sigma.hom_ext; intro p
    change Sigma.ι (fun q : LiftingProblem A f ↦ (A.obj q.k).as) p ≫
        garnerInr A f ≫ garnerMidMap A (𝟙 f) =
      Sigma.ι (fun q : LiftingProblem A f ↦ (A.obj q.k).as) p ≫
        garnerInr A f ≫ 𝟙 (garnerMid A f)
    rw [garnerInr_comp_garnerMidMap, Sigma.ι_comp_desc, ← Category.assoc]
    change garnerLift A f (p.map (𝟙 f)) = garnerLift A f p ≫ 𝟙 (garnerMid A f)
    have hcongr : ∀ (q₁ q₂ : LiftingProblem A f), q₁ = q₂ →
        garnerLift A f q₁ ≍ garnerLift A f q₂ := fun _ _ eq ↦ by cases eq; rfl
    exact (eq_of_heq (hcongr (p.map (𝟙 f)) p (LiftingProblem.map_id p))).trans
      (Category.comp_id _).symm
lemma garnerMidMap_comp
    (A : StrictDoubleFunctor J (SquareDouble C)) {f g h : Arrow C} (φ : f ⟶ g) (ψ : g ⟶ h) :
    garnerMidMap A (φ ≫ ψ) = garnerMidMap A φ ≫ garnerMidMap A ψ := by
  apply pushout.hom_ext
  · change garnerInl A f ≫ garnerMidMap A (φ ≫ ψ) =
      garnerInl A f ≫ garnerMidMap A φ ≫ garnerMidMap A ψ
    rw [garnerInl_comp_garnerMidMap, ← Category.assoc, garnerInl_comp_garnerMidMap,
      Category.assoc, garnerInl_comp_garnerMidMap, ← Category.assoc, Arrow.comp_left]
  · apply Sigma.hom_ext; intro p
    change Sigma.ι (fun q : LiftingProblem A f ↦ (A.obj q.k).as) p ≫
        garnerInr A f ≫ garnerMidMap A (φ ≫ ψ) =
      Sigma.ι (fun q : LiftingProblem A f ↦ (A.obj q.k).as) p ≫
        garnerInr A f ≫ garnerMidMap A φ ≫ garnerMidMap A ψ
    rw [garnerInr_comp_garnerMidMap, Sigma.ι_comp_desc,
      garnerInr_comp_garnerMidMap_assoc, Sigma.ι_comp_desc_assoc]
    change garnerLift A h (p.map (φ ≫ ψ)) = garnerLift A g (p.map φ) ≫ garnerMidMap A ψ
    have hcongr : ∀ (q₁ q₂ : LiftingProblem A h), q₁ = q₂ →
        garnerLift A h q₁ ≍ garnerLift A h q₂ := fun _ _ eq ↦ by cases eq; rfl
    exact (eq_of_heq (hcongr (p.map (φ ≫ ψ)) ((p.map φ).map ψ)
      (LiftingProblem.map_comp φ ψ p))).trans (garnerLift_comp_garnerMidMap A ψ (p.map φ)).symm
/-- Garner's one-step lifting endofunctor `F : Arrow C ⥤ Arrow C`. -/
noncomputable def garnerF (A : StrictDoubleFunctor J (SquareDouble C)) : Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (garnerProj A f)
  map φ := Arrow.homMk (garnerMidMap A φ) φ.right (garnerMidMap_comp_garnerProj A φ)
  map_id f := by ext <;> simp [garnerMidMap_id]
  map_comp φ ψ := by ext <;> simp [garnerMidMap_comp]
/-- Pointing natural transformation `η : 𝟭 (Arrow C) ⟶ garnerF A`. -/
noncomputable def garnerEta (A : StrictDoubleFunctor J (SquareDouble C)) :
    𝟭 (Arrow C) ⟶ garnerF A where
  app f := Arrow.homMk (garnerInl A f) (𝟙 f.right) (by simp [garnerF])
  naturality {f g} φ := by
    ext
    · dsimp [garnerF]; exact (garnerInl_comp_garnerMidMap A φ).symm
    · exact (Category.comp_id φ.right).trans (Category.id_comp φ.right).symm
@[simp] lemma garnerF_obj (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    (garnerF A).obj f = Arrow.mk (garnerProj A f) := rfl
@[simp] lemma garnerF_map_left (A : StrictDoubleFunctor J (SquareDouble C)) {f g : Arrow C}
    (φ : f ⟶ g) : ((garnerF A).map φ).left = garnerMidMap A φ := rfl
@[simp] lemma garnerF_map_right (A : StrictDoubleFunctor J (SquareDouble C)) {f g : Arrow C}
    (φ : f ⟶ g) : ((garnerF A).map φ).right = φ.right := rfl
@[simp] lemma garnerEta_app_left (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    ((garnerEta A).app f).left = garnerInl A f := rfl
@[simp] lemma garnerEta_app_right (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    ((garnerEta A).app f).right = 𝟙 f.right := rfl
/-- Square-naturality relation datum for `A`-lifting problems against `f`. -/
@[ext]
structure NatProblem (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) : Type w where
  /-- Top-left object in `J`. -/
  j : J
  /-- Bottom-left object in `J`. -/
  k : J
  /-- Top-right object in `J`. -/
  j' : J
  /-- Bottom-right object in `J`. -/
  k' : J
  /-- Left horizontal morphism `j ↛ k`. -/
  m : StrictDoubleCategory.Pro j k
  /-- Right horizontal morphism `j' ↛ k'`. -/
  m' : StrictDoubleCategory.Pro j' k'
  /-- Top vertical arrow `j ⟶ j'`. -/
  u₀ : j ⟶ j'
  /-- Bottom vertical arrow `k ⟶ k'`. -/
  v₀ : k ⟶ k'
  /-- Double-categorical square `α` witnessing naturality. -/
  α : StrictDoubleCategory.Sq m u₀ v₀ m'
  /-- Top map `(A.obj j').as ⟶ f.left`. -/
  u' : (A.obj j').as ⟶ f.left
  /-- Bottom map `(A.obj k').as ⟶ f.right`. -/
  v' : (A.obj k').as ⟶ f.right
  /-- Commutativity of the right lifting square. -/
  sq' : u' ≫ f.hom = (A.mapPro m' : (A.obj j').as ⟶ (A.obj k').as) ≫ v'
/-- Horizontal-unit relation datum for `A`-lifting problems against `f`. -/
@[ext]
structure UnitProblem (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) : Type w where
  /-- Object `j : J` whose horizontal identity is tested. -/
  j : J
  /-- Top map `(A.obj j).as ⟶ f.left`. -/
  u : (A.obj j).as ⟶ f.left
  /-- Bottom map `(A.obj j).as ⟶ f.right`. -/
  v : (A.obj j).as ⟶ f.right
  /-- Commutativity of the horizontal-unit lifting square. -/
  sq : u ≫ f.hom = (A.mapPro (StrictDoubleCategory.hId j) : (A.obj j).as ⟶ (A.obj j).as) ≫ v
/-- Horizontal-composition relation datum for `A`-lifting problems against `f`. -/
@[ext]
structure CompProblem (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) : Type w where
  /-- Initial object `i : J`. -/
  i : J
  /-- Middle object `j : J`. -/
  j : J
  /-- Final object `k : J`. -/
  k : J
  /-- First horizontal morphism `i ↛ j`. -/
  m₁ : StrictDoubleCategory.Pro i j
  /-- Second horizontal morphism `j ↛ k`. -/
  m₂ : StrictDoubleCategory.Pro j k
  /-- Top map `(A.obj i).as ⟶ f.left`. -/
  u : (A.obj i).as ⟶ f.left
  /-- Bottom map `(A.obj k).as ⟶ f.right`. -/
  v : (A.obj k).as ⟶ f.right
  /-- Commutativity of the composite lifting square. -/
  sq : u ≫ f.hom =
    (A.mapPro (StrictDoubleCategory.hComp m₁ m₂) : (A.obj i).as ⟶ (A.obj k).as) ≫ v
/-- Sum of the three coherence-relation problem families against `f`. -/
inductive RelationProblem (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) : Type w where
  /-- Square-naturality relation. -/ | nat (r : NatProblem A f) : RelationProblem A f
  /-- Horizontal-unit relation. -/ | unit (r : UnitProblem A f) : RelationProblem A f
  /-- Horizontal-composition relation. -/ | comp (r : CompProblem A f) : RelationProblem A f
/-- Left lifting problem induced by a square-naturality relation `r`. -/
def NatProblem.leftProblem {A : StrictDoubleFunctor J (SquareDouble C)} {f : Arrow C}
    (r : NatProblem A f) : LiftingProblem A f :=
  ⟨r.j, r.k, r.m, SquareDouble.toHom (A.map r.u₀) ≫ r.u', SquareDouble.toHom (A.map r.v₀) ≫ r.v',
    by rw [Category.assoc, r.sq', ← Category.assoc, SquareDouble.sq_w (A.mapSq r.α),
      Category.assoc]⟩
/-- Right lifting problem induced by a square-naturality relation `r`. -/
def NatProblem.rightProblem {A : StrictDoubleFunctor J (SquareDouble C)} {f : Arrow C}
    (r : NatProblem A f) : LiftingProblem A f := ⟨r.j', r.k', r.m', r.u', r.v', r.sq'⟩
/-- Underlying lifting problem of a horizontal-unit relation `r`. -/
def UnitProblem.toLiftingProblem {A : StrictDoubleFunctor J (SquareDouble C)} {f : Arrow C}
    (r : UnitProblem A f) : LiftingProblem A f :=
  ⟨r.j, r.j, StrictDoubleCategory.hId r.j, r.u, r.v, r.sq⟩
/-- Composite lifting problem associated to a horizontal-composition relation `r`. -/
def CompProblem.compProblem {A : StrictDoubleFunctor J (SquareDouble C)} {f : Arrow C}
    (r : CompProblem A f) : LiftingProblem A f :=
  ⟨r.i, r.k, StrictDoubleCategory.hComp r.m₁ r.m₂, r.u, r.v, r.sq⟩
/-- First-factor lifting problem associated to a horizontal-composition relation `r`. -/
def CompProblem.firstProblem {A : StrictDoubleFunctor J (SquareDouble C)} {f : Arrow C}
    (r : CompProblem A f) : LiftingProblem A f :=
  ⟨r.i, r.j, r.m₁, r.u, (A.mapPro r.m₂ : (A.obj r.j).as ⟶ (A.obj r.k).as) ≫ r.v,
    by simpa [A.mapPro_hComp, Category.assoc] using r.sq⟩
/-- Second-factor lifting problem against `(garnerF A).obj f` associated to `r`. -/
noncomputable def CompProblem.secondProblem {A : StrictDoubleFunctor J (SquareDouble C)}
    {f : Arrow C} (r : CompProblem A f) : LiftingProblem A ((garnerF A).obj f) :=
  ⟨r.j, r.k, r.m₂, garnerLift A f r.firstProblem, r.v,
    by dsimp [garnerF]; exact garnerLift_comp_garnerProj A f r.firstProblem⟩
/-- Codomain object of a relation problem `r : RelationProblem A f`. -/
def RelationProblem.codObj {A : StrictDoubleFunctor J (SquareDouble C)} {f : Arrow C} :
    RelationProblem A f → C
  | .nat r => (A.obj r.k).as | .unit r => (A.obj r.j).as | .comp r => (A.obj r.k).as
/-- Codomain morphism `r.codObj ⟶ f.right` of a relation problem `r : RelationProblem A f`. -/
def RelationProblem.codMap {A : StrictDoubleFunctor J (SquareDouble C)} {f : Arrow C} :
    (r : RelationProblem A f) → r.codObj ⟶ f.right
  | .nat r => SquareDouble.toHom (A.map r.v₀) ≫ r.v' | .unit r => r.v | .comp r => r.v
/-- Push forward a relation problem along `φ : f ⟶ g` in `Arrow C`. -/
def RelationProblem.map {A : StrictDoubleFunctor J (SquareDouble C)}
    {f g : Arrow C} (φ : f ⟶ g) : RelationProblem A f → RelationProblem A g
  | .nat r => .nat
      { j := r.j, k := r.k, j' := r.j', k' := r.k', m := r.m, m' := r.m', u₀ := r.u₀, v₀ := r.v₀
        α := r.α, u' := r.u' ≫ φ.left, v' := r.v' ≫ φ.right
        sq' := by rw [Category.assoc, φ.w, ← Category.assoc, r.sq', Category.assoc] }
  | .unit r => .unit { j := r.j, u := r.u ≫ φ.left, v := r.v ≫ φ.right
                       sq := by rw [Category.assoc, φ.w, ← Category.assoc, r.sq, Category.assoc] }
  | .comp r => .comp { i := r.i, j := r.j, k := r.k, m₁ := r.m₁, m₂ := r.m₂
                       u := r.u ≫ φ.left, v := r.v ≫ φ.right
                       sq := by rw [Category.assoc, φ.w, ← Category.assoc, r.sq, Category.assoc] }
omit [HasPushouts C] [HasCoproducts.{w} C] in
lemma RelationProblem.map_nat {A : StrictDoubleFunctor J (SquareDouble C)}
    {f g : Arrow C} (φ : f ⟶ g) (r : NatProblem A f) :
    (RelationProblem.nat r).map φ = .nat
      { j := r.j, k := r.k, j' := r.j', k' := r.k', m := r.m, m' := r.m', u₀ := r.u₀, v₀ := r.v₀
        α := r.α, u' := r.u' ≫ φ.left, v' := r.v' ≫ φ.right
        sq' := by rw [Category.assoc, φ.w, ← Category.assoc, r.sq', Category.assoc] } := rfl
omit [HasPushouts C] [HasCoproducts.{w} C] in
lemma RelationProblem.map_unit {A : StrictDoubleFunctor J (SquareDouble C)}
    {f g : Arrow C} (φ : f ⟶ g) (r : UnitProblem A f) :
    (RelationProblem.unit r).map φ = .unit
      { j := r.j, u := r.u ≫ φ.left, v := r.v ≫ φ.right
        sq := by rw [Category.assoc, φ.w, ← Category.assoc, r.sq, Category.assoc] } := rfl
omit [HasPushouts C] [HasCoproducts.{w} C] in
lemma RelationProblem.map_comp_prob {A : StrictDoubleFunctor J (SquareDouble C)}
    {f g : Arrow C} (φ : f ⟶ g) (r : CompProblem A f) :
    (RelationProblem.comp r).map φ = .comp
      { i := r.i, j := r.j, k := r.k, m₁ := r.m₁, m₂ := r.m₂
        u := r.u ≫ φ.left, v := r.v ≫ φ.right
        sq := by rw [Category.assoc, φ.w, ← Category.assoc, r.sq, Category.assoc] } := rfl
omit [HasPushouts C] [HasCoproducts.{w} C] in
lemma RelationProblem.map_id {A : StrictDoubleFunctor J (SquareDouble C)}
    {f : Arrow C} (r : RelationProblem A f) : r.map (𝟙 f) = r := by
  cases r with
  | nat r => cases r; simp [map]
  | unit r => cases r; simp [map]
  | comp r => cases r; simp [map]
omit [HasPushouts C] [HasCoproducts.{w} C] in
lemma RelationProblem.map_comp {A : StrictDoubleFunctor J (SquareDouble C)}
    {f g h : Arrow C} (φ : f ⟶ g) (ψ : g ⟶ h) (r : RelationProblem A f) :
    r.map (φ ≫ ψ) = (r.map φ).map ψ := by
  cases r with
  | nat r => cases r; simp [map]
  | unit r => cases r; simp [map]
  | comp r => cases r; simp [map]
omit [HasPushouts C] [HasCoproducts.{w} C] in
lemma RelationProblem.map_codObj {A : StrictDoubleFunctor J (SquareDouble C)}
    {f g : Arrow C} (φ : f ⟶ g) (r : RelationProblem A f) : (r.map φ).codObj = r.codObj := by
  cases r <;> rfl
omit [HasPushouts C] [HasCoproducts.{w} C] in
lemma RelationProblem.map_codMap {A : StrictDoubleFunctor J (SquareDouble C)}
    {f g : Arrow C} (φ : f ⟶ g) (r : RelationProblem A f) :
    (r.map φ).codMap = eqToHom (RelationProblem.map_codObj φ r) ≫ r.codMap ≫ φ.right := by
  cases r with
  | nat r =>
    change SquareDouble.toHom (A.map r.v₀) ≫ r.v' ≫ φ.right =
      eqToHom rfl ≫ (SquareDouble.toHom (A.map r.v₀) ≫ r.v') ≫ φ.right
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  | unit r =>
    change r.v ≫ φ.right = eqToHom rfl ≫ r.v ≫ φ.right
    simp only [eqToHom_refl, Category.id_comp]
  | comp r =>
    change r.v ≫ φ.right = eqToHom rfl ≫ r.v ≫ φ.right
    simp only [eqToHom_refl, Category.id_comp]
omit [StrictDoubleCategory.{w, w, w} J] [HasPushouts C] [HasCoproducts.{w} C] in
private lemma eqToHom_comp_sigma_ι_of_eq {ι : Type w} {f : ι → C} [HasCoproduct f]
    {i j : ι} {X : C} (h : i = j) (hX : X = f i) :
    eqToHom hX ≫ Sigma.ι f i = eqToHom (hX.trans (congrArg f h)) ≫ Sigma.ι f j := by
  subst h; rfl
/-- Coproduct of codomains of all coherence relations against `f`. -/
noncomputable abbrev garnerRelObj (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) : C :=
  ∐ fun r : RelationProblem A f ↦ r.codObj
/-- Canonical projection `garnerRelObj A f ⟶ f.right`. -/
noncomputable def garnerRelProj (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    garnerRelObj A f ⟶ f.right := Sigma.desc fun r ↦ r.codMap
/-- Garner's relation-indexing endofunctor `G : Arrow C ⥤ Arrow C`. -/
noncomputable def garnerG (A : StrictDoubleFunctor J (SquareDouble C)) : Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (garnerRelProj A f)
  map {f g} φ :=
    Arrow.homMk
      (Sigma.desc fun r ↦ eqToHom (RelationProblem.map_codObj φ r).symm ≫
        Sigma.ι (fun s : RelationProblem A g ↦ s.codObj) (r.map φ)) φ.right
      (Sigma.hom_ext _ _ fun r ↦ by
        dsimp [garnerRelProj]
        rw [← Category.assoc, Sigma.ι_comp_desc, Category.assoc, Sigma.ι_comp_desc,
          RelationProblem.map_codMap, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          ← Category.assoc, Sigma.ι_comp_desc])
  map_id f := by
    ext
    · apply Sigma.hom_ext; intro r; dsimp
      rw [Sigma.ι_comp_desc, Category.comp_id,
        eqToHom_comp_sigma_ι_of_eq (RelationProblem.map_id r), eqToHom_refl, Category.id_comp]
    · simp
  map_comp φ ψ := by
    ext
    · apply Sigma.hom_ext; intro r; dsimp
      simp only [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.assoc, eqToHom_trans_assoc]
      exact eqToHom_comp_sigma_ι_of_eq (RelationProblem.map_comp φ ψ r) _
    · simp
omit [HasPushouts C] in
@[simp] lemma garnerG_obj (A : StrictDoubleFunctor J (SquareDouble C)) (f : Arrow C) :
    (garnerG A).obj f = Arrow.mk (garnerRelProj A f) := rfl
omit [HasPushouts C] in
@[simp] lemma garnerG_map_right (A : StrictDoubleFunctor J (SquareDouble C)) {f g : Arrow C}
    (φ : f ⟶ g) : ((garnerG A).map φ).right = φ.right := rfl
omit [HasPushouts C] in
@[reassoc (attr := simp)]
lemma garnerG_ι_comp_map_left (A : StrictDoubleFunctor J (SquareDouble C))
    {f g : Arrow C} (φ : f ⟶ g) (r : RelationProblem A f) :
    Sigma.ι (fun q : RelationProblem A f ↦ q.codObj) r ≫ ((garnerG A).map φ).left =
      eqToHom (RelationProblem.map_codObj φ r).symm ≫
        Sigma.ι (fun s : RelationProblem A g ↦ s.codObj) (r.map φ) :=
  Sigma.ι_comp_desc _ _
/-- Coproduct leg defining the left component of `garnerSigma A`. -/
noncomputable def relationSigmaLeg
    (A : StrictDoubleFunctor J (SquareDouble C)) {f : Arrow C} :
    (r : RelationProblem A f) → r.codObj ⟶ garnerMid A ((garnerF A).obj f)
  | .nat r => garnerLift A f r.leftProblem ≫ garnerInl A ((garnerF A).obj f)
  | .unit r => garnerLift A f r.toLiftingProblem ≫ garnerInl A ((garnerF A).obj f)
  | .comp r => garnerLift A ((garnerF A).obj f) r.secondProblem
/-- Coproduct leg defining the left component of `garnerTau A`. -/
noncomputable def relationTauLeg
    (A : StrictDoubleFunctor J (SquareDouble C)) {f : Arrow C} :
    (r : RelationProblem A f) → r.codObj ⟶ garnerMid A f
  | .nat r => SquareDouble.toHom (A.map r.v₀) ≫ garnerLift A f r.rightProblem
  | .unit r => r.u ≫ garnerInl A f
  | .comp r => garnerLift A f r.compProblem
/-- Two-step natural transformation `σ : garnerG A ⟶ garnerF A ⋙ garnerF A`. -/
noncomputable def garnerSigma (A : StrictDoubleFunctor J (SquareDouble C)) :
    garnerG A ⟶ garnerF A ⋙ garnerF A where
  app f :=
    Arrow.homMk
      (Sigma.desc fun r ↦ relationSigmaLeg A r :
        garnerRelObj A f ⟶ garnerMid A ((garnerF A).obj f)) (𝟙 f.right)
      (Sigma.hom_ext _ _ fun r ↦ by
        change Sigma.ι _ r ≫ (Sigma.desc fun q ↦ relationSigmaLeg A q) ≫
            garnerProj A ((garnerF A).obj f) =
          Sigma.ι _ r ≫ (Sigma.desc fun q ↦ q.codMap) ≫ 𝟙 f.right
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.comp_id]
        cases r with
        | nat r =>
          dsimp [relationSigmaLeg, RelationProblem.codMap, RelationProblem.codObj,
            NatProblem.leftProblem]
          rw [Category.assoc, garnerInl_comp_garnerProj]
          exact garnerLift_comp_garnerProj A f r.leftProblem
        | unit r =>
          dsimp [relationSigmaLeg, RelationProblem.codMap, RelationProblem.codObj,
            UnitProblem.toLiftingProblem]
          rw [Category.assoc, garnerInl_comp_garnerProj]
          exact garnerLift_comp_garnerProj A f r.toLiftingProblem
        | comp r =>
          dsimp [relationSigmaLeg, RelationProblem.codMap]
          exact garnerLift_comp_garnerProj A ((garnerF A).obj f) r.secondProblem)
  naturality {f g} φ := by
    ext
    · apply Sigma.hom_ext; intro r
      change Sigma.ι _ r ≫
          (Sigma.desc fun q ↦ eqToHom (RelationProblem.map_codObj φ q).symm ≫
            Sigma.ι (fun s : RelationProblem A g ↦ s.codObj) (q.map φ)) ≫
          (Sigma.desc fun q ↦ relationSigmaLeg A q) =
        Sigma.ι _ r ≫ (Sigma.desc fun q ↦ relationSigmaLeg A q) ≫
          garnerMidMap A ((garnerF A).map φ)
      rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
      cases r with
      | nat r =>
        erw [eqToHom_refl, Category.id_comp]
        dsimp [relationSigmaLeg, RelationProblem.map, RelationProblem.codObj,
          NatProblem.leftProblem]
        rw [Category.assoc]; erw [garnerInl_comp_garnerMidMap]
        rw [← Category.assoc (garnerLift A f _)]; erw [garnerLift_comp_garnerMidMap]
        congr 2; ext <;> simp [LiftingProblem.map, Category.assoc]
      | unit r =>
        erw [eqToHom_refl, Category.id_comp]
        dsimp [relationSigmaLeg, RelationProblem.map, RelationProblem.codObj,
          UnitProblem.toLiftingProblem]
        rw [Category.assoc]
        erw [garnerInl_comp_garnerMidMap, ← Category.assoc, garnerLift_comp_garnerMidMap]; rfl
      | comp r =>
        erw [eqToHom_refl, Category.id_comp]
        dsimp [relationSigmaLeg, RelationProblem.map, RelationProblem.codObj]
        erw [garnerLift_comp_garnerMidMap]
        congr 1; ext <;> first
          | rfl
          | (simp only [CompProblem.secondProblem, LiftingProblem.map, garnerF_obj,
              garnerF_map_left, garnerLift_comp_garnerMidMap, CompProblem.firstProblem]
             congr 1; ext <;> simp [Category.assoc])
    · change φ.right ≫ 𝟙 g.right = 𝟙 f.right ≫ φ.right
      rw [Category.comp_id, Category.id_comp]
/-- Single-step natural transformation `τ : garnerG A ⟶ garnerF A`. -/
noncomputable def garnerTau (A : StrictDoubleFunctor J (SquareDouble C)) :
    garnerG A ⟶ garnerF A where
  app f :=
    Arrow.homMk
      (Sigma.desc fun r ↦ relationTauLeg A r : garnerRelObj A f ⟶ garnerMid A f) (𝟙 f.right)
      (Sigma.hom_ext _ _ fun r ↦ by
        change Sigma.ι _ r ≫ (Sigma.desc fun q ↦ relationTauLeg A q) ≫ garnerProj A f =
          Sigma.ι _ r ≫ (Sigma.desc fun q ↦ q.codMap) ≫ 𝟙 f.right
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.comp_id]
        cases r with
        | nat r =>
          dsimp [relationTauLeg, RelationProblem.codMap, RelationProblem.codObj,
            NatProblem.rightProblem]
          rw [Category.assoc, garnerLift_comp_garnerProj]
        | unit r =>
          dsimp [relationTauLeg, RelationProblem.codMap, RelationProblem.codObj]
          rw [Category.assoc, garnerInl_comp_garnerProj, r.sq, A.mapPro_hId]
          exact Category.id_comp r.v
        | comp r =>
          dsimp [relationTauLeg, RelationProblem.codMap]
          exact garnerLift_comp_garnerProj A f r.compProblem)
  naturality {f g} φ := by
    ext
    · apply Sigma.hom_ext; intro r
      change Sigma.ι _ r ≫
          (Sigma.desc fun q ↦ eqToHom (RelationProblem.map_codObj φ q).symm ≫
            Sigma.ι (fun s : RelationProblem A g ↦ s.codObj) (q.map φ)) ≫
          (Sigma.desc fun q ↦ relationTauLeg A q) =
        Sigma.ι _ r ≫ (Sigma.desc fun q ↦ relationTauLeg A q) ≫ garnerMidMap A φ
      rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
      cases r with
      | nat r =>
        erw [eqToHom_refl, Category.id_comp]
        dsimp [relationTauLeg, RelationProblem.map, RelationProblem.codObj,
          NatProblem.rightProblem]
        rw [Category.assoc, garnerLift_comp_garnerMidMap]; rfl
      | unit r =>
        erw [eqToHom_refl, Category.id_comp]
        dsimp [relationTauLeg, RelationProblem.map, RelationProblem.codObj]
        rw [Category.assoc, Category.assoc, garnerInl_comp_garnerMidMap]
      | comp r =>
        erw [eqToHom_refl, Category.id_comp]
        dsimp [relationTauLeg, RelationProblem.map, RelationProblem.codObj]
        erw [garnerLift_comp_garnerMidMap]; rfl
    · change φ.right ≫ 𝟙 g.right = 𝟙 f.right ≫ φ.right
      rw [Category.comp_id, Category.id_comp]
end FunctorFG
section Equivalence
variable [HasPushouts C] [HasCoproducts.{w} C]
    (A : StrictDoubleFunctor J (SquareDouble C))
/-- Left component `garnerMid A X.a ⟶ X.a.left` of a Garner special algebra structure map. -/
noncomputable def saStrL
    (X : SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A)) :
    garnerMid A X.a ⟶ X.a.left := X.str.left
private noncomputable def saInlF
    (X : SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A)) :
    garnerMid A X.a ⟶ garnerMid A ((garnerF A).obj X.a) :=
  garnerInl A ((garnerF A).obj X.a)
private lemma sa_unitL
    (X : SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A)) :
    garnerInl A X.a ≫ saStrL A X = 𝟙 X.a.left := congrArg Arrow.Hom.left X.unit
private lemma sa_unitR
    (X : SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A)) :
    X.str.right = 𝟙 X.a.right := by
  have h : 𝟙 X.a.right ≫ X.str.right = 𝟙 X.a.right := congrArg Arrow.Hom.right X.unit
  exact (Category.id_comp _).symm.trans h
private lemma sa_proj
    (X : SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A)) :
    saStrL A X ≫ X.a.hom = garnerProj A X.a := by
  have hw : saStrL A X ≫ X.a.hom = garnerProj A X.a ≫ X.str.right := X.str.w
  rw [sa_unitR A X, Category.comp_id] at hw; exact hw
private lemma sa_inlMid
    (X : SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A)) :
    saInlF A X ≫ garnerMidMap A X.str ≫ saStrL A X = saStrL A X := by
  have hnat : saStrL A X ≫ garnerInl A X.a = saInlF A X ≫ garnerMidMap A X.str :=
    congrArg Arrow.Hom.left ((garnerEta A).naturality X.str)
  rw [← Category.assoc, ← hnat, Category.assoc, sa_unitL A X, Category.comp_id]
/-- Functor sending a Garner special algebra to the corresponding right `A`-lifting algebra. -/
noncomputable def specialAlgebraToRightLiftingAlg :
    SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A) ⥤
      RightLiftingAlg A where
  obj X :=
    { arrow := X.a
      lift := fun {j k} m u v sq ↦ garnerLift A X.a ⟨j, k, m, u, v, sq⟩ ≫ saStrL A X
      fac_left := fun {j k} m u v sq ↦ by
        rw [← Category.assoc, mapPro_comp_garnerLift A X.a ⟨j, k, m, u, v, sq⟩,
          Category.assoc, sa_unitL A X, Category.comp_id]
      fac_right := fun m u v sq ↦ by
        rw [Category.assoc, sa_proj A X, garnerLift_comp_garnerProj]
      naturality := fun {j k j' k' m m' u₀ v₀} α u' v' sq' ↦ by
        let np : NatProblem A X.a := ⟨j, k, j', k', m, m', u₀, v₀, α, u', v', sq'⟩
        have hsp := congrArg
          (fun k : garnerRelObj A X.a ⟶ X.a.left ↦
            Sigma.ι (fun s : RelationProblem A X.a ↦ s.codObj) (.nat np) ≫ k)
          (congrArg Arrow.Hom.left X.special)
        change Sigma.ι _ (.nat np) ≫ (Sigma.desc fun q ↦ relationSigmaLeg A q) ≫
            garnerMidMap A X.str ≫ saStrL A X =
          Sigma.ι _ (.nat np) ≫ (Sigma.desc fun q ↦ relationTauLeg A q) ≫ saStrL A X at hsp
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc] at hsp
        change (garnerLift A X.a np.leftProblem ≫ saInlF A X) ≫
            garnerMidMap A X.str ≫ saStrL A X =
          (SquareDouble.toHom (A.map np.v₀) ≫ garnerLift A X.a np.rightProblem) ≫
            saStrL A X at hsp
        dsimp only [NatProblem.leftProblem, NatProblem.rightProblem] at hsp
        rw [Category.assoc, sa_inlMid A X, Category.assoc] at hsp; exact hsp
      hId_law := fun j u v sq ↦ by
        let up : UnitProblem A X.a := ⟨j, u, v, sq⟩
        have hsp := congrArg
          (fun k : garnerRelObj A X.a ⟶ X.a.left ↦
            Sigma.ι (fun s : RelationProblem A X.a ↦ s.codObj) (.unit up) ≫ k)
          (congrArg Arrow.Hom.left X.special)
        change Sigma.ι _ (.unit up) ≫ (Sigma.desc fun q ↦ relationSigmaLeg A q) ≫
            garnerMidMap A X.str ≫ saStrL A X =
          Sigma.ι _ (.unit up) ≫ (Sigma.desc fun q ↦ relationTauLeg A q) ≫ saStrL A X at hsp
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc] at hsp
        change (garnerLift A X.a up.toLiftingProblem ≫ saInlF A X) ≫
            garnerMidMap A X.str ≫ saStrL A X =
          (up.u ≫ garnerInl A X.a) ≫ saStrL A X at hsp
        rw [Category.assoc, sa_inlMid A X, Category.assoc, sa_unitL A X, Category.comp_id] at hsp
        exact hsp
      hComp_law := fun {i j k} m₁ m₂ u v sq ↦ by
        let cp : CompProblem A X.a := ⟨i, j, k, m₁, m₂, u, v, sq⟩
        have hsp := congrArg
          (fun k : garnerRelObj A X.a ⟶ X.a.left ↦
            Sigma.ι (fun s : RelationProblem A X.a ↦ s.codObj) (.comp cp) ≫ k)
          (congrArg Arrow.Hom.left X.special)
        change Sigma.ι _ (.comp cp) ≫ (Sigma.desc fun q ↦ relationSigmaLeg A q) ≫
            garnerMidMap A X.str ≫ saStrL A X =
          Sigma.ι _ (.comp cp) ≫ (Sigma.desc fun q ↦ relationTauLeg A q) ≫ saStrL A X at hsp
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc] at hsp
        change garnerLift A ((garnerF A).obj X.a) cp.secondProblem ≫
            garnerMidMap A X.str ≫ saStrL A X =
          garnerLift A X.a cp.compProblem ≫ saStrL A X at hsp
        rw [← Category.assoc, garnerLift_comp_garnerMidMap] at hsp
        let q₂ : LiftingProblem A X.a :=
          ⟨j, k, m₂, garnerLift A X.a ⟨i, j, m₁, u, A.mapPro m₂ ≫ v, by
              simpa [A.mapPro_hComp, Category.assoc] using sq⟩ ≫ saStrL A X, v, by
            rw [Category.assoc, sa_proj A X, garnerLift_comp_garnerProj]⟩
        have hpmap : cp.secondProblem.map X.str = q₂ := by
          ext <;> simp [LiftingProblem.map, CompProblem.secondProblem, CompProblem.firstProblem,
            sa_unitR A X, saStrL, cp, q₂]
        have hcongr : ∀ (p₁ p₂ : LiftingProblem A X.a), p₁ = p₂ →
            (garnerLift A X.a p₁ ≫ saStrL A X) ≍ (garnerLift A X.a p₂ ≫ saStrL A X) :=
          fun _ _ h ↦ by cases h; rfl
        have hstep : garnerLift A X.a (cp.secondProblem.map X.str) ≫ saStrL A X =
            garnerLift A X.a q₂ ≫ saStrL A X := eq_of_heq (hcongr _ _ hpmap)
        exact hsp.symm.trans hstep }
  map {X₁ X₂} φ :=
    { hom := φ.f
      lift_hom := fun m u v sq ↦ by
        have hfh : garnerMidMap A φ.f ≫ saStrL A X₂ = saStrL A X₁ ≫ φ.f.left :=
          congrArg Arrow.Hom.left φ.h
        let p : LiftingProblem A X₁.a := ⟨_, _, m, u, v, sq⟩
        change (garnerLift A X₁.a p ≫ saStrL A X₁) ≫ φ.f.left =
          garnerLift A X₂.a (p.map φ.f) ≫ saStrL A X₂
        rw [Category.assoc, ← hfh, ← Category.assoc, garnerLift_comp_garnerMidMap]; rfl }
@[simp] lemma specialAlgebraToRightLiftingAlg_obj_arrow
    (X : SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A)) :
    ((specialAlgebraToRightLiftingAlg A).obj X).arrow = X.a := rfl
@[simp] lemma specialAlgebraToRightLiftingAlg_map_hom
    {X₁ X₂ : SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A)}
    (φ : X₁ ⟶ X₂) : ((specialAlgebraToRightLiftingAlg A).map φ).hom = φ.f := rfl
/-- Left component of the Garner `garnerF A`-algebra structure induced by
`Y : RightLiftingAlg A`. -/
noncomputable def rightLiftingAlgStrLeft (Y : RightLiftingAlg A) :
    garnerMid A Y.arrow ⟶ Y.arrow.left :=
  pushout.desc (𝟙 Y.arrow.left) (Sigma.desc fun p ↦ Y.lift p.m p.u p.v p.sq)
    (Sigma.hom_ext _ _ fun p ↦ by simp [garnerAttach, garnerCell])
@[reassoc (attr := simp)]
lemma garnerInl_comp_rightLiftingAlgStrLeft (Y : RightLiftingAlg A) :
    garnerInl A Y.arrow ≫ rightLiftingAlgStrLeft A Y = 𝟙 Y.arrow.left := pushout.inl_desc _ _ _
@[reassoc (attr := simp)]
lemma garnerInr_comp_rightLiftingAlgStrLeft (Y : RightLiftingAlg A) :
    garnerInr A Y.arrow ≫ rightLiftingAlgStrLeft A Y = Sigma.desc fun p ↦ Y.lift p.m p.u p.v p.sq :=
  pushout.inr_desc _ _ _
@[reassoc (attr := simp)]
lemma garnerLift_comp_rightLiftingAlgStrLeft (Y : RightLiftingAlg A)
    (p : LiftingProblem A Y.arrow) :
    garnerLift A Y.arrow p ≫ rightLiftingAlgStrLeft A Y = Y.lift p.m p.u p.v p.sq := by
  unfold garnerLift; rw [Category.assoc, garnerInr_comp_rightLiftingAlgStrLeft, Sigma.ι_comp_desc]
/-- Garner `garnerF A`-algebra structure map induced by `Y : RightLiftingAlg A`. -/
noncomputable def rightLiftingAlgStr (Y : RightLiftingAlg A) :
    (garnerF A).obj Y.arrow ⟶ Y.arrow :=
  Arrow.homMk (rightLiftingAlgStrLeft A Y) (𝟙 Y.arrow.right) (by
    change rightLiftingAlgStrLeft A Y ≫ Y.arrow.hom = garnerProj A Y.arrow ≫ 𝟙 Y.arrow.right
    apply pushout.hom_ext
    · change garnerInl A Y.arrow ≫ rightLiftingAlgStrLeft A Y ≫ Y.arrow.hom =
        garnerInl A Y.arrow ≫ garnerProj A Y.arrow ≫ 𝟙 Y.arrow.right
      rw [← Category.assoc, garnerInl_comp_rightLiftingAlgStrLeft, Category.id_comp,
        ← Category.assoc, garnerInl_comp_garnerProj, Category.comp_id]
    · apply Sigma.hom_ext; intro p
      change Sigma.ι _ p ≫ garnerInr A Y.arrow ≫ rightLiftingAlgStrLeft A Y ≫ Y.arrow.hom =
        Sigma.ι _ p ≫ garnerInr A Y.arrow ≫ garnerProj A Y.arrow ≫ 𝟙 Y.arrow.right
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      change (garnerLift A Y.arrow p ≫ rightLiftingAlgStrLeft A Y) ≫ Y.arrow.hom =
        (garnerLift A Y.arrow p ≫ garnerProj A Y.arrow) ≫ 𝟙 Y.arrow.right
      rw [garnerLift_comp_rightLiftingAlgStrLeft, Y.fac_right,
        garnerLift_comp_garnerProj, Category.comp_id])
@[simp] lemma rightLiftingAlgStr_left (Y : RightLiftingAlg A) :
    (rightLiftingAlgStr A Y).left = rightLiftingAlgStrLeft A Y := rfl
@[simp] lemma rightLiftingAlgStr_right (Y : RightLiftingAlg A) :
    (rightLiftingAlgStr A Y).right = 𝟙 Y.arrow.right := rfl
/-- Functor sending a right `A`-lifting algebra to the corresponding Garner special algebra. -/
noncomputable def rightLiftingAlgToSpecialAlgebra :
    RightLiftingAlg A ⥤
      SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A) where
  obj Y :=
    { a := Y.arrow, str := rightLiftingAlgStr A Y
      unit := by
        ext
        · change garnerInl A Y.arrow ≫ (rightLiftingAlgStr A Y).left = 𝟙 Y.arrow.left
          rw [rightLiftingAlgStr_left, garnerInl_comp_rightLiftingAlgStrLeft]
        · change 𝟙 Y.arrow.right ≫ (rightLiftingAlgStr A Y).right = 𝟙 Y.arrow.right
          rw [rightLiftingAlgStr_right, Category.id_comp]
      special := by
        let inlF : garnerMid A Y.arrow ⟶ garnerMid A ((garnerF A).obj Y.arrow) :=
          garnerInl A ((garnerF A).obj Y.arrow)
        have hInlMid : inlF ≫ garnerMidMap A (rightLiftingAlgStr A Y) ≫
            rightLiftingAlgStrLeft A Y = rightLiftingAlgStrLeft A Y := by
          have hnat : rightLiftingAlgStrLeft A Y ≫ garnerInl A Y.arrow =
              inlF ≫ garnerMidMap A (rightLiftingAlgStr A Y) :=
            congrArg Arrow.Hom.left ((garnerEta A).naturality (rightLiftingAlgStr A Y))
          rw [← Category.assoc, ← hnat, Category.assoc,
            garnerInl_comp_rightLiftingAlgStrLeft, Category.comp_id]
        ext
        · apply Sigma.hom_ext; intro r
          change Sigma.ι _ r ≫ (Sigma.desc fun q ↦ relationSigmaLeg A q) ≫
              garnerMidMap A (rightLiftingAlgStr A Y) ≫ rightLiftingAlgStrLeft A Y =
            Sigma.ι _ r ≫ (Sigma.desc fun q ↦ relationTauLeg A q) ≫ rightLiftingAlgStrLeft A Y
          rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
          cases r with
          | nat r =>
            change (garnerLift A Y.arrow r.leftProblem ≫ inlF) ≫
                garnerMidMap A (rightLiftingAlgStr A Y) ≫ rightLiftingAlgStrLeft A Y =
              (SquareDouble.toHom (A.map r.v₀) ≫ garnerLift A Y.arrow r.rightProblem) ≫
                rightLiftingAlgStrLeft A Y
            dsimp only [NatProblem.leftProblem, NatProblem.rightProblem]
            rw [Category.assoc, hInlMid, garnerLift_comp_rightLiftingAlgStrLeft,
              Category.assoc, garnerLift_comp_rightLiftingAlgStrLeft]
            exact Y.naturality r.α r.u' r.v' r.sq'
          | unit r =>
            change (garnerLift A Y.arrow r.toLiftingProblem ≫ inlF) ≫
                garnerMidMap A (rightLiftingAlgStr A Y) ≫ rightLiftingAlgStrLeft A Y =
              (r.u ≫ garnerInl A Y.arrow) ≫ rightLiftingAlgStrLeft A Y
            rw [Category.assoc, hInlMid, garnerLift_comp_rightLiftingAlgStrLeft,
              Category.assoc, garnerInl_comp_rightLiftingAlgStrLeft, Category.comp_id]
            exact Y.hId_law r.j r.u r.v r.sq
          | comp r =>
            change garnerLift A ((garnerF A).obj Y.arrow) r.secondProblem ≫
                garnerMidMap A (rightLiftingAlgStr A Y) ≫ rightLiftingAlgStrLeft A Y =
              garnerLift A Y.arrow r.compProblem ≫ rightLiftingAlgStrLeft A Y
            rw [← Category.assoc, garnerLift_comp_garnerMidMap,
              garnerLift_comp_rightLiftingAlgStrLeft]
            let q₂ : LiftingProblem A Y.arrow :=
              ⟨r.j, r.k, r.m₂, Y.lift r.m₁ r.u ((A.mapPro r.m₂) ≫ r.v) (by
                  simpa [A.mapPro_hComp, Category.assoc] using r.sq), r.v,
                Y.fac_right _ _ _ _⟩
            have hpmap : r.secondProblem.map (rightLiftingAlgStr A Y) = q₂ := by
              ext <;> simp [LiftingProblem.map, CompProblem.secondProblem, CompProblem.firstProblem,
                garnerLift_comp_rightLiftingAlgStrLeft, q₂]
            have hcongr : ∀ (p₁ p₂ : LiftingProblem A Y.arrow), p₁ = p₂ →
                (garnerLift A Y.arrow p₁ ≫ rightLiftingAlgStrLeft A Y) ≍
                (garnerLift A Y.arrow p₂ ≫ rightLiftingAlgStrLeft A Y) :=
              fun _ _ h ↦ by cases h; rfl
            have hstep : garnerLift A Y.arrow (r.secondProblem.map (rightLiftingAlgStr A Y)) ≫
                rightLiftingAlgStrLeft A Y = garnerLift A Y.arrow q₂ ≫ rightLiftingAlgStrLeft A Y :=
              eq_of_heq (hcongr _ _ hpmap)
            exact hstep.trans ((garnerLift_comp_rightLiftingAlgStrLeft A Y q₂).trans
              (Y.hComp_law r.m₁ r.m₂ r.u r.v r.sq).symm)
        · change 𝟙 Y.arrow.right ≫ 𝟙 Y.arrow.right ≫ 𝟙 Y.arrow.right =
            𝟙 Y.arrow.right ≫ 𝟙 Y.arrow.right
          simp only [Category.id_comp] }
  map {Y₁ Y₂} ψ :=
    { f := ψ.hom
      h := by
        ext
        · change garnerMidMap A ψ.hom ≫ rightLiftingAlgStrLeft A Y₂ =
            rightLiftingAlgStrLeft A Y₁ ≫ ψ.hom.left
          apply pushout.hom_ext
          · change garnerInl A Y₁.arrow ≫ garnerMidMap A ψ.hom ≫ rightLiftingAlgStrLeft A Y₂ =
              garnerInl A Y₁.arrow ≫ rightLiftingAlgStrLeft A Y₁ ≫ ψ.hom.left
            rw [← Category.assoc, garnerInl_comp_garnerMidMap, Category.assoc,
              garnerInl_comp_rightLiftingAlgStrLeft, Category.comp_id,
              ← Category.assoc, garnerInl_comp_rightLiftingAlgStrLeft, Category.id_comp]
          · apply Sigma.hom_ext; intro p
            change Sigma.ι _ p ≫ garnerInr A Y₁.arrow ≫
                garnerMidMap A ψ.hom ≫ rightLiftingAlgStrLeft A Y₂ =
              Sigma.ι _ p ≫ garnerInr A Y₁.arrow ≫ rightLiftingAlgStrLeft A Y₁ ≫ ψ.hom.left
            rw [← Category.assoc (Sigma.ι _ p), ← Category.assoc (Sigma.ι _ p)]
            change garnerLift A Y₁.arrow p ≫ garnerMidMap A ψ.hom ≫ rightLiftingAlgStrLeft A Y₂ =
              garnerLift A Y₁.arrow p ≫ rightLiftingAlgStrLeft A Y₁ ≫ ψ.hom.left
            rw [← Category.assoc, garnerLift_comp_garnerMidMap]
            exact (garnerLift_comp_rightLiftingAlgStrLeft A Y₂ (p.map ψ.hom)).trans
              ((ψ.lift_hom p.m p.u p.v p.sq).symm.trans
                ((congrArg (· ≫ ψ.hom.left)
                  (garnerLift_comp_rightLiftingAlgStrLeft A Y₁ p).symm).trans
                  (Category.assoc _ _ _)))
        · change ψ.hom.right ≫ 𝟙 Y₂.arrow.right = 𝟙 Y₁.arrow.right ≫ ψ.hom.right
          rw [Category.comp_id, Category.id_comp] }
@[simp] lemma rightLiftingAlgToSpecialAlgebra_obj_a (Y : RightLiftingAlg A) :
    ((rightLiftingAlgToSpecialAlgebra A).obj Y).a = Y.arrow := rfl
@[simp] lemma rightLiftingAlgToSpecialAlgebra_map_f {Y₁ Y₂ : RightLiftingAlg A} (ψ : Y₁ ⟶ Y₂) :
    ((rightLiftingAlgToSpecialAlgebra A).map ψ).f = ψ.hom := rfl
lemma specialAlgebra_ext_of_a_eq
    {X Y : SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A)}
    (ha : X.a = Y.a)
    (hstr : eqToHom (congrArg (garnerF A).obj ha.symm) ≫ X.str ≫ eqToHom ha = Y.str) :
    X = Y := by
  rcases X with ⟨⟨⟨a₁, str₁⟩, u₁⟩, sp₁⟩; rcases Y with ⟨⟨⟨a₂, str₂⟩, u₂⟩, sp₂⟩
  dsimp at ha; subst ha
  have h1 : eqToHom (congrArg (garnerF A).obj (Eq.symm (Eq.refl a₁))) = 𝟙 _ := eqToHom_refl _ _
  have h2 : eqToHom (Eq.refl a₁) = 𝟙 _ := eqToHom_refl _ _
  rw [h1, h2, Category.id_comp, Category.comp_id] at hstr; cases hstr; rfl
/-- Presentation equivalence `SpecialAlgebra (garnerF A) ... ≌ RightLiftingAlg A`. -/
noncomputable def specialAlgebraGarnerEquivRightLiftingAlg :
    SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A) ≌
      RightLiftingAlg A where
  functor := specialAlgebraToRightLiftingAlg A; inverse := rightLiftingAlgToSpecialAlgebra A
  unitIso := NatIso.ofComponents (fun X ↦
    eqToIso (specialAlgebra_ext_of_a_eq A rfl (by
      erw [eqToHom_refl, Category.id_comp, Category.comp_id]; ext
      · change saStrL A X = rightLiftingAlgStrLeft A ((specialAlgebraToRightLiftingAlg A).obj X)
        apply pushout.hom_ext
        · exact (sa_unitL A X).trans
            (garnerInl_comp_rightLiftingAlgStrLeft A
              ((specialAlgebraToRightLiftingAlg A).obj X)).symm
        · apply Sigma.hom_ext; intro p
          exact (Category.assoc _ _ _).symm.trans
            ((garnerLift_comp_rightLiftingAlgStrLeft A
              ((specialAlgebraToRightLiftingAlg A).obj X) p).symm.trans (Category.assoc _ _ _))
      · exact sa_unitR A X)))
    (fun _ ↦ by
      apply SpecialAlgebra.Hom.ext
      have h1 : ∀ {Z₁ Z₂ : SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A)
          (garnerTau A)} (h : Z₁ = Z₂),
          (eqToHom h).f = eqToHom (congrArg (fun Z ↦ Z.a) h) := by rintro _ _ rfl; rfl
      dsimp only [Functor.id_map, Functor.comp_map, eqToIso.hom]
      rw [SpecialAlgebra.comp_f, SpecialAlgebra.comp_f, h1, h1]
      erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)
  counitIso := NatIso.ofComponents (fun Y ↦ eqToIso (by
      change ({ arrow := Y.arrow
                lift := fun {j k} m u v sq ↦
                  garnerLift A Y.arrow ⟨j, k, m, u, v, sq⟩ ≫ rightLiftingAlgStrLeft A Y
                fac_left := _, fac_right := _, naturality := _,
                hId_law := _, hComp_law := _ } : RightLiftingAlg A) = Y
      rcases Y with ⟨a, l, fl, fr, nat, hid, hcomp⟩
      congr 1
      refine congrArg (fun k {j} {k'} ↦ k j k') (funext fun j ↦ funext fun k ↦ ?_)
      funext m u v sq
      exact garnerLift_comp_rightLiftingAlgStrLeft A
        ⟨a, l, fl, fr, nat, hid, hcomp⟩ ⟨j, k, m, u, v, sq⟩))
    (fun _ ↦ by
      apply RightLiftingAlg.Hom.ext
      have h1 : ∀ {Z₁ Z₂ : RightLiftingAlg A} (h : Z₁ = Z₂),
          (eqToHom h).hom = eqToHom (congrArg RightLiftingAlg.arrow h) := by rintro _ _ rfl; rfl
      dsimp only [Functor.id_map, Functor.comp_map, eqToIso.hom]
      rw [RightLiftingAlg.comp_hom, RightLiftingAlg.comp_hom, h1, h1]
      erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)
  functor_unitIso_comp _ := by
    apply RightLiftingAlg.Hom.ext
    have h1 : ∀ {Z₁ Z₂ : SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A)
        (garnerTau A)} (h : Z₁ = Z₂),
        (eqToHom h).f = eqToHom (congrArg (fun Z ↦ Z.a) h) := by rintro _ _ rfl; rfl
    have h2 : ∀ {Z₁ Z₂ : RightLiftingAlg A} (h : Z₁ = Z₂),
        (eqToHom h).hom = eqToHom (congrArg RightLiftingAlg.arrow h) := by rintro _ _ rfl; rfl
    dsimp only [NatIso.ofComponents_hom_app, eqToIso.hom]
    rw [RightLiftingAlg.comp_hom, specialAlgebraToRightLiftingAlg_map_hom, h1, h2]
    erw [eqToHom_refl, Category.comp_id]; rfl

lemma specialAlgebraGarnerEquivRightLiftingAlg_counit_app_hom (Y : RightLiftingAlg A) :
    ((specialAlgebraGarnerEquivRightLiftingAlg A).counit.app Y).hom = 𝟙 Y.arrow := by
  have h1 : ∀ {Z₁ Z₂ : RightLiftingAlg A} (h : Z₁ = Z₂),
      (eqToHom h).hom = eqToHom (congrArg RightLiftingAlg.arrow h) := by rintro _ _ rfl; rfl
  dsimp [specialAlgebraGarnerEquivRightLiftingAlg]; rw [h1]; rfl

lemma specialAlgebraGarnerEquivRightLiftingAlg_unit_app_f
    (X : SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A)) :
    ((specialAlgebraGarnerEquivRightLiftingAlg A).unit.app X).f = 𝟙 X.a := by
  have h1 : ∀ {Z₁ Z₂ : SpecialAlgebra (garnerF A) (garnerG A) (garnerEta A)
      (garnerSigma A) (garnerTau A)} (h : Z₁ = Z₂),
      (eqToHom h).f = eqToHom (congrArg (fun Z ↦ Z.a) h) := by rintro _ _ rfl; rfl
  dsimp [specialAlgebraGarnerEquivRightLiftingAlg]; rw [h1]; rfl

end Equivalence
end GarnerPresentation
end Papers.arxiv_2607_25460
