module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Tay, Harsh Beohar, Charles Grellois,
   "A coalgebraic higher-order modal fixed-point logic", arXiv:2607.19160,
   https://arxiv.org/abs/2607.19160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19160.Semantics
public import Mathlib.CategoryTheory.Limits.WeakLimits.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.CategoryTheory.Types.Monomorphisms
import Mathlib.Data.Set.Finite.Basic
import Cslib.Probability.PMF
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Support, Canonical Modalities, and Finite-Support Objects

This module formalizes the support of an element in a $\mathbf{Set}$-endofunctor, the canonical
unary monotone predicate liftings $\Box$ and $\Diamond$, and the finite-support proposition from
Section 3 of Tay, Beohar, and Grellois, *A coalgebraic higher-order modal fixed-point logic*
(`arXiv:2607.19160`, `main.tex:494-515`, `635-694`).

## Main definitions

- `PreservesWeakLimitsOfShape`, `PreservesWeakWidePullbacks`,
  `PreservesWeakPullbacksAndIntersections`: preservation of weak wide pullbacks (`main.tex:496`)
  and the strictly weaker condition (weak binary pullbacks plus weak wide pullbacks of inclusions)
  satisfied by both `powersetFunctor` and `pmfFunctor`.
- `InSubobject`, `suppt`: membership in $FS \subseteq FX$ and support
  $\mathrm{suppt}(A) = \bigcap \{ S \subseteq X \mid A \in FS \}$ (`main.tex:498-503`).
- `boxLifting`, `diamondLifting`: canonical unary monotone predicate liftings $\Box$ and $\Diamond$
  (`BoxDiamond`, `main.tex:507-515`).
- `NonemptyFiniteSet`, `nonemptyFinPowersetFunctor`: the non-empty finite power set functor
  $\mathcal{P}_{\mathrm{fin}, \neq \varnothing}$ (`main.tex:639-643`).
- `powersetFunctor`, `pmfFunctor`, `powersetKappa`, `pmfUniformOnNonemptyFinite`: canonical
  instances for nondeterministic and probabilistic automata (`main.tex:546`).

## Main results

- `inSubobject_suppt`, `suppt_map`: $A \in F(\mathrm{suppt}(A))$ and
  $\mathrm{suppt}(Ff(A)) = f[\mathrm{suppt}(A)]$.
- `canonicalObjectWithFiniteSupport`: Proposition `CanonicalObjectWithFiniteSupport`
  (`main.tex:645-694`), $\mathrm{suppt}(\kappa_X(S)) = S$ for any monic natural transformation
  $\kappa : \mathcal{P}_{\mathrm{fin}, \neq \varnothing} \Rightarrow F$.
- `preservesWeakWidePullbacks_powerset`, `preservesWeakPullbacksAndIntersections_pmf`,
  `not_preservesWeakWidePullbacks_pmf`: verification for $\mathcal{P}$ and `PMF`, showing that
  `PMF` preserves weak binary pullbacks and arbitrary intersections while failing arbitrary
  infinite weak wide pullbacks.
-/

public section

namespace Papers.arxiv_2607_19160

open CategoryTheory CategoryTheory.Limits

universe u v w w'

/-! ### Weak Limit Preservation (`main.tex:496`) -/

/-- A functor `F : C ⥤ D` preserves weak limits of shape `J` if it maps every weak limit cone of
a diagram `K : J ⥤ C` to a weak limit cone of `K ⋙ F`. -/
class PreservesWeakLimitsOfShape (J : Type w) [Category.{w'} J]
    {C : Type*} [Category* C] {D : Type*} [Category* D] (F : C ⥤ D) : Prop where
  /-- Image of a weak limit cone under `F` is a weak limit cone. -/
  preserves : ∀ {K : J ⥤ C} {c : Cone K},
    Nonempty (IsWeakLimit c) → Nonempty (IsWeakLimit (F.mapCone c))

/-- A functor `F : Type u ⥤ Type u` preserves weak wide pullbacks if it preserves weak limits of
shape `WidePullbackShape J` for every index type `J : Type u` (`main.tex:496`). -/
abbrev PreservesWeakWidePullbacks (F : Type u ⥤ Type u) : Prop :=
  ∀ (J : Type u), PreservesWeakLimitsOfShape (WidePullbackShape J) F

/-- The canonical intersection cone for a family of subsets `S : J → Set X`, whose apex is
`⋂ j, S j` and whose legs are the subset inclusions into `S j` and `X`. -/
@[expose]
def intersectionCone {X : Type u} {J : Type u} (S : J → Set X) :
    Cone (WidePullbackShape.wideCospan X (fun j ↦ (S j : Type u))
      (fun j ↦ TypeCat.ofHom (Subtype.val : S j → X))) :=
  WidePullbackShape.mkCone
    (TypeCat.ofHom (Subtype.val : (⋂ j, S j : Set X) → X))
    (fun j ↦ TypeCat.ofHom fun x ↦ ⟨x.1, Set.mem_iInter.mp x.2 j⟩)
    (fun _ ↦ rfl)

/-- The canonical intersection cone is a (strict) limit cone in `Type u`. -/
def intersectionConeIsLimit {X : Type u} {J : Type u} (S : J → Set X) :
    IsLimit (intersectionCone S) where
  lift s := TypeCat.ofHom fun a ↦
    ⟨s.π.app none a, Set.mem_iInter.mpr fun j ↦ by
      have hw := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (s.w (.term j))) a
      change (s.π.app (some j) a).1 = s.π.app none a at hw
      rw [← hw]
      exact (s.π.app (some j) a).2⟩
  fac s j := by
    cases j with
    | none => rfl
    | some j =>
      ext a
      apply Subtype.ext
      exact (congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (s.w (.term j))) a).symm
  uniq s m hm := by
    ext a
    apply Subtype.ext
    exact congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (hm none)) a

/-- The canonical inverse-image pullback cone of `f : X → Y` along the inclusion `T ⊆ Y`. -/
@[expose]
def preimageCone {X Y : Type u} (f : X → Y) (T : Set Y) :
    Cone (cospan (TypeCat.ofHom f) (TypeCat.ofHom (Subtype.val : T → Y))) :=
  PullbackCone.mk
    (TypeCat.ofHom (Subtype.val : (f ⁻¹' T : Set X) → X))
    (TypeCat.ofHom fun x : (f ⁻¹' T : Set X) ↦ (⟨f x.1, x.2⟩ : T))
    rfl

/-- The canonical inverse-image cone is a (strict) pullback cone in `Type u`. -/
def preimageConeIsLimit {X Y : Type u} (f : X → Y) (T : Set Y) :
    IsLimit (preimageCone f T) :=
  PullbackCone.IsLimit.mk _
    (fun s ↦ TypeCat.ofHom fun a ↦
      ⟨s.fst a, by
        have hw := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) s.condition) a
        change f (s.fst a) = (s.snd a).1 at hw
        change f (s.fst a) ∈ T
        rw [hw]
        exact (s.snd a).2⟩)
    (fun _ ↦ rfl)
    (fun s ↦ by
      ext a
      exact congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) s.condition) a)
    (fun s m hm _ ↦ by
      ext a
      exact congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) hm) a)

/-- A functor `F : Type u ⥤ Type u` preserves weak binary pullbacks and weak wide pullbacks of
inclusions (arbitrary intersections). This condition is strictly weaker than
`PreservesWeakWidePullbacks F`, suffices for support naturality, canonical `□`/`◇` naturality,
and Theorem `TopValueProblem_to_HFL`, and holds for both `powersetFunctor` and `pmfFunctor`. -/
class PreservesWeakPullbacksAndIntersections (F : Type u ⥤ Type u) : Prop where
  /-- `F` preserves weak binary pullbacks. -/
  preserves_pullbacks : PreservesWeakLimitsOfShape WalkingCospan F
  /-- `F` preserves weak wide pullbacks of subset inclusions (arbitrary intersections). -/
  preserves_intersections : ∀ {X : Type u} {J : Type u} (S : J → Set X),
    Nonempty (IsWeakLimit (F.mapCone (intersectionCone S)))

private theorem widePullback_hom_eq {J : Type*} {X Y : WidePullbackShape J} (f g : X ⟶ Y) :
    f = g := by
  cases f <;> cases g <;> rfl

private def walkingCospanEquivWidePullbackBool :
    WalkingCospan ≌ WidePullbackShape (ULift.{u} Bool) where
  functor :=
    { obj := fun
        | .one => none
        | .left => some ⟨false⟩
        | .right => some ⟨true⟩
      map := fun {X Y} f ↦ by
        cases f with
        | id _ => exact 𝟙 _
        | term p =>
          cases p with
          | left => exact WidePullbackShape.Hom.term (⟨false⟩ : ULift.{u} Bool)
          | right => exact WidePullbackShape.Hom.term (⟨true⟩ : ULift.{u} Bool)
      map_id := fun _ ↦ widePullback_hom_eq _ _
      map_comp := fun _ _ ↦ widePullback_hom_eq _ _ }
  inverse :=
    { obj := fun
        | none => .one
        | some ⟨false⟩ => .left
        | some ⟨true⟩ => .right
      map := fun {X Y} f ↦ by
        cases f with
        | id _ => exact 𝟙 _
        | term j =>
          rcases j with ⟨b⟩
          cases b
          · exact WalkingCospan.Hom.inl
          · exact WalkingCospan.Hom.inr
      map_id := fun _ ↦ widePullback_hom_eq _ _
      map_comp := fun _ _ ↦ widePullback_hom_eq _ _ }
  unitIso := NatIso.ofComponents (fun
    | .one => Iso.refl _
    | .left => Iso.refl _
    | .right => Iso.refl _) (fun _ ↦ widePullback_hom_eq _ _)
  counitIso := NatIso.ofComponents (fun
    | none => Iso.refl _
    | some ⟨false⟩ => Iso.refl _
    | some ⟨true⟩ => Iso.refl _) (fun _ ↦ widePullback_hom_eq _ _)

/-- Every functor preserving all weak wide pullbacks (`main.tex:496`) preserves weak binary
pullbacks and arbitrary intersections. -/
theorem preservesWeakPullbacksAndIntersections_of_widePullbacks {F : Type u ⥤ Type u}
    (h : PreservesWeakWidePullbacks F) :
    PreservesWeakPullbacksAndIntersections F where
  preserves_pullbacks :=
    { preserves := fun {K c} hc ↦ by
        let e := walkingCospanEquivWidePullbackBool.{u}
        let K' : WidePullbackShape (ULift.{u} Bool) ⥤ Type u := e.inverse ⋙ K
        let c' : Cone K' :=
          { pt := c.pt
            π :=
              { app := fun j ↦ c.π.app (e.inverse.obj j)
                naturality := fun _ _ f ↦ c.π.naturality (e.inverse.map f) } }
        have hc' : Nonempty (IsWeakLimit c') := by
          obtain ⟨wl⟩ := hc
          let toCone (s : Cone K') : Cone K :=
            { pt := s.pt
              π :=
                { app := fun j ↦ s.π.app (e.functor.obj j) ≫ K.map (e.unitIso.inv.app j)
                  naturality := fun X Y f ↦ by
                    have hnat := s.π.naturality (e.functor.map f)
                    have hu := e.unitIso.inv.naturality f
                    dsimp only [Functor.id_map] at hu
                    simp only [Functor.const_obj_map, K', Functor.comp_map] at hnat ⊢
                    rw [Category.assoc, ← K.map_comp, ← hu, K.map_comp, ← Category.assoc, hnat]
                    simp only [Category.assoc, Functor.comp_map] } }
          refine ⟨⟨fun s ↦ wl.lift (toCone s), fun s j ↦ ?_⟩⟩
          cases j with
          | none => simp [K', c', toCone, e, walkingCospanEquivWidePullbackBool]
          | some b =>
            rcases b with ⟨b⟩
            cases b <;> simp [K', c', toCone, e, walkingCospanEquivWidePullbackBool]
        obtain ⟨wlF⟩ := (h (ULift.{u} Bool)).preserves hc'
        let toWideCone (s : Cone (K ⋙ F)) : Cone (K' ⋙ F) :=
          { pt := s.pt
            π :=
              { app := fun j ↦ s.π.app (e.inverse.obj j)
                naturality := fun _ _ f ↦ s.π.naturality (e.inverse.map f) } }
        refine ⟨⟨fun s ↦ wlF.lift (toWideCone s), fun s j ↦ ?_⟩⟩
        have hfac := wlF.fac (toWideCone s) (e.functor.obj j)
        cases j with
        | none => simpa [K', c', toWideCone, e, walkingCospanEquivWidePullbackBool] using hfac
        | some p =>
          cases p <;> simpa [K', c', toWideCone, e, walkingCospanEquivWidePullbackBool] using hfac }
  preserves_intersections := fun {X J} S ↦
    (h J).preserves ⟨(intersectionConeIsLimit S).isWeakLimit⟩

/-! ### Support `suppt(A)` and Canonical Modalities `□`, `◇` (`main.tex:498-515`) -/

/-- Membership `A ∈ FS` for a subset `S ⊆ X` and `A ∈ FX`, expressed via the image of the
inclusion map `F(ι_S^X) : F S → F X`. -/
@[expose]
def InSubobject {F : Type u ⥤ Type u} {X : Type u} (S : Set X) (A : F.obj X) : Prop :=
  A ∈ Set.range (F.map (TypeCat.ofHom (Subtype.val : S → X)))

/-- The support of `A ∈ FX`: `suppt(A) := ⋂ { S ⊆ X | A ∈ FS }` (`main.tex:498-503`). -/
@[expose]
def suppt {F : Type u ⥤ Type u} {X : Type u} (A : F.obj X) : Set X :=
  ⋂₀ {S : Set X | InSubobject S A}

theorem suppt_subset_of_inSubobject {F : Type u ⥤ Type u} {X : Type u} {S : Set X} {A : F.obj X}
    (h : InSubobject S A) : suppt A ⊆ S :=
  Set.sInter_subset_of_mem h

theorem inSubobject_univ {F : Type u ⥤ Type u} {X : Type u} (A : F.obj X) :
    InSubobject (Set.univ : Set X) A := by
  let e : X → ↥(Set.univ : Set X) := fun x ↦ ⟨x, trivial⟩
  refine ⟨F.map (TypeCat.ofHom e) A, ?_⟩
  have hcomp : TypeCat.ofHom e ≫ TypeCat.ofHom (Subtype.val : ↥(Set.univ : Set X) → X) = 𝟙 X := rfl
  have hmap := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (F.map_comp (TypeCat.ofHom e)
    (TypeCat.ofHom (Subtype.val : ↥(Set.univ : Set X) → X)))) A
  rw [hcomp, F.map_id] at hmap
  exact hmap.symm

theorem inSubobject_mono {F : Type u ⥤ Type u} {X : Type u} {S T : Set X} (hST : S ⊆ T)
    {A : F.obj X} (h : InSubobject S A) : InSubobject T A := by
  obtain ⟨a, rfl⟩ := h
  let inc : S → T := fun x ↦ ⟨x.1, hST x.2⟩
  refine ⟨F.map (TypeCat.ofHom inc) a, ?_⟩
  have hcomp : TypeCat.ofHom inc ≫ TypeCat.ofHom (Subtype.val : T → X) =
      TypeCat.ofHom (Subtype.val : S → X) := rfl
  have hmap := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (F.map_comp (TypeCat.ofHom inc)
    (TypeCat.ofHom (Subtype.val : T → X)))) a
  rw [hcomp] at hmap
  exact hmap.symm

theorem inSubobject_map_image {F : Type u ⥤ Type u} {X Y : Type u} (f : X → Y)
    {S : Set X} {A : F.obj X} (h : InSubobject S A) :
    InSubobject (f '' S) (F.map (TypeCat.ofHom f) A) := by
  obtain ⟨a, rfl⟩ := h
  let g : S → (f '' S : Set Y) := fun x ↦ ⟨f x.1, Set.mem_image_of_mem f x.2⟩
  refine ⟨F.map (TypeCat.ofHom g) a, ?_⟩
  have hcomp : TypeCat.ofHom g ≫ TypeCat.ofHom (Subtype.val : (f '' S : Set Y) → Y) =
      TypeCat.ofHom (Subtype.val : S → X) ≫ TypeCat.ofHom f := rfl
  have h1 := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (F.map_comp (TypeCat.ofHom g)
    (TypeCat.ofHom (Subtype.val : (f '' S : Set Y) → Y)))) a
  have h2 := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
    (F.map_comp (TypeCat.ofHom (Subtype.val : S → X)) (TypeCat.ofHom f))) a
  rw [hcomp] at h1
  exact h1.symm.trans h2

/-- Under weak intersection preservation, every element `A ∈ FX` belongs to `F(suppt(A))`. -/
theorem inSubobject_suppt {F : Type u ⥤ Type u} [hF : PreservesWeakPullbacksAndIntersections F]
    {X : Type u} (A : F.obj X) : InSubobject (suppt A) A := by
  let J : Type u := {S : Set X // InSubobject S A}
  let fam : J → Set X := fun j ↦ j.1
  have hEq : (⋂ j : J, fam j) = suppt A := by
    ext x
    simp [suppt, fam, J]
  obtain ⟨wl⟩ := hF.preserves_intersections fam
  choose witness hwitness using fun j : J ↦ j.2
  let s : Cone (WidePullbackShape.wideCospan X (fun j ↦ (fam j : Type u))
      (fun j ↦ TypeCat.ofHom (Subtype.val : fam j → X)) ⋙ F) :=
    WidePullbackShape.mkCone (X := PUnit.{u + 1})
      (TypeCat.ofHom fun _ ↦ A)
      (fun j ↦ TypeCat.ofHom fun _ ↦ witness j)
      (fun j ↦ by
        ext _
        exact hwitness j)
  let uLift := wl.lift s
  have hfac := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (wl.fac s none)) PUnit.unit
  change F.map (TypeCat.ofHom (Subtype.val : (⋂ j, fam j : Set X) → X)) (uLift PUnit.unit) = A
    at hfac
  have hin : InSubobject (⋂ j : J, fam j) A := ⟨uLift PUnit.unit, hfac⟩
  rwa [hEq] at hin

/-- Naturality of support: `suppt(Ff(A)) = f '' suppt(A)` for any `f : X → Y` and `A ∈ FX`. -/
theorem suppt_map {F : Type u ⥤ Type u} [hF : PreservesWeakPullbacksAndIntersections F]
    {X Y : Type u} (f : X → Y) (A : F.obj X) :
    suppt (F.map (TypeCat.ofHom f) A) = f '' suppt A := by
  apply Set.Subset.antisymm
  · exact suppt_subset_of_inSubobject (inSubobject_map_image f (inSubobject_suppt A))
  · rw [Set.image_subset_iff]
    let T : Set Y := suppt (F.map (TypeCat.ofHom f) A)
    obtain ⟨b, hb⟩ := inSubobject_suppt (F.map (TypeCat.ofHom f) A)
    obtain ⟨wl⟩ := hF.preserves_pullbacks.preserves ⟨(preimageConeIsLimit f T).isWeakLimit⟩
    let s : Cone (cospan (TypeCat.ofHom f) (TypeCat.ofHom (Subtype.val : T → Y)) ⋙ F) :=
      { pt := PUnit.{u + 1}
        π :=
          { app := fun
              | .one => TypeCat.ofHom fun _ ↦ F.map (TypeCat.ofHom f) A
              | .left => TypeCat.ofHom fun _ ↦ A
              | .right => TypeCat.ofHom fun _ ↦ b
            naturality := fun _ _ u ↦ by
              cases u with
              | id _ => ext _; simp
              | term p =>
                cases p with
                | left => ext _; rfl
                | right => ext _; exact hb.symm } }
    have hfac := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
      (wl.fac s WalkingCospan.left)) PUnit.unit
    change F.map (TypeCat.ofHom (Subtype.val : (f ⁻¹' T : Set X) → X))
      (wl.lift s PUnit.unit) = A at hfac
    exact suppt_subset_of_inSubobject ⟨wl.lift s PUnit.unit, hfac⟩

/-- The canonical unary monotone predicate lifting `□` (`BoxDiamond`, `main.tex:507-515`):
`□_S(h)(A) = inf { h(s) | s ∈ suppt(A) }`. -/
def boxLifting (F : Type u ⥤ Type u) [PreservesWeakPullbacksAndIntersections F]
    (B : Type v) [CompleteLattice B] : MonotonePredicateLifting F B 1 where
  toPredicateLifting := PredicateLifting.mk'
    (fun _ hs A ↦ ⨅ s ∈ suppt A, hs 0 s)
    (fun {S S'} f hs t ↦ by
      rw [suppt_map (F := F) f t, iInf_image])
  mono _ _ _ hle _ := iInf₂_mono fun s _ ↦ hle 0 s

/-- The canonical unary monotone predicate lifting `◇` (`BoxDiamond`, `main.tex:507-515`):
`◇_S(h)(A) = sup { h(s) | s ∈ suppt(A) }`. -/
def diamondLifting (F : Type u ⥤ Type u) [PreservesWeakPullbacksAndIntersections F]
    (B : Type v) [CompleteLattice B] : MonotonePredicateLifting F B 1 where
  toPredicateLifting := PredicateLifting.mk'
    (fun _ hs A ↦ ⨆ s ∈ suppt A, hs 0 s)
    (fun {S S'} f hs t ↦ by
      rw [suppt_map (F := F) f t, iSup_image])
  mono _ _ _ hle _ := iSup₂_mono fun s _ ↦ hle 0 s

@[simp]
theorem boxLifting_apply (F : Type u ⥤ Type u) [PreservesWeakPullbacksAndIntersections F]
    (B : Type v) [CompleteLattice B] (S : Type u) (hs : Fin 1 → (S → B)) (A : F.obj S) :
    (boxLifting F B).apply S hs A = ⨅ s ∈ suppt A, hs 0 s := by
  rfl

@[simp]
theorem diamondLifting_apply (F : Type u ⥤ Type u) [PreservesWeakPullbacksAndIntersections F]
    (B : Type v) [CompleteLattice B] (S : Type u) (hs : Fin 1 → (S → B)) (A : F.obj S) :
    (diamondLifting F B).apply S hs A = ⨆ s ∈ suppt A, hs 0 s := by
  rfl

/-! ### Non-empty Finite Power Set Functor and Proposition `CanonicalObjectWithFiniteSupport` -/

/-- A non-empty finite subset of `X` (`main.tex:641`). -/
abbrev NonemptyFiniteSet (X : Type u) : Type u :=
  {S : Set X // S.Finite ∧ S.Nonempty}

/-- The non-empty finite power set functor `P_{fin, ≠ ∅} : Type u ⥤ Type u` (`main.tex:639-643`). -/
@[expose]
def nonemptyFinPowersetFunctor : Type u ⥤ Type u where
  obj X := NonemptyFiniteSet X
  map f := TypeCat.ofHom fun S ↦ ⟨f '' S.1, S.2.1.image f, S.2.2.image f⟩
  map_id _ := by
    ext S x
    simp
  map_comp f g := by
    ext S x
    simp

/-- Proposition `CanonicalObjectWithFiniteSupport` (`main.tex:645-694`): if there exists a monic
natural transformation `κ : P_{fin, ≠ ∅} ⟹ F`, then for every set `X` and every non-empty finite
subset `S ⊆ X`, `suppt(κ_X(S)) = S`. -/
theorem canonicalObjectWithFiniteSupport {F : Type u ⥤ Type u}
    (κ : nonemptyFinPowersetFunctor.{u} ⟶ F) [∀ X : Type u, Mono (κ.app X)]
    (X : Type u) (S : NonemptyFiniteSet X) :
    suppt (κ.app X S) = S.1 := by
  apply Set.Subset.antisymm
  · -- First inclusion `suppt(κ_X(S)) ⊆ S`: chase `univ_S` around the naturality square for `ι_S^X`.
    let univS : NonemptyFiniteSet S.1 :=
      ⟨Set.univ, Set.finite_univ_iff.mpr S.2.1.to_subtype,
        let ⟨x, hx⟩ := S.2.2; ⟨⟨x, hx⟩, trivial⟩⟩
    have hnat := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
      (κ.naturality (TypeCat.ofHom (Subtype.val : S.1 → X)))) univS
    change κ.app X (nonemptyFinPowersetFunctor.map (TypeCat.ofHom (Subtype.val : S.1 → X)) univS) =
      F.map (TypeCat.ofHom (Subtype.val : S.1 → X)) (κ.app S.1 univS) at hnat
    have himg : nonemptyFinPowersetFunctor.map
        (TypeCat.ofHom (Subtype.val : S.1 → X)) univS = S := by
      apply Subtype.ext
      ext x
      change x ∈ Subtype.val '' (Set.univ : Set S.1) ↔ x ∈ S.1
      simp
    rw [himg] at hnat
    exact suppt_subset_of_inSubobject ⟨κ.app S.1 univS, hnat.symm⟩
  · -- Reverse inclusion `S ⊆ suppt(κ_X(S))`: show `S ⊆ T` whenever `κ_X(S) ∈ FT`.
    refine Set.subset_sInter fun T hT ↦ ?_
    obtain ⟨a, ha⟩ := hT
    by_cases hTempty : T = ∅
    · -- Case `T = ∅`: compare the two constant maps `f₀, f₁ : X → ULift Bool`.
      let f₀ : X → ULift.{u} Bool := fun _ ↦ ⟨false⟩
      let f₁ : X → ULift.{u} Bool := fun _ ↦ ⟨true⟩
      have hcomp : TypeCat.ofHom (Subtype.val : T → X) ≫ TypeCat.ofHom f₀ =
          TypeCat.ofHom (Subtype.val : T → X) ≫ TypeCat.ofHom f₁ := by
        ext t
        have ht : t.1 ∈ (∅ : Set X) := hTempty ▸ t.2
        exact ht.elim
      have hmapEq :
          F.map (TypeCat.ofHom f₀) (κ.app X S) = F.map (TypeCat.ofHom f₁) (κ.app X S) := by
        rw [← ha]
        have h0 := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
          (F.map_comp (TypeCat.ofHom (Subtype.val : T → X)) (TypeCat.ofHom f₀))) a
        have h1 := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
          (F.map_comp (TypeCat.ofHom (Subtype.val : T → X)) (TypeCat.ofHom f₁))) a
        change F.map (TypeCat.ofHom (Subtype.val : T → X) ≫ TypeCat.ofHom f₀) a =
          F.map (TypeCat.ofHom f₀) (F.map (TypeCat.ofHom (Subtype.val : T → X)) a) at h0
        change F.map (TypeCat.ofHom (Subtype.val : T → X) ≫ TypeCat.ofHom f₁) a =
          F.map (TypeCat.ofHom f₁) (F.map (TypeCat.ofHom (Subtype.val : T → X)) a) at h1
        rw [← h0, ← h1, hcomp]
      have hnat0 := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
        (κ.naturality (TypeCat.ofHom f₀))) S
      have hnat1 := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
        (κ.naturality (TypeCat.ofHom f₁))) S
      change κ.app (ULift.{u} Bool) (nonemptyFinPowersetFunctor.map (TypeCat.ofHom f₀) S) =
        F.map (TypeCat.ofHom f₀) (κ.app X S) at hnat0
      change κ.app (ULift.{u} Bool) (nonemptyFinPowersetFunctor.map (TypeCat.ofHom f₁) S) =
        F.map (TypeCat.ofHom f₁) (κ.app X S) at hnat1
      have hκEq : κ.app (ULift.{u} Bool) (nonemptyFinPowersetFunctor.map (TypeCat.ofHom f₀) S) =
          κ.app (ULift.{u} Bool) (nonemptyFinPowersetFunctor.map (TypeCat.ofHom f₁) S) :=
        hnat0.trans (hmapEq.trans hnat1.symm)
      have hinj : Function.Injective (κ.app (ULift.{u} Bool)) :=
        (CategoryTheory.mono_iff_injective (κ.app (ULift.{u} Bool))).mp inferInstance
      have hSetEq : f₀ '' S.1 = f₁ '' S.1 := congrArg Subtype.val (hinj hκEq)
      obtain ⟨x₀, hx₀⟩ := S.2.2
      have hmem : (⟨false⟩ : ULift.{u} Bool) ∈ f₁ '' S.1 := by
        rw [← hSetEq]
        exact ⟨x₀, hx₀, rfl⟩
      obtain ⟨_, _, hfalse⟩ := hmem
      cases hfalse
    · -- Case `T ≠ ∅`: pick `t ∈ T` and define the retraction `f : X → X` fixing `T`.
      classical
      obtain ⟨t₀, ht₀⟩ := Set.nonempty_iff_ne_empty.mpr hTempty
      let f : X → X := fun x ↦ if x ∈ T then x else t₀
      have hcomp : TypeCat.ofHom (Subtype.val : T → X) ≫ TypeCat.ofHom f =
          TypeCat.ofHom (Subtype.val : T → X) := by
        ext t
        change (if t.1 ∈ T then t.1 else t₀) = t.1
        simp [t.2]
      have hfix : F.map (TypeCat.ofHom f) (κ.app X S) = κ.app X S := by
        rw [← ha]
        have h1 := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
          (F.map_comp (TypeCat.ofHom (Subtype.val : T → X)) (TypeCat.ofHom f))) a
        change F.map (TypeCat.ofHom (Subtype.val : T → X) ≫ TypeCat.ofHom f) a =
          F.map (TypeCat.ofHom f) (F.map (TypeCat.ofHom (Subtype.val : T → X)) a) at h1
        rw [← h1, hcomp]
      have hnat := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
        (κ.naturality (TypeCat.ofHom f))) S
      change κ.app X (nonemptyFinPowersetFunctor.map (TypeCat.ofHom f) S) =
        F.map (TypeCat.ofHom f) (κ.app X S) at hnat
      have hκEq : κ.app X (nonemptyFinPowersetFunctor.map (TypeCat.ofHom f) S) = κ.app X S :=
        hnat.trans hfix
      have hinj : Function.Injective (κ.app X) :=
        (CategoryTheory.mono_iff_injective (κ.app X)).mp inferInstance
      have hSetEq : f '' S.1 = S.1 := congrArg Subtype.val (hinj hκEq)
      intro x hx
      rw [← hSetEq] at hx
      obtain ⟨y, _, rfl⟩ := hx
      by_cases hy : y ∈ T
      · simp [f, hy]
      · simp [f, hy, ht₀]

/-! ### Canonical Functor Instances: Powerset (`P`) and Discrete Distributions (`PMF`) -/

/-- The covariant power set functor `P : Type u ⥤ Type u` (`main.tex:372`). -/
@[expose]
def powersetFunctor : Type u ⥤ Type u where
  obj X := Set X
  map f := TypeCat.ofHom (Set.image f)
  map_id _ := by ext S x; simp
  map_comp f g := by ext S x; simp

instance instPreservesMonomorphismsPowerset : powersetFunctor.{u}.PreservesMonomorphisms where
  preserves f hf := by
    rw [CategoryTheory.mono_iff_injective] at hf ⊢
    exact Set.image_injective.mpr hf

/-- The covariant power set functor preserves all weak wide pullbacks. -/
theorem preservesWeakWidePullbacks_powerset : PreservesWeakWidePullbacks powersetFunctor.{u} := by
  intro J
  refine ⟨fun {K c} ⟨wl⟩ ↦ ⟨⟨fun s ↦ TypeCat.ofHom fun a ↦ ?_, fun s j ↦ ?_⟩⟩⟩
  · -- Lift a point `a ∈ s.pt` to the subset of `c.pt` whose projections lie in `s.π.app j a`.
    let sSet : ∀ j, Set (K.obj j) := fun j ↦ s.π.app j a
    exact {x : c.pt | ∀ j, c.π.app j x ∈ sSet j}
  · ext a
    let sSet : ∀ j, Set (K.obj j) := fun j ↦ s.π.app j a
    change (c.π.app j '' {x : c.pt | ∀ k, c.π.app k x ∈ sSet k}) = sSet j
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact hx j
    · intro y hy
      cases j with
      | none =>
        have hch : ∀ i : J, ∃ z : K.obj (some i), z ∈ sSet (some i) ∧
            K.map (.term i) z = y := fun i ↦ by
          have hw := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (s.w (.term i))) a
          change K.map (.term i) '' sSet (some i) = sSet none at hw
          rw [← hw] at hy
          exact hy
        choose zs hzs using hch
        let sc : Cone K :=
          { pt := PUnit.{u + 1}
            π :=
              { app := fun
                  | none => TypeCat.ofHom fun _ ↦ y
                  | some i => TypeCat.ofHom fun _ ↦ zs i
                naturality := fun _ _ f ↦ by
                  cases f with
                  | id _ => ext _; simp
                  | term i => ext _; exact (hzs i).2.symm } }
        refine ⟨wl.lift sc PUnit.unit, ?_, ?_⟩
        · intro k
          have hfac := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (wl.fac sc k)) PUnit.unit
          cases k with
          | none =>
            change c.π.app none (wl.lift sc PUnit.unit) = y at hfac
            rw [hfac]
            exact hy
          | some i =>
            change c.π.app (some i) (wl.lift sc PUnit.unit) = zs i at hfac
            rw [hfac]
            exact (hzs i).1
        · exact congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (wl.fac sc none)) PUnit.unit
      | some j₀ =>
        let y₀ : K.obj none := K.map (.term j₀) y
        have hy₀ : y₀ ∈ sSet none := by
          have hw := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (s.w (.term j₀))) a
          change K.map (.term j₀) '' sSet (some j₀) = sSet none at hw
          rw [← hw]
          exact ⟨y, hy, rfl⟩
        have hch : ∀ i : J, ∃ z : K.obj (some i), z ∈ sSet (some i) ∧
            K.map (.term i) z = y₀ := fun i ↦ by
          have hw := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (s.w (.term i))) a
          change K.map (.term i) '' sSet (some i) = sSet none at hw
          rw [← hw] at hy₀
          exact hy₀
        choose zs hzs using hch
        classical
        let pick : ∀ i : J, K.obj (some i) := fun i ↦ if h : i = j₀ then h ▸ y else zs i
        have hpick_mem : ∀ i : J, pick i ∈ sSet (some i) := fun i ↦ by
          by_cases h : i = j₀
          · subst h; simpa [pick] using hy
          · simp [pick, h, (hzs i).1]
        have hpick_map : ∀ i : J, K.map (.term i) (pick i) = y₀ := fun i ↦ by
          by_cases h : i = j₀
          · subst h; simp [pick, y₀]
          · simp [pick, h, (hzs i).2]
        let sc : Cone K :=
          { pt := PUnit.{u + 1}
            π :=
              { app := fun
                  | none => TypeCat.ofHom fun _ ↦ y₀
                  | some i => TypeCat.ofHom fun _ ↦ pick i
                naturality := fun _ _ f ↦ by
                  cases f with
                  | id _ => ext _; simp
                  | term i => ext _; exact (hpick_map i).symm } }
        refine ⟨wl.lift sc PUnit.unit, ?_, ?_⟩
        · intro k
          have hfac := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (wl.fac sc k)) PUnit.unit
          cases k with
          | none =>
            change c.π.app none (wl.lift sc PUnit.unit) = y₀ at hfac
            rw [hfac]
            exact hy₀
          | some i =>
            change c.π.app (some i) (wl.lift sc PUnit.unit) = pick i at hfac
            rw [hfac]
            exact hpick_mem i
        · have hfac := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
            (wl.fac sc (some j₀))) PUnit.unit
          change c.π.app (some j₀) (wl.lift sc PUnit.unit) = pick j₀ at hfac
          simpa [pick] using hfac

instance instPreservesWeakPullbacksAndIntersectionsPowerset :
    PreservesWeakPullbacksAndIntersections powersetFunctor.{u} :=
  preservesWeakPullbacksAndIntersections_of_widePullbacks preservesWeakWidePullbacks_powerset

/-- The canonical monic inclusion `P_{fin, ≠ ∅} ⟹ P`. -/
def powersetKappa : nonemptyFinPowersetFunctor.{u} ⟶ powersetFunctor.{u} where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

instance instMonoPowersetKappa (X : Type u) : Mono (powersetKappa.app X) :=
  (CategoryTheory.mono_iff_injective _).mpr Subtype.val_injective

theorem suppt_powerset {X : Type u} (S : Set X) : suppt (F := powersetFunctor) S = S := by
  apply Set.Subset.antisymm
  · refine suppt_subset_of_inSubobject ⟨Set.univ, ?_⟩
    change Subtype.val '' (Set.univ : Set S) = S
    ext x
    simp
  · refine Set.subset_sInter fun T ⟨U, hU⟩ ↦ ?_
    change Subtype.val '' U = S at hU
    rw [← hU]
    rintro _ ⟨x, _, rfl⟩
    exact x.2

/-- The discrete probability distribution functor `PMF : Type u ⥤ Type u` (`main.tex:546`). -/
@[expose]
noncomputable def pmfFunctor : Type u ⥤ Type u where
  obj X := PMF X
  map f := TypeCat.ofHom (PMF.map f)
  map_id _ := by
    ext p x
    simp
  map_comp f g := by
    ext p x
    simp [PMF.map_comp]

private theorem pmf_map_apply_of_injective {X Y : Type u} {f : X → Y}
    (hf : Function.Injective f) (p : PMF X) (x : X) :
    (PMF.map f p) (f x) = p x := by
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro y hy
    simp [show f x ≠ f y from fun h ↦ hy (hf h).symm]

instance instPreservesMonomorphismsPMF : pmfFunctor.{u}.PreservesMonomorphisms where
  preserves f hf := by
    rw [CategoryTheory.mono_iff_injective] at hf ⊢
    intro p₁ p₂ h
    let q₁ : PMF _ := p₁
    let q₂ : PMF _ := p₂
    apply PMF.ext
    intro x
    have hx := congrArg (fun q : PMF _ ↦ q (f x)) h
    change (PMF.map f q₁) (f x) = (PMF.map f q₂) (f x) at hx
    rwa [pmf_map_apply_of_injective hf, pmf_map_apply_of_injective hf] at hx

/-- `PMF` preserves weak binary pullbacks and arbitrary intersections of subsets. -/
instance instPreservesWeakPullbacksAndIntersectionsPMF :
    PreservesWeakPullbacksAndIntersections pmfFunctor.{u} where
  preserves_pullbacks :=
    { preserves := fun {K c} ⟨wl⟩ ↦ by
        classical
        let f : K.obj .left → K.obj .one := K.map WalkingCospan.Hom.inl
        let g : K.obj .right → K.obj .one := K.map WalkingCospan.Hom.inr
        let P : Type u := {xy : K.obj .left × K.obj .right // f xy.1 = g xy.2}
        let coneOf (xy : P) : Cone K :=
          { pt := PUnit.{u + 1}
            π :=
              { app := fun
                  | .one => TypeCat.ofHom fun _ ↦ f xy.1.1
                  | .left => TypeCat.ofHom fun _ ↦ xy.1.1
                  | .right => TypeCat.ofHom fun _ ↦ xy.1.2
                naturality := fun _ _ u ↦ by
                  cases u with
                  | id _ => ext _; simp
                  | term p =>
                    cases p with
                    | left => ext _; rfl
                    | right => ext _; exact xy.2 } }
        let liftP : P → c.pt := fun xy ↦ wl.lift (coneOf xy) PUnit.unit
        let coupling (s : Cone (K ⋙ pmfFunctor.{u})) (a : s.pt) : PMF P :=
          let pAt : ∀ k, PMF (K.obj k) := fun k ↦ s.π.app k a
          let pL : PMF (K.obj .left) := pAt .left
          let pR : PMF (K.obj .right) := pAt .right
          let pO : PMF (K.obj .one) := pAt .one
          have hpL : pL.map f = pO :=
            congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (s.w WalkingCospan.Hom.inl)) a
          have hpR : pR.map g = pO :=
            congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (s.w WalkingCospan.Hom.inr)) a
          let w : P → ENNReal := fun xy ↦ pL xy.1.1 * pR xy.1.2 / pO (f xy.1.1)
          have hsum_R : ∀ x : K.obj .left,
              (∑' y : {y : K.obj .right // f x = g y},
                pL x * pR y.1 / pO (f x)) = pL x := fun x ↦ by
            have hgsum : (∑' y : {y : K.obj .right // f x = g y}, pR y.1) = pO (f x) := by
              rw [← hpR, PMF.map_apply]
              change (∑' y : ↥{y : K.obj .right | f x = g y}, pR y.1) = _
              rw [tsum_subtype (s := {y : K.obj .right | f x = g y})]
              refine tsum_congr fun y ↦ ?_
              by_cases hy : f x = g y <;> simp [Set.indicator, hy]
            by_cases h0 : pO (f x) = 0
            · have hpLx : pL x = 0 := by
                have hle : pL x ≤ pO (f x) := by
                  rw [← hpL, PMF.map_apply]
                  calc pL x = (if f x = f x then pL x else 0) := by simp
                    _ ≤ ∑' x', if f x = f x' then pL x' else 0 :=
                      le_tsum (fun x' ↦ if f x = f x' then pL x' else 0) x
                exact le_antisymm (h0 ▸ hle) bot_le
              simp [hpLx]
            · have htop : pO (f x) ≠ ⊤ := PMF.apply_ne_top pO (f x)
              calc
                (∑' y : {y : K.obj .right // f x = g y}, pL x * pR y.1 / pO (f x))
                    = ∑' y : {y : K.obj .right // f x = g y},
                        (pL x / pO (f x)) * pR y.1 := by
                      refine tsum_congr fun y ↦ ?_
                      rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
                _ = (pL x / pO (f x)) * (∑' y : {y : K.obj .right // f x = g y}, pR y.1) :=
                      ENNReal.tsum_mul_left
                _ = (pL x / pO (f x)) * pO (f x) := by rw [hgsum]
                _ = pL x := ENNReal.div_mul_cancel h0 htop
          ⟨w, by
            rw [CompleteLattice.summable.hasSum_iff]
            let e : P ≃ Σ x : K.obj .left, {y : K.obj .right // f x = g y} :=
              { toFun := fun xy ↦ ⟨xy.1.1, ⟨xy.1.2, xy.2⟩⟩
                invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            have heq : (∑' b : P, w b) =
                ∑' p : (Σ x : K.obj .left, {y : K.obj .right // f x = g y}),
                  pL p.1 * pR p.2.1 / pO (f p.1) :=
              e.tsum_eq (fun p ↦ pL p.1 * pR p.2.1 / pO (f p.1))
            rw [heq, tsum_sigma (f := fun x (y : {y : K.obj .right // f x = g y}) ↦
              pL x * pR y.1 / pO (f x))]
            simp_rw [hsum_R]
            exact pL.tsum_coe⟩
        refine ⟨⟨fun s ↦ TypeCat.ofHom fun a ↦ PMF.map liftP (coupling s a), fun s j ↦ ?_⟩⟩
        ext a
        let pAt : ∀ k, PMF (K.obj k) := fun k ↦ s.π.app k a
        let pL : PMF (K.obj .left) := pAt .left
        let pR : PMF (K.obj .right) := pAt .right
        let pO : PMF (K.obj .one) := pAt .one
        have hpL : pL.map f = pO :=
          congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (s.w WalkingCospan.Hom.inl)) a
        have hpR : pR.map g = pO :=
          congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (s.w WalkingCospan.Hom.inr)) a
        have hliftL : ∀ xy : P, c.π.app .left (liftP xy) = xy.1.1 := fun xy ↦
          congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (wl.fac (coneOf xy) .left)) PUnit.unit
        have hliftR : ∀ xy : P, c.π.app .right (liftP xy) = xy.1.2 := fun xy ↦
          congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (wl.fac (coneOf xy) .right)) PUnit.unit
        have hliftO : ∀ xy : P, c.π.app .one (liftP xy) = f xy.1.1 := fun xy ↦
          congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (wl.fac (coneOf xy) .one)) PUnit.unit
        change PMF.map (c.π.app j) (PMF.map liftP (coupling s a)) = pAt j
        apply PMF.ext
        intro z
        rw [PMF.map_comp, PMF.map_apply]
        cases j with
        | none =>
          have hEq : (fun xy : P ↦ if z = c.π.app .one (liftP xy) then
              pL xy.1.1 * pR xy.1.2 / pO (f xy.1.1) else 0) =
              fun xy : P ↦ if z = f xy.1.1 then pL xy.1.1 * pR xy.1.2 / pO (f xy.1.1) else 0 := by
            funext xy; rw [hliftO xy]
          change ∑' xy : P, (if z = c.π.app .one (liftP xy) then
              pL xy.1.1 * pR xy.1.2 / pO (f xy.1.1) else 0) = pO z
          rw [hEq]
          let e : P ≃ Σ x : K.obj .left, {y : K.obj .right // f x = g y} :=
            { toFun := fun xy ↦ ⟨xy.1.1, ⟨xy.1.2, xy.2⟩⟩
              invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have heq : (∑' xy : P, if z = f xy.1.1 then
              pL xy.1.1 * pR xy.1.2 / pO (f xy.1.1) else 0) =
              ∑' p : (Σ x : K.obj .left, {y : K.obj .right // f x = g y}),
                if z = f p.1 then pL p.1 * pR p.2.1 / pO (f p.1) else 0 :=
            e.tsum_eq (fun p ↦ if z = f p.1 then pL p.1 * pR p.2.1 / pO (f p.1) else 0)
          rw [heq, tsum_sigma (f := fun x (y : {y : K.obj .right // f x = g y}) ↦
            if z = f x then pL x * pR y.1 / pO (f x) else 0)]
          have hpO : pO z = ∑' x : K.obj .left, if z = f x then pL x else 0 := by
            rw [← hpL, PMF.map_apply]
          rw [hpO]
          refine tsum_congr fun x ↦ ?_
          by_cases hfx : z = f x
          · simp only [hfx, ↓reduceIte]
            have hgsum : (∑' y : {y : K.obj .right // f x = g y}, pR y.1) = pO (f x) := by
              rw [← hpR, PMF.map_apply]
              change (∑' y : ↥{y : K.obj .right | f x = g y}, pR y.1) = _
              rw [tsum_subtype (s := {y : K.obj .right | f x = g y})]
              refine tsum_congr fun y ↦ ?_
              by_cases hy : f x = g y <;> simp [Set.indicator, hy]
            by_cases h0 : pO (f x) = 0
            · have hpLx : pL x = 0 := by
                have hle : pL x ≤ pO (f x) := by
                  rw [← hpL, PMF.map_apply]
                  calc pL x = (if f x = f x then pL x else 0) := by simp
                    _ ≤ ∑' x', if f x = f x' then pL x' else 0 :=
                      le_tsum (fun x' ↦ if f x = f x' then pL x' else 0) x
                exact le_antisymm (h0 ▸ hle) bot_le
              simp [hpLx]
            · have htop : pO (f x) ≠ ⊤ := PMF.apply_ne_top pO (f x)
              calc
                (∑' y : {y : K.obj .right // f x = g y}, pL x * pR y.1 / pO (f x))
                    = ∑' y : {y : K.obj .right // f x = g y}, (pL x / pO (f x)) * pR y.1 :=
                      tsum_congr fun _ ↦ by rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
                _ = (pL x / pO (f x)) * (∑' y : {y : K.obj .right // f x = g y}, pR y.1) :=
                      ENNReal.tsum_mul_left
                _ = (pL x / pO (f x)) * pO (f x) := by rw [hgsum]
                _ = pL x := ENNReal.div_mul_cancel h0 htop
          · simp [hfx]
        | some p =>
          cases p with
          | left =>
            have hEq : (fun xy : P ↦ if z = c.π.app .left (liftP xy) then
                pL xy.1.1 * pR xy.1.2 / pO (f xy.1.1) else 0) =
                fun xy : P ↦ if z = xy.1.1 then pL xy.1.1 * pR xy.1.2 / pO (f xy.1.1) else 0 := by
              funext xy; rw [hliftL xy]
            change ∑' xy : P, (if z = c.π.app .left (liftP xy) then
                pL xy.1.1 * pR xy.1.2 / pO (f xy.1.1) else 0) = pL z
            rw [hEq]
            let e : P ≃ Σ x : K.obj .left, {y : K.obj .right // f x = g y} :=
              { toFun := fun xy ↦ ⟨xy.1.1, ⟨xy.1.2, xy.2⟩⟩
                invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            have heq : (∑' xy : P, if z = xy.1.1 then
                pL xy.1.1 * pR xy.1.2 / pO (f xy.1.1) else 0) =
                ∑' p : (Σ x : K.obj .left, {y : K.obj .right // f x = g y}),
                  if z = p.1 then pL p.1 * pR p.2.1 / pO (f p.1) else 0 :=
              e.tsum_eq (fun p ↦ if z = p.1 then pL p.1 * pR p.2.1 / pO (f p.1) else 0)
            rw [heq, tsum_sigma (f := fun x (y : {y : K.obj .right // f x = g y}) ↦
              if z = x then pL x * pR y.1 / pO (f x) else 0)]
            rw [tsum_eq_single z]
            · simp only [↓reduceIte]
              have hgsum : (∑' y : {y : K.obj .right // f z = g y}, pR y.1) = pO (f z) := by
                rw [← hpR, PMF.map_apply]
                change (∑' y : ↥{y : K.obj .right | f z = g y}, pR y.1) = _
                rw [tsum_subtype (s := {y : K.obj .right | f z = g y})]
                refine tsum_congr fun y ↦ ?_
                by_cases hy : f z = g y <;> simp [Set.indicator, hy]
              by_cases h0 : pO (f z) = 0
              · have hpLz : pL z = 0 := by
                  have hle : pL z ≤ pO (f z) := by
                    rw [← hpL, PMF.map_apply]
                    calc pL z = (if f z = f z then pL z else 0) := by simp
                      _ ≤ ∑' x', if f z = f x' then pL x' else 0 :=
                        le_tsum (fun x' ↦ if f z = f x' then pL x' else 0) z
                  exact le_antisymm (h0 ▸ hle) bot_le
                simp [hpLz]
              · have htop : pO (f z) ≠ ⊤ := PMF.apply_ne_top pO (f z)
                calc
                  (∑' y : {y : K.obj .right // f z = g y}, pL z * pR y.1 / pO (f z))
                      = ∑' y : {y : K.obj .right // f z = g y}, (pL z / pO (f z)) * pR y.1 :=
                        tsum_congr fun _ ↦ by rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
                  _ = (pL z / pO (f z)) * (∑' y : {y : K.obj .right // f z = g y}, pR y.1) :=
                        ENNReal.tsum_mul_left
                  _ = (pL z / pO (f z)) * pO (f z) := by rw [hgsum]
                  _ = pL z := ENNReal.div_mul_cancel h0 htop
            · intro x hx
              simp [Ne.symm hx]
          | right =>
            have hEq : (fun xy : P ↦ if z = c.π.app .right (liftP xy) then
                pL xy.1.1 * pR xy.1.2 / pO (f xy.1.1) else 0) =
                fun xy : P ↦ if z = xy.1.2 then pL xy.1.1 * pR xy.1.2 / pO (g xy.1.2) else 0 := by
              funext xy; rw [hliftR xy, xy.2]
            change ∑' xy : P, (if z = c.π.app .right (liftP xy) then
                pL xy.1.1 * pR xy.1.2 / pO (f xy.1.1) else 0) = pR z
            rw [hEq]
            let e : P ≃ Σ y : K.obj .right, {x : K.obj .left // f x = g y} :=
              { toFun := fun xy ↦ ⟨xy.1.2, ⟨xy.1.1, xy.2⟩⟩
                invFun := fun p ↦ ⟨(p.2.1, p.1), p.2.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            have heq : (∑' xy : P, if z = xy.1.2 then
                pL xy.1.1 * pR xy.1.2 / pO (g xy.1.2) else 0) =
                ∑' p : (Σ y : K.obj .right, {x : K.obj .left // f x = g y}),
                  if z = p.1 then pL p.2.1 * pR p.1 / pO (g p.1) else 0 :=
              e.tsum_eq (fun p ↦ if z = p.1 then pL p.2.1 * pR p.1 / pO (g p.1) else 0)
            rw [heq, tsum_sigma (f := fun y (x : {x : K.obj .left // f x = g y}) ↦
              if z = y then pL x.1 * pR y / pO (g y) else 0)]
            rw [tsum_eq_single z]
            · simp only [↓reduceIte]
              have hfsum : (∑' x : {x : K.obj .left // f x = g z}, pL x.1) = pO (g z) := by
                rw [← hpL, PMF.map_apply]
                change (∑' x : ↥{x : K.obj .left | f x = g z}, pL x.1) = _
                rw [tsum_subtype (s := {x : K.obj .left | f x = g z})]
                refine tsum_congr fun x ↦ ?_
                by_cases hx : f x = g z <;> simp [Set.indicator, hx, eq_comm]
              by_cases h0 : pO (g z) = 0
              · have hpRz : pR z = 0 := by
                  have hle : pR z ≤ pO (g z) := by
                    rw [← hpR, PMF.map_apply]
                    calc pR z = (if g z = g z then pR z else 0) := by simp
                      _ ≤ ∑' y', if g z = g y' then pR y' else 0 :=
                        le_tsum (fun y' ↦ if g z = g y' then pR y' else 0) z
                  exact le_antisymm (h0 ▸ hle) bot_le
                simp [hpRz]
              · have htop : pO (g z) ≠ ⊤ := PMF.apply_ne_top pO (g z)
                calc
                  (∑' x : {x : K.obj .left // f x = g z}, pL x.1 * pR z / pO (g z))
                      = ∑' x : {x : K.obj .left // f x = g z}, (pR z / pO (g z)) * pL x.1 :=
                        tsum_congr fun x ↦ by
                          rw [mul_comm (pL x.1), div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
                  _ = (pR z / pO (g z)) * (∑' x : {x : K.obj .left // f x = g z}, pL x.1) :=
                        ENNReal.tsum_mul_left
                  _ = (pR z / pO (g z)) * pO (g z) := by rw [hfsum]
                  _ = pR z := ENNReal.div_mul_cancel h0 htop
            · intro y hy
              simp [Ne.symm hy] }
  preserves_intersections := fun {X J} S ↦ by
    let liftFun (s : Cone (WidePullbackShape.wideCospan X (fun j ↦ (S j : Type u))
        (fun j ↦ TypeCat.ofHom (Subtype.val : S j → X)) ⋙ pmfFunctor.{u}))
        (a : s.pt) : PMF ↥(⋂ j, S j) :=
      let p : PMF X := s.π.app none a
      let pJ : ∀ j : J, PMF (S j) := fun j ↦ s.π.app (some j) a
      have hsupp : p.support ⊆ ⋂ j, S j := by
        intro x hx
        refine Set.mem_iInter.mpr fun j ↦ ?_
        have hw := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (s.w (.term j))) a
        change PMF.map (Subtype.val : S j → X) (pJ j) = p at hw
        have hne : (PMF.map (Subtype.val : S j → X) (pJ j)) x ≠ 0 := by
          rw [hw]
          exact (PMF.mem_support_iff p x).mp hx
        rw [PMF.map_apply] at hne
        by_contra hxn
        apply hne
        refine tsum_eq_zero_iff.mpr fun y ↦ ?_
        have hne' : x ≠ y.1 := fun heq ↦ hxn (heq ▸ y.2)
        simp [hne']
      ⟨fun x : ↥(⋂ j, S j) ↦ p x.1, by
        rw [CompleteLattice.summable.hasSum_iff, tsum_subtype (s := ⋂ j, S j)]
        calc
          (∑' x : X, Set.indicator (⋂ j, S j) p x) = ∑' x : X, p x := by
            refine tsum_congr fun x ↦ ?_
            by_cases hx : x ∈ ⋂ j, S j
            · rw [Set.indicator_of_mem hx]
            · have hp0 : p x = 0 := by
                by_contra hne
                exact hx (hsupp ((PMF.mem_support_iff p x).mpr hne))
              rw [Set.indicator_of_notMem hx, hp0]
          _ = 1 := p.tsum_coe⟩
    have hmapLift : ∀ (s : Cone (WidePullbackShape.wideCospan X (fun j ↦ (S j : Type u))
        (fun j ↦ TypeCat.ofHom (Subtype.val : S j → X)) ⋙ pmfFunctor.{u})) (a : s.pt),
        PMF.map (Subtype.val : ↥(⋂ j, S j) → X) (liftFun s a) = (s.π.app none a : PMF X) := by
      intro s a
      let p : PMF X := s.π.app none a
      let pJ : ∀ j : J, PMF (S j) := fun j ↦ s.π.app (some j) a
      apply PMF.ext
      intro x
      rw [PMF.map_apply]
      by_cases hx : x ∈ ⋂ j, S j
      · rw [tsum_eq_single (⟨x, hx⟩ : ↥(⋂ j, S j))]
        · simp only [↓reduceIte]; rfl
        · intro y hy
          have hne : x ≠ y.1 := fun heq ↦ hy (Subtype.ext heq.symm)
          simp [hne]
      · have hp0 : p x = 0 := by
          by_contra hne
          have hmem : x ∈ ⋂ j, S j := Set.mem_iInter.mpr fun j ↦ by
            have hw := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (s.w (.term j))) a
            change PMF.map (Subtype.val : S j → X) (pJ j) = p at hw
            rw [← hw, PMF.map_apply] at hne
            by_contra hxn
            apply hne
            exact tsum_eq_zero_iff.mpr fun y ↦ by
              have hne' : x ≠ y.1 := fun heq ↦ hxn (heq ▸ y.2)
              simp [hne']
          exact hx hmem
        change _ = p x
        rw [hp0]
        exact tsum_eq_zero_iff.mpr fun y ↦ by
          have hne : x ≠ y.1 := fun heq ↦ hx (heq ▸ y.2)
          simp [hne]
    refine ⟨⟨fun s ↦ TypeCat.ofHom (liftFun s), fun s j ↦ ?_⟩⟩
    ext a
    let p : PMF X := s.π.app none a
    let pJ : ∀ j : J, PMF (S j) := fun j ↦ s.π.app (some j) a
    cases j with
    | none =>
      exact hmapLift s a
    | some j =>
      change PMF.map (fun y : ↥(⋂ i, S i) ↦ (⟨y.1, Set.mem_iInter.mp y.2 j⟩ : S j))
        (liftFun s a) = pJ j
      have hinj : Function.Injective (PMF.map (Subtype.val : S j → X)) := by
        intro p₁ p₂ h
        apply PMF.ext
        intro y
        have hy := congrArg (fun q : PMF X ↦ q y.1) h
        rwa [pmf_map_apply_of_injective Subtype.val_injective,
          pmf_map_apply_of_injective Subtype.val_injective] at hy
      apply hinj
      have hw := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (s.w (.term j))) a
      change PMF.map (Subtype.val : S j → X) (pJ j) = p at hw
      rw [hw, PMF.map_comp]
      exact hmapLift s a

/-- Counterexample showing that the discrete probability distribution functor `PMF` does not
preserve arbitrary countable weak wide pullbacks (e.g., the product over `n : ℕ` of uniform
distributions on `Fin (n + 1)` admits no discrete joint distribution). -/
theorem not_preservesWeakWidePullbacks_pmf : ¬ PreservesWeakWidePullbacks pmfFunctor.{u} := by
  intro hwide
  let J : Type u := ULift.{u} ℕ
  let Y : J → Type u := fun n ↦ ULift.{u} (Fin (n.down + 1))
  let K : WidePullbackShape J ⥤ Type u :=
    WidePullbackShape.wideCospan PUnit.{u + 1} Y (fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit)
  let c : Cone K :=
    WidePullbackShape.mkCone (X := ∀ n : J, Y n)
      (TypeCat.ofHom fun _ ↦ PUnit.unit)
      (fun n ↦ TypeCat.ofHom fun f ↦ f n)
      (fun _ ↦ rfl)
  have hc : IsLimit c :=
    { lift := fun s ↦ TypeCat.ofHom fun a n ↦ s.π.app (some n) a
      fac := fun s j ↦ by
        cases j with
        | none => ext a; rfl
        | some n => rfl
      uniq := fun s m hm ↦ by
        ext a
        funext n
        exact congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _)) (hm (some n))) a }
  obtain ⟨wl⟩ := (hwide J).preserves ⟨hc.isWeakLimit⟩
  let s : Cone (K ⋙ pmfFunctor.{u}) :=
    WidePullbackShape.mkCone (X := PUnit.{u + 1})
      (TypeCat.ofHom fun _ ↦ PMF.pure PUnit.unit)
      (fun n ↦ TypeCat.ofHom fun _ ↦ Cslib.Probability.PMF.uniformOfFintype (Y n))
      (fun n ↦ by
        ext _
        change PMF.map (fun _ : Y n ↦ PUnit.unit)
          (Cslib.Probability.PMF.uniformOfFintype (Y n)) = PMF.pure PUnit.unit
        apply PMF.ext
        intro x
        cases x
        rw [PMF.map_apply]
        simpa using (Cslib.Probability.PMF.uniformOfFintype (Y n)).tsum_coe)
  let q : PMF (∀ n : J, Y n) := wl.lift s PUnit.unit
  obtain ⟨x, hx⟩ := q.support_nonempty
  have hpos : 0 < q x := pos_iff_ne_zero.mpr ((PMF.mem_support_iff q x).mp hx)
  have hlt_top : q x < ⊤ := lt_top_iff_ne_top.mpr (PMF.apply_ne_top q x)
  have hrpos : 0 < (q x).toReal := ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hlt_top)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (q x).toReal)
  have hfac := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
    (wl.fac s (some ⟨n⟩))) PUnit.unit
  change q.map (fun f ↦ f ⟨n⟩) = Cslib.Probability.PMF.uniformOfFintype (Y ⟨n⟩) at hfac
  have hval := congrArg (fun p : PMF (Y ⟨n⟩) ↦ p (x ⟨n⟩)) hfac
  have hle : q x ≤ (q.map (fun f ↦ f ⟨n⟩)) (x ⟨n⟩) := by
    rw [PMF.map_apply]
    convert le_tsum (fun f : ∀ m : J, Y m ↦ if x ⟨n⟩ = f ⟨n⟩ then q f else 0) x using 1
    · simp
    · exact tsum_congr fun a ↦ by by_cases h : x ⟨n⟩ = a ⟨n⟩ <;> simp [h]
  rw [hval, Cslib.Probability.PMF.uniformOfFintype_apply] at hle
  have hcard : Fintype.card (Y ⟨n⟩) = n + 1 := by simp [Y]
  rw [hcard] at hle
  have hreal : (q x).toReal ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
    have h1 := ENNReal.toReal_mono (by simp) hle
    have h2 : (((n + 1 : ℕ) : ENNReal)⁻¹).toReal = ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact h2 ▸ h1
  have hnpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hmul : 1 < (n + 1 : ℕ) * (q x).toReal := by
    have hlt1 : 1 / (q x).toReal < (n + 1 : ℕ) := by
      have : (n : ℝ) < (n + 1 : ℕ) := by norm_cast; omega
      linarith
    have := (div_lt_iff₀ hrpos).mp hlt1
    linarith
  have hmul2 : (n + 1 : ℕ) * (q x).toReal ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hreal (le_of_lt hnpos)
    rwa [mul_inv_cancel₀ (ne_of_gt hnpos)] at this
  linarith

/-- The uniform probability distribution supported on a non-empty finite subset `S ⊆ X`.
This directly supplies the full-support objects `A_q ∈ PMF (Q × Σ)` required by Theorem
`TopValueProblem_to_HFL` for probabilistic automata. -/
noncomputable def pmfUniformOnNonemptyFinite {X : Type u} (S : NonemptyFiniteSet X) : PMF X :=
  let : Fintype S.1 := S.2.1.fintype
  have : Nonempty S.1 := S.2.2.to_subtype
  (Cslib.Probability.PMF.uniformOfFintype S.1).map Subtype.val

theorem suppt_pmf {X : Type u} (p : PMF X) : suppt (F := pmfFunctor) p = p.support := by
  apply Set.Subset.antisymm
  · refine suppt_subset_of_inSubobject ?_
    let q : PMF p.support := ⟨fun x : p.support ↦ p x.1, by
      rw [CompleteLattice.summable.hasSum_iff, tsum_subtype (s := p.support)]
      calc
        (∑' x : X, Set.indicator p.support p x) = ∑' x : X, p x :=
          tsum_congr fun x ↦ by
            by_cases hx : x ∈ p.support
            · rw [Set.indicator_of_mem hx]
            · have hp0 : p x = 0 := by simpa [PMF.mem_support_iff] using hx
              rw [Set.indicator_of_notMem hx, hp0]
        _ = 1 := p.tsum_coe⟩
    refine ⟨q, ?_⟩
    apply PMF.ext
    intro x
    change (PMF.map (Subtype.val : p.support → X) q) x = p x
    rw [PMF.map_apply]
    by_cases hx : x ∈ p.support
    · rw [tsum_eq_single (⟨x, hx⟩ : p.support)]
      · simp only [↓reduceIte]; rfl
      · intro y hy
        have hne : x ≠ y.1 := fun heq ↦ hy (Subtype.ext heq.symm)
        simp [hne]
    · have hp0 : p x = 0 := by simpa [PMF.mem_support_iff] using hx
      rw [hp0]
      exact tsum_eq_zero_iff.mpr fun y ↦ by
        have hne : x ≠ y.1 := fun heq ↦ hx (heq ▸ y.2)
        simp [hne]
  · refine Set.subset_sInter fun T ⟨q, hq⟩ ↦ ?_
    let q' : PMF T := q
    change PMF.map (Subtype.val : T → X) q' = p at hq
    intro x hx
    have hne : (PMF.map (Subtype.val : T → X) q') x ≠ 0 := by
      rw [hq]
      exact (PMF.mem_support_iff p x).mp hx
    rw [PMF.map_apply] at hne
    by_contra hxn
    apply hne
    exact tsum_eq_zero_iff.mpr fun y ↦ by
      have hne' : x ≠ y.1 := fun heq ↦ hxn (heq ▸ y.2)
      simp [hne']

theorem suppt_pmfUniformOnNonemptyFinite {X : Type u} (S : NonemptyFiniteSet X) :
    suppt (F := pmfFunctor) (pmfUniformOnNonemptyFinite S) = S.1 := by
  rw [suppt_pmf]
  ext x
  let : Fintype S.1 := S.2.1.fintype
  have : Nonempty S.1 := S.2.2.to_subtype
  change x ∈ ((Cslib.Probability.PMF.uniformOfFintype S.1).map Subtype.val).support ↔ x ∈ S.1
  rw [PMF.mem_support_iff, PMF.map_apply]
  constructor
  · intro hne
    by_contra hxn
    apply hne
    exact tsum_eq_zero_iff.mpr fun y ↦ by
      have hne' : x ≠ y.1 := fun heq ↦ hxn (heq ▸ y.2)
      simp [hne']
  · intro hx
    rw [tsum_eq_single (⟨x, hx⟩ : S.1)]
    · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    · intro y hy
      have hne' : x ≠ y.1 := fun heq ↦ hy (Subtype.ext heq.symm)
      simp [hne']

end Papers.arxiv_2607_19160
