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

public import Papers.arxiv_2607_19160.TopValue
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits

import Mathlib.CategoryTheory.Types.Monomorphisms
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Categorical Adjunctions Between Automata and Labelled Transition Systems

This module formalizes Proposition `automata_and_transition_systems` (`main.tex:696-785`) from
Section 3 of Tay, Beohar, and Grellois, *A coalgebraic higher-order modal fixed-point logic*
(`arXiv:2607.19160`), constructing the four functors `L`, `R`, `H`, `K` between coalgebra
categories and proving the adjunctions $L \dashv R$ and $H \dashv K$, together with the
colimit-preservation of the composite $H \circ L$ and its exact agreement on objects with
`topValueCoalgebra`.

## Main definitions

- `labelledEndofunctor`: the endofunctor $F(-) \times (\Sigma + \mathbbm{2})$ on `Type u`.
- `functorL`, `functorR`: the adjoint pair
  $L : \mathbf{Coalg}((F(-))^\Sigma \times \mathbbm{2}) \rightleftarrows
    \mathbf{Coalg}(F(-) \times (\Sigma + \mathbbm{2})) : R$
  (`main.tex:701-728`).
- `functorH`, `functorK`: the adjoint pair
  $H : \mathbf{Coalg}(F(-) \times (\Sigma + \mathbbm{2})) \rightleftarrows
    \mathbf{Coalg}(F(-) \times \mathcal{P}(\Sigma + \{\checkmark\})) : K$
  (`main.tex:729-760`).

## Main results

- `adjunctionLR`: $L \dashv R$ (`main.tex:762-782`).
- `adjunctionHK`: $H \dashv K$ (`main.tex:762-784`).
- `adjunctionCompLH_KR`, `instPreservesColimitsCompLH`: the composite $H \circ L$ is left adjoint
  to $R \circ K$ and preserves all colimits (`main.tex:696`).
- `compLH_obj_eq_topValueCoalgebra`: on objects, $(H \circ L)(Q, \Delta)$ coincides with the
  coalgebra constructed in Theorem `TopValueProblem_to_HFL` when
  $A_q = \kappa_{Q \times \Sigma}(\{q\} \times \Sigma)$ (`main.tex:696`).
- `adjunctions_powerset_witness`: unconditional concrete instantiation on `powersetFunctor`.
-/

public section

namespace Papers.arxiv_2607_19160

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### Auxiliary Lemmas on Subobject Lifts and Labels -/

/-- The endofunctor `F(-) × (Σ + 2)` on `Type u` (`main.tex:701`). -/
@[expose]
def labelledEndofunctor (F : Type u ⥤ Type u) (Alph : Type u) : Type u ⥤ Type u where
  obj Y := F.obj Y × (Alph ⊕ Bool)
  map f := TypeCat.ofHom fun p ↦ (F.map f p.1, p.2)
  map_id _ := by
    ext p
    · change F.map (𝟙 _) p.1 = p.1; rw [F.map_id]; rfl
    · rfl
  map_comp f g := by
    ext p
    · change F.map (f ≫ g) p.1 = F.map g (F.map f p.1); rw [F.map_comp]; rfl
    · rfl

private theorem functor_map_comp_apply {F : Type u ⥤ Type u} {X Y Z : Type u}
    (f : X ⟶ Y) (g : Y ⟶ Z) (a : F.obj X) :
    F.map g (F.map f a) = F.map (f ≫ g) a :=
  (congrArg (fun φ : F.obj X ⟶ F.obj Z ↦ φ a) (F.map_comp f g)).symm

private theorem natTrans_naturality_apply {G F : Type u ⥤ Type u} (κ : G ⟶ F)
    {X Y : Type u} (f : X ⟶ Y) (a : G.obj X) :
    F.map f (κ.app X a) = κ.app Y (G.map f a) :=
  (congrArg (fun φ : G.obj X ⟶ F.obj Y ↦ φ a) (κ.naturality f)).symm

private theorem automatonHom_fst {F : Type u ⥤ Type u} {Alph : Type u}
    {X₁ X₂ : Endofunctor.Coalgebra (automatonEndofunctor F Alph)} (h : X₁ ⟶ X₂)
    (x : X₁.V) (c : Alph) :
    F.map h.f ((X₁.str x).1 c) = (X₂.str (h.f x)).1 c := by
  have hh : (fun c' ↦ F.map h.f ((X₁.str x).1 c'), (X₁.str x).2) = X₂.str (h.f x) :=
    congrArg (fun φ : X₁.V ⟶ (automatonEndofunctor F Alph).obj X₂.V ↦ φ x) h.h
  exact congrFun (congrArg Prod.fst hh) c

private theorem automatonHom_snd {F : Type u ⥤ Type u} {Alph : Type u}
    {X₁ X₂ : Endofunctor.Coalgebra (automatonEndofunctor F Alph)} (h : X₁ ⟶ X₂) (x : X₁.V) :
    (X₁.str x).2 = (X₂.str (h.f x)).2 := by
  have hh : (fun c' ↦ F.map h.f ((X₁.str x).1 c'), (X₁.str x).2) = X₂.str (h.f x) :=
    congrArg (fun φ : X₁.V ⟶ (automatonEndofunctor F Alph).obj X₂.V ↦ φ x) h.h
  exact congrArg Prod.snd hh

private theorem labelledHom_fst {F : Type u ⥤ Type u} {Alph : Type u}
    {Y₁ Y₂ : Endofunctor.Coalgebra (labelledEndofunctor F Alph)} (h : Y₁ ⟶ Y₂) (y : Y₁.V) :
    F.map h.f (Y₁.str y).1 = (Y₂.str (h.f y)).1 := by
  have hh : (F.map h.f (Y₁.str y).1, (Y₁.str y).2) = Y₂.str (h.f y) :=
    congrArg (fun φ : Y₁.V ⟶ (labelledEndofunctor F Alph).obj Y₂.V ↦ φ y) h.h
  exact congrArg Prod.fst hh

private theorem labelledHom_snd {F : Type u ⥤ Type u} {Alph : Type u}
    {Y₁ Y₂ : Endofunctor.Coalgebra (labelledEndofunctor F Alph)} (h : Y₁ ⟶ Y₂) (y : Y₁.V) :
    (Y₁.str y).2 = (Y₂.str (h.f y)).2 := by
  have hh : (F.map h.f (Y₁.str y).1, (Y₁.str y).2) = Y₂.str (h.f y) :=
    congrArg (fun φ : Y₁.V ⟶ (labelledEndofunctor F Alph).obj Y₂.V ↦ φ y) h.h
  exact congrArg Prod.snd hh

private theorem powersetLabelledHom_fst {F : Type u ⥤ Type u} {Alph : Type u}
    {Z₁ Z₂ : Endofunctor.Coalgebra (powersetLabelledEndofunctor F Alph)} (h : Z₁ ⟶ Z₂)
    (z : Z₁.V) :
    F.map h.f (Z₁.str z).1 = (Z₂.str (h.f z)).1 := by
  have hh : (F.map h.f (Z₁.str z).1, (Z₁.str z).2) = Z₂.str (h.f z) :=
    congrArg (fun φ : Z₁.V ⟶ (powersetLabelledEndofunctor F Alph).obj Z₂.V ↦ φ z) h.h
  exact congrArg Prod.fst hh

private theorem powersetLabelledHom_snd {F : Type u ⥤ Type u} {Alph : Type u}
    {Z₁ Z₂ : Endofunctor.Coalgebra (powersetLabelledEndofunctor F Alph)} (h : Z₁ ⟶ Z₂)
    (z : Z₁.V) :
    (Z₁.str z).2 = (Z₂.str (h.f z)).2 := by
  have hh : (F.map h.f (Z₁.str z).1, (Z₁.str z).2) = Z₂.str (h.f z) :=
    congrArg (fun φ : Z₁.V ⟶ (powersetLabelledEndofunctor F Alph).obj Z₂.V ↦ φ z) h.h
  exact congrArg Prod.snd hh

private theorem map_val_injective {F : Type u ⥤ Type u} [F.PreservesMonomorphisms]
    {Y : Type u} (U : Set Y) :
    Function.Injective (F.map (TypeCat.ofHom (Subtype.val : U → Y))) := by
  have hmono : Mono (TypeCat.ofHom (Subtype.val : U → Y)) :=
    (CategoryTheory.mono_iff_injective _).mpr Subtype.val_injective
  exact (CategoryTheory.mono_iff_injective _).mp (F.map_mono _)

/-- Chosen lift of `a ∈ F Y` into `F U` witnessing `InSubobject U a`. -/
noncomputable def liftSubobject {F : Type u ⥤ Type u} {Y : Type u} {U : Set Y}
    {a : F.obj Y} (h : InSubobject U a) : F.obj U :=
  Classical.choose h

private theorem map_val_liftSubobject {F : Type u ⥤ Type u} {Y : Type u} {U : Set Y}
    {a : F.obj Y} (h : InSubobject U a) :
    F.map (TypeCat.ofHom (Subtype.val : U → Y)) (liftSubobject h) = a :=
  Classical.choose_spec h

private theorem map_restrict_liftSubobject {F : Type u ⥤ Type u} [F.PreservesMonomorphisms]
    {Y Y' : Type u} {U : Set Y} {U' : Set Y'} (h : Y → Y') (hU : ∀ y ∈ U, h y ∈ U')
    {a : F.obj Y} (ha : InSubobject U a) {a' : F.obj Y'} (ha' : InSubobject U' a')
    (heq : F.map (TypeCat.ofHom h) a = a') :
    F.map (TypeCat.ofHom fun y : U ↦ (⟨h y.1, hU y.1 y.2⟩ : U')) (liftSubobject ha) =
      liftSubobject ha' := by
  apply map_val_injective U'
  rw [map_val_liftSubobject, functor_map_comp_apply]
  have hcomp : TypeCat.ofHom (fun y : U ↦ (⟨h y.1, hU y.1 y.2⟩ : U')) ≫
      TypeCat.ofHom (Subtype.val : U' → Y') =
      TypeCat.ofHom (Subtype.val : U → Y) ≫ TypeCat.ofHom h := rfl
  rw [hcomp, ← functor_map_comp_apply, map_val_liftSubobject, heq]

/-- Embedding `Σ + 2 ↪ P(Σ + {✓})` used by `H` and `K` (`main.tex:733-738`):
`inl c ↦ {some c}`, `inr true ↦ {none}`, `inr false ↦ ∅`. -/
@[expose]
def labelToSet {Alph : Type u} : Alph ⊕ Bool → Set (Option Alph)
  | .inl c => {some c}
  | .inr true => {none}
  | .inr false => ∅

theorem labelToSet_injective {Alph : Type u} : Function.Injective (@labelToSet Alph) := by
  intro x y h
  cases x with
  | inl c₁ =>
    cases y with
    | inl c₂ =>
      have hm : some c₁ ∈ labelToSet (.inl c₂) := by
        rw [← h]; exact Set.mem_singleton _
      simpa [labelToSet] using hm
    | inr b =>
      cases b
      · have hm : some c₁ ∈ labelToSet (.inr false : Alph ⊕ Bool) := by
          rw [← h]; exact Set.mem_singleton _
        exact hm.elim
      · have hm : some c₁ ∈ labelToSet (.inr true : Alph ⊕ Bool) := by
          rw [← h]; exact Set.mem_singleton _
        simp [labelToSet] at hm
  | inr b₁ =>
    cases b₁ with
    | false =>
      cases y with
      | inl c₂ =>
        have hm : some c₂ ∈ labelToSet (.inr false : Alph ⊕ Bool) := by
          rw [h]; exact Set.mem_singleton _
        exact hm.elim
      | inr b₂ =>
        cases b₂
        · rfl
        · have hm : (none : Option Alph) ∈ labelToSet (.inr false : Alph ⊕ Bool) := by
            rw [h]; exact Set.mem_singleton _
          exact hm.elim
    | true =>
      cases y with
      | inl c₂ =>
        have hm : some c₂ ∈ labelToSet (.inr true : Alph ⊕ Bool) := by
          rw [h]; exact Set.mem_singleton _
        simp [labelToSet] at hm
      | inr b₂ =>
        cases b₂
        · have hm : (none : Option Alph) ∈ labelToSet (.inr false : Alph ⊕ Bool) := by
            rw [← h]; exact Set.mem_singleton _
          exact hm.elim
        · rfl

theorem labelToSet_subsingleton {Alph : Type u} (x : Alph ⊕ Bool) :
    (labelToSet x).Subsingleton := by
  cases x with
  | inl c => exact Set.subsingleton_singleton
  | inr b => cases b <;> simp [labelToSet]

theorem existsUnique_labelToSet_of_subsingleton {Alph : Type u} {U : Set (Option Alph)}
    (hU : U.Subsingleton) : ∃! x : Alph ⊕ Bool, labelToSet x = U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · refine ⟨Sum.inr false, rfl, fun y hy ↦ labelToSet_injective hy⟩
  · have hEq : U = {o} := hU.eq_singleton_of_mem ho
    cases o with
    | none => exact ⟨Sum.inr true, hEq.symm, fun y hy ↦ labelToSet_injective (hy.trans hEq)⟩
    | some c => exact ⟨Sum.inl c, hEq.symm, fun y hy ↦ labelToSet_injective (hy.trans hEq)⟩

/-- Unique label in `Σ + 2` corresponding to a subsingleton subset of `Σ + {✓}`. -/
noncomputable def setToLabel {Alph : Type u} {U : Set (Option Alph)} (hU : U.Subsingleton) :
    Alph ⊕ Bool :=
  Classical.choose (existsUnique_labelToSet_of_subsingleton hU).exists

private theorem labelToSet_setToLabel {Alph : Type u} {U : Set (Option Alph)}
    (hU : U.Subsingleton) : labelToSet (setToLabel hU) = U :=
  Classical.choose_spec (existsUnique_labelToSet_of_subsingleton hU).exists

/-! ### Part 1: Functor `L : Coalg((F(-))^Σ × 2) ⥤ Coalg(F(-) × (Σ + 2))` (`main.tex:701-710`) -/

/-- The non-empty finite slice `{x} × Σ ⊆ X × Σ`. -/
def sliceSet {X Alph : Type u} [Finite Alph] [Nonempty Alph] (x : X) :
    NonemptyFiniteSet (X × Alph) :=
  ⟨{p : X × Alph | p.1 = x},
    by
      have hEq : {p : X × Alph | p.1 = x} = Set.range (fun c : Alph ↦ (x, c)) := by
        ext ⟨x', c⟩
        simp [eq_comm]
      rw [hEq]
      exact Set.finite_range _,
    let ⟨c₀⟩ := ‹Nonempty Alph›; ⟨(x, c₀), rfl⟩⟩

/-- Functor `L : Coalg((F(-))^Σ × 2) ⥤ Coalg(F(-) × (Σ + 2))` (`main.tex:701-710`). -/
@[expose]
def functorL (F : Type u ⥤ Type u) (Alph : Type u) [Finite Alph] [Nonempty Alph]
    (κ : nonemptyFinPowersetFunctor.{u} ⟶ F) :
    Endofunctor.Coalgebra (automatonEndofunctor F Alph) ⥤
      Endofunctor.Coalgebra (labelledEndofunctor F Alph) where
  obj X :=
    { V := X.V ⊕ (X.V × Alph)
      str := TypeCat.ofHom fun
        | .inl x => (F.map (TypeCat.ofHom Sum.inr) (κ.app (X.V × Alph) (sliceSet x)),
            Sum.inr (X.str x).2)
        | .inr (x, c) => (F.map (TypeCat.ofHom Sum.inl) ((X.str x).1 c), Sum.inl c) }
  map {X₁ X₂} h :=
    { f := TypeCat.ofHom (Sum.map h.f (Prod.map h.f id))
      h := by
        ext s
        cases s with
        | inl x =>
          apply Prod.ext
          · change F.map (TypeCat.ofHom (Sum.map (h.f : X₁.V → X₂.V)
                  (Prod.map (h.f : X₁.V → X₂.V) (id : Alph → Alph))))
                (F.map (TypeCat.ofHom (Sum.inr : X₁.V × Alph → X₁.V ⊕ (X₁.V × Alph)))
                  (κ.app (X₁.V × Alph) (sliceSet x))) =
              F.map (TypeCat.ofHom (Sum.inr : X₂.V × Alph → X₂.V ⊕ (X₂.V × Alph)))
                (κ.app (X₂.V × Alph) (sliceSet (h.f x)))
            rw [functor_map_comp_apply]
            have hcomp : TypeCat.ofHom (Sum.inr : X₁.V × Alph → X₁.V ⊕ (X₁.V × Alph)) ≫
                TypeCat.ofHom (Sum.map (h.f : X₁.V → X₂.V)
                  (Prod.map (h.f : X₁.V → X₂.V) (id : Alph → Alph))) =
                TypeCat.ofHom (Prod.map (h.f : X₁.V → X₂.V) (id : Alph → Alph)) ≫
                TypeCat.ofHom (Sum.inr : X₂.V × Alph → X₂.V ⊕ (X₂.V × Alph)) := rfl
            rw [hcomp, ← functor_map_comp_apply]
            refine congrArg (F.map (TypeCat.ofHom Sum.inr))
              ((natTrans_naturality_apply κ
                (TypeCat.ofHom (Prod.map (h.f : X₁.V → X₂.V) (id : Alph → Alph)))
                (sliceSet x)).trans ?_)
            congr 1
            apply Subtype.ext
            ext ⟨x', c⟩
            change (x', c) ∈ Prod.map (h.f : X₁.V → X₂.V) (id : Alph → Alph) '' (sliceSet x).1 ↔
              (x', c) ∈ (sliceSet (h.f x)).1
            simp only [sliceSet, Set.mem_image, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨⟨x₁, c₁⟩, hx₁, hprod⟩
              cases hprod
              exact congrArg h.f hx₁
            · rintro rfl; exact ⟨(x, c), rfl, rfl⟩
          · exact congrArg Sum.inr (automatonHom_snd h x)
        | inr xc =>
          rcases xc with ⟨x, c⟩
          apply Prod.ext
          · change F.map (TypeCat.ofHom (Sum.map (h.f : X₁.V → X₂.V)
                  (Prod.map (h.f : X₁.V → X₂.V) (id : Alph → Alph))))
                (F.map (TypeCat.ofHom (Sum.inl : X₁.V → X₁.V ⊕ (X₁.V × Alph)))
                  ((X₁.str x).1 c)) =
              F.map (TypeCat.ofHom (Sum.inl : X₂.V → X₂.V ⊕ (X₂.V × Alph)))
                ((X₂.str (h.f x)).1 c)
            rw [functor_map_comp_apply]
            have hcomp : TypeCat.ofHom (Sum.inl : X₁.V → X₁.V ⊕ (X₁.V × Alph)) ≫
                TypeCat.ofHom (Sum.map (h.f : X₁.V → X₂.V)
                  (Prod.map (h.f : X₁.V → X₂.V) (id : Alph → Alph))) =
                h.f ≫ TypeCat.ofHom (Sum.inl : X₂.V → X₂.V ⊕ (X₂.V × Alph)) := rfl
            rw [hcomp, ← functor_map_comp_apply]
            exact congrArg (F.map (TypeCat.ofHom Sum.inl)) (automatonHom_fst h x c)
          · rfl }
  map_id X := by
    ext s
    cases s <;> rfl
  map_comp f g := by
    ext s
    cases s <;> rfl

/-! ### Part 2: Functor `R : Coalg(F(-) × (Σ + 2)) ⥤ Coalg((F(-))^Σ × 2)` (`main.tex:711-728`) -/

/-- The monotone operator `Φ : P(Y) →o P(Y)` defining the carrier `Ȳ = gfp(Φ)` of `R(Y, γ)`
(`main.tex:713-721`). -/
def rPhi (F : Type u ⥤ Type u) (Alph : Type u)
    (κ : nonemptyFinPowersetFunctor.{u} ⟶ F)
    (Y : Endofunctor.Coalgebra (labelledEndofunctor F Alph)) :
    Set Y.V →o Set Y.V where
  toFun U :=
    {y : Y.V |
      (∃ b : Bool, (Y.str y).2 = Sum.inr b) ∧
      ∃ S : NonemptyFiniteSet Y.V,
        (Y.str y).1 = κ.app Y.V S ∧
        Nat.card S.1 = Nat.card Alph ∧
        ∀ c : Alph, ∃ yc ∈ S.1, InSubobject U (Y.str yc).1 ∧ (Y.str yc).2 = Sum.inl c}
  monotone' U₁ U₂ hU y hy := by
    refine ⟨hy.1, ?_⟩
    obtain ⟨S, hκ, hcard, hcov⟩ := hy.2
    refine ⟨S, hκ, hcard, fun c ↦ ?_⟩
    obtain ⟨yc, hycS, hin, hlab⟩ := hcov c
    exact ⟨yc, hycS, inSubobject_mono hU hin, hlab⟩

/-- The state space `Ȳ = gfp(Φ)` of `R(Y, γ)` (`main.tex:722`). -/
def rCarrier (F : Type u ⥤ Type u) (Alph : Type u)
    (κ : nonemptyFinPowersetFunctor.{u} ⟶ F)
    (Y : Endofunctor.Coalgebra (labelledEndofunctor F Alph)) : Set Y.V :=
  OrderHom.gfp (rPhi F Alph κ Y)

/-- Fixed-point unfolding characterizing membership in `rCarrier F Alph κ Y`. -/
theorem mem_rCarrier_iff {F : Type u ⥤ Type u} {Alph : Type u}
    {κ : nonemptyFinPowersetFunctor.{u} ⟶ F}
    {Y : Endofunctor.Coalgebra (labelledEndofunctor F Alph)} {y : Y.V} :
    y ∈ rCarrier F Alph κ Y ↔
      (∃ b : Bool, (Y.str y).2 = Sum.inr b) ∧
      ∃ S : NonemptyFiniteSet Y.V,
        (Y.str y).1 = κ.app Y.V S ∧
        Nat.card S.1 = Nat.card Alph ∧
        ∀ c : Alph,
          ∃ yc ∈ S.1, InSubobject (rCarrier F Alph κ Y) (Y.str yc).1 ∧
            (Y.str yc).2 = Sum.inl c := by
  have hfix : rCarrier F Alph κ Y = rPhi F Alph κ Y (rCarrier F Alph κ Y) :=
    (OrderHom.isFixedPt_gfp (rPhi F Alph κ Y)).symm
  conv_lhs => rw [hfix]
  rfl

private theorem rPhi_subset_unique {F : Type u ⥤ Type u} {Alph : Type u} [Finite Alph]
    {Y : Endofunctor.Coalgebra (labelledEndofunctor F Alph)}
    {S : NonemptyFiniteSet Y.V}
    (hcard : Nat.card S.1 = Nat.card Alph)
    (pick : Alph → Y.V) (hpickS : ∀ c, pick c ∈ S.1)
    (hpickLab : ∀ c, (Y.str (pick c)).2 = Sum.inl c) :
    (∀ z ∈ S.1, ∃! c : Alph, pick c = z) ∧
      (∀ (c : Alph) (z : Y.V), z ∈ S.1 → (Y.str z).2 = Sum.inl c → z = pick c) := by
  have : Finite S.1 := S.2.1.to_subtype
  let f : Alph → S.1 := fun c ↦ ⟨pick c, hpickS c⟩
  have hfinj : Function.Injective f := by
    intro c₁ c₂ h
    have hlab : (Y.str (pick c₁)).2 = (Y.str (pick c₂)).2 :=
      congrArg (fun x : S.1 ↦ (Y.str x.1).2) h
    rw [hpickLab c₁, hpickLab c₂] at hlab
    exact Sum.inl.inj hlab
  have hfcard : Nat.card Alph = Nat.card S.1 := hcard.symm
  have hfbij : Function.Bijective f := by
    let : Fintype Alph := Fintype.ofFinite Alph
    let : Fintype S.1 := Fintype.ofFinite S.1
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hfinj, ?_⟩
    simpa [Nat.card_eq_fintype_card] using hfcard
  refine ⟨fun z hz ↦ ?_, fun c z hz hlab ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hfbij.2 ⟨z, hz⟩
    refine ⟨c, congrArg Subtype.val hc, fun c' hc' ↦
      hfinj (Subtype.ext (hc'.trans (congrArg Subtype.val hc).symm))⟩
  · obtain ⟨c', hc'⟩ := hfbij.2 ⟨z, hz⟩
    have hcz : pick c' = z := congrArg Subtype.val hc'
    have hEq : Sum.inl c' = (Sum.inl c : Alph ⊕ Bool) := by
      rw [← hpickLab c', hcz, hlab]
    have hcc' : c' = c := Sum.inl.inj hEq
    exact hcz.symm.trans (congrArg pick hcc')

/-- Chosen non-empty finite successor set witnessing `y ∈ rCarrier F Alph κ Y`. -/
noncomputable def rSubSet {F : Type u ⥤ Type u} {Alph : Type u}
    {κ : nonemptyFinPowersetFunctor.{u} ⟶ F}
    {Y : Endofunctor.Coalgebra (labelledEndofunctor F Alph)} (y : rCarrier F Alph κ Y) :
    NonemptyFiniteSet Y.V :=
  Classical.choose (mem_rCarrier_iff.mp y.2).2

/-- Defining specification of `rSubSet y`. -/
theorem rSubSet_spec {F : Type u ⥤ Type u} {Alph : Type u}
    {κ : nonemptyFinPowersetFunctor.{u} ⟶ F}
    {Y : Endofunctor.Coalgebra (labelledEndofunctor F Alph)} (y : rCarrier F Alph κ Y) :
    (Y.str y.1).1 = κ.app Y.V (rSubSet y) ∧
    Nat.card (rSubSet y).1 = Nat.card Alph ∧
    ∀ c : Alph, ∃ yc ∈ (rSubSet y).1,
      InSubobject (rCarrier F Alph κ Y) (Y.str yc).1 ∧ (Y.str yc).2 = Sum.inl c :=
  Classical.choose_spec (mem_rCarrier_iff.mp y.2).2

/-- Chosen `c`-labelled successor state in `rSubSet y`. -/
noncomputable def rSucc {F : Type u ⥤ Type u} {Alph : Type u}
    {κ : nonemptyFinPowersetFunctor.{u} ⟶ F}
    {Y : Endofunctor.Coalgebra (labelledEndofunctor F Alph)}
    (y : rCarrier F Alph κ Y) (c : Alph) : Y.V :=
  Classical.choose ((rSubSet_spec y).2.2 c)

/-- Defining specification of `rSucc y c`. -/
theorem rSucc_spec {F : Type u ⥤ Type u} {Alph : Type u}
    {κ : nonemptyFinPowersetFunctor.{u} ⟶ F}
    {Y : Endofunctor.Coalgebra (labelledEndofunctor F Alph)}
    (y : rCarrier F Alph κ Y) (c : Alph) :
    rSucc y c ∈ (rSubSet y).1 ∧
    InSubobject (rCarrier F Alph κ Y) (Y.str (rSucc y c)).1 ∧
    (Y.str (rSucc y c)).2 = Sum.inl c :=
  Classical.choose_spec ((rSubSet_spec y).2.2 c)

/-- Acceptance boolean extracted from a state `y ∈ rCarrier F Alph κ Y`. -/
noncomputable def rBool {F : Type u ⥤ Type u} {Alph : Type u}
    {κ : nonemptyFinPowersetFunctor.{u} ⟶ F}
    {Y : Endofunctor.Coalgebra (labelledEndofunctor F Alph)} (y : rCarrier F Alph κ Y) : Bool :=
  Classical.choose (mem_rCarrier_iff.mp y.2).1

private theorem rBool_spec {F : Type u ⥤ Type u} {Alph : Type u}
    {κ : nonemptyFinPowersetFunctor.{u} ⟶ F}
    {Y : Endofunctor.Coalgebra (labelledEndofunctor F Alph)} (y : rCarrier F Alph κ Y) :
    (Y.str y.1).2 = Sum.inr (rBool y) :=
  Classical.choose_spec (mem_rCarrier_iff.mp y.2).1

/-- Coalgebra homomorphisms preserve the greatest fixed point carrier `rCarrier`. -/
theorem rCarrier_image_subset {F : Type u ⥤ Type u} {Alph : Type u} [Finite Alph]
    {κ : nonemptyFinPowersetFunctor.{u} ⟶ F}
    {Y₁ Y₂ : Endofunctor.Coalgebra (labelledEndofunctor F Alph)} (h : Y₁ ⟶ Y₂) :
    h.f '' rCarrier F Alph κ Y₁ ⊆ rCarrier F Alph κ Y₂ := by
  refine OrderHom.le_gfp (rPhi F Alph κ Y₂) ?_
  rintro _ ⟨y, hy, rfl⟩
  let y' : rCarrier F Alph κ Y₁ := ⟨y, hy⟩
  have h1 : F.map h.f (Y₁.str y).1 = (Y₂.str (h.f y)).1 := labelledHom_fst h y
  have h2 : (Y₁.str y).2 = (Y₂.str (h.f y)).2 := labelledHom_snd h y
  refine ⟨⟨rBool y', h2.symm.trans (rBool_spec y')⟩, ?_⟩
  let S₁ := rSubSet y'
  let S₂ : NonemptyFiniteSet Y₂.V :=
    nonemptyFinPowersetFunctor.map h.f S₁
  have hκ₂ : (Y₂.str (h.f y)).1 = κ.app Y₂.V S₂ := by
    rw [← h1, (rSubSet_spec y').1]
    exact natTrans_naturality_apply κ h.f S₁
  have hbij := rPhi_subset_unique (rSubSet_spec y').2.1
    (rSucc y') (fun c ↦ (rSucc_spec y' c).1) (fun c ↦ (rSucc_spec y' c).2.2)
  have hS₁eq : S₁.1 = Set.range (rSucc y') := by
    ext z
    constructor
    · intro hz
      obtain ⟨c, hc, _⟩ := hbij.1 z hz
      exact ⟨c, hc⟩
    · rintro ⟨c, rfl⟩
      exact (rSucc_spec y' c).1
  have hS₂eq : S₂.1 = Set.range (fun c ↦ h.f (rSucc y' c)) := by
    change h.f '' S₁.1 = _
    rw [hS₁eq, Set.image_eq_range]
    ext z
    simp
  have hmap_lab : ∀ c : Alph, (Y₂.str (h.f (rSucc y' c))).2 = Sum.inl c := fun c ↦
    (labelledHom_snd h (rSucc y' c)).symm.trans (rSucc_spec y' c).2.2
  have hinj_hr : Function.Injective (fun c : Alph ↦ h.f (rSucc y' c)) := by
    intro c₁ c₂ heq
    have hlab := congrArg (fun z ↦ (Y₂.str z).2) heq
    rw [hmap_lab c₁, hmap_lab c₂] at hlab
    exact Sum.inl.inj hlab
  have hcard₂ : Nat.card S₂.1 = Nat.card Alph := by
    rw [hS₂eq]
    exact Nat.card_congr (Equiv.ofInjective _ hinj_hr).symm
  refine ⟨S₂, hκ₂, hcard₂, fun c ↦ ?_⟩
  refine ⟨h.f (rSucc y' c), hS₂eq ▸ ⟨c, rfl⟩, ?_, hmap_lab c⟩
  rw [← labelledHom_fst h (rSucc y' c)]
  exact inSubobject_map_image h.f (rSucc_spec y' c).2.1

/-- Functor `R : Coalg(F(-) × (Σ + 2)) ⥤ Coalg((F(-))^Σ × 2)` (`main.tex:711-728`). -/
@[expose]
noncomputable def functorR (F : Type u ⥤ Type u) [F.PreservesMonomorphisms]
    (Alph : Type u) [Finite Alph]
    (κ : nonemptyFinPowersetFunctor.{u} ⟶ F) [∀ X : Type u, Mono (κ.app X)] :
    Endofunctor.Coalgebra (labelledEndofunctor F Alph) ⥤
      Endofunctor.Coalgebra (automatonEndofunctor F Alph) where
  obj Y :=
    { V := rCarrier F Alph κ Y
      str := TypeCat.ofHom fun y ↦
        (fun c ↦ liftSubobject (rSucc_spec y c).2.1, rBool y) }
  map {Y₁ Y₂} h :=
    { f := TypeCat.ofHom fun y ↦
        ⟨h.f y.1, rCarrier_image_subset h (Set.mem_image_of_mem h.f y.2)⟩
      h := by
        ext y
        apply Prod.ext
        · funext c
          let y₂ : rCarrier F Alph κ Y₂ :=
            ⟨h.f y.1, rCarrier_image_subset h (Set.mem_image_of_mem h.f y.2)⟩
          have h1 : F.map h.f (Y₁.str y.1).1 = (Y₂.str y₂.1).1 := labelledHom_fst h y.1
          have hκEq : κ.app Y₂.V (nonemptyFinPowersetFunctor.map h.f (rSubSet y)) =
              κ.app Y₂.V (rSubSet y₂) := by
            rw [← natTrans_naturality_apply κ h.f (rSubSet y), ← (rSubSet_spec y).1, h1,
              (rSubSet_spec y₂).1]
          have hS_eq : h.f '' (rSubSet y).1 = (rSubSet y₂).1 :=
            congrArg Subtype.val (((CategoryTheory.mono_iff_injective (κ.app Y₂.V)).mp
              inferInstance) hκEq)
          have hbij₂ := rPhi_subset_unique (rSubSet_spec y₂).2.1
            (rSucc y₂) (fun c' ↦ (rSucc_spec y₂ c').1) (fun c' ↦ (rSucc_spec y₂ c').2.2)
          have hlab : (Y₂.str (h.f (rSucc y c))).2 = Sum.inl c :=
            (labelledHom_snd h (rSucc y c)).symm.trans (rSucc_spec y c).2.2
          have hsuccEq : h.f (rSucc y c) = rSucc y₂ c :=
            hbij₂.2 c (h.f (rSucc y c))
              (hS_eq ▸ Set.mem_image_of_mem h.f (rSucc_spec y c).1) hlab
          have hEqA : F.map h.f (Y₁.str (rSucc y c)).1 = (Y₂.str (rSucc y₂ c)).1 := by
            rw [← hsuccEq]
            exact labelledHom_fst h (rSucc y c)
          exact map_restrict_liftSubobject h.f
            (fun z hz ↦ rCarrier_image_subset h (Set.mem_image_of_mem h.f hz))
            (rSucc_spec y c).2.1 (rSucc_spec y₂ c).2.1 hEqA
        · let y₂ : rCarrier F Alph κ Y₂ :=
            ⟨h.f y.1, rCarrier_image_subset h (Set.mem_image_of_mem h.f y.2)⟩
          have h2 : (Y₁.str y.1).2 = (Y₂.str y₂.1).2 := labelledHom_snd h y.1
          rw [rBool_spec y, rBool_spec y₂] at h2
          exact Sum.inr.inj h2 }
  map_id _ := by ext y; rfl
  map_comp _ _ := by ext y; rfl

/-! ### Part 3: Adjunction `L ⊣ R` (`main.tex:762-782`) -/

private theorem adjLR_inl_mem_rCarrier {F : Type u ⥤ Type u} {Alph : Type u}
    [Finite Alph] [Nonempty Alph] {κ : nonemptyFinPowersetFunctor.{u} ⟶ F}
    {X : Endofunctor.Coalgebra (automatonEndofunctor F Alph)}
    {Y : Endofunctor.Coalgebra (labelledEndofunctor F Alph)}
    (f : (functorL F Alph κ).obj X ⟶ Y) (x : X.V) :
    f.f (Sum.inl x) ∈ rCarrier F Alph κ Y := by
  have hsub : Set.range (fun x' : X.V ↦ f.f (Sum.inl x')) ⊆ rCarrier F Alph κ Y := by
    refine OrderHom.le_gfp (rPhi F Alph κ Y) ?_
    rintro _ ⟨x', rfl⟩
    have h1 : F.map f.f (F.map (TypeCat.ofHom Sum.inr) (κ.app (X.V × Alph) (sliceSet x'))) =
        (Y.str (f.f (Sum.inl x'))).1 := labelledHom_fst f (Sum.inl x')
    have h2 : Sum.inr (X.str x').2 = (Y.str (f.f (Sum.inl x'))).2 :=
      labelledHom_snd f (Sum.inl x')
    refine ⟨⟨(X.str x').2, h2.symm⟩, ?_⟩
    let g : X.V × Alph → Y.V := fun p ↦ f.f (Sum.inr p)
    let S : NonemptyFiniteSet Y.V :=
      nonemptyFinPowersetFunctor.map (TypeCat.ofHom g) (sliceSet x')
    have hκS : (Y.str (f.f (Sum.inl x'))).1 = κ.app Y.V S := by
      let ffun : X.V ⊕ (X.V × Alph) → Y.V := f.f
      have hmap : F.map (TypeCat.ofHom g) (κ.app (X.V × Alph) (sliceSet x')) =
          (Y.str (f.f (Sum.inl x'))).1 :=
        (functor_map_comp_apply (TypeCat.ofHom Sum.inr) (TypeCat.ofHom ffun) _).symm.trans h1
      exact hmap.symm.trans (natTrans_naturality_apply κ (TypeCat.ofHom g) (sliceSet x'))
    have hlabc : ∀ c : Alph, (Y.str (f.f (Sum.inr (x', c)))).2 = Sum.inl c := fun c ↦
      (labelledHom_snd f (Sum.inr (x', c))).symm
    have hinjc : Function.Injective (fun c : Alph ↦ f.f (Sum.inr (x', c))) := by
      intro c₁ c₂ heq
      have hlab := congrArg (fun z ↦ (Y.str z).2) heq
      rw [hlabc c₁, hlabc c₂] at hlab
      exact Sum.inl.inj hlab
    have hSeq : S.1 = Set.range (fun c : Alph ↦ f.f (Sum.inr (x', c))) := by
      ext z
      change z ∈ g '' (sliceSet x').1 ↔ z ∈ Set.range (fun c : Alph ↦ f.f (Sum.inr (x', c)))
      simp only [Set.mem_image, sliceSet, Set.mem_ofPred_eq, Set.mem_range, g]
      constructor
      · rintro ⟨⟨x'', c⟩, rfl, rfl⟩; exact ⟨c, rfl⟩
      · rintro ⟨c, rfl⟩; exact ⟨(x', c), rfl, rfl⟩
    have hcardS : Nat.card S.1 = Nat.card Alph := by
      rw [hSeq]
      exact Nat.card_congr (Equiv.ofInjective _ hinjc).symm
    refine ⟨S, hκS, hcardS, fun c ↦ ?_⟩
    refine ⟨f.f (Sum.inr (x', c)), hSeq ▸ ⟨c, rfl⟩, ?_, hlabc c⟩
    have h1c : F.map f.f (F.map (TypeCat.ofHom Sum.inl) ((X.str x').1 c)) =
        (Y.str (f.f (Sum.inr (x', c)))).1 := labelledHom_fst f (Sum.inr (x', c))
    let ffun : X.V ⊕ (X.V × Alph) → Y.V := f.f
    have h2c : F.map (TypeCat.ofHom (fun x'' : X.V ↦ f.f (Sum.inl x''))) ((X.str x').1 c) =
        (Y.str (f.f (Sum.inr (x', c)))).1 :=
      (functor_map_comp_apply (TypeCat.ofHom Sum.inl) (TypeCat.ofHom ffun) _).symm.trans h1c
    rw [← h2c]
    have hrange := inSubobject_map_image (fun x'' : X.V ↦ f.f (Sum.inl x''))
      (inSubobject_univ ((X.str x').1 c))
    simpa [Set.image_univ] using hrange
  exact hsub ⟨x, rfl⟩

private theorem adjLR_inr_eq_rSucc {F : Type u ⥤ Type u} {Alph : Type u}
    [Finite Alph] [Nonempty Alph] {κ : nonemptyFinPowersetFunctor.{u} ⟶ F}
    [∀ X : Type u, Mono (κ.app X)]
    {X : Endofunctor.Coalgebra (automatonEndofunctor F Alph)}
    {Y : Endofunctor.Coalgebra (labelledEndofunctor F Alph)}
    (f : (functorL F Alph κ).obj X ⟶ Y) (x : X.V) (c : Alph) :
    f.f (Sum.inr (x, c)) = rSucc ⟨f.f (Sum.inl x), adjLR_inl_mem_rCarrier f x⟩ c := by
  let yx : rCarrier F Alph κ Y := ⟨f.f (Sum.inl x), adjLR_inl_mem_rCarrier f x⟩
  have h1 : F.map f.f (F.map (TypeCat.ofHom Sum.inr) (κ.app (X.V × Alph) (sliceSet x))) =
      (Y.str yx.1).1 := labelledHom_fst f (Sum.inl x)
  let g : X.V × Alph → Y.V := fun p ↦ f.f (Sum.inr p)
  let ffun : X.V ⊕ (X.V × Alph) → Y.V := f.f
  have h2 : F.map (TypeCat.ofHom g) (κ.app (X.V × Alph) (sliceSet x)) = (Y.str yx.1).1 :=
    (functor_map_comp_apply (TypeCat.ofHom Sum.inr) (TypeCat.ofHom ffun) _).symm.trans h1
  have hκEq : κ.app Y.V (nonemptyFinPowersetFunctor.map (TypeCat.ofHom g) (sliceSet x)) =
      κ.app Y.V (rSubSet yx) :=
    (natTrans_naturality_apply κ (TypeCat.ofHom g) (sliceSet x)).symm.trans
      (h2.trans (rSubSet_spec yx).1)
  have hSeq : g '' (sliceSet x).1 = (rSubSet yx).1 :=
    congrArg Subtype.val (((CategoryTheory.mono_iff_injective (κ.app Y.V)).mp
      inferInstance) hκEq)
  have hbij := rPhi_subset_unique (rSubSet_spec yx).2.1
    (rSucc yx) (fun c' ↦ (rSucc_spec yx c').1) (fun c' ↦ (rSucc_spec yx c').2.2)
  have hlab : (Y.str (f.f (Sum.inr (x, c)))).2 = Sum.inl c :=
    (labelledHom_snd f (Sum.inr (x, c))).symm
  exact hbij.2 c (f.f (Sum.inr (x, c))) (hSeq ▸ ⟨(x, c), rfl, rfl⟩) hlab

/-- Adjunction `L ⊣ R` (`automata_and_transition_systems`, `main.tex:762-782`). -/
noncomputable def adjunctionLR (F : Type u ⥤ Type u) [F.PreservesMonomorphisms]
    (Alph : Type u) [Finite Alph] [Nonempty Alph]
    (κ : nonemptyFinPowersetFunctor.{u} ⟶ F) [∀ X : Type u, Mono (κ.app X)] :
    functorL F Alph κ ⊣ functorR F Alph κ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦
            { f := TypeCat.ofHom fun x ↦ ⟨f.f (Sum.inl x), adjLR_inl_mem_rCarrier f x⟩
              h := by
                ext x
                apply Prod.ext
                · funext c
                  let yx : rCarrier F Alph κ Y := ⟨f.f (Sum.inl x), adjLR_inl_mem_rCarrier f x⟩
                  change F.map (TypeCat.ofHom fun x' : X.V ↦
                      (⟨f.f (Sum.inl x'), adjLR_inl_mem_rCarrier f x'⟩ : rCarrier F Alph κ Y))
                      ((X.str x).1 c) = liftSubobject (rSucc_spec yx c).2.1
                  apply map_val_injective (rCarrier F Alph κ Y)
                  rw [map_val_liftSubobject, ← adjLR_inr_eq_rSucc f x c]
                  let ffun : X.V ⊕ (X.V × Alph) → Y.V := f.f
                  exact (functor_map_comp_apply
                    (TypeCat.ofHom fun x' : X.V ↦
                      (⟨f.f (Sum.inl x'), adjLR_inl_mem_rCarrier f x'⟩ : rCarrier F Alph κ Y))
                    (TypeCat.ofHom (Subtype.val : rCarrier F Alph κ Y → Y.V))
                    ((X.str x).1 c)).trans
                    ((functor_map_comp_apply (TypeCat.ofHom Sum.inl) (TypeCat.ofHom ffun)
                      ((X.str x).1 c)).symm.trans (labelledHom_fst f (Sum.inr (x, c))))
                · let yx : rCarrier F Alph κ Y := ⟨f.f (Sum.inl x), adjLR_inl_mem_rCarrier f x⟩
                  change (X.str x).2 = rBool yx
                  have h2 : Sum.inr (X.str x).2 = (Y.str yx.1).2 := labelledHom_snd f (Sum.inl x)
                  rw [rBool_spec yx] at h2
                  exact Sum.inr.inj h2 }
          invFun := fun g ↦
            let inv : X.V ⊕ (X.V × Alph) → Y.V := fun
              | .inl x => (g.f x).1
              | .inr (x, c) => rSucc (g.f x) c
            { f := TypeCat.ofHom inv
              h := by
                ext s
                cases s with
                | inl x =>
                  apply Prod.ext
                  · change F.map (TypeCat.ofHom inv)
                        (F.map (TypeCat.ofHom Sum.inr) (κ.app (X.V × Alph) (sliceSet x))) =
                      (Y.str (g.f x).1).1
                    let k : X.V × Alph → Y.V := fun p ↦ rSucc (g.f p.1) p.2
                    have hmap : F.map (TypeCat.ofHom inv)
                        (F.map (TypeCat.ofHom Sum.inr) (κ.app (X.V × Alph) (sliceSet x))) =
                        F.map (TypeCat.ofHom k) (κ.app (X.V × Alph) (sliceSet x)) :=
                      functor_map_comp_apply (TypeCat.ofHom Sum.inr) (TypeCat.ofHom inv) _
                    refine hmap.trans ((natTrans_naturality_apply κ (TypeCat.ofHom k)
                      (sliceSet x)).trans ?_)
                    rw [(rSubSet_spec (g.f x)).1]
                    congr 1
                    apply Subtype.ext
                    have hbij := rPhi_subset_unique (rSubSet_spec (g.f x)).2.1 (rSucc (g.f x))
                      (fun c ↦ (rSucc_spec (g.f x) c).1) (fun c ↦ (rSucc_spec (g.f x) c).2.2)
                    ext z
                    change z ∈ k '' (sliceSet x).1 ↔ z ∈ (rSubSet (g.f x)).1
                    simp only [Set.mem_image, sliceSet, Set.mem_ofPred_eq, k]
                    constructor
                    · rintro ⟨⟨x', c⟩, hx', rfl⟩
                      rw [hx']
                      exact (rSucc_spec (g.f x) c).1
                    · intro hz
                      obtain ⟨c, hc, _⟩ := hbij.1 z hz
                      exact ⟨(x, c), rfl, hc⟩
                  · have h2 : (X.str x).2 = rBool (g.f x) := automatonHom_snd g x
                    change Sum.inr (X.str x).2 = (Y.str (g.f x).1).2
                    rw [h2, rBool_spec (g.f x)]
                | inr xc =>
                  rcases xc with ⟨x, c⟩
                  apply Prod.ext
                  · change F.map (TypeCat.ofHom inv)
                        (F.map (TypeCat.ofHom Sum.inl) ((X.str x).1 c)) =
                      (Y.str (rSucc (g.f x) c)).1
                    let gfun : X.V → rCarrier F Alph κ Y := g.f
                    have hmap : F.map (TypeCat.ofHom inv)
                        (F.map (TypeCat.ofHom Sum.inl) ((X.str x).1 c)) =
                        F.map (TypeCat.ofHom (Subtype.val : rCarrier F Alph κ Y → Y.V))
                          (F.map (TypeCat.ofHom gfun) ((X.str x).1 c)) :=
                      (functor_map_comp_apply (TypeCat.ofHom Sum.inl) (TypeCat.ofHom inv) _).trans
                        (functor_map_comp_apply (TypeCat.ofHom gfun)
                          (TypeCat.ofHom (Subtype.val : rCarrier F Alph κ Y → Y.V)) _).symm
                    have hgc : F.map (TypeCat.ofHom gfun) ((X.str x).1 c) =
                        liftSubobject (rSucc_spec (g.f x) c).2.1 :=
                      automatonHom_fst g x c
                    exact hmap.trans ((congrArg
                      (F.map (TypeCat.ofHom (Subtype.val : rCarrier F Alph κ Y → Y.V))) hgc).trans
                      (map_val_liftSubobject _))
                  · exact (rSucc_spec (g.f x) c).2.2.symm }
          left_inv := fun f ↦ by
            ext s
            cases s with
            | inl x => rfl
            | inr xc => exact (adjLR_inr_eq_rSucc f xc.1 xc.2).symm
          right_inv := fun g ↦ by
            ext x
            rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by
        ext s
        cases s <;> rfl
      homEquiv_naturality_right := fun _ _ ↦ by
        ext x
        rfl }

/-! ### Part 4: Functors `H` and `K`, and Adjunction `H ⊣ K` (`main.tex:729-784`) -/

/-- Functor `H : Coalg(F(-) × (Σ + 2)) ⥤ Coalg(F(-) × P(Σ + {✓}))` (`main.tex:729-742`). -/
@[expose]
def functorH (F : Type u ⥤ Type u) (Alph : Type u) :
    Endofunctor.Coalgebra (labelledEndofunctor F Alph) ⥤
      Endofunctor.Coalgebra (powersetLabelledEndofunctor F Alph) where
  obj Y :=
    { V := Y.V
      str := TypeCat.ofHom fun y ↦ ((Y.str y).1, labelToSet (Y.str y).2) }
  map {Y₁ Y₂} h :=
    { f := h.f
      h := by
        ext y
        exact Prod.ext (labelledHom_fst h y) (congrArg labelToSet (labelledHom_snd h y)) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The monotone operator `Ψ : P(Z) →o P(Z)` defining `Z̃ = gfp(Ψ)` of `K(Z, ζ)`
(`main.tex:745-749`). -/
def kPsi (F : Type u ⥤ Type u) (Alph : Type u)
    (Z : Endofunctor.Coalgebra (powersetLabelledEndofunctor F Alph)) :
    Set Z.V →o Set Z.V where
  toFun V := {z : Z.V | InSubobject V (Z.str z).1 ∧ (Z.str z).2.Subsingleton}
  monotone' _ _ hV _ hz := ⟨inSubobject_mono hV hz.1, hz.2⟩

/-- The state space `Z̃ = gfp(Ψ)` of `K(Z, ζ)` (`main.tex:749`). -/
def kCarrier (F : Type u ⥤ Type u) (Alph : Type u)
    (Z : Endofunctor.Coalgebra (powersetLabelledEndofunctor F Alph)) : Set Z.V :=
  OrderHom.gfp (kPsi F Alph Z)

/-- Fixed-point unfolding characterizing membership in `kCarrier F Alph Z`. -/
theorem mem_kCarrier_iff {F : Type u ⥤ Type u} {Alph : Type u}
    {Z : Endofunctor.Coalgebra (powersetLabelledEndofunctor F Alph)} {z : Z.V} :
    z ∈ kCarrier F Alph Z ↔
      InSubobject (kCarrier F Alph Z) (Z.str z).1 ∧ (Z.str z).2.Subsingleton := by
  have hfix : kCarrier F Alph Z = kPsi F Alph Z (kCarrier F Alph Z) :=
    (OrderHom.isFixedPt_gfp (kPsi F Alph Z)).symm
  conv_lhs => rw [hfix]
  rfl

/-- Coalgebra homomorphisms preserve the greatest fixed point carrier `kCarrier`. -/
theorem kCarrier_image_subset {F : Type u ⥤ Type u} {Alph : Type u}
    {Z₁ Z₂ : Endofunctor.Coalgebra (powersetLabelledEndofunctor F Alph)} (h : Z₁ ⟶ Z₂) :
    h.f '' kCarrier F Alph Z₁ ⊆ kCarrier F Alph Z₂ := by
  refine OrderHom.le_gfp (kPsi F Alph Z₂) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' := mem_kCarrier_iff.mp hz
  refine ⟨?_, (powersetLabelledHom_snd h z).symm ▸ hz'.2⟩
  rw [← powersetLabelledHom_fst h z]
  exact inSubobject_map_image h.f hz'.1

/-- Functor `K : Coalg(F(-) × P(Σ + {✓})) ⥤ Coalg(F(-) × (Σ + 2))` (`main.tex:743-760`). -/
@[expose]
noncomputable def functorK (F : Type u ⥤ Type u) [F.PreservesMonomorphisms] (Alph : Type u) :
    Endofunctor.Coalgebra (powersetLabelledEndofunctor F Alph) ⥤
      Endofunctor.Coalgebra (labelledEndofunctor F Alph) where
  obj Z :=
    { V := kCarrier F Alph Z
      str := TypeCat.ofHom fun z ↦
        (liftSubobject (mem_kCarrier_iff.mp z.2).1, setToLabel (mem_kCarrier_iff.mp z.2).2) }
  map {Z₁ Z₂} h :=
    { f := TypeCat.ofHom fun z ↦
        ⟨h.f z.1, kCarrier_image_subset h (Set.mem_image_of_mem h.f z.2)⟩
      h := by
        ext z
        let z₂ : kCarrier F Alph Z₂ :=
          ⟨h.f z.1, kCarrier_image_subset h (Set.mem_image_of_mem h.f z.2)⟩
        apply Prod.ext
        · exact map_restrict_liftSubobject h.f
            (fun w hw ↦ kCarrier_image_subset h (Set.mem_image_of_mem h.f hw))
            (mem_kCarrier_iff.mp z.2).1 (mem_kCarrier_iff.mp z₂.2).1
            (powersetLabelledHom_fst h z.1)
        · apply labelToSet_injective
          change labelToSet (setToLabel (mem_kCarrier_iff.mp z.2).2) =
            labelToSet (setToLabel (mem_kCarrier_iff.mp z₂.2).2)
          rw [labelToSet_setToLabel, labelToSet_setToLabel]
          exact powersetLabelledHom_snd h z.1 }
  map_id _ := by ext z; rfl
  map_comp _ _ := by ext z; rfl

/-- Adjunction `H ⊣ K` (`automata_and_transition_systems`, `main.tex:762-784`). -/
noncomputable def adjunctionHK (F : Type u ⥤ Type u) [F.PreservesMonomorphisms] (Alph : Type u) :
    functorH F Alph ⊣ functorK F Alph :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y Z ↦
        { toFun := fun f ↦
            have hmem : ∀ y : Y.V, f.f y ∈ kCarrier F Alph Z := by
              have hsub : Set.range f.f ⊆ kCarrier F Alph Z := by
                refine OrderHom.le_gfp (kPsi F Alph Z) ?_
                rintro _ ⟨y, rfl⟩
                refine ⟨?_, (powersetLabelledHom_snd f y).symm ▸
                  labelToSet_subsingleton (Y.str y).2⟩
                rw [← powersetLabelledHom_fst f y]
                have hrange := inSubobject_map_image (f.f : Y.V → Z.V)
                  (inSubobject_univ (Y.str y).1)
                have hset : (f.f : Y.V → Z.V) '' Set.univ = Set.range (f.f : Y.V → Z.V) :=
                  Set.image_univ
                exact hset ▸ hrange
              exact fun y ↦ hsub ⟨y, rfl⟩
            { f := TypeCat.ofHom fun y ↦ ⟨f.f y, hmem y⟩
              h := by
                ext y
                let zy : kCarrier F Alph Z := ⟨f.f y, hmem y⟩
                apply Prod.ext
                · apply map_val_injective (kCarrier F Alph Z)
                  change F.map (TypeCat.ofHom (Subtype.val : kCarrier F Alph Z → Z.V))
                      (F.map (TypeCat.ofHom fun y' : Y.V ↦
                        (⟨f.f y', hmem y'⟩ : kCarrier F Alph Z)) (Y.str y).1) =
                    F.map (TypeCat.ofHom (Subtype.val : kCarrier F Alph Z → Z.V))
                      (liftSubobject (mem_kCarrier_iff.mp zy.2).1)
                  rw [map_val_liftSubobject, functor_map_comp_apply]
                  exact powersetLabelledHom_fst f y
                · apply labelToSet_injective
                  change labelToSet (Y.str y).2 =
                    labelToSet (setToLabel (mem_kCarrier_iff.mp zy.2).2)
                  rw [labelToSet_setToLabel]
                  exact powersetLabelledHom_snd f y }
          invFun := fun g ↦
            { f := TypeCat.ofHom fun y ↦ (g.f y).1
              h := by
                ext y
                apply Prod.ext
                · change F.map (TypeCat.ofHom fun y' : Y.V ↦ (g.f y').1) (Y.str y).1 =
                    (Z.str (g.f y).1).1
                  let gfun : Y.V → kCarrier F Alph Z := g.f
                  have hmap : F.map (TypeCat.ofHom fun y' : Y.V ↦ (g.f y').1) (Y.str y).1 =
                      F.map (TypeCat.ofHom (Subtype.val : kCarrier F Alph Z → Z.V))
                        (F.map (TypeCat.ofHom gfun) (Y.str y).1) :=
                    (functor_map_comp_apply (TypeCat.ofHom gfun)
                      (TypeCat.ofHom (Subtype.val : kCarrier F Alph Z → Z.V)) (Y.str y).1).symm
                  have hgf : F.map (TypeCat.ofHom gfun) (Y.str y).1 =
                      liftSubobject (mem_kCarrier_iff.mp (g.f y).2).1 :=
                    labelledHom_fst g y
                  exact hmap.trans ((congrArg
                    (F.map (TypeCat.ofHom (Subtype.val : kCarrier F Alph Z → Z.V))) hgf).trans
                    (map_val_liftSubobject _))
                · change labelToSet (Y.str y).2 = (Z.str (g.f y).1).2
                  rw [labelledHom_snd g y]
                  exact labelToSet_setToLabel (mem_kCarrier_iff.mp (g.f y).2).2 }
          left_inv := fun _ ↦ by ext y; rfl
          right_inv := fun _ ↦ by ext y; rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by ext y; rfl
      homEquiv_naturality_right := fun _ _ ↦ by ext y; rfl }

/-! ### Composite Adjunction, Colimit Preservation, and Agreement with `topValueCoalgebra` -/

/-- The composite adjunction `(H ∘ L) ⊣ (R ∘ K)` (`main.tex:696`, `762-771`). -/
noncomputable def adjunctionCompLH_KR (F : Type u ⥤ Type u) [F.PreservesMonomorphisms]
    (Alph : Type u) [Finite Alph] [Nonempty Alph]
    (κ : nonemptyFinPowersetFunctor.{u} ⟶ F) [∀ X : Type u, Mono (κ.app X)] :
    (functorL F Alph κ ⋙ functorH F Alph) ⊣ (functorK F Alph ⋙ functorR F Alph κ) :=
  (adjunctionLR F Alph κ).comp (adjunctionHK F Alph)

/-- The composite functor `H ∘ L` preserves all colimits (`main.tex:696`). -/
noncomputable instance instPreservesColimitsCompLH (F : Type u ⥤ Type u) [F.PreservesMonomorphisms]
    (Alph : Type u) [Finite Alph] [Nonempty Alph]
    (κ : nonemptyFinPowersetFunctor.{u} ⟶ F) [∀ X : Type u, Mono (κ.app X)] :
    PreservesColimits (functorL F Alph κ ⋙ functorH F Alph) :=
  (adjunctionCompLH_KR F Alph κ).leftAdjoint_preservesColimits

/-- Agreement on objects (`main.tex:696`): when `A_q = κ_{Q × Σ}({q} × Σ)`, the coalgebra
constructed in Theorem `TopValueProblem_to_HFL` is literally `(H ∘ L)(Q, Δ)`. -/
theorem compLH_obj_eq_topValueCoalgebra {F : Type u ⥤ Type u} {B : Type*} [CompleteLattice B]
    (κ : nonemptyFinPowersetFunctor.{u} ⟶ F)
    (A : FBAutomaton F B) [Finite A.Sigma] [Nonempty A.Sigma] :
    (functorL F A.Sigma κ ⋙ functorH F A.Sigma).obj A.coalg =
      topValueCoalgebra A (fun q ↦ κ.app (A.coalg.V × A.Sigma) (sliceSet q)) := by
  cases A with
  | mk Sigma coalg _ _ _ _ =>
    change Endofunctor.Coalgebra.mk (coalg.V ⊕ (coalg.V × Sigma)) _ =
      Endofunctor.Coalgebra.mk (coalg.V ⊕ (coalg.V × Sigma)) _
    congr 1
    ext s
    cases s with
    | inl q =>
      apply Prod.ext
      · rfl
      · change labelToSet (Sum.inr (coalg.str q).2) =
          if (coalg.str q).2 then {none} else ∅
        cases (coalg.str q).2 <;> rfl
    | inr qc => rfl

/-- Unconditional concrete witness instantiating both adjunctions `L ⊣ R` and `H ⊣ K` on the
covariant power set functor `P` with alphabet `Bool` and `κ = powersetKappa`. -/
theorem adjunctions_powerset_witness :
    Nonempty (functorL powersetFunctor.{0} Bool powersetKappa ⊣
      functorR powersetFunctor.{0} Bool powersetKappa) ∧
    Nonempty (functorH powersetFunctor.{0} Bool ⊣ functorK powersetFunctor.{0} Bool) :=
  ⟨⟨adjunctionLR powersetFunctor.{0} Bool powersetKappa⟩,
   ⟨adjunctionHK powersetFunctor.{0} Bool⟩⟩

end Papers.arxiv_2607_19160
