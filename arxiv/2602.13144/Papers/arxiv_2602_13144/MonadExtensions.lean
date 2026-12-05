module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Goncharov, Dirk Hofmann, Pedro Nora,
   Lutz Schröder, Paul Wild, "The Only Distributive Law Over the Powerset Monad Is the One You
   Know", arXiv:2602.13144, https://arxiv.org/abs/2602.13144. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13144.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Lattice.Image

/-!
# Section 4 (Part 1): Extensions from Monad Morphisms and the Powerset Dichotomy

This module formalizes Proposition 4.1, Example 4.2, the three relational extensions of the
powerset functor, and the finite-set dichotomy lemma used to classify all relational extensions of
the powerset functor in `PowersetExtensions.lean` (`arXiv:2602.13144`, Section 4).

## Main results

* `kleisliLawOfMonadHom`, `relExtensionOfMonadHom`, `relExtensionOfMonadHom_mapRel`:
  Proposition 4.1 (`main.tex:1083-1146`), constructing a Kleisli distributive law `T S ⟶ S T`
  from any monad morphism `λ : S ⟶ T`, and the induced relational extension when `S = 𝐏`.
* `terminalMonadHom`, `boxFilterMonadHom`, `boxMonotoneNeighbMonadHom`,
  `diamondMonotoneNeighbMonadHom`: Example 4.2 (`p:22`, `p:100`, `p:101`), including distinctness
  of the `Box` and `Diamond` extensions of `ℳ`.
* `powersetBarrExtension`, `powersetRelImageExtension`, `powersetRestrictedRelImageExtension`,
  `powerset_three_extensions_pairwise_ne`: the three pairwise distinct relational extensions of
  `powersetFunctor` (Proposition 4.3).
* `powersetKleisliApp_dichotomy_fin3`: the `Fin 3` dichotomy for any Kleisli distributive law of
  `powersetFunctor` over `powersetMonad`.
-/

public section

universe u v

open CategoryTheory CategoryTheory.Limits ConcreteCategory
open scoped SetRel

namespace Papers.arxiv_2602_13144

/-! ### Proposition 4.1: Kleisli Laws from Monad Morphisms -/

/-- Proposition 4.1 (`main.tex:1083-1137`): For monads `S` and `T` on any category `C` and any
monad morphism `λ : S ⟶ T`, the natural transformation `e^S T ∘ m^T ∘ T λ` yields a Kleisli
distributive law `T S ⟶ S T`. -/
@[expose]
def kleisliLawOfMonadHom {C : Type u} [Category.{v} C]
    {S T : CategoryTheory.Monad C} (lam : S ⟶ T) :
    KleisliLaw T.toFunctor S where
  toNatTrans :=
    { app X := T.map (lam.app X) ≫ T.μ.app X ≫ S.η.app (T.obj X)
      naturality {X Y} f := by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        have hμ : T.map (T.map f) ≫ T.μ.app Y = T.μ.app X ≫ T.map f := T.μ.naturality f
        have hη : T.map f ≫ S.η.app (T.obj Y) = S.η.app (T.obj X) ≫ S.map (T.map f) :=
          S.η.naturality (T.map f)
        calc
          T.map (S.map f) ≫ T.map (lam.app Y) ≫ T.μ.app Y ≫ S.η.app (T.obj Y)
            = T.map (S.map f ≫ lam.app Y) ≫ T.μ.app Y ≫ S.η.app (T.obj Y) := by
                rw [← Category.assoc, T.map_comp]
          _ = T.map (lam.app X ≫ T.map f) ≫ T.μ.app Y ≫ S.η.app (T.obj Y) := by
                rw [lam.naturality f]
          _ = T.map (lam.app X) ≫ (T.map (T.map f) ≫ T.μ.app Y) ≫ S.η.app (T.obj Y) := by
                simp only [T.map_comp, Category.assoc]
          _ = T.map (lam.app X) ≫ (T.μ.app X ≫ T.map f) ≫ S.η.app (T.obj Y) := by
                rw [hμ]
          _ = T.map (lam.app X) ≫ T.μ.app X ≫ (T.map f ≫ S.η.app (T.obj Y)) := by
                simp only [Category.assoc]
          _ = (T.map (lam.app X) ≫ T.μ.app X ≫ S.η.app (T.obj X)) ≫ S.map (T.map f) := by
                rw [hη]
                simp only [Category.assoc] }
  unit X := by
    rw [← Category.assoc, ← T.map_comp, lam.app_η X, T.right_unit_assoc X]
  mul X := by
    have hμnat : T.map (T.map (lam.app X)) ≫ T.μ.app (T.obj X) =
        T.μ.app (S.obj X) ≫ T.map (lam.app X) := T.μ.naturality (lam.app X)
    have hη1 : T.map (lam.app X) ≫ S.η.app (T.obj (T.obj X)) =
        S.η.app (T.obj (S.obj X)) ≫ S.map (T.map (lam.app X)) :=
      S.η.naturality (T.map (lam.app X))
    have hη2 : T.μ.app X ≫ S.η.app (T.obj X) =
        S.η.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X) :=
      S.η.naturality (T.μ.app X)
    calc
      T.map (S.μ.app X) ≫ T.map (lam.app X) ≫ T.μ.app X ≫ S.η.app (T.obj X)
        = T.map (S.μ.app X ≫ lam.app X) ≫ T.μ.app X ≫ S.η.app (T.obj X) := by
            rw [← Category.assoc, T.map_comp]
      _ = T.map (lam.app (S.obj X) ≫ T.map (lam.app X) ≫ T.μ.app X) ≫
            T.μ.app X ≫ S.η.app (T.obj X) := by
            rw [lam.app_μ X, ← Category.assoc, lam.naturality (lam.app X),
              Category.assoc, Category.assoc]
      _ = T.map (lam.app (S.obj X)) ≫ T.map (T.map (lam.app X)) ≫
            (T.map (T.μ.app X) ≫ T.μ.app X) ≫ S.η.app (T.obj X) := by
            simp only [T.map_comp, Category.assoc]
      _ = T.map (lam.app (S.obj X)) ≫ T.map (T.map (lam.app X)) ≫
            (T.μ.app (T.obj X) ≫ T.μ.app X) ≫ S.η.app (T.obj X) := by
            rw [T.assoc X]
      _ = T.map (lam.app (S.obj X)) ≫ (T.map (T.map (lam.app X)) ≫ T.μ.app (T.obj X)) ≫
            T.μ.app X ≫ S.η.app (T.obj X) := by
            simp only [Category.assoc]
      _ = T.map (lam.app (S.obj X)) ≫ T.μ.app (S.obj X) ≫
            T.map (lam.app X) ≫ T.μ.app X ≫ S.η.app (T.obj X) := by
            rw [hμnat]
            simp only [Category.assoc]
      _ = T.map (lam.app (S.obj X)) ≫ T.μ.app (S.obj X) ≫
            S.η.app (T.obj (S.obj X)) ≫ S.map (T.map (lam.app X)) ≫
              S.map (T.μ.app X) ≫ S.map (S.η.app (T.obj X)) ≫ S.μ.app (T.obj X) := by
            congr 2
            calc
              T.map (lam.app X) ≫ T.μ.app X ≫ S.η.app (T.obj X)
                = T.map (lam.app X) ≫ T.μ.app X ≫ S.η.app (T.obj X) ≫
                    (S.map (S.η.app (T.obj X)) ≫ S.μ.app (T.obj X)) := by
                    rw [S.right_unit (T.obj X), Category.comp_id]
              _ = T.map (lam.app X) ≫ (T.μ.app X ≫ S.η.app (T.obj X)) ≫
                    S.map (S.η.app (T.obj X)) ≫ S.μ.app (T.obj X) := by
                    simp only [Category.assoc]
              _ = (T.map (lam.app X) ≫ S.η.app (T.obj (T.obj X))) ≫ S.map (T.μ.app X) ≫
                    S.map (S.η.app (T.obj X)) ≫ S.μ.app (T.obj X) := by
                    rw [hη2]; simp only [Category.assoc]
              _ = S.η.app (T.obj (S.obj X)) ≫ S.map (T.map (lam.app X)) ≫
                    S.map (T.μ.app X) ≫ S.map (S.η.app (T.obj X)) ≫ S.μ.app (T.obj X) := by
                    rw [hη1]; simp only [Category.assoc]
      _ = (T.map (lam.app (S.obj X)) ≫ T.μ.app (S.obj X) ≫ S.η.app (T.obj (S.obj X))) ≫
            S.map (T.map (lam.app X) ≫ T.μ.app X ≫ S.η.app (T.obj X)) ≫
              S.μ.app (T.obj X) := by
            simp only [S.map_comp, Category.assoc]

/-- Relational extension of `T` induced by a monad morphism `λ : 𝐏 ⟶ T` (`main.tex:1138-1146`). -/
@[expose]
def relExtensionOfMonadHom {T : CategoryTheory.Monad (Type u)}
    (lam : powersetMonad.{u} ⟶ T) : RelExtension T.toFunctor :=
  relExtensionOfKleisliLaw (kleisliLawOfMonadHom lam)

/-- Explicit graph formula for `relExtensionOfMonadHom` (`main.tex:1144`): it sends a relation
`r : X ↛ Y` to the graph of `m_Y ∘ T(λ_Y ∘ r♯)`. -/
theorem relExtensionOfMonadHom_mapRel {T : CategoryTheory.Monad (Type u)}
    (lam : powersetMonad.{u} ⟶ T) {X Y : Type u} (r : SetRel X Y) :
    (relExtensionOfMonadHom lam).mapRel r =
      Function.graph
        (T.map ((↾(relToKleisliFun r) : X ⟶ powersetMonad.obj Y) ≫ lam.app Y) ≫ T.μ.app Y) := by
  ext ⟨a, b⟩
  let fr : X ⟶ powersetMonad.obj Y := ↾(relToKleisliFun r)
  change b ∈ ({T.μ.app Y (T.map (lam.app Y) (T.map fr a))} : Set (T.obj Y)) ↔
    (T.map (fr ≫ lam.app Y) ≫ T.μ.app Y) a = b
  rw [T.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    Set.mem_singleton_iff, eq_comm]

/-! ### Example 4.2 (`p:22`, `p:100`, `p:101`) -/

/-- Example 4.2(1): The unique monad morphism `𝐏 ⟶ 𝟏` into the terminal monad. -/
@[expose]
def terminalMonadHom : powersetMonad.{u} ⟶ terminalMonad.{u} where
  app _ := ↾fun _ ↦ PUnit.unit

/-- Example 4.2(1): The terminal monad morphism induces the Barr extension of the constant
functor `1`. -/
theorem relExtensionOfMonadHom_terminal_eq_barr :
    relExtensionOfMonadHom terminalMonadHom.{u} =
      barrExtension (constFunctor PUnit.{u + 1}) (by
        rw [preservesWeakPullbacks_iff]
        intro _ _ _ _ _ _ _ _
        exact ⟨PUnit.unit, rfl, rfl⟩) := by
  ext X Y r ⟨a, b⟩
  cases a; cases b
  exact ⟨fun _ ↦ ⟨PUnit.unit, rfl, rfl⟩, fun _ ↦ rfl⟩

/-- Example 4.2(3) (`p:100`): The monad morphism `□ : 𝐏 ⟶ 𝐅` sending `U ⊆ X` to the principal
filter `{A ⊆ X | U ⊆ A}`. -/
@[expose]
def boxFilterMonadHom : powersetMonad.{u} ⟶ filterMonad.{u} where
  app X := ↾fun U : Set X ↦ Filter.principal U
  naturality _ _ f := typeHom_ext fun (U : Set _) ↦ by
    change Filter.principal (f '' U) = Filter.map f (Filter.principal U)
    exact Filter.map_principal.symm
  app_η _ := typeHom_ext fun x ↦ by
    change Filter.principal ({x} : Set _) = pure x
    exact Filter.principal_singleton x
  app_μ X := typeHom_ext fun (S : Set (Set X)) ↦ Filter.ext fun A ↦ by
    change ⋃₀ S ⊆ A ↔
      A ∈ Filter.join (Filter.principal ((fun U : Set X ↦ Filter.principal U) '' S))
    simp only [Filter.mem_join, Filter.mem_principal, Set.sUnion_subset_iff]
    constructor
    · rintro h _ ⟨U, hU, rfl⟩
      exact h U hU
    · intro h U hU
      exact h ⟨U, hU, rfl⟩

/-- The `Box` relational extension of the filter functor `ℱ` (Example 4.2(3)). -/
@[expose]
def filterBoxExtension : RelExtension filterFunctor.{u} :=
  relExtensionOfMonadHom boxFilterMonadHom.{u}

/-- Example 4.2(3) (`p:100`): Explicit action of `filterBoxExtension`, mapping `𝒜 ∈ ℱ X` to
`↑{r[A] | A ∈ 𝒜}`. -/
theorem filterBoxExtension_mapRel {X Y : Type u} (r : SetRel X Y)
    (𝒜 : Filter X) (ℬ : Filter Y) :
    𝒜 ~[filterBoxExtension.mapRel r] ℬ ↔
      ∀ B : Set Y, B ∈ ℬ ↔ ∃ A ∈ 𝒜, r.image A ⊆ B := by
  let a : filterMonad.obj X := 𝒜
  let b : filterMonad.obj Y := ℬ
  change (a, b) ∈ (relExtensionOfMonadHom boxFilterMonadHom).mapRel r ↔ _
  rw [relExtensionOfMonadHom_mapRel, Function.mem_graph]
  let Fb : Filter Y :=
    (filterMonad.map ((↾(relToKleisliFun r) : X ⟶ powersetMonad.obj Y) ≫
      boxFilterMonadHom.app Y) ≫ filterMonad.μ.app Y) a
  have hchar : ∀ B : Set Y, B ∈ Fb ↔ ∃ A ∈ 𝒜, r.image A ⊆ B := by
    intro B
    change B ∈ Filter.join (Filter.map (fun x : X ↦ Filter.principal (relToKleisliFun r x)) 𝒜) ↔ _
    simp only [Filter.mem_join, Filter.mem_map]
    have hcore : {x : X | relToKleisliFun r x ⊆ B} = r.core B := by
      ext x
      simp [SetRel.mem_core, Set.subset_def]
    change {x : X | relToKleisliFun r x ⊆ B} ∈ 𝒜 ↔ _
    rw [hcore]
    constructor
    · intro h
      exact ⟨r.core B, h, SetRel.image_subset_iff.mpr Set.Subset.rfl⟩
    · rintro ⟨A, hA, hsub⟩
      exact Filter.mem_of_superset hA (SetRel.image_subset_iff.mp hsub)
  change Fb = ℬ ↔ _
  constructor
  · rintro rfl B
    exact hchar B
  · intro h
    apply Filter.ext
    intro B
    exact (hchar B).trans (h B).symm

/-- Example 4.2(4) (`p:101`): The monad morphism `□ : 𝐏 ⟶ 𝐌` into the monotone neighbourhood
monad, sending `U ⊆ X` to `{A ⊆ X | U ⊆ A}`. -/
@[expose]
def boxMonotoneNeighbMonadHom : powersetMonad.{u} ⟶ monotoneNeighbMonad.{u} where
  app X := ↾fun U : Set X ↦ ⟨{A : Set X | U ⊆ A}, fun _ _ hAB hUA ↦ hUA.trans hAB⟩
  naturality _ _ f := typeHom_ext fun (U : Set _) ↦ MonotoneNeighb.ext <| Set.ext fun B ↦ by
    change f '' U ⊆ B ↔ U ⊆ f ⁻¹' B
    exact Set.image_subset_iff
  app_η _ := typeHom_ext fun x ↦ MonotoneNeighb.ext <| Set.ext fun A ↦ by
    change ({x} : Set _) ⊆ A ↔ x ∈ A
    exact Set.singleton_subset_iff
  app_μ X := typeHom_ext fun (S : Set (Set X)) ↦ MonotoneNeighb.ext <| Set.ext fun A ↦ by
    change ⋃₀ S ⊆ A ↔
      ((fun U : Set X ↦ (⟨{B : Set X | U ⊆ B}, fun _ _ hAB hUB ↦ hUB.trans hAB⟩ :
        MonotoneNeighb X)) '' S) ⊆ {V : MonotoneNeighb X | A ∈ V.sets}
    simp only [Set.sUnion_subset_iff, Set.image_subset_iff]
    rfl

/-- The `Box` relational extension of `ℳ` (Example 4.2(4)). -/
@[expose]
def monotoneNeighbBoxExtension : RelExtension monotoneNeighbFunctor.{u} :=
  relExtensionOfMonadHom boxMonotoneNeighbMonadHom.{u}

/-- Explicit formula for `monotoneNeighbBoxExtension` (Example 4.2(4)): maps `𝒜 ∈ ℳ X` to
`↑{r[A] | A ∈ 𝒜}`. -/
theorem monotoneNeighbBoxExtension_mapRel {X Y : Type u} (r : SetRel X Y)
    (𝒜 : MonotoneNeighb X) (ℬ : MonotoneNeighb Y) :
    𝒜 ~[monotoneNeighbBoxExtension.mapRel r] ℬ ↔
      ∀ B : Set Y, B ∈ ℬ.sets ↔ ∃ A ∈ 𝒜.sets, r.image A ⊆ B := by
  let a : monotoneNeighbMonad.obj X := 𝒜
  let b : monotoneNeighbMonad.obj Y := ℬ
  change (a, b) ∈ (relExtensionOfMonadHom boxMonotoneNeighbMonadHom).mapRel r ↔ _
  rw [relExtensionOfMonadHom_mapRel, Function.mem_graph]
  have hchar : ∀ B : Set Y,
      B ∈ ((monotoneNeighbMonad.map ((↾(relToKleisliFun r) : X ⟶ powersetMonad.obj Y) ≫
        boxMonotoneNeighbMonadHom.app Y) ≫ monotoneNeighbMonad.μ.app Y) a).sets ↔
        ∃ A ∈ 𝒜.sets, r.image A ⊆ B := by
    intro B
    change {x : X | relToKleisliFun r x ⊆ B} ∈ 𝒜.sets ↔ _
    have hcore : {x : X | relToKleisliFun r x ⊆ B} = r.core B := by
      ext x
      simp [SetRel.mem_core, Set.subset_def]
    rw [hcore]
    constructor
    · intro h
      exact ⟨r.core B, h, SetRel.image_subset_iff.mpr Set.Subset.rfl⟩
    · rintro ⟨A, hA, hsub⟩
      exact 𝒜.upper (SetRel.image_subset_iff.mp hsub) hA
  constructor
  · rintro rfl B
    exact hchar B
  · intro h
    apply MonotoneNeighb.ext
    apply Set.ext
    intro B
    exact (hchar B).trans (h B).symm

/-- Example 4.2(4) (`p:101`): The monad morphism `◇ : 𝐏 ⟶ 𝐌` into the monotone neighbourhood
monad, sending `U ⊆ X` to `{A ⊆ X | (U ∩ A).Nonempty}`. -/
@[expose]
def diamondMonotoneNeighbMonadHom : powersetMonad.{u} ⟶ monotoneNeighbMonad.{u} where
  app X := ↾fun U : Set X ↦
    ⟨{A : Set X | (U ∩ A).Nonempty},
      fun _ _ hAB ⟨x, hxU, hxA⟩ ↦ ⟨x, hxU, hAB hxA⟩⟩
  naturality _ _ f := typeHom_ext fun (U : Set _) ↦ MonotoneNeighb.ext <| Set.ext fun B ↦ by
    change ((f '' U) ∩ B).Nonempty ↔ (U ∩ f ⁻¹' B).Nonempty
    constructor
    · rintro ⟨_, ⟨x, hxU, rfl⟩, hfxB⟩; exact ⟨x, hxU, hfxB⟩
    · rintro ⟨x, hxU, hfxB⟩; exact ⟨f x, ⟨x, hxU, rfl⟩, hfxB⟩
  app_η _ := typeHom_ext fun x ↦ MonotoneNeighb.ext <| Set.ext fun A ↦ by
    change (({x} : Set _) ∩ A).Nonempty ↔ x ∈ A
    simp
  app_μ X := typeHom_ext fun (S : Set (Set X)) ↦ MonotoneNeighb.ext <| Set.ext fun A ↦ by
    change ((⋃₀ S) ∩ A).Nonempty ↔
      (((fun U : Set X ↦ (⟨{B : Set X | (U ∩ B).Nonempty},
        fun _ _ hAB ⟨x, hxU, hxA⟩ ↦ ⟨x, hxU, hAB hxA⟩⟩ : MonotoneNeighb X)) '' S) ∩
        {V : MonotoneNeighb X | A ∈ V.sets}).Nonempty
    constructor
    · rintro ⟨x, ⟨U, hUS, hxU⟩, hxA⟩
      exact ⟨_, ⟨U, hUS, rfl⟩, x, hxU, hxA⟩
    · rintro ⟨_, ⟨U, hUS, rfl⟩, x, hxU, hxA⟩
      exact ⟨x, ⟨U, hUS, hxU⟩, hxA⟩

/-- The `Diamond` relational extension of `ℳ` (Example 4.2(4)). -/
@[expose]
def monotoneNeighbDiamondExtension : RelExtension monotoneNeighbFunctor.{u} :=
  relExtensionOfMonadHom diamondMonotoneNeighbMonadHom.{u}

/-- Explicit formula for `monotoneNeighbDiamondExtension` (Example 4.2(4)): maps `𝒜 ∈ ℳ X` to
`{B | r°[B] ∈ 𝒜}`. -/
theorem monotoneNeighbDiamondExtension_mapRel {X Y : Type u} (r : SetRel X Y)
    (𝒜 : MonotoneNeighb X) (ℬ : MonotoneNeighb Y) :
    𝒜 ~[monotoneNeighbDiamondExtension.mapRel r] ℬ ↔
      ∀ B : Set Y, B ∈ ℬ.sets ↔ r.preimage B ∈ 𝒜.sets := by
  let a : monotoneNeighbMonad.obj X := 𝒜
  let b : monotoneNeighbMonad.obj Y := ℬ
  change (a, b) ∈ (relExtensionOfMonadHom diamondMonotoneNeighbMonadHom).mapRel r ↔ _
  rw [relExtensionOfMonadHom_mapRel, Function.mem_graph]
  have hchar : ∀ B : Set Y,
      B ∈ ((monotoneNeighbMonad.map ((↾(relToKleisliFun r) : X ⟶ powersetMonad.obj Y) ≫
        diamondMonotoneNeighbMonadHom.app Y) ≫ monotoneNeighbMonad.μ.app Y) a).sets ↔
        r.preimage B ∈ 𝒜.sets := by
    intro B
    change {x : X | (relToKleisliFun r x ∩ B).Nonempty} ∈ 𝒜.sets ↔ _
    have hpre : {x : X | (relToKleisliFun r x ∩ B).Nonempty} = r.preimage B := by
      ext x
      simp [SetRel.mem_preimage, Set.Nonempty]
      tauto
    rw [hpre]
  constructor
  · rintro rfl B
    exact hchar B
  · intro h
    apply MonotoneNeighb.ext
    apply Set.ext
    intro B
    exact (hchar B).trans (h B).symm

/-- The `Box` and `Diamond` extensions of `ℳ` are distinct (Example 4.2(4)). -/
theorem monotoneNeighbBoxExtension_ne_diamond :
    monotoneNeighbBoxExtension.{u} ≠ monotoneNeighbDiamondExtension.{u} := by
  intro hEq
  let r : SetRel PUnit.{u + 1} (ULift.{u} Bool) := Set.univ
  let 𝒜 : MonotoneNeighb PUnit.{u + 1} :=
    ⟨{Set.univ}, fun _ _ hsub h ↦ Set.eq_univ_of_subset hsub h⟩
  let ℬ : MonotoneNeighb (ULift.{u} Bool) :=
    ⟨{Set.univ}, fun _ _ hsub h ↦ Set.eq_univ_of_subset hsub h⟩
  have hbox : 𝒜 ~[monotoneNeighbBoxExtension.mapRel r] ℬ := by
    rw [monotoneNeighbBoxExtension_mapRel]
    intro B
    constructor
    · intro hB
      have hBuniv : B = Set.univ := hB
      exact ⟨Set.univ, rfl, hBuniv ▸ Set.subset_univ _⟩
    · rintro ⟨A, hA, hsub⟩
      have hAuniv : A = Set.univ := hA
      subst hAuniv
      have himg : r.image Set.univ = Set.univ := SetRel.image_univ_left ⟨PUnit.unit, trivial⟩
      rw [himg] at hsub
      exact Set.eq_univ_of_subset hsub rfl
  rw [hEq, monotoneNeighbDiamondExtension_mapRel] at hbox
  have hmem := (hbox {⟨false⟩}).mpr (by
    have hpre : r.preimage {⟨false⟩} = Set.univ := by
      ext u; cases u; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨false⟩, rfl, trivial⟩⟩
    rw [hpre]
    rfl)
  have hne : ({⟨false⟩} : Set (ULift.{u} Bool)) ≠ Set.univ := by
    intro h
    have : (⟨true⟩ : ULift.{u} Bool) ∈ ({⟨false⟩} : Set (ULift.{u} Bool)) := h.symm ▸ trivial
    simp at this
  exact hne hmem

/-! ### The Three Extensions of the Powerset Functor (Proposition 4.3) -/

/-- The Barr (Egli–Milner) extension of the powerset functor (Proposition 4.3(1)):
`A ~[F̃ r] B ↔ B ⊆ r[A] ∧ A ⊆ r°[B]`. -/
@[expose]
def powersetBarrExtension : RelExtension powersetFunctor.{u} where
  mapRel {X Y} r := {p : Set X × Set Y | p.2 ⊆ r.image p.1 ∧ p.1 ⊆ r.preimage p.2}
  mapRel_comp {X Y Z} r s := by
    ext ⟨(A : Set X), (C : Set Z)⟩
    change (C ⊆ (r ○ s).image A ∧ A ⊆ (r ○ s).preimage C) ↔
      ∃ B : Set Y, (B ⊆ r.image A ∧ A ⊆ r.preimage B) ∧ (C ⊆ s.image B ∧ B ⊆ s.preimage C)
    constructor
    · rintro ⟨hC, hA⟩
      refine ⟨r.image A ∩ s.preimage C, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact Set.inter_subset_left
      · intro x hxA
        obtain ⟨z, hzC, y, hxy, hyz⟩ := hA hxA
        exact ⟨y, ⟨⟨x, hxA, hxy⟩, ⟨z, hzC, hyz⟩⟩, hxy⟩
      · intro z hzC
        obtain ⟨x, hxA, y, hxy, hyz⟩ := hC hzC
        exact ⟨y, ⟨⟨x, hxA, hxy⟩, ⟨z, hzC, hyz⟩⟩, hyz⟩
      · exact Set.inter_subset_right
    · rintro ⟨B, ⟨hB1, hA1⟩, ⟨hC2, hB2⟩⟩
      constructor
      · rw [SetRel.image_comp]
        exact hC2.trans (SetRel.image_subset_image hB1)
      · rw [SetRel.preimage_comp]
        exact hA1.trans (SetRel.preimage_subset_preimage hB2)
  mapRel_graph {X Y} f := by
    ext ⟨(A : Set X), (B : Set Y)⟩
    change (B ⊆ (Function.graph f).image A ∧ A ⊆ (Function.graph f).preimage B) ↔ f '' A = B
    constructor
    · rintro ⟨hB, hA⟩
      apply Set.Subset.antisymm
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨y', hy'B, hEq⟩ := hA hx
        rwa [← hEq] at hy'B
      · intro y hyB
        obtain ⟨x, hxA, hEq⟩ := hB hyB
        exact ⟨x, hxA, hEq⟩
    · rintro rfl
      refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, hx, rfl⟩
      · exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩

/-- `powersetBarrExtension` coincides pointwise with `barrRel powersetFunctor` (Example 2.6(2)). -/
theorem powersetBarrExtension_eq_barrRel {X Y : Type u} (r : SetRel X Y) :
    powersetBarrExtension.mapRel r = barrRel powersetFunctor.{u} r := by
  ext ⟨A, B⟩
  rw [mem_barrRel]
  let A' : Set X := A
  let B' : Set Y := B
  change (B' ⊆ r.image A' ∧ A' ⊆ r.preimage B') ↔
    ∃ W : Set r, (fun p : r ↦ p.1.1) '' W = A' ∧ (fun p : r ↦ p.1.2) '' W = B'
  constructor
  · rintro ⟨hB, hA⟩
    refine ⟨{p : r | p.1.1 ∈ A' ∧ p.1.2 ∈ B'}, Set.ext fun x ↦ ?_, Set.ext fun y ↦ ?_⟩
    · simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, ⟨hx, _⟩, rfl⟩; exact hx
      · intro hxA
        obtain ⟨y, hyB, hxy⟩ := hA hxA
        exact ⟨⟨(x, y), hxy⟩, ⟨hxA, hyB⟩, rfl⟩
    · simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, ⟨_, hy⟩, rfl⟩; exact hy
      · intro hyB
        obtain ⟨x, hxA, hxy⟩ := hB hyB
        exact ⟨⟨(x, y), hxy⟩, ⟨hxA, hyB⟩, rfl⟩
  · rintro ⟨W, rfl, rfl⟩
    constructor
    · rintro y ⟨p, hpW, rfl⟩
      exact ⟨p.1.1, ⟨p, hpW, rfl⟩, p.2⟩
    · rintro x ⟨p, hpW, rfl⟩
      exact ⟨p.1.2, ⟨p, hpW, rfl⟩, p.2⟩

/-- The relational image extension of the powerset functor (Example 4.2(2) and Proposition 4.3(2)):
`A ~[F̃ r] B ↔ B = r[A]`. -/
@[expose]
def powersetRelImageExtension : RelExtension powersetFunctor.{u} :=
  relExtensionOfMonadHom (𝟙 powersetMonad.{u})

/-- Explicit characterization of `powersetRelImageExtension`: `A ~[F̃ r] B ↔ B = r[A]`. -/
theorem powersetRelImageExtension_mapRel {X Y : Type u} (r : SetRel X Y) (A : Set X) (B : Set Y) :
    A ~[powersetRelImageExtension.mapRel r] B ↔ B = r.image A := by
  let a : powersetMonad.obj X := A
  let b : powersetMonad.obj Y := B
  let idP : powersetMonad.{u} ⟶ powersetMonad.{u} := 𝟙 powersetMonad.{u}
  change (a, b) ∈ (relExtensionOfMonadHom idP).mapRel r ↔ _
  rw [relExtensionOfMonadHom_mapRel, Function.mem_graph, eq_comm]
  let imgA : Set Y :=
    (powersetMonad.map ((↾(relToKleisliFun r) : X ⟶ powersetMonad.obj Y) ≫
      idP.app Y) ≫ powersetMonad.μ.app Y) a
  have himg : imgA = r.image A := by
    apply Set.ext
    intro y
    change y ∈ ⋃₀ (relToKleisliFun r '' A) ↔ y ∈ r.image A
    simp [SetRel.mem_image]
  change B = imgA ↔ B = r.image A
  rw [himg]

/-- The restricted relational image extension of the powerset functor (Proposition 4.3(3)):
`A ~[F̃ r] B ↔ (B = r[A] ∧ B.Nonempty) ∨ (A = ∅ ∧ B = ∅)`. -/
@[expose]
def powersetRestrictedRelImageExtension : RelExtension powersetFunctor.{u} where
  mapRel {X Y} r :=
    {p : Set X × Set Y | (p.2 = r.image p.1 ∧ p.2.Nonempty) ∨ (p.1 = ∅ ∧ p.2 = ∅)}
  mapRel_comp {X Y Z} r s := by
    ext ⟨(A : Set X), (C : Set Z)⟩
    change ((C = (r ○ s).image A ∧ C.Nonempty) ∨ (A = ∅ ∧ C = ∅)) ↔
      ∃ B : Set Y,
        ((B = r.image A ∧ B.Nonempty) ∨ (A = ∅ ∧ B = ∅)) ∧
        ((C = s.image B ∧ C.Nonempty) ∨ (B = ∅ ∧ C = ∅))
    constructor
    · rintro (⟨rfl, hne⟩ | ⟨rfl, rfl⟩)
      · refine ⟨r.image A, Or.inl ⟨rfl, ?_⟩, Or.inl ⟨SetRel.image_comp r s A, hne⟩⟩
        rw [SetRel.image_comp] at hne
        obtain ⟨z, y, hy, _⟩ := hne
        exact ⟨y, hy⟩
      · exact ⟨∅, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨B, (⟨rfl, hBne⟩ | ⟨rfl, rfl⟩), (⟨rfl, hCne⟩ | ⟨hB0, rfl⟩)⟩
      · exact Or.inl ⟨(SetRel.image_comp r s A).symm, hCne⟩
      · exact absurd hB0 hBne.ne_empty
      · rw [SetRel.image_empty_right] at hCne
        exact absurd rfl hCne.ne_empty
      · exact Or.inr ⟨rfl, rfl⟩
  mapRel_graph {X Y} f := by
    ext ⟨(A : Set X), (B : Set Y)⟩
    change ((B = (Function.graph f).image A ∧ B.Nonempty) ∨ (A = ∅ ∧ B = ∅)) ↔ f '' A = B
    have himg : (Function.graph f).image A = f '' A := by
      ext y; simp [SetRel.mem_image]
    rw [himg]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, rfl⟩)
      · rfl
      · simp
    · rintro rfl
      by_cases hA : A.Nonempty
      · exact Or.inl ⟨rfl, hA.image f⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hA
        subst hA
        exact Or.inr ⟨rfl, Set.image_empty f⟩

/-- The three extensions of `powersetFunctor` are pairwise distinct. -/
theorem powerset_three_extensions_pairwise_ne :
    powersetBarrExtension.{u} ≠ powersetRelImageExtension.{u} ∧
    powersetBarrExtension.{u} ≠ powersetRestrictedRelImageExtension.{u} ∧
    powersetRelImageExtension.{u} ≠ powersetRestrictedRelImageExtension.{u} := by
  have h12 : powersetBarrExtension.{u} ≠ powersetRelImageExtension.{u} := by
    intro h
    let r : SetRel (ULift.{u} (Fin 2)) (ULift.{u} (Fin 3)) :=
      {(⟨0⟩, ⟨0⟩), (⟨0⟩, ⟨1⟩), (⟨1⟩, ⟨2⟩)}
    let A : Set (ULift.{u} (Fin 2)) := {⟨0⟩, ⟨1⟩}
    let B : Set (ULift.{u} (Fin 3)) := {⟨0⟩, ⟨2⟩}
    have hmem : A ~[powersetBarrExtension.mapRel r] B := by
      refine ⟨?_, ?_⟩
      · rintro y (rfl | rfl)
        · exact ⟨⟨0⟩, Or.inl rfl, Or.inl rfl⟩
        · exact ⟨⟨1⟩, Or.inr rfl, Or.inr (Or.inr rfl)⟩
      · rintro x (rfl | rfl)
        · exact ⟨⟨0⟩, Or.inl rfl, Or.inl rfl⟩
        · exact ⟨⟨2⟩, Or.inr rfl, Or.inr (Or.inr rfl)⟩
    rw [h, powersetRelImageExtension_mapRel] at hmem
    have h1 : (⟨1⟩ : ULift.{u} (Fin 3)) ∈ r.image A := ⟨⟨0⟩, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    rw [← hmem] at h1
    rcases h1 with h1 | h1 <;> simp at h1
  have h13 : powersetBarrExtension.{u} ≠ powersetRestrictedRelImageExtension.{u} := by
    intro h
    let r : SetRel (ULift.{u} (Fin 2)) (ULift.{u} (Fin 3)) :=
      {(⟨0⟩, ⟨0⟩), (⟨0⟩, ⟨1⟩), (⟨1⟩, ⟨2⟩)}
    let A : Set (ULift.{u} (Fin 2)) := {⟨0⟩, ⟨1⟩}
    let B : Set (ULift.{u} (Fin 3)) := {⟨0⟩, ⟨2⟩}
    have hmem : A ~[powersetBarrExtension.mapRel r] B := by
      refine ⟨?_, ?_⟩
      · rintro y (rfl | rfl)
        · exact ⟨⟨0⟩, Or.inl rfl, Or.inl rfl⟩
        · exact ⟨⟨1⟩, Or.inr rfl, Or.inr (Or.inr rfl)⟩
      · rintro x (rfl | rfl)
        · exact ⟨⟨0⟩, Or.inl rfl, Or.inl rfl⟩
        · exact ⟨⟨2⟩, Or.inr rfl, Or.inr (Or.inr rfl)⟩
    rw [h] at hmem
    rcases hmem with ⟨hB, _⟩ | ⟨hA, _⟩
    · dsimp only at hB
      have h1 : (⟨1⟩ : ULift.{u} (Fin 3)) ∈ r.image A := ⟨⟨0⟩, Or.inl rfl, Or.inr (Or.inl rfl)⟩
      rw [← hB] at h1
      rcases h1 with h1 | h1 <;> simp at h1
    · dsimp only at hA
      have : (⟨0⟩ : ULift.{u} (Fin 2)) ∈ A := Or.inl rfl
      rw [hA] at this
      exact this
  have h23 : powersetRelImageExtension.{u} ≠ powersetRestrictedRelImageExtension.{u} := by
    intro h
    let r : SetRel PUnit.{u + 1} PUnit.{u + 1} := ∅
    let A : Set PUnit.{u + 1} := Set.univ
    let B : Set PUnit.{u + 1} := ∅
    have hmem : A ~[powersetRelImageExtension.mapRel r] B := by
      rw [powersetRelImageExtension_mapRel]
      simp [r, B]
    rw [h] at hmem
    rcases hmem with ⟨_, hne⟩ | ⟨hA, _⟩
    · dsimp only at hne
      exact hne.ne_empty rfl
    · dsimp only at hA
      have : PUnit.unit ∈ A := trivial
      rw [hA] at this
      exact this
  exact ⟨h12, h13, h23⟩

/-! ### Helper API and `Fin 3` Dichotomy for Kleisli Laws `𝒫 𝒫 ⟶ 𝒫 𝒫` -/

/-- Universe-lifted finite type `Fin n` used in the classification proof of Proposition 4.3. -/
abbrev FinU (n : ℕ) : Type u := ULift.{u} (Fin n)

/-- Underlying set-theoretic map `Set (Set X) → Set (Set X)` of a Kleisli distributive law
`δ : 𝒫 𝒫 ⟶ 𝒫 𝒫`. -/
@[expose]
def powersetKleisliApp (δ : KleisliLaw powersetFunctor.{u} powersetMonad.{u}) (X : Type u)
    (S : Set (Set X)) : Set (Set X) :=
  δ.toNatTrans.app X S

/-- Naturality of `powersetKleisliApp`. -/
lemma powersetKleisliApp_nat (δ : KleisliLaw powersetFunctor.{u} powersetMonad.{u})
    {X Y : Type u} (f : X → Y) (S : Set (Set X)) :
    powersetKleisliApp δ Y ((f '' ·) '' S) = (f '' ·) '' (powersetKleisliApp δ X S) :=
  congr_hom (δ.toNatTrans.naturality (↾f)) S

/-- Unit law of `powersetKleisliApp`. -/
lemma powersetKleisliApp_unit (δ : KleisliLaw powersetFunctor.{u} powersetMonad.{u})
    {X : Type u} (A : Set X) :
    powersetKleisliApp δ X ((fun x ↦ ({x} : Set X)) '' A) = {A} :=
  congr_hom (δ.unit X) A

/-- Multiplication law of `powersetKleisliApp`. -/
lemma powersetKleisliApp_mul (δ : KleisliLaw powersetFunctor.{u} powersetMonad.{u})
    {X : Type u} (W : Set (Set (Set X))) :
    powersetKleisliApp δ X (Set.sUnion '' W) =
      ⋃₀ (powersetKleisliApp δ X '' (powersetKleisliApp δ (Set X) W)) :=
  congr_hom (δ.mul X) W

/-- Every Kleisli distributive law `𝒫 𝒫 ⟶ 𝒫 𝒫` maps `∅` to `{∅}`. -/
lemma powersetKleisliApp_empty (δ : KleisliLaw powersetFunctor.{u} powersetMonad.{u})
    (X : Type u) :
    powersetKleisliApp δ X ∅ = {∅} := by
  have h := powersetKleisliApp_unit δ (∅ : Set X)
  simpa using h

/-- Every `Y ∈ δ S` meets every `U ∈ S` when `S` is a nonempty mutually disjoint family of
nonempty sets (`main.tex:1250-1263`). -/
lemma powersetKleisliApp_mem_inter_nonempty_disjoint
    (δ : KleisliLaw powersetFunctor.{u} powersetMonad.{u})
    {X : Type u} {S : Set (Set X)}
    (hUne : ∀ U ∈ S, U.Nonempty) (hdisj : S.PairwiseDisjoint id)
    {Y : Set X} (hY : Y ∈ powersetKleisliApp δ X S)
    {U : Set X} (hU : U ∈ S) : (Y ∩ U).Nonempty := by
  classical
  let f : X → FinU.{u} 2 := fun x ↦ if x ∈ U then ⟨1⟩ else ⟨0⟩
  have hnat := powersetKleisliApp_nat δ f S
  have hUimg : f '' U = {⟨1⟩} := by
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨x, hx, rfl⟩; simp [hx]
    · rintro rfl
      obtain ⟨x, hx⟩ := hUne U hU
      exact ⟨x, hx, by simp [hx]⟩
  have hVimg : ∀ V ∈ S, V ≠ U → f '' V = {⟨0⟩} := by
    intro V hV hVU
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨x, hxV, rfl⟩
      have hxU : x ∉ U := Set.disjoint_left.mp (hdisj hV hU hVU) hxV
      simp [hxU]
    · rintro rfl
      obtain ⟨x, hxV⟩ := hUne V hV
      have hxU : x ∉ U := Set.disjoint_left.mp (hdisj hV hU hVU) hxV
      exact ⟨x, hxV, by simp [hxU]⟩
  by_cases hother : ∃ V ∈ S, V ≠ U
  · have himgS : (f '' ·) '' S = {{⟨0⟩}, {⟨1⟩}} := by
      ext T
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨V, hV, rfl⟩
        by_cases hVU : V = U
        · exact Or.inr (hVU ▸ hUimg)
        · exact Or.inl (hVimg V hV hVU)
      · rintro (rfl | rfl)
        · obtain ⟨V, hV, hVU⟩ := hother
          exact ⟨V, hV, hVimg V hV hVU⟩
        · exact ⟨U, hU, hUimg⟩
    have hunit : powersetKleisliApp δ (FinU.{u} 2) {{⟨0⟩}, {⟨1⟩}} = {{⟨0⟩, ⟨1⟩}} := by
      have h := powersetKleisliApp_unit δ ({⟨0⟩, ⟨1⟩} : Set (FinU.{u} 2))
      simpa [Set.image_pair] using h
    have hfY : f '' Y ∈ powersetKleisliApp δ (FinU.{u} 2) ((f '' ·) '' S) := by
      rw [hnat]
      exact ⟨Y, hY, rfl⟩
    rw [himgS, hunit, Set.mem_singleton_iff] at hfY
    have h1 : (⟨1⟩ : FinU.{u} 2) ∈ f '' Y := hfY.symm ▸ Or.inr rfl
    obtain ⟨x, hxY, hfx⟩ := h1
    by_cases hxU : x ∈ U
    · exact ⟨x, hxY, hxU⟩
    · simp [f, hxU] at hfx
  · push Not at hother
    have himgS : (f '' ·) '' S = {{⟨1⟩}} := by
      ext T
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨V, hV, rfl⟩
        rw [hother V hV]
        exact hUimg
      · rintro rfl
        exact ⟨U, hU, hUimg⟩
    have hunit : powersetKleisliApp δ (FinU.{u} 2) {{⟨1⟩}} = {{⟨1⟩}} := by
      have h := powersetKleisliApp_unit δ ({⟨1⟩} : Set (FinU.{u} 2))
      simpa using h
    have hfY : f '' Y ∈ powersetKleisliApp δ (FinU.{u} 2) ((f '' ·) '' S) := by
      rw [hnat]
      exact ⟨Y, hY, rfl⟩
    rw [himgS, hunit, Set.mem_singleton_iff] at hfY
    have h1 : (⟨1⟩ : FinU.{u} 2) ∈ f '' Y := hfY.symm ▸ rfl
    obtain ⟨x, hxY, hfx⟩ := h1
    by_cases hxU : x ∈ U
    · exact ⟨x, hxY, hxU⟩
    · simp [f, hxU] at hfx

/-- Every `Y ∈ δ S` is contained in `⋃₀ S` when `S` is a nonempty family of nonempty sets. -/
lemma powersetKleisliApp_subset_sUnion
    (δ : KleisliLaw powersetFunctor.{u} powersetMonad.{u})
    {X : Type u} {S : Set (Set X)} (hSne : S.Nonempty) (hUne : ∀ U ∈ S, U.Nonempty)
    {Y : Set X} (hY : Y ∈ powersetKleisliApp δ X S) :
    Y ⊆ ⋃₀ S := by
  classical
  intro x hxY
  by_contra hxnot
  let f : X → FinU.{u} 2 := fun z ↦ if z ∈ ⋃₀ S then ⟨0⟩ else ⟨1⟩
  have himgS : (f '' ·) '' S = {{⟨0⟩}} := by
    ext T
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨U, hU, rfl⟩
      ext w
      simp only [Set.mem_image, Set.mem_singleton_iff, f]
      constructor
      · rintro ⟨z, hzU, rfl⟩
        have hz : z ∈ ⋃₀ S := ⟨U, hU, hzU⟩
        simp [hz]
      · rintro rfl
        obtain ⟨z, hzU⟩ := hUne U hU
        have hz : z ∈ ⋃₀ S := ⟨U, hU, hzU⟩
        exact ⟨z, hzU, by simp [hz]⟩
    · rintro rfl
      obtain ⟨U, hU⟩ := hSne
      refine ⟨U, hU, ?_⟩
      ext w
      simp only [Set.mem_image, Set.mem_singleton_iff, f]
      constructor
      · rintro ⟨z, hzU, rfl⟩
        have hz : z ∈ ⋃₀ S := ⟨U, hU, hzU⟩
        simp [hz]
      · rintro rfl
        obtain ⟨z, hzU⟩ := hUne U hU
        have hz : z ∈ ⋃₀ S := ⟨U, hU, hzU⟩
        exact ⟨z, hzU, by simp [hz]⟩
  have hunit : powersetKleisliApp δ (FinU.{u} 2) {{⟨0⟩}} = {{⟨0⟩}} := by
    have h := powersetKleisliApp_unit δ ({⟨0⟩} : Set (FinU.{u} 2))
    simpa using h
  have hfY : f '' Y ∈ powersetKleisliApp δ (FinU.{u} 2) ((f '' ·) '' S) := by
    rw [powersetKleisliApp_nat δ f S]
    exact ⟨Y, hY, rfl⟩
  rw [himgS, hunit, Set.mem_singleton_iff] at hfY
  have h1 : (⟨1⟩ : FinU.{u} 2) ∈ f '' Y :=
    ⟨x, hxY, by dsimp only [f]; split_ifs; rfl⟩
  rw [hfY] at h1
  simp at h1

/-- Step 1 of Proposition 4.3: On `FinU 3`, `δ {{0, 1}, {2}}` is either
`{{0, 2}, {1, 2}, {0, 1, 2}}` (Barr law) or `{{0, 1, 2}}` (relational image law). -/
theorem powersetKleisliApp_dichotomy_fin3
    (δ : KleisliLaw powersetFunctor.{u} powersetMonad.{u}) :
    powersetKleisliApp δ (FinU.{u} 3) {{⟨0⟩, ⟨1⟩}, {⟨2⟩}} =
        {{⟨0⟩, ⟨2⟩}, {⟨1⟩, ⟨2⟩}, {⟨0⟩, ⟨1⟩, ⟨2⟩}} ∨
    powersetKleisliApp δ (FinU.{u} 3) {{⟨0⟩, ⟨1⟩}, {⟨2⟩}} = {{⟨0⟩, ⟨1⟩, ⟨2⟩}} := by
  let p : Set (Set (FinU.{u} 3)) := {{⟨0⟩, ⟨1⟩}, {⟨2⟩}}
  let D : Set (Set (FinU.{u} 3)) := powersetKleisliApp δ (FinU.{u} 3) p
  let s02 : Set (FinU.{u} 3) := {⟨0⟩, ⟨2⟩}
  let s12 : Set (FinU.{u} 3) := {⟨1⟩, ⟨2⟩}
  let s012 : Set (FinU.{u} 3) := {⟨0⟩, ⟨1⟩, ⟨2⟩}
  let f : FinU.{u} 3 → FinU.{u} 2 := fun ⟨i⟩ ↦ if i = 2 then ⟨1⟩ else ⟨0⟩
  have hfp : (f '' ·) '' p = {{⟨0⟩}, {⟨1⟩}} := by
    ext T
    simp only [p, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨U, rfl | rfl, rfl⟩
      · left; ext ⟨i⟩; fin_cases i <;> simp [f]
      · right; ext ⟨i⟩; fin_cases i <;> simp [f]
    · rintro (rfl | rfl)
      · exact ⟨{⟨0⟩, ⟨1⟩}, Or.inl rfl, by ext ⟨i⟩; fin_cases i <;> simp [f]⟩
      · exact ⟨{⟨2⟩}, Or.inr rfl, by ext ⟨i⟩; fin_cases i <;> simp [f]⟩
  have hDf : (f '' ·) '' D = {{⟨0⟩, ⟨1⟩}} := by
    dsimp only [D]
    rw [← powersetKleisliApp_nat δ f p, hfp]
    have hu := powersetKleisliApp_unit δ ({⟨0⟩, ⟨1⟩} : Set (FinU.{u} 2))
    simpa [Set.image_pair] using hu
  have hDne : D.Nonempty := by
    have hmem : ({⟨0⟩, ⟨1⟩} : Set (FinU.{u} 2)) ∈ (f '' ·) '' D := hDf.symm ▸ rfl
    obtain ⟨s, hs, _⟩ := hmem
    exact ⟨s, hs⟩
  have hDsub : ∀ s ∈ D, s = s02 ∨ s = s12 ∨ s = s012 := by
    intro s hs
    have hfs : f '' s = {⟨0⟩, ⟨1⟩} := by
      have : f '' s ∈ (f '' ·) '' D := ⟨s, hs, rfl⟩
      rwa [hDf, Set.mem_singleton_iff] at this
    have h2 : (⟨2⟩ : FinU.{u} 3) ∈ s := by
      have : (⟨1⟩ : FinU.{u} 2) ∈ f '' s := hfs.symm ▸ Or.inr rfl
      obtain ⟨⟨i⟩, hi, hfi⟩ := this
      fin_cases i
      · simp [f] at hfi
      · simp [f] at hfi
      · exact hi
    have h01 : (⟨0⟩ : FinU.{u} 3) ∈ s ∨ (⟨1⟩ : FinU.{u} 3) ∈ s := by
      have : (⟨0⟩ : FinU.{u} 2) ∈ f '' s := hfs.symm ▸ Or.inl rfl
      obtain ⟨⟨i⟩, hi, hfi⟩ := this
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
      · simp [f] at hfi
    by_cases h0 : (⟨0⟩ : FinU.{u} 3) ∈ s <;> by_cases h1 : (⟨1⟩ : FinU.{u} 3) ∈ s
    · right; right; ext ⟨i⟩; fin_cases i <;> simp [s012, h0, h1, h2]
    · left; ext ⟨i⟩; fin_cases i <;> simp [s02, h0, h1, h2]
    · right; left; ext ⟨i⟩; fin_cases i <;> simp [s12, h0, h1, h2]
    · rcases h01 with h | h <;> contradiction
  let sw : FinU.{u} 3 → FinU.{u} 3 := fun ⟨i⟩ ↦
    if i = 0 then ⟨1⟩ else if i = 1 then ⟨0⟩ else ⟨2⟩
  have hswp : (sw '' ·) '' p = p := by
    ext T
    simp only [p, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨U, rfl | rfl, rfl⟩
      · left; ext ⟨i⟩; fin_cases i <;> simp [sw]
      · right; ext ⟨i⟩; fin_cases i <;> simp [sw]
    · rintro (rfl | rfl)
      · exact ⟨{⟨0⟩, ⟨1⟩}, Or.inl rfl, by ext ⟨i⟩; fin_cases i <;> simp [sw]⟩
      · exact ⟨{⟨2⟩}, Or.inr rfl, by ext ⟨i⟩; fin_cases i <;> simp [sw]⟩
  have hswD : (sw '' ·) '' D = D := by
    dsimp only [D]
    rw [← powersetKleisliApp_nat δ sw p, hswp]
  have hsw02 : sw '' s02 = s12 := by ext ⟨i⟩; fin_cases i <;> simp [sw, s02, s12]
  have hsw12 : sw '' s12 = s02 := by ext ⟨i⟩; fin_cases i <;> simp [sw, s02, s12]
  have h02_iff_12 : s02 ∈ D ↔ s12 ∈ D := by
    constructor
    · intro h; rw [← hswD, ← hsw02]; exact ⟨s02, h, rfl⟩
    · intro h; rw [← hswD, ← hsw12]; exact ⟨s12, h, rfl⟩
  by_cases h02 : s02 ∈ D
  · have h12 : s12 ∈ D := h02_iff_12.mp h02
    by_cases h012 : s012 ∈ D
    · left
      ext s
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun hs ↦ hDsub s hs, by rintro (rfl | rfl | rfl) <;> assumption⟩
    · exfalso
      have hD3 : D = {s02, s12} := by
        ext s
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hs
          rcases hDsub s hs with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hs h012
        · rintro (rfl | rfl) <;> assumption
      let q : Set (Set (FinU.{u} 4)) := {{⟨0⟩, ⟨1⟩}, {⟨2⟩}, {⟨3⟩}}
      let Q : Set (Set (FinU.{u} 4)) := powersetKleisliApp δ (FinU.{u} 4) q
      let t023 : Set (FinU.{u} 4) := {⟨0⟩, ⟨2⟩, ⟨3⟩}
      let t123 : Set (FinU.{u} 4) := {⟨1⟩, ⟨2⟩, ⟨3⟩}
      let g1 : FinU.{u} 4 → FinU.{u} 3 := fun ⟨i⟩ ↦
        if i = 0 ∨ i = 1 then ⟨0⟩ else if i = 2 then ⟨1⟩ else ⟨2⟩
      have hg1q : (g1 '' ·) '' q = {{⟨0⟩}, {⟨1⟩}, {⟨2⟩}} := by
        ext T
        simp only [q, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨U, rfl | rfl | rfl, rfl⟩
          · left; ext ⟨i⟩; fin_cases i <;> simp [g1]
          · right; left; ext ⟨i⟩; fin_cases i <;> simp [g1]
          · right; right; ext ⟨i⟩; fin_cases i <;> simp [g1]
        · rintro (rfl | rfl | rfl)
          · exact ⟨{⟨0⟩, ⟨1⟩}, Or.inl rfl, by ext ⟨i⟩; fin_cases i <;> simp [g1]⟩
          · exact ⟨{⟨2⟩}, Or.inr (Or.inl rfl), by ext ⟨i⟩; fin_cases i <;> simp [g1]⟩
          · exact ⟨{⟨3⟩}, Or.inr (Or.inr rfl), by ext ⟨i⟩; fin_cases i <;> simp [g1]⟩
      have hQg1 : (g1 '' ·) '' Q = {s012} := by
        dsimp only [Q]
        rw [← powersetKleisliApp_nat δ g1 q, hg1q]
        have hu := powersetKleisliApp_unit δ s012
        simpa [s012] using hu
      let g2 : FinU.{u} 4 → FinU.{u} 3 := fun ⟨i⟩ ↦
        if i = 0 then ⟨0⟩ else if i = 1 then ⟨1⟩ else ⟨2⟩
      have hg2q : (g2 '' ·) '' q = p := by
        ext T
        simp only [q, p, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨U, rfl | rfl | rfl, rfl⟩
          · left; ext ⟨i⟩; fin_cases i <;> simp [g2]
          · right; ext ⟨i⟩; fin_cases i <;> simp [g2]
          · right; ext ⟨i⟩; fin_cases i <;> simp [g2]
        · rintro (rfl | rfl)
          · exact ⟨{⟨0⟩, ⟨1⟩}, Or.inl rfl, by ext ⟨i⟩; fin_cases i <;> simp [g2]⟩
          · exact ⟨{⟨2⟩}, Or.inr (Or.inl rfl), by ext ⟨i⟩; fin_cases i <;> simp [g2]⟩
      have hQg2 : (g2 '' ·) '' Q = {s02, s12} := by
        dsimp only [Q]
        rw [← powersetKleisliApp_nat δ g2 q, hg2q]
        exact hD3
      have hQsub : ∀ t ∈ Q, t = t023 ∨ t = t123 := by
        intro t ht
        have hg1t : g1 '' t = s012 := by
          have : g1 '' t ∈ (g1 '' ·) '' Q := ⟨t, ht, rfl⟩
          rwa [hQg1, Set.mem_singleton_iff] at this
        have hg2t : g2 '' t = s02 ∨ g2 '' t = s12 := by
          have : g2 '' t ∈ (g2 '' ·) '' Q := ⟨t, ht, rfl⟩
          rwa [hQg2, Set.mem_insert_iff, Set.mem_singleton_iff] at this
        have h2 : (⟨2⟩ : FinU.{u} 4) ∈ t := by
          have : (⟨1⟩ : FinU.{u} 3) ∈ g1 '' t := hg1t.symm ▸ Or.inr (Or.inl rfl)
          obtain ⟨⟨i⟩, hi, hgi⟩ := this
          fin_cases i <;> simp [g1] at hgi; exact hi
        have h3 : (⟨3⟩ : FinU.{u} 4) ∈ t := by
          have : (⟨2⟩ : FinU.{u} 3) ∈ g1 '' t := hg1t.symm ▸ Or.inr (Or.inr rfl)
          obtain ⟨⟨i⟩, hi, hgi⟩ := this
          fin_cases i <;> simp [g1] at hgi; exact hi
        rcases hg2t with h | h
        · left
          have h0 : (⟨0⟩ : FinU.{u} 4) ∈ t := by
            have : (⟨0⟩ : FinU.{u} 3) ∈ g2 '' t := h.symm ▸ Or.inl rfl
            obtain ⟨⟨i⟩, hi, hgi⟩ := this
            fin_cases i <;> simp [g2] at hgi; exact hi
          have h1n : (⟨1⟩ : FinU.{u} 4) ∉ t := by
            intro h1
            have : (⟨1⟩ : FinU.{u} 3) ∈ g2 '' t := ⟨⟨1⟩, h1, by simp [g2]⟩
            rw [h] at this
            rcases this with this | this <;> simp at this
          ext ⟨i⟩; fin_cases i <;> simp [t023, h0, h1n, h2, h3]
        · right
          have h1 : (⟨1⟩ : FinU.{u} 4) ∈ t := by
            have : (⟨1⟩ : FinU.{u} 3) ∈ g2 '' t := h.symm ▸ Or.inl rfl
            obtain ⟨⟨i⟩, hi, hgi⟩ := this
            fin_cases i <;> simp [g2] at hgi; exact hi
          have h0n : (⟨0⟩ : FinU.{u} 4) ∉ t := by
            intro h0
            have : (⟨0⟩ : FinU.{u} 3) ∈ g2 '' t := ⟨⟨0⟩, h0, by simp [g2]⟩
            rw [h] at this
            rcases this with this | this <;> simp at this
          ext ⟨i⟩; fin_cases i <;> simp [t123, h0n, h1, h2, h3]
      let sw4 : FinU.{u} 4 → FinU.{u} 4 := fun ⟨i⟩ ↦
        if i = 0 then ⟨1⟩ else if i = 1 then ⟨0⟩ else ⟨i⟩
      have hsw4q : (sw4 '' ·) '' q = q := by
        ext T
        simp only [q, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨U, rfl | rfl | rfl, rfl⟩
          · left; ext ⟨i⟩; fin_cases i <;> simp [sw4]
          · right; left; ext ⟨i⟩; fin_cases i <;> simp [sw4]
          · right; right; ext ⟨i⟩; fin_cases i <;> simp [sw4]
        · rintro (rfl | rfl | rfl)
          · exact ⟨{⟨0⟩, ⟨1⟩}, Or.inl rfl, by ext ⟨i⟩; fin_cases i <;> simp [sw4]⟩
          · exact ⟨{⟨2⟩}, Or.inr (Or.inl rfl), by ext ⟨i⟩; fin_cases i <;> simp [sw4]⟩
          · exact ⟨{⟨3⟩}, Or.inr (Or.inr rfl), by ext ⟨i⟩; fin_cases i <;> simp [sw4]⟩
      have hsw4Q : (sw4 '' ·) '' Q = Q := by
        dsimp only [Q]
        rw [← powersetKleisliApp_nat δ sw4 q, hsw4q]
      have hQne : Q.Nonempty := by
        have : s012 ∈ (g1 '' ·) '' Q := hQg1.symm ▸ rfl
        obtain ⟨t, ht, _⟩ := this
        exact ⟨t, ht⟩
      have ht023_in : t023 ∈ Q := by
        obtain ⟨t, ht⟩ := hQne
        rcases hQsub t ht with rfl | rfl
        · exact ht
        · rw [← hsw4Q]
          exact ⟨t123, ht, by ext ⟨i⟩; fin_cases i <;> simp [sw4, t023, t123]⟩
      have ht123_in : t123 ∈ Q := by
        rw [← hsw4Q]
        exact ⟨t023, ht023_in, by ext ⟨i⟩; fin_cases i <;> simp [sw4, t023, t123]⟩
      let hmap : FinU.{u} 4 → FinU.{u} 3 := fun ⟨i⟩ ↦
        if i = 0 then ⟨0⟩ else if i = 1 ∨ i = 2 then ⟨1⟩ else ⟨2⟩
      have hs012_mem : s012 ∈
          powersetKleisliApp δ (FinU.{u} 3) {{⟨0⟩, ⟨1⟩}, {⟨1⟩}, {⟨2⟩}} := by
        have hhq : (hmap '' ·) '' q = {{⟨0⟩, ⟨1⟩}, {⟨1⟩}, {⟨2⟩}} := by
          ext T
          simp only [q, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨U, rfl | rfl | rfl, rfl⟩
            · left; ext ⟨i⟩; fin_cases i <;> simp [hmap]
            · right; left; ext ⟨i⟩; fin_cases i <;> simp [hmap]
            · right; right; ext ⟨i⟩; fin_cases i <;> simp [hmap]
          · rintro (rfl | rfl | rfl)
            · exact ⟨{⟨0⟩, ⟨1⟩}, Or.inl rfl, by ext ⟨i⟩; fin_cases i <;> simp [hmap]⟩
            · exact ⟨{⟨2⟩}, Or.inr (Or.inl rfl), by ext ⟨i⟩; fin_cases i <;> simp [hmap]⟩
            · exact ⟨{⟨3⟩}, Or.inr (Or.inr rfl), by ext ⟨i⟩; fin_cases i <;> simp [hmap]⟩
        rw [← hhq, powersetKleisliApp_nat δ hmap q]
        exact ⟨t023, ht023_in, by ext ⟨i⟩; fin_cases i <;> simp [hmap, t023, s012]⟩
      let kmap : FinU.{u} 4 → Set (FinU.{u} 3) := fun ⟨i⟩ ↦
        if i = 0 then {⟨0⟩} else if i = 1 then {⟨1⟩} else if i = 2 then {⟨0⟩, ⟨1⟩} else {⟨2⟩}
      let W : Set (Set (Set (FinU.{u} 3))) := (kmap '' ·) '' q
      have hmul := powersetKleisliApp_mul δ W
      have hWunion : Set.sUnion '' W = p := by
        ext T
        simp only [W, q, p, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, ⟨U, rfl | rfl | rfl, rfl⟩, rfl⟩
          · left; ext ⟨i⟩; fin_cases i <;> simp [kmap]
          · left; ext ⟨i⟩; fin_cases i <;> simp [kmap]
          · right; ext ⟨i⟩; fin_cases i <;> simp [kmap]
        · rintro (rfl | rfl)
          · exact ⟨kmap '' {⟨2⟩}, ⟨{⟨2⟩}, Or.inr (Or.inl rfl), rfl⟩,
              by ext ⟨i⟩; fin_cases i <;> simp [kmap]⟩
          · exact ⟨kmap '' {⟨3⟩}, ⟨{⟨3⟩}, Or.inr (Or.inr rfl), rfl⟩,
              by ext ⟨i⟩; fin_cases i <;> simp [kmap]⟩
      have hV_mem : ({{⟨0⟩, ⟨1⟩}, {⟨1⟩}, {⟨2⟩}} : Set (Set (FinU.{u} 3))) ∈
          powersetKleisliApp δ (Set (FinU.{u} 3)) W := by
        rw [powersetKleisliApp_nat δ kmap q]
        refine ⟨t123, ht123_in, ?_⟩
        ext U
        simp only [t123, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨i⟩, hi, rfl⟩
          rcases hi with h | h | h
          · rw [h]; right; left; simp [kmap]
          · rw [h]; left; simp [kmap]
          · rw [h]; right; right; simp [kmap]
        · rintro (rfl | rfl | rfl)
          · exact ⟨⟨2⟩, Or.inr (Or.inl rfl), by simp [kmap]⟩
          · exact ⟨⟨1⟩, Or.inl rfl, by simp [kmap]⟩
          · exact ⟨⟨3⟩, Or.inr (Or.inr rfl), by simp [kmap]⟩
      have hs012_in_D : s012 ∈ D := by
        change s012 ∈ powersetKleisliApp δ (FinU.{u} 3) p
        rw [← hWunion, hmul]
        exact ⟨_, ⟨_, hV_mem, rfl⟩, hs012_mem⟩
      exact h012 hs012_in_D
  · have h12n : s12 ∉ D := fun h ↦ h02 (h02_iff_12.mpr h)
    right
    ext s
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hs
      rcases hDsub s hs with rfl | rfl | rfl
      · exact absurd hs h02
      · exact absurd hs h12n
      · rfl
    · rintro rfl
      obtain ⟨t, ht⟩ := hDne
      rcases hDsub t ht with rfl | rfl | rfl
      · exact absurd ht h02
      · exact absurd ht h12n
      · exact ht

end Papers.arxiv_2602_13144
