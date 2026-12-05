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
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.Data.List.TFAE

import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Section 3: Uniqueness of the Barr Extension for Elementwise Bounded Functors

This module formalizes all lemmas, propositions, theorems, and corollaries of Section 3 of
Goncharov–Hofmann–Nora–Schröder–Wild (`arXiv:2602.13144`), together with the characterization
(eq. `(1)`) of `κ`-accessible set functors and the Gumm–Schröder characterization of weak
pullback preservation for monoid-valued functors.

## Main results

* `inv_graph_subset_mapRel_inv_of_injective`, `mapRel_inv_subset_inv_graph_of_surjective`,
  `RelExtension.ext_of_inj_surj_inv`: Lemma 3.1 (`p:1`, `p:11`, `p:2`, `p:24`).
* `RelExtension.isLocallyMonotone_tfae`: Lemma 3.2 (`p:6`, `p:8`, `p:9`, `p:4`, `p:10`, `p:5`,
  `p:23`).
* `exists_locallyMonotone_relExtension_iff`, `eq_barrExtension_of_isLocallyMonotone`:
  Theorem 3.3 (`p:12`).
* `eq_barrExtension_of_le_or_ge`: Corollary 3.4 (`p:50`).
* `exists_proper_subset_of_isElementwiseBounded`,
  `isElementwiseKBounded_of_preservesInverseImages`,
  `isElementwiseKBounded_of_preservesBinaryProducts`: Proposition 3.8 (`p:41`, `p:42`).
* `codiagFactorUnion_subset_graph`: Lemma 3.10 (`p:40`).
* `exists_surjection_codiagFactorUnion_eq_of_isElementwiseBounded`,
  `isElementwiseBounded_of_exists_surjection_codiagFactorUnion_eq`: Lemma 3.11 (`p:37`).
* `exists_relExtension_iff_of_isElementwiseBounded`, `eq_barrExtension_of_isElementwiseBounded`:
  Theorem 3.12 (`p:13`).
* `isCardinalAccessible_iff_memFunctorImage`: Section 2 eq. `(1)` (`p:7`).
* `exists_relExtension_iff_of_isAccessible_or_preservesBinaryCoproducts`: Corollary 3.13.
* `monoidValuedFunctor_preservesWeakPullbacks_iff`,
  `monoidValuedFunctor_exists_relExtension_iff`: Corollary 3.14.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits ConcreteCategory
open scoped SetRel

namespace Papers.arxiv_2602_13144

/-! ### Lemma 3.1 (`p:1`) -/

/-- Lemma 3.1(1) (`p:11`): For every injective function `i : X → Y`,
`(F i)° ≤ F̃(i°)`. -/
theorem inv_graph_subset_mapRel_inv_of_injective {F : Type u ⥤ Type u} (E : RelExtension F)
    {X Y : Type u} (i : X ⟶ Y) (hi : Function.Injective i) :
    (Function.graph (F.map i)).inv ⊆ E.mapRel (Function.graph i).inv := by
  have h1 : Function.graph i ○ (Function.graph i).inv = SetRel.id :=
    graph_comp_inv_eq_id_of_injective hi
  calc
    (Function.graph (F.map i)).inv
      = (Function.graph (F.map i)).inv ○ SetRel.id := (SetRel.comp_id _).symm
    _ = (Function.graph (F.map i)).inv ○ E.mapRel SetRel.id := by rw [E.mapRel_id]
    _ = (Function.graph (F.map i)).inv ○ E.mapRel (Function.graph i ○ (Function.graph i).inv) := by
          rw [h1]
    _ = ((Function.graph (F.map i)).inv ○ Function.graph (F.map i)) ○
          E.mapRel (Function.graph i).inv := by
          rw [E.mapRel_comp, E.mapRel_graph, SetRel.comp_assoc]
    _ ⊆ SetRel.id ○ E.mapRel (Function.graph i).inv :=
          SetRel.comp_subset_comp_left (inv_comp_graph_subset_id (F.map i))
    _ = E.mapRel (Function.graph i).inv := SetRel.id_comp _

/-- Lemma 3.1(2) (`p:2`): For every surjective function `e : X → Y`,
`F̃(e°) ≤ (F e)°`. -/
theorem mapRel_inv_subset_inv_graph_of_surjective {F : Type u ⥤ Type u} (E : RelExtension F)
    {X Y : Type u} (e : X ⟶ Y) (he : Function.Surjective e) :
    E.mapRel (Function.graph e).inv ⊆ (Function.graph (F.map e)).inv := by
  have h1 : (Function.graph e).inv ○ Function.graph e = SetRel.id :=
    inv_comp_graph_eq_id_of_surjective he
  calc
    E.mapRel (Function.graph e).inv
      = E.mapRel (Function.graph e).inv ○ SetRel.id := (SetRel.comp_id _).symm
    _ ⊆ E.mapRel (Function.graph e).inv ○
          (Function.graph (F.map e) ○ (Function.graph (F.map e)).inv) :=
          SetRel.comp_subset_comp_right (id_subset_graph_comp_inv (F.map e))
    _ = (E.mapRel (Function.graph e).inv ○ Function.graph (F.map e)) ○
          (Function.graph (F.map e)).inv := (SetRel.comp_assoc _ _ _).symm
    _ = E.mapRel ((Function.graph e).inv ○ Function.graph e) ○
          (Function.graph (F.map e)).inv := by rw [← E.mapRel_graph, ← E.mapRel_comp]
    _ = SetRel.id ○ (Function.graph (F.map e)).inv := by rw [h1, E.mapRel_id]
    _ = (Function.graph (F.map e)).inv := SetRel.id_comp _

/-- Lemma 3.1(3) (`p:24`): An extension `F̃` is completely determined by its action on converses
of injective and surjective functions. -/
theorem RelExtension.ext_of_inj_surj_inv {F : Type u ⥤ Type u} {E₁ E₂ : RelExtension F}
    (hinj : ∀ {X Y : Type u} (i : X ⟶ Y), Function.Injective i →
      E₁.mapRel (Function.graph i).inv = E₂.mapRel (Function.graph i).inv)
    (hsurj : ∀ {X Y : Type u} (e : X ⟶ Y), Function.Surjective e →
      E₁.mapRel (Function.graph e).inv = E₂.mapRel (Function.graph e).inv) :
    E₁ = E₂ := by
  ext X Y r p
  let π : (r : Type u) ⟶ X := ↾fun q ↦ q.1.1
  let ρ : (r : Type u) ⟶ Y := ↾fun q ↦ q.1.2
  let e : (r : Type u) ⟶ (Set.range π : Type u) := ↾(Set.rangeFactorization π)
  let i : (Set.range π : Type u) ⟶ X := ↾Subtype.val
  have hπ : e ≫ i = π := by ext q; rfl
  have hr : r = (Function.graph i).inv ○ (Function.graph e).inv ○ Function.graph ρ := by
    have hcomp : ((e ≫ i : (r : Type u) ⟶ X) : r → X) = (i : _ → X) ∘ (e : _ → _) := rfl
    calc
      r = (Function.graph π).inv ○ Function.graph ρ := canonical_factorization r
      _ = (Function.graph (e ≫ i)).inv ○ Function.graph ρ := by rw [hπ]
      _ = (Function.graph i).inv ○ (Function.graph e).inv ○ Function.graph ρ := by
            rw [hcomp, Function.graph_comp, SetRel.inv_comp]
  have he : Function.Surjective e := Set.rangeFactorization_surjective
  have hi : Function.Injective i := Subtype.val_injective
  have hEq : E₁.mapRel r = E₂.mapRel r := by
    rw [hr, E₁.mapRel_comp, E₁.mapRel_comp, E₂.mapRel_comp, E₂.mapRel_comp,
      E₁.mapRel_graph, E₂.mapRel_graph, hinj i hi, hsurj e he]
  rw [hEq]

/-! ### Lemma 3.2 (`p:6`) -/

/-- Lemma 3.2 (`p:6`): Six equivalent characterizations of local monotonicity of an extension `E`,
matching items `(1)`–`(6)` (`p:8`, `p:9`, `p:4`, `p:10`, `p:5`, `p:23`) of `main.tex`. -/
theorem RelExtension.isLocallyMonotone_tfae {F : Type u ⥤ Type u} (E : RelExtension F) :
    List.TFAE [
      E.IsLocallyMonotone,
      ∀ {X : Type u} (r : SetRel X X), r ⊆ SetRel.id → E.mapRel r ⊆ SetRel.id,
      ∀ {X : Type u} (r : SetRel X X), SetRel.id ⊆ r → SetRel.id ⊆ E.mapRel r,
      ∀ {X Y : Type u} (i : X ⟶ Y), Function.Injective i →
        E.mapRel (Function.graph i).inv = (Function.graph (F.map i)).inv,
      ∀ {X Y : Type u} (e : X ⟶ Y), Function.Surjective e →
        E.mapRel (Function.graph e).inv = (Function.graph (F.map e)).inv,
      ∀ X : Type u,
        Function.graph (F.map (inlHom X)) ⊆ E.mapRel (Function.graph (codiag X)).inv
    ] := by
  have h12 : E.IsLocallyMonotone →
      ∀ {X : Type u} (r : SetRel X X), r ⊆ SetRel.id → E.mapRel r ⊆ SetRel.id := by
    intro hmono X r hr
    rw [← E.mapRel_id X]
    exact hmono hr
  have h24 : (∀ {X : Type u} (r : SetRel X X), r ⊆ SetRel.id → E.mapRel r ⊆ SetRel.id) →
      ∀ {X Y : Type u} (i : X ⟶ Y), Function.Injective i →
        E.mapRel (Function.graph i).inv = (Function.graph (F.map i)).inv := by
    intro hsub X Y i hi
    apply Set.Subset.antisymm _ (inv_graph_subset_mapRel_inv_of_injective E i hi)
    have hle : E.mapRel (Function.graph i).inv ○ Function.graph (F.map i) ⊆ SetRel.id := by
      rw [← E.mapRel_graph, ← E.mapRel_comp]
      exact hsub _ (inv_comp_graph_subset_id i)
    calc
      E.mapRel (Function.graph i).inv
        = E.mapRel (Function.graph i).inv ○ SetRel.id := (SetRel.comp_id _).symm
      _ ⊆ E.mapRel (Function.graph i).inv ○
            (Function.graph (F.map i) ○ (Function.graph (F.map i)).inv) :=
            SetRel.comp_subset_comp_right (id_subset_graph_comp_inv (F.map i))
      _ = (E.mapRel (Function.graph i).inv ○ Function.graph (F.map i)) ○
            (Function.graph (F.map i)).inv := (SetRel.comp_assoc _ _ _).symm
      _ ⊆ SetRel.id ○ (Function.graph (F.map i)).inv := SetRel.comp_subset_comp_left hle
      _ = (Function.graph (F.map i)).inv := SetRel.id_comp _
  have h41 : (∀ {X Y : Type u} (i : X ⟶ Y), Function.Injective i →
      E.mapRel (Function.graph i).inv = (Function.graph (F.map i)).inv) →
      E.IsLocallyMonotone := by
    intro hinj X Y r s hrs
    let πr : (r : Type u) ⟶ X := ↾fun p ↦ p.1.1
    let ρr : (r : Type u) ⟶ Y := ↾fun p ↦ p.1.2
    let πs : (s : Type u) ⟶ X := ↾fun p ↦ p.1.1
    let ρs : (s : Type u) ⟶ Y := ↾fun p ↦ p.1.2
    let inc : (r : Type u) ⟶ (s : Type u) := ↾fun p ↦ ⟨p.1, hrs p.2⟩
    have hinc_inj : Function.Injective inc :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : (s : Type u) ↦ p.1) h)
    have hπ : inc ≫ πs = πr := by ext p; rfl
    have hρ : inc ≫ ρs = ρr := by ext p; rfl
    have hr : r = (Function.graph πs).inv ○ (Function.graph inc).inv ○
        Function.graph inc ○ Function.graph ρs := by
      have hc1 : ((inc ≫ πs : (r : Type u) ⟶ X) : r → X) = (πs : _ → X) ∘ (inc : _ → _) := rfl
      have hc2 : ((inc ≫ ρs : (r : Type u) ⟶ Y) : r → Y) = (ρs : _ → Y) ∘ (inc : _ → _) := rfl
      calc
        r = (Function.graph πr).inv ○ Function.graph ρr := canonical_factorization r
        _ = (Function.graph (inc ≫ πs)).inv ○ Function.graph (inc ≫ ρs) := by rw [hπ, hρ]
        _ = (Function.graph πs).inv ○ (Function.graph inc).inv ○
              Function.graph inc ○ Function.graph ρs := by
              rw [hc1, hc2, Function.graph_comp, Function.graph_comp, SetRel.inv_comp]
              simp [SetRel.comp_assoc]
    have hs : s = (Function.graph πs).inv ○ Function.graph ρs := canonical_factorization s
    calc
      E.mapRel r
        = E.mapRel ((Function.graph πs).inv ○ (Function.graph inc).inv ○
            Function.graph inc ○ Function.graph ρs) := congrArg E.mapRel hr
      _ = E.mapRel (Function.graph πs).inv ○
            ((Function.graph (F.map inc)).inv ○ Function.graph (F.map inc)) ○
            Function.graph (F.map ρs) := by
              rw [E.mapRel_comp, E.mapRel_comp, E.mapRel_comp, E.mapRel_graph,
                E.mapRel_graph, hinj inc hinc_inj]
              simp [SetRel.comp_assoc]
      _ ⊆ E.mapRel (Function.graph πs).inv ○ SetRel.id ○ Function.graph (F.map ρs) := by
            gcongr
            exact inv_comp_graph_subset_id (F.map inc)
      _ = E.mapRel (Function.graph πs).inv ○ Function.graph (F.map ρs) := by
            rw [SetRel.comp_id]
      _ = E.mapRel ((Function.graph πs).inv ○ Function.graph ρs) := by
            rw [E.mapRel_comp, E.mapRel_graph]
      _ = E.mapRel s := (congrArg E.mapRel hs).symm
  have h46 : (∀ {X Y : Type u} (i : X ⟶ Y), Function.Injective i →
      E.mapRel (Function.graph i).inv = (Function.graph (F.map i)).inv) →
      ∀ X : Type u,
        Function.graph (F.map (inlHom X)) ⊆ E.mapRel (Function.graph (codiag X)).inv := by
    intro hinj X
    have h1 : (Function.graph (codiag X)).inv ○ (Function.graph (inlHom X)).inv = SetRel.id := by
      rw [← SetRel.inv_comp, ← Function.graph_comp]
      have hc : (codiag X : X ⊕ X → X) ∘ (inlHom X : X → X ⊕ X) = id := rfl
      rw [hc, Function.graph_id, SetRel.inv_id]
    calc
      Function.graph (F.map (inlHom X))
        = SetRel.id ○ Function.graph (F.map (inlHom X)) := (SetRel.id_comp _).symm
      _ = E.mapRel SetRel.id ○ Function.graph (F.map (inlHom X)) := by rw [E.mapRel_id]
      _ = E.mapRel ((Function.graph (codiag X)).inv ○ (Function.graph (inlHom X)).inv) ○
            Function.graph (F.map (inlHom X)) := by rw [h1]
      _ = E.mapRel (Function.graph (codiag X)).inv ○
            ((Function.graph (F.map (inlHom X))).inv ○ Function.graph (F.map (inlHom X))) := by
            rw [E.mapRel_comp, hinj (inlHom X) (inlHom_injective X), SetRel.comp_assoc]
      _ ⊆ E.mapRel (Function.graph (codiag X)).inv ○ SetRel.id :=
            SetRel.comp_subset_comp_right (inv_comp_graph_subset_id (F.map (inlHom X)))
      _ = E.mapRel (Function.graph (codiag X)).inv := SetRel.comp_id _
  have h62 : (∀ X : Type u,
      Function.graph (F.map (inlHom X)) ⊆ E.mapRel (Function.graph (codiag X)).inv) →
      ∀ {X : Type u} (r : SetRel X X), r ⊆ SetRel.id → E.mapRel r ⊆ SetRel.id := by
    intro hcod X r hr
    classical
    let φ : X ⟶ (X ⊕ X) := ↾fun x ↦ if x ~[r] x then Sum.inl x else Sum.inr x
    have hφ_rel : Function.graph (inlHom X) ○ (Function.graph φ).inv = r := by
      ext ⟨x, x'⟩
      simp only [SetRel.mem_comp, SetRel.mem_inv, Function.mem_graph, inlHom_apply,
        TypeCat.ofHom_apply, φ]
      constructor
      · rintro ⟨u, hu1, hu2⟩
        split_ifs at hu2 with hxx'
        · have hEq : x = x' := Sum.inl.inj (hu1.trans hu2.symm)
          rwa [hEq]
        · exact absurd (hu1.trans hu2.symm) (by simp)
      · intro hxx'
        have hEq : x = x' := hr hxx'
        subst hEq
        refine ⟨Sum.inl x, rfl, ?_⟩
        simp [hxx']
    have hφ_cod : φ ≫ codiag X = 𝟙 X := by
      ext x
      change codiag X (if x ~[r] x then Sum.inl x else Sum.inr x) = x
      split_ifs <;> rfl
    have hinv_id : (Function.graph (codiag X)).inv ○ (Function.graph φ).inv = SetRel.id := by
      rw [← SetRel.inv_comp, ← Function.graph_comp]
      have hc : (codiag X : X ⊕ X → X) ∘ (φ : X → X ⊕ X) = id := funext fun x ↦ by
        simpa [ConcreteCategory.comp_apply] using congr_hom hφ_cod x
      rw [hc, Function.graph_id, SetRel.inv_id]
    calc
      E.mapRel r
        = E.mapRel (Function.graph (inlHom X) ○ (Function.graph φ).inv) := by rw [hφ_rel]
      _ = Function.graph (F.map (inlHom X)) ○ E.mapRel (Function.graph φ).inv := by
            rw [E.mapRel_comp, E.mapRel_graph]
      _ ⊆ E.mapRel (Function.graph (codiag X)).inv ○ E.mapRel (Function.graph φ).inv :=
            SetRel.comp_subset_comp_left (hcod X)
      _ = E.mapRel ((Function.graph (codiag X)).inv ○ (Function.graph φ).inv) :=
            (E.mapRel_comp _ _).symm
      _ = SetRel.id := by rw [hinv_id, E.mapRel_id]
  have h13 : E.IsLocallyMonotone →
      ∀ {X : Type u} (r : SetRel X X), SetRel.id ⊆ r → SetRel.id ⊆ E.mapRel r := by
    intro hmono X r hr
    rw [← E.mapRel_id X]
    exact hmono hr
  have h35 : (∀ {X : Type u} (r : SetRel X X), SetRel.id ⊆ r → SetRel.id ⊆ E.mapRel r) →
      ∀ {X Y : Type u} (e : X ⟶ Y), Function.Surjective e →
        E.mapRel (Function.graph e).inv = (Function.graph (F.map e)).inv := by
    intro hsup X Y e he
    apply Set.Subset.antisymm (mapRel_inv_subset_inv_graph_of_surjective E e he)
    have hge : SetRel.id ⊆ Function.graph (F.map e) ○ E.mapRel (Function.graph e).inv := by
      rw [← E.mapRel_graph, ← E.mapRel_comp]
      exact hsup _ (id_subset_graph_comp_inv e)
    calc
      (Function.graph (F.map e)).inv
        = (Function.graph (F.map e)).inv ○ SetRel.id := (SetRel.comp_id _).symm
      _ ⊆ (Function.graph (F.map e)).inv ○
            (Function.graph (F.map e) ○ E.mapRel (Function.graph e).inv) :=
            SetRel.comp_subset_comp_right hge
      _ = ((Function.graph (F.map e)).inv ○ Function.graph (F.map e)) ○
            E.mapRel (Function.graph e).inv := (SetRel.comp_assoc _ _ _).symm
      _ ⊆ SetRel.id ○ E.mapRel (Function.graph e).inv :=
            SetRel.comp_subset_comp_left (inv_comp_graph_subset_id (F.map e))
      _ = E.mapRel (Function.graph e).inv := SetRel.id_comp _
  have h56 : (∀ {X Y : Type u} (e : X ⟶ Y), Function.Surjective e →
      E.mapRel (Function.graph e).inv = (Function.graph (F.map e)).inv) →
      ∀ X : Type u,
        Function.graph (F.map (inlHom X)) ⊆ E.mapRel (Function.graph (codiag X)).inv := by
    intro hsurj X
    rw [hsurj (codiag X) (codiag_surjective X)]
    have hcomp : Function.graph (F.map (inlHom X)) ○ Function.graph (F.map (codiag X)) =
        SetRel.id := by
      rw [← Function.graph_comp]
      have h1 : (F.map (codiag X) : F.obj (X ⊕ X) → F.obj X) ∘ (F.map (inlHom X)) = id := by
        funext a
        change F.map (codiag X) (F.map (inlHom X) a) = a
        rw [← ConcreteCategory.comp_apply, ← F.map_comp, inlHom_comp_codiag, F.map_id]
        rfl
      rw [h1, Function.graph_id]
    calc
      Function.graph (F.map (inlHom X))
        = Function.graph (F.map (inlHom X)) ○ SetRel.id := (SetRel.comp_id _).symm
      _ ⊆ Function.graph (F.map (inlHom X)) ○
            (Function.graph (F.map (codiag X)) ○ (Function.graph (F.map (codiag X))).inv) :=
            SetRel.comp_subset_comp_right (id_subset_graph_comp_inv (F.map (codiag X)))
      _ = (Function.graph (F.map (inlHom X)) ○ Function.graph (F.map (codiag X))) ○
            (Function.graph (F.map (codiag X))).inv := (SetRel.comp_assoc _ _ _).symm
      _ = (Function.graph (F.map (codiag X))).inv := by rw [hcomp, SetRel.id_comp]
  tfae_have 1 → 2 := h12
  tfae_have 2 → 4 := h24
  tfae_have 4 → 1 := h41
  tfae_have 4 → 6 := h46
  tfae_have 6 → 2 := h62
  tfae_have 1 → 3 := h13
  tfae_have 3 → 5 := h35
  tfae_have 5 → 6 := h56
  tfae_finish

lemma RelExtension.isLocallyMonotone_iff_injective {F : Type u ⥤ Type u} (E : RelExtension F) :
    E.IsLocallyMonotone ↔
      ∀ {X Y : Type u} (i : X ⟶ Y), Function.Injective i →
        E.mapRel (Function.graph i).inv = (Function.graph (F.map i)).inv :=
  E.isLocallyMonotone_tfae.out 1 4

lemma RelExtension.isLocallyMonotone_iff_surjective {F : Type u ⥤ Type u} (E : RelExtension F) :
    E.IsLocallyMonotone ↔
      ∀ {X Y : Type u} (e : X ⟶ Y), Function.Surjective e →
        E.mapRel (Function.graph e).inv = (Function.graph (F.map e)).inv :=
  E.isLocallyMonotone_tfae.out 1 5

lemma RelExtension.isLocallyMonotone_iff_codiag {F : Type u ⥤ Type u} (E : RelExtension F) :
    E.IsLocallyMonotone ↔
      ∀ X : Type u,
        Function.graph (F.map (inlHom X)) ⊆ E.mapRel (Function.graph (codiag X)).inv :=
  E.isLocallyMonotone_tfae.out 1 6

/-! ### Theorem 3.3 (`p:12`) and Corollary 3.4 (`p:50`) -/

/-- Any locally monotone relational extension of `F` agrees pointwise with `barrRel F`. -/
theorem mapRel_eq_barrRel_of_isLocallyMonotone {F : Type u ⥤ Type u} {E : RelExtension F}
    (hE : E.IsLocallyMonotone) {X Y : Type u} (r : SetRel X Y) :
    E.mapRel r = barrRel F r := by
  let π : (r : Type u) ⟶ X := ↾fun q ↦ q.1.1
  let ρ : (r : Type u) ⟶ Y := ↾fun q ↦ q.1.2
  let e : (r : Type u) ⟶ (Set.range π : Type u) := ↾(Set.rangeFactorization π)
  let i : (Set.range π : Type u) ⟶ X := ↾Subtype.val
  have hπ : e ≫ i = π := by ext q; rfl
  have hr : r = (Function.graph i).inv ○ (Function.graph e).inv ○ Function.graph ρ := by
    have hcomp : ((e ≫ i : (r : Type u) ⟶ X) : r → X) = (i : _ → X) ∘ (e : _ → _) := rfl
    calc
      r = (Function.graph π).inv ○ Function.graph ρ := canonical_factorization r
      _ = (Function.graph (e ≫ i)).inv ○ Function.graph ρ := by rw [hπ]
      _ = (Function.graph i).inv ○ (Function.graph e).inv ○ Function.graph ρ := by
            rw [hcomp, Function.graph_comp, SetRel.inv_comp]
  have hinj := E.isLocallyMonotone_iff_injective.mp hE i Subtype.val_injective
  have hsurj := E.isLocallyMonotone_iff_surjective.mp hE e Set.rangeFactorization_surjective
  have hFπ : (F.map i : F.obj (Set.range π) → F.obj X) ∘ (F.map e) = F.map π := by
    funext x
    change F.map i (F.map e x) = F.map π x
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, hπ]
  calc
    E.mapRel r
      = E.mapRel ((Function.graph i).inv ○ (Function.graph e).inv ○ Function.graph ρ) :=
          congrArg E.mapRel hr
    _ = (Function.graph (F.map i)).inv ○ (Function.graph (F.map e)).inv ○
          Function.graph (F.map ρ) := by
          rw [E.mapRel_comp, E.mapRel_comp, E.mapRel_graph, hinj, hsurj]
    _ = (Function.graph (F.map π)).inv ○ Function.graph (F.map ρ) := by
          rw [← SetRel.inv_comp, ← Function.graph_comp, hFπ]
    _ = barrRel F r := rfl

/-- Theorem 3.3 (`p:12`), existence equivalence: `F` admits a locally monotone extension if and
only if `F` preserves weak pullbacks. -/
theorem exists_locallyMonotone_relExtension_iff (F : Type u ⥤ Type u) :
    (∃ E : RelExtension F, E.IsLocallyMonotone) ↔ PreservesWeakPullbacks F := by
  constructor
  · rintro ⟨E, hE⟩
    rw [← barrRel_comp_eq_iff_preservesWeakPullbacks]
    intro X Y Z r s
    rw [← mapRel_eq_barrRel_of_isLocallyMonotone hE (r ○ s),
      ← mapRel_eq_barrRel_of_isLocallyMonotone hE r,
      ← mapRel_eq_barrRel_of_isLocallyMonotone hE s, E.mapRel_comp]
  · intro hF
    exact ⟨barrExtension F hF, barrExtension_isLocallyMonotone F hF⟩

/-- Theorem 3.3 (`p:12`), uniqueness: every locally monotone extension of a
weak-pullback-preserving functor equals its Barr extension. -/
theorem eq_barrExtension_of_isLocallyMonotone {F : Type u ⥤ Type u}
    (hF : PreservesWeakPullbacks F) {E : RelExtension F} (hE : E.IsLocallyMonotone) :
    E = barrExtension F hF := by
  ext X Y r p
  rw [mapRel_eq_barrRel_of_isLocallyMonotone hE r, barrExtension_mapRel]

/-- Corollary 3.4 (`p:50`): If `F` preserves weak pullbacks and an extension `E` is comparable
with the Barr extension (`F̄ ≤ E` or `E ≤ F̄`), then `E = F̄`. -/
theorem eq_barrExtension_of_le_or_ge {F : Type u ⥤ Type u} (hF : PreservesWeakPullbacks F)
    {E : RelExtension F} (hcmp : barrExtension F hF ≤ E ∨ E ≤ barrExtension F hF) :
    E = barrExtension F hF := by
  apply eq_barrExtension_of_isLocallyMonotone hF
  rcases hcmp with hle | hge
  · rw [RelExtension.isLocallyMonotone_iff_surjective]
    intro X Y e he
    apply Set.Subset.antisymm (mapRel_inv_subset_inv_graph_of_surjective E e he)
    have h1 := hle (Function.graph e).inv
    rw [barrExtension_mapRel, barrRel_inv_graph] at h1
    exact h1
  · rw [RelExtension.isLocallyMonotone_iff_injective]
    intro X Y i hi
    apply Set.Subset.antisymm _ (inv_graph_subset_mapRel_inv_of_injective E i hi)
    have h1 := hge (Function.graph i).inv
    rw [barrExtension_mapRel, barrRel_inv_graph] at h1
    exact h1

/-! ### Remark 3.6 (`rem:trivial`) and Proposition 3.8 (`p:41`, `p:42`) -/

/-- Remark 3.6 (`rem:trivial`): The elementwise boundedness condition holds vacuously on the
empty type `PEmpty`. -/
lemma elementwiseKBounded_empty (F : Type u ⥤ Type u) (K : Type u → Type u)
    (a : F.obj (PEmpty.{u + 1} × K PEmpty.{u + 1})) :
    ∃ A : Set (PEmpty.{u + 1} × K PEmpty.{u + 1}),
      memFunctorImage F A a ∧
        ∀ x : PEmpty.{u + 1}, ¬ (({x} : Set PEmpty.{u + 1}) ×ˢ Set.univ ⊆ A) := by
  refine ⟨Set.univ, ?_, fun x ↦ x.elim⟩
  let U : Set (PEmpty.{u + 1} × K PEmpty.{u + 1}) := Set.univ
  let e : (PEmpty.{u + 1} × K PEmpty.{u + 1}) ⟶ (U : Type u) := ↾fun p ↦ ⟨p, trivial⟩
  let iU : (U : Type u) ⟶ (PEmpty.{u + 1} × K PEmpty.{u + 1}) := ↾Subtype.val
  refine ⟨F.map e a, ?_⟩
  change F.map iU (F.map e a) = a
  rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  have hid : e ≫ iU = 𝟙 _ := typeHom_ext fun _ ↦ rfl
  rw [hid, F.map_id]
  rfl

/-- Proposition 3.8, `(1) ⇒ (2)` (`p:41` ⇒ `p:42`): If `F` is elementwise bounded, then there is
a set `κ` with `2 ≤ #κ` such that every `a ∈ F κ` lies in `F A` for some proper subset
`A ⊂neq κ`. -/
theorem exists_proper_subset_of_isElementwiseBounded {F : Type u ⥤ Type u}
    (hF : IsElementwiseBounded F) :
    ∃ κ : Type u, 2 ≤ Cardinal.mk κ ∧
      ∀ a : F.obj κ, ∃ A : Set κ, A ≠ Set.univ ∧ memFunctorImage F A a := by
  obtain ⟨K, hKcard, hKbdd⟩ := hF
  refine ⟨K PUnit.{u + 1}, hKcard PUnit.{u + 1}, fun a ↦ ?_⟩
  let e : K PUnit.{u + 1} ⟶ PUnit.{u + 1} × K PUnit.{u + 1} := ↾fun k ↦ (PUnit.unit, k)
  let p : (PUnit.{u + 1} × K PUnit.{u + 1}) ⟶ K PUnit.{u + 1} := ↾Prod.snd
  have hep : e ≫ p = 𝟙 (K PUnit.{u + 1}) := by ext k; rfl
  obtain ⟨B, hBa, hBnot⟩ := hKbdd PUnit.{u + 1} (F.map e a)
  let A : Set (K PUnit.{u + 1}) := {k | (PUnit.unit, k) ∈ B}
  refine ⟨A, ?_, ?_⟩
  · intro hA
    apply hBnot PUnit.unit
    rintro ⟨u, k⟩ ⟨_, _⟩
    cases u
    have hk : k ∈ A := hA.symm ▸ trivial
    exact hk
  · obtain ⟨u, hu⟩ := hBa
    let q : (B : Type u) ⟶ (A : Type u) := ↾fun b ↦ ⟨b.1.2, by cases b.1.1; exact b.2⟩
    refine ⟨F.map q u, ?_⟩
    have hsq : q ≫ ↾(Subtype.val : A → K PUnit.{u + 1}) =
        ↾(Subtype.val : B → PUnit.{u + 1} × K PUnit.{u + 1}) ≫ p := by
      ext b; rfl
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, hsq, F.map_comp,
      ConcreteCategory.comp_apply, hu, ← ConcreteCategory.comp_apply, ← F.map_comp,
      hep, F.map_id]
    rfl

/-- Proposition 3.8, `(2) ⇒ (1)` for inverse-image-preserving functors: if `F` preserves inverse
images and satisfies condition `(2)` for `κ`, then `F` is elementwise `κ`-bounded. -/
theorem isElementwiseKBounded_of_preservesInverseImages {F : Type u ⥤ Type u}
    (hinv : PreservesInverseImages F) {κ : Type u} (hκ : 2 ≤ Cardinal.mk κ)
    (hprop : ∀ a : F.obj κ, ∃ A : Set κ, A ≠ Set.univ ∧ memFunctorImage F A a) :
    IsElementwiseKBounded F (fun _ ↦ κ) := by
  refine ⟨fun _ ↦ hκ, fun X a ↦ ?_⟩
  let π₂ : (X × κ) ⟶ κ := ↾Prod.snd
  obtain ⟨A, hA_ne, b, hb⟩ := hprop (F.map π₂ a)
  let P : Set (X × κ) := Prod.snd ⁻¹' A
  let iP : (P : Type u) ⟶ (X × κ) := ↾Subtype.val
  let q : (P : Type u) ⟶ (A : Type u) := ↾fun p ↦ ⟨p.1.2, p.2⟩
  let iA : (A : Type u) ⟶ κ := ↾Subtype.val
  have hpb : IsPullback iP q π₂ iA := by
    refine IsPullback.of_isLimit ((PullbackCone.isLimitEquivBijective
      (PullbackCone.mk iP q (by ext p; rfl))).symm ⟨?_, ?_⟩)
    · intro p₁ p₂ h
      exact Subtype.ext (congrArg (fun t ↦ t.1.1) h)
    · rintro ⟨⟨⟨x, k⟩, ⟨k', hk'⟩⟩, hEq⟩
      dsimp [π₂, iA] at hEq
      subst hEq
      exact ⟨⟨(x, k), hk'⟩, rfl⟩
  have hmono : Mono iA := (mono_iff_injective iA).mpr Subtype.val_injective
  have hFpb := hinv hpb (Or.inr hmono)
  have hbij := (PullbackCone.isLimitEquivBijective hFpb.cone).toFun hFpb.isLimit
  obtain ⟨c, hc⟩ := hbij.2 ⟨⟨a, b⟩, hb.symm⟩
  refine ⟨P, ⟨c, congrArg (fun t ↦ t.1.1) hc⟩, fun x hsub ↦ ?_⟩
  have hne : ∃ k : κ, k ∉ A := by
    by_contra hall
    push Not at hall
    exact hA_ne (Set.eq_univ_of_forall hall)
  obtain ⟨k, hk⟩ := hne
  exact hk (hsub (a := (x, k)) ⟨rfl, trivial⟩)

/-- Proposition 3.8, `(2) ⇒ (1)` for binary-product-preserving functors: if `F` preserves binary
products and satisfies condition `(2)` for `κ`, then `F` is elementwise `κ`-bounded. -/
theorem isElementwiseKBounded_of_preservesBinaryProducts {F : Type u ⥤ Type u}
    [PreservesLimitsOfShape (Discrete WalkingPair) F] {κ : Type u} (hκ : 2 ≤ Cardinal.mk κ)
    (hprop : ∀ a : F.obj κ, ∃ A : Set κ, A ≠ Set.univ ∧ memFunctorImage F A a) :
    IsElementwiseKBounded F (fun _ ↦ κ) := by
  refine ⟨fun _ ↦ hκ, fun X a ↦ ?_⟩
  let π₁ : (X × κ) ⟶ X := ↾Prod.fst
  let π₂ : (X × κ) ⟶ κ := ↾Prod.snd
  obtain ⟨A, hA_ne, b, hb⟩ := hprop (F.map π₂ a)
  have hlimA : IsLimit (BinaryFan.mk (F.map (↾(Prod.fst : X × A → X)))
      (F.map (↾(Prod.snd : X × A → A)))) :=
    mapIsLimitOfPreservesOfIsLimit F _ _ (Types.binaryProductLimit X A)
  let s : BinaryFan (F.obj X) (F.obj A) :=
    BinaryFan.mk (↾fun _ : PUnit.{u + 1} ↦ F.map π₁ a) (↾fun _ : PUnit.{u + 1} ↦ b)
  let c : F.obj (X × A) := hlimA.lift s PUnit.unit
  have hc1 : F.map (↾(Prod.fst : X × A → X)) c = F.map π₁ a :=
    congr_hom (hlimA.fac s ⟨WalkingPair.left⟩) PUnit.unit
  have hc2 : F.map (↾(Prod.snd : X × A → A)) c = b :=
    congr_hom (hlimA.fac s ⟨WalkingPair.right⟩) PUnit.unit
  let iA : (A : Type u) ⟶ κ := ↾Subtype.val
  let j : (X × A) ⟶ (X × κ) := ↾fun p ↦ (p.1, p.2.1)
  have hlimK : IsLimit (BinaryFan.mk (F.map π₁) (F.map π₂)) :=
    mapIsLimitOfPreservesOfIsLimit F _ _ (Types.binaryProductLimit X κ)
  have hEq : F.map j c = a := by
    let l₁ : PUnit.{u + 1} ⟶ F.obj (X × κ) := ↾fun _ ↦ F.map j c
    let l₂ : PUnit.{u + 1} ⟶ F.obj (X × κ) := ↾fun _ ↦ a
    have hhom : l₁ = l₂ := hlimK.hom_ext fun w ↦ by
      rcases w with ⟨_ | _⟩
      · ext _
        change F.map π₁ (F.map j c) = F.map π₁ a
        rw [← ConcreteCategory.comp_apply, ← F.map_comp]
        exact hc1
      · ext _
        change F.map π₂ (F.map j c) = F.map π₂ a
        have hcomp : j ≫ π₂ = (↾(Prod.snd : X × A → A)) ≫ iA := by ext p; rfl
        rw [← ConcreteCategory.comp_apply, ← F.map_comp, hcomp, F.map_comp,
          ConcreteCategory.comp_apply, hc2, hb]
    exact congr_hom hhom PUnit.unit
  let P : Set (X × κ) := Prod.snd ⁻¹' A
  let g : (X × A) ⟶ (P : Type u) := ↾fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
  refine ⟨P, ⟨F.map g c, ?_⟩, fun x hsub ↦ ?_⟩
  · have hgj : g ≫ ↾(Subtype.val : P → X × κ) = j := typeHom_ext fun _ ↦ rfl
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, hgj, hEq]
  · have hne : ∃ k : κ, k ∉ A := by
      by_contra hall
      push Not at hall
      exact hA_ne (Set.eq_univ_of_forall hall)
    obtain ⟨k, hk⟩ := hne
    exact hk (hsub (a := (x, k)) ⟨rfl, trivial⟩)

/-! ### Lemma 3.10 (`p:40`) and Lemma 3.11 (`p:37`) -/

/-- The supremum relation `⋁ { (F ρ₁)° · F f | e · f° = ∇_X }` appearing in Lemmas 3.10 and 3.11. -/
def codiagFactorUnion (F : Type u ⥤ Type u) {X Y : Type u} (e : Y ⟶ X) :
    SetRel (F.obj Y) (F.obj X) :=
  ⋃ (f : Y ⟶ (X ⊕ X))
    (_ : (Function.graph f).inv ○ Function.graph e = Function.graph (codiag X)),
    Function.graph (F.map f) ○ (Function.graph (F.map (inlHom X))).inv

lemma mem_codiagFactorUnion {F : Type u ⥤ Type u} {X Y : Type u} {e : Y ⟶ X}
    {b : F.obj Y} {a : F.obj X} :
    b ~[codiagFactorUnion F e] a ↔
      ∃ f : Y ⟶ (X ⊕ X),
        (Function.graph f).inv ○ Function.graph e = Function.graph (codiag X) ∧
        F.map f b = F.map (inlHom X) a := by
  simp only [codiagFactorUnion, Set.mem_iUnion, SetRel.mem_comp, SetRel.mem_inv,
    Function.mem_graph, exists_prop]
  constructor
  · rintro ⟨f, hfac, u, rfl, hu⟩
    exact ⟨f, hfac, hu.symm⟩
  · rintro ⟨f, hfac, hEq⟩
    exact ⟨f, hfac, F.map f b, rfl, hEq.symm⟩

/-- Lemma 3.10 (`p:40`): For every map `e : Y → X`,
`⋁ { (F ρ₁)° · F f | e · f° = ∇_X } ≤ F e`. -/
theorem codiagFactorUnion_subset_graph (F : Type u ⥤ Type u) {X Y : Type u} (e : Y ⟶ X) :
    codiagFactorUnion F e ⊆ Function.graph (F.map e) := by
  rintro ⟨b, a⟩ hba
  rw [mem_codiagFactorUnion] at hba
  obtain ⟨f, hfac, hEq⟩ := hba
  have hbarr : (Function.graph (F.map f)).inv ○ Function.graph (F.map e) =
      Function.graph (F.map (codiag X)) := by
    rw [← barrRel_graph F (codiag X), barrRel_eq_of_factorization F hfac.symm]
  have hmem : F.map (inlHom X) a ~[(Function.graph (F.map f)).inv ○ Function.graph (F.map e)]
      F.map e b := ⟨b, hEq, rfl⟩
  rw [hbarr, Function.mem_graph, ← ConcreteCategory.comp_apply, ← F.map_comp, inlHom_comp_codiag,
    F.map_id] at hmem
  exact hmem.symm

/-- Lemma 3.11, `(1) ⇒ (2)` (`p:35` ⇒ `p:36`): Every elementwise bounded functor admits, for
every set `X`, a surjection `e : Y ↠ X` satisfying eq. `(p:39)`. -/
theorem exists_surjection_codiagFactorUnion_eq_of_isElementwiseBounded {F : Type u ⥤ Type u}
    (hF : IsElementwiseBounded F) (X : Type u) :
    ∃ (Y : Type u) (e : Y ⟶ X),
      Function.Surjective e ∧ Function.graph (F.map e) = codiagFactorUnion F e := by
  obtain ⟨K, hKcard, hKbdd⟩ := hF
  have hKne : ∀ Z : Type u, Nonempty (K Z) := fun Z ↦ by
    have hlt : 0 < Cardinal.mk (K Z) := lt_of_lt_of_le (by norm_num) (hKcard Z)
    exact Cardinal.mk_ne_zero_iff.mp hlt.ne'
  have hKnontriv : Nontrivial (K X) := by
    have hlt : 1 < Cardinal.mk (K X) := lt_of_lt_of_le (by norm_num) (hKcard X)
    exact Cardinal.one_lt_iff_nontrivial.mp hlt
  let π₁ : (X × K X) ⟶ X := ↾Prod.fst
  have hπ₁_surj : Function.Surjective π₁ := fun x ↦ ⟨(x, (hKne X).some), rfl⟩
  refine ⟨X × K X, π₁, hπ₁_surj, Set.Subset.antisymm ?_ (codiagFactorUnion_subset_graph F π₁)⟩
  rintro ⟨a, x₀⟩ hax₀
  rw [Function.mem_graph] at hax₀
  subst hax₀
  rw [mem_codiagFactorUnion]
  obtain ⟨A, hAa, hAnot⟩ := hKbdd X a
  have hex2 : ∀ x : X, ∃ k₂ : K X, (x, k₂) ∉ A := by
    intro x
    by_contra hall
    push Not at hall
    exact hAnot x (fun p hp ↦ by rcases p with ⟨x', k⟩; rcases hp with ⟨rfl, _⟩; exact hall k)
  choose k₂ hk₂ using hex2
  have hex1 : ∀ x : X, ∃ k₁ : K X, k₁ ≠ k₂ x := fun x ↦ exists_ne (k₂ x)
  choose k₁ hk₁ using hex1
  classical
  let A' : Set (X × K X) := A ∪ {p | p.2 = k₁ p.1}
  have hA'a : memFunctorImage F A' a := memFunctorImage_mono F Set.subset_union_left hAa
  obtain ⟨u, hu⟩ := hA'a
  let f : (X × K X) ⟶ (X ⊕ X) := ↾fun p ↦ if p ∈ A' then Sum.inl p.1 else Sum.inr p.1
  refine ⟨f, ?_, ?_⟩
  · ext ⟨w, x⟩
    simp only [SetRel.mem_comp, SetRel.mem_inv, Function.mem_graph, f, π₁]
    constructor
    · rintro ⟨⟨x', k⟩, h1, h2⟩
      dsimp at h1 h2
      subst h2
      split_ifs at h1 <;> rw [← h1] <;> rfl
    · intro hwx
      rcases w with x' | x'
      · change x' = x at hwx
        subst hwx
        refine ⟨(x', k₁ x'), ?_, rfl⟩
        have hmem : (x', k₁ x') ∈ A' := Or.inr rfl
        simp [hmem]
      · change x' = x at hwx
        subst hwx
        refine ⟨(x', k₂ x'), ?_, rfl⟩
        have hnotmem : (x', k₂ x') ∉ A' := by
          rintro (hA | hk)
          · exact hk₂ x' hA
          · exact hk₁ x' hk.symm
        simp [hnotmem]
  · have hcomm : (↾(Subtype.val : A' → X × K X)) ≫ f =
        (↾(Subtype.val : A' → X × K X)) ≫ π₁ ≫ inlHom X := by
      ext ⟨p, hp⟩
      change (if p ∈ A' then Sum.inl p.1 else Sum.inr p.1) = Sum.inl p.1
      simp [hp]
    rw [← hu, ← ConcreteCategory.comp_apply, ← F.map_comp, hcomm, F.map_comp, F.map_comp,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]

/-- Helper for Lemma 3.11 `(2) ⇒ (1)`: eq. `(p:39)` is preserved under precomposition with any
surjection `e' : Y ↠ Y_X`. -/
private lemma codiagFactorUnion_comp_surjective {F : Type u ⥤ Type u} {X Y Y' : Type u}
    {e : Y ⟶ X} {e' : Y' ⟶ Y} (he' : Function.Surjective e')
    (heq : Function.graph (F.map e) = codiagFactorUnion F e) :
    Function.graph (F.map (e' ≫ e)) = codiagFactorUnion F (e' ≫ e) := by
  apply Set.Subset.antisymm _ (codiagFactorUnion_subset_graph F (e' ≫ e))
  rintro ⟨b, a⟩ hba
  rw [Function.mem_graph] at hba
  have hmem : F.map e' b ~[Function.graph (F.map e)] a := by
    rw [Function.mem_graph, ← ConcreteCategory.comp_apply, ← F.map_comp]
    exact hba
  rw [heq, mem_codiagFactorUnion] at hmem
  obtain ⟨f, hfac, hEq⟩ := hmem
  rw [mem_codiagFactorUnion]
  refine ⟨e' ≫ f, ?_, ?_⟩
  · have h1 : (Function.graph (e' ≫ f)).inv ○ Function.graph (e' ≫ e) =
        (Function.graph f).inv ○ ((Function.graph e').inv ○ Function.graph e') ○
          Function.graph e := by
      have hc1 : ((e' ≫ f : Y' ⟶ X ⊕ X) : Y' → X ⊕ X) = (f : Y → X ⊕ X) ∘ (e' : Y' → Y) := rfl
      have hc2 : ((e' ≫ e : Y' ⟶ X) : Y' → X) = (e : Y → X) ∘ (e' : Y' → Y) := rfl
      rw [hc1, hc2, Function.graph_comp, Function.graph_comp, SetRel.inv_comp]
      simp [SetRel.comp_assoc]
    rw [h1, inv_comp_graph_eq_id_of_surjective he', SetRel.comp_id, hfac]
  · rw [F.map_comp, ConcreteCategory.comp_apply, hEq]

private lemma two_le_mk_of_ne {α : Type u} {a b : α} (h : a ≠ b) : 2 ≤ Cardinal.mk α := by
  have hinj : Function.Injective (fun x : ULift.{u} Bool ↦ if x.down then a else b) := by
    rintro ⟨b₁⟩ ⟨b₂⟩ hEq
    cases b₁ <;> cases b₂ <;> simp_all [h.symm]
  simpa using Cardinal.mk_le_of_injective hinj

/-- Lemma 3.11, `(2) ⇒ (1)` (`p:36` ⇒ `p:35`): If `F` preserves inverse images and every `X`
admits a surjection `e : Y_X ↠ X` satisfying eq. `(p:39)`, then `F` is elementwise bounded. -/
theorem isElementwiseBounded_of_exists_surjection_codiagFactorUnion_eq {F : Type u ⥤ Type u}
    (hinv : PreservesInverseImages F)
    (hsurj : ∀ X : Type u, ∃ (Y : Type u) (e : Y ⟶ X),
      Function.Surjective e ∧ Function.graph (F.map e) = codiagFactorUnion F e) :
    IsElementwiseBounded F := by
  choose Y_of e_of he_surj he_eq using hsurj
  classical
  let K : Type u → Type u := fun X ↦ Y_of X ⊕ ULift.{u} Bool
  refine ⟨K, fun X ↦ two_le_mk_of_ne (a := (Sum.inr ⟨false⟩ : K X)) (b := Sum.inr ⟨true⟩)
    (fun h ↦ by cases h), fun X a ↦ ?_⟩
  · by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      obtain ⟨y₀, _⟩ := he_surj X x₀
      let p : K X ⟶ Y_of X := ↾Sum.elim id (fun _ ↦ y₀)
      have hp_surj : Function.Surjective p := fun y ↦ ⟨Sum.inl y, rfl⟩
      let e₁ : K X ⟶ X := p ≫ e_of X
      have he₁_surj : Function.Surjective e₁ := (he_surj X).comp hp_surj
      have he₁_eq : Function.graph (F.map e₁) = codiagFactorUnion F e₁ :=
        codiagFactorUnion_comp_surjective hp_surj (he_eq X)
      choose y₀ hy₀ using he₁_surj
      let e' : (X × K X) ⟶ K X := ↾fun p ↦ if e₁ p.2 = p.1 then p.2 else y₀ p.1
      have he'_surj : Function.Surjective e' := fun k ↦ ⟨(e₁ k, k), by simp [e']⟩
      let π₁ : (X × K X) ⟶ X := ↾Prod.fst
      have hcomp : e' ≫ e₁ = π₁ := by
        ext ⟨x, k⟩
        change e₁ (if e₁ k = x then k else y₀ x) = x
        split_ifs with h
        · exact h
        · exact hy₀ x
      have hπ₁_eq : Function.graph (F.map π₁) = codiagFactorUnion F π₁ := by
        rw [← hcomp]
        exact codiagFactorUnion_comp_surjective he'_surj he₁_eq
      have hmem : a ~[Function.graph (F.map π₁)] F.map π₁ a := rfl
      rw [hπ₁_eq, mem_codiagFactorUnion] at hmem
      obtain ⟨f, hfac, hEq⟩ := hmem
      let A : Set (X × K X) := f ⁻¹' Set.range Sum.inl
      let iA : (A : Type u) ⟶ (X × K X) := ↾Subtype.val
      let q : (A : Type u) ⟶ X := ↾fun p ↦ p.2.choose
      have hq_spec : ∀ p : A, Sum.inl (q p) = f p.1 := fun p ↦ p.2.choose_spec
      have hpb : IsPullback iA q f (inlHom X) := by
        refine IsPullback.of_isLimit ((PullbackCone.isLimitEquivBijective
          (PullbackCone.mk iA q (by ext p; exact (hq_spec p).symm))).symm ⟨?_, ?_⟩)
        · intro p₁ p₂ h
          exact Subtype.ext (congrArg (fun t ↦ t.1.1) h)
        · rintro ⟨⟨p, x⟩, hpx⟩
          rw [inlHom_apply] at hpx
          refine ⟨⟨p, ⟨x, hpx.symm⟩⟩, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · exact Sum.inl.inj ((hq_spec ⟨p, ⟨x, hpx.symm⟩⟩).trans hpx)
      have hmono : Mono (inlHom X) := (mono_iff_injective (inlHom X)).mpr (inlHom_injective X)
      have hFpb := hinv hpb (Or.inr hmono)
      have hbij := (PullbackCone.isLimitEquivBijective hFpb.cone).toFun hFpb.isLimit
      obtain ⟨c, hc⟩ := hbij.2 ⟨⟨a, F.map π₁ a⟩, hEq⟩
      refine ⟨A, ⟨c, congrArg (fun t ↦ t.1.1) hc⟩, fun x hsub ↦ ?_⟩
      have hmem_inr : Sum.inr x ~[Function.graph (codiag X)] x := rfl
      rw [← hfac] at hmem_inr
      obtain ⟨⟨x', k⟩, h1, h2⟩ := hmem_inr
      rw [SetRel.mem_inv, Function.mem_graph] at h1
      rw [Function.mem_graph] at h2
      dsimp [π₁] at h2
      subst h2
      have hA_mem : (x', k) ∈ A := hsub ⟨rfl, trivial⟩
      obtain ⟨x'', hx''⟩ := hA_mem
      exact absurd (hx''.trans h1) (by simp)
    · have hEmp : IsEmpty X := not_nonempty_iff.mp hX
      let U : Set (X × K X) := Set.univ
      refine ⟨U, ?_, fun x ↦ (hEmp.false x).elim⟩
      let e : (X × K X) ⟶ (U : Type u) := ↾fun p ↦ ⟨p, trivial⟩
      let iU : (U : Type u) ⟶ (X × K X) := ↾Subtype.val
      refine ⟨F.map e a, ?_⟩
      change F.map iU (F.map e a) = a
      rw [← ConcreteCategory.comp_apply, ← F.map_comp]
      have hid : e ≫ iU = 𝟙 _ := typeHom_ext fun _ ↦ rfl
      rw [hid, F.map_id]
      rfl

/-! ### Theorem 3.12 (`p:13`): Main Uniqueness Theorem -/

/-- Every relational extension of an elementwise bounded set functor is locally monotone
(core step of Theorem 3.12 / `p:13`). -/
theorem isLocallyMonotone_of_isElementwiseBounded {F : Type u ⥤ Type u}
    (hF : IsElementwiseBounded F) (E : RelExtension F) : E.IsLocallyMonotone := by
  rw [RelExtension.isLocallyMonotone_iff_codiag]
  intro X
  obtain ⟨Y, e, he_surj, he_eq⟩ :=
    exists_surjection_codiagFactorUnion_eq_of_isElementwiseBounded hF X
  rintro ⟨a, c⟩ hac
  rw [Function.mem_graph] at hac
  subst hac
  have h1 : E.mapRel (Function.graph e).inv ○ Function.graph (F.map e) = SetRel.id := by
    rw [← E.mapRel_graph, ← E.mapRel_comp, inv_comp_graph_eq_id_of_surjective he_surj, E.mapRel_id]
  have hid : a ~[SetRel.id] a := rfl
  rw [← h1] at hid
  obtain ⟨b, hab, hba⟩ := hid
  rw [he_eq, mem_codiagFactorUnion] at hba
  obtain ⟨f, hfac, hEq⟩ := hba
  have hfac_inv : (Function.graph e).inv ○ Function.graph f = (Function.graph (codiag X)).inv := by
    have h := congrArg SetRel.inv hfac
    simpa [SetRel.inv_comp] using h
  have hE : E.mapRel (Function.graph e).inv ○ Function.graph (F.map f) =
      E.mapRel (Function.graph (codiag X)).inv := by
    rw [← E.mapRel_graph, ← E.mapRel_comp, hfac_inv]
  rw [← hE]
  exact ⟨b, hab, hEq⟩

/-- Theorem 3.12 (`p:13`), existence: An elementwise bounded functor admits an extension if and
only if it preserves weak pullbacks. -/
theorem exists_relExtension_iff_of_isElementwiseBounded {F : Type u ⥤ Type u}
    (hF : IsElementwiseBounded F) :
    Nonempty (RelExtension F) ↔ PreservesWeakPullbacks F := by
  constructor
  · rintro ⟨E⟩
    exact (exists_locallyMonotone_relExtension_iff F).mp
      ⟨E, isLocallyMonotone_of_isElementwiseBounded hF E⟩
  · intro hwp
    exact ⟨barrExtension F hwp⟩

/-- Theorem 3.12 (`p:13`), uniqueness: If `F` is elementwise bounded and preserves weak pullbacks,
then every relational extension of `F` equals its Barr extension. -/
theorem eq_barrExtension_of_isElementwiseBounded {F : Type u ⥤ Type u}
    (hF : IsElementwiseBounded F) (hwp : PreservesWeakPullbacks F) (E : RelExtension F) :
    E = barrExtension F hwp :=
  eq_barrExtension_of_isLocallyMonotone hwp (isLocallyMonotone_of_isElementwiseBounded hF E)

/-- Theorem 3.12 (`p:13`), Kleisli distributive law form: An elementwise bounded functor admits a
Kleisli distributive law over the powerset monad iff it preserves weak pullbacks, and in that case
the distributive law is unique (the power law inducing the Barr extension). -/
theorem exists_kleisliLaw_iff_of_isElementwiseBounded {F : Type u ⥤ Type u}
    (hF : IsElementwiseBounded F) :
    Nonempty (KleisliLaw F powersetMonad.{u}) ↔ PreservesWeakPullbacks F := by
  rw [← (relExtensionEquivKleisliLaw F).nonempty_congr]
  exact exists_relExtension_iff_of_isElementwiseBounded hF

/-- Theorem 3.12 (`p:13`), uniqueness of Kleisli distributive laws over the powerset monad. -/
theorem eq_powerLaw_of_isElementwiseBounded {F : Type u ⥤ Type u}
    (hF : IsElementwiseBounded F) (hwp : PreservesWeakPullbacks F)
    (σ : KleisliLaw F powersetMonad.{u}) :
    σ = kleisliLawOfRelExtension (barrExtension F hwp) := by
  have hE := eq_barrExtension_of_isElementwiseBounded hF hwp (relExtensionOfKleisliLaw σ)
  calc
    σ = kleisliLawOfRelExtension (relExtensionOfKleisliLaw σ) :=
          ((relExtensionEquivKleisliLaw F).apply_symm_apply σ).symm
    _ = kleisliLawOfRelExtension (barrExtension F hwp) := by rw [hE]

/-! ### Accessibility Characterization (eq. `(1)` / `p:7`) and Corollary 3.13 -/

/-- Section 2, eq. `(1)` (`p:7`): For a regular cardinal `κ`, a set functor `F : Type u ⥤ Type u`
is `κ`-accessible (`Functor.IsCardinalAccessible F κ`) if and only if for every `X`,
`F X = ⋃ { F i_A [F A] | |A| < κ }`. -/
theorem isCardinalAccessible_iff_memFunctorImage (F : Type u ⥤ Type u) (κ : Cardinal.{u})
    [Fact κ.IsRegular] :
    F.IsCardinalAccessible κ ↔
      ∀ (X : Type u) (a : F.obj X),
        ∃ A : Set X, HasCardinalLT A κ ∧ memFunctorImage F A a := by
  have hκ_inf : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  constructor
  · intro _ X a
    have : PreservesColimitsOfShape (HasCardinalLT.Set X κ) F :=
      F.preservesColimitsOfShape_of_isCardinalAccessible κ (HasCardinalLT.Set X κ)
    have hc : IsColimit (F.mapCocone (HasCardinalLT.Set.cocone X κ)) :=
      isColimitOfPreserves F (HasCardinalLT.Set.isColimitCocone X κ hκ_inf)
    obtain ⟨⟨A, hA⟩, u, hu⟩ := Types.jointly_surjective_of_isColimit hc a
    exact ⟨A, hA, u, hu⟩
  · intro hcover
    refine ⟨fun J _ _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
    have : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    refine Types.FilteredColimit.isColimitOf' _ _ (fun a ↦ ?_) (fun j u₁ u₂ hu ↦ ?_)
    · obtain ⟨A, hA, v, rfl⟩ := hcover c.pt a
      have : IsCardinalPresentable (A : Type u) κ := hA.isCardinalPresentable
      have : PreservesColimitsOfShape J (coyoneda.obj (Opposite.op (A : Type u))) :=
        preservesColimitsOfShape_of_isCardinalPresentable (A : Type u) κ J
      have hpres := isColimitOfPreserves (coyoneda.obj (Opposite.op (A : Type u))) hc
      obtain ⟨j, g, hg⟩ := Types.jointly_surjective_of_isColimit hpres
        (↾(Subtype.val : A → c.pt))
      refine ⟨j, F.map g v, ?_⟩
      change F.map (↾(Subtype.val : A → c.pt)) v = F.map (c.ι.app j) (F.map g v)
      rw [← ConcreteCategory.comp_apply, ← F.map_comp]
      exact (congr_hom (congrArg F.map hg) v).symm
    · by_cases hX : Nonempty c.pt
      · obtain ⟨x₀⟩ := hX
        obtain ⟨k₀, y₀, _⟩ := Types.jointly_surjective_of_isColimit hc x₀
        let l := IsFiltered.max j k₀
        let mj : j ⟶ l := IsFiltered.leftToMax j k₀
        let mk : k₀ ⟶ l := IsFiltered.rightToMax j k₀
        let dl : D.obj l := D.map mk y₀
        let u₁' : F.obj (D.obj l) := F.map (D.map mj) u₁
        let u₂' : F.obj (D.obj l) := F.map (D.map mj) u₂
        have hu' : F.map (c.ι.app l) u₁' = F.map (c.ι.app l) u₂' := by
          dsimp [u₁', u₂']
          rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
            ← F.map_comp, c.w mj]
          exact hu
        obtain ⟨A₁, hA₁, v₁, hv₁⟩ := hcover (D.obj l) u₁'
        obtain ⟨A₂, hA₂, v₂, hv₂⟩ := hcover (D.obj l) u₂'
        let A : Set (D.obj l) := A₁ ∪ A₂ ∪ {dl}
        have hA_lt : HasCardinalLT A κ :=
          hasCardinalLT_union hκ_inf (hasCardinalLT_union hκ_inf hA₁ hA₂)
            (hasCardinalLT_of_finite _ _ hκ_inf)
        have hA_ne : Nonempty A := ⟨⟨dl, Or.inr rfl⟩⟩
        obtain ⟨w₁, hw₁⟩ := memFunctorImage_mono F
          (Set.subset_union_left.trans Set.subset_union_left) ⟨v₁, hv₁⟩
        obtain ⟨w₂, hw₂⟩ := memFunctorImage_mono F
          (Set.subset_union_right.trans Set.subset_union_left) ⟨v₂, hv₂⟩
        let iA : (A : Type u) ⟶ D.obj l := ↾Subtype.val
        let B : Set c.pt := c.ι.app l '' A
        let e : (A : Type u) ⟶ (B : Type u) := ↾fun x ↦ ⟨c.ι.app l x.1, ⟨x.1, x.2, rfl⟩⟩
        let iB : (B : Type u) ⟶ c.pt := ↾Subtype.val
        have hfac : iA ≫ c.ι.app l = e ≫ iB := by ext x; rfl
        have hB_ne : Nonempty B := ⟨e hA_ne.some⟩
        classical
        let rB : c.pt ⟶ (B : Type u) :=
          ↾fun y ↦ if h : y ∈ B then ⟨y, h⟩ else hB_ne.some
        have hiB_rB : iB ≫ rB = 𝟙 (B : Type u) :=
          typeHom_ext fun ⟨y, hy⟩ ↦ Subtype.ext (by simp [iB, rB, hy])
        have hFw : F.map e w₁ = F.map e w₂ := by
          have h1 : F.map (e ≫ iB) w₁ = F.map (e ≫ iB) w₂ := by
            rw [← hfac, F.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
              hw₁, hw₂, hu']
          have h2 := congrArg (F.map rB) h1
          rw [F.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
            ← ConcreteCategory.comp_apply (F.map iB), ← ConcreteCategory.comp_apply (F.map iB),
            ← F.map_comp, hiB_rB, F.map_id] at h2
          exact h2
        let P : Type u := { p : A × A // e p.1 = e p.2 }
        have hP_lt : HasCardinalLT P κ := by
          have hAA : HasCardinalLT (A × A) κ := hasCardinalLT_prod hκ_inf hA_lt hA_lt
          exact hAA.of_injective Subtype.val Subtype.val_injective
        have hex_pair : ∀ p : P, ∃ (k : J) (f : l ⟶ k),
            D.map f p.1.1.1 = D.map f p.1.2.1 := fun p ↦ by
          have heq : c.ι.app l p.1.1.1 = c.ι.app l p.1.2.1 := congrArg Subtype.val p.2
          exact (Types.FilteredColimit.isColimit_eq_iff' hc _ _).mp heq
        choose kp fp hfp using hex_pair
        let m₀ : J := IsCardinalFiltered.max kp hP_lt
        let φ : P → (l ⟶ m₀) := fun p ↦ fp p ≫ IsCardinalFiltered.toMax kp hP_lt p
        let m : J := IsCardinalFiltered.coeq φ hP_lt
        let f : l ⟶ m := IsCardinalFiltered.toCoeq φ hP_lt
        have hf_eq : ∀ p : P, D.map f p.1.1.1 = D.map f p.1.2.1 := fun p ↦ by
          have hcoeq : φ p ≫ IsCardinalFiltered.coeqHom φ hP_lt = f :=
            IsCardinalFiltered.coeq_condition φ hP_lt p
          rw [← hcoeq]
          dsimp only [φ]
          rw [Category.assoc, D.map_comp, ConcreteCategory.comp_apply,
            ConcreteCategory.comp_apply, hfp p]
        have he_surj : Function.Surjective e := fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩
        let hmap : (B : Type u) ⟶ D.obj m :=
          ↾fun b ↦ D.map f (Function.surjInv he_surj b).1
        have htri : e ≫ hmap = iA ≫ D.map f := by
          ext a
          change D.map f (Function.surjInv he_surj (e a)).1 = D.map f a.1
          exact hf_eq ⟨(Function.surjInv he_surj (e a), a), Function.surjInv_eq he_surj (e a)⟩
        refine ⟨m, mj ≫ f, ?_⟩
        change F.map (D.map (mj ≫ f)) u₁ = F.map (D.map (mj ≫ f)) u₂
        rw [D.map_comp, F.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        change F.map (D.map f) u₁' = F.map (D.map f) u₂'
        rw [← hw₁, ← hw₂, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← F.map_comp, ← htri, F.map_comp, ConcreteCategory.comp_apply,
          ConcreteCategory.comp_apply, hFw]
      · have hEpt : IsEmpty c.pt := not_nonempty_iff.mp hX
        have hED : IsEmpty (D.obj j) := ⟨fun x ↦ hEpt.false (c.ι.app j x)⟩
        have hbij : Function.Bijective (c.ι.app j) :=
          ⟨fun x ↦ (hED.false x).elim, fun y ↦ (hEpt.false y).elim⟩
        have : IsIso (c.ι.app j) := (isIso_iff_bijective (c.ι.app j)).mpr hbij
        have hinj : Function.Injective (F.map (c.ι.app j)) :=
          (mono_iff_injective (F.map (c.ι.app j))).mp inferInstance
        refine ⟨j, 𝟙 j, ?_⟩
        rw [(D ⋙ F).map_id]
        exact hinj hu

/-- Example 3.7(5): Every `λ`-accessible functor is elementwise `λ.out`-bounded. -/
theorem isElementwiseKBounded_of_isCardinalAccessible (F : Type u ⥤ Type u) (κ : Cardinal.{u})
    [Fact κ.IsRegular] [F.IsCardinalAccessible κ] :
    IsElementwiseKBounded F (fun _ ↦ κ.out) := by
  have hκ_inf : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  refine ⟨fun _ ↦ ?_, fun X a ↦ ?_⟩
  · rw [Cardinal.mk_out]
    exact le_trans (by simp) hκ_inf
  · obtain ⟨A, hA, ha⟩ := (isCardinalAccessible_iff_memFunctorImage F κ).mp inferInstance _ a
    refine ⟨A, ha, fun x hsub ↦ ?_⟩
    have hinj : Function.Injective (fun k : κ.out ↦ (⟨(x, k), hsub ⟨rfl, trivial⟩⟩ : A)) :=
      fun _ _ h ↦ congrArg (fun p : A ↦ p.1.2) h
    have hle : κ ≤ Cardinal.mk A :=
      (Cardinal.mk_out κ).symm.trans_le (Cardinal.mk_le_of_injective hinj)
    exact not_lt_of_ge hle ((hasCardinalLT_iff_cardinal_mk_lt _ _).mp hA)

/-- Every accessible set functor is elementwise bounded. -/
theorem isElementwiseBounded_of_isAccessible (F : Type u ⥤ Type u) [Functor.IsAccessible.{u} F] :
    IsElementwiseBounded F := by
  obtain ⟨κ, hreg, hacc⟩ := Functor.IsAccessible.exists_cardinal (F := F)
  have := hreg
  have := hacc
  exact ⟨fun _ ↦ κ.out, isElementwiseKBounded_of_isCardinalAccessible F κ⟩

/-- Example 3.7(4): Every set functor preserving binary coproducts is elementwise `2`-bounded. -/
theorem isElementwiseKBounded_two_of_preservesBinaryCoproducts (F : Type u ⥤ Type u)
    [PreservesColimitsOfShape (Discrete WalkingPair) F] :
    IsElementwiseKBounded F (fun _ ↦ ULift.{u} Bool) := by
  refine ⟨fun _ ↦ two_le_mk_of_ne (a := (⟨false⟩ : ULift.{u} Bool)) (b := ⟨true⟩) (by simp),
    fun X a ↦ ?_⟩
  let e : (X ⊕ X) ⟶ (X × ULift.{u} Bool) :=
    ↾Sum.elim (fun x ↦ (x, ⟨false⟩)) (fun x ↦ (x, ⟨true⟩))
  let einv : (X × ULift.{u} Bool) ⟶ (X ⊕ X) :=
    ↾fun p ↦ if p.2.down then Sum.inr p.1 else Sum.inl p.1
  have he_einv : e ≫ einv = 𝟙 (X ⊕ X) := typeHom_ext fun x ↦ by cases x <;> rfl
  have heinv_e : einv ≫ e = 𝟙 (X × ULift.{u} Bool) :=
    typeHom_ext fun ⟨x, ⟨b⟩⟩ ↦ by cases b <;> rfl
  have hcolim : IsColimit (BinaryCofan.mk (F.map (inlHom X)) (F.map (inrHom X))) :=
    mapIsColimitOfPreservesOfIsColimit F _ _ (Types.binaryCoproductColimit X X)
  have hsurj : ∀ y : F.obj (X ⊕ X),
      y ∈ Set.range (F.map (inlHom X)) ∨ y ∈ Set.range (F.map (inrHom X)) := by
    intro y
    have h1 := Types.jointly_surjective_of_isColimit hcolim y
    obtain ⟨⟨_ | _⟩, u, hu⟩ := h1
    · exact Or.inl ⟨u, hu⟩
    · exact Or.inr ⟨u, hu⟩
  rcases hsurj (F.map einv a) with ⟨u, hu⟩ | ⟨u, hu⟩
  · let A : Set (X × ULift.{u} Bool) := {p | p.2 = ⟨false⟩}
    let g : X ⟶ (A : Type u) := ↾fun x ↦ ⟨(x, ⟨false⟩), rfl⟩
    refine ⟨A, ⟨F.map g u, ?_⟩, fun x hsub ↦ ?_⟩
    · have hge : g ≫ ↾(Subtype.val : A → X × ULift.{u} Bool) = inlHom X ≫ e :=
        typeHom_ext fun _ ↦ rfl
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, hge, F.map_comp,
        ConcreteCategory.comp_apply, hu, ← ConcreteCategory.comp_apply, ← F.map_comp,
        heinv_e, F.map_id]
      rfl
    · have hmem : (x, ⟨true⟩) ∈ A := hsub ⟨rfl, trivial⟩
      exact absurd hmem (by simp [A])
  · let A : Set (X × ULift.{u} Bool) := {p | p.2 = ⟨true⟩}
    let g : X ⟶ (A : Type u) := ↾fun x ↦ ⟨(x, ⟨true⟩), rfl⟩
    refine ⟨A, ⟨F.map g u, ?_⟩, fun x hsub ↦ ?_⟩
    · have hge : g ≫ ↾(Subtype.val : A → X × ULift.{u} Bool) = inrHom X ≫ e :=
        typeHom_ext fun _ ↦ rfl
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, hge, F.map_comp,
        ConcreteCategory.comp_apply, hu, ← ConcreteCategory.comp_apply, ← F.map_comp,
        heinv_e, F.map_id]
      rfl
    · have hmem : (x, ⟨false⟩) ∈ A := hsub ⟨rfl, trivial⟩
      exact absurd hmem (by simp [A])

/-- Every set functor preserving binary coproducts is elementwise bounded. -/
theorem isElementwiseBounded_of_preservesBinaryCoproducts (F : Type u ⥤ Type u)
    [PreservesColimitsOfShape (Discrete WalkingPair) F] :
    IsElementwiseBounded F :=
  ⟨fun _ ↦ ULift.{u} Bool, isElementwiseKBounded_two_of_preservesBinaryCoproducts F⟩

/-- Corollary 3.13: A set functor that is accessible or preserves binary coproducts admits an
extension if and only if it preserves weak pullbacks. -/
theorem exists_relExtension_iff_of_isAccessible_or_preservesBinaryCoproducts
    (F : Type u ⥤ Type u)
    (hF : Functor.IsAccessible.{u} F ∨ PreservesColimitsOfShape (Discrete WalkingPair) F) :
    Nonempty (RelExtension F) ↔ PreservesWeakPullbacks F := by
  have hb : IsElementwiseBounded F := by
    rcases hF with hacc | hcop
    · exact @isElementwiseBounded_of_isAccessible F hacc
    · exact @isElementwiseBounded_of_preservesBinaryCoproducts F hcop
  exact exists_relExtension_iff_of_isElementwiseBounded hb

/-- Corollary 3.13, uniqueness: For a functor that is accessible or preserves binary coproducts
and preserves weak pullbacks, the Barr extension is the unique extension. -/
theorem eq_barrExtension_of_isAccessible_or_preservesBinaryCoproducts
    (F : Type u ⥤ Type u)
    (hF : Functor.IsAccessible.{u} F ∨ PreservesColimitsOfShape (Discrete WalkingPair) F)
    (hwp : PreservesWeakPullbacks F) (E : RelExtension F) :
    E = barrExtension F hwp := by
  have hb : IsElementwiseBounded F := by
    rcases hF with hacc | hcop
    · exact @isElementwiseBounded_of_isAccessible F hacc
    · exact @isElementwiseBounded_of_preservesBinaryCoproducts F hcop
  exact eq_barrExtension_of_isElementwiseBounded hb hwp E

/-! ### Corollary 3.14: Monoid-Valued Functors (Gumm–Schröder) -/

/-- Every monoid-valued functor `M^{(-)}` is finitary (`ℵ₀`-accessible). -/
theorem monoidValuedFunctor_isCardinalAccessible_aleph0 (M : Type u) [AddCommMonoid M] :
    @Functor.IsCardinalAccessible _ _ _ _ (monoidValuedFunctor M) Cardinal.aleph0.{u}
      Cardinal.fact_isRegular_aleph0 := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  rw [isCardinalAccessible_iff_memFunctorImage]
  intro X (u : X →₀ M)
  let A : Set X := u.support
  have hA_fin : A.Finite := u.support.finite_toSet
  have hA_lt : HasCardinalLT A Cardinal.aleph0.{u} :=
    hasCardinalLT_of_finite A Cardinal.aleph0.{u} le_rfl
  refine ⟨A, hA_lt, ?_⟩
  classical
  let v : A →₀ M := Finsupp.onFinset (u.support.attach) (fun x ↦ u x.1)
    (fun x _ ↦ Finset.mem_attach _ x)
  refine ⟨v, ?_⟩
  change Finsupp.mapDomain Subtype.val v = u
  ext x
  by_cases hx : x ∈ u.support
  · change (Finsupp.mapDomain Subtype.val v) (Subtype.val (⟨x, hx⟩ : A)) = u x
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    simp [v]
  · have hnot : x ∉ Set.range (Subtype.val : A → X) := by
      rintro ⟨⟨y, hy⟩, rfl⟩
      exact hx hy
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]
    exact (Finsupp.notMem_support_iff.mp hx).symm

/-- Every monoid-valued functor `M^{(-)}` is accessible. -/
instance monoidValuedFunctor_isAccessible (M : Type u) [AddCommMonoid M] :
    Functor.IsAccessible.{u} (monoidValuedFunctor M) := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have := monoidValuedFunctor_isCardinalAccessible_aleph0 M
  exact Functor.isAccessible_of_isCardinalAccessible (monoidValuedFunctor M) Cardinal.aleph0.{u}

private lemma fin_sum_eq_zero_of_isPositive {M : Type u} [AddCommMonoid M]
    (hpos : IsPositiveMonoid M) {n : ℕ} {b : Fin n → M} (h : ∑ j, b j = 0) :
    ∀ j, b j = 0 := by
  induction n with
  | zero => intro j; exact Fin.elim0 j
  | succ k ih =>
    rw [Fin.sum_univ_succ] at h
    have ⟨h0, hrest⟩ := hpos _ _ h
    intro j
    refine Fin.cases h0 (fun i ↦ ih hrest i) j

private lemma refinement_two_fin {M : Type u} [AddCommMonoid M]
    (hpos : IsPositiveMonoid M) (href : IsRefinableMonoid M)
    {n : ℕ} (a₀ a₁ : M) (b : Fin n → M) (h : a₀ + a₁ = ∑ j, b j) :
    ∃ (c₀ c₁ : Fin n → M),
      (∑ j, c₀ j = a₀) ∧ (∑ j, c₁ j = a₁) ∧ (∀ j, c₀ j + c₁ j = b j) := by
  induction n generalizing a₀ a₁ with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
    obtain ⟨ha₀, ha₁⟩ := hpos _ _ h
    exact ⟨Fin.elim0, Fin.elim0, by simp [ha₀], by simp [ha₁], fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    rw [Fin.sum_univ_succ] at h
    obtain ⟨d₀₀, d₀₁, d₁₀, d₁₁, hrow0, hrow1, hcol0, hcol1⟩ := href a₀ a₁ (b 0) _ h
    obtain ⟨r₀, r₁, hr₀, hr₁, hrc⟩ := ih d₀₁ d₁₁ (fun i ↦ b i.succ) hcol1
    refine ⟨Fin.cons d₀₀ r₀, Fin.cons d₁₀ r₁, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simpa [hr₀] using hrow0
    · rw [Fin.sum_univ_succ]
      simpa [hr₁] using hrow1
    · intro j
      refine Fin.cases hcol0 (fun i ↦ hrc i) j

private lemma refinement_fin_fin {M : Type u} [AddCommMonoid M]
    (hpos : IsPositiveMonoid M) (href : IsRefinableMonoid M)
    {m n : ℕ} (a : Fin m → M) (b : Fin n → M) (h : ∑ i, a i = ∑ j, b j) :
    ∃ c : Fin m → Fin n → M,
      (∀ i, ∑ j, c i j = a i) ∧ (∀ j, ∑ i, c i j = b j) := by
  induction m generalizing b with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
    have hb0 := fin_sum_eq_zero_of_isPositive hpos h.symm
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ by simp [hb0 j]⟩
  | succ k ih =>
    rw [Fin.sum_univ_succ] at h
    obtain ⟨c₀, r, hc₀, hr, hcr⟩ := refinement_two_fin hpos href (a 0) (∑ i : Fin k, a i.succ) b h
    obtain ⟨c', hc'row, hc'col⟩ := ih (fun i ↦ a i.succ) r hr.symm
    refine ⟨Fin.cons c₀ c', ?_, ?_⟩
    · intro i
      refine Fin.cases hc₀ (fun i' ↦ hc'row i') i
    · intro j
      rw [Fin.sum_univ_succ]
      simpa [hc'col j] using hcr j

private lemma finsupp_finset_sum_apply {α M ι : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

private lemma finsupp_mapDomain_finset_sum {α β M ι : Type*} [AddCommMonoid M]
    (f : α → β) (s : Finset ι) (g : ι → α →₀ M) :
    Finsupp.mapDomain f (∑ i ∈ s, g i) = ∑ i ∈ s, Finsupp.mapDomain f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, Finsupp.mapDomain_add, ih]

private lemma finsupp_mapDomain_apply_eq_sum {α β M : Type*} [AddCommMonoid M] [DecidableEq β]
    (f : α → β) (u : α →₀ M) (b : β) :
    Finsupp.mapDomain f u b = ∑ a ∈ u.support with f a = b, u a := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Finsupp.single_apply]

/-- Gumm–Schröder characterization: `M^{(-)}` preserves weak pullbacks if and only if `M` is
positive and refinable. -/
theorem monoidValuedFunctor_preservesWeakPullbacks_iff (M : Type u) [AddCommMonoid M] :
    PreservesWeakPullbacks (monoidValuedFunctor M) ↔
      IsPositiveMonoid M ∧ IsRefinableMonoid M := by
  rw [preservesWeakPullbacks_iff]
  constructor
  · intro hwp
    constructor
    · intro a b hab
      let f : ULift.{u} (Fin 2) ⟶ PUnit.{u + 1} := ↾fun _ ↦ PUnit.unit
      let g : PEmpty.{u + 1} ⟶ PUnit.{u + 1} := ↾PEmpty.elim
      let u : ULift.{u} (Fin 2) →₀ M :=
        Finsupp.single ⟨0⟩ a + Finsupp.single ⟨1⟩ b
      let v : PEmpty.{u + 1} →₀ M := 0
      have huv : (monoidValuedFunctor M).map f u = (monoidValuedFunctor M).map g v := by
        change Finsupp.mapDomain f u = Finsupp.mapDomain g v
        simp [u, v, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← Finsupp.single_add, hab]
      obtain ⟨(w : Types.PullbackObj f g →₀ M), hw1, _⟩ := hwp f g u v huv
      have hEmp : IsEmpty (Types.PullbackObj f g) := ⟨fun p ↦ p.1.2.elim⟩
      have hw0 : w = 0 := by ext p; exact (hEmp.false p).elim
      have hu0 : u = 0 := by
        rw [← hw1, hw0]
        change Finsupp.mapDomain (fun p : Types.PullbackObj f g ↦ p.1.1)
          (0 : Types.PullbackObj f g →₀ M) = 0
        exact Finsupp.mapDomain_zero
      have h0 := Finsupp.ext_iff.mp hu0 ⟨0⟩
      have h1 := Finsupp.ext_iff.mp hu0 ⟨1⟩
      exact ⟨by simpa [u] using h0, by simpa [u] using h1⟩
    · intro a₁ a₂ b₁ b₂ hsum
      let f : ULift.{u} (Fin 2) ⟶ PUnit.{u + 1} := ↾fun _ ↦ PUnit.unit
      let u : ULift.{u} (Fin 2) →₀ M :=
        Finsupp.single ⟨0⟩ a₁ + Finsupp.single ⟨1⟩ a₂
      let v : ULift.{u} (Fin 2) →₀ M :=
        Finsupp.single ⟨0⟩ b₁ + Finsupp.single ⟨1⟩ b₂
      have huv : (monoidValuedFunctor M).map f u = (monoidValuedFunctor M).map f v := by
        change Finsupp.mapDomain f u = Finsupp.mapDomain f v
        simp [u, v, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← Finsupp.single_add, hsum]
      obtain ⟨(w : Types.PullbackObj f f →₀ M), hw1, hw2⟩ := hwp f f u v huv
      let mkP (i j : Fin 2) : Types.PullbackObj f f := ⟨(⟨i⟩, ⟨j⟩), rfl⟩
      let e : Types.PullbackObj f f ≃ Fin 2 × Fin 2 :=
        { toFun p := (p.1.1.down, p.1.2.down)
          invFun p := ⟨(⟨p.1⟩, ⟨p.2⟩), rfl⟩
          left_inv p := by rcases p with ⟨⟨⟨i⟩, ⟨j⟩⟩, h⟩; rfl
          right_inv p := by rcases p with ⟨i, j⟩; rfl }
      let : Fintype (Types.PullbackObj f f) := Fintype.ofEquiv _ e.symm
      classical
      have hrow_eq (i : Fin 2) :
          (Finsupp.mapDomain (fun p : Types.PullbackObj f f ↦ p.1.1) w) ⟨i⟩ =
            w (mkP i 0) + w (mkP i 1) := by
        rw [finsupp_mapDomain_apply_eq_sum]
        have htot : ∑ p : Types.PullbackObj f f, (if p.1.1 = ⟨i⟩ then w p else 0) =
            w (mkP i 0) + w (mkP i 1) := by
          rw [Fintype.sum_equiv e _ (fun p ↦ if p.1 = i then w (e.symm p) else 0) (fun p ↦ by
            rcases p with ⟨⟨⟨a⟩, ⟨b⟩⟩, _⟩; simp [e])]
          fin_cases i <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, e, mkP]
        rw [← htot, ← Finset.sum_filter]
        apply Finset.sum_subset (fun p hp ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩)
        intro p hp hnot
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hp hnot
        by_contra hw
        exact hnot hw hp.2
      have hcol_eq (j : Fin 2) :
          (Finsupp.mapDomain (fun p : Types.PullbackObj f f ↦ p.1.2) w) ⟨j⟩ =
            w (mkP 0 j) + w (mkP 1 j) := by
        rw [finsupp_mapDomain_apply_eq_sum]
        have htot : ∑ p : Types.PullbackObj f f, (if p.1.2 = ⟨j⟩ then w p else 0) =
            w (mkP 0 j) + w (mkP 1 j) := by
          rw [Fintype.sum_equiv e _ (fun p ↦ if p.2 = j then w (e.symm p) else 0) (fun p ↦ by
            rcases p with ⟨⟨⟨a⟩, ⟨b⟩⟩, _⟩; simp [e])]
          fin_cases j <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, e, mkP]
        rw [← htot, ← Finset.sum_filter]
        apply Finset.sum_subset (fun p hp ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩)
        intro p hp hnot
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hp hnot
        by_contra hw
        exact hnot hw hp.2
      refine ⟨w (mkP 0 0), w (mkP 0 1), w (mkP 1 0), w (mkP 1 1), ?_, ?_, ?_, ?_⟩
      · have h := Finsupp.ext_iff.mp hw1 ⟨0⟩
        change (Finsupp.mapDomain (fun p : Types.PullbackObj f f ↦ p.1.1) w) ⟨0⟩ = u ⟨0⟩ at h
        rw [hrow_eq 0] at h
        simpa [u] using h
      · have h := Finsupp.ext_iff.mp hw1 ⟨1⟩
        change (Finsupp.mapDomain (fun p : Types.PullbackObj f f ↦ p.1.1) w) ⟨1⟩ = u ⟨1⟩ at h
        rw [hrow_eq 1] at h
        simpa [u] using h
      · have h := Finsupp.ext_iff.mp hw2 ⟨0⟩
        change (Finsupp.mapDomain (fun p : Types.PullbackObj f f ↦ p.1.2) w) ⟨0⟩ = v ⟨0⟩ at h
        rw [hcol_eq 0] at h
        simpa [v] using h
      · have h := Finsupp.ext_iff.mp hw2 ⟨1⟩
        change (Finsupp.mapDomain (fun p : Types.PullbackObj f f ↦ p.1.2) w) ⟨1⟩ = v ⟨1⟩ at h
        rw [hcol_eq 1] at h
        simpa [v] using h
  · rintro ⟨hpos, href⟩ X Y Z f g (u : X →₀ M) (v : Y →₀ M) huv
    classical
    let S (z : Z) : Finset X := u.support.filter (fun x ↦ f x = z)
    let T (z : Z) : Finset Y := v.support.filter (fun y ↦ g y = z)
    have hfib : ∀ z : Z, ∑ x ∈ S z, u x = ∑ y ∈ T z, v y := fun z ↦ by
      have h := Finsupp.ext_iff.mp huv z
      change (Finsupp.mapDomain f u) z = (Finsupp.mapDomain g v) z at h
      rw [finsupp_mapDomain_apply_eq_sum, finsupp_mapDomain_apply_eq_sum] at h
      exact h
    have hex_c : ∀ z : Z, ∃ c : X → Y → M,
        (∀ x ∈ S z, ∑ y ∈ T z, c x y = u x) ∧
        (∀ y ∈ T z, ∑ x ∈ S z, c x y = v y) := fun z ↦ by
      let eS := (S z).equivFin
      let eT := (T z).equivFin
      have hsum : ∑ i : Fin (S z).card, u (eS.symm i).1 =
          ∑ j : Fin (T z).card, v (eT.symm j).1 := by
        calc
          ∑ i : Fin (S z).card, u (eS.symm i).1
            = ∑ x : S z, u x.1 := Fintype.sum_equiv eS.symm _ (fun x : S z ↦ u x.1) (fun _ ↦ rfl)
          _ = ∑ x ∈ S z, u x := Finset.sum_attach (S z) u
          _ = ∑ y ∈ T z, v y := hfib z
          _ = ∑ y : T z, v y.1 := (Finset.sum_attach (T z) v).symm
          _ = ∑ j : Fin (T z).card, v (eT.symm j).1 :=
                (Fintype.sum_equiv eT.symm _ (fun y : T z ↦ v y.1) (fun _ ↦ rfl)).symm
      obtain ⟨c', hrow, hcol⟩ := refinement_fin_fin hpos href _ _ hsum
      refine ⟨fun x y ↦ if hx : x ∈ S z then if hy : y ∈ T z then
        c' (eS ⟨x, hx⟩) (eT ⟨y, hy⟩) else 0 else 0, ?_, ?_⟩
      · intro x hx
        rw [← Finset.sum_attach (T z)]
        have h1 : ∑ y ∈ (T z).attach,
            (if hx' : x ∈ S z then if hy : y.1 ∈ T z then
              c' (eS ⟨x, hx'⟩) (eT ⟨y.1, hy⟩) else 0 else 0) =
            ∑ j : Fin (T z).card, c' (eS ⟨x, hx⟩) j := by
          refine Fintype.sum_equiv eT _ _ fun y ↦ ?_
          simp [hx, y.2]
        rw [h1, hrow]
        simp
      · intro y hy
        rw [← Finset.sum_attach (S z)]
        have h1 : ∑ x ∈ (S z).attach,
            (if hx : x.1 ∈ S z then if hy' : y ∈ T z then
              c' (eS ⟨x.1, hx⟩) (eT ⟨y, hy'⟩) else 0 else 0) =
            ∑ i : Fin (S z).card, c' i (eT ⟨y, hy⟩) := by
          refine Fintype.sum_equiv eS _ _ fun x ↦ ?_
          simp [hy, x.2]
        rw [h1, hcol]
        simp
    choose c hc_row hc_col using hex_c
    let Zfin : Finset Z := u.support.image f ∪ v.support.image g
    let w : Types.PullbackObj f g →₀ M :=
      ∑ z ∈ Zfin, ∑ x ∈ (S z).attach, ∑ y ∈ (T z).attach,
        Finsupp.single (⟨(x.1, y.1), by
          have hx := (Finset.mem_filter.mp x.2).2
          have hy := (Finset.mem_filter.mp y.2).2
          exact hx.trans hy.symm⟩ : Types.PullbackObj f g) (c z x.1 y.1)
    refine ⟨w, ?_, ?_⟩
    · change Finsupp.mapDomain (fun p : Types.PullbackObj f g ↦ p.1.1) w = u
      simp only [w, finsupp_mapDomain_finset_sum, Finsupp.mapDomain_single]
      ext x
      simp only [finsupp_finset_sum_apply, Finsupp.single_apply]
      by_cases hx : x ∈ u.support
      · have hfx : f x ∈ Zfin := Finset.mem_union_left _ (Finset.mem_image_of_mem f hx)
        rw [Finset.sum_eq_single (f x)]
        · have hxS : x ∈ S (f x) := Finset.mem_filter.mpr ⟨hx, rfl⟩
          rw [Finset.sum_eq_single ⟨x, hxS⟩]
          · simp only [↓reduceIte]
            rw [Finset.sum_attach (T (f x)) (fun y ↦ c (f x) x y)]
            exact hc_row (f x) x hxS
          · intro x' _ hne
            have hne' : x'.1 ≠ x := fun h ↦ hne (Subtype.ext h)
            simp [hne']
          · intro hnot
            exact absurd (Finset.mem_attach _ _) hnot
        · intro z _ hzf
          apply Finset.sum_eq_zero
          intro x' _
          apply Finset.sum_eq_zero
          intro y' _
          have hne : x'.1 ≠ x := by
            intro heq
            have hx' := (Finset.mem_filter.mp x'.2).2
            exact hzf (heq ▸ hx').symm
          simp [hne]
        · intro hnot
          exact absurd hfx hnot
      · have hu0 : u x = 0 := Finsupp.notMem_support_iff.mp hx
        rw [hu0]
        apply Finset.sum_eq_zero
        intro z _
        apply Finset.sum_eq_zero
        intro x' _
        apply Finset.sum_eq_zero
        intro y' _
        have hne : x'.1 ≠ x := by
          intro heq
          exact hx (heq ▸ (Finset.mem_filter.mp x'.2).1)
        simp [hne]
    · change Finsupp.mapDomain (fun p : Types.PullbackObj f g ↦ p.1.2) w = v
      simp only [w, finsupp_mapDomain_finset_sum, Finsupp.mapDomain_single]
      ext y
      simp only [finsupp_finset_sum_apply, Finsupp.single_apply]
      by_cases hy : y ∈ v.support
      · have hgy : g y ∈ Zfin := Finset.mem_union_right _ (Finset.mem_image_of_mem g hy)
        rw [Finset.sum_eq_single (g y)]
        · have hyT : y ∈ T (g y) := Finset.mem_filter.mpr ⟨hy, rfl⟩
          have hswap : ∑ x ∈ (S (g y)).attach, ∑ y' ∈ (T (g y)).attach,
              (if y'.1 = y then c (g y) x.1 y'.1 else 0) =
              ∑ x ∈ (S (g y)).attach, c (g y) x.1 y := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_eq_single ⟨y, hyT⟩]
            · simp
            · intro y' _ hne
              have hne' : y'.1 ≠ y := fun h ↦ hne (Subtype.ext h)
              simp [hne']
            · intro hnot
              exact absurd (Finset.mem_attach _ _) hnot
          rw [hswap, Finset.sum_attach (S (g y)) (fun x ↦ c (g y) x y)]
          exact hc_col (g y) y hyT
        · intro z _ hzg
          apply Finset.sum_eq_zero
          intro x' _
          apply Finset.sum_eq_zero
          intro y' _
          have hne : y'.1 ≠ y := by
            intro heq
            have hy' := (Finset.mem_filter.mp y'.2).2
            exact hzg (heq ▸ hy').symm
          simp [hne]
        · intro hnot
          exact absurd hgy hnot
      · have hv0 : v y = 0 := Finsupp.notMem_support_iff.mp hy
        rw [hv0]
        apply Finset.sum_eq_zero
        intro z _
        apply Finset.sum_eq_zero
        intro x' _
        apply Finset.sum_eq_zero
        intro y' _
        have hne : y'.1 ≠ y := by
          intro heq
          exact hy (heq ▸ (Finset.mem_filter.mp y'.2).1)
        simp [hne]

/-- Corollary 3.14, existence: A monoid-valued functor `M^{(-)}` admits an extension if and only
if the commutative monoid `M` is positive and refinable. -/
theorem monoidValuedFunctor_exists_relExtension_iff (M : Type u) [AddCommMonoid M] :
    Nonempty (RelExtension (monoidValuedFunctor M)) ↔
      IsPositiveMonoid M ∧ IsRefinableMonoid M := by
  rw [exists_relExtension_iff_of_isElementwiseBounded
      (isElementwiseBounded_of_isAccessible (monoidValuedFunctor M)),
    monoidValuedFunctor_preservesWeakPullbacks_iff]

/-- Corollary 3.14, uniqueness: When `M` is positive and refinable, the Barr extension is the
unique extension of `M^{(-)}`. -/
theorem monoidValuedFunctor_eq_barrExtension (M : Type u) [AddCommMonoid M]
    (hpos : IsPositiveMonoid M) (href : IsRefinableMonoid M)
    (E : RelExtension (monoidValuedFunctor M)) :
    E = barrExtension (monoidValuedFunctor M)
      ((monoidValuedFunctor_preservesWeakPullbacks_iff M).mpr ⟨hpos, href⟩) :=
  eq_barrExtension_of_isElementwiseBounded
    (isElementwiseBounded_of_isAccessible (monoidValuedFunctor M)) _ E

end Papers.arxiv_2602_13144
