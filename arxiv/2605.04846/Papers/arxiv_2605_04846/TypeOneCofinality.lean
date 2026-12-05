

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Hatem, Sara Mohamed, Isabel Müller,
   Daoud Siniora, "Cofinality of Regular Tournaments", arXiv:2605.04846,
   https://arxiv.org/abs/2605.04846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04846.Preliminaries
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Type-I Regular Tournament Cofinality, Tournament Matrices, and Type-II Block Construction

Formalization of the first part of Section 4 of Omar Hatem, Sara Mohamed, Isabel Müller, and
Daoud Siniora, *Cofinality of Regular Tournaments* (`arXiv:2605.04846`):

1. **Type-I cofinality via clone extension**: `Digraph.typeICloneExtension` on `V ⊕ V ⊕ Unit`
   duplicates `D` on `Sum.inl` and `Sum.inr ∘ Sum.inl`, reverses cross-arcs while orienting
   diagonal pairs from right to left, and adjoins a balancing apex `w = Sum.inr (Sum.inr ())`.
   We prove the canonical embedding `Digraph.typeICloneExtensionEmbedding`, regularity and Type-I
   neighborhood symmetry `Digraph.IsTournament.typeICloneExtension_isTypeIRegularTournament` via
   `Digraph.typeICloneExtensionInOutIso`, and universal cofinality
   `Digraph.exists_embedding_isTypeIRegularTournament`.
2. **Adjacency and tournament matrices**: `Digraph.IsTournamentMatrix` characterizing
   `{0, 1}`-matrices satisfying `A + Aᵀ = J - I`, injectivity `Digraph.adjMatrix_nat_injective`,
   converse transposition `Digraph.adjMatrix_reverse_eq_transpose`, degree-sum identities
   `Digraph.rowSum_adjMatrix_eq_outDegree` and `Digraph.colSum_adjMatrix_eq_inDegree`, and the
   exact bijection with tournaments (`Digraph.IsTournament.adjMatrix_isTournamentMatrix`,
   `Digraph.isTournamentMatrix_iff_exists_isTournament`).
3. **Type-II block-matrix construction**: `Digraph.typeIIBlockTournament` on `V ⊕ V ⊕ Unit`
   with blocks `A`, `C`, `(J - C)ᵀ`, `Aᵀ` (`Digraph.typeIIBlockTournament_adjMatrix_eq`), the
   embedding `Digraph.typeIIBlockTournamentEmbedding`, the tournament property
   `Digraph.IsTournament.typeIIBlockTournament_isTournament`, the row/column-sum regularity
   criterion `Digraph.IsTournament.typeIIBlockTournament_isRegular_iff`, and Type-II neighborhood
   symmetry `Digraph.typeIIBlockTournament_isTypeIIRegularTournament_iff_isRegularTournament` and
   `Digraph.IsTournament.typeIIBlockTournament_isTypeIIRegularTournament_iff`.
4. **Concrete witnesses on `Fin 3`**: tournament matrix and non-tournament matrix checks,
   Type-I clone extensions of `cycTournamentFinThree` and `ofLinearOrder (Fin 3)`, and an
   explicit `Fin 3` Type-II block witness alongside a non-regular `C = 0` check.

## Main declarations

* `Digraph.typeICloneExtension`, `Digraph.typeICloneExtensionEmbedding`,
  `Digraph.typeICloneExtensionInOutIso`,
  `Digraph.IsTournament.typeICloneExtension_isTournament`,
  `Digraph.IsTournament.typeICloneExtension_isTypeIRegularTournament`,
  `Digraph.exists_embedding_isTypeIRegularTournament`
* `Digraph.IsTournamentMatrix`, `Digraph.adjMatrix_nat_injective`,
  `Digraph.adjMatrix_reverse_eq_transpose`, `Digraph.rowSum_adjMatrix_eq_outDegree`,
  `Digraph.colSum_adjMatrix_eq_inDegree`, `Digraph.isTournamentMatrix_iff_entrywise`,
  `Digraph.IsTournament.adjMatrix_isTournamentMatrix`,
  `Digraph.isTournamentMatrix_iff_exists_isTournament`
* `Digraph.typeIIBlockTournament`, `Digraph.typeIIBlockTournamentEmbedding`,
  `Digraph.IsTournament.typeIIBlockTournament_isTournament`,
  `Digraph.typeIIBlockTournament_adjMatrix_eq`,
  `Digraph.IsTournament.typeIIBlockTournament_isRegular_iff`,
  `Digraph.typeIIBlockTournamentOutIso`, `Digraph.typeIIBlockTournamentInIso`,
  `Digraph.typeIIBlockTournamentInReverseOutIso`,
  `Digraph.typeIIBlockTournament_isTypeIIRegularTournament_iff_isRegularTournament`,
  `Digraph.typeIIBlockTournament_isTypeIIRegularTournament_of_isRegular`,
  `Digraph.IsTournament.typeIIBlockTournament_isTypeIIRegularTournament_iff`
* `Digraph.isTournamentMatrix_cycTournamentFinThree`,
  `Digraph.not_isTournamentMatrix_allOnes_fin3`,
  `Digraph.isTypeIRegularTournament_typeICloneExtension_cycTournamentFinThree`,
  `Digraph.isTypeIRegularTournament_typeICloneExtension_ofLinearOrder_fin3`,
  `Digraph.typeIIWitnessCFinThree`,
  `Digraph.isTypeIIRegularTournament_typeIIBlockTournament_ofLinearOrder_fin3`,
  `Digraph.not_isRegularTournament_typeIIBlockTournament_ofLinearOrder_fin3_zero`

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2605.04846`), Section 4:
* Type-I cofinality lemma: `Digraph.typeICloneExtension`,
  `Digraph.typeICloneExtensionEmbedding`,
  `Digraph.IsTournament.typeICloneExtension_isTypeIRegularTournament`,
  `Digraph.exists_embedding_isTypeIRegularTournament`.
* Tournament adjacency matrix definition and characterization: `Digraph.IsTournamentMatrix`,
  `Digraph.rowSum_adjMatrix_eq_outDegree`, `Digraph.colSum_adjMatrix_eq_inDegree`,
  `Digraph.adjMatrix_reverse_eq_transpose`,
  `Digraph.IsTournament.adjMatrix_isTournamentMatrix`,
  `Digraph.isTournamentMatrix_iff_exists_isTournament`.
* Type-II block-matrix construction `B` and row/column sum condition:
  `Digraph.typeIIBlockTournament`, `Digraph.typeIIBlockTournament_adjMatrix_eq`,
  `Digraph.IsTournament.typeIIBlockTournament_isRegular_iff`,
  `Digraph.IsTournament.typeIIBlockTournament_isTypeIIRegularTournament_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function
open scoped Matrix

namespace Digraph

/-! ### 1. Type-I Regular Tournament Cofinality -/

section TypeICofinality

universe u
variable {V : Type*}

/-- The `(2|V| + 1)`-vertex Type-I clone extension of a digraph `D` on `V ⊕ V ⊕ Unit`, keeping
`D` on both `V`-copies (`Sum.inl` and `Sum.inr ∘ Sum.inl`), orienting diagonal clones `u = v`
from right to left, reversing off-diagonal cross-arcs, and linking the apex `Sum.inr (Sum.inr ())`
by `Sum.inl v → w → Sum.inr (Sum.inl u)`. -/
def typeICloneExtension (D : Digraph V) : Digraph (V ⊕ V ⊕ Unit) where
  Adj x y := match x, y with
    | .inl v₁, .inl v₂ => D.Adj v₁ v₂
    | .inr (.inl u₁), .inr (.inl u₂) => D.Adj u₁ u₂
    | .inr (.inl u), .inl v => u = v ∨ D.Adj v u
    | .inl v, .inr (.inl u) => D.Adj u v
    | .inl _, .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False

/-- Definitional unfolding of `Digraph.typeICloneExtension`. -/
lemma typeICloneExtension_def (D : Digraph V) :
    typeICloneExtension D =
      ⟨fun x y ↦ match x, y with
        | .inl v₁, .inl v₂ => D.Adj v₁ v₂
        | .inr (.inl u₁), .inr (.inl u₂) => D.Adj u₁ u₂
        | .inr (.inl u), .inl v => u = v ∨ D.Adj v u
        | .inl v, .inr (.inl u) => D.Adj u v
        | .inl _, .inr (.inr _) => True
        | .inr (.inr _), .inr (.inl _) => True
        | _, _ => False⟩ := rfl

@[simp, grind =] theorem typeICloneExtension_adj_inl_inl (D : Digraph V) (v₁ v₂ : V) :
    (typeICloneExtension D).Adj (.inl v₁) (.inl v₂) ↔ D.Adj v₁ v₂ := .rfl

@[simp, grind =] theorem typeICloneExtension_adj_inr_inl_inr_inl (D : Digraph V) (u₁ u₂ : V) :
    (typeICloneExtension D).Adj (.inr (.inl u₁)) (.inr (.inl u₂)) ↔ D.Adj u₁ u₂ := .rfl

@[simp, grind =] theorem typeICloneExtension_adj_inr_inl_inl (D : Digraph V) (u v : V) :
    (typeICloneExtension D).Adj (.inr (.inl u)) (.inl v) ↔ u = v ∨ D.Adj v u := .rfl

@[simp, grind =] theorem typeICloneExtension_adj_inl_inr_inl (D : Digraph V) (v u : V) :
    (typeICloneExtension D).Adj (.inl v) (.inr (.inl u)) ↔ D.Adj u v := .rfl

@[simp, grind =] theorem typeICloneExtension_adj_inl_inr_inr (D : Digraph V) (v : V) (z : Unit) :
    (typeICloneExtension D).Adj (.inl v) (.inr (.inr z)) ↔ True := .rfl

@[simp, grind =] theorem typeICloneExtension_adj_inr_inr_inr_inl (D : Digraph V) (z : Unit)
    (u : V) :
    (typeICloneExtension D).Adj (.inr (.inr z)) (.inr (.inl u)) ↔ True := .rfl

@[simp, grind =] theorem typeICloneExtension_adj_inr_inr_inl (D : Digraph V) (z : Unit)
    (v : V) :
    (typeICloneExtension D).Adj (.inr (.inr z)) (.inl v) ↔ False := .rfl

@[simp, grind =] theorem typeICloneExtension_adj_inr_inl_inr_inr (D : Digraph V) (u : V)
    (z : Unit) :
    (typeICloneExtension D).Adj (.inr (.inl u)) (.inr (.inr z)) ↔ False := .rfl

@[simp, grind =] theorem typeICloneExtension_adj_inr_inr_inr_inr (D : Digraph V)
    (z₁ z₂ : Unit) :
    (typeICloneExtension D).Adj (.inr (.inr z₁)) (.inr (.inr z₂)) ↔ False := .rfl

/-- Decidable adjacency instance for `typeICloneExtension D` when `V` has decidable equality
and `D.Adj` is decidable. -/
instance instDecidableRelTypeICloneExtensionAdj [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : DecidableRel (typeICloneExtension D).Adj
  | .inl v₁, .inl v₂ => inferInstanceAs (Decidable (D.Adj v₁ v₂))
  | .inr (.inl u₁), .inr (.inl u₂) => inferInstanceAs (Decidable (D.Adj u₁ u₂))
  | .inr (.inl u), .inl v => inferInstanceAs (Decidable (u = v ∨ D.Adj v u))
  | .inl v, .inr (.inl u) => inferInstanceAs (Decidable (D.Adj u v))
  | .inl _, .inr (.inr _) => inferInstanceAs (Decidable True)
  | .inr (.inr _), .inr (.inl _) => inferInstanceAs (Decidable True)
  | .inr (.inr _), .inl _ => inferInstanceAs (Decidable False)
  | .inr (.inl _), .inr (.inr _) => inferInstanceAs (Decidable False)
  | .inr (.inr _), .inr (.inr _) => inferInstanceAs (Decidable False)

/-- Canonical digraph embedding of `D` onto the left summand `Sum.inl` inside
`typeICloneExtension D`. -/
def typeICloneExtensionEmbedding (D : Digraph V) : D.Embedding (typeICloneExtension D) where
  toFun := .inl
  inj' := Sum.inl_injective
  map_rel_iff' := .rfl

@[simp] theorem typeICloneExtensionEmbedding_apply (D : Digraph V) (v : V) :
    D.typeICloneExtensionEmbedding v = .inl v := rfl

/-- If `D` is a tournament, then `typeICloneExtension D` is a tournament. -/
theorem IsTournament.typeICloneExtension_isTournament {D : Digraph V} (hD : D.IsTournament) :
    (typeICloneExtension D).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨fun x ↦ ?_, fun x y hne ↦ ?_⟩
  · rcases x with v | u | z <;> simp [hD.isLoopless.not_adj_self]
  · rcases x with v₁ | u₁ | z₁ <;> rcases y with v₂ | u₂ | z₂
    · exact hD.adj_iff_not_adj (fun h ↦ hne (congrArg Sum.inl h))
    · simp only [typeICloneExtension_adj_inl_inr_inl, typeICloneExtension_adj_inr_inl_inl]
      by_cases huv : u₂ = v₁
      · subst huv
        simp [hD.isLoopless.not_adj_self]
      · simp [huv, hD.adj_iff_not_adj huv]
    · simp
    · simp only [typeICloneExtension_adj_inr_inl_inl, typeICloneExtension_adj_inl_inr_inl]
      by_cases huv : u₁ = v₂
      · subst huv
        simp [hD.isLoopless.not_adj_self]
      · simp [huv, hD.adj_iff_not_adj (Ne.symm huv)]
    · exact hD.adj_iff_not_adj (fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inl) h))
    · simp
    · simp
    · simp
    · exact absurd (congrArg (Sum.inr ∘ Sum.inr) (Subsingleton.elim z₁ z₂)) hne

private lemma card_filter_sum_sum_unit [Fintype V] (p : V ⊕ V ⊕ Unit → Prop)
    [DecidablePred p] :
    #(Finset.univ.filter p) =
      #(Finset.univ.filter (fun v ↦ p (.inl v))) +
        #(Finset.univ.filter (fun u ↦ p (.inr (.inl u)))) +
        (if p (.inr (.inr ())) then 1 else 0) := by
  simp only [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]

/-- If `D` is a finite tournament, every vertex of `typeICloneExtension D` has indegree
`Fintype.card V`. -/
theorem IsTournament.typeICloneExtension_inDegree_eq [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (x : V ⊕ V ⊕ Unit) :
    (typeICloneExtension D).inDegree x = Fintype.card V := by
  classical
  rw [inDegree_eq_card_filter, card_filter_sum_sum_unit]
  rcases x with v | u | z
  · have hsum_cross :
        #(Finset.univ.filter fun u : V ↦
            (typeICloneExtension D).Adj (.inr (.inl u)) (.inl v)) =
          1 + D.outDegree v := by
      simp only [typeICloneExtension_adj_inr_inl_inl, Finset.card_filter,
        D.outDegree_eq_card_filter]
      have hsplit : ∀ u : V, (if u = v ∨ D.Adj v u then (1 : ℕ) else 0) =
          (if u = v then 1 else 0) + (if D.Adj v u then 1 else 0) := fun u ↦ by
        by_cases huv : u = v
        · subst huv
          simp [hD.isLoopless.not_adj_self]
        · simp [huv]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp
    have hleft :
        #(Finset.univ.filter fun v' : V ↦ (typeICloneExtension D).Adj (.inl v') (.inl v)) =
          D.inDegree v := by
      simp [D.inDegree_eq_card_filter]
    have hdeg := hD.outDegree_add_inDegree v
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    simp only [typeICloneExtension_adj_inr_inr_inl, ↓reduceIte, add_zero]
    rw [hleft, hsum_cross]
    omega
  · have hleft :
        #(Finset.univ.filter fun v : V ↦ (typeICloneExtension D).Adj (.inl v) (.inr (.inl u))) =
          D.outDegree u := by
      simp [D.outDegree_eq_card_filter]
    have hright :
        #(Finset.univ.filter fun u' : V ↦
            (typeICloneExtension D).Adj (.inr (.inl u')) (.inr (.inl u))) =
          D.inDegree u := by
      simp [D.inDegree_eq_card_filter]
    have hdeg := hD.outDegree_add_inDegree u
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    simp only [typeICloneExtension_adj_inr_inr_inr_inl, ↓reduceIte]
    rw [hleft, hright]
    omega
  · simp

/-- If `D` is a finite tournament, every vertex of `typeICloneExtension D` has outdegree
`Fintype.card V`. -/
theorem IsTournament.typeICloneExtension_outDegree_eq [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (x : V ⊕ V ⊕ Unit) :
    (typeICloneExtension D).outDegree x = Fintype.card V := by
  have hsum := hD.typeICloneExtension_isTournament.outDegree_add_inDegree x
  have hin := hD.typeICloneExtension_inDegree_eq x
  have hcard : Fintype.card (V ⊕ V ⊕ Unit) = 2 * Fintype.card V + 1 := by
    simp only [Fintype.card_sum, Fintype.card_unique]
    ring
  rw [hcard, hin] at hsum
  omega

/-- Explicit digraph isomorphism between the induced in-neighborhood and induced out-neighborhood
of the balancing apex `Sum.inr (Sum.inr ())` in `typeICloneExtension D`. -/
def typeICloneExtensionInOutIso (D : Digraph V) :
    ((typeICloneExtension D).induce
        ((typeICloneExtension D).inNeighborSet (.inr (.inr ())))).Iso
      ((typeICloneExtension D).induce
        ((typeICloneExtension D).outNeighborSet (.inr (.inr ())))) where
  toFun x := match x with
    | ⟨.inl v, _⟩ => ⟨.inr (.inl v), mem_outNeighborSet_iff.mpr trivial⟩
    | ⟨.inr (.inl u), h⟩ =>
      False.elim ((typeICloneExtension_adj_inr_inl_inr_inr D u ()).mp
        (mem_inNeighborSet_iff.mp h))
    | ⟨.inr (.inr z), h⟩ =>
      False.elim ((typeICloneExtension_adj_inr_inr_inr_inr D z ()).mp
        (mem_inNeighborSet_iff.mp h))
  invFun y := match y with
    | ⟨.inr (.inl u), _⟩ => ⟨.inl u, mem_inNeighborSet_iff.mpr trivial⟩
    | ⟨.inl v, h⟩ =>
      False.elim ((typeICloneExtension_adj_inr_inr_inl D () v).mp
        (mem_outNeighborSet_iff.mp h))
    | ⟨.inr (.inr z), h⟩ =>
      False.elim ((typeICloneExtension_adj_inr_inr_inr_inr D () z).mp
        (mem_outNeighborSet_iff.mp h))
  left_inv x := by
    rcases x with ⟨v | u | z, hx⟩
    · rfl
    · simp only [mem_inNeighborSet_iff, typeICloneExtension_adj_inr_inl_inr_inr] at hx
    · simp only [mem_inNeighborSet_iff, typeICloneExtension_adj_inr_inr_inr_inr] at hx
  right_inv y := by
    rcases y with ⟨v | u | z, hy⟩
    · simp only [mem_outNeighborSet_iff, typeICloneExtension_adj_inr_inr_inl] at hy
    · rfl
    · simp only [mem_outNeighborSet_iff, typeICloneExtension_adj_inr_inr_inr_inr] at hy
  map_rel_iff' := by
    intro x y
    rcases x with ⟨v₁ | u₁ | z₁, hx⟩ <;> rcases y with ⟨v₂ | u₂ | z₂, hy⟩
    · simp [induce_adj]
    all_goals
      simp only [mem_inNeighborSet_iff, typeICloneExtension_adj_inr_inl_inr_inr,
        typeICloneExtension_adj_inr_inr_inr_inr] at hx hy

@[simp] theorem typeICloneExtensionInOutIso_apply (D : Digraph V) (v : V)
    (hv : Sum.inl v ∈ (typeICloneExtension D).inNeighborSet (.inr (.inr ()))) :
    typeICloneExtensionInOutIso D ⟨.inl v, hv⟩ =
      ⟨.inr (.inl v), mem_outNeighborSet_iff.mpr trivial⟩ := rfl

@[simp] theorem typeICloneExtensionInOutIso_symm_apply (D : Digraph V) (u : V)
    (hu : Sum.inr (.inl u) ∈ (typeICloneExtension D).outNeighborSet (.inr (.inr ()))) :
    (typeICloneExtensionInOutIso D).symm ⟨.inr (.inl u), hu⟩ =
      ⟨.inl u, mem_inNeighborSet_iff.mpr trivial⟩ := rfl

/-- For any finite tournament `D`, `typeICloneExtension D` is a Type-I regular tournament. -/
theorem IsTournament.typeICloneExtension_isTypeIRegularTournament [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) : (typeICloneExtension D).IsTypeIRegularTournament := by
  rw [isTypeIRegularTournament_iff]
  refine ⟨⟨hD.typeICloneExtension_isTournament, fun x ↦ ?_⟩, .inr (.inr ()),
    ⟨typeICloneExtensionInOutIso D⟩⟩
  rw [hD.typeICloneExtension_inDegree_eq x, hD.typeICloneExtension_outDegree_eq x]

/-- Every finite tournament embeds into a Type-I regular tournament on `2 * Fintype.card V + 1`
vertices. -/
theorem exists_embedding_isTypeIRegularTournament {V : Type u} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) :
    ∃ (W : Type u) (_ : Fintype W) (R : Digraph W),
      R.IsTypeIRegularTournament ∧ Fintype.card W = 2 * Fintype.card V + 1 ∧
        Nonempty (D.Embedding R) := by
  refine ⟨V ⊕ V ⊕ Unit, inferInstance, typeICloneExtension D,
    hD.typeICloneExtension_isTypeIRegularTournament, ?_, ⟨D.typeICloneExtensionEmbedding⟩⟩
  simp only [Fintype.card_sum, Fintype.card_unique]
  ring

end TypeICofinality

/-! ### 2. Adjacency Matrices and Tournament Matrices -/

section TournamentMatrix

variable {V : Type*}

/-- Every entry of `D.adjMatrix ℕ` is `0` or `1`. -/
theorem adjMatrix_nat_zero_or_one (D : Digraph V) (i j : V) :
    D.adjMatrix ℕ i j = 0 ∨ D.adjMatrix ℕ i j = 1 := by
  classical
  simp only [adjMatrix_apply]
  split_ifs <;> simp

/-- The `ℕ`-valued adjacency matrix map `D ↦ D.adjMatrix ℕ` is injective on `Digraph V`. -/
theorem adjMatrix_nat_injective : Function.Injective (fun D : Digraph V ↦ D.adjMatrix ℕ) := by
  intro D₁ D₂ h
  classical
  ext u v
  have hpt := congrFun (congrFun h u) v
  simp only [adjMatrix_apply] at hpt
  by_cases h₁ : D₁.Adj u v <;> by_cases h₂ : D₂.Adj u v
  · exact iff_of_true h₁ h₂
  · simp [h₁, h₂] at hpt
  · simp [h₁, h₂] at hpt
  · exact iff_of_false h₁ h₂

/-- The `ℕ`-valued adjacency matrix of the converse `D.reverse` is `(D.adjMatrix ℕ)ᵀ`. -/
theorem adjMatrix_reverse_eq_transpose (D : Digraph V) :
    D.reverse.adjMatrix ℕ = (D.adjMatrix ℕ)ᵀ :=
  (D.adjMatrix_transpose ℕ).symm

/-- Each row sum of `D.adjMatrix ℕ` equals the outdegree of the corresponding vertex. -/
theorem rowSum_adjMatrix_eq_outDegree [Fintype V] (D : Digraph V) (u : V) :
    ∑ v : V, D.adjMatrix ℕ u v = D.outDegree u :=
  D.sum_adjMatrix_row ℕ u

/-- Each column sum of `D.adjMatrix ℕ` equals the indegree of the corresponding vertex. -/
theorem colSum_adjMatrix_eq_inDegree [Fintype V] (D : Digraph V) (v : V) :
    ∑ u : V, D.adjMatrix ℕ u v = D.inDegree v :=
  D.sum_adjMatrix_col ℕ v

/-- A square matrix `A : Matrix V V ℕ` is a tournament matrix if every entry is `0` or `1` and
`A + Aᵀ = J - I` (vanishing diagonal and `A i j + A j i = 1` off the diagonal). -/
def IsTournamentMatrix (A : Matrix V V ℕ) : Prop := by
  classical exact
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      A + Aᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1)

/-- Definitional unfolding of `Digraph.IsTournamentMatrix`. -/
lemma isTournamentMatrix_def [DecidableEq V] (A : Matrix V V ℕ) :
    IsTournamentMatrix A =
      ((∀ i j, A i j = 0 ∨ A i j = 1) ∧
        A + Aᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1)) := by
  classical
  refine propext (and_congr_right fun _ ↦ ?_)
  congr!

/-- Characterization of `Digraph.IsTournamentMatrix`. -/
@[simp, grind =] theorem isTournamentMatrix_iff [DecidableEq V] {A : Matrix V V ℕ} :
    IsTournamentMatrix A ↔
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
        A + Aᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1) := by
  rw [isTournamentMatrix_def]

/-- Entrywise characterization of `Digraph.IsTournamentMatrix`: entries lie in `{0, 1}`,
diagonal entries equal `0`, and distinct index pairs satisfy `A i j + A j i = 1`. -/
theorem isTournamentMatrix_iff_entrywise {A : Matrix V V ℕ} :
    IsTournamentMatrix A ↔
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, A i i = 0) ∧
        (∀ i j, i ≠ j → A i j + A j i = 1) := by
  classical
  rw [isTournamentMatrix_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun i ↦ ?_, fun i j hne ↦ ?_⟩, fun ⟨hd, hoff⟩ ↦ ?_⟩
  · have hii := congrFun (congrFun h i) i
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte] at hii
    omega
  · have hij := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, hne, ↓reduceIte] at hij
    exact hij
  · ext i j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    split_ifs with h
    · subst h
      rw [hd i]
    · exact hoff i j h

/-- The transpose of a tournament matrix is a tournament matrix. -/
theorem IsTournamentMatrix.transpose {A : Matrix V V ℕ} (hA : IsTournamentMatrix A) :
    IsTournamentMatrix Aᵀ := by
  rw [isTournamentMatrix_iff_entrywise] at hA ⊢
  refine ⟨fun i j ↦ hA.1 j i, fun i ↦ hA.2.1 i, fun i j hne ↦ ?_⟩
  simpa only [Matrix.transpose_apply] using hA.2.2 j i hne.symm

/-- The `ℕ`-valued adjacency matrix of any tournament is a tournament matrix. -/
theorem IsTournament.adjMatrix_isTournamentMatrix {D : Digraph V} (hD : D.IsTournament) :
    IsTournamentMatrix (D.adjMatrix ℕ) := by
  classical
  rw [isTournamentMatrix_iff_entrywise]
  refine ⟨D.adjMatrix_nat_zero_or_one, fun i ↦ ?_, fun i j hne ↦ ?_⟩
  · exact adjMatrix_apply_of_not_adj (hD.isLoopless.not_adj_self i)
  · simp only [adjMatrix_apply]
    by_cases hij : D.Adj i j
    · have hji : ¬ D.Adj j i := (hD.adj_iff_not_adj hne).mp hij
      simp [hij, hji]
    · have hji : D.Adj j i := (hD.adj_iff_not_adj hne.symm).mpr hij
      simp [hij, hji]

/-- A matrix `A : Matrix V V ℕ` is a tournament matrix if and only if it is the adjacency matrix of
some tournament on `V`. -/
theorem isTournamentMatrix_iff_exists_isTournament {A : Matrix V V ℕ} :
    IsTournamentMatrix A ↔ ∃ D : Digraph V, D.IsTournament ∧ D.adjMatrix ℕ = A := by
  refine ⟨fun hA ↦ ?_, fun ⟨D, hD, hDA⟩ ↦ hDA ▸ hD.adjMatrix_isTournamentMatrix⟩
  rw [isTournamentMatrix_iff_entrywise] at hA
  rcases hA with ⟨h01, hdiag, hoff⟩
  let D : Digraph V := ⟨fun u v ↦ A u v = 1⟩
  have hD : D.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    refine ⟨fun v hv ↦ by simp [D, hdiag v] at hv, fun u v hne ↦ ?_⟩
    have huv := hoff u v hne
    change A u v = 1 ↔ A v u ≠ 1
    rcases h01 u v with h0 | h1 <;> rcases h01 v u with k0 | k1 <;> omega
  refine ⟨D, hD, ?_⟩
  classical
  ext u v
  simp only [adjMatrix_apply]
  rcases h01 u v with h0 | h1
  · simp [D, h0]
  · simp [D, h1]

end TournamentMatrix

/-! ### 3. Type-II Block-Matrix Tournament Construction -/

section TypeIIBlockConstruction

variable {V : Type*}

/-- The `(2|V| + 1)`-vertex Type-II block digraph on `V ⊕ V ⊕ Unit` associated to a digraph `D`
and a matrix `C : Matrix V V ℕ`: `Sum.inl` carries `D`, `Sum.inr ∘ Sum.inl` carries `D.reverse`,
cross-arcs go `Sum.inl v → Sum.inr (Sum.inl u)` iff `C v u = 1` (and the opposite iff
`C v u ≠ 1`), and the apex `Sum.inr (Sum.inr ())` satisfies `w → Sum.inl v` and
`Sum.inr (Sum.inl u) → w`. -/
def typeIIBlockTournament (D : Digraph V) (C : Matrix V V ℕ) : Digraph (V ⊕ V ⊕ Unit) where
  Adj x y := match x, y with
    | .inl v₁, .inl v₂ => D.Adj v₁ v₂
    | .inr (.inl u₁), .inr (.inl u₂) => D.reverse.Adj u₁ u₂
    | .inl v, .inr (.inl u) => C v u = 1
    | .inr (.inl u), .inl v => C v u ≠ 1
    | .inr (.inr _), .inl _ => True
    | .inr (.inl _), .inr (.inr _) => True
    | _, _ => False

/-- Definitional unfolding of `Digraph.typeIIBlockTournament`. -/
lemma typeIIBlockTournament_def (D : Digraph V) (C : Matrix V V ℕ) :
    typeIIBlockTournament D C =
      ⟨fun x y ↦ match x, y with
        | .inl v₁, .inl v₂ => D.Adj v₁ v₂
        | .inr (.inl u₁), .inr (.inl u₂) => D.reverse.Adj u₁ u₂
        | .inl v, .inr (.inl u) => C v u = 1
        | .inr (.inl u), .inl v => C v u ≠ 1
        | .inr (.inr _), .inl _ => True
        | .inr (.inl _), .inr (.inr _) => True
        | _, _ => False⟩ := rfl

@[simp, grind =] theorem typeIIBlockTournament_adj_inl_inl (D : Digraph V) (C : Matrix V V ℕ)
    (v₁ v₂ : V) :
    (typeIIBlockTournament D C).Adj (.inl v₁) (.inl v₂) ↔ D.Adj v₁ v₂ := .rfl

@[simp, grind =] theorem typeIIBlockTournament_adj_inr_inl_inr_inl (D : Digraph V)
    (C : Matrix V V ℕ) (u₁ u₂ : V) :
    (typeIIBlockTournament D C).Adj (.inr (.inl u₁)) (.inr (.inl u₂)) ↔ D.reverse.Adj u₁ u₂ := .rfl

@[simp, grind =] theorem typeIIBlockTournament_adj_inl_inr_inl (D : Digraph V) (C : Matrix V V ℕ)
    (v u : V) :
    (typeIIBlockTournament D C).Adj (.inl v) (.inr (.inl u)) ↔ C v u = 1 := .rfl

@[simp, grind =] theorem typeIIBlockTournament_adj_inr_inl_inl (D : Digraph V) (C : Matrix V V ℕ)
    (u v : V) :
    (typeIIBlockTournament D C).Adj (.inr (.inl u)) (.inl v) ↔ C v u ≠ 1 := .rfl

@[simp, grind =] theorem typeIIBlockTournament_adj_inr_inr_inl (D : Digraph V) (C : Matrix V V ℕ)
    (z : Unit) (v : V) :
    (typeIIBlockTournament D C).Adj (.inr (.inr z)) (.inl v) ↔ True := .rfl

@[simp, grind =] theorem typeIIBlockTournament_adj_inr_inl_inr_inr (D : Digraph V)
    (C : Matrix V V ℕ) (u : V) (z : Unit) :
    (typeIIBlockTournament D C).Adj (.inr (.inl u)) (.inr (.inr z)) ↔ True := .rfl

@[simp, grind =] theorem typeIIBlockTournament_adj_inl_inr_inr (D : Digraph V) (C : Matrix V V ℕ)
    (v : V) (z : Unit) :
    (typeIIBlockTournament D C).Adj (.inl v) (.inr (.inr z)) ↔ False := .rfl

@[simp, grind =] theorem typeIIBlockTournament_adj_inr_inr_inr_inl (D : Digraph V)
    (C : Matrix V V ℕ) (z : Unit) (u : V) :
    (typeIIBlockTournament D C).Adj (.inr (.inr z)) (.inr (.inl u)) ↔ False := .rfl

@[simp, grind =] theorem typeIIBlockTournament_adj_inr_inr_inr_inr (D : Digraph V)
    (C : Matrix V V ℕ) (z₁ z₂ : Unit) :
    (typeIIBlockTournament D C).Adj (.inr (.inr z₁)) (.inr (.inr z₂)) ↔ False := .rfl

/-- Decidable adjacency instance for `typeIIBlockTournament D C` when `D.Adj` is decidable. -/
instance instDecidableRelTypeIIBlockTournamentAdj (D : Digraph V) [DecidableRel D.Adj]
    (C : Matrix V V ℕ) : DecidableRel (typeIIBlockTournament D C).Adj
  | .inl v₁, .inl v₂ => inferInstanceAs (Decidable (D.Adj v₁ v₂))
  | .inr (.inl u₁), .inr (.inl u₂) => inferInstanceAs (Decidable (D.Adj u₂ u₁))
  | .inl v, .inr (.inl u) => inferInstanceAs (Decidable (C v u = 1))
  | .inr (.inl u), .inl v => inferInstanceAs (Decidable (C v u ≠ 1))
  | .inr (.inr _), .inl _ => inferInstanceAs (Decidable True)
  | .inr (.inl _), .inr (.inr _) => inferInstanceAs (Decidable True)
  | .inl _, .inr (.inr _) => inferInstanceAs (Decidable False)
  | .inr (.inr _), .inr (.inl _) => inferInstanceAs (Decidable False)
  | .inr (.inr _), .inr (.inr _) => inferInstanceAs (Decidable False)

/-- Canonical digraph embedding of `D` onto the left summand `Sum.inl` inside
`typeIIBlockTournament D C`. -/
def typeIIBlockTournamentEmbedding (D : Digraph V) (C : Matrix V V ℕ) :
    D.Embedding (typeIIBlockTournament D C) where
  toFun := .inl
  inj' := Sum.inl_injective
  map_rel_iff' := .rfl

@[simp] theorem typeIIBlockTournamentEmbedding_apply (D : Digraph V) (C : Matrix V V ℕ)
    (v : V) : D.typeIIBlockTournamentEmbedding C v = .inl v := rfl

/-- If `D` is a tournament, then `typeIIBlockTournament D C` is a tournament for every matrix
`C : Matrix V V ℕ`. -/
theorem IsTournament.typeIIBlockTournament_isTournament {D : Digraph V} (hD : D.IsTournament)
    {C : Matrix V V ℕ} : (typeIIBlockTournament D C).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨fun x ↦ ?_, fun x y hne ↦ ?_⟩
  · rcases x with v | u | z <;> simp [hD.isLoopless.not_adj_self]
  · rcases x with v₁ | u₁ | z₁ <;> rcases y with v₂ | u₂ | z₂
    · exact hD.adj_iff_not_adj (fun h ↦ hne (congrArg Sum.inl h))
    · simp
    · simp
    · simp
    · simp only [typeIIBlockTournament_adj_inr_inl_inr_inl, reverse_adj]
      exact hD.adj_iff_not_adj (fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inl) h.symm))
    · simp
    · simp
    · simp
    · exact absurd (congrArg (Sum.inr ∘ Sum.inr) (Subsingleton.elim z₁ z₂)) hne

@[simp] theorem typeIIBlockTournament_adjMatrix_inl_inl (D : Digraph V) (C : Matrix V V ℕ)
    (i j : V) :
    (typeIIBlockTournament D C).adjMatrix ℕ (.inl i) (.inl j) = D.adjMatrix ℕ i j := by
  classical
  simp [adjMatrix_apply]

@[simp] theorem typeIIBlockTournament_adjMatrix_inr_inl_inr_inl (D : Digraph V)
    (C : Matrix V V ℕ) (i j : V) :
    (typeIIBlockTournament D C).adjMatrix ℕ (.inr (.inl i)) (.inr (.inl j)) =
      (D.adjMatrix ℕ)ᵀ i j := by
  classical
  simp [adjMatrix_apply]

theorem typeIIBlockTournament_adjMatrix_inl_inr_inl (D : Digraph V) {C : Matrix V V ℕ}
    {i j : V} (hC : C i j = 0 ∨ C i j = 1) :
    (typeIIBlockTournament D C).adjMatrix ℕ (.inl i) (.inr (.inl j)) = C i j := by
  classical
  simp only [adjMatrix_apply, typeIIBlockTournament_adj_inl_inr_inl]
  rcases hC with h0 | h1
  · simp [h0]
  · simp [h1]

theorem typeIIBlockTournament_adjMatrix_inr_inl_inl (D : Digraph V) {C : Matrix V V ℕ}
    {i j : V} (hC : C j i = 0 ∨ C j i = 1) :
    (typeIIBlockTournament D C).adjMatrix ℕ (.inr (.inl i)) (.inl j) = 1 - C j i := by
  classical
  simp only [adjMatrix_apply, typeIIBlockTournament_adj_inr_inl_inl]
  rcases hC with h0 | h1
  · simp [h0]
  · simp [h1]

@[simp] theorem typeIIBlockTournament_adjMatrix_inl_inr_inr (D : Digraph V) (C : Matrix V V ℕ)
    (i : V) (z : Unit) :
    (typeIIBlockTournament D C).adjMatrix ℕ (.inl i) (.inr (.inr z)) = 0 := by
  classical
  simp [adjMatrix_apply]

@[simp] theorem typeIIBlockTournament_adjMatrix_inr_inl_inr_inr (D : Digraph V)
    (C : Matrix V V ℕ) (i : V) (z : Unit) :
    (typeIIBlockTournament D C).adjMatrix ℕ (.inr (.inl i)) (.inr (.inr z)) = 1 := by
  classical
  simp [adjMatrix_apply]

@[simp] theorem typeIIBlockTournament_adjMatrix_inr_inr_inl (D : Digraph V) (C : Matrix V V ℕ)
    (z : Unit) (j : V) :
    (typeIIBlockTournament D C).adjMatrix ℕ (.inr (.inr z)) (.inl j) = 1 := by
  classical
  simp [adjMatrix_apply]

@[simp] theorem typeIIBlockTournament_adjMatrix_inr_inr_inr_inl (D : Digraph V)
    (C : Matrix V V ℕ) (z : Unit) (j : V) :
    (typeIIBlockTournament D C).adjMatrix ℕ (.inr (.inr z)) (.inr (.inl j)) = 0 := by
  classical
  simp [adjMatrix_apply]

@[simp] theorem typeIIBlockTournament_adjMatrix_inr_inr_inr_inr (D : Digraph V)
    (C : Matrix V V ℕ) (z₁ z₂ : Unit) :
    (typeIIBlockTournament D C).adjMatrix ℕ (.inr (.inr z₁)) (.inr (.inr z₂)) = 0 := by
  classical
  simp [adjMatrix_apply]

/-- For a `{0, 1}`-valued matrix `C`, the adjacency matrix of `typeIIBlockTournament D C` equals
the block matrix `[[A, C, 0], [(J - C)ᵀ, Aᵀ, 1], [1, 0, 0]]`, where `A = D.adjMatrix ℕ`. -/
theorem typeIIBlockTournament_adjMatrix_eq (D : Digraph V) {C : Matrix V V ℕ}
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1) :
    (typeIIBlockTournament D C).adjMatrix ℕ =
      Matrix.of fun x y ↦
        match x, y with
        | .inl i, .inl j => D.adjMatrix ℕ i j
        | .inl i, .inr (.inl j) => C i j
        | .inl _, .inr (.inr _) => 0
        | .inr (.inl i), .inl j => (Matrix.of (fun _ _ ↦ (1 : ℕ)) - C)ᵀ i j
        | .inr (.inl i), .inr (.inl j) => (D.adjMatrix ℕ)ᵀ i j
        | .inr (.inl _), .inr (.inr _) => 1
        | .inr (.inr _), .inl _ => 1
        | .inr (.inr _), .inr (.inl _) => 0
        | .inr (.inr _), .inr (.inr _) => 0 := by
  ext x y
  rcases x with i | i | z₁ <;> rcases y with j | j | z₂
  · exact typeIIBlockTournament_adjMatrix_inl_inl D C i j
  · exact typeIIBlockTournament_adjMatrix_inl_inr_inl D (hC i j)
  · exact typeIIBlockTournament_adjMatrix_inl_inr_inr D C i z₂
  · rw [typeIIBlockTournament_adjMatrix_inr_inl_inl D (hC j i)]
    rfl
  · exact typeIIBlockTournament_adjMatrix_inr_inl_inr_inl D C i j
  · exact typeIIBlockTournament_adjMatrix_inr_inl_inr_inr D C i z₂
  · exact typeIIBlockTournament_adjMatrix_inr_inr_inl D C z₁ j
  · exact typeIIBlockTournament_adjMatrix_inr_inr_inr_inl D C z₁ j
  · exact typeIIBlockTournament_adjMatrix_inr_inr_inr_inr D C z₁ z₂

private lemma sum_col_le_card_of_zero_or_one [Fintype V] {C : Matrix V V ℕ}
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1) (j : V) :
    ∑ i : V, C i j ≤ Fintype.card V := by
  calc
    ∑ i : V, C i j ≤ ∑ _i : V, (1 : ℕ) := Finset.sum_le_sum fun i _ ↦ by
      rcases hC i j with h0 | h1 <;> omega
    _ = Fintype.card V := by simp

private lemma sum_sub_col_of_zero_or_one [Fintype V] {C : Matrix V V ℕ}
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1) (j : V) :
    ∑ i : V, (1 - C i j) = Fintype.card V - ∑ i : V, C i j := by
  have hle := sum_col_le_card_of_zero_or_one hC j
  have hadd : ∑ i : V, (1 - C i j) + ∑ i : V, C i j = Fintype.card V := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ i : V, (1 - C i j + C i j) = ∑ _i : V, (1 : ℕ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases hC i j with h0 | h1 <;> omega
      _ = Fintype.card V := by simp
  omega

/-- Outdegree of `Sum.inl i` in `typeIIBlockTournament D C` when `C` is `{0, 1}`-valued. -/
theorem typeIIBlockTournament_outDegree_inl [Fintype V] (D : Digraph V) {C : Matrix V V ℕ}
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1) (i : V) :
    (typeIIBlockTournament D C).outDegree (.inl i) = D.outDegree i + ∑ j : V, C i j := by
  rw [← rowSum_adjMatrix_eq_outDegree]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, typeIIBlockTournament_adjMatrix_inl_inl,
    typeIIBlockTournament_adjMatrix_inl_inr_inr, add_zero]
  rw [D.rowSum_adjMatrix_eq_outDegree i]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ typeIIBlockTournament_adjMatrix_inl_inr_inl D (hC i j)

/-- Outdegree of `Sum.inr (Sum.inl j)` in `typeIIBlockTournament D C` when `C` is `{0, 1}`-valued.
-/
theorem typeIIBlockTournament_outDegree_inr_inl [Fintype V] (D : Digraph V) {C : Matrix V V ℕ}
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1) (j : V) :
    (typeIIBlockTournament D C).outDegree (.inr (.inl j)) =
      (Fintype.card V - ∑ i : V, C i j) + D.inDegree j + 1 := by
  rw [← rowSum_adjMatrix_eq_outDegree]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique,
    typeIIBlockTournament_adjMatrix_inr_inl_inr_inl,
    typeIIBlockTournament_adjMatrix_inr_inl_inr_inr, Matrix.transpose_apply]
  have h1 : ∑ i : V, (typeIIBlockTournament D C).adjMatrix ℕ (.inr (.inl j)) (.inl i) =
      Fintype.card V - ∑ i : V, C i j := by
    calc
      ∑ i : V, (typeIIBlockTournament D C).adjMatrix ℕ (.inr (.inl j)) (.inl i)
          = ∑ i : V, (1 - C i j) := Finset.sum_congr rfl fun i _ ↦
              typeIIBlockTournament_adjMatrix_inr_inl_inl D (hC i j)
      _ = Fintype.card V - ∑ i : V, C i j := sum_sub_col_of_zero_or_one hC j
  have h2 : ∑ i : V, D.adjMatrix ℕ i j = D.inDegree j := D.colSum_adjMatrix_eq_inDegree j
  rw [h1, h2, add_assoc]

/-- Outdegree of the apex `Sum.inr (Sum.inr ())` in `typeIIBlockTournament D C`. -/
@[simp] theorem typeIIBlockTournament_outDegree_inr_inr [Fintype V] (D : Digraph V)
    (C : Matrix V V ℕ) :
    (typeIIBlockTournament D C).outDegree (.inr (.inr ())) = Fintype.card V := by
  rw [← rowSum_adjMatrix_eq_outDegree]
  simp [Fintype.sum_sum_type]

/-- Indegree of the apex `Sum.inr (Sum.inr ())` in `typeIIBlockTournament D C`. -/
@[simp] theorem typeIIBlockTournament_inDegree_inr_inr [Fintype V] (D : Digraph V)
    (C : Matrix V V ℕ) :
    (typeIIBlockTournament D C).inDegree (.inr (.inr ())) = Fintype.card V := by
  rw [← colSum_adjMatrix_eq_inDegree]
  simp [Fintype.sum_sum_type]

/-- For a tournament `D` and a `{0, 1}`-valued matrix `C`, `typeIIBlockTournament D C` is a
regular tournament if and only if every `i`-th row sum and every `j`-th column sum of `C` equals
`Fintype.card V - D.outDegree i` (resp. `Fintype.card V - D.outDegree j`). -/
theorem IsTournament.typeIIBlockTournament_isRegular_iff [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {C : Matrix V V ℕ} (hC : ∀ i j, C i j = 0 ∨ C i j = 1) :
    (typeIIBlockTournament D C).IsRegularTournament ↔
      (∀ i, ∑ j : V, C i j = Fintype.card V - D.outDegree i) ∧
        (∀ j, ∑ i : V, C i j = Fintype.card V - D.outDegree j) := by
  have hT : (typeIIBlockTournament D C).IsTournament := hD.typeIIBlockTournament_isTournament
  have hcard : Fintype.card (V ⊕ V ⊕ Unit) = 2 * Fintype.card V + 1 := by
    simp only [Fintype.card_sum, Fintype.card_unique]
    ring
  have hdeg_iff : ∀ x : V ⊕ V ⊕ Unit,
      (typeIIBlockTournament D C).inDegree x = (typeIIBlockTournament D C).outDegree x ↔
        (typeIIBlockTournament D C).outDegree x = Fintype.card V := by
    intro x
    have hsum := hT.outDegree_add_inDegree x
    rw [hcard] at hsum
    omega
  rw [isRegularTournament_iff]
  refine ⟨fun ⟨_, hreg⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hrow, hcol⟩ ↦ ⟨hT, fun x ↦ ?_⟩⟩
  · have hout := (hdeg_iff (.inl i)).mp (hreg (.inl i))
    rw [typeIIBlockTournament_outDegree_inl D hC i] at hout
    have hDdeg := hD.outDegree_add_inDegree i
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  · have hout := (hdeg_iff (.inr (.inl j))).mp (hreg (.inr (.inl j)))
    rw [typeIIBlockTournament_outDegree_inr_inl D hC j] at hout
    have hDdeg := hD.outDegree_add_inDegree j
    have hcolle := sum_col_le_card_of_zero_or_one hC j
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨j⟩
    omega
  · rw [hdeg_iff x]
    rcases x with i | j | ⟨⟩
    · rw [typeIIBlockTournament_outDegree_inl D hC i, hrow i]
      have hDdeg := hD.outDegree_add_inDegree i
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
      omega
    · rw [typeIIBlockTournament_outDegree_inr_inl D hC j, hcol j]
      have hDdeg := hD.outDegree_add_inDegree j
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨j⟩
      omega
    · exact typeIIBlockTournament_outDegree_inr_inr D C

/-- Explicit digraph isomorphism between the induced out-neighborhood of the apex
`Sum.inr (Sum.inr ())` in `typeIIBlockTournament D C` and `D`. -/
def typeIIBlockTournamentOutIso (D : Digraph V) (C : Matrix V V ℕ) :
    ((typeIIBlockTournament D C).induce
        ((typeIIBlockTournament D C).outNeighborSet (.inr (.inr ())))).Iso D where
  toFun x := match x with
    | ⟨.inl v, _⟩ => v
    | ⟨.inr (.inl u), h⟩ =>
      False.elim ((typeIIBlockTournament_adj_inr_inr_inr_inl D C () u).mp
        (mem_outNeighborSet_iff.mp h))
    | ⟨.inr (.inr z), h⟩ =>
      False.elim ((typeIIBlockTournament_adj_inr_inr_inr_inr D C () z).mp
        (mem_outNeighborSet_iff.mp h))
  invFun v := ⟨.inl v, mem_outNeighborSet_iff.mpr trivial⟩
  left_inv x := by
    rcases x with ⟨v | u | z, hx⟩
    · rfl
    · simp only [mem_outNeighborSet_iff, typeIIBlockTournament_adj_inr_inr_inr_inl] at hx
    · simp only [mem_outNeighborSet_iff, typeIIBlockTournament_adj_inr_inr_inr_inr] at hx
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    rcases x with ⟨v₁ | u₁ | z₁, hx⟩ <;> rcases y with ⟨v₂ | u₂ | z₂, hy⟩
    · simp [induce_adj]
    all_goals
      simp only [mem_outNeighborSet_iff, typeIIBlockTournament_adj_inr_inr_inr_inl,
        typeIIBlockTournament_adj_inr_inr_inr_inr] at hx hy

/-- Explicit digraph isomorphism between the induced in-neighborhood of the apex
`Sum.inr (Sum.inr ())` in `typeIIBlockTournament D C` and `D.reverse`. -/
def typeIIBlockTournamentInIso (D : Digraph V) (C : Matrix V V ℕ) :
    ((typeIIBlockTournament D C).induce
        ((typeIIBlockTournament D C).inNeighborSet (.inr (.inr ())))).Iso D.reverse where
  toFun x := match x with
    | ⟨.inr (.inl u), _⟩ => u
    | ⟨.inl v, h⟩ =>
      False.elim ((typeIIBlockTournament_adj_inl_inr_inr D C v ()).mp
        (mem_inNeighborSet_iff.mp h))
    | ⟨.inr (.inr z), h⟩ =>
      False.elim ((typeIIBlockTournament_adj_inr_inr_inr_inr D C z ()).mp
        (mem_inNeighborSet_iff.mp h))
  invFun u := ⟨.inr (.inl u), mem_inNeighborSet_iff.mpr trivial⟩
  left_inv x := by
    rcases x with ⟨v | u | z, hx⟩
    · simp only [mem_inNeighborSet_iff, typeIIBlockTournament_adj_inl_inr_inr] at hx
    · rfl
    · simp only [mem_inNeighborSet_iff, typeIIBlockTournament_adj_inr_inr_inr_inr] at hx
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    rcases x with ⟨v₁ | u₁ | z₁, hx⟩ <;> rcases y with ⟨v₂ | u₂ | z₂, hy⟩
    · simp only [mem_inNeighborSet_iff, typeIIBlockTournament_adj_inl_inr_inr] at hx
    · simp only [mem_inNeighborSet_iff, typeIIBlockTournament_adj_inl_inr_inr] at hx
    · simp only [mem_inNeighborSet_iff, typeIIBlockTournament_adj_inl_inr_inr] at hx
    · simp only [mem_inNeighborSet_iff, typeIIBlockTournament_adj_inl_inr_inr] at hy
    · simp [induce_adj]
    all_goals
      simp only [mem_inNeighborSet_iff, typeIIBlockTournament_adj_inr_inr_inr_inr] at hx hy

@[simp] theorem typeIIBlockTournamentOutIso_apply (D : Digraph V) (C : Matrix V V ℕ) (v : V)
    (hv : Sum.inl v ∈ (typeIIBlockTournament D C).outNeighborSet (.inr (.inr ()))) :
    typeIIBlockTournamentOutIso D C ⟨.inl v, hv⟩ = v := rfl

@[simp] theorem typeIIBlockTournamentOutIso_symm_apply (D : Digraph V) (C : Matrix V V ℕ)
    (v : V) :
    (typeIIBlockTournamentOutIso D C).symm v =
      ⟨.inl v, mem_outNeighborSet_iff.mpr trivial⟩ := rfl

@[simp] theorem typeIIBlockTournamentInIso_apply (D : Digraph V) (C : Matrix V V ℕ) (u : V)
    (hu : Sum.inr (.inl u) ∈ (typeIIBlockTournament D C).inNeighborSet (.inr (.inr ()))) :
    typeIIBlockTournamentInIso D C ⟨.inr (.inl u), hu⟩ = u := rfl

@[simp] theorem typeIIBlockTournamentInIso_symm_apply (D : Digraph V) (C : Matrix V V ℕ)
    (u : V) :
    (typeIIBlockTournamentInIso D C).symm u =
      ⟨.inr (.inl u), mem_inNeighborSet_iff.mpr trivial⟩ := rfl

/-- Explicit digraph isomorphism between the induced in-neighborhood of the apex
`Sum.inr (Sum.inr ())` in `typeIIBlockTournament D C` and the converse of its induced
out-neighborhood. -/
def typeIIBlockTournamentInReverseOutIso (D : Digraph V) (C : Matrix V V ℕ) :
    ((typeIIBlockTournament D C).induce
        ((typeIIBlockTournament D C).inNeighborSet (.inr (.inr ())))).Iso
      ((typeIIBlockTournament D C).induce
        ((typeIIBlockTournament D C).outNeighborSet (.inr (.inr ())))).reverse :=
  (typeIIBlockTournamentInIso D C).trans
    { toEquiv := (typeIIBlockTournamentOutIso D C).symm.toEquiv
      map_rel_iff' := fun {u₁ u₂} ↦ by
        simp only [reverse_adj]
        exact (typeIIBlockTournamentOutIso D C).symm.map_rel_iff }

/-- `typeIIBlockTournament D C` is a Type-II regular tournament if and only if it is a regular
tournament, witnessed at the apex `Sum.inr (Sum.inr ())`. -/
theorem typeIIBlockTournament_isTypeIIRegularTournament_iff_isRegularTournament [Fintype V]
    (D : Digraph V) (C : Matrix V V ℕ) :
    (typeIIBlockTournament D C).IsTypeIIRegularTournament ↔
      (typeIIBlockTournament D C).IsRegularTournament := by
  rw [isTypeIIRegularTournament_iff]
  exact ⟨fun h ↦ h.1, fun hreg ↦
    ⟨hreg, .inr (.inr ()), ⟨typeIIBlockTournamentInReverseOutIso D C⟩⟩⟩

/-- Every regular `typeIIBlockTournament D C` is a Type-II regular tournament. -/
theorem typeIIBlockTournament_isTypeIIRegularTournament_of_isRegular [Fintype V]
    {D : Digraph V} {C : Matrix V V ℕ}
    (hreg : (typeIIBlockTournament D C).IsRegularTournament) :
    (typeIIBlockTournament D C).IsTypeIIRegularTournament :=
  (typeIIBlockTournament_isTypeIIRegularTournament_iff_isRegularTournament D C).mpr hreg

/-- For a tournament `D` and a `{0, 1}`-valued matrix `C`, `typeIIBlockTournament D C` is a
Type-II regular tournament if and only if every `i`-th row sum and every `j`-th column sum of `C`
equals `Fintype.card V - D.outDegree i` (resp. `Fintype.card V - D.outDegree j`). -/
theorem IsTournament.typeIIBlockTournament_isTypeIIRegularTournament_iff [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) {C : Matrix V V ℕ}
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1) :
    (typeIIBlockTournament D C).IsTypeIIRegularTournament ↔
      (∀ i, ∑ j : V, C i j = Fintype.card V - D.outDegree i) ∧
        (∀ j, ∑ i : V, C i j = Fintype.card V - D.outDegree j) := by
  rw [typeIIBlockTournament_isTypeIIRegularTournament_iff_isRegularTournament,
    hD.typeIIBlockTournament_isRegular_iff hC]

end TypeIIBlockConstruction

/-! ### 4. Concrete Witnesses on `Fin 3` -/

section Witnesses

/-- The adjacency matrix of `cycTournamentFinThree` is a tournament matrix. -/
theorem isTournamentMatrix_cycTournamentFinThree :
    IsTournamentMatrix (cycTournamentFinThree.adjMatrix ℕ) :=
  isTournament_cycTournamentFinThree.adjMatrix_isTournamentMatrix

/-- The `3 × 3` all-ones matrix is not a tournament matrix. -/
theorem not_isTournamentMatrix_allOnes_fin3 :
    ¬ IsTournamentMatrix (Matrix.of fun _ _ : Fin 3 ↦ 1) := by
  intro h
  have hdiag := ((isTournamentMatrix_iff_entrywise.mp h).2.1 0)
  simp at hdiag

/-- The `7`-vertex Type-I clone extension of `cycTournamentFinThree` is a Type-I regular
tournament. -/
theorem isTypeIRegularTournament_typeICloneExtension_cycTournamentFinThree :
    (typeICloneExtension cycTournamentFinThree).IsTypeIRegularTournament :=
  isTournament_cycTournamentFinThree.typeICloneExtension_isTypeIRegularTournament

/-- The `7`-vertex Type-I clone extension of the non-regular transitive tournament
`ofLinearOrder (Fin 3)` is a Type-I regular tournament containing it. -/
theorem isTypeIRegularTournament_typeICloneExtension_ofLinearOrder_fin3 :
    (typeICloneExtension
      (ofLinearOrder (inferInstance : LinearOrder (Fin 3)))).IsTypeIRegularTournament :=
  IsTournament.typeICloneExtension_isTypeIRegularTournament (isTournament_ofLinearOrder _)

/-- Explicit `3 × 3` `{0, 1}`-matrix with row sums and column sums `(1, 2, 3)` realizing the
Type-II block construction for `ofLinearOrder (Fin 3)`. -/
def typeIIWitnessCFinThree : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ if 2 ≤ i.1 + j.1 then 1 else 0

@[simp] theorem typeIIWitnessCFinThree_apply (i j : Fin 3) :
    typeIIWitnessCFinThree i j = if 2 ≤ i.1 + j.1 then 1 else 0 := rfl

private lemma outDegree_ofLinearOrder_fin3 (i : Fin 3) :
    (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).outDegree i = 2 - i.1 := by
  have hfilter :
      (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).outDegree i =
        #(Finset.univ.filter fun j : Fin 3 ↦ i < j) := by
    classical
    rw [outDegree_eq_card_filter]
    congr 1
    ext j
    simp
  rw [hfilter]
  fin_cases i <;> decide

/-- Explicit `7`-vertex Type-II regular tournament extending the non-regular transitive tournament
`ofLinearOrder (Fin 3)` via `typeIIWitnessCFinThree`. -/
theorem isTypeIIRegularTournament_typeIIBlockTournament_ofLinearOrder_fin3 :
    (typeIIBlockTournament (ofLinearOrder (inferInstance : LinearOrder (Fin 3)))
      typeIIWitnessCFinThree).IsTypeIIRegularTournament := by
  have hD : (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsTournament :=
    isTournament_ofLinearOrder _
  have hC : ∀ i j, typeIIWitnessCFinThree i j = 0 ∨ typeIIWitnessCFinThree i j = 1 := fun i j ↦ by
    simp only [typeIIWitnessCFinThree_apply]
    split_ifs <;> simp
  rw [hD.typeIIBlockTournament_isTypeIIRegularTournament_iff hC]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [outDegree_ofLinearOrder_fin3 i, Fintype.card_fin]
    fin_cases i <;> decide
  · rw [outDegree_ofLinearOrder_fin3 j, Fintype.card_fin]
    fin_cases j <;> decide

/-- Sharpness witness: taking `C = 0` on `ofLinearOrder (Fin 3)` still yields a tournament via
`typeIIBlockTournament`, but not a regular tournament. -/
theorem not_isRegularTournament_typeIIBlockTournament_ofLinearOrder_fin3_zero :
    (typeIIBlockTournament (ofLinearOrder (inferInstance : LinearOrder (Fin 3))) 0).IsTournament ∧
      ¬ (typeIIBlockTournament (ofLinearOrder (inferInstance : LinearOrder (Fin 3)))
          0).IsRegularTournament := by
  have hD : (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsTournament :=
    isTournament_ofLinearOrder _
  refine ⟨hD.typeIIBlockTournament_isTournament, fun hreg ↦ ?_⟩
  have h0 : ∀ i j : Fin 3, (0 : Matrix (Fin 3) (Fin 3) ℕ) i j = 0 ∨
      (0 : Matrix (Fin 3) (Fin 3) ℕ) i j = 1 := fun _ _ ↦ .inl rfl
  have hsum := ((hD.typeIIBlockTournament_isRegular_iff h0).mp hreg).1 0
  have hout0 : (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).outDegree 0 = 2 :=
    outDegree_ofLinearOrder_fin3 0
  rw [hout0, Fintype.card_fin] at hsum
  simp at hsum

end Witnesses

end Digraph
