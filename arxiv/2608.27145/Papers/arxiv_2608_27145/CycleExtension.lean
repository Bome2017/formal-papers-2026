module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Marty, "Counting Successor-Closed
   Subsets of Functional Digraphs", arXiv:2608.27145, https://arxiv.org/abs/2608.27145. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27145.CountingPolynomial

import Mathlib.Tactic.Ring

/-!
# Cycle Extension and Polynomial Monotonicity for Functional Digraphs

This module formalizes the cycle-extension operation and its counting-polynomial inequality
(Lemma 3.9) from Section 3 of Mathias Marty, *Counting Successor-Closed Subsets of Functional
Digraphs* (`arXiv:2608.27145`), in Lean with standard Lean axioms. Both the constructive
tree-tuple version (`cycleExtendOfTrees`, `countingPoly_cycleExtendOfTrees_coeffLe`) and the
intrinsic digraph operation (`cycleExtend`, `isCycleRootedTree_cycleExtend`,
`exists_iso_cycleExtendOfTrees`, `countingPoly_cycleExtend_coeffLe`) are developed.

## Main declarations

- `cycleExtendTuple`, `cycleExtendFiber`, `cycleExtendTrees`, `cycleExtendRoots`,
  `cycleExtendOfTrees`, `isVertexRootedTree_cycleExtendTrees`,
  `isCycleRootedTree_cycleExtendOfTrees`, `cycleLen_cycleExtendOfTrees`,
  `card_cycleExtendOfTrees`, `arcCount_cycleExtendOfTrees`
- `posProportional_countingPoly_sub_cycleExtendOfTrees`, `countingPoly_cycleExtendOfTrees_coeffLe`
- `not_mem_cycleVertexSet_of_isInTreeLeaf`, `existsUnique_cycle_subtree_of_isCycleRootedTree`
- `cycleExtend`, `isCycleRootedTree_cycleExtend`, `arcCount_cycleExtend`, `cycleLen_cycleExtend`,
  `exists_iso_cycleExtendOfTrees`, `countingPoly_cycleExtend_coeffLe`

## Source correspondence

- `counting_successor_closed_subsets.tex` (Lemma 3.9):
  - Constructive cycle-tuple extension: `cycleExtendOfTrees`,
    `posProportional_countingPoly_sub_cycleExtendOfTrees`,
    `countingPoly_cycleExtendOfTrees_coeffLe`.
  - Intrinsic cycle extension on `G`: `cycleExtend`, `isCycleRootedTree_cycleExtend`,
    `arcCount_cycleExtend`, `cycleLen_cycleExtend`, `exists_iso_cycleExtendOfTrees`,
    `countingPoly_cycleExtend_coeffLe`.
-/

@[expose] public section
open Finset Function Relation
namespace Papers.arxiv_2608_27145

/-! ### Cycle Extension & Counting Polynomial Inequality -/

section CycleExtension
/-- The `(ℓ + 1)`-tuple of fiber triples `(C, (T_C, r_C))` in `Σ C : Type u, Digraph C × C`
replacing `(T i₀, r i₀)` with `leafRemove (T i₀) v` and appending `(PUnit, (⊥, PUnit.unit))`. -/
def cycleExtendTuple.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (i₀ : Fin ℓ) (v : β i₀) (hvr : v ≠ r i₀) :
    Fin (ℓ + 1) → Σ C : Type u, Digraph C × C :=
  Fin.lastCases ⟨PUnit, ⊥, PUnit.unit⟩ fun i ↦
    if i = i₀ then ⟨{u : β i₀ // u ≠ v}, leafRemove (T i₀) v, ⟨r i₀, hvr.symm⟩⟩
    else ⟨β i, T i, r i⟩

/-- Simp rule for `cycleExtendTuple` at `Fin.last ℓ`. -/
@[simp] theorem cycleExtendTuple_last.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (i₀ : Fin ℓ) (v : β i₀) (hvr : v ≠ r i₀) :
    cycleExtendTuple T r i₀ v hvr (Fin.last ℓ) = ⟨PUnit, ⊥, PUnit.unit⟩ := Fin.lastCases_last

/-- Simp rule for `cycleExtendTuple` at `i₀.castSucc`. -/
@[simp] theorem cycleExtendTuple_castSucc_eq.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (i₀ : Fin ℓ) (v : β i₀) (hvr : v ≠ r i₀) :
    cycleExtendTuple T r i₀ v hvr i₀.castSucc =
      ⟨{u : β i₀ // u ≠ v}, leafRemove (T i₀) v, ⟨r i₀, hvr.symm⟩⟩ := by simp [cycleExtendTuple]

/-- Simp rule for `cycleExtendTuple` at `i.castSucc` (`i ≠ i₀`). -/
theorem cycleExtendTuple_castSucc_ne.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (i₀ : Fin ℓ) (v : β i₀) (hvr : v ≠ r i₀)
    {i : Fin ℓ} (hi : i ≠ i₀) :
    cycleExtendTuple T r i₀ v hvr i.castSucc = ⟨β i, T i, r i⟩ := by simp [cycleExtendTuple, hi]

/-- The `(ℓ + 1)`-indexed fiber vertex types for constructive cycle extension of `(T, r)` at `v`. -/
def cycleExtendFiber.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (i₀ : Fin ℓ) (v : β i₀) (hvr : v ≠ r i₀)
    (j : Fin (ℓ + 1)) : Type u := (cycleExtendTuple T r i₀ v hvr j).1

/-- The `(ℓ + 1)`-tuple of fiber trees for constructive cycle extension of `(T, r)` at leaf `v`. -/
def cycleExtendTrees.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (i₀ : Fin ℓ) (v : β i₀) (hvr : v ≠ r i₀)
    (j : Fin (ℓ + 1)) : Digraph (cycleExtendFiber T r i₀ v hvr j) :=
  (cycleExtendTuple T r i₀ v hvr j).2.1

/-- The `(ℓ + 1)`-tuple of fiber roots for constructive cycle extension of `(T, r)` at leaf `v`. -/
def cycleExtendRoots.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (i₀ : Fin ℓ) (v : β i₀) (hvr : v ≠ r i₀)
    (j : Fin (ℓ + 1)) : cycleExtendFiber T r i₀ v hvr j :=
  (cycleExtendTuple T r i₀ v hvr j).2.2

/-- Constructive cycle extension `cycleRootedOfTrees (cycleExtendTrees ...) (cycleExtendRoots ...)`.
-/
def cycleExtendOfTrees.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (i₀ : Fin ℓ) (v : β i₀) (hvr : v ≠ r i₀) :
    Digraph (Σ j : Fin (ℓ + 1), cycleExtendFiber T r i₀ v hvr j) :=
  cycleRootedOfTrees (cycleExtendTrees T r i₀ v hvr) (cycleExtendRoots T r i₀ v hvr)

lemma cycleExtendOfTrees_def.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (i₀ : Fin ℓ) (v : β i₀) (hvr : v ≠ r i₀) :
    cycleExtendOfTrees T r i₀ v hvr =
      cycleRootedOfTrees (cycleExtendTrees T r i₀ v hvr) (cycleExtendRoots T r i₀ v hvr) := rfl

private lemma isVertexRootedTree_fiberTuple.{u} {d₁ d₂ : Σ C : Type u, Digraph C × C}
    (h : d₁ = d₂) :
    IsVertexRootedTree d₁.2.1 d₁.2.2 ↔ IsVertexRootedTree d₂.2.1 d₂.2.2 := by cases h; rfl

private lemma countingPoly_fiberTuple.{u} {d₁ d₂ : Σ C : Type u, Digraph C × C} (h : d₁ = d₂)
    (inst₁ : Fintype d₁.1) (inst₂ : Fintype d₂.1) :
    @countingPoly d₁.1 inst₁ d₁.2.1 = @countingPoly d₂.1 inst₂ d₂.2.1 := by
  cases h; cases Subsingleton.elim inst₁ inst₂; rfl

private lemma card_fiberTuple.{u} {d₁ d₂ : Σ C : Type u, Digraph C × C} (h : d₁ = d₂)
    (inst₁ : Fintype d₁.1) (inst₂ : Fintype d₂.1) :
    @Fintype.card d₁.1 inst₁ = @Fintype.card d₂.1 inst₂ := by
  cases h; cases Subsingleton.elim inst₁ inst₂; rfl

/-- `Fintype` instance on each fiber of `cycleExtendFiber`. -/
noncomputable instance instFintypeCycleExtendFiber.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    [∀ i, Finite (β i)] (T : ∀ i, Digraph (β i)) (r : ∀ i, β i)
    (i₀ : Fin ℓ) (v : β i₀) (hvr : v ≠ r i₀) (j : Fin (ℓ + 1)) :
    Fintype (cycleExtendFiber T r i₀ v hvr j) := by
  have : Finite (cycleExtendFiber T r i₀ v hvr j) := by
    refine j.lastCases ?_ fun i ↦ ?_
    · change Finite (cycleExtendTuple T r i₀ v hvr (Fin.last ℓ)).1
      rw [cycleExtendTuple_last]; infer_instance
    · by_cases hi : i = i₀
      · subst hi; change Finite (cycleExtendTuple T r i v hvr i.castSucc).1
        rw [cycleExtendTuple_castSucc_eq]; exact Subtype.finite
      · change Finite (cycleExtendTuple T r i₀ v hvr i.castSucc).1
        rw [cycleExtendTuple_castSucc_ne T r i₀ v hvr hi]; infer_instance
  exact Fintype.ofFinite _

/-- Every fiber of `cycleExtendTrees` is a vertex-rooted tree when `(T i, r i)` are finite
vertex-rooted trees and `v` is a non-root leaf of `T i₀`. -/
theorem isVertexRootedTree_cycleExtendTrees.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    [∀ i, Finite (β i)] {T : ∀ i, Digraph (β i)} {r : ∀ i, β i}
    {i₀ : Fin ℓ} {v : β i₀} (hT : ∀ i, IsVertexRootedTree (T i) (r i))
    (hv : (T i₀).IsInTreeLeaf v) (hvr : v ≠ r i₀) (j : Fin (ℓ + 1)) :
    IsVertexRootedTree (cycleExtendTrees T r i₀ v hvr j) (cycleExtendRoots T r i₀ v hvr j) := by
  refine j.lastCases ?_ fun i ↦ ?_
  · rw [show IsVertexRootedTree (cycleExtendTrees T r i₀ v hvr (Fin.last ℓ))
        (cycleExtendRoots T r i₀ v hvr (Fin.last ℓ)) ↔
        IsVertexRootedTree (⊥ : Digraph PUnit) PUnit.unit from
      isVertexRootedTree_fiberTuple (cycleExtendTuple_last T r i₀ v hvr)]
    exact (isVertexRootedTree_iff_functional_acyclic_sink_reach
      (G := (⊥ : Digraph PUnit)) (r := PUnit.unit)).mpr
      ⟨isFunctional_bot, Digraph.isAcyclic_bot, fun _ h ↦ h, fun ⟨⟩ ↦ .refl⟩
  · by_cases hi : i = i₀
    · subst hi
      rw [show IsVertexRootedTree (cycleExtendTrees T r i v hvr i.castSucc)
          (cycleExtendRoots T r i v hvr i.castSucc) ↔
          IsVertexRootedTree (leafRemove (T i) v) ⟨r i, hvr.symm⟩ from
        isVertexRootedTree_fiberTuple (cycleExtendTuple_castSucc_eq T r i v hvr)]
      exact isVertexRootedTree_leafRemove (hT i) hv hvr
    · rw [show IsVertexRootedTree (cycleExtendTrees T r i₀ v hvr i.castSucc)
          (cycleExtendRoots T r i₀ v hvr i.castSucc) ↔ IsVertexRootedTree (T i) (r i) from
        isVertexRootedTree_fiberTuple (cycleExtendTuple_castSucc_ne T r i₀ v hvr hi)]
      exact hT i

/-- For `1 ≤ ℓ`, `cycleExtendOfTrees` is a cycle-rooted tree (since `2 ≤ ℓ + 1`). -/
theorem isCycleRootedTree_cycleExtendOfTrees.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    [∀ i, Finite (β i)] {T : ∀ i, Digraph (β i)} {r : ∀ i, β i}
    {i₀ : Fin ℓ} {v : β i₀} (hℓ : 1 ≤ ℓ) (hT : ∀ i, IsVertexRootedTree (T i) (r i))
    (hv : (T i₀).IsInTreeLeaf v) (hvr : v ≠ r i₀) :
    IsCycleRootedTree (cycleExtendOfTrees T r i₀ v hvr) :=
  isCycleRootedTree_cycleRootedOfTrees (by omega) (isVertexRootedTree_cycleExtendTrees hT hv hvr)

/-- For `1 ≤ ℓ`, `cycleExtendOfTrees` has cycle length `ℓ + 1`. -/
@[simp] theorem cycleLen_cycleExtendOfTrees.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    [∀ i, Finite (β i)] {T : ∀ i, Digraph (β i)} {r : ∀ i, β i}
    {i₀ : Fin ℓ} {v : β i₀} (hℓ : 1 ≤ ℓ) (hT : ∀ i, IsVertexRootedTree (T i) (r i))
    (hv : (T i₀).IsInTreeLeaf v) (hvr : v ≠ r i₀) :
    cycleLen (cycleExtendOfTrees T r i₀ v hvr) = ℓ + 1 :=
  cycleLen_cycleRootedOfTrees (by omega) (isVertexRootedTree_cycleExtendTrees hT hv hvr)

/-- Constructive cycle extension preserves the total vertex count. -/
theorem card_cycleExtendOfTrees.{u} {ℓ : ℕ} {β : Fin ℓ → Type u} [∀ i, Fintype (β i)]
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (i₀ : Fin ℓ) (v : β i₀) (hvr : v ≠ r i₀) :
    Fintype.card (Σ j : Fin (ℓ + 1), cycleExtendFiber T r i₀ v hvr j) =
      Fintype.card (Σ i : Fin ℓ, β i) := by
  classical
  have hlast : Fintype.card (cycleExtendFiber T r i₀ v hvr (Fin.last ℓ)) = 1 :=
    (card_fiberTuple (cycleExtendTuple_last T r i₀ v hvr)
      (instFintypeCycleExtendFiber T r i₀ v hvr (Fin.last ℓ)) inferInstance).trans
      Fintype.card_punit
  have heq_i₀ : Fintype.card (cycleExtendFiber T r i₀ v hvr i₀.castSucc) =
      Fintype.card {u : β i₀ // u ≠ v} :=
    card_fiberTuple (cycleExtendTuple_castSucc_eq T r i₀ v hvr)
      (instFintypeCycleExtendFiber T r i₀ v hvr i₀.castSucc) inferInstance
  have hrest : (∑ i ∈ Finset.univ.erase i₀,
      Fintype.card (cycleExtendFiber T r i₀ v hvr i.castSucc)) =
      ∑ i ∈ Finset.univ.erase i₀, Fintype.card (β i) :=
    Finset.sum_congr rfl fun i hi ↦ card_fiberTuple
      (cycleExtendTuple_castSucc_ne T r i₀ v hvr (Finset.ne_of_mem_erase hi))
      (instFintypeCycleExtendFiber T r i₀ v hvr i.castSucc) inferInstance
  simp only [Fintype.card_sigma]
  rw [Fin.sum_univ_castSucc, hlast,
    ← Finset.add_sum_erase Finset.univ (fun i : Fin ℓ ↦
      Fintype.card (cycleExtendFiber T r i₀ v hvr i.castSucc)) (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ (fun i : Fin ℓ ↦ Fintype.card (β i)) (Finset.mem_univ i₀),
    heq_i₀, hrest]
  have hv_card := card_leafRemove v; omega

/-- For `2 ≤ ℓ`, constructive cycle extension preserves `arcCount`. -/
theorem arcCount_cycleExtendOfTrees.{u} {ℓ : ℕ} {β : Fin ℓ → Type u} [∀ i, Fintype (β i)]
    {T : ∀ i, Digraph (β i)} {r : ∀ i, β i} {i₀ : Fin ℓ} {v : β i₀}
    (hℓ : 2 ≤ ℓ) (hT : ∀ i, IsVertexRootedTree (T i) (r i))
    (hv : (T i₀).IsInTreeLeaf v) (hvr : v ≠ r i₀) :
    (cycleExtendOfTrees T r i₀ v hvr).arcCount = (cycleRootedOfTrees T r).arcCount := by
  rw [(isCycleRootedTree_cycleExtendOfTrees (by omega) hT hv hvr).arcCount_eq_card,
    (isCycleRootedTree_cycleRootedOfTrees hℓ hT).arcCount_eq_card, card_cycleExtendOfTrees]

private lemma countingPoly_sub_cycleExtendOfTrees_eq.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    [∀ i, Fintype (β i)] {T : ∀ i, Digraph (β i)} {r : ∀ i, β i}
    {i₀ : Fin ℓ} [DecidableEq (β i₀)] {v : β i₀}
    (hℓ : 1 ≤ ℓ) (hT : ∀ i, IsVertexRootedTree (T i) (r i))
    (hv : (T i₀).IsInTreeLeaf v) (hvr : v ≠ r i₀) :
    countingPoly (cycleRootedOfTrees T r) - countingPoly (cycleExtendOfTrees T r i₀ v hvr) =
      (∏ i ∈ Finset.univ.erase i₀, (countingPoly (T i) - 1)) *
        ((countingPoly (T i₀) - 1) - Polynomial.X * (countingPoly (leafRemove (T i₀) v) - 1)) := by
  rw [countingPoly_cycleRootedOfTrees hℓ hT, cycleExtendOfTrees_def,
    countingPoly_cycleRootedOfTrees (by omega) (isVertexRootedTree_cycleExtendTrees hT hv hvr),
    Fin.prod_univ_castSucc]
  have hlast : countingPoly (cycleExtendTrees T r i₀ v hvr (Fin.last ℓ)) - 1 = Polynomial.X := by
    have heq := countingPoly_fiberTuple (cycleExtendTuple_last T r i₀ v hvr)
      (instFintypeCycleExtendFiber T r i₀ v hvr (Fin.last ℓ)) inferInstance
    change countingPoly (cycleExtendTrees T r i₀ v hvr (Fin.last ℓ)) =
      countingPoly (⊥ : Digraph PUnit) at heq
    rw [heq, countingPoly_bot, Fintype.card_punit, pow_one, add_sub_cancel_left]
  have hi₀_eq : countingPoly (cycleExtendTrees T r i₀ v hvr i₀.castSucc) =
      countingPoly (leafRemove (T i₀) v) :=
    countingPoly_fiberTuple (cycleExtendTuple_castSucc_eq T r i₀ v hvr)
      (instFintypeCycleExtendFiber T r i₀ v hvr i₀.castSucc) inferInstance
  have hrest : (∏ i ∈ Finset.univ.erase i₀,
      (countingPoly (cycleExtendTrees T r i₀ v hvr i.castSucc) - 1)) =
      ∏ i ∈ Finset.univ.erase i₀, (countingPoly (T i) - 1) :=
    Finset.prod_congr rfl fun i hi ↦ by
      have heq := countingPoly_fiberTuple
        (cycleExtendTuple_castSucc_ne T r i₀ v hvr (Finset.ne_of_mem_erase hi))
        (instFintypeCycleExtendFiber T r i₀ v hvr i.castSucc) inferInstance
      change countingPoly (cycleExtendTrees T r i₀ v hvr i.castSucc) = countingPoly (T i) at heq
      rw [heq]
  rw [hlast,
    ← Finset.mul_prod_erase Finset.univ (fun i : Fin ℓ ↦ countingPoly (T i) - 1)
      (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ
      (fun i : Fin ℓ ↦ countingPoly (cycleExtendTrees T r i₀ v hvr i.castSucc) - 1)
      (Finset.mem_univ i₀), hi₀_eq, hrest]; ring

/-- Positive proportionality for the difference between `countingPoly (cycleRootedOfTrees T r)` and
`countingPoly (cycleExtendOfTrees T r i₀ v hvr)`. -/
theorem posProportional_countingPoly_sub_cycleExtendOfTrees.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    [∀ i, Fintype (β i)] {T : ∀ i, Digraph (β i)} {r : ∀ i, β i}
    {i₀ : Fin ℓ} [DecidableEq (β i₀)] {v : β i₀}
    (hℓ : 1 ≤ ℓ) (hT : ∀ i, IsVertexRootedTree (T i) (r i))
    (hv : (T i₀).IsInTreeLeaf v) (hvr : v ≠ r i₀) :
    PosProportional
      (countingPoly (cycleRootedOfTrees T r) - countingPoly (cycleExtendOfTrees T r i₀ v hvr))
      ((countingPoly (T i₀) - 1) - Polynomial.X * (countingPoly (leafRemove (T i₀) v) - 1)) := by
  refine ⟨∏ i ∈ Finset.univ.erase i₀, (countingPoly (T i) - 1), ?_,
    countingPoly_sub_cycleExtendOfTrees_eq hℓ hT hv hvr⟩
  have hnonneg : ∀ s : Finset (Fin ℓ), 0 ≼ ∏ i ∈ s, (countingPoly (T i) - 1) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using zero_coeffLe_one
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact coeffLe_mul_of_nonneg (coeffLe_sub_iff.mpr (one_coeffLe_countingPoly (T a))) ih
  exact hnonneg _

/-- Constructive cycle extension coefficient-wise decreases `countingPoly` for all `1 ≤ ℓ`. -/
theorem countingPoly_cycleExtendOfTrees_coeffLe.{u} {ℓ : ℕ} {β : Fin ℓ → Type u}
    [∀ i, Fintype (β i)] {T : ∀ i, Digraph (β i)} {r : ∀ i, β i}
    {i₀ : Fin ℓ} {v : β i₀} (hℓ : 1 ≤ ℓ) (hT : ∀ i, IsVertexRootedTree (T i) (r i))
    (hv : (T i₀).IsInTreeLeaf v) (hvr : v ≠ r i₀) :
    countingPoly (cycleExtendOfTrees T r i₀ v hvr) ≼ countingPoly (cycleRootedOfTrees T r) := by
  classical
  rw [← coeffLe_sub_iff]
  refine coeffLe_zero_of_posProportional ?_
    (posProportional_countingPoly_sub_cycleExtendOfTrees hℓ hT hv hvr)
  have hleaf : 0 ≼ countingPoly (T i₀) - Polynomial.X * countingPoly (leafRemove (T i₀) v) - 1 :=
    coeffLe_sub_iff.mpr (one_coeffLe_countingPoly_sub_X_mul_leafRemove (hT i₀) hv hvr)
  have hsum : 0 ≼ (countingPoly (T i₀) - Polynomial.X * countingPoly (leafRemove (T i₀) v) - 1) +
      Polynomial.X := by simpa using Polynomial.CoeffLe.add hleaf zero_coeffLe_X
  convert hsum using 1; ring

/-- An in-tree leaf of `G` cannot lie on any directed cycle of `G`. -/
theorem not_mem_cycleVertexSet_of_isInTreeLeaf {V : Type*} {G : Digraph V} {v : V}
    (hv : G.IsInTreeLeaf v) : v ∉ cycleVertexSet G := by
  intro hcyc; rw [mem_cycleVertexSet_iff] at hcyc
  have hsrc : G.IsSource v := Digraph.isInTreeLeaf_iff_isSource.mp hv
  cases hcyc with | single h => exact hsrc v h | tail _ h => exact hsrc _ h

/-- In a finite cycle-rooted tree `G`, every leaf `v` of `G` is a non-root leaf of a unique
attached vertex-rooted subtree `subtreeAt (nonCycleGraph G) w` (`w ∈ cycleVertexSet G`). -/
theorem existsUnique_cycle_subtree_of_isCycleRootedTree {V : Type*} [Finite V] {G : Digraph V}
    {v : V} (hG : IsCycleRootedTree G) (hv : G.IsInTreeLeaf v) :
    ∃! w : V, w ∈ cycleVertexSet G ∧ ∃ hv_sub : v ∈ subtreeSet (nonCycleGraph G) w,
      (subtreeAt (nonCycleGraph G) w).IsInTreeLeaf ⟨v, hv_sub⟩ ∧
      (⟨v, hv_sub⟩ : subtreeSet (nonCycleGraph G) w) ≠ ⟨w, .refl⟩ := by
  obtain ⟨_, hfunc, ℓ, c, hℓ, hc, hreach⟩ := isCycleRootedTree_iff.mp hG
  have hrange := cycleVertexSet_eq_range_of_isCycleRootedTree hfunc hℓ hc hreach
  obtain ⟨i₀, hvi₀, huniq⟩ := existsUnique_nonCycleGraph_reach hfunc hℓ hc hreach v
  have hsrc : G.IsSource v := Digraph.isInTreeLeaf_iff_isSource.mp hv
  have hleaf_sub : ∀ {w : V} (hvw : v ∈ subtreeSet (nonCycleGraph G) w),
      (subtreeAt (nonCycleGraph G) w).IsInTreeLeaf ⟨v, hvw⟩ := fun hvw ↦ by
    rw [Digraph.isInTreeLeaf_iff_isSource]
    intro x hx; exact hsrc x.1 ((subtreeAt_adj _ _ _ _).mp hx).1
  have hne_sub : ∀ {w : V} (hw : w ∈ cycleVertexSet G) (hvw : v ∈ subtreeSet (nonCycleGraph G) w),
      (⟨v, hvw⟩ : subtreeSet (nonCycleGraph G) w) ≠ ⟨w, .refl⟩ := fun hw _ heq ↦ by
    have hvw_eq : v = _ := congrArg Subtype.val heq
    exact not_mem_cycleVertexSet_of_isInTreeLeaf hv (hvw_eq ▸ hw)
  have hci₀ : c i₀ ∈ cycleVertexSet G := hrange ▸ ⟨i₀, rfl⟩
  refine ⟨c i₀, ⟨hci₀, hvi₀, hleaf_sub hvi₀, hne_sub hci₀ hvi₀⟩, fun w hw ↦ ?_⟩
  rcases hw with ⟨hw_cyc, hvw, -⟩; rcases (hrange ▸ hw_cyc : w ∈ Set.range c) with ⟨j, rfl⟩
  exact congrArg c (huniq j hvw)

/-- Intrinsic cycle extension of `G` on `V`, detaching `v` from its outgoing arcs and inserting `v`
along the outgoing arc(s) of `c₁` (`c₁ → v` and `v → y` whenever `G.Adj c₁ y`). -/
def cycleExtend {V : Type*} (G : Digraph V) (v c₁ : V) : Digraph V where
  Adj x y := (x ≠ v ∧ x ≠ c₁ ∧ G.Adj x y) ∨ (x = c₁ ∧ y = v) ∨ (x = v ∧ G.Adj c₁ y)
lemma cycleExtend_def {V : Type*} (G : Digraph V) (v c₁ : V) :
    cycleExtend G v c₁ =
      ⟨fun x y ↦ (x ≠ v ∧ x ≠ c₁ ∧ G.Adj x y) ∨ (x = c₁ ∧ y = v) ∨ (x = v ∧ G.Adj c₁ y)⟩ := rfl
@[simp, grind =] theorem cycleExtend_adj {V : Type*} (G : Digraph V) (v c₁ x y : V) :
    (cycleExtend G v c₁).Adj x y ↔
      (x ≠ v ∧ x ≠ c₁ ∧ G.Adj x y) ∨ (x = c₁ ∧ y = v) ∨ (x = v ∧ G.Adj c₁ y) := .rfl

private def RootedIso {α β : Type*} (G : Digraph α) (rG : α) (H : Digraph β) (rH : β) : Prop :=
  ∃ φ : G.Iso H, φ rG = rH

private lemma rootedIso_fiberTuple.{u} {α : Type u} {G : Digraph α} {rG : α}
    {d₁ d₂ : Σ C : Type u, Digraph C × C} (h : d₁ = d₂) :
    RootedIso G rG d₁.2.1 d₁.2.2 ↔ RootedIso G rG d₂.2.1 d₂.2.2 := by cases h; rfl

private lemma nonempty_iso_cycleRootedOfTrees_of_rootedIso.{u, w} {m : ℕ}
    {α : Fin m → Type u} {β : Fin m → Type w}
    {A : ∀ j, Digraph (α j)} {rA : ∀ j, α j} {B : ∀ j, Digraph (β j)} {rB : ∀ j, β j}
    (h : ∀ j, RootedIso (A j) (rA j) (B j) (rB j)) :
    Nonempty ((cycleRootedOfTrees A rA).Iso (cycleRootedOfTrees B rB)) := by
  choose φ hφ using h
  refine ⟨{
    toFun := fun ⟨j, x⟩ ↦ ⟨j, φ j x⟩, invFun := fun ⟨j, y⟩ ↦ ⟨j, (φ j).symm y⟩
    left_inv := fun ⟨j, x⟩ ↦ Sigma.ext rfl (heq_of_eq ((φ j).symm_apply_apply x))
    right_inv := fun ⟨j, y⟩ ↦ Sigma.ext rfl (heq_of_eq ((φ j).apply_symm_apply y))
    map_rel_iff' := ?_ }⟩
  rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩
  change (cycleRootedOfTrees B rB).Adj ⟨j₁, φ j₁ x₁⟩ ⟨j₂, φ j₂ x₂⟩ ↔
    (cycleRootedOfTrees A rA).Adj ⟨j₁, x₁⟩ ⟨j₂, x₂⟩
  rw [cycleRootedOfTrees_adj, cycleRootedOfTrees_adj]; refine or_congr ?_ ?_
  · refine ⟨fun ⟨hj, hadj⟩ ↦ ?_, fun ⟨hj, hadj⟩ ↦ ?_⟩
    · dsimp only at hj hadj; subst hj; exact ⟨rfl, (φ j₁).map_rel_iff.mp hadj⟩
    · dsimp only at hj hadj; subst hj; exact ⟨rfl, (φ j₁).map_rel_iff.mpr hadj⟩
  · dsimp only; rw [← hφ j₁, ← hφ j₂, (φ j₁).injective.eq_iff, (φ j₂).injective.eq_iff]

private lemma rotate_cycle_of_mem_cycleVertexSet {V : Type*} {G : Digraph V} {c₁ : V}
    (hG : IsCycleRootedTree G) (hc₁ : c₁ ∈ cycleVertexSet G) :
    ∃ (ℓ : ℕ) (c' : Fin ℓ ↪ V), 2 ≤ ℓ ∧ ∃ hℓ1 : ℓ - 1 < ℓ, c' ⟨ℓ - 1, hℓ1⟩ = c₁ ∧
      (∀ i : Fin ℓ, G.Adj (c' i) (c' ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩)) ∧
      ∀ x : V, ∃ i : Fin ℓ, ReflTransGen G.Adj x (c' i) := by
  obtain ⟨_, hfunc, ℓ, c, hℓ, hc, hreach⟩ := isCycleRootedTree_iff.mp hG
  have hrange := cycleVertexSet_eq_range_of_isCycleRootedTree hfunc hℓ hc hreach
  rcases (hrange ▸ hc₁ : c₁ ∈ Set.range c) with ⟨k₀, rfl⟩
  let rot (i : Fin ℓ) : Fin ℓ := ⟨(k₀.val + 1 + i.val) % ℓ, Nat.mod_lt _ (by omega)⟩
  have hmod_val : ∀ a < ℓ, (k₀.val + 1 + a) % ℓ =
      if k₀.val + 1 + a < ℓ then k₀.val + 1 + a else k₀.val + 1 + a - ℓ := fun a ha ↦ by
    have hk := k₀.isLt; split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show k₀.val + 1 + a = (k₀.val + 1 + a - ℓ) + ℓ by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hrot_inj : Function.Injective rot := fun i j hij ↦ by
    have hval := congrArg Fin.val hij; have hi := i.isLt; have hj := j.isLt; have hk := k₀.isLt
    dsimp only [rot] at hval; rw [hmod_val i.val hi, hmod_val j.val hj] at hval
    apply Fin.ext; split_ifs at hval <;> omega
  let c' : Fin ℓ ↪ V := ⟨fun i ↦ c (rot i), fun _ _ h ↦ hrot_inj (c.injective h)⟩
  refine ⟨ℓ, c', hℓ, by omega, ?_, fun i ↦ ?_, fun x ↦ ?_⟩
  · change c (rot ⟨ℓ - 1, by omega⟩) = c k₀; congr 1; apply Fin.ext; dsimp only [rot]
    rw [show k₀.val + 1 + (ℓ - 1) = k₀.val + ℓ by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt k₀.isLt]
  · have hstep := hc (rot i)
    have hidx : (⟨((rot i).val + 1) % ℓ, Nat.mod_lt _ (rot i).pos⟩ : Fin ℓ) =
        rot ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩ := by
      apply Fin.ext; dsimp only [rot]; by_cases hi1 : i.val + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_add_mod, Nat.add_assoc]
      · rw [show i.val + 1 = ℓ by have := i.isLt; omega, Nat.mod_self, Nat.add_zero,
          Nat.mod_add_mod, show k₀.val + 1 + i.val + 1 = (k₀.val + 1) + ℓ by have := i.isLt; omega,
          Nat.add_mod_right]
    change G.Adj (c (rot i)) (c (rot ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩))
    exact hidx ▸ hstep
  · obtain ⟨j, hxj⟩ := hreach x
    let i : Fin ℓ := ⟨(j.val + ℓ - (k₀.val + 1) % ℓ) % ℓ, Nat.mod_lt _ (by omega)⟩
    have hji : rot i = j := by
      apply Fin.ext; dsimp only [rot, i]
      have hk_lt : (k₀.val + 1) % ℓ < ℓ := Nat.mod_lt _ (by omega); have hj_lt := j.isLt
      conv_lhs => rw [← Nat.mod_add_mod]
      rw [Nat.add_mod_mod,
        show (k₀.val + 1) % ℓ + (j.val + ℓ - (k₀.val + 1) % ℓ) = j.val + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
    exact ⟨i, by change ReflTransGen G.Adj x (c (rot i)); rwa [hji]⟩

private def cExtEmbedding {V : Type*} {ℓ : ℕ} (v : V) (c' : Fin ℓ ↪ V)
    (hv_not : v ∉ Set.range c') : Fin (ℓ + 1) ↪ V where
  toFun := Fin.lastCases v c'
  inj' := by
    intro a b; refine a.lastCases ?_ (fun i ↦ ?_) <;> refine b.lastCases ?_ (fun j ↦ ?_)
    · intro _; rfl
    · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact (hv_not ⟨j, h.symm⟩).elim
    · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact (hv_not ⟨i, h⟩).elim
    · intro h; simp only [Fin.lastCases_castSucc] at h; exact congrArg Fin.castSucc (c'.injective h)

@[simp] private lemma cExtEmbedding_last {V : Type*} {ℓ : ℕ} (v : V) (c' : Fin ℓ ↪ V)
    (hv_not : v ∉ Set.range c') : cExtEmbedding v c' hv_not (Fin.last ℓ) = v :=
  Fin.lastCases_last (motive := fun _ ↦ V)

@[simp] private lemma cExtEmbedding_castSucc {V : Type*} {ℓ : ℕ} (v : V) (c' : Fin ℓ ↪ V)
    (hv_not : v ∉ Set.range c') (i : Fin ℓ) : cExtEmbedding v c' hv_not i.castSucc = c' i :=
  Fin.lastCases_castSucc (motive := fun _ ↦ V) i

private lemma isCycleRootedTree_cycleExtend_with_cycle {V : Type*} {G : Digraph V} {v c₁ : V}
    (hG : IsCycleRootedTree G) (hv : G.IsInTreeLeaf v) {ℓ : ℕ} {c' : Fin ℓ ↪ V}
    (hℓ : 2 ≤ ℓ) {hℓ1 : ℓ - 1 < ℓ} (hc_last : c' ⟨ℓ - 1, hℓ1⟩ = c₁)
    (hc' : ∀ i : Fin ℓ, G.Adj (c' i) (c' ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩))
    (hreach' : ∀ x : V, ∃ i : Fin ℓ, ReflTransGen G.Adj x (c' i)) :
    let hrange := cycleVertexSet_eq_range_of_isCycleRootedTree hG.isFunctional hℓ hc' hreach'
    let cExt := cExtEmbedding v c' (hrange ▸ not_mem_cycleVertexSet_of_isInTreeLeaf hv)
    (cycleExtend G v c₁).IsLoopless ∧ IsFunctional (cycleExtend G v c₁) ∧
      (∀ j : Fin (ℓ + 1), (cycleExtend G v c₁).Adj (cExt j)
        (cExt ⟨(j.val + 1) % (ℓ + 1), Nat.mod_lt _ j.pos⟩)) ∧
      ∀ x : V, ∃ j : Fin (ℓ + 1), ReflTransGen (cycleExtend G v c₁).Adj x (cExt j) := by
  intro hrange cExt
  have hfunc := hG.isFunctional; have hloop := hG.isLoopless
  have hv_not : v ∉ cycleVertexSet G := not_mem_cycleVertexSet_of_isInTreeLeaf hv
  have hc₁_cyc : c₁ ∈ cycleVertexSet G := hrange ▸ ⟨⟨ℓ - 1, hℓ1⟩, hc_last⟩
  have hvc₁ : v ≠ c₁ := fun h ↦ hv_not (h ▸ hc₁_cyc)
  have hloop_ext : (cycleExtend G v c₁).IsLoopless := by
    intro x hx; rw [cycleExtend_adj] at hx
    rcases hx with ⟨-, -, hxx⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hcx⟩
    exacts [hloop x hxx, hvc₁ (hx2.symm.trans hx1),
      by subst hx1; exact (Digraph.isInTreeLeaf_iff_isSource.mp hv) c₁ hcx]
  have hfunc_ext : IsFunctional (cycleExtend G v c₁) := by
    rw [isFunctional_iff]; intro x y₁ hy₁ y₂ hy₂
    rw [Digraph.mem_outNeighborSet_iff, cycleExtend_adj] at hy₁ hy₂
    rcases hy₁ with ⟨hx_v, hx_c, hxy₁⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hcy₁⟩
    · rcases hy₂ with ⟨-, -, hxy₂⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [hfunc.eq_of_adj hxy₁ hxy₂, (hx_c rfl).elim, (hx_v rfl).elim]
    · rcases hy₂ with ⟨-, hx_c, -⟩ | ⟨-, rfl⟩ | ⟨hcv, -⟩
      exacts [(hx_c rfl).elim, rfl, (hvc₁ hcv.symm).elim]
    · rcases hy₂ with ⟨hx_v, -, -⟩ | ⟨hvc, -⟩ | ⟨-, hcy₂⟩
      exacts [(hx_v rfl).elim, (hvc₁ hvc).elim, hfunc.eq_of_adj hcy₁ hcy₂]
  have hc_step : ∀ j : Fin (ℓ + 1), (cycleExtend G v c₁).Adj (cExt j)
      (cExt ⟨(j.val + 1) % (ℓ + 1), Nat.mod_lt _ j.pos⟩) := by
    refine Fin.lastCases ?_ fun i ↦ ?_
    · have hn : (⟨((Fin.last ℓ).val + 1) % (ℓ + 1), Nat.mod_lt _ (Fin.last ℓ).pos⟩ : Fin (ℓ + 1)) =
          (⟨0, by omega⟩ : Fin ℓ).castSucc := by apply Fin.ext; simp
      rw [hn, cExtEmbedding_last, cExtEmbedding_castSucc, cycleExtend_adj]
      refine .inr (.inr ⟨rfl, ?_⟩)
      have hlast_adj := hc' ⟨ℓ - 1, hℓ1⟩; rw [hc_last] at hlast_adj
      have h0 : (⟨((⟨ℓ - 1, hℓ1⟩ : Fin ℓ).val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
          ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp only; rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
      exact h0 ▸ hlast_adj
    · by_cases hi_last : i.val = ℓ - 1
      · have hi_eq : i = ⟨ℓ - 1, hℓ1⟩ := Fin.ext hi_last
        have hn : (⟨(i.castSucc.val + 1) % (ℓ + 1), Nat.mod_lt _ i.castSucc.pos⟩ : Fin (ℓ + 1)) =
            Fin.last ℓ := by
          apply Fin.ext; dsimp only [Fin.val_castSucc, Fin.val_last]
          rw [hi_last, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hn, cExtEmbedding_castSucc, cExtEmbedding_last, hi_eq, hc_last, cycleExtend_adj]
        exact .inr (.inl ⟨rfl, rfl⟩)
      · have hi_lt : i.val + 1 < ℓ := by have := i.isLt; omega
        let i_nxt : Fin ℓ := ⟨i.val + 1, hi_lt⟩
        have hn : (⟨(i.castSucc.val + 1) % (ℓ + 1), Nat.mod_lt _ i.castSucc.pos⟩ : Fin (ℓ + 1)) =
            i_nxt.castSucc := by
          apply Fin.ext; dsimp only [Fin.val_castSucc, i_nxt]; rw [Nat.mod_eq_of_lt (by omega)]
        rw [hn, cExtEmbedding_castSucc, cExtEmbedding_castSucc, cycleExtend_adj]
        have hci_ne_v : c' i ≠ v := fun h ↦ hv_not (h ▸ hrange ▸ ⟨i, rfl⟩)
        have hci_ne_c₁ : c' i ≠ c₁ := fun h ↦
          hi_last (congrArg Fin.val (c'.injective (h.trans hc_last.symm)))
        have hidx : (⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩ : Fin ℓ) = i_nxt := by
          apply Fin.ext; dsimp only [i_nxt]; rw [Nat.mod_eq_of_lt hi_lt]
        exact .inl ⟨hci_ne_v, hci_ne_c₁, hidx ▸ hc' i⟩
  refine ⟨hloop_ext, hfunc_ext, hc_step, fun x ↦ ?_⟩
  obtain ⟨i, hxi⟩ := hreach' x
  suffices ∀ y : V, ReflTransGen G.Adj y (c' i) →
      ∃ j : Fin (ℓ + 1), ReflTransGen (cycleExtend G v c₁).Adj y (cExt j) from this x hxi
  intro y hy; induction hy using ReflTransGen.head_induction_on with
  | refl => exact ⟨i.castSucc, by rw [cExtEmbedding_castSucc]⟩
  | @head a b hab _ ih =>
    by_cases hav : a = v
    · subst hav; exact ⟨Fin.last ℓ, by rw [cExtEmbedding_last]⟩
    · by_cases hac : a = c₁
      · subst hac; exact ⟨Fin.last ℓ, .single (by rw [cExtEmbedding_last, cycleExtend_adj]; simp)⟩
      · obtain ⟨j, hbj⟩ := ih
        exact ⟨j, .head ((cycleExtend_adj G v c₁ a b).mpr (.inl ⟨hav, hac, hab⟩)) hbj⟩

/-- Intrinsic cycle extension of a cycle-rooted tree `G` at a leaf `v` and cycle vertex `c₁`
remains a cycle-rooted tree. -/
theorem isCycleRootedTree_cycleExtend {V : Type*} {G : Digraph V} {v c₁ : V}
    (hG : IsCycleRootedTree G) (hv : G.IsInTreeLeaf v) (hc₁ : c₁ ∈ cycleVertexSet G) :
    IsCycleRootedTree (cycleExtend G v c₁) := by
  obtain ⟨ℓ, c', hℓ, _, hc_last, hc', hreach'⟩ := rotate_cycle_of_mem_cycleVertexSet hG hc₁
  obtain ⟨hloop_e, hfunc_e, hc_e, hreach_e⟩ :=
    isCycleRootedTree_cycleExtend_with_cycle hG hv hℓ hc_last hc' hreach'
  exact ⟨hloop_e, hfunc_e, ℓ + 1, _, by omega, hc_e, hreach_e⟩

/-- Intrinsic cycle extension preserves `arcCount`. -/
theorem arcCount_cycleExtend {V : Type*} [Fintype V] {G : Digraph V} {v c₁ : V}
    (hG : IsCycleRootedTree G) (hv : G.IsInTreeLeaf v) (hc₁ : c₁ ∈ cycleVertexSet G) :
    (cycleExtend G v c₁).arcCount = G.arcCount := by
  rw [(isCycleRootedTree_cycleExtend hG hv hc₁).arcCount_eq_card, hG.arcCount_eq_card]

/-- Intrinsic cycle extension increases `cycleLen` by `1`. -/
theorem cycleLen_cycleExtend {V : Type*} [Fintype V] {G : Digraph V} {v c₁ : V}
    (hG : IsCycleRootedTree G) (hv : G.IsInTreeLeaf v) (hc₁ : c₁ ∈ cycleVertexSet G) :
    cycleLen (cycleExtend G v c₁) = cycleLen G + 1 := by
  obtain ⟨ℓ, c', hℓ, _, hc_last, hc', hreach'⟩ := rotate_cycle_of_mem_cycleVertexSet hG hc₁
  obtain ⟨_, hfunc_e, hc_e, hreach_e⟩ :=
    isCycleRootedTree_cycleExtend_with_cycle hG hv hℓ hc_last hc' hreach'
  have hφG := isoCycleRootedOfNonCycleTrees hG.isFunctional hℓ hc' hreach'
  have hφE := isoCycleRootedOfNonCycleTrees hfunc_e (by omega : 2 ≤ ℓ + 1) hc_e hreach_e
  rw [cycleLen_eq_of_iso hφG, cycleLen_eq_of_iso hφE,
    cycleLen_cycleRootedOfTrees hℓ
      (fun i ↦ isVertexRootedTree_subtreeAt_nonCycleGraph hG.isFunctional (c' i)),
    cycleLen_cycleRootedOfTrees (by omega)
      (fun j ↦ isVertexRootedTree_subtreeAt_nonCycleGraph hfunc_e _)]

/-- Every intrinsic cycle extension `cycleExtend G v c₁` of a finite cycle-rooted tree `G` is
isomorphic to a constructive `cycleExtendOfTrees` built from a tree-tuple decomposition of `G`. -/
theorem exists_iso_cycleExtendOfTrees.{u} {V : Type u} [Finite V] {G : Digraph V} {v c₁ : V}
    (hG : IsCycleRootedTree G) (hv : G.IsInTreeLeaf v) (hc₁ : c₁ ∈ cycleVertexSet G) :
    ∃ (ℓ : ℕ) (_ : 2 ≤ ℓ) (β : Fin ℓ → Type u) (_ : ∀ i, Fintype (β i))
      (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (i₀ : Fin ℓ) (v₀ : β i₀) (hv₀ : v₀ ≠ r i₀),
      (∀ i, IsVertexRootedTree (T i) (r i)) ∧ (T i₀).IsInTreeLeaf v₀ ∧
      Nonempty (G.Iso (cycleRootedOfTrees T r)) ∧
      Nonempty ((cycleExtend G v c₁).Iso (cycleExtendOfTrees T r i₀ v₀ hv₀)) := by
  classical
  obtain ⟨ℓ, c', hℓ, _, hc_last, hc', hreach'⟩ := rotate_cycle_of_mem_cycleVertexSet hG hc₁
  have hfunc := hG.isFunctional; have hsrc : G.IsSource v := Digraph.isInTreeLeaf_iff_isSource.mp hv
  have hv_not : v ∉ cycleVertexSet G := not_mem_cycleVertexSet_of_isInTreeLeaf hv
  have hrangeG := cycleVertexSet_eq_range_of_isCycleRootedTree hfunc hℓ hc' hreach'
  obtain ⟨_, hfunc_e, hc_e, hreach_e⟩ :=
    isCycleRootedTree_cycleExtend_with_cycle hG hv hℓ hc_last hc' hreach'
  let H := cycleExtend G v c₁; let cExt := cExtEmbedding v c' (hrangeG ▸ hv_not)
  have hrangeH : cycleVertexSet H = insert v (cycleVertexSet G) := by
    rw [cycleVertexSet_eq_range_of_isCycleRootedTree hfunc_e (by omega) hc_e hreach_e]
    conv_rhs => rw [hrangeG]
    ext x; simp only [Set.mem_range, Set.mem_insert_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ h.elim (fun hxv ↦ ⟨Fin.last ℓ, by simp [hxv]⟩)
      fun ⟨i, hi⟩ ↦ ⟨i.castSucc, by simp [hi]⟩⟩
    exact j.lastCases
      (fun h : cExt (Fin.last ℓ) = x ↦ .inl (h.symm.trans (cExtEmbedding_last v c' _)))
      (fun i (h : cExt i.castSucc = x) ↦
        .inr ⟨i, (cExtEmbedding_castSucc v c' _ i).symm.trans h⟩) hj
  have hnonCyc_adj : ∀ x y : V, (nonCycleGraph H).Adj x y ↔ (nonCycleGraph G).Adj x y ∧ x ≠ v := by
    intro x y; rw [nonCycleGraph_adj, nonCycleGraph_adj, hrangeH, Set.mem_insert_iff, not_or,
      cycleExtend_adj]
    refine ⟨fun ⟨hxy, hxv, hxG⟩ ↦ ?_, fun ⟨⟨hxy, hxG⟩, hxv⟩ ↦
      ⟨.inl ⟨hxv, fun h ↦ hxG (h ▸ hc₁), hxy⟩, hxv, hxG⟩⟩
    rcases hxy with ⟨-, -, hxyG⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [⟨⟨hxyG, hxG⟩, hxv⟩, (hxG hc₁).elim, (hxv rfl).elim]
  have hreachH_iff : ∀ {x u : V}, x ≠ v →
      (x ∈ subtreeSet (nonCycleGraph H) u ↔ x ∈ subtreeSet (nonCycleGraph G) u) := by
    intro x u hxv; simp only [mem_subtreeSet_iff]
    refine ⟨fun h ↦ ReflTransGen.mono (fun a b hab ↦ ((hnonCyc_adj a b).mp hab).1) x u h,
      fun h ↦ ?_⟩
    exact ReflTransGen.head_induction_on h
      (motive := fun a _ ↦ a ≠ v → ReflTransGen (nonCycleGraph H).Adj a u) (fun _ ↦ .refl)
      (fun {a b} hab _ ih hav ↦
        have hbv : b ≠ v := fun h ↦ hsrc a (h ▸ hab.1)
        .head ((hnonCyc_adj a b).mpr ⟨hab, hav⟩) (ih hbv)) hxv
  let β (i : Fin ℓ) : Type u := subtreeSet (nonCycleGraph G) (c' i)
  let T (i : Fin ℓ) : Digraph (β i) := subtreeAt (nonCycleGraph G) (c' i)
  let r (i : Fin ℓ) : β i := ⟨c' i, .refl⟩
  obtain ⟨i₀, hvi₀, hvi₀_uniq⟩ := existsUnique_nonCycleGraph_reach hfunc hℓ hc' hreach' v
  let v₀ : β i₀ := ⟨v, hvi₀⟩
  have hv₀_ne : v₀ ≠ r i₀ := fun heq ↦ hv_not (hrangeG ▸ ⟨i₀, (congrArg Subtype.val heq).symm⟩)
  have hv₀_leaf : (T i₀).IsInTreeLeaf v₀ := by
    rw [Digraph.isInTreeLeaf_iff_isSource]
    intro x hx; exact hsrc x.1 ((subtreeAt_adj _ _ _ _).mp hx).1
  have hT : ∀ i, IsVertexRootedTree (T i) (r i) :=
    fun i ↦ isVertexRootedTree_subtreeAt_nonCycleGraph hfunc (c' i)
  have hx_ne : ∀ (i : Fin ℓ) (x : subtreeSet (nonCycleGraph H) (cExt i.castSucc)), x.1 ≠ v := by
    intro i ⟨x, hx⟩ hxv; dsimp only at hxv; rw [mem_subtreeSet_iff, hxv] at hx
    have hci_ne_v : c' i ≠ v := fun h ↦ hv_not (h ▸ hrangeG ▸ ⟨i, rfl⟩)
    rcases ReflTransGen.head_induction_on hx
      (motive := fun a _ ↦ a = cExt i.castSucc ∨ ∃ w, (nonCycleGraph H).Adj a w) (.inl rfl)
      (fun {a b} hab _ _ ↦ .inr ⟨b, hab⟩) with heq | ⟨w, hvw⟩
    · exact hci_ne_v ((cExtEmbedding_castSucc v c' _ i).symm.trans heq.symm)
    · exact ((hnonCyc_adj v w).mp hvw).2 rfl
  have hfib : ∀ j : Fin (ℓ + 1),
      RootedIso (subtreeAt (nonCycleGraph H) (cExt j)) ⟨cExt j, .refl⟩
        (cycleExtendTrees T r i₀ v₀ hv₀_ne j) (cycleExtendRoots T r i₀ v₀ hv₀_ne j) := by
    refine Fin.lastCases ?_ fun i ↦ ?_
    · rw [show RootedIso (subtreeAt (nonCycleGraph H) (cExt (Fin.last ℓ)))
          ⟨cExt (Fin.last ℓ), .refl⟩ (cycleExtendTrees T r i₀ v₀ hv₀_ne (Fin.last ℓ))
          (cycleExtendRoots T r i₀ v₀ hv₀_ne (Fin.last ℓ)) ↔
          RootedIso (subtreeAt (nonCycleGraph H) (cExt (Fin.last ℓ)))
            ⟨cExt (Fin.last ℓ), .refl⟩ (⊥ : Digraph PUnit) PUnit.unit from
        rootedIso_fiberTuple (cycleExtendTuple_last T r i₀ v₀ hv₀_ne)]
      have hcL : cExt (Fin.last ℓ) = v := cExtEmbedding_last v c' _
      have hsing : ∀ x : subtreeSet (nonCycleGraph H) (cExt (Fin.last ℓ)), x.1 = v := by
        intro ⟨x, hx⟩; rw [mem_subtreeSet_iff] at hx
        rcases (ReflTransGen.cases_tail_iff _ _ _).mp hx with heq | ⟨w, -, hwv⟩
        · exact heq.symm.trans hcL
        · rw [hcL] at hwv; exact (hsrc w ((hnonCyc_adj w v).mp hwv).1.1).elim
      refine ⟨{
        toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ ⟨cExt (Fin.last ℓ), .refl⟩
        left_inv := fun x ↦ Subtype.ext (hcL.trans (hsing x).symm), right_inv := fun ⟨⟩ ↦ rfl
        map_rel_iff' := by
          intro x y; simp only [Digraph.bot_adj, false_iff, subtreeAt_adj]
          exact fun hxy ↦ ((hnonCyc_adj x.1 y.1).mp hxy).2 (hsing x) }, rfl⟩
    · have hci : cExt i.castSucc = c' i := cExtEmbedding_castSucc v c' _ i
      by_cases hi : i = i₀
      · subst hi
        rw [show RootedIso (subtreeAt (nonCycleGraph H) (cExt i.castSucc)) ⟨cExt i.castSucc, .refl⟩
            (cycleExtendTrees T r i v₀ hv₀_ne i.castSucc)
            (cycleExtendRoots T r i v₀ hv₀_ne i.castSucc) ↔
            RootedIso (subtreeAt (nonCycleGraph H) (cExt i.castSucc)) ⟨cExt i.castSucc, .refl⟩
              (leafRemove (T i) v₀) ⟨r i, hv₀_ne.symm⟩ from
          rootedIso_fiberTuple (cycleExtendTuple_castSucc_eq T r i v₀ hv₀_ne)]
        refine ⟨{
          toFun := fun x ↦ ⟨⟨x.1, (hreachH_iff (hx_ne i x)).mp (hci ▸ x.2)⟩,
            fun h ↦ hx_ne i x (congrArg Subtype.val h)⟩
          invFun := fun y ↦
            ⟨y.1.1, hci.symm ▸ (hreachH_iff (fun h ↦ y.2 (Subtype.ext h))).mpr y.1.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          map_rel_iff' := by
            intro x y; rw [leafRemove_adj, subtreeAt_adj, subtreeAt_adj, hnonCyc_adj]
            exact ⟨fun h ↦ ⟨h, hx_ne i x⟩, fun h ↦ h.1⟩ }, Subtype.ext (Subtype.ext hci)⟩
      · rw [show RootedIso (subtreeAt (nonCycleGraph H) (cExt i.castSucc)) ⟨cExt i.castSucc, .refl⟩
            (cycleExtendTrees T r i₀ v₀ hv₀_ne i.castSucc)
            (cycleExtendRoots T r i₀ v₀ hv₀_ne i.castSucc) ↔
            RootedIso (subtreeAt (nonCycleGraph H) (cExt i.castSucc)) ⟨cExt i.castSucc, .refl⟩
              (T i) (r i) from
          rootedIso_fiberTuple (cycleExtendTuple_castSucc_ne T r i₀ v₀ hv₀_ne hi)]
        have hy_ne : ∀ y : β i, y.1 ≠ v := fun y hyv ↦ hi (hvi₀_uniq i (hyv ▸ y.2))
        refine ⟨{
          toFun := fun x ↦ ⟨x.1, (hreachH_iff (hx_ne i x)).mp (hci ▸ x.2)⟩
          invFun := fun y ↦ ⟨y.1, hci.symm ▸ (hreachH_iff (hy_ne y)).mpr y.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
          map_rel_iff' := by
            intro x y; rw [subtreeAt_adj, subtreeAt_adj, hnonCyc_adj]
            exact ⟨fun h ↦ ⟨h, hx_ne i x⟩, fun h ↦ h.1⟩ }, Subtype.ext hci⟩
  obtain ⟨ψ_cong⟩ := nonempty_iso_cycleRootedOfTrees_of_rootedIso hfib
  exact ⟨ℓ, hℓ, β, inferInstance, T, r, i₀, v₀, hv₀_ne, hT, hv₀_leaf,
    ⟨isoCycleRootedOfNonCycleTrees hfunc hℓ hc' hreach'⟩,
    ⟨(isoCycleRootedOfNonCycleTrees hfunc_e (by omega : 2 ≤ ℓ + 1) hc_e hreach_e).trans ψ_cong⟩⟩

/-- Extending the cycle of a finite cycle-rooted tree `G` at any leaf `v` and cycle vertex `c₁`
coefficient-wise decreases `countingPoly`. -/
theorem countingPoly_cycleExtend_coeffLe {V : Type*} [Fintype V] {G : Digraph V} {v c₁ : V}
    (hG : IsCycleRootedTree G) (hv : G.IsInTreeLeaf v) (hc₁ : c₁ ∈ cycleVertexSet G) :
    countingPoly (cycleExtend G v c₁) ≼ countingPoly G := by
  obtain ⟨ℓ, _, β, _, T, r, i₀, v₀, hv₀, hT, hv_leaf, ⟨φG⟩, ⟨φE⟩⟩ :=
    exists_iso_cycleExtendOfTrees hG hv hc₁
  rw [countingPoly_eq_of_iso φG, countingPoly_eq_of_iso φE]
  exact countingPoly_cycleExtendOfTrees_coeffLe (by omega) hT hv_leaf hv₀
end CycleExtension
end Papers.arxiv_2608_27145
