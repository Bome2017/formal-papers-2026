module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Max
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Pi

/-!
# Core Definitions for Well-Labelled Plane Trees and Vertical Edge Profiles

This module sets up the foundational definitions for the formalization of Dan and Metz-Donnadieu
(`arXiv:2611.12525v1`), building directly on `OrderedTree` (`PaperLib`), `SimpleGraph.IsTree`
(`Mathlib`), and `PMF` (`Mathlib`).

## Main declarations

- `Step`, `IsWellIncrement`, `IsWellLabelled`, `WellLabelledTree`: well-labelled rooted plane
  trees $\mathbb{T}_x$ with edge increments in $\{-1, 0, 1\}$.
- `edgeCount`, `vertexLabelCount`, `shiftTree`: vertical edge profile counts $e^t_{i, j}$,
  vertex label counts, and label translation on `OrderedTree ℤ`.
- `treeWeight`, `truncateTree`, `IsPosExcursion`, `IsNegExcursion`, `zeroLabelCount`: BGW
  tree weights, label truncation $t^{[l]}$, positive and negative tree excursions $\mathcal{E}_\pm$,
  and label-`0` leaf counts $n_\tau$.
- `YPlus`, `YMinus`, `stateSpace`, `pairSpace`, `pmfConvPower`, `etaStarPMF`: enriched vertical
  profile processes $\mathcal{Y}^\pm$, state spaces $\mathfrak{S}^*, \mathfrak{S}$, `PMF`
  convolution powers $f_n^p$, and root child-increment distribution $\eta_*$.
- `levelVertexCount`, `levelOutEdgeCount`, `maxActiveLevel`, `minActiveLevel`, `countOrderedSum`,
  `RootedCayleyTree`: profile aggregates $n_k, \kappa_k, M^*, M_*$, ordered-sum counts
  $S_{\mathcal{A}}(n, k)$, and rooted Cayley trees on `Fin n`.

## Source correspondence

- `CombinatoireProfilVertical.tex` (`arXiv:2611.12525v1`):
  - Section 2.1.1 (Definitions 1–2): `Step`, `IsWellLabelled`, `WellLabelledTree`, `edgeCount`.
  - Section 2.1.2: `treeWeight`.
  - Section 2.2: `YPlus`, `YMinus`, `stateSpace`, `pairSpace`, `pmfConvPower`, `etaStarPMF`.
  - Section 2.4: `countOrderedSum`, `RootedCayleyTree`, `levelVertexCount`, `levelOutEdgeCount`,
    `maxActiveLevel`, `minActiveLevel`.
  - Section 3.1 (Definitions 3–4): `truncateTree`, `IsPosExcursion`, `IsNegExcursion`,
    `zeroLabelCount`.

## Formalization Notes

None in the definitions of this module.
-/

public section

namespace Papers.arxiv_2611_12525

open Finset
open scoped ENNReal

/-! ### 1. Well-labelled plane trees and vertical edge profiles -/

/-- Valid edge label increments `{-1, 0, 1}` in a well-labelled tree. -/
abbrev Step : Type := {s : ℤ // s = -1 ∨ s = 0 ∨ s = 1}

/-- The step `-1 : Step`. -/
def stepNegOne : Step := ⟨-1, Or.inl rfl⟩

/-- The step `0 : Step`. -/
def stepZero : Step := ⟨0, Or.inr (Or.inl rfl)⟩

/-- The step `1 : Step`. -/
def stepPosOne : Step := ⟨1, Or.inr (Or.inr rfl)⟩

@[simp]
theorem stepNegOne_val : (stepNegOne : ℤ) = -1 := by rw [stepNegOne]

@[simp]
theorem stepZero_val : (stepZero : ℤ) = 0 := by rw [stepZero]

@[simp]
theorem stepPosOne_val : (stepPosOne : ℤ) = 1 := by rw [stepPosOne]

theorem step_mem_iff (s : ℤ) :
    (s = -1 ∨ s = 0 ∨ s = 1) ↔ |s| ≤ 1 := by
  rw [abs_le]
  omega

/-- Finite enumeration of `Step`. -/
instance instFintypeStep : Fintype Step where
  elems := {stepNegOne, stepZero, stepPosOne}
  complete x := by
    rcases x with ⟨s, hs⟩
    rcases hs with rfl | rfl | rfl <;> simp [stepNegOne, stepZero, stepPosOne]

theorem fintype_card_step : Fintype.card Step = 3 := by
  decide

/-- Membership in `{-1, 0, 1}` as a `Set ℤ`. -/
def stepSet : Set ℤ := {-1, 0, 1}

theorem mem_stepSet_iff (s : ℤ) : s ∈ stepSet ↔ s = -1 ∨ s = 0 ∨ s = 1 := by
  simp [stepSet]

mutual
  /-- Predicate asserting that every parent-to-child edge in `t : OrderedTree ℤ` has label
  increment in `{-1, 0, 1}`. -/
  def IsWellIncrement : OrderedTree ℤ → Prop
    | .node l cs => IsWellIncrementList l cs

  /-- Helper predicate on a list of child subtrees rooted under label `l`. -/
  def IsWellIncrementList (l : ℤ) : List (OrderedTree ℤ) → Prop
    | [] => True
    | c :: cs =>
      ((c.label - l = -1 ∨ c.label - l = 0 ∨ c.label - l = 1) ∧ IsWellIncrement c) ∧
        IsWellIncrementList l cs
end

private theorem isWellIncrementList_iff (l : ℤ) (cs : List (OrderedTree ℤ)) :
    IsWellIncrementList l cs ↔
      ∀ c ∈ cs, (c.label - l = -1 ∨ c.label - l = 0 ∨ c.label - l = 1) ∧ IsWellIncrement c := by
  induction cs with
  | nil => simp [IsWellIncrementList]
  | cons c cs ih =>
    simp only [IsWellIncrementList, ih, List.mem_cons, forall_eq_or_imp]

@[simp, grind =]
theorem isWellIncrement_node_iff (l : ℤ) (cs : List (OrderedTree ℤ)) :
    IsWellIncrement (.node l cs) ↔
      ∀ c ∈ cs, (c.label - l = -1 ∨ c.label - l = 0 ∨ c.label - l = 1) ∧ IsWellIncrement c := by
  rw [IsWellIncrement, isWellIncrementList_iff]

/-- Decidability helper for `IsWellIncrement`. -/
def isWellIncrementBool : OrderedTree ℤ → Bool
  | .node l cs =>
    cs.attach.all fun ⟨c, hc⟩ ↦
      have : sizeOf c < sizeOf (OrderedTree.node l cs) := by
        have := List.sizeOf_lt_of_mem hc
        simp only [OrderedTree.node.sizeOf_spec]
        omega
      (c.label - l == -1 || c.label - l == 0 || c.label - l == 1) && isWellIncrementBool c
termination_by t => sizeOf t

theorem isWellIncrementBool_eq_true_iff (t : OrderedTree ℤ) :
    isWellIncrementBool t = true ↔ IsWellIncrement t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrementBool, isWellIncrement_node_iff]
    simp only [List.all_eq_true, List.mem_attach, forall_true_left, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, Subtype.forall]
    constructor
    · intro h c hc
      rcases h c hc with ⟨hinc, hcbool⟩
      exact ⟨by rcases hinc with (h1 | h2) | h3 <;> [left; right; right] <;>
        [exact h1; exact Or.inl h2; exact Or.inr h3], (ih c hc).mp hcbool⟩
    · intro h c hc
      rcases h c hc with ⟨hinc, hcw⟩
      refine ⟨?_, (ih c hc).mpr hcw⟩
      rcases hinc with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3

instance instDecidablePredIsWellIncrement : DecidablePred IsWellIncrement :=
  fun t ↦ decidable_of_iff (isWellIncrementBool t = true) (isWellIncrementBool_eq_true_iff t)

/-- A tree `t : OrderedTree ℤ` is well-labelled with root label `x` if `t.label = x` and every
edge increment lies in `{-1, 0, 1}`. -/
def IsWellLabelled (x : ℤ) (t : OrderedTree ℤ) : Prop :=
  t.label = x ∧ IsWellIncrement t

theorem isWellLabelled_def (x : ℤ) (t : OrderedTree ℤ) :
    IsWellLabelled x t ↔ t.label = x ∧ IsWellIncrement t := by
  rw [IsWellLabelled]

@[simp, grind =]
theorem isWellLabelled_iff (x : ℤ) (t : OrderedTree ℤ) :
    IsWellLabelled x t ↔ t.label = x ∧ IsWellIncrement t := by
  rw [IsWellLabelled]

instance instDecidableIsWellLabelled (x : ℤ) : DecidablePred (IsWellLabelled x) :=
  fun t ↦ decidable_of_iff (t.label = x ∧ IsWellIncrement t) (isWellLabelled_iff x t).symm

/-- The type $\mathbb{T}_x$ of well-labelled rooted plane trees with root label `x`. -/
abbrev WellLabelledTree (x : ℤ) : Type := {t : OrderedTree ℤ // IsWellLabelled x t}

/-- Extensionality for `WellLabelledTree x`. -/
@[ext]
theorem WellLabelledTree.ext {x : ℤ} {t₁ t₂ : WellLabelledTree x} (h : t₁.1 = t₂.1) :
    t₁ = t₂ :=
  Subtype.ext h

mutual
  /-- Shift all vertex labels of `t : OrderedTree ℤ` by `d : ℤ`. -/
  def shiftTree (d : ℤ) : OrderedTree ℤ → OrderedTree ℤ
    | .node l cs => .node (l + d) (shiftTreeList d cs)

  /-- Shift all vertex labels across a list of ordered trees by `d : ℤ`. -/
  def shiftTreeList (d : ℤ) : List (OrderedTree ℤ) → List (OrderedTree ℤ)
    | [] => []
    | c :: cs => shiftTree d c :: shiftTreeList d cs
end

private theorem shiftTreeList_eq_map (d : ℤ) (cs : List (OrderedTree ℤ)) :
    shiftTreeList d cs = cs.map (shiftTree d) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [shiftTreeList, ih]

@[simp, grind =]
theorem shiftTree_node (d l : ℤ) (cs : List (OrderedTree ℤ)) :
    shiftTree d (.node l cs) = .node (l + d) (cs.map (shiftTree d)) := by
  rw [shiftTree, shiftTreeList_eq_map]

@[simp]
theorem shiftTree_label (d : ℤ) (t : OrderedTree ℤ) :
    (shiftTree d t).label = t.label + d := by
  cases t
  simp

@[simp]
theorem shiftTree_zero (t : OrderedTree ℤ) : shiftTree 0 t = t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    simp only [shiftTree_node, add_zero]
    congr 1
    calc
      cs.map (shiftTree 0) = cs.map id := List.map_congr_left ih
      _ = cs := List.map_id cs

@[simp]
theorem shiftTree_shiftTree (d₁ d₂ : ℤ) (t : OrderedTree ℤ) :
    shiftTree d₁ (shiftTree d₂ t) = shiftTree (d₁ + d₂) t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    simp only [shiftTree_node, List.map_map]
    refine congrArg₂ OrderedTree.node (by omega) (List.map_congr_left ?_)
    intro c hc
    exact ih c hc

theorem isWellIncrement_shiftTree (d : ℤ) {t : OrderedTree ℤ} (ht : IsWellIncrement t) :
    IsWellIncrement (shiftTree d t) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrement_node_iff] at ht
    simp only [shiftTree_node, isWellIncrement_node_iff, List.mem_map]
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨hinc, hcw⟩ := ht c hc
    refine ⟨?_, ih c hc hcw⟩
    simpa [shiftTree_label] using hinc

mutual
  /-- `edgeCount i j t` ($e^t_{i, j}$) is the number of edges in `t` from a parent labelled `i`
  to a child labelled `j`. -/
  def edgeCount (i j : ℤ) : OrderedTree ℤ → ℕ
    | .node l cs => edgeCountList i j l cs

  /-- Helper summing `edgeCount i j` over a child list of a node labelled `l`. -/
  def edgeCountList (i j l : ℤ) : List (OrderedTree ℤ) → ℕ
    | [] => 0
    | c :: cs =>
      (if l = i ∧ c.label = j then 1 else 0) + edgeCount i j c + edgeCountList i j l cs
end

private theorem edgeCountList_eq_sum (i j l : ℤ) (cs : List (OrderedTree ℤ)) :
    edgeCountList i j l cs =
      (cs.countP (fun c ↦ decide (l = i ∧ c.label = j))) + (cs.map (edgeCount i j)).sum := by
  induction cs with
  | nil => simp [edgeCountList]
  | cons c cs ih =>
    simp only [edgeCountList, ih, List.countP_cons, List.map_cons, List.sum_cons]
    by_cases h : l = i ∧ c.label = j
    · simp [h]
      omega
    · simp [h]
      omega

@[simp, grind =]
theorem edgeCount_node (i j l : ℤ) (cs : List (OrderedTree ℤ)) :
    edgeCount i j (.node l cs) =
      cs.countP (fun c ↦ decide (l = i ∧ c.label = j)) + (cs.map (edgeCount i j)).sum := by
  rw [edgeCount, edgeCountList_eq_sum]

@[simp]
theorem edgeCount_shiftTree (d i j : ℤ) (t : OrderedTree ℤ) :
    edgeCount (i + d) (j + d) (shiftTree d t) = edgeCount i j t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    simp only [shiftTree_node, edgeCount_node, List.countP_map, List.map_map]
    congr 1
    · congr 1
      funext c
      simp [Function.comp_apply, shiftTree_label]
    · congr 1
      exact List.map_congr_left ih

theorem edgeCount_eq_zero_of_not_step {i j : ℤ}
    (hij : ¬(j - i = -1 ∨ j - i = 0 ∨ j - i = 1)) {t : OrderedTree ℤ}
    (ht : IsWellIncrement t) :
    edgeCount i j t = 0 := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrement_node_iff] at ht
    rw [edgeCount_node]
    have h1 : cs.countP (fun c ↦ decide (l = i ∧ c.label = j)) = 0 := by
      rw [List.countP_eq_zero]
      intro c hc
      simp only [decide_eq_true_eq, not_and]
      intro hli hcj
      subst hli hcj
      exact hij (ht c hc).1
    have h2 : (cs.map (edgeCount i j)).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      exact ih c hc (ht c hc).2
    omega

mutual
  /-- `vertexLabelCount k t` counts the vertices of `t` with label `k`. -/
  def vertexLabelCount (k : ℤ) : OrderedTree ℤ → ℕ
    | .node l cs => (if l = k then 1 else 0) + vertexLabelCountList k cs

  /-- Helper summing `vertexLabelCount k` across a list of child subtrees. -/
  def vertexLabelCountList (k : ℤ) : List (OrderedTree ℤ) → ℕ
    | [] => 0
    | c :: cs => vertexLabelCount k c + vertexLabelCountList k cs
end

private theorem vertexLabelCountList_eq_sum (k : ℤ) (cs : List (OrderedTree ℤ)) :
    vertexLabelCountList k cs = (cs.map (vertexLabelCount k)).sum := by
  induction cs with
  | nil => simp [vertexLabelCountList]
  | cons c cs ih => simp [vertexLabelCountList, ih]

@[simp, grind =]
theorem vertexLabelCount_node (k l : ℤ) (cs : List (OrderedTree ℤ)) :
    vertexLabelCount k (.node l cs) =
      (if l = k then 1 else 0) + (cs.map (vertexLabelCount k)).sum := by
  rw [vertexLabelCount, vertexLabelCountList_eq_sum]

@[simp]
theorem vertexLabelCount_shiftTree (d k : ℤ) (t : OrderedTree ℤ) :
    vertexLabelCount (k + d) (shiftTree d t) = vertexLabelCount k t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    simp only [shiftTree_node, vertexLabelCount_node, List.map_map]
    have h1 : (if l + d = k + d then 1 else 0) = (if l = k then 1 else 0) := by
      split_ifs <;> omega
    rw [h1]
    congr 2
    exact List.map_congr_left ih

/-! ### 2. Weights, truncations, and tree excursions -/

mutual
  /-- The weight $\prod_{v \in V(t)} \xi(c_t(v)) \eta^{(c_t(v))}([v]_t)$ of a labelled plane
  tree `t`, returning `0` if `t` fails the increment constraint `IsWellIncrement`. -/
  noncomputable def treeWeight (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)) :
      OrderedTree ℤ → ℝ≥0∞
    | .node l cs =>
      if h : ∀ i : Fin cs.length,
          (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1 then
        ξ cs.length * η cs.length (fun i ↦ ⟨(cs[i]).label - l, h i⟩) * treeWeightList ξ η cs
      else 0

  /-- Product of `treeWeight ξ η` across a list of child subtrees. -/
  noncomputable def treeWeightList (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)) :
      List (OrderedTree ℤ) → ℝ≥0∞
    | [] => 1
    | c :: cs => treeWeight ξ η c * treeWeightList ξ η cs
end

private theorem treeWeightList_eq_prod (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (cs : List (OrderedTree ℤ)) :
    treeWeightList ξ η cs = ∏ i : Fin cs.length, treeWeight ξ η cs[i] := by
  induction cs with
  | nil => simp [treeWeightList]
  | cons c cs ih =>
    simp only [treeWeightList, ih, List.length_cons, Fin.prod_univ_succ]
    rfl

private theorem pmf_fin_congr {α : Type*} (η : ∀ k : ℕ, PMF (Fin k → α))
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (f₁ : Fin k₁ → α) (f₂ : Fin k₂ → α)
    (hf : ∀ i : Fin k₁, f₁ i = f₂ ⟨i.1, hk ▸ i.2⟩) :
    η k₁ f₁ = η k₂ f₂ := by
  subst hk
  congr 1
  ext i
  exact hf i

theorem treeWeight_node (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (l : ℤ) (cs : List (OrderedTree ℤ))
    (h : ∀ i : Fin cs.length,
      (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1) :
    treeWeight ξ η (.node l cs) =
      ξ cs.length * η cs.length (fun i ↦ ⟨(cs[i]).label - l, h i⟩) *
        ∏ i : Fin cs.length, treeWeight ξ η cs[i] := by
  rw [treeWeight]
  split_ifs
  · rw [treeWeightList_eq_prod]
  · contradiction

theorem treeWeight_eq_zero_of_not_isWellIncrement (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    {t : OrderedTree ℤ} (ht : ¬IsWellIncrement t) :
    treeWeight ξ η t = 0 := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrement_node_iff] at ht
    rw [treeWeight]
    split_ifs with h
    · push Not at ht
      rcases ht with ⟨c, hc, hbad⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      let fi : Fin cs.length := ⟨i, hi⟩
      have hinc : cs[fi].label - l = -1 ∨ cs[fi].label - l = 0 ∨ cs[fi].label - l = 1 := h fi
      have hcbad : ¬IsWellIncrement cs[fi] := hbad hinc
      have hzero : treeWeight ξ η cs[fi] = 0 := ih cs[fi] (List.getElem_mem _) hcbad
      have hprod : (∏ j : Fin cs.length, treeWeight ξ η cs[j]) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ fi) hzero
      rw [treeWeightList_eq_prod, hprod, mul_zero]
    · rfl

@[simp]
theorem treeWeight_shiftTree (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (d : ℤ) (t : OrderedTree ℤ) :
    treeWeight ξ η (shiftTree d t) = treeWeight ξ η t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [shiftTree_node, treeWeight, treeWeight]
    have hiff :
        (∀ i : Fin (cs.map (shiftTree d)).length,
          ((cs.map (shiftTree d))[i]).label - (l + d) = -1 ∨
            ((cs.map (shiftTree d))[i]).label - (l + d) = 0 ∨
            ((cs.map (shiftTree d))[i]).label - (l + d) = 1) ↔
        (∀ i : Fin cs.length,
          (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1) := by
      constructor
      · intro h i
        have hi := h ⟨i.1, by simp [i.2]⟩
        change (cs.map (shiftTree d))[i.1].label - (l + d) = -1 ∨
          (cs.map (shiftTree d))[i.1].label - (l + d) = 0 ∨
          (cs.map (shiftTree d))[i.1].label - (l + d) = 1 at hi
        rw [List.getElem_map, shiftTree_label] at hi
        change cs[i.1].label - l = -1 ∨ cs[i.1].label - l = 0 ∨ cs[i.1].label - l = 1
        omega
      · intro h i
        have hi := h ⟨i.1, by simpa using i.2⟩
        change cs[i.1].label - l = -1 ∨ cs[i.1].label - l = 0 ∨ cs[i.1].label - l = 1 at hi
        change (cs.map (shiftTree d))[i.1].label - (l + d) = -1 ∨
          (cs.map (shiftTree d))[i.1].label - (l + d) = 0 ∨
          (cs.map (shiftTree d))[i.1].label - (l + d) = 1
        rw [List.getElem_map, shiftTree_label]
        omega
    by_cases h2 :
        ∀ i : Fin cs.length,
          (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1
    · have h1 := hiff.mpr h2
      split_ifs <;> try contradiction
      have hlen : (cs.map (shiftTree d)).length = cs.length := List.length_map _
      have hη :
          η (cs.map (shiftTree d)).length
            (fun i ↦ ⟨((cs.map (shiftTree d))[i]).label - (l + d), h1 i⟩) =
            η cs.length (fun i ↦ ⟨(cs[i]).label - l, h2 i⟩) := by
        refine pmf_fin_congr η hlen _ _ fun i ↦ ?_
        apply Subtype.ext
        simp [shiftTree_label]
      have hprod :
          treeWeightList ξ η (cs.map (shiftTree d)) = treeWeightList ξ η cs := by
        rw [treeWeightList_eq_prod, treeWeightList_eq_prod]
        refine Fintype.prod_equiv (Fin.castOrderIso hlen).toEquiv _ _ (fun i ↦ ?_)
        simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
        change treeWeight ξ η (cs.map (shiftTree d))[i.1] = treeWeight ξ η cs[i.1]
        rw [List.getElem_map]
        exact ih cs[i.1] (List.getElem_mem _)
      rw [hη, hprod, hlen]
    · have h1 :
          ¬∀ i : Fin (cs.map (shiftTree d)).length,
            ((cs.map (shiftTree d))[i]).label - (l + d) = -1 ∨
              ((cs.map (shiftTree d))[i]).label - (l + d) = 0 ∨
              ((cs.map (shiftTree d))[i]).label - (l + d) = 1 :=
        fun h ↦ h2 (hiff.mp h)
      split_ifs <;> first | contradiction | rfl

mutual
  /-- Truncation `truncateTree l t` ($t^{[l]}$) deletes all vertices of `t` having a strict
  ancestor with label `l`. -/
  def truncateTree (l : ℤ) : OrderedTree ℤ → OrderedTree ℤ
    | .node x cs =>
      if x = l then .node x []
      else .node x (truncateTreeList l cs)

  /-- Helper truncating a list of child subtrees at label `l`. -/
  def truncateTreeList (l : ℤ) : List (OrderedTree ℤ) → List (OrderedTree ℤ)
    | [] => []
    | c :: cs => truncateTree l c :: truncateTreeList l cs
end

private theorem truncateTreeList_eq_map (l : ℤ) (cs : List (OrderedTree ℤ)) :
    truncateTreeList l cs = cs.map (truncateTree l) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [truncateTreeList, ih]

@[simp, grind =]
theorem truncateTree_node (l x : ℤ) (cs : List (OrderedTree ℤ)) :
    truncateTree l (.node x cs) =
      if x = l then .node x [] else .node x (cs.map (truncateTree l)) := by
  rw [truncateTree, truncateTreeList_eq_map]

@[simp]
theorem truncateTree_label (l : ℤ) (t : OrderedTree ℤ) :
    (truncateTree l t).label = t.label := by
  cases t with
  | node x cs =>
    rw [truncateTree_node]
    split_ifs <;> simp

theorem isWellIncrement_truncateTree (l : ℤ) {t : OrderedTree ℤ} (ht : IsWellIncrement t) :
    IsWellIncrement (truncateTree l t) := by
  induction t using OrderedTree.ind with
  | node x cs ih =>
    rw [isWellIncrement_node_iff] at ht
    rw [truncateTree_node]
    split_ifs with hxl
    · simp
    · simp only [isWellIncrement_node_iff, List.mem_map]
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨hinc, hcw⟩ := ht c hc
      exact ⟨by simpa [truncateTree_label] using hinc, ih c hc hcw⟩

mutual
  /-- Predicate asserting that all vertex labels in `t` satisfy `P`. -/
  def AllLabels (P : ℤ → Prop) : OrderedTree ℤ → Prop
    | .node l cs => P l ∧ AllLabelsList P cs

  /-- Helper asserting `AllLabels P` across a list of subtrees. -/
  def AllLabelsList (P : ℤ → Prop) : List (OrderedTree ℤ) → Prop
    | [] => True
    | c :: cs => AllLabels P c ∧ AllLabelsList P cs
end

private theorem allLabelsList_iff (P : ℤ → Prop) (cs : List (OrderedTree ℤ)) :
    AllLabelsList P cs ↔ ∀ c ∈ cs, AllLabels P c := by
  induction cs with
  | nil => simp [AllLabelsList]
  | cons c cs ih => simp [AllLabelsList, ih]

@[simp, grind =]
theorem allLabels_node_iff (P : ℤ → Prop) (l : ℤ) (cs : List (OrderedTree ℤ)) :
    AllLabels P (.node l cs) ↔ P l ∧ ∀ c ∈ cs, AllLabels P c := by
  rw [AllLabels, allLabelsList_iff]

mutual
  /-- Predicate asserting that every vertex of `t` with label `l₀` is a leaf. -/
  def LeavesAtLabel (l₀ : ℤ) : OrderedTree ℤ → Prop
    | .node l cs => (l = l₀ → cs = []) ∧ LeavesAtLabelList l₀ cs

  /-- Helper asserting `LeavesAtLabel l₀` across a list of subtrees. -/
  def LeavesAtLabelList (l₀ : ℤ) : List (OrderedTree ℤ) → Prop
    | [] => True
    | c :: cs => LeavesAtLabel l₀ c ∧ LeavesAtLabelList l₀ cs
end

private theorem leavesAtLabelList_iff (l₀ : ℤ) (cs : List (OrderedTree ℤ)) :
    LeavesAtLabelList l₀ cs ↔ ∀ c ∈ cs, LeavesAtLabel l₀ c := by
  induction cs with
  | nil => simp [LeavesAtLabelList]
  | cons c cs ih => simp [LeavesAtLabelList, ih]

@[simp, grind =]
theorem leavesAtLabel_node_iff (l₀ l : ℤ) (cs : List (OrderedTree ℤ)) :
    LeavesAtLabel l₀ (.node l cs) ↔ (l = l₀ → cs = []) ∧ ∀ c ∈ cs, LeavesAtLabel l₀ c := by
  rw [LeavesAtLabel, leavesAtLabelList_iff]

/-- Positive tree excursion predicate (`\mathcal{E}_+`): root label `1`, all labels `≥ 0`,
and every label-`0` vertex is a leaf. -/
def IsPosExcursion (t : OrderedTree ℤ) : Prop :=
  IsWellLabelled 1 t ∧ AllLabels (0 ≤ ·) t ∧ LeavesAtLabel 0 t

/-- Negative tree excursion predicate (`\mathcal{E}_-`): root label `-1`, all labels `≤ 0`,
and every label-`0` vertex is a leaf. -/
def IsNegExcursion (t : OrderedTree ℤ) : Prop :=
  IsWellLabelled (-1) t ∧ AllLabels (· ≤ 0) t ∧ LeavesAtLabel 0 t

theorem isPosExcursion_def (t : OrderedTree ℤ) :
    IsPosExcursion t ↔ IsWellLabelled 1 t ∧ AllLabels (0 ≤ ·) t ∧ LeavesAtLabel 0 t := by
  rw [IsPosExcursion]

theorem isNegExcursion_def (t : OrderedTree ℤ) :
    IsNegExcursion t ↔ IsWellLabelled (-1) t ∧ AllLabels (· ≤ 0) t ∧ LeavesAtLabel 0 t := by
  rw [IsNegExcursion]

/-- Number $n_\tau$ of vertices with label `0` in a tree excursion $\tau$. -/
def zeroLabelCount (t : OrderedTree ℤ) : ℕ :=
  vertexLabelCount 0 t

@[simp]
theorem zeroLabelCount_def (t : OrderedTree ℤ) :
    zeroLabelCount t = vertexLabelCount 0 t := by
  rw [zeroLabelCount]

/-! ### 3. Enriched Markov processes and convolution powers -/

/-- Enriched positive vertical profile process $\mathcal{Y}^+_k = (e^t_{k-1, k},
e^t_{k-1, k-1}, e^t_{k, k-1})$ (for $k \ge 1$). -/
def YPlus (t : OrderedTree ℤ) (k : ℕ) : ℕ × ℕ × ℕ :=
  (edgeCount ((k : ℤ) - 1) k t, edgeCount ((k : ℤ) - 1) ((k : ℤ) - 1) t,
    edgeCount k ((k : ℤ) - 1) t)

/-- Enriched negative vertical profile process $\mathcal{Y}^-_k = (e^t_{-k+1, -k},
e^t_{-k+1, -k+1}, e^t_{-k, -k+1})$ (for $k \ge 1$). -/
def YMinus (t : OrderedTree ℤ) (k : ℕ) : ℕ × ℕ × ℕ :=
  (edgeCount (-(k : ℤ) + 1) (-(k : ℤ)) t,
    edgeCount (-(k : ℤ) + 1) (-(k : ℤ) + 1) t,
    edgeCount (-(k : ℤ)) (-(k : ℤ) + 1) t)

theorem YPlus_def (t : OrderedTree ℤ) (k : ℕ) :
    YPlus t k = (edgeCount ((k : ℤ) - 1) k t, edgeCount ((k : ℤ) - 1) ((k : ℤ) - 1) t,
      edgeCount k ((k : ℤ) - 1) t) := by
  rw [YPlus]

theorem YMinus_def (t : OrderedTree ℤ) (k : ℕ) :
    YMinus t k = (edgeCount (-(k : ℤ) + 1) (-(k : ℤ)) t,
      edgeCount (-(k : ℤ) + 1) (-(k : ℤ) + 1) t,
      edgeCount (-(k : ℤ)) (-(k : ℤ) + 1) t) := by
  rw [YMinus]

/-- State space $\mathfrak{S}^* = \{(p, q, r) \in \mathbb{Z}_{\ge 0}^3 \mid
p = 0 \implies r = 0\}$. -/
def stateSpace : Set (ℕ × ℕ × ℕ) :=
  {s | s.1 = 0 → s.2.2 = 0}

@[simp]
theorem mem_stateSpace_iff (s : ℕ × ℕ × ℕ) :
    s ∈ stateSpace ↔ (s.1 = 0 → s.2.2 = 0) := by
  rw [stateSpace]
  rfl

/-- Pair state space $\mathfrak{S} = \{(p, r) \in \mathbb{Z}_{\ge 0}^2 \mid
p = 0 \implies r = 0\}$. -/
def pairSpace : Set (ℕ × ℕ) :=
  {s | s.1 = 0 → s.2 = 0}

@[simp]
theorem mem_pairSpace_iff (s : ℕ × ℕ) :
    s ∈ pairSpace ↔ (s.1 = 0 → s.2 = 0) := by
  rw [pairSpace]
  rfl

/-- `n`-fold convolution power of a `PMF` on an additive commutative monoid. -/
noncomputable def pmfConvPower {α : Type*} [AddCommMonoid α] (p : PMF α) : ℕ → PMF α
  | 0 => PMF.pure 0
  | n + 1 => (pmfConvPower p n).bind fun s ↦ p.map fun x ↦ s + x

@[simp]
theorem pmfConvPower_zero {α : Type*} [AddCommMonoid α] (p : PMF α) :
    pmfConvPower p 0 = PMF.pure 0 := by
  rw [pmfConvPower]

@[simp]
theorem pmfConvPower_succ {α : Type*} [AddCommMonoid α] (p : PMF α) (n : ℕ) :
    pmfConvPower p (n + 1) = (pmfConvPower p n).bind fun s ↦ p.map fun x ↦ s + x := by
  rw [pmfConvPower]

theorem pmfConvPower_one {α : Type*} [AddCommMonoid α] (p : PMF α) :
    pmfConvPower p 1 = p := by
  simp only [pmfConvPower_succ, pmfConvPower_zero, PMF.pure_bind, zero_add]
  exact PMF.map_id p

/-- Law $\eta_*$ of the counts of children of the root labelled `-1`, `0`, `1` under
$(\xi, \eta)$. -/
noncomputable def etaStarPMF (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)) :
    PMF (ℕ × ℕ × ℕ) :=
  ξ.bind fun k ↦
    (η k).map fun w : Fin k → Step ↦
      ((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
       (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
       (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card)

theorem etaStarPMF_apply (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)) (a b c : ℕ) :
    etaStarPMF ξ η (a, b, c) =
      ∑' k : ℕ, ξ k *
        ∑' w : Fin k → Step,
          if ((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
              (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
              (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card) = (a, b, c)
          then η k w else 0 := by
  rw [etaStarPMF]
  simp only [PMF.bind_apply, PMF.map_apply]
  congr 1
  ext k
  congr 1
  refine tsum_congr fun w ↦ ?_
  by_cases h : (a, b, c) =
      ((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
       (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
       (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card)
  · simp [h]
  · simp [h, Ne.symm h]

/-! ### 4. Combinatorial counting definitions -/

/-- Number $S_{\mathcal{A}}(n, k)$ of ordered `n`-tuples in `A ⊆ ℕ` summing to `k`. -/
noncomputable def countOrderedSum (A : Set ℕ) (n k : ℕ) : ℕ :=
  Nat.card {f : Fin n → ℕ // (∀ i, f i ∈ A) ∧ ∑ i, f i = k}

theorem countOrderedSum_def (A : Set ℕ) (n k : ℕ) :
    countOrderedSum A n k = Nat.card {f : Fin n → ℕ // (∀ i, f i ∈ A) ∧ ∑ i, f i = k} := by
  rw [countOrderedSum]

/-- Vertex count $n_k = \mathbf{1}_{k=0} + x_{k-1,k} + x_{k,k} + x_{k+1,k}$ associated with
an edge-profile array `x : ℤ → ℤ → ℕ` (with `x i j = 0` outside $\Delta_{\mathcal{S}}$). -/
def levelVertexCount (x : ℤ → ℤ → ℕ) (k : ℤ) : ℕ :=
  (if k = 0 then 1 else 0) + x (k - 1) k + x k k + x (k + 1) k

theorem levelVertexCount_def (x : ℤ → ℤ → ℕ) (k : ℤ) :
    levelVertexCount x k = (if k = 0 then 1 else 0) + x (k - 1) k + x k k + x (k + 1) k := by
  rw [levelVertexCount]

/-- Outgoing edge count $\kappa_k = x_{k,k-1} + x_{k,k} + x_{k,k+1}$ associated with `x`. -/
def levelOutEdgeCount (x : ℤ → ℤ → ℕ) (k : ℤ) : ℕ :=
  x k (k - 1) + x k k + x k (k + 1)

theorem levelOutEdgeCount_def (x : ℤ → ℤ → ℕ) (k : ℤ) :
    levelOutEdgeCount x k = x k (k - 1) + x k k + x k (k + 1) := by
  rw [levelOutEdgeCount]

/-- Maximum non-negative level $M^* = \max\{k \ge 0 \mid n_k > 0\}$ (defaulting to `0`
if empty). -/
noncomputable def maxActiveLevel (x : ℤ → ℤ → ℕ) : ℤ :=
  sSup {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k}

theorem maxActiveLevel_def (x : ℤ → ℤ → ℕ) :
    maxActiveLevel x = sSup {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k} := by
  rw [maxActiveLevel]

/-- Minimum non-positive level $M_* = \min\{k \le 0 \mid n_k > 0\}$ (defaulting to `0`
if empty). -/
noncomputable def minActiveLevel (x : ℤ → ℤ → ℕ) : ℤ :=
  sInf {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k}

theorem minActiveLevel_def (x : ℤ → ℤ → ℕ) :
    minActiveLevel x = sInf {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k} := by
  rw [minActiveLevel]

/-- A rooted Cayley tree on `Fin n` is a pair `(root, G)` where `G` is a tree on `Fin n`. -/
abbrev RootedCayleyTree (n : ℕ) : Type :=
  {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}

end Papers.arxiv_2611_12525
