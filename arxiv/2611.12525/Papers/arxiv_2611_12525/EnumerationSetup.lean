/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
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

public import Papers.arxiv_2611_12525.TreeCounting
public import Papers.arxiv_2611_12525.LukBijection
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enumeration Setup: Embedded Tree Classes and BGW Models

This module sets up the combinatorial classes of $\mathcal{S}$-embedded and canonically embedded
trees (Section 2.4 of `arXiv:2611.12525v1`), together with the five Bienaymé--Galton--Watson
models `(ξ, η)` used to prove the enumeration formulas in Section 5 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2611_12525

open Finset
open scoped BigOperators ENNReal

/-! ### 1. Step increments, out-degree constraints, and vertical edge profiles -/

mutual
  /-- Predicate asserting that every parent-to-child label increment in `t : OrderedTree ℤ`
  belongs to `S : Set Step`. -/
  @[expose] def HasStepIncrements (S : Set Step) : OrderedTree ℤ → Prop
    | .node l cs => HasStepIncrementsList S l cs

  /-- Helper predicate asserting `HasStepIncrements S` on a list of children under label `l`. -/
  @[expose] def HasStepIncrementsList (S : Set Step) (l : ℤ) : List (OrderedTree ℤ) → Prop
    | [] => True
    | c :: cs =>
      ((∃ h : c.label - l = -1 ∨ c.label - l = 0 ∨ c.label - l = 1,
          (⟨c.label - l, h⟩ : Step) ∈ S) ∧ HasStepIncrements S c) ∧
        HasStepIncrementsList S l cs
end

private theorem hasStepIncrementsList_iff (S : Set Step) (l : ℤ) (cs : List (OrderedTree ℤ)) :
    HasStepIncrementsList S l cs ↔
      ∀ c ∈ cs, (∃ h : c.label - l = -1 ∨ c.label - l = 0 ∨ c.label - l = 1,
        (⟨c.label - l, h⟩ : Step) ∈ S) ∧ HasStepIncrements S c := by
  induction cs with
  | nil => simp [HasStepIncrementsList]
  | cons c cs ih => simp [HasStepIncrementsList, ih]

@[simp, grind =]
theorem hasStepIncrements_node_iff (S : Set Step) (l : ℤ) (cs : List (OrderedTree ℤ)) :
    HasStepIncrements S (.node l cs) ↔
      ∀ c ∈ cs, (∃ h : c.label - l = -1 ∨ c.label - l = 0 ∨ c.label - l = 1,
        (⟨c.label - l, h⟩ : Step) ∈ S) ∧ HasStepIncrements S c := by
  rw [HasStepIncrements, hasStepIncrementsList_iff]

theorem isWellIncrement_of_hasStepIncrements {S : Set Step} {t : OrderedTree ℤ}
    (ht : HasStepIncrements S t) : IsWellIncrement t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [hasStepIncrements_node_iff] at ht; rw [isWellIncrement_node_iff]
    intro c hc; obtain ⟨⟨hinc, _⟩, hcs⟩ := ht c hc; exact ⟨hinc, ih c hc hcs⟩

theorem hasStepIncrements_univ_iff (t : OrderedTree ℤ) :
    HasStepIncrements Set.univ t ↔ IsWellIncrement t := by
  constructor
  · exact isWellIncrement_of_hasStepIncrements
  · intro ht
    induction t using OrderedTree.ind with
    | node l cs ih =>
      rw [isWellIncrement_node_iff] at ht; rw [hasStepIncrements_node_iff]
      intro c hc; obtain ⟨hinc, hcw⟩ := ht c hc; exact ⟨⟨hinc, Set.mem_univ _⟩, ih c hc hcw⟩

theorem edgeCount_eq_zero_of_notMem_steps {S : Set Step} {t : OrderedTree ℤ}
    (ht : HasStepIncrements S t) {i j : ℤ} (hij : ∀ s ∈ S, j - i ≠ (s : ℤ)) :
    edgeCount i j t = 0 := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [hasStepIncrements_node_iff] at ht; rw [edgeCount_node]
    have h1 : cs.countP (fun c ↦ decide (l = i ∧ c.label = j)) = 0 := by
      rw [List.countP_eq_zero]
      intro c hc; simp only [decide_eq_true_eq, not_and]; rintro rfl rfl
      obtain ⟨⟨hinc, hmem⟩, _⟩ := ht c hc; exact hij ⟨c.label - l, hinc⟩ hmem rfl
    have h2 : (cs.map (edgeCount i j)).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro m hm; rcases List.mem_map.mp hm with ⟨c, hc, rfl⟩; exact ih c hc (ht c hc).2
    omega

mutual
  /-- Predicate asserting that every vertex of `t : OrderedTree ℤ` has out-degree in `A`. -/
  @[expose] def AllOutDegIn (A : Set ℕ) : OrderedTree ℤ → Prop
    | .node _ cs => cs.length ∈ A ∧ AllOutDegInList A cs

  /-- Helper predicate asserting `AllOutDegIn A` on a list of child subtrees. -/
  @[expose] def AllOutDegInList (A : Set ℕ) : List (OrderedTree ℤ) → Prop
    | [] => True
    | c :: cs => AllOutDegIn A c ∧ AllOutDegInList A cs
end

private theorem allOutDegInList_iff (A : Set ℕ) (cs : List (OrderedTree ℤ)) :
    AllOutDegInList A cs ↔ ∀ c ∈ cs, AllOutDegIn A c := by
  induction cs with
  | nil => simp [AllOutDegInList]
  | cons c cs ih => simp [AllOutDegInList, ih]

@[simp, grind =]
theorem allOutDegIn_node_iff (A : Set ℕ) (l : ℤ) (cs : List (OrderedTree ℤ)) :
    AllOutDegIn A (.node l cs) ↔ cs.length ∈ A ∧ ∀ c ∈ cs, AllOutDegIn A c := by
  rw [AllOutDegIn, allOutDegInList_iff]

theorem allOutDegIn_univ (t : OrderedTree ℤ) : AllOutDegIn Set.univ t := by
  induction t using OrderedTree.ind with
  | node l cs ih => exact (allOutDegIn_node_iff Set.univ l cs).mpr ⟨Set.mem_univ _, ih⟩

/-- Predicate asserting that `t : OrderedTree ℤ` has vertical edge profile `x`. -/
@[expose] def HasEdgeProfile (x : ℤ → ℤ → ℕ) (t : OrderedTree ℤ) : Prop :=
  ∀ i j : ℤ, edgeCount i j t = x i j

theorem hasEdgeProfile_def (x : ℤ → ℤ → ℕ) (t : OrderedTree ℤ) :
    HasEdgeProfile x t ↔ ∀ i j : ℤ, edgeCount i j t = x i j := by
  rw [HasEdgeProfile]

theorem numVertices_eq_nodeCount {α : Type*} (t : OrderedTree α) :
    numVertices t = t.nodeCount := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [numVertices_node, OrderedTree.nodeCount_node]
    congr 1; exact congrArg List.sum (List.map_congr_left ih)

theorem one_le_numVertices {α : Type*} (t : OrderedTree α) : 1 ≤ numVertices t := by
  rw [numVertices_eq_nodeCount]; exact t.one_le_nodeCount

private theorem finite_edgeCount_support (t : OrderedTree ℤ) :
    {p : ℤ × ℤ | edgeCount p.1 p.2 t ≠ 0}.Finite := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    have hsub : {p : ℤ × ℤ | edgeCount p.1 p.2 (.node l cs) ≠ 0} ⊆
        (cs.map fun c ↦ (l, c.label)).toFinset ∪
          ⋃ c ∈ cs, {p : ℤ × ℤ | edgeCount p.1 p.2 c ≠ 0} := by
      intro ⟨i, j⟩ hij
      simp only [Set.mem_ofPred_eq, edgeCount_node, ne_eq] at hij
      simp only [Set.mem_union, Finset.mem_coe, List.mem_toFinset, List.mem_map,
        Set.mem_iUnion, Set.mem_ofPred_eq]
      by_cases hcp : cs.countP (fun c ↦ decide (l = i ∧ c.label = j)) ≠ 0
      · left
        have hpos : 0 < cs.countP (fun c ↦ decide (l = i ∧ c.label = j)) :=
          Nat.pos_of_ne_zero hcp
        rw [List.countP_pos_iff] at hpos; rcases hpos with ⟨c, hc, hdec⟩
        simp only [decide_eq_true_eq] at hdec; exact ⟨c, hc, Prod.ext hdec.1 hdec.2⟩
      · right; have hsum : (cs.map (edgeCount i j)).sum ≠ 0 := by omega
        by_contra hnone; push Not at hnone
        have hzero : (cs.map (edgeCount i j)).sum = 0 := by
          rw [List.sum_eq_zero_iff]; intro m hm; rcases List.mem_map.mp hm with ⟨c, hc, rfl⟩
          exact hnone c hc
        exact hsum hzero
    exact Set.Finite.subset (Set.Finite.union (Finset.finite_toSet _)
      (cs.finite_toSet.biUnion fun c hc ↦ ih c hc)) hsub

private theorem summable_nat_of_finite {α : Type*} {f : α → ℕ}
    (h : {a | f a ≠ 0}.Finite) : Summable f :=
  summable_of_ne_finset_zero (s := h.toFinset) fun b hb ↦ by
    by_contra h0; exact hb (h.mem_toFinset.mpr h0)

theorem tsum_edgeCount_add_one (t : OrderedTree ℤ) :
    (∑' p : ℤ × ℤ, edgeCount p.1 p.2 t) + 1 = numVertices t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    have hcount : ∀ p : ℤ × ℤ,
        edgeCount p.1 p.2 (.node l cs) =
          (cs.map fun c ↦ if p = (l, c.label) then 1 else 0).sum +
            (cs.map fun c ↦ edgeCount p.1 p.2 c).sum := by
      intro p; rw [edgeCount_node]; congr 1; clear ih
      induction cs with
      | nil => simp
      | cons c cs ihc =>
        rw [List.countP_cons, List.map_cons, List.sum_cons, ihc]
        by_cases hp : p = (l, c.label)
        · have hdec : decide (l = p.1 ∧ c.label = p.2) = true :=
            decide_eq_true ⟨hp ▸ rfl, hp ▸ rfl⟩
          rw [hdec, ite_eq_left_iff.mpr fun h ↦ absurd hp h]; simp; omega
        · have hdec : decide (l = p.1 ∧ c.label = p.2) = false :=
            decide_eq_false fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
          rw [hdec, ite_eq_right_iff.mpr fun h ↦ absurd h hp]; simp
    have hsum_term : ∀ (f : OrderedTree ℤ → ℤ × ℤ → ℕ),
        (∀ c ∈ cs, {p | f c p ≠ 0}.Finite) →
        (∑' p : ℤ × ℤ, (cs.map fun c ↦ f c p).sum) =
          (cs.map fun c ↦ ∑' p : ℤ × ℤ, f c p).sum := by
      intro f hf; clear ih hcount
      induction cs with
      | nil => simp
      | cons c cs ihc =>
        have hsum1 := summable_nat_of_finite (hf c List.mem_cons_self)
        have hsum2 : Summable fun p : ℤ × ℤ ↦ (cs.map fun d ↦ f d p).sum := by
          refine summable_nat_of_finite (Set.Finite.subset (cs.finite_toSet.biUnion fun d hd ↦
            hf d (List.mem_cons_of_mem c hd)) fun p hp ↦ ?_)
          simp only [Set.mem_ofPred_eq, ne_eq, List.sum_eq_zero_iff, List.mem_map,
            not_forall] at hp
          rcases hp with ⟨_, ⟨d, hd, rfl⟩, hne⟩; exact Set.mem_biUnion hd hne
        simp only [List.map_cons, List.sum_cons]
        rw [hsum1.tsum_add hsum2, ihc fun d hd ↦ hf d (List.mem_cons_of_mem c hd)]
    have hfin_a :
        {p : ℤ × ℤ | (cs.map fun c ↦ if p = (l, c.label) then 1 else 0).sum ≠ 0}.Finite := by
      refine Set.Finite.subset (Finset.finite_toSet (cs.map fun c ↦ (l, c.label)).toFinset)
        fun p hp ↦ ?_
      simp only [Set.mem_ofPred_eq, ne_eq, List.sum_eq_zero_iff, List.mem_map, not_forall] at hp
      rcases hp with ⟨_, ⟨c, hc, rfl⟩, hne⟩
      split_ifs at hne with heq
      · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]; exact ⟨c, hc, heq.symm⟩
      · exact absurd rfl hne
    have hfin_b : {p : ℤ × ℤ | (cs.map fun c ↦ edgeCount p.1 p.2 c).sum ≠ 0}.Finite := by
      refine Set.Finite.subset (cs.finite_toSet.biUnion fun c hc ↦
        finite_edgeCount_support c) fun p hp ↦ ?_
      simp only [Set.mem_ofPred_eq, ne_eq, List.sum_eq_zero_iff, List.mem_map, not_forall] at hp
      rcases hp with ⟨_, ⟨c, hc, rfl⟩, hne⟩; exact Set.mem_biUnion hc hne
    have hlen_sum : cs.length + (cs.map fun c ↦ numVertices c - 1).sum + 1 =
        1 + (cs.map numVertices).sum := by
      clear ih hcount hsum_term hfin_a hfin_b
      induction cs with
      | nil => simp
      | cons c cs ihc =>
        have hc1 := one_le_numVertices c
        simp only [List.length_cons, List.map_cons, List.sum_cons] at ihc ⊢; omega
    calc
      (∑' p : ℤ × ℤ, edgeCount p.1 p.2 (.node l cs)) + 1
          = (∑' p : ℤ × ℤ,
              ((cs.map fun c ↦ if p = (l, c.label) then 1 else 0).sum +
                (cs.map fun c ↦ edgeCount p.1 p.2 c).sum)) + 1 := by
        congr 1; exact tsum_congr hcount
      _ = ((∑' p : ℤ × ℤ, (cs.map fun c ↦ if p = (l, c.label) then 1 else 0).sum) +
            ∑' p : ℤ × ℤ, (cs.map fun c ↦ edgeCount p.1 p.2 c).sum) + 1 := by
        rw [(summable_nat_of_finite hfin_a).tsum_add (summable_nat_of_finite hfin_b)]
      _ = ((cs.map fun c ↦ ∑' p : ℤ × ℤ, if p = (l, c.label) then 1 else 0).sum +
            (cs.map fun c ↦ ∑' p : ℤ × ℤ, edgeCount p.1 p.2 c).sum) + 1 := by
        congr 1; congr 1
        · exact hsum_term (fun c p ↦ if p = (l, c.label) then 1 else 0) fun c _ ↦
            Set.Finite.subset (Set.finite_singleton (l, c.label)) fun p hp ↦ by
              by_contra hne; simp [hne] at hp
        · exact hsum_term (fun c p ↦ edgeCount p.1 p.2 c) fun c _ ↦ finite_edgeCount_support c
      _ = (cs.length + (cs.map fun c ↦ numVertices c - 1).sum) + 1 := by
        congr 1; congr 1
        · have h1 : (cs.map fun c ↦ ∑' p : ℤ × ℤ, if p = (l, c.label) then 1 else 0) =
              List.replicate cs.length 1 :=
            List.ext_getElem (by simp) fun i hi _ ↦ by simp [tsum_ite_eq]
          rw [h1, List.sum_replicate, smul_eq_mul, mul_one]
        · congr 1; refine List.map_congr_left fun c hc ↦ ?_; have hih := ih c hc; omega
      _ = 1 + (cs.map numVertices).sum := hlen_sum
      _ = numVertices (.node l cs) := (numVertices_node l cs).symm

theorem numVertices_eq_of_hasEdgeProfile {x : ℤ → ℤ → ℕ} {t : OrderedTree ℤ}
    (h : HasEdgeProfile x t) :
    numVertices t = (∑' p : ℤ × ℤ, x p.1 p.2) + 1 := by
  have heq : (fun p : ℤ × ℤ ↦ edgeCount p.1 p.2 t) = fun p : ℤ × ℤ ↦ x p.1 p.2 :=
    funext fun p ↦ h p.1 p.2
  rw [← tsum_edgeCount_add_one t, heq]

theorem hasStepIncrements_of_hasEdgeProfile {S : Set Step} {x : ℤ → ℤ → ℕ}
    (hx : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0)
    {t : OrderedTree ℤ} (hwt : IsWellIncrement t) (hprof : HasEdgeProfile x t) :
    HasStepIncrements S t := by
  have hle : ∀ (u : OrderedTree ℤ),
      (∀ i j : ℤ, edgeCount i j u ≤ edgeCount i j t) → IsWellIncrement u →
      HasStepIncrements S u := by
    intro u hbound hu
    induction u using OrderedTree.ind with
    | node l cs ih =>
      rw [isWellIncrement_node_iff] at hu; rw [hasStepIncrements_node_iff]
      intro c hc; have hc_inc := (hu c hc).1
      have hc_bound : ∀ i j : ℤ, edgeCount i j c ≤ edgeCount i j t := fun i j ↦ by
        have hnode := hbound i j; rw [edgeCount_node] at hnode
        exact (List.le_sum_of_mem (List.mem_map_of_mem hc)).trans
          ((Nat.le_add_left _ _).trans hnode)
      refine ⟨⟨hc_inc, ?_⟩, ih c hc hc_bound (hu c hc).2⟩
      by_contra hnot
      have h0 : x l c.label = 0 := hx l c.label fun s hs heq ↦ hnot (by
        have hseq : (⟨c.label - l, hc_inc⟩ : Step) = s := Subtype.ext heq; exact hseq ▸ hs)
      have hge1 : 1 ≤ edgeCount l c.label (.node l cs) := by
        rw [edgeCount_node]
        have hpos : 0 < cs.countP (fun d ↦ decide (l = l ∧ d.label = c.label)) :=
          List.countP_pos_iff.mpr ⟨c, hc, by simp⟩
        omega
      have heq0 := (hbound l c.label).trans (hprof l c.label).le
      omega
  exact hle t (fun _ _ ↦ le_rfl) hwt

/-- The class $\mathcal{T}^{\mathcal{S}}_{\mathcal{A}\text{-ary}}(\underline{x})$ of
$\mathcal{S}$-embedded $\mathcal{A}$-ary trees with vertical edge profile `x`. -/
@[expose] def SEmbeddedAaryTrees (S : Set Step) (A : Set ℕ) (x : ℤ → ℤ → ℕ) : Type :=
  {t : WellLabelledTree 0 // HasStepIncrements S t.1 ∧ AllOutDegIn A t.1 ∧ HasEdgeProfile x t.1}

/-- The class $\mathcal{T}^{\mathcal{S}}_{\text{plane}}(\underline{x})$ of
$\mathcal{S}$-embedded plane trees with vertical edge profile `x`. -/
abbrev SEmbeddedPlaneTrees (S : Set Step) (x : ℤ → ℤ → ℕ) : Type :=
  SEmbeddedAaryTrees S Set.univ x

/-- The class $\mathcal{T}^{\mathcal{S}}_{d\text{-ary}}(\underline{x})$ of
$\mathcal{S}$-embedded $d$-ary trees with vertical edge profile `x`. -/
abbrev SEmbeddedDAryTrees (S : Set Step) (d : ℕ) (x : ℤ → ℤ → ℕ) : Type :=
  SEmbeddedAaryTrees S {0, d} x

/-- Equivalence between `SEmbeddedPlaneTrees S x` and `WellLabelledTree 0` with profile `x`,
when `x` vanishes off `S`-increments. -/
def sEmbeddedPlaneTreesEquivProfile (S : Set Step) (x : ℤ → ℤ → ℕ)
    (hx : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0) :
    SEmbeddedPlaneTrees S x ≃ {t : WellLabelledTree 0 // HasEdgeProfile x t.1} :=
  { toFun := fun t ↦ ⟨t.1, t.2.2.2⟩
    invFun := fun t ↦ ⟨t.1,
      hasStepIncrements_of_hasEdgeProfile hx ((isWellLabelled_iff 0 t.1.1).mp t.1.2).2 t.2,
      allOutDegIn_univ t.1.1, t.2⟩
    left_inv := fun ⟨_, _⟩ ↦ rfl
    right_inv := fun ⟨_, _⟩ ↦ rfl }

private theorem allLabels_mono {P Q : ℤ → Prop} (h : ∀ l, P l → Q l) {t : OrderedTree ℤ}
    (ht : AllLabels P t) : AllLabels Q t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at ht ⊢; exact ⟨h l ht.1, fun c hc ↦ ih c hc (ht.2 c hc)⟩

private theorem allLabels_abs_step {y x : ℤ} {d : ℤ} (hstep : |y - x| ≤ 1)
    {c : OrderedTree ℤ} (hc : AllLabels (fun l ↦ |l - y| ≤ d) c) :
    AllLabels (fun l ↦ |l - x| ≤ d + 1) c :=
  allLabels_mono (fun l hl ↦ by
    have h1 : |l - x| ≤ |l - y| + |y - x| := by
      simpa [sub_add_sub_cancel] using abs_add_le (l - y) (y - x)
    linarith [hl, hstep]) hc

private theorem allLabels_abs_sub_le_of_isWellIncrement (t : OrderedTree ℤ)
    (ht : IsWellIncrement t) :
    AllLabels (fun l ↦ |l - t.label| ≤ (numVertices t : ℤ)) t := by
  induction t using OrderedTree.ind with
  | node x cs ih =>
    rw [isWellIncrement_node_iff] at ht
    rw [allLabels_node_iff, OrderedTree.label_node]
    refine ⟨by simp only [sub_self, abs_zero]; exact Int.natCast_nonneg _, fun c hc ↦ ?_⟩
    obtain ⟨hinc, hcw⟩ := ht c hc
    have hstep : |c.label - x| ≤ 1 := (step_mem_iff _).mp hinc
    have hcih := allLabels_abs_step hstep (ih c hc hcw)
    have hlt := numVertices_mem_lt (l := x) hc
    exact allLabels_mono (fun l hl ↦ by linarith) hcih

private theorem finite_orderedTree_bounded (n : ℕ) (M : ℤ) :
    Finite {t : OrderedTree ℤ // numVertices t ≤ n ∧ AllLabels (fun l ↦ |l| ≤ M) t} := by
  induction n with
  | zero =>
    have : IsEmpty {t : OrderedTree ℤ // numVertices t ≤ 0 ∧ AllLabels (fun l ↦ |l| ≤ M) t} :=
      ⟨fun ⟨t, ht, _⟩ ↦ by have := one_le_numVertices t; omega⟩
    exact Finite.of_equiv Empty (Equiv.equivOfIsEmpty _ _).symm
  | succ n ih =>
    let C := {c : OrderedTree ℤ // numVertices c ≤ n ∧ AllLabels (fun l ↦ |l| ≤ M) c}
    let _ : Finite C := ih
    let B := (Finset.Icc (-M) M) × (Σ k : Fin (n + 1), Fin k.1 → C)
    let _ : Finite B := inferInstance
    let f : {t : OrderedTree ℤ // numVertices t ≤ n + 1 ∧ AllLabels (fun l ↦ |l| ≤ M) t} → B :=
      fun ⟨t, hnt, halt⟩ ↦ match t with
        | .node l cs =>
          have hall := (allLabels_node_iff _ l cs).mp halt
          have hmem : l ∈ Finset.Icc (-M) M := Finset.mem_Icc.mpr (abs_le.mp hall.1)
          have hlen : cs.length < n + 1 := by
            have h1 : 1 + (cs.map numVertices).sum ≤ n + 1 := by
              rw [← numVertices_node l cs]; exact hnt
            have h2 : cs.length ≤ (cs.map numVertices).sum := by
              clear hnt halt hall hmem h1
              induction cs with
              | nil => simp
              | cons c cs ihc =>
                have := one_le_numVertices c
                simp only [List.length_cons, List.map_cons, List.sum_cons] at ihc ⊢; omega
            omega
          ⟨⟨l, hmem⟩, ⟨cs.length, hlen⟩, fun i ↦
            ⟨cs[i.1], Nat.le_of_lt_succ ((numVertices_mem_lt (List.getElem_mem i.2)).trans_le hnt),
              hall.2 cs[i.1] (List.getElem_mem i.2)⟩⟩
    refine Finite.of_injective f ?_
    rintro ⟨⟨l₁, cs₁⟩, h1⟩ ⟨⟨l₂, cs₂⟩, h2⟩ heq
    have hl : l₁ = l₂ := by simpa [f] using congrArg (fun b : B ↦ b.1.1) heq
    subst hl
    have hlen : cs₁.length = cs₂.length := by
      have hk := congrArg (fun b : B ↦ b.2.1.1) heq; simpa [f] using hk
    have hcs : cs₁ = cs₂ := List.ext_getElem hlen fun i hi₁ hi₂ ↦ by
      have hfn : ∀ (k₁ k₂ : Fin (n + 1)) (hk : k₁ = k₂)
          (g₁ : Fin k₁.1 → C) (g₂ : Fin k₂.1 → C),
          (⟨k₁, g₁⟩ : Σ k : Fin (n + 1), Fin k.1 → C) = ⟨k₂, g₂⟩ →
          ∀ i (hi₁ : i < k₁.1) (hi₂ : i < k₂.1), (g₁ ⟨i, hi₁⟩).1 = (g₂ ⟨i, hi₂⟩).1 := by
        rintro k₁ _ rfl g₁ g₂ hσ i hi₁ hi₂; cases hσ; rfl
      exact hfn _ _ (Fin.ext hlen) _ _ (congrArg (fun b : B ↦ b.2) heq) i hi₁ hi₂
    subst hcs; rfl

theorem finite_wellLabelledTree_numVertices (x : ℤ) (n : ℕ) :
    Finite {t : WellLabelledTree x // numVertices t.1 = n} := by
  let T := {t : OrderedTree ℤ // numVertices t ≤ n ∧ AllLabels (fun l ↦ |l| ≤ |x| + n) t}
  let _ : Finite T := finite_orderedTree_bounded n (|x| + n)
  let f : {t : WellLabelledTree x // numVertices t.1 = n} → T := fun ⟨⟨t, ht⟩, hnt⟩ ↦
    ⟨t, hnt.le, by
      have hwl := (isWellLabelled_iff x t).mp ht
      have hbound := allLabels_abs_sub_le_of_isWellIncrement t hwl.2
      rw [hwl.1, hnt] at hbound
      exact allLabels_mono (fun l hl ↦ by
        have h1 : |l| ≤ |l - x| + |x| := by simpa using abs_add_le (l - x) x
        linarith) hbound⟩
  exact Finite.of_injective f fun ⟨⟨t₁, _⟩, _⟩ ⟨⟨t₂, _⟩, _⟩ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : T ↦ z.1) h))

theorem finite_sEmbeddedAaryTrees (S : Set Step) (A : Set ℕ) (x : ℤ → ℤ → ℕ) :
    Finite (SEmbeddedAaryTrees S A x) := by
  let N := ∑' p : ℤ × ℤ, x p.1 p.2
  let f : SEmbeddedAaryTrees S A x → {t : WellLabelledTree 0 // numVertices t.1 = N + 1} :=
    fun ⟨t, ht⟩ ↦ ⟨t, numVertices_eq_of_hasEdgeProfile ht.2.2⟩
  let _ : Finite {t : WellLabelledTree 0 // numVertices t.1 = N + 1} :=
    finite_wellLabelledTree_numVertices 0 (N + 1)
  exact Finite.of_injective f fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (congrArg (fun z : {t : WellLabelledTree 0 // numVertices t.1 = N + 1} ↦ z.1) h)

end Papers.arxiv_2611_12525
