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

public import Papers.arxiv_2611_12525.EnumerationSetup

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Tree Classes and BGW Models 3–5

This module defines the canonically embedded tree classes from Section 2.4.2 of
`arXiv:2611.12525v1` (`CanonCompleteTrees`, `CanonIncompleteTrees`, `CanonMotzkinTrees`),
proves their finiteness, and constructs and analyzes the three Bienaymé--Galton--Watson models
(Models 3–5 of Section 5) used to enumerate them under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `IsCanonComplete`, `CanonCompleteTrees`: canonically $\mathcal{S}$-embedded complete trees.
- `IsCanonIncomplete`, `CanonIncompleteTrees`: canonically $\mathcal{S}$-embedded incomplete.
- `IsCanonMotzkin`, `CanonMotzkinTrees`: canonically embedded Motzkin trees.
- `completeXi`, `completeEta`, `pmfConvPower_etaStar_complete`, `bgwLaw_complete_eq`: Model 3.
- `incompleteXi`, `incompleteEta`, `pmfConvPower_etaStar_incomplete`, `bgwLaw_incomplete_eq`.
- `motzkinXi`, `motzkinEta`, `pmfConvPower_etaStar_motzkin`, `bgwLaw_motzkin_eq`: Model 5.
-/

public section

namespace Papers.arxiv_2611_12525
open Finset
open scoped BigOperators ENNReal
/-! ### 1. Canonical Step Enumeration, Step Counts, and Tree Classes -/
@[reducible] private def stepLinearOrder : LinearOrder Step :=
  LinearOrder.lift' (fun s : Step ↦ (s : ℤ)) Subtype.val_injective
private theorem stepNegOne_ne_stepZero : stepNegOne ≠ stepZero :=
  fun h ↦ by have := congrArg Subtype.val h; simp at this
private theorem stepNegOne_ne_stepPosOne : stepNegOne ≠ stepPosOne :=
  fun h ↦ by have := congrArg Subtype.val h; simp at this
private theorem stepZero_ne_stepPosOne : stepZero ≠ stepPosOne :=
  fun h ↦ by have := congrArg Subtype.val h; simp at this
private theorem step_cases (s : Step) : s = stepNegOne ∨ s = stepZero ∨ s = stepPosOne := by
  rcases s with ⟨v, hv⟩; rcases hv with rfl | rfl | rfl
  · exact Or.inl (Subtype.ext (by simp))
  · exact Or.inr (Or.inl (Subtype.ext (by simp)))
  · exact Or.inr (Or.inr (Subtype.ext (by simp)))
private theorem step_finset_univ : (Finset.univ : Finset Step) =
    {stepNegOne, stepZero, stepPosOne} := by ext s; simp [step_cases s]
private theorem card_step_filter (S : Finset Step) : S.card = (if stepNegOne ∈ S then 1 else 0) +
    (if stepZero ∈ S then 1 else 0) + (if stepPosOne ∈ S then 1 else 0) := by
  classical
  have h := Finset.card_filter (· ∈ S) (Finset.univ : Finset Step)
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at h
  rw [h, step_finset_univ,
    Finset.sum_insert (by simp [stepNegOne_ne_stepZero, stepNegOne_ne_stepPosOne]),
    Finset.sum_insert (by simp [stepZero_ne_stepPosOne]), Finset.sum_singleton, add_assoc]
/-- Increasing enumeration of `S : Finset Step` with respect to the integer order on `Step`. -/
def canonStepSeq (S : Finset Step) : Fin S.card → Step :=
  let _ : LinearOrder Step := stepLinearOrder; S.orderEmbOfFin rfl
theorem canonStepSeq_mem (S : Finset Step) (i : Fin S.card) : canonStepSeq S i ∈ S :=
  let _ : LinearOrder Step := stepLinearOrder; S.orderEmbOfFin_mem rfl i
theorem canonStepSeq_strictMono (S : Finset Step) :
    StrictMono (fun i : Fin S.card ↦ (canonStepSeq S i : ℤ)) :=
  let _ : LinearOrder Step := stepLinearOrder; fun _ _ hij ↦ (S.orderEmbOfFin rfl).strictMono hij
theorem canonStepSeq_injective (S : Finset Step) : Function.Injective (canonStepSeq S) :=
  fun _ _ h ↦ (canonStepSeq_strictMono S).injective (congrArg Subtype.val h)
theorem canonStepSeq_range (S : Finset Step) : Finset.univ.image (canonStepSeq S) = S := by
  let _ : LinearOrder Step := stepLinearOrder; rw [canonStepSeq]
  convert S.image_orderEmbOfFin_univ rfl
/-- Projection selecting the count of `s : Step` from `(yNeg, yZero, yPos)`. -/
def stepCount (s : Step) (y : ℕ × ℕ × ℕ) : ℕ :=
  if s = stepNegOne then y.1 else if s = stepZero then y.2.1 else y.2.2
@[simp] theorem stepCount_negOne (y : ℕ × ℕ × ℕ) :
    stepCount stepNegOne y = y.1 := by simp [stepCount]
@[simp] theorem stepCount_zero (y : ℕ × ℕ × ℕ) :
    stepCount stepZero y = y.2.1 := by simp [stepCount, stepNegOne_ne_stepZero.symm]
@[simp] theorem stepCount_posOne (y : ℕ × ℕ × ℕ) :
    stepCount stepPosOne y = y.2.2 := by
  simp [stepCount, stepNegOne_ne_stepPosOne.symm, stepZero_ne_stepPosOne.symm]
theorem stepCount_add (s : Step) (u v : ℕ × ℕ × ℕ) : stepCount s (u + v) =
    stepCount s u + stepCount s v := by rcases step_cases s with rfl | rfl | rfl <;> simp
private theorem finite_wellLabelled_sub {P : OrderedTree ℤ → Prop} (x : ℤ → ℤ → ℕ) :
    Finite {t : WellLabelledTree 0 // P t.1 ∧ HasEdgeProfile x t.1} := by
  let N := ∑' p : ℤ × ℤ, x p.1 p.2
  let f : {t : WellLabelledTree 0 // P t.1 ∧ HasEdgeProfile x t.1} →
      {t : WellLabelledTree 0 // numVertices t.1 = N + 1} :=
    fun ⟨t, ht⟩ ↦ ⟨t, numVertices_eq_of_hasEdgeProfile ht.2⟩
  let _ : Finite {t : WellLabelledTree 0 // numVertices t.1 = N + 1} :=
    finite_wellLabelledTree_numVertices 0 (N + 1)
  exact Finite.of_injective f fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (congrArg (fun z : {t : WellLabelledTree 0 // numVertices t.1 = N + 1} ↦ z.1) h)
mutual
  /-- Predicate asserting that `t : OrderedTree ℤ` is a canonically `S`-embedded complete tree:
  every non-leaf vertex has `S.card` children whose label increments form `canonStepSeq S`. -/
  def IsCanonComplete (S : Finset Step) : OrderedTree ℤ → Prop
    | .node l cs => (cs = [] ∨ ∃ h : cs.length = S.card,
        ∀ i : Fin cs.length, cs[i].label - l = (canonStepSeq S ⟨i.1, h ▸ i.2⟩ : ℤ)) ∧
        IsCanonCompleteList S cs
  /-- Helper predicate asserting `IsCanonComplete S` on a list of child subtrees. -/
  def IsCanonCompleteList (S : Finset Step) : List (OrderedTree ℤ) → Prop
    | [] => True
    | c :: cs => IsCanonComplete S c ∧ IsCanonCompleteList S cs
end
private theorem isCanonCompleteList_iff (S : Finset Step) (cs : List (OrderedTree ℤ)) :
    IsCanonCompleteList S cs ↔ ∀ c ∈ cs, IsCanonComplete S c := by
  induction cs with
  | nil => simp [IsCanonCompleteList]
  | cons _ _ ih => simp [IsCanonCompleteList, ih]
@[simp, grind =]
theorem isCanonComplete_node_iff (S : Finset Step) (l : ℤ) (cs : List (OrderedTree ℤ)) :
    IsCanonComplete S (.node l cs) ↔ (cs = [] ∨ ∃ h : cs.length = S.card,
        ∀ i : Fin cs.length, cs[i].label - l = (canonStepSeq S ⟨i.1, h ▸ i.2⟩ : ℤ)) ∧
        ∀ c ∈ cs, IsCanonComplete S c := by rw [IsCanonComplete, isCanonCompleteList_iff]
theorem hasStepIncrements_of_isCanonComplete {S : Finset Step} {t : OrderedTree ℤ}
    (ht : IsCanonComplete S t) : HasStepIncrements (S : Set Step) t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isCanonComplete_node_iff] at ht; rw [hasStepIncrements_node_iff]; intro c hc
    refine ⟨?_, ih c hc (ht.2 c hc)⟩
    rcases ht.1 with rfl | ⟨hlen, hstep⟩
    · simp at hc
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      let s := canonStepSeq S ⟨i, hlen ▸ hi⟩; have hseq := hstep ⟨i, hi⟩
      exact ⟨hseq ▸ s.2, (Subtype.ext hseq : (⟨cs[i].label - l, hseq ▸ s.2⟩ : Step) = s).symm ▸
        canonStepSeq_mem S ⟨i, hlen ▸ hi⟩⟩
theorem allOutDegIn_of_isCanonComplete {S : Finset Step} {t : OrderedTree ℤ}
    (ht : IsCanonComplete S t) : AllOutDegIn {0, S.card} t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isCanonComplete_node_iff] at ht; rw [allOutDegIn_node_iff]
    refine ⟨?_, fun c hc ↦ ih c hc (ht.2 c hc)⟩
    rcases ht.1 with rfl | ⟨hlen, _⟩ <;> [simp; simp [hlen]]
/-- The class $\mathcal{T}^{\mathcal{S}}_{\text{comp.}}(\underline{x})$ of canonically
`S`-embedded complete trees with vertical edge profile `x`. -/
@[expose] def CanonCompleteTrees (S : Finset Step) (x : ℤ → ℤ → ℕ) : Type :=
  {t : WellLabelledTree 0 // IsCanonComplete S t.1 ∧ HasEdgeProfile x t.1}
instance instFiniteCanonCompleteTrees (S : Finset Step) (x : ℤ → ℤ → ℕ) :
    Finite (CanonCompleteTrees S x) := finite_wellLabelled_sub x
mutual
  /-- Predicate asserting that at every vertex of `t : OrderedTree ℤ`, child labels are strictly
  increasing from left to right. -/
  def IsStrictMonoChildren : OrderedTree ℤ → Prop
    | .node _ cs =>
      (∀ i j : Fin cs.length, i < j → cs[i].label < cs[j].label) ∧ IsStrictMonoChildrenList cs
  /-- Helper predicate asserting `IsStrictMonoChildren` on a list of child subtrees. -/
  def IsStrictMonoChildrenList : List (OrderedTree ℤ) → Prop
    | [] => True
    | c :: cs => IsStrictMonoChildren c ∧ IsStrictMonoChildrenList cs
end
private theorem isStrictMonoChildrenList_iff (cs : List (OrderedTree ℤ)) :
    IsStrictMonoChildrenList cs ↔ ∀ c ∈ cs, IsStrictMonoChildren c := by
  induction cs with | nil => simp [IsStrictMonoChildrenList] | cons _ _ ih =>
    simp [IsStrictMonoChildrenList, ih]
@[simp, grind =]
theorem isStrictMonoChildren_node_iff (l : ℤ) (cs : List (OrderedTree ℤ)) :
    IsStrictMonoChildren (.node l cs) ↔
      (∀ i j : Fin cs.length, i < j → cs[i].label < cs[j].label) ∧
        ∀ c ∈ cs, IsStrictMonoChildren c := by
  rw [IsStrictMonoChildren, isStrictMonoChildrenList_iff]
/-- Predicate asserting that `t : OrderedTree ℤ` is a canonically `S`-embedded incomplete tree:
every increment lies in `S` and child labels at every vertex are strictly increasing. -/
def IsCanonIncomplete (S : Finset Step) (t : OrderedTree ℤ) : Prop :=
  HasStepIncrements (S : Set Step) t ∧ IsStrictMonoChildren t
theorem isCanonIncomplete_def (S : Finset Step) (t : OrderedTree ℤ) :
    IsCanonIncomplete S t ↔ HasStepIncrements (S : Set Step) t ∧ IsStrictMonoChildren t := by
  rw [IsCanonIncomplete]
@[simp, grind =]
theorem isCanonIncomplete_node_iff (S : Finset Step) (l : ℤ) (cs : List (OrderedTree ℤ)) :
    IsCanonIncomplete S (.node l cs) ↔
      (∀ c ∈ cs, (∃ h : c.label - l = -1 ∨ c.label - l = 0 ∨ c.label - l = 1,
          (⟨c.label - l, h⟩ : Step) ∈ S) ∧ IsCanonIncomplete S c) ∧
        (∀ i j : Fin cs.length, i < j → cs[i].label < cs[j].label) := by
  rw [IsCanonIncomplete, hasStepIncrements_node_iff, isStrictMonoChildren_node_iff]
  exact ⟨fun ⟨hs, hm, hmc⟩ ↦ ⟨fun c hc ↦ ⟨(hs c hc).1, ⟨(hs c hc).2, hmc c hc⟩⟩, hm⟩,
    fun ⟨hc, hm⟩ ↦ ⟨fun c hc' ↦ ⟨(hc c hc').1, (hc c hc').2.1⟩, hm, fun c hc' ↦ (hc c hc').2.2⟩⟩
theorem hasStepIncrements_of_isCanonIncomplete {S : Finset Step} {t : OrderedTree ℤ}
    (ht : IsCanonIncomplete S t) : HasStepIncrements (S : Set Step) t := ht.1
/-- The class $\mathcal{T}^{\mathcal{S}}_{\text{incomp.}}(\underline{x})$ of canonically
`S`-embedded incomplete trees with vertical edge profile `x`. -/
@[expose] def CanonIncompleteTrees (S : Finset Step) (x : ℤ → ℤ → ℕ) : Type :=
  {t : WellLabelledTree 0 // IsCanonIncomplete S t.1 ∧ HasEdgeProfile x t.1}
instance instFiniteCanonIncompleteTrees (S : Finset Step) (x : ℤ → ℤ → ℕ) :
    Finite (CanonIncompleteTrees S x) := finite_wellLabelled_sub x
mutual
  /-- Predicate asserting that `t : OrderedTree ℤ` is a canonically embedded Motzkin tree:
  each vertex has `0` children, `1` child with equal label, or `2` children with increments
  `-1` and `+1`. -/
  def IsCanonMotzkin : OrderedTree ℤ → Prop
    | .node l cs => (cs = [] ∨ (∃ c, cs = [c] ∧ c.label = l) ∨
        (∃ c₁ c₂, cs = [c₁, c₂] ∧ c₁.label = l - 1 ∧ c₂.label = l + 1)) ∧ IsCanonMotzkinList cs
  /-- Helper predicate asserting `IsCanonMotzkin` on a list of child subtrees. -/
  def IsCanonMotzkinList : List (OrderedTree ℤ) → Prop
    | [] => True
    | c :: cs => IsCanonMotzkin c ∧ IsCanonMotzkinList cs
end
private theorem isCanonMotzkinList_iff (cs : List (OrderedTree ℤ)) :
    IsCanonMotzkinList cs ↔ ∀ c ∈ cs, IsCanonMotzkin c := by
  induction cs with | nil => simp [IsCanonMotzkinList] | cons _ _ ih =>
    simp [IsCanonMotzkinList, ih]
@[simp, grind =]
theorem isCanonMotzkin_node_iff (l : ℤ) (cs : List (OrderedTree ℤ)) :
    IsCanonMotzkin (.node l cs) ↔ cs = [] ∨ (∃ c, cs = [c] ∧ c.label = l ∧ IsCanonMotzkin c) ∨
        (∃ c₁ c₂, cs = [c₁, c₂] ∧ c₁.label = l - 1 ∧ c₂.label = l + 1 ∧
          IsCanonMotzkin c₁ ∧ IsCanonMotzkin c₂) := by
  rw [IsCanonMotzkin, isCanonMotzkinList_iff]; constructor
  · rintro ⟨rfl | ⟨c, rfl, hl⟩ | ⟨c₁, c₂, rfl, h1, h2⟩, hcs⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨c, rfl, hl, hcs c List.mem_cons_self⟩)
    · exact Or.inr (Or.inr ⟨c₁, c₂, rfl, h1, h2, hcs c₁ List.mem_cons_self,
        hcs c₂ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  · rintro (rfl | ⟨c, rfl, hl, hc⟩ | ⟨c₁, c₂, rfl, h1, h2, hc₁, hc₂⟩)
    · exact ⟨Or.inl rfl, fun _ h ↦ by simp at h⟩
    · exact ⟨Or.inr (Or.inl ⟨c, rfl, hl⟩), fun d hd ↦ by
        simp only [List.mem_singleton] at hd; exact hd ▸ hc⟩
    · exact ⟨Or.inr (Or.inr ⟨c₁, c₂, rfl, h1, h2⟩), fun d hd ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> assumption⟩
theorem isWellIncrement_of_isCanonMotzkin {t : OrderedTree ℤ} (ht : IsCanonMotzkin t) :
    IsWellIncrement t := by induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isCanonMotzkin_node_iff] at ht; rw [isWellIncrement_node_iff]
    rcases ht with rfl | ⟨c, rfl, hl, hc⟩ | ⟨c₁, c₂, rfl, h1, h2, hc₁, hc₂⟩
    · simp
    · intro d hd; simp only [List.mem_singleton] at hd; subst hd
      exact ⟨Or.inr (Or.inl (by omega)), ih d List.mem_cons_self hc⟩
    · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;>
        [exact ⟨Or.inl (by omega), ih d List.mem_cons_self hc₁⟩;
         exact ⟨Or.inr (Or.inr (by omega)), ih d (List.mem_cons_of_mem _ List.mem_cons_self) hc₂⟩]
/-- The class $\mathcal{T}_{\text{Motzkin}}(\underline{x})$ of canonically embedded Motzkin
trees with vertical edge profile `x`. -/
@[expose] def CanonMotzkinTrees (x : ℤ → ℤ → ℕ) : Type :=
  {t : WellLabelledTree 0 // IsCanonMotzkin t.1 ∧ HasEdgeProfile x t.1}
instance instFiniteCanonMotzkinTrees (x : ℤ → ℤ → ℕ) : Finite (CanonMotzkinTrees x) :=
  finite_wellLabelled_sub x
private theorem sum_fin_list {α : Type*} (l : List α) (f : α → ℕ) :
    (∑ i : Fin l.length, f l[i]) = (l.map f).sum := by
  induction l with | nil => simp | cons a l ih =>
    simpa [ih, List.map_cons, List.sum_cons] using
      Fin.sum_univ_succ (fun i : Fin (l.length + 1) ↦ f (a :: l)[i])
private theorem sum_map_eq_of_forall {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with | nil => simp | cons a l ih =>
    simp [h a List.mem_cons_self, ih fun x hx ↦ h x (by simp [hx])]
private theorem prod3_add_right_inj {a b c : ℕ × ℕ × ℕ} (h : a + c = b + c) : a = b := by
  have h1 := congrArg (·.1) h; have h2 := congrArg (·.2.1) h; have h3 := congrArg (·.2.2) h
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2 h3; ext <;> omega
private theorem tsum_ite_add_eq (g : ℕ × ℕ × ℕ → ℝ≥0∞) (z d : ℕ × ℕ × ℕ) :
    (∑' u : ℕ × ℕ × ℕ, if z = u + d then g u else 0) =
      if d.1 ≤ z.1 ∧ d.2.1 ≤ z.2.1 ∧ d.2.2 ≤ z.2.2 then
        g (z.1 - d.1, z.2.1 - d.2.1, z.2.2 - d.2.2) else 0 := by
  by_cases hle : d.1 ≤ z.1 ∧ d.2.1 ≤ z.2.1 ∧ d.2.2 ≤ z.2.2
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hle hn)]
    let u₀ : ℕ × ℕ × ℕ := (z.1 - d.1, z.2.1 - d.2.1, z.2.2 - d.2.2)
    have hu₀ : z = u₀ + d := by
      rcases hle with ⟨h1, h2, h3⟩; ext <;> simp only [u₀, Prod.fst_add, Prod.snd_add] <;> omega
    rw [tsum_eq_single u₀ (fun u hu ↦ ite_eq_right_iff.mpr
        (fun heq ↦ absurd (prod3_add_right_inj (heq.symm.trans hu₀)) hu)),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hu₀ hn)]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hle)]
    exact tsum_eq_zero_iff.mpr fun u ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ⟨by
      have := congrArg (·.1) heq; simp at this; omega, by
      have := congrArg (·.2.1) heq; simp at this; omega, by
      have := congrArg (·.2.2) heq; simp at this; omega⟩ hle
private theorem tsum_mul_ite_add_eq (f : ℕ × ℕ × ℕ → ℝ≥0∞) (c : ℝ≥0∞) (z d : ℕ × ℕ × ℕ) :
    (∑' u : ℕ × ℕ × ℕ, f u * (if z = u + d then c else 0)) =
      if d.1 ≤ z.1 ∧ d.2.1 ≤ z.2.1 ∧ d.2.2 ≤ z.2.2 then
        f (z.1 - d.1, z.2.1 - d.2.1, z.2.2 - d.2.2) * c else 0 := by
  simpa [mul_ite, mul_zero] using tsum_ite_add_eq (fun u ↦ f u * c) z d
private theorem pmf_map_add_apply (p : PMF (ℕ × ℕ × ℕ)) (u z : ℕ × ℕ × ℕ) :
    (p.map fun x ↦ u + x) z = if u.1 ≤ z.1 ∧ u.2.1 ≤ z.2.1 ∧ u.2.2 ≤ z.2.2 then
        p (z.1 - u.1, z.2.1 - u.2.1, z.2.2 - u.2.2) else 0 := by
  rw [PMF.map_apply]; simpa [add_comm u] using tsum_ite_add_eq p z u
@[reducible] private def stepFilterTuple {k : ℕ} (w : Fin k → Step) : ℕ × ℕ × ℕ :=
  ((Finset.univ.filter fun i ↦ w i = stepNegOne).card,
   (Finset.univ.filter fun i ↦ w i = stepZero).card,
   (Finset.univ.filter fun i ↦ w i = stepPosOne).card)
private theorem tsum_count_pure {k : ℕ} (w₀ : Fin k → Step) (a b c : ℕ) :
    (∑' w : Fin k → Step, if stepFilterTuple w = (a, b, c) then PMF.pure w₀ w else 0) =
      if stepFilterTuple w₀ = (a, b, c) then 1 else 0 := by
  classical
  rw [tsum_eq_single w₀ (fun w hw ↦ by simp [PMF.pure_apply, hw])]; simp [PMF.pure_apply]
/-! ### 2. Model 3: Canonically S-embedded complete trees -/
/-- Parameter $\alpha = 1 - |\mathcal{S}|^{-1}$ for Models 3 and 4. -/
noncomputable def completeAlpha (S : Finset Step) : ℝ≥0∞ := 1 - (S.card : ℝ≥0∞)⁻¹
/-- Parameter $\beta = |\mathcal{S}|^{-1}$ for Models 3 and 4. -/
noncomputable def completeBeta (S : Finset Step) : ℝ≥0∞ := (S.card : ℝ≥0∞)⁻¹
theorem completeAlpha_def (S : Finset Step) :
    completeAlpha S = 1 - (S.card : ℝ≥0∞)⁻¹ := by rw [completeAlpha]
theorem completeBeta_def (S : Finset Step) :
    completeBeta S = (S.card : ℝ≥0∞)⁻¹ := by rw [completeBeta]
theorem completeBeta_le_one {S : Finset Step} (hS : 1 ≤ S.card) : completeBeta S ≤ 1 := by
  rw [completeBeta]; exact ENNReal.inv_le_one.mpr (by exact_mod_cast hS)
theorem completeAlpha_add_completeBeta {S : Finset Step} (hS : 1 ≤ S.card) :
    completeAlpha S + completeBeta S = 1 := by
  rw [completeAlpha, completeBeta]; exact tsub_add_cancel_of_le (completeBeta_le_one hS)
theorem completeAlpha_lt_one {S : Finset Step} (_hS : 1 ≤ S.card) : completeAlpha S < 1 := by
  rw [completeAlpha]; exact ENNReal.sub_lt_self ENNReal.one_ne_top (by positivity)
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
/-- Offspring distribution $\xi = \alpha \delta_0 + \beta \delta_{|\mathcal{S}|}$ for Model 3. -/
noncomputable def completeXi (S : Finset Step) (hS : 2 ≤ S.card) : PMF ℕ :=
  ⟨fun k ↦ if k = 0 then completeAlpha S else if k = S.card then completeBeta S else 0, by
    have hne : S.card ≠ 0 := by omega
    have hsum : (∑ k ∈ ({0, S.card} : Finset ℕ),
        if k = 0 then completeAlpha S else if k = S.card then completeBeta S else 0) = 1 := by
      rw [Finset.sum_pair hne.symm]; simp only [↓reduceIte, hne]
      exact completeAlpha_add_completeBeta (by omega)
    rw [← hsum]; refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2]⟩
@[simp] theorem completeXi_apply (S : Finset Step) (hS : 2 ≤ S.card) (k : ℕ) : completeXi S hS k =
      if k = 0 then completeAlpha S else if k = S.card then completeBeta S else 0 := by
  rw [completeXi]; rfl
theorem completeXi_one_lt_one (S : Finset Step) (hS : 2 ≤ S.card) : completeXi S hS 1 < 1 := by
  have hne : (1 : ℕ) ≠ S.card := by omega
  simp [completeXi_apply, hne]
theorem completeXi_mean_eq_one (S : Finset Step) (hS : 2 ≤ S.card) :
    ∑' k : ℕ, (k : ℝ≥0∞) * completeXi S hS k = 1 := by
  have hne : S.card ≠ 0 := by omega
  have hzero : ∀ k ∉ ({S.card} : Finset ℕ), (k : ℝ≥0∞) * completeXi S hS k = 0 := fun k hk ↦ by
    simp only [Finset.mem_singleton] at hk
    by_cases hk0 : k = 0 <;> simp [completeXi_apply, hk0, hk]
  rw [tsum_eq_sum hzero, Finset.sum_singleton]
  simp only [completeXi_apply, hne, ↓reduceIte, completeBeta]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne) (ENNReal.natCast_ne_top _)
/-- Displacement law for Model 3: deterministic `canonStepSeq S` at arity `S.card`. -/
noncomputable def completeEta (S : Finset Step) (_hS : 2 ≤ S.card) (k : ℕ) : PMF (Fin k → Step) :=
  if h : k = S.card then PMF.pure (fun i ↦ canonStepSeq S (Fin.cast h i))
  else PMF.pure (fun _ ↦ stepZero)
theorem completeEta_apply_card (S : Finset Step) (hS : 2 ≤ S.card) :
    completeEta S hS S.card = PMF.pure (canonStepSeq S) := by simp [completeEta]
private def sTriplet (S : Finset Step) : ℕ × ℕ × ℕ :=
  ((if stepNegOne ∈ S then 1 else 0), (if stepZero ∈ S then 1 else 0),
   (if stepPosOne ∈ S then 1 else 0))
private theorem sTriplet_ne_zero {S : Finset Step} (hS : 1 ≤ S.card) :
    sTriplet S ≠ (0, 0, 0) := by
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hS; intro heq
  rcases step_cases s with rfl | rfl | rfl
  · exact absurd (congrArg (·.1) heq) (by simp [sTriplet, hs])
  · exact absurd (congrArg (·.2.1) heq) (by simp [sTriplet, hs])
  · exact absurd (congrArg (·.2.2) heq) (by simp [sTriplet, hs])
private theorem canonStepSeq_counts (S : Finset Step) :
    stepFilterTuple (canonStepSeq S) = sTriplet S := by
  have hcard : ∀ s : Step, (Finset.univ.filter fun i : Fin S.card ↦ canonStepSeq S i = s).card =
        if s ∈ S then 1 else 0 := by
    intro s; by_cases hs : s ∈ S
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), Finset.card_eq_one]
      have hmem : s ∈ Finset.univ.image (canonStepSeq S) := by rw [canonStepSeq_range]; exact hs
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      refine ⟨i, by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]; exact ⟨fun hj ↦ canonStepSeq_injective S (hj.trans hi.symm),
        fun hj ↦ hj ▸ hi⟩⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro i _ hi; exact hs (hi ▸ canonStepSeq_mem S i)
  simp only [stepFilterTuple, sTriplet, hcard]
private theorem etaStarPMF_complete_apply (S : Finset Step) (hS : 2 ≤ S.card) (z : ℕ × ℕ × ℕ) :
    etaStarPMF (completeXi S hS) (completeEta S hS) z = if z = (0, 0, 0) then completeAlpha S
      else if z = sTriplet S then completeBeta S else 0 := by
  classical
  rcases z with ⟨a, b, c⟩; rw [etaStarPMF_apply]
  have hne0 : (0 : ℕ) ≠ S.card := by omega
  rw [tsum_eq_sum (s := ({0, S.card} : Finset ℕ)) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [completeXi_apply, hk.1, hk.2], Finset.sum_pair hne0]
  have h0 : completeEta S hS 0 = PMF.pure (fun _ ↦ stepZero) := by simp [completeEta, hne0]
  have h0_eq : (∑' w : Fin 0 → Step,
        if stepFilterTuple w = (a, b, c) then PMF.pure (fun _ : Fin 0 ↦ stepZero) w else 0) =
      if (0, 0, 0) = (a, b, c) then 1 else 0 := by
    rw [tsum_count_pure]; simp [Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x]
  rw [h0, completeEta_apply_card, h0_eq, tsum_count_pure, canonStepSeq_counts]
  simp only [completeXi_apply, ↓reduceIte, hne0.symm, mul_ite, mul_one, mul_zero]
  have hne : sTriplet S ≠ (0, 0, 0) := sTriplet_ne_zero (by omega)
  by_cases h1 : (0, 0, 0) = (a, b, c)
  · rw [← h1]; simp [hne]
  · by_cases h2 : sTriplet S = (a, b, c)
    · rw [← h2]; simp [hne, hne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]
private theorem pmfConvPower_twoPoint_apply {α β : ℝ≥0∞} (p : PMF (ℕ × ℕ × ℕ))
    {v : ℕ × ℕ × ℕ} (hv : v ≠ (0, 0, 0))
    (hp : ∀ u, p u = if u = (0, 0, 0) then α else if u = v then β else 0)
    (n : ℕ) (z : ℕ × ℕ × ℕ) : pmfConvPower p n z = ∑ k ∈ Finset.range (n + 1),
      if z = k • v then α ^ (n - k) * β ^ k * (n.choose k : ℝ≥0∞) else 0 := by
  induction n generalizing z with
  | zero => rw [pmfConvPower_zero, PMF.pure_apply, Finset.sum_range_one, zero_smul]; simp
  | succ n ih =>
    rw [pmfConvPower_succ, PMF.bind_apply]
    have hinner : ∀ u, (p.map fun x ↦ u + x) z =
        (if z = u then α else 0) + (if z = u + v then β else 0) := fun u ↦ by
      rw [PMF.map_apply, tsum_eq_sum (s := ({(0, 0, 0), v} : Finset _)) fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [hp x, hx.1, hx.2], Finset.sum_pair hv.symm, hp (0, 0, 0), hp v]
      simp [hv, show u + (0, 0, 0) = u from by ext <;> simp]
    simp only [hinner, mul_add]
    rw [CompleteLattice.summable.tsum_add CompleteLattice.summable]
    have h1 : (∑' u, pmfConvPower p n u * (if z = u then α else 0)) = pmfConvPower p n z * α := by
      rw [tsum_eq_single z (fun u hu ↦ by simp [hu.symm]),
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    have h2 : (∑' u, pmfConvPower p n u * (if z = u + v then β else 0)) =
        ∑ k ∈ Finset.range (n + 1),
          if z = (k + 1) • v then α ^ (n - k) * β ^ (k + 1) * (n.choose k : ℝ≥0∞) else 0 := by
      rw [tsum_mul_ite_add_eq]
      by_cases hge : v.1 ≤ z.1 ∧ v.2.1 ≤ z.2.1 ∧ v.2.2 ≤ z.2.2
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hge hn)]
        let z' : ℕ × ℕ × ℕ := (z.1 - v.1, z.2.1 - v.2.1, z.2.2 - v.2.2)
        have hz' : z = z' + v := by
          rcases hge with ⟨h1', h2', h3'⟩; ext <;> simp only [z', Prod.fst_add, Prod.snd_add] <;>
            omega
        rw [show (z.1 - v.1, z.2.1 - v.2.1, z.2.2 - v.2.2) = z' from rfl, ih z', Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hiff : z' = k • v ↔ z = (k + 1) • v := by
          rw [hz', add_smul, one_smul]; exact ⟨fun h ↦ by rw [h], fun h ↦ prod3_add_right_inj h⟩
        by_cases hk : z' = k • v
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hk hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mp hk) hn), pow_succ]; ring
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hk),
            ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mpr hp) hk), zero_mul]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hge)]; symm
        refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ⟨by
            have := congrArg (·.1) heq; simp only [Prod.smul_fst, smul_eq_mul] at this; nlinarith,
          by have := congrArg (·.2.1) heq
             simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul] at this; nlinarith,
          by have := congrArg (·.2.2) heq; simp only [Prod.smul_snd, smul_eq_mul] at this
             nlinarith⟩ hge
    rw [h1, h2, ih z, Finset.sum_mul, Finset.sum_range_succ' (fun k ↦ (if z = k • v then
        α ^ (n - k) * β ^ k * (n.choose k : ℝ≥0∞) else 0) * α) n,
      Finset.sum_range_succ (fun k ↦ if z = (k + 1) • v then
        α ^ (n - k) * β ^ (k + 1) * (n.choose k : ℝ≥0∞) else 0) n]
    conv_rhs => rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    have hsplit : ∀ k ∈ Finset.range n, (if z = (k + 1) • v then α ^ (n + 1 - (k + 1)) *
          β ^ (k + 1) * ((n + 1).choose (k + 1) : ℝ≥0∞) else 0) =
        (if z = (k + 1) • v then α ^ (n - (k + 1)) * β ^ (k + 1) *
            (n.choose (k + 1) : ℝ≥0∞) * α else 0) +
          (if z = (k + 1) • v then α ^ (n - k) * β ^ (k + 1) * (n.choose k : ℝ≥0∞) else 0) :=
      fun k hk ↦ by
        rw [Finset.mem_range] at hk; by_cases hz : z = (k + 1) • v
        · simp only [hz, ↓reduceIte, Nat.choose_succ_succ', Nat.cast_add, mul_add]
          have he2 : n - (k + 1) + 1 = n - k := by omega
          rw [show n + 1 - (k + 1) = n - k by omega,
            show α ^ (n - (k + 1)) * β ^ (k + 1) * (n.choose (k + 1) : ℝ≥0∞) * α =
              α ^ (n - k) * β ^ (k + 1) * (n.choose (k + 1) : ℝ≥0∞) by
              rw [← he2, pow_succ']; ring]; ring
        · simp only [hz, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hmul_c : ∀ k ∈ Finset.range n, (if z = (k + 1) • v then α ^ (n - (k + 1)) * β ^ (k + 1) *
            (n.choose (k + 1) : ℝ≥0∞) else 0) * α =
          if z = (k + 1) • v then α ^ (n - (k + 1)) * β ^ (k + 1) *
            (n.choose (k + 1) : ℝ≥0∞) * α else 0 := fun k _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hmul_c]; simp only [Nat.choose_self, Nat.cast_one, tsub_self,
      pow_zero, mul_one, Nat.choose_zero_right, tsub_zero, zero_smul]
    rw [show (if z = 0 then α ^ n else 0) * α = if z = 0 then α ^ (n + 1) else 0 by
      split_ifs <;> simp [pow_succ]]; ring
private theorem smul_sTriplet_inj {S : Finset Step} (hS : 1 ≤ S.card) {a b : ℕ}
    (h : a • sTriplet S = b • sTriplet S) : a = b := by
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hS; rcases step_cases s with rfl | rfl | rfl
  · simpa [sTriplet, hs] using congrArg (·.1) h
  · simpa [sTriplet, hs] using congrArg (·.2.1) h
  · simpa [sTriplet, hs] using congrArg (·.2.2) h
/-- Exact formula for `pmfConvPower (etaStarPMF (completeXi S hS) (completeEta S hS)) n`
(Section 5, proof of Model 3 in `arXiv:2611.12525v1`). -/
theorem pmfConvPower_etaStar_complete (S : Finset Step) (hS : 2 ≤ S.card) (n : ℕ)
    (yNeg yZero yPos : ℕ) :
    pmfConvPower (etaStarPMF (completeXi S hS) (completeEta S hS)) n (yNeg, yZero, yPos) =
      if (0 < yNeg → stepNegOne ∈ S) ∧ (0 < yZero → stepZero ∈ S) ∧ (0 < yPos → stepPosOne ∈ S) ∧
          (∀ s ∈ S, stepCount s (yNeg, yZero, yPos) =
            stepCount (canonStepSeq S ⟨0, by omega⟩) (yNeg, yZero, yPos)) then
        let y := stepCount (canonStepSeq S ⟨0, by omega⟩) (yNeg, yZero, yPos)
        completeAlpha S ^ (n - y) * completeBeta S ^ y * (n.choose y : ℝ≥0∞) else 0 := by
  rw [pmfConvPower_twoPoint_apply _ (sTriplet_ne_zero (by omega))
    (etaStarPMF_complete_apply S hS)]
  let y := stepCount (canonStepSeq S ⟨0, by omega⟩) (yNeg, yZero, yPos)
  by_cases h : (0 < yNeg → stepNegOne ∈ S) ∧ (0 < yZero → stepZero ∈ S) ∧
      (0 < yPos → stepPosOne ∈ S) ∧ ∀ s ∈ S, stepCount s (yNeg, yZero, yPos) = y
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]; have hy := h.2.2.2
    have hsmul : (yNeg, yZero, yPos) = y • sTriplet S := by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, sTriplet, smul_eq_mul]
      · by_cases h1 : stepNegOne ∈ S <;> [simpa [h1] using hy stepNegOne h1;
          simp [h1, (by by_contra hne; exact h1 (h.1 (Nat.pos_of_ne_zero hne)) : yNeg = 0)]]
      · by_cases h1 : stepZero ∈ S <;> [simpa [h1] using hy stepZero h1;
          simp [h1, (by by_contra hne; exact h1 (h.2.1 (Nat.pos_of_ne_zero hne)) : yZero = 0)]]
      · by_cases h1 : stepPosOne ∈ S <;> [simpa [h1] using hy stepPosOne h1;
          simp [h1, (by by_contra hne; exact h1 (h.2.2.1 (Nat.pos_of_ne_zero hne)) : yPos = 0)]]
    by_cases hyn : y ≤ n
    · rw [Finset.sum_eq_single y (fun k _ hky ↦ ite_eq_right_iff.mpr fun heq ↦
          absurd (smul_sTriplet_inj (by omega) (hsmul.symm.trans heq)).symm hky)
          (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hsmul hn)]
    · dsimp only; rw [show (n.choose y : ℝ≥0∞) = 0 by
          simp [Nat.choose_eq_zero_of_lt (by omega : n < y)], mul_zero]
      exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun heq ↦ by
        rw [Finset.mem_range] at hk
        have := smul_sTriplet_inj (by omega) (hsmul.symm.trans heq); omega
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by
      refine ⟨fun hp ↦ ?_, fun hp ↦ ?_, fun hp ↦ ?_, fun s hs ↦ ?_⟩
      · have h1 := congrArg (·.1) heq; by_contra hn; simp [sTriplet, hn] at h1; omega
      · have h1 := congrArg (·.2.1) heq; by_contra hn; simp [sTriplet, hn] at h1; omega
      · have h1 := congrArg (·.2.2) heq; by_contra hn; simp [sTriplet, hn] at h1; omega
      · have hstep : ∀ t ∈ S, stepCount t (yNeg, yZero, yPos) = k := fun t ht ↦ by
          rcases step_cases t with rfl | rfl | rfl
          · simpa [sTriplet, ht] using congrArg (·.1) heq
          · simpa [sTriplet, ht] using congrArg (·.2.1) heq
          · simpa [sTriplet, ht] using congrArg (·.2.2) heq
        change stepCount s (yNeg, yZero, yPos) =
          stepCount (canonStepSeq S ⟨0, by omega⟩) (yNeg, yZero, yPos)
        rw [hstep s hs, hstep _ (canonStepSeq_mem S ⟨0, by omega⟩)]) h
theorem pmfConvPower_etaStar_complete_of_eq {S : Finset Step} (hS : 2 ≤ S.card) {n yNeg yZero yPos
    y : ℕ} (h1 : 0 < yNeg → stepNegOne ∈ S) (h2 : 0 < yZero → stepZero ∈ S)
    (h3 : 0 < yPos → stepPosOne ∈ S) (hy : ∀ s ∈ S, stepCount s (yNeg, yZero, yPos) = y) :
    pmfConvPower (etaStarPMF (completeXi S hS) (completeEta S hS)) n (yNeg, yZero, yPos) =
      completeAlpha S ^ (n - y) * completeBeta S ^ y * (n.choose y : ℝ≥0∞) := by
  rw [pmfConvPower_etaStar_complete]
  have hy0 := hy (canonStepSeq S ⟨0, by omega⟩) (canonStepSeq_mem S ⟨0, by omega⟩)
  have hcond : (0 < yNeg → stepNegOne ∈ S) ∧ (0 < yZero → stepZero ∈ S) ∧
      (0 < yPos → stepPosOne ∈ S) ∧ ∀ s ∈ S, stepCount s (yNeg, yZero, yPos) =
        stepCount (canonStepSeq S ⟨0, by omega⟩) (yNeg, yZero, yPos) :=
    ⟨h1, h2, h3, fun s hs ↦ (hy s hs).trans hy0.symm⟩
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn)]; dsimp only; rw [hy0]
private def internalNodeCount : OrderedTree ℤ → ℕ
  | .node _ cs => if cs = [] then 0 else 1 + (cs.map internalNodeCount).sum
private theorem treeWeight_complete_aux (S : Finset Step) (hS : 2 ≤ S.card) (u : OrderedTree ℤ) :
    (IsCanonComplete S u → numVertices u = S.card * internalNodeCount u + 1 ∧
      internalNodeCount u ≤ numVertices u ∧ treeWeight (completeXi S hS) (completeEta S hS) u =
        completeBeta S ^ internalNodeCount u *
          completeAlpha S ^ (numVertices u - internalNodeCount u)) ∧
    (¬IsCanonComplete S u → treeWeight (completeXi S hS) (completeEta S hS) u = 0) := by
  induction u using OrderedTree.ind with
  | node l cs ih =>
    constructor
    · intro hu; rw [isCanonComplete_node_iff] at hu
      rcases hu with ⟨rfl | ⟨hlen, hstep⟩, hcs⟩
      · have hne0 : ([] : List (OrderedTree ℤ)).length ≠ S.card := by simp; omega
        refine ⟨by simp [numVertices_node, internalNodeCount],
          by simp [internalNodeCount, numVertices_node], ?_⟩
        rw [treeWeight_node _ _ _ _ (fun i ↦ absurd i.2 (by simp)), completeEta,
          dite_eq_right_iff.mpr (fun h ↦ absurd h hne0), PMF.pure_apply]
        have heq : (fun i : Fin ([] : List (OrderedTree ℤ)).length ↦
              (⟨([] : List (OrderedTree ℤ))[i].label - l, absurd i.2 (by simp)⟩ : Step)) =
            (fun _ ↦ stepZero) := funext fun i ↦ absurd i.2 (by simp)
        split_ifs with h'
        · simp [completeXi_apply, numVertices_node, internalNodeCount]
        · exfalso; exact h' heq
      · have hne : cs ≠ [] := fun he ↦ by simp [he] at hlen; omega
        have hnv := numVertices_node l cs
        have hic : internalNodeCount (.node l cs) = 1 + (cs.map internalNodeCount).sum := by
          simp [internalNodeCount, hne]
        have ih' := fun c hc ↦ (ih c hc).1 (hcs c hc)
        have hsum_nv : (cs.map numVertices).sum =
            S.card * (cs.map internalNodeCount).sum + cs.length := by
          rw [sum_map_eq_of_forall cs numVertices (fun c ↦ S.card * internalNodeCount c + 1)
            (fun c hc ↦ (ih' c hc).1)]; clear hstep hcs hne hlen hnv hic ih ih'
          induction cs with | nil => simp | cons c cs ihc => simp [ihc]; ring
        have hle_sum : (cs.map internalNodeCount).sum ≤ S.card * (cs.map internalNodeCount).sum :=
          Nat.le_mul_of_pos_left _ (by omega)
        refine ⟨by rw [hnv, hic, hsum_nv, hlen]; ring, by rw [hnv, hic, hsum_nv]; omega, ?_⟩
        have hinc : ∀ i : Fin cs.length,
            cs[i].label - l = -1 ∨ cs[i].label - l = 0 ∨ cs[i].label - l = 1 := fun i ↦
          hstep i ▸ (canonStepSeq S ⟨i.1, hlen ▸ i.2⟩).2
        rw [treeWeight_node _ _ _ _ hinc]
        have hxi : completeXi S hS cs.length = completeBeta S := by
          rw [completeXi_apply, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hlen hn)]
        have heta : completeEta S hS cs.length (fun i ↦ ⟨cs[i].label - l, hinc i⟩) = 1 := by
          rw [completeEta]; simp only [hlen, ↓reduceDIte, PMF.pure_apply]; split_ifs with heq
          · rfl
          · exfalso; exact heq (funext fun i ↦ Subtype.ext (by simpa [Fin.cast] using hstep i))
        have hprod : (∏ i : Fin cs.length,
              treeWeight (completeXi S hS) (completeEta S hS) cs[i]) =
            completeBeta S ^ (∑ i : Fin cs.length, internalNodeCount cs[i]) *
              completeAlpha S ^ (∑ i : Fin cs.length,
                (numVertices cs[i] - internalNodeCount cs[i])) := by
          rw [Finset.prod_congr rfl (fun (i : Fin cs.length) _ ↦
              (ih' cs[i] (List.getElem_mem _)).2.2),
            Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
        have hs1 := sum_fin_list cs internalNodeCount
        have hs2 : (∑ i : Fin cs.length, (numVertices cs[i] - internalNodeCount cs[i])) =
            (cs.map numVertices).sum - (cs.map internalNodeCount).sum := by
          have hadd : (∑ i : Fin cs.length, (numVertices cs[i] - internalNodeCount cs[i])) +
              (∑ i : Fin cs.length, internalNodeCount cs[i]) =
              ∑ i : Fin cs.length, numVertices cs[i] := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦
              tsub_add_cancel_of_le (ih' cs[i] (List.getElem_mem _)).2.1
          rw [hs1, sum_fin_list cs numVertices] at hadd; omega
        rw [hxi, heta, mul_one, hprod, hs1, hs2, hic, hnv,
          show 1 + (cs.map numVertices).sum - (1 + (cs.map internalNodeCount).sum) =
            (cs.map numVertices).sum - (cs.map internalNodeCount).sum by omega,
          show 1 + (cs.map internalNodeCount).sum = (cs.map internalNodeCount).sum + 1 by omega,
          pow_succ']; ring
    · intro hnot
      by_cases hwi : IsWellIncrement (.node l cs)
      · have hinc : ∀ i : Fin cs.length,
            cs[i].label - l = -1 ∨ cs[i].label - l = 0 ∨ cs[i].label - l = 1 := fun i ↦
          ((isWellIncrement_node_iff l cs).mp hwi cs[i] (List.getElem_mem _)).1
        rw [treeWeight_node _ _ _ _ hinc]
        by_cases hcs : ∀ c ∈ cs, IsCanonComplete S c
        · have hroot : ¬(cs = [] ∨ ∃ h : cs.length = S.card,
              ∀ i : Fin cs.length, cs[i].label - l = (canonStepSeq S ⟨i.1, h ▸ i.2⟩ : ℤ)) :=
            fun hbad ↦ hnot ((isCanonComplete_node_iff S l cs).mpr ⟨hbad, hcs⟩)
          push Not at hroot
          have hne0 : cs.length ≠ 0 := fun h0 ↦ hroot.1 (List.eq_nil_of_length_eq_zero h0)
          by_cases hlen : cs.length = S.card
          · have heta0 : completeEta S hS cs.length (fun i ↦ ⟨cs[i].label - l, hinc i⟩) = 0 := by
              rw [completeEta]; simp only [hlen, ↓reduceDIte, PMF.pure_apply]; split_ifs with heq
              · exfalso; obtain ⟨i, hi⟩ := hroot.2 hlen; apply hi
                have hv := congrArg (fun f : Fin cs.length → Step ↦ (f i : ℤ)) heq
                simpa [Fin.cast] using hv
              · rfl
            rw [heta0, mul_zero, zero_mul]
          · simp [completeXi_apply, hne0, hlen]
        · push Not at hcs; rcases hcs with ⟨c, hc, hnotc⟩
          obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hc; rw [← hci] at hnotc
          rw [Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩)
            ((ih _ (List.getElem_mem _)).2 hnotc), mul_zero]
      · exact treeWeight_eq_zero_of_not_isWellIncrement _ _ hwi
theorem dvd_edgeSum_of_isCanonComplete {S : Finset Step} (hS : 2 ≤ S.card) {x : ℤ → ℤ → ℕ}
    {t : WellLabelledTree 0} (ht : IsCanonComplete S t.1) (hprof : HasEdgeProfile x t.1) :
    S.card ∣ ∑' p : ℤ × ℤ, x p.1 p.2 := by
  have haux := (treeWeight_complete_aux S hS t.1).1 ht
  rw [numVertices_eq_of_hasEdgeProfile hprof] at haux; exact ⟨internalNodeCount t.1, by omega⟩
/-- **Model 3 tree weight formula**: under `(completeXi S hS, completeEta S hS)`, `bgwLaw`
evaluates on `t` with profile `x` (`N := ∑' p, x p.1 p.2`) to
`β^{N/|S|} α^{N + 1 - N/|S|}` if `IsCanonComplete S t.1` and `0` otherwise. -/
theorem bgwLaw_complete_eq (S : Finset Step) (hS : 2 ≤ S.card) (x : ℤ → ℤ → ℕ)
    (t : WellLabelledTree 0) (ht : HasEdgeProfile x t.1) [Decidable (IsCanonComplete S t.1)] :
    bgwLaw (completeXi S hS) (completeEta S hS)
        (completeXi_one_lt_one S hS) (completeXi_mean_eq_one S hS).le 0 t =
      if IsCanonComplete S t.1 then completeBeta S ^ ((∑' p : ℤ × ℤ, x p.1 p.2) / S.card) *
          completeAlpha S ^ ((∑' p : ℤ × ℤ, x p.1 p.2) + 1 - (∑' p : ℤ × ℤ, x p.1 p.2) / S.card)
      else 0 := by
  rw [bgwLaw_apply]; have haux := treeWeight_complete_aux S hS t.1
  by_cases hcomp : IsCanonComplete S t.1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcomp hn)]
    have h1 := haux.1 hcomp; rw [numVertices_eq_of_hasEdgeProfile ht] at h1
    have hic : internalNodeCount t.1 = (∑' p : ℤ × ℤ, x p.1 p.2) / S.card := by
      have hsub : (∑' p : ℤ × ℤ, x p.1 p.2) = S.card * internalNodeCount t.1 := by omega
      rw [hsub, Nat.mul_div_right _ (by omega)]
    rw [h1.2.2, hic]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hcomp)]; exact haux.2 hcomp
/-! ### 3. Model 4: Canonically S-embedded incomplete trees -/
private theorem binom_sum_eq_one (n : ℕ) {a b : ℝ≥0∞} (hab : a + b = 1) :
    ∑ k ∈ Finset.range (n + 1), a ^ (n - k) * b ^ k * (n.choose k : ℝ≥0∞) = 1 := by
  conv_rhs => rw [← one_pow n, ← hab, add_comm a b, add_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
private theorem binom_mean_eq (n : ℕ) (hn : 1 ≤ n) {a b : ℝ≥0∞} (hab : a + b = 1) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ≥0∞) * (a ^ (n - k) * b ^ k * (n.choose k : ℝ≥0∞)) =
      (n : ℝ≥0∞) * b := by
  rw [Finset.sum_range_succ' _ n]; simp only [Nat.cast_zero, zero_mul, add_zero]
  have hterm : ∀ k ∈ Finset.range n,
      ((k + 1 : ℕ) : ℝ≥0∞) * (a ^ (n - (k + 1)) * b ^ (k + 1) * (n.choose (k + 1) : ℝ≥0∞)) =
        ((n : ℝ≥0∞) * b) * (a ^ ((n - 1) - k) * b ^ k * ((n - 1).choose k : ℝ≥0∞)) := by
    intro k hk; rw [Finset.mem_range] at hk
    have hch : ((k + 1 : ℕ) : ℝ≥0∞) * (n.choose (k + 1) : ℝ≥0∞) =
        (n : ℝ≥0∞) * ((n - 1).choose k : ℝ≥0∞) := by exact_mod_cast (by
        have := (Nat.add_one_mul_choose_eq (n - 1) k).symm
        rw [Nat.sub_add_cancel hn] at this; linarith :
        (k + 1) * n.choose (k + 1) = n * (n - 1).choose k)
    rw [show n - (k + 1) = (n - 1) - k by omega, pow_succ',
      show ((k + 1 : ℕ) : ℝ≥0∞) * (a ^ ((n - 1) - k) * (b * b ^ k) * (n.choose (k + 1) : ℝ≥0∞)) =
        (((k + 1 : ℕ) : ℝ≥0∞) * (n.choose (k + 1) : ℝ≥0∞)) *
          (b * (a ^ ((n - 1) - k) * b ^ k)) by ring, hch]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.sub_add_cancel hn,
    Nat.add_sub_cancel, binom_sum_eq_one (n - 1) hab, mul_one]
/-- Offspring distribution $\xi \sim \mathrm{Binomial}(|\mathcal{S}|, \beta)$ for Model 4. -/
noncomputable def incompleteXi (S : Finset Step) (hS : 2 ≤ S.card) : PMF ℕ :=
  ⟨fun k ↦ if k ≤ S.card then
      completeAlpha S ^ (S.card - k) * completeBeta S ^ k * (S.card.choose k : ℝ≥0∞) else 0, by
    have hsum : (∑ k ∈ Finset.range (S.card + 1), if k ≤ S.card then
          completeAlpha S ^ (S.card - k) * completeBeta S ^ k * (S.card.choose k : ℝ≥0∞)
        else 0) = 1 := by
      rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ by
          rw [Finset.mem_range] at hk; omega]
      exact binom_sum_eq_one S.card (completeAlpha_add_completeBeta (by omega))
    rw [← hsum]; refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)⟩
@[simp] theorem incompleteXi_apply (S : Finset Step) (hS : 2 ≤ S.card) (k : ℕ) :
    incompleteXi S hS k = if k ≤ S.card then
        completeAlpha S ^ (S.card - k) * completeBeta S ^ k * (S.card.choose k : ℝ≥0∞)
      else 0 := by rw [incompleteXi]; rfl
theorem incompleteXi_one_lt_one (S : Finset Step) (hS : 2 ≤ S.card) :
    incompleteXi S hS 1 < 1 := by
  have h1 : 1 ≤ S.card := by omega
  simp only [incompleteXi_apply, h1, ↓reduceIte, pow_one, Nat.choose_one_right, completeBeta]
  rw [mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
    (ENNReal.natCast_ne_top _), mul_one]
  exact (pow_le_pow_right_of_le_one' (completeAlpha_lt_one h1).le
    (by omega : 1 ≤ S.card - 1)).trans_lt (by simpa using completeAlpha_lt_one h1)
theorem incompleteXi_mean_eq_one (S : Finset Step) (hS : 2 ≤ S.card) :
    ∑' k : ℕ, (k : ℝ≥0∞) * incompleteXi S hS k = 1 := by
  have hzero : ∀ k ∉ Finset.range (S.card + 1), (k : ℝ≥0∞) * incompleteXi S hS k = 0 :=
    fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [incompleteXi_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]
  rw [tsum_eq_sum hzero]
  have hcongr : ∑ k ∈ Finset.range (S.card + 1), (k : ℝ≥0∞) * incompleteXi S hS k =
      ∑ k ∈ Finset.range (S.card + 1), (k : ℝ≥0∞) *
        (completeAlpha S ^ (S.card - k) * completeBeta S ^ k * (S.card.choose k : ℝ≥0∞)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp [incompleteXi_apply, (by omega : k ≤ S.card)]
  rw [hcongr, binom_mean_eq S.card (by omega) (completeAlpha_add_completeBeta (by omega)),
    completeBeta]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)
private def strictIncTuples (S : Finset Step) (j : ℕ) : Finset (Fin j → Step) :=
  Finset.univ.filter fun w : Fin j → Step ↦ (∀ i, w i ∈ S) ∧ StrictMono fun i ↦ (w i : ℤ)
private theorem strictIncTuples_unique_image {j : ℕ} {w₁ w₂ : Fin j → Step}
    (hw₁ : StrictMono fun i ↦ (w₁ i : ℤ)) (hw₂ : StrictMono fun i ↦ (w₂ i : ℤ))
    (him : Finset.univ.image w₁ = Finset.univ.image w₂) : w₁ = w₂ := by
  let _ : LinearOrder Step := stepLinearOrder; let T : Finset Step := Finset.univ.image w₁
  have hinj : Function.Injective w₁ := fun a b h ↦ hw₁.injective (congrArg Subtype.val h)
  have hT : T.card = j := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hw1 : w₁ = T.orderEmbOfFin hT := Finset.orderEmbOfFin_unique hT
    (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) (fun _ _ h ↦ hw₁ h)
  have hw2 : w₂ = T.orderEmbOfFin hT := Finset.orderEmbOfFin_unique hT
    (fun i ↦ by rw [show T = Finset.univ.image w₂ from him]
                exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) (fun _ _ h ↦ hw₂ h)
  exact hw1.trans hw2.symm
private theorem card_strictIncTuples (S : Finset Step) (j : ℕ) :
    (strictIncTuples S j).card = S.card.choose j := by
  let _ : LinearOrder Step := stepLinearOrder; rw [← Finset.card_powersetCard j S]
  refine Finset.card_bij (fun w _ ↦ Finset.univ.image w) ?_ ?_ ?_
  · intro w hw; simp only [strictIncTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Finset.mem_powersetCard]
    exact ⟨fun _ hs ↦ by rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩; exact hw.1 i, by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ hw.2.injective (congrArg Subtype.val h)),
        Finset.card_fin]⟩
  · intro w₁ hw₁ w₂ hw₂ him
    simp only [strictIncTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    exact strictIncTuples_unique_image hw₁.2 hw₂.2 him
  · intro T hT; rw [Finset.mem_powersetCard] at hT
    refine ⟨T.orderEmbOfFin hT.2, by
      simp only [strictIncTuples, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun i ↦ hT.1 (T.orderEmbOfFin_mem hT.2 i),
        fun _ _ hab ↦ (T.orderEmbOfFin hT.2).strictMono hab⟩, ?_⟩
    convert T.image_orderEmbOfFin_univ hT.2
/-- Displacement law $\eta^{(j)}$ for Model 4: uniform distribution on strictly increasing
`j`-tuples in `S` for `j ≤ S.card`. -/
noncomputable def incompleteEta (S : Finset Step) (_hS : 2 ≤ S.card) (j : ℕ) :
    PMF (Fin j → Step) := if hj : j ≤ S.card then
    PMF.ofFinset (fun w ↦ if w ∈ strictIncTuples S j then
        ((strictIncTuples S j).card : ℝ≥0∞)⁻¹ else 0) (strictIncTuples S j) (by
        have hpos : 0 < (strictIncTuples S j).card := by
          rw [card_strictIncTuples]; exact Nat.choose_pos hj
        have hcongr : ∑ w ∈ strictIncTuples S j, (if w ∈ strictIncTuples S j then
              ((strictIncTuples S j).card : ℝ≥0∞)⁻¹ else 0) =
            ∑ _w ∈ strictIncTuples S j, ((strictIncTuples S j).card : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _))
      (fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hw)
  else PMF.pure (fun _ ↦ stepZero)
theorem incompleteEta_apply {S : Finset Step} (hS : 2 ≤ S.card) {j : ℕ} (hj : j ≤ S.card)
    (w : Fin j → Step) :
    incompleteEta S hS j w = if (∀ i, w i ∈ S) ∧ StrictMono fun i ↦ (w i : ℤ) then
        (S.card.choose j : ℝ≥0∞)⁻¹ else 0 := by
  simp only [incompleteEta, hj, ↓reduceDIte, PMF.ofFinset_apply]; rw [card_strictIncTuples]
  simp only [strictIncTuples, Finset.mem_filter, Finset.mem_univ, true_and]
private theorem strictMono_stepFilter_card {j : ℕ} {w : Fin j → Step}
    (hw : StrictMono fun i ↦ (w i : ℤ)) (s : Step) :
    (Finset.univ.filter fun i : Fin j ↦ w i = s).card =
      if s ∈ Finset.univ.image w then 1 else 0 := by
  have hinj : Function.Injective w := fun a b h ↦ hw.injective (congrArg Subtype.val h)
  by_cases hs : s ∈ Finset.univ.image w
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs hn), Finset.card_eq_one]
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩; exact ⟨i, by ext k; simp [hinj.eq_iff]⟩
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hs), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro i _ hi; exact hs (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
private theorem stepFilter_card_sum {k : ℕ} (w : Fin k → Step) :
    (Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card +
      (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card +
      (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card = k := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ i : Fin k, (if w i = stepNegOne then 1 else 0) +
      (if w i = stepZero then 1 else 0) + (if w i = stepPosOne then 1 else 0) = 1 := fun i ↦ by
    rcases step_cases (w i) with h | h | h <;>
      simp [h, stepNegOne_ne_stepZero, stepNegOne_ne_stepPosOne, stepZero_ne_stepPosOne,
        stepNegOne_ne_stepZero.symm, stepNegOne_ne_stepPosOne.symm, stepZero_ne_stepPosOne.symm]
  simp [h1]
private theorem etaStarPMF_incomplete_apply (S : Finset Step) (hS : 2 ≤ S.card) (a b c : ℕ) :
    etaStarPMF (incompleteXi S hS) (incompleteEta S hS) (a, b, c) = if (a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1) ∧
          (0 < a → stepNegOne ∈ S) ∧ (0 < b → stepZero ∈ S) ∧ (0 < c → stepPosOne ∈ S) then
        completeAlpha S ^ (S.card - (a + b + c)) * completeBeta S ^ (a + b + c) else 0 := by
  classical
  rw [etaStarPMF_apply]
  have hother : ∀ k ≠ a + b + c, incompleteXi S hS k * ∑' w : Fin k → Step,
        (if stepFilterTuple w = (a, b, c) then incompleteEta S hS k w else 0) = 0 := fun k hk ↦ by
      have hs : (∑' w : Fin k → Step,
          if stepFilterTuple w = (a, b, c) then incompleteEta S hS k w else 0) = 0 :=
        tsum_eq_sum (s := (∅ : Finset (Fin k → Step))) fun w _ ↦ ite_eq_right_iff.mpr fun heq ↦ by
            exfalso; apply hk
            have h1 := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.1) heq
            have h2 := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.1) heq
            have h3 := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) heq
            have hsum := stepFilter_card_sum w; dsimp only [stepFilterTuple] at h1 h2 h3; omega
      rw [hs, mul_zero]
  rw [tsum_eq_single (a + b + c) hother]; let j := a + b + c
  by_cases hcond : (a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1) ∧
      (0 < a → stepNegOne ∈ S) ∧ (0 < b → stepZero ∈ S) ∧ (0 < c → stepPosOne ∈ S)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn)]
    have hj_le : j ≤ S.card := by
      have hcardS := card_step_filter S
      have hle : ∀ (x : ℕ) (s : Step), x ≤ 1 → (0 < x → s ∈ S) →
          x ≤ if s ∈ S then 1 else 0 := fun x s hx1 hxs ↦ by
        by_cases hx0 : x = 0 <;> [simp [hx0]; simp [hxs (Nat.pos_of_ne_zero hx0), hx1]]
      have := hle a stepNegOne hcond.1.1 hcond.2.1; have := hle b stepZero hcond.1.2.1 hcond.2.2.1
      have := hle c stepPosOne hcond.1.2.2 hcond.2.2.2; omega
    let T : Finset Step := S.filter fun s ↦ stepCount s (a, b, c) = 1
    have hT_cnt : (if stepNegOne ∈ T then 1 else 0) = a ∧ (if stepZero ∈ T then 1 else 0) = b ∧
        (if stepPosOne ∈ T then 1 else 0) = c := ⟨
      by by_cases h0 : a = 0 <;>
        [simp [T, h0]; simp [T, (by omega : a = 1), hcond.2.1 (by omega)]],
      by by_cases h0 : b = 0 <;>
        [simp [T, h0]; simp [T, (by omega : b = 1), hcond.2.2.1 (by omega)]],
      by by_cases h0 : c = 0 <;>
        [simp [T, h0]; simp [T, (by omega : c = 1), hcond.2.2.2 (by omega)]]⟩
    have hT_card : T.card = j := by rw [card_step_filter T, hT_cnt.1, hT_cnt.2.1, hT_cnt.2.2]
    let _ : LinearOrder Step := stepLinearOrder; let w₀ : Fin j → Step := T.orderEmbOfFin hT_card
    have hw₀_mem : ∀ i, w₀ i ∈ S := fun i ↦ (Finset.filter_subset _ _) (T.orderEmbOfFin_mem _ i)
    have hw₀_mono : StrictMono fun i ↦ (w₀ i : ℤ) :=
      fun _ _ hxy ↦ (T.orderEmbOfFin hT_card).strictMono hxy
    have hw₀_im : Finset.univ.image w₀ = T := by convert T.image_orderEmbOfFin_univ hT_card
    have hw₀_counts : stepFilterTuple w₀ = (a, b, c) := by
      simp only [stepFilterTuple, strictMono_stepFilter_card hw₀_mono, hw₀_im,
        hT_cnt.1, hT_cnt.2.1, hT_cnt.2.2]
    have huniq : ∀ w ≠ w₀, (if stepFilterTuple w = (a, b, c) then
          incompleteEta S hS j w else 0) = 0 := fun w hne ↦ by
      split_ifs with hcnt
      · rw [incompleteEta_apply hS hj_le]; split_ifs with hw_ok
        · exfalso; apply hne
          refine strictIncTuples_unique_image hw_ok.2 hw₀_mono (hw₀_im.symm ▸ ?_)
          ext s; have hs := strictMono_stepFilter_card hw_ok.2 s
          have him : (Finset.univ.filter fun i : Fin j ↦ w i = s).card =
              stepCount s (a, b, c) := by
            rcases step_cases s with rfl | rfl | rfl
            · simpa using congrArg (·.1) hcnt
            · simpa using congrArg (·.2.1) hcnt
            · simpa using congrArg (·.2.2) hcnt
          rw [him] at hs; simp only [T, Finset.mem_filter]; constructor
          · intro hm; rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
            exact ⟨hw_ok.1 i, by by_contra hn; simp [hm] at hs; omega⟩
          · intro ⟨_, hsc⟩; by_contra hn; simp [hn] at hs; omega
        · rfl
      · rfl
    rw [tsum_eq_single w₀ huniq, ite_eq_left_iff.mpr (fun hn ↦ absurd hw₀_counts hn),
      incompleteEta_apply hS hj_le, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hw₀_mem, hw₀_mono⟩ hn),
      incompleteXi_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hj_le hn), mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hj_le).ne')
        (ENNReal.natCast_ne_top _), mul_one]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hcond)]
    by_cases hj_le : j ≤ S.card
    · have hs : (∑' w : Fin j → Step,
          if stepFilterTuple w = (a, b, c) then incompleteEta S hS j w else 0) = 0 :=
        tsum_eq_sum (s := (∅ : Finset (Fin j → Step))) fun w _ ↦ by
          split_ifs with heq
          · rw [incompleteEta_apply hS hj_le]; split_ifs with hw_ok
            · exfalso; apply hcond
              have h1 := congrArg (·.1) heq; have h2 := congrArg (·.2.1) heq
              have h3 := congrArg (·.2.2) heq; dsimp only [stepFilterTuple] at h1 h2 h3
              have hinj : Function.Injective w :=
                fun x y hxy ↦ hw_ok.2.injective (congrArg Subtype.val hxy)
              have hle1 : ∀ s : Step, (Finset.univ.filter fun i : Fin j ↦ w i = s).card ≤ 1 :=
                fun s ↦ Finset.card_le_one.mpr fun x hx y hy ↦ by
                  simp only [Finset.mem_filter] at hx hy; exact hinj (hx.2.trans hy.2.symm)
              have hmem : ∀ s x, (Finset.univ.filter fun i : Fin j ↦ w i = s).card = x →
                  0 < x → s ∈ S := fun s x hx hx0 ↦ by
                obtain ⟨i, hi⟩ := Finset.card_pos.mp (hx ▸ hx0)
                exact (Finset.mem_filter.mp hi).2 ▸ hw_ok.1 i
              exact ⟨⟨h1 ▸ hle1 stepNegOne, h2 ▸ hle1 stepZero, h3 ▸ hle1 stepPosOne⟩,
                hmem _ _ h1, hmem _ _ h2, hmem _ _ h3⟩
            · rfl
          · rfl
      rw [hs, mul_zero]
    · rw [incompleteXi_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj_le), zero_mul]
private noncomputable def binomCoord (α β : ℝ≥0∞) (n : ℕ) (S : Finset Step) (s : Step)
    (y : ℕ) : ℝ≥0∞ :=
  if s ∈ S then α ^ (n - y) * β ^ y * (n.choose y : ℝ≥0∞) else if y = 0 then 1 else 0
private theorem binom_step_recurrence (α β : ℝ≥0∞) (n k : ℕ) :
    α ^ (n + 1 - k) * β ^ k * ((n + 1).choose k : ℝ≥0∞) =
      (α ^ (n - k) * β ^ k * (n.choose k : ℝ≥0∞)) * α + (if 1 ≤ k then
        (α ^ (n - (k - 1)) * β ^ (k - 1) * (n.choose (k - 1) : ℝ≥0∞)) * β else 0) := by
  cases k with
  | zero => simp [pow_succ]
  | succ k =>
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ',
      Nat.cast_add, mul_add]
    by_cases hk : k + 1 ≤ n
    · have he2 : n - (k + 1) + 1 = n - k := by omega
      rw [show n + 1 - (k + 1) = n - k by omega,
        show α ^ (n - (k + 1)) * β ^ (k + 1) * (n.choose (k + 1) : ℝ≥0∞) * α =
          α ^ (n - k) * β ^ (k + 1) * (n.choose (k + 1) : ℝ≥0∞) by rw [← he2, pow_succ']; ring,
        show α ^ (n - k) * β ^ k * (n.choose k : ℝ≥0∞) * β =
          α ^ (n - k) * β ^ (k + 1) * (n.choose k : ℝ≥0∞) by rw [pow_succ']; ring]; ring
    · simp only [Nat.choose_eq_zero_of_lt (by omega : n < k + 1), Nat.cast_zero, mul_zero,
        zero_mul, zero_add]
      by_cases hkn : k ≤ n
      · rw [show n + 1 - (k + 1) = n - k by omega, pow_succ']; ring
      · simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]
private theorem binomCoord_step (α β : ℝ≥0∞) (n : ℕ) (S : Finset Step) (s : Step) (z : ℕ) :
    binomCoord α β (n + 1) S s z = ∑ v ∈ ({0, 1} : Finset ℕ),
      (if v ≤ z then binomCoord α β n S s (z - v) * binomCoord α β 1 S s v else 0) := by
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  by_cases hs : s ∈ S
  · simp only [binomCoord, hs, ↓reduceIte, tsub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      mul_one, tsub_zero, pow_one, Nat.choose_zero_right, Nat.zero_le]
    by_cases hz : 1 ≤ z
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn)]
      have h := binom_step_recurrence α β n z
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn)] at h; simpa [mul_one] using h
    · have hz0 : z = 0 := by omega
      subst hz0; simp [pow_succ]
  · simp only [binomCoord, hs, ↓reduceIte, Nat.zero_le, Nat.sub_zero, (by decide : (1 : ℕ) ≠ 0)]
    by_cases hz : z = 0 <;> simp [hz]
private theorem etaStarPMF_incomplete_eq_binomCoord (S : Finset Step) (hS : 2 ≤ S.card)
    (a b c : ℕ) : etaStarPMF (incompleteXi S hS) (incompleteEta S hS) (a, b, c) =
      binomCoord (completeAlpha S) (completeBeta S) 1 S stepNegOne a *
        binomCoord (completeAlpha S) (completeBeta S) 1 S stepZero b *
        binomCoord (completeAlpha S) (completeBeta S) 1 S stepPosOne c := by
  rw [etaStarPMF_incomplete_apply]
  have hle1 : ∀ {x : ℕ} {s : Step}, x ≤ 1 → (0 < x → s ∈ S) →
      binomCoord (completeAlpha S) (completeBeta S) 1 S s x =
        completeAlpha S ^ (if s ∈ S then 1 - x else 0) * completeBeta S ^ x :=
    fun {x s} hx hmem ↦ by
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
      · by_cases hs : s ∈ S <;> simp [binomCoord, hs]
      · by_cases hs : s ∈ S <;> [simp [binomCoord, hs]; exact absurd (hmem Nat.zero_lt_one) hs]
  have hzero1 : ∀ {x : ℕ} {s : Step}, ¬(x ≤ 1 ∧ (0 < x → s ∈ S)) →
      binomCoord (completeAlpha S) (completeBeta S) 1 S s x = 0 := fun {x s} hbad ↦ by
    by_cases hs : s ∈ S
    · have hx1 : 1 < x := by by_contra hle; exact hbad ⟨by omega, fun _ ↦ hs⟩
      simp [binomCoord, hs, Nat.choose_eq_zero_of_lt hx1]
    · have hx0 : x ≠ 0 := fun h0 ↦ hbad ⟨by omega, fun _ ↦ by omega⟩
      simp [binomCoord, hs, hx0]
  by_cases hcond : (a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1) ∧
      (0 < a → stepNegOne ∈ S) ∧ (0 < b → stepZero ∈ S) ∧ (0 < c → stepPosOne ∈ S)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn),
      hle1 hcond.1.1 hcond.2.1, hle1 hcond.1.2.1 hcond.2.2.1, hle1 hcond.1.2.2 hcond.2.2.2]
    have hS_cnt := card_step_filter S
    have hle : ∀ (x : ℕ) (s : Step), x ≤ 1 → (0 < x → s ∈ S) →
        x ≤ if s ∈ S then 1 else 0 := fun x s hx1 hxs ↦ by
      by_cases hx0 : x = 0 <;> [simp [hx0]; simp [hxs (Nat.pos_of_ne_zero hx0), hx1]]
    have ha := hle a stepNegOne hcond.1.1 hcond.2.1
    have hb := hle b stepZero hcond.1.2.1 hcond.2.2.1
    have hc := hle c stepPosOne hcond.1.2.2 hcond.2.2.2
    have hexp : S.card - (a + b + c) = (if stepNegOne ∈ S then 1 - a else 0) +
        (if stepZero ∈ S then 1 - b else 0) + (if stepPosOne ∈ S then 1 - c else 0) := by
      by_cases h1 : stepNegOne ∈ S <;> by_cases h2 : stepZero ∈ S <;>
        by_cases h3 : stepPosOne ∈ S
      all_goals simp only [h1, h2, h3, ↓reduceIte] at hS_cnt ha hb hc ⊢; omega
    rw [hexp, pow_add, pow_add, pow_add, pow_add]; ring
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hcond)]; symm
    by_cases ha : a ≤ 1 ∧ (0 < a → stepNegOne ∈ S)
    · by_cases hb : b ≤ 1 ∧ (0 < b → stepZero ∈ S)
      · have hc : ¬(c ≤ 1 ∧ (0 < c → stepPosOne ∈ S)) := fun hc ↦
          hcond ⟨⟨ha.1, hb.1, hc.1⟩, ha.2, hb.2, hc.2⟩
        rw [hzero1 hc, mul_zero]
      · rw [hzero1 hb, mul_zero, zero_mul]
    · rw [hzero1 ha, zero_mul, zero_mul]
private theorem binomCoord_prod_eq (S : Finset Step) (m a b c : ℕ) :
    (if (0 < a → stepNegOne ∈ S) ∧ (0 < b → stepZero ∈ S) ∧ (0 < c → stepPosOne ∈ S) then
        ∏ s ∈ S, completeAlpha S ^ (m - stepCount s (a, b, c)) *
          completeBeta S ^ stepCount s (a, b, c) * (m.choose (stepCount s (a, b, c)) : ℝ≥0∞)
      else 0) = binomCoord (completeAlpha S) (completeBeta S) m S stepNegOne a *
        binomCoord (completeAlpha S) (completeBeta S) m S stepZero b *
        binomCoord (completeAlpha S) (completeBeta S) m S stepPosOne c := by
  classical
  have hS_ite : (∏ s ∈ (Finset.univ : Finset Step), if s ∈ S then
          completeAlpha S ^ (m - stepCount s (a, b, c)) * completeBeta S ^ stepCount s (a, b, c) *
            (m.choose (stepCount s (a, b, c)) : ℝ≥0∞) else 1) =
        ∏ s ∈ S, completeAlpha S ^ (m - stepCount s (a, b, c)) *
          completeBeta S ^ stepCount s (a, b, c) * (m.choose (stepCount s (a, b, c)) : ℝ≥0∞) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [← hS_ite, step_finset_univ,
    Finset.prod_insert (by simp [stepNegOne_ne_stepZero, stepNegOne_ne_stepPosOne]),
    Finset.prod_insert (by simp [stepZero_ne_stepPosOne]), Finset.prod_singleton]
  simp only [stepCount_negOne, stepCount_zero, stepCount_posOne, binomCoord]
  by_cases h1 : stepNegOne ∈ S <;> by_cases h2 : stepZero ∈ S <;> by_cases h3 : stepPosOne ∈ S <;>
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp [h1, h2, h3, ha, hb, hc, Nat.pos_of_ne_zero] <;> ring
private theorem binomCoord_conv_sum (S : Finset Step) (n : ℕ) (s : Step) (y : ℕ) :
    (∑ a ∈ Finset.range (y + 1), binomCoord (completeAlpha S) (completeBeta S) n S s a *
        binomCoord (completeAlpha S) (completeBeta S) 1 S s (y - a)) =
      binomCoord (completeAlpha S) (completeBeta S) (n + 1) S s y := by
  rw [binomCoord_step, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  have h01 : ∀ a ∈ Finset.range (y + 1), (if y - a = 0 ∨ y - a = 1 then
        binomCoord (completeAlpha S) (completeBeta S) n S s a *
          binomCoord (completeAlpha S) (completeBeta S) 1 S s (y - a) else 0) =
      binomCoord (completeAlpha S) (completeBeta S) n S s a *
        binomCoord (completeAlpha S) (completeBeta S) 1 S s (y - a) := fun a _ ↦ by
    split_ifs with h01
    · rfl
    · have hne0 : y - a ≠ 0 := by omega
      by_cases hs : s ∈ S <;>
        simp [binomCoord, hs, hne0, Nat.choose_eq_zero_of_lt (by omega : 1 < y - a)]
  rw [← Finset.sum_congr rfl h01]
  by_cases hy : 1 ≤ y
  · simp only [Nat.zero_le, ↓reduceIte, hy, tsub_zero, Finset.sum_range_succ _ y]
    have hbot : ∑ a ∈ Finset.range y, (if y - a = 0 ∨ y - a = 1 then
          binomCoord (completeAlpha S) (completeBeta S) n S s a *
            binomCoord (completeAlpha S) (completeBeta S) 1 S s (y - a) else 0) =
        binomCoord (completeAlpha S) (completeBeta S) n S s (y - 1) *
          binomCoord (completeAlpha S) (completeBeta S) 1 S s 1 := by
      rw [Finset.sum_eq_single (y - 1)]
      · rw [show y - (y - 1) = 1 by omega]; simp
      · intro a ha _; rw [Finset.mem_range] at ha
        exact ite_eq_right_iff.mpr fun hp ↦ absurd hp (by omega)
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hbot, ite_eq_left_iff.mpr (fun hn ↦ absurd (Or.inl (Nat.sub_self y)) hn), Nat.sub_self,
      add_comm]
  · have hy0 : y = 0 := by omega
    subst hy0; simp
/-- Exact formula for `pmfConvPower (etaStarPMF (incompleteXi S hS) (incompleteEta S hS)) n`
(Section 5, proof of Model 4 in `arXiv:2611.12525v1`). -/
theorem pmfConvPower_etaStar_incomplete (S : Finset Step) (hS : 2 ≤ S.card) (n : ℕ)
    (yNeg yZero yPos : ℕ) :
    pmfConvPower (etaStarPMF (incompleteXi S hS) (incompleteEta S hS)) n (yNeg, yZero, yPos) =
      if (0 < yNeg → stepNegOne ∈ S) ∧ (0 < yZero → stepZero ∈ S) ∧
          (0 < yPos → stepPosOne ∈ S) then
        ∏ s ∈ S, completeAlpha S ^ (n - stepCount s (yNeg, yZero, yPos)) *
            completeBeta S ^ stepCount s (yNeg, yZero, yPos) *
            (n.choose (stepCount s (yNeg, yZero, yPos)) : ℝ≥0∞) else 0 := by
  rw [binomCoord_prod_eq S n yNeg yZero yPos]
  induction n generalizing yNeg yZero yPos with
  | zero =>
    rw [pmfConvPower_zero, PMF.pure_apply]
    have hb0 : ∀ s y, binomCoord (completeAlpha S) (completeBeta S) 0 S s y =
        if y = 0 then 1 else 0 := fun s y ↦ by by_cases hs : s ∈ S <;> by_cases hy : y = 0 <;>
        simp [binomCoord, hs, hy, Nat.choose_eq_zero_of_lt, Nat.pos_of_ne_zero]
    rw [hb0, hb0, hb0]
    by_cases ha : yNeg = 0 <;> by_cases hb : yZero = 0 <;> by_cases hc : yPos = 0 <;>
      simp [ha, hb, hc]
  | succ n ih =>
    rw [pmfConvPower_succ, PMF.bind_apply,
      tsum_eq_sum (s := Finset.Iic (yNeg, yZero, yPos)) fun u hu ↦ by
        rw [Finset.mem_Iic, Prod.le_def, Prod.le_def] at hu; rw [pmf_map_add_apply]
        rw [ite_eq_right_iff.mpr (fun ⟨h1, h2, h3⟩ ↦ absurd ⟨h1, ⟨h2, h3⟩⟩ hu), mul_zero]]
    have hIic : Finset.Iic (yNeg, yZero, yPos) =
        Finset.range (yNeg + 1) ×ˢ (Finset.range (yZero + 1) ×ˢ Finset.range (yPos + 1)) := by
      ext ⟨a, b, c⟩; simp only [Finset.mem_Iic, Finset.mem_product, Finset.mem_range, Prod.le_def]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, by omega, by omega⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, by omega, by omega⟩⟩
    have hcongr_u : (∑ u ∈ Finset.Iic (yNeg, yZero, yPos),
          pmfConvPower (etaStarPMF (incompleteXi S hS) (incompleteEta S hS)) n u *
            (etaStarPMF (incompleteXi S hS) (incompleteEta S hS)).map (fun x ↦ u + x)
              (yNeg, yZero, yPos)) =
        ∑ a ∈ Finset.range (yNeg + 1), ∑ b ∈ Finset.range (yZero + 1),
          ∑ c ∈ Finset.range (yPos + 1),
            ((binomCoord (completeAlpha S) (completeBeta S) n S stepNegOne a *
              binomCoord (completeAlpha S) (completeBeta S) 1 S stepNegOne (yNeg - a)) *
            (binomCoord (completeAlpha S) (completeBeta S) n S stepZero b *
              binomCoord (completeAlpha S) (completeBeta S) 1 S stepZero (yZero - b))) *
            (binomCoord (completeAlpha S) (completeBeta S) n S stepPosOne c *
              binomCoord (completeAlpha S) (completeBeta S) 1 S stepPosOne (yPos - c)) := by
      rw [hIic]; simp_rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
        Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.mem_range] at ha hb hc; rw [pmf_map_add_apply]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨Nat.lt_succ_iff.mp ha,
          Nat.lt_succ_iff.mp hb, Nat.lt_succ_iff.mp hc⟩ hn),
        ih a b c, etaStarPMF_incomplete_eq_binomCoord]; ring
    have hsplit3 : ∀ (f g h : ℕ → ℝ≥0∞) (A B C : Finset ℕ),
        (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, (f a * g b) * h c) =
          (∑ a ∈ A, f a) * (∑ b ∈ B, g b) * (∑ c ∈ C, h c) := fun f g h A B C ↦ by
      symm; rw [Finset.sum_mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [hcongr_u, hsplit3, binomCoord_conv_sum, binomCoord_conv_sum, binomCoord_conv_sum]
private theorem strictMono_length_le_card {S : Finset Step} {k : ℕ} {w : Fin k → Step}
    (hmem : ∀ i, w i ∈ S) (hmono : StrictMono fun i ↦ (w i : ℤ)) : k ≤ S.card := by
  let f : Fin k → {s : Step // s ∈ S} := fun i ↦ ⟨w i, hmem i⟩
  have hinj : Function.Injective f := fun _ _ hij ↦
    hmono.injective (congrArg (fun z : {s : Step // s ∈ S} ↦ (z.1 : ℤ)) hij)
  simpa using Fintype.card_le_of_injective f hinj
private theorem treeWeight_incomplete_aux (S : Finset Step) (hS : 2 ≤ S.card)
    (u : OrderedTree ℤ) :
    (IsCanonIncomplete S u → treeWeight (incompleteXi S hS) (incompleteEta S hS) u =
        completeAlpha S ^ (numVertices u * S.card - (numVertices u - 1)) *
          completeBeta S ^ (numVertices u - 1)) ∧
    (¬IsCanonIncomplete S u → treeWeight (incompleteXi S hS) (incompleteEta S hS) u = 0) := by
  induction u using OrderedTree.ind with
  | node l cs ih =>
    constructor
    · intro hu; rw [isCanonIncomplete_node_iff] at hu
      have hinc : ∀ i : Fin cs.length,
          cs[i].label - l = -1 ∨ cs[i].label - l = 0 ∨ cs[i].label - l = 1 :=
        fun i ↦ (hu.1 cs[i] (List.getElem_mem _)).1.choose
      let w : Fin cs.length → Step := fun i ↦ ⟨cs[i].label - l, hinc i⟩
      have hw_mem : ∀ i, w i ∈ S := fun i ↦ (hu.1 cs[i] (List.getElem_mem _)).1.choose_spec
      have hw_mono : StrictMono fun i ↦ (w i : ℤ) := fun i j hij ↦ by
        have hlt := hu.2 i j hij; change cs[i].label - l < cs[j].label - l; omega
      have hlen : cs.length ≤ S.card := strictMono_length_le_card hw_mem hw_mono
      rw [treeWeight_node _ _ _ _ hinc]
      have hroot : incompleteXi S hS cs.length * incompleteEta S hS cs.length w =
          completeAlpha S ^ (S.card - cs.length) * completeBeta S ^ cs.length := by
        rw [incompleteEta_apply hS hlen w,
          ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hw_mem, hw_mono⟩ hn),
          incompleteXi_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hlen hn), mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hlen).ne')
            (ENNReal.natCast_ne_top _), mul_one]
      have hprod : (∏ i : Fin cs.length,
            treeWeight (incompleteXi S hS) (incompleteEta S hS) cs[i]) =
          completeAlpha S ^ (∑ i : Fin cs.length,
              (numVertices cs[i] * S.card - (numVertices cs[i] - 1))) *
            completeBeta S ^ (∑ i : Fin cs.length, (numVertices cs[i] - 1)) := by
        rw [Finset.prod_congr rfl (fun (i : Fin cs.length) _ ↦
            (ih cs[i] (List.getElem_mem _)).1 (hu.1 cs[i] (List.getElem_mem _)).2),
          Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      have hsum_nv := sum_fin_list cs numVertices
      have hsum_e : (∑ i : Fin cs.length, (numVertices cs[i] - 1)) + cs.length =
          (cs.map numVertices).sum := by
        have hadd : (∑ i : Fin cs.length, (numVertices cs[i] - 1)) + ∑ _i : Fin cs.length, 1 =
            ∑ i : Fin cs.length, numVertices cs[i] := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ tsub_add_cancel_of_le (one_le_numVertices _)
        simpa [hsum_nv] using hadd
      have hs1 : (S.card - cs.length) +
          ∑ i : Fin cs.length, (numVertices cs[i] * S.card - (numVertices cs[i] - 1)) =
          numVertices (.node l cs) * S.card - (numVertices (.node l cs) - 1) := by
        have hle_c : ∀ i : Fin cs.length, numVertices cs[i] - 1 ≤ numVertices cs[i] * S.card :=
          fun i ↦ by
            have hv := one_le_numVertices cs[i]
            have hm := Nat.mul_le_mul_left (numVertices cs[i]) (by omega : 1 ≤ S.card); omega
        have hsum_add : (∑ i : Fin cs.length,
            (numVertices cs[i] * S.card - (numVertices cs[i] - 1))) +
            (∑ i : Fin cs.length, (numVertices cs[i] - 1)) =
            (cs.map numVertices).sum * S.card := by
          rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦
            tsub_add_cancel_of_le (hle_c i), ← Finset.sum_mul, hsum_nv]
        rw [numVertices_node, Nat.add_sub_cancel_left, add_mul, one_mul]; omega
      have hs2 : cs.length + ∑ i : Fin cs.length, (numVertices cs[i] - 1) =
          numVertices (.node l cs) - 1 := by rw [numVertices_node, Nat.add_sub_cancel_left]; omega
      change (incompleteXi S hS cs.length * incompleteEta S hS cs.length w) *
          (∏ i : Fin cs.length, treeWeight (incompleteXi S hS) (incompleteEta S hS) cs[i]) = _
      rw [hroot, hprod, ← hs1, ← hs2, pow_add, pow_add]; ring
    · intro hnot
      by_cases hwi : IsWellIncrement (.node l cs)
      · have hinc : ∀ i : Fin cs.length,
            cs[i].label - l = -1 ∨ cs[i].label - l = 0 ∨ cs[i].label - l = 1 := fun i ↦
          ((isWellIncrement_node_iff l cs).mp hwi cs[i] (List.getElem_mem _)).1
        rw [treeWeight_node _ _ _ _ hinc]
        by_cases hcs_inc : ∀ c ∈ cs, IsCanonIncomplete S c
        · by_cases hlen : cs.length ≤ S.card
          · let w : Fin cs.length → Step := fun i ↦ ⟨cs[i].label - l, hinc i⟩
            have hnot_w : ¬((∀ i, w i ∈ S) ∧ StrictMono fun i ↦ (w i : ℤ)) := fun ⟨hwm, hwmono⟩ ↦
              hnot ((isCanonIncomplete_node_iff S l cs).mpr ⟨fun c hc ↦ by
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
                exact ⟨⟨hinc ⟨i, hi⟩, hwm ⟨i, hi⟩⟩, hcs_inc _ hc⟩,
                fun i j hij ↦ by have hlt := hwmono hij; change cs[i].label - l < cs[j].label - l
                                 at hlt; omega⟩)
            have heta0 : incompleteEta S hS cs.length w = 0 := by
              rw [incompleteEta_apply hS hlen w, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot_w)]
            change incompleteXi S hS cs.length * incompleteEta S hS cs.length w * _ = 0
            rw [heta0, mul_zero, zero_mul]
          · simp [incompleteXi_apply, hlen]
        · push Not at hcs_inc; rcases hcs_inc with ⟨c, hc, hnotc⟩
          obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hc; rw [← hci] at hnotc
          rw [Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩)
            ((ih _ (List.getElem_mem _)).2 hnotc), mul_zero]
      · exact treeWeight_eq_zero_of_not_isWellIncrement _ _ hwi
/-- **Model 4 tree weight formula**: under `(incompleteXi S hS, incompleteEta S hS)`, `bgwLaw`
evaluates on `t` with profile `x` (`N := ∑' p, x p.1 p.2`) to
`α^{(N+1)|S| - N} β^N` if `IsCanonIncomplete S t.1` and `0` otherwise. -/
theorem bgwLaw_incomplete_eq (S : Finset Step) (hS : 2 ≤ S.card) (x : ℤ → ℤ → ℕ)
    (t : WellLabelledTree 0) (ht : HasEdgeProfile x t.1) [Decidable (IsCanonIncomplete S t.1)] :
    bgwLaw (incompleteXi S hS) (incompleteEta S hS)
        (incompleteXi_one_lt_one S hS) (incompleteXi_mean_eq_one S hS).le 0 t =
      if IsCanonIncomplete S t.1 then
        completeAlpha S ^ (((∑' p : ℤ × ℤ, x p.1 p.2) + 1) * S.card -
            (∑' p : ℤ × ℤ, x p.1 p.2)) * completeBeta S ^ (∑' p : ℤ × ℤ, x p.1 p.2)
      else 0 := by
  rw [bgwLaw_apply]; have haux := treeWeight_incomplete_aux S hS t.1
  by_cases hinc : IsCanonIncomplete S t.1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hinc hn), haux.1 hinc,
      numVertices_eq_of_hasEdgeProfile ht, Nat.add_sub_cancel]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hinc), haux.2 hinc]
/-! ### 4. Model 5: Canonically embedded Motzkin trees -/
/-- Offspring distribution $\xi = \frac{1}{3}(\delta_0 + \delta_1 + \delta_2)$ for Model 5. -/
noncomputable def motzkinXi : PMF ℕ :=
  ⟨fun k ↦ if k = 0 ∨ k = 1 ∨ k = 2 then (3 : ℝ≥0∞)⁻¹ else 0, by
    have hsum : (∑ k ∈ ({0, 1, 2} : Finset ℕ),
        if k = 0 ∨ k = 1 ∨ k = 2 then (3 : ℝ≥0∞)⁻¹ else 0) = 1 := by
      rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
      simp only [true_or, or_true, ↓reduceIte]
      rw [show (3 : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) = 3 * (3 : ℝ≥0∞)⁻¹ by ring]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [← hsum]; refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact ite_eq_right_iff.mpr fun hp ↦ absurd hp hk⟩
@[simp] theorem motzkinXi_apply (k : ℕ) : motzkinXi k =
    if k = 0 ∨ k = 1 ∨ k = 2 then (3 : ℝ≥0∞)⁻¹ else 0 := by rw [motzkinXi]; rfl
theorem motzkinXi_one_lt_one : motzkinXi 1 < 1 := by
  simp only [motzkinXi_apply, true_or, or_true, ↓reduceIte]
  exact ENNReal.inv_lt_one.mpr (by norm_num)
theorem motzkinXi_mean_eq_one : ∑' k : ℕ, (k : ℝ≥0∞) * motzkinXi k = 1 := by
  have hzero : ∀ k : ℕ, k ∉ ({0, 1, 2} : Finset ℕ) → (k : ℝ≥0∞) * motzkinXi k = 0 := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; simp [motzkinXi_apply, hk]
  rw [tsum_eq_sum hzero, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  simp only [motzkinXi_apply, true_or, or_true, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add,
    Nat.cast_one, one_mul, Nat.cast_ofNat]
  rw [show (3 : ℝ≥0∞)⁻¹ + 2 * (3 : ℝ≥0∞)⁻¹ = 3 * (3 : ℝ≥0∞)⁻¹ by ring]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
/-- Displacement law for Model 5: `stepZero` at arity `1`, `![stepNegOne, stepPosOne]` at `2`. -/
noncomputable def motzkinEta : ∀ k : ℕ, PMF (Fin k → Step)
  | 1 => PMF.pure (fun _ ↦ stepZero)
  | 2 => PMF.pure ![stepNegOne, stepPosOne]
  | _ => PMF.pure (fun _ ↦ stepZero)
@[simp] theorem motzkinEta_one : motzkinEta 1 = PMF.pure (fun _ ↦ stepZero) := by rw [motzkinEta]
@[simp] theorem motzkinEta_two : motzkinEta 2 = PMF.pure ![stepNegOne, stepPosOne] := by
  rw [motzkinEta]
private theorem etaStarPMF_motzkin_apply (a b c : ℕ) : etaStarPMF motzkinXi motzkinEta (a, b, c) =
      if (a, b, c) = (0, 0, 0) ∨ (a, b, c) = (0, 1, 0) ∨ (a, b, c) = (1, 0, 1) then
        (3 : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [etaStarPMF_apply, tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ)) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk; simp [motzkinXi_apply, hk],
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  have h0 : motzkinEta 0 = PMF.pure (fun _ ↦ stepZero) := by simp [motzkinEta]
  have hc0 : (∑' w : Fin 0 → Step,
        if stepFilterTuple w = (a, b, c) then PMF.pure (fun _ : Fin 0 ↦ stepZero) w else 0) =
      if (0, 0, 0) = (a, b, c) then 1 else 0 := by
    rw [tsum_count_pure]; simp [Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x]
  have hc1 : (∑' w : Fin 1 → Step,
        if stepFilterTuple w = (a, b, c) then PMF.pure (fun _ : Fin 1 ↦ stepZero) w else 0) =
      if (0, 1, 0) = (a, b, c) then 1 else 0 := by
    rw [tsum_count_pure]; simp [stepNegOne_ne_stepZero.symm, stepZero_ne_stepPosOne]
  have hc2 : (∑' w : Fin 2 → Step,
        if stepFilterTuple w = (a, b, c) then PMF.pure ![stepNegOne, stepPosOne] w else 0) =
      if (1, 0, 1) = (a, b, c) then 1 else 0 := by
    rw [tsum_count_pure]
    simp only [stepFilterTuple, Finset.card_filter, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, stepNegOne_ne_stepZero, stepNegOne_ne_stepPosOne,
      stepNegOne_ne_stepPosOne.symm, stepZero_ne_stepPosOne.symm, ↓reduceIte]
  rw [h0, motzkinEta_one, motzkinEta_two, hc0, hc1, hc2]
  simp only [motzkinXi_apply, true_or, or_true, ↓reduceIte, mul_ite, mul_one, mul_zero]
  by_cases h0 : (0, 0, 0) = (a, b, c)
  · rw [← h0]; simp
  · by_cases h1 : (0, 1, 0) = (a, b, c)
    · rw [← h1]; simp
    · by_cases h2 : (1, 0, 1) = (a, b, c)
      · rw [← h2]; simp
      · simp [h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]
private theorem trinom_branch (n x y z : ℕ) (D : ℝ≥0∞)
    (hD : D = (x.factorial : ℝ≥0∞) * y.factorial * z.factorial) : (if 1 ≤ x then (n.factorial :
        ℝ≥0∞) / (((x - 1).factorial : ℝ≥0∞) * y.factorial * z.factorial) else 0) * D =
      (x : ℝ≥0∞) * (n.factorial : ℝ≥0∞) := by
  by_cases hx : 1 ≤ x
  · simp only [hx, ↓reduceIte, hD]
    have hfac : (x.factorial : ℝ≥0∞) = (x : ℝ≥0∞) * ((x - 1).factorial : ℝ≥0∞) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : x ≠ 0)).symm
    let D' : ℝ≥0∞ := ((x - 1).factorial : ℝ≥0∞) * y.factorial * z.factorial
    have hD'0 : D' ≠ 0 := by simp [D', Nat.factorial_ne_zero]
    have hD'T : D' ≠ ⊤ := by simp [D', ENNReal.mul_ne_top]
    rw [show (x.factorial : ℝ≥0∞) * y.factorial * z.factorial = (x : ℝ≥0∞) * D' by
      simp only [D', hfac]; ring, ← mul_assoc, mul_comm ((n.factorial : ℝ≥0∞) / D') (x : ℝ≥0∞),
      mul_assoc, ENNReal.div_mul_cancel hD'0 hD'T, mul_comm]
  · simp [(by omega : x = 0)]
private theorem trinom_pascal (n a b : ℕ) (hba : b + a ≤ n + 1) : ((n + 1).factorial : ℝ≥0∞) /
        ((a.factorial : ℝ≥0∞) * b.factorial * ((n + 1 - b - a).factorial : ℝ≥0∞)) =
      (if b + a ≤ n then (n.factorial : ℝ≥0∞) /
          ((a.factorial : ℝ≥0∞) * b.factorial * ((n - b - a).factorial : ℝ≥0∞)) else 0) +
        (if 1 ≤ b then (n.factorial : ℝ≥0∞) / ((a.factorial : ℝ≥0∞) *
            ((b - 1).factorial : ℝ≥0∞) * ((n - (b - 1) - a).factorial : ℝ≥0∞)) else 0) +
        (if 1 ≤ a then (n.factorial : ℝ≥0∞) / (((a - 1).factorial : ℝ≥0∞) *
            b.factorial * ((n - b - (a - 1)).factorial : ℝ≥0∞)) else 0) := by
  let c := n + 1 - b - a; have hc_sum : c + b + a = n + 1 := by omega
  let D : ℝ≥0∞ := (a.factorial : ℝ≥0∞) * b.factorial * c.factorial
  have hD0 : D ≠ 0 := by simp [D, Nat.factorial_ne_zero]
  have hDT : D ≠ ⊤ := by simp [D, ENNReal.mul_ne_top]
  rw [← ENNReal.mul_left_inj hD0 hDT]
  have ht1 : (if b + a ≤ n then (n.factorial : ℝ≥0∞) / ((a.factorial : ℝ≥0∞) * b.factorial *
        ((n - b - a).factorial : ℝ≥0∞)) else 0) * D = (c : ℝ≥0∞) * (n.factorial : ℝ≥0∞) := by
    have hiff : b + a ≤ n ↔ 1 ≤ c := by omega
    by_cases hc : 1 ≤ c
    · simp only [hiff.mpr hc, ↓reduceIte, show n - b - a = c - 1 by omega]
      rw [show (a.factorial : ℝ≥0∞) * b.factorial * ((c - 1).factorial : ℝ≥0∞) =
        ((c - 1).factorial : ℝ≥0∞) * a.factorial * b.factorial by ring]
      simpa [hc] using trinom_branch n c a b D (by simp only [D]; ring)
    · simp [mt hiff.mp hc, (by omega : c = 0)]
  have ht2 : (if 1 ≤ b then (n.factorial : ℝ≥0∞) / ((a.factorial : ℝ≥0∞) *
        ((b - 1).factorial : ℝ≥0∞) * ((n - (b - 1) - a).factorial : ℝ≥0∞)) else 0) * D =
      (b : ℝ≥0∞) * (n.factorial : ℝ≥0∞) := by
    by_cases hb : 1 ≤ b
    · simp only [hb, ↓reduceIte, show n - (b - 1) - a = c by omega]
      rw [show (a.factorial : ℝ≥0∞) * ((b - 1).factorial : ℝ≥0∞) * c.factorial =
        ((b - 1).factorial : ℝ≥0∞) * a.factorial * c.factorial by ring]
      simpa [hb] using trinom_branch n b a c D (by simp only [D]; ring)
    · simp [(by omega : b = 0)]
  have ht3 : (if 1 ≤ a then (n.factorial : ℝ≥0∞) / (((a - 1).factorial : ℝ≥0∞) * b.factorial *
        ((n - b - (a - 1)).factorial : ℝ≥0∞)) else 0) * D =
      (a : ℝ≥0∞) * (n.factorial : ℝ≥0∞) := by
    by_cases ha : 1 ≤ a
    · simp only [ha, ↓reduceIte, show n - b - (a - 1) = c by omega]
      simpa [ha] using trinom_branch n a b c D rfl
    · simp [(by omega : a = 0)]
  change _ = _; rw [ENNReal.div_mul_cancel hD0 hDT, add_mul, add_mul, ht1, ht2, ht3,
    ← add_mul, ← add_mul, show (c : ℝ≥0∞) + b + a = ((n + 1 : ℕ) : ℝ≥0∞) by exact_mod_cast hc_sum,
    Nat.factorial_succ, Nat.cast_mul]
private theorem inv3_pow_mul_ite (P : Prop) [Decidable P] (n : ℕ) (x : ℝ≥0∞) :
    (if P then (3 : ℝ≥0∞)⁻¹ ^ n * x else 0) * (3 : ℝ≥0∞)⁻¹ =
      (3 : ℝ≥0∞)⁻¹ ^ (n + 1) * (if P then x else 0) := by
  by_cases h : P <;> simp [h, pow_succ]; ring
private theorem inv3_branch (P Q : Prop) [Decidable P] [Decidable Q] (n : ℕ) (x : ℝ≥0∞)
    (hPQ : P → Q) : (if P then (if Q then (3 : ℝ≥0∞)⁻¹ ^ n * x else 0) * (3 : ℝ≥0∞)⁻¹ else 0) =
      (3 : ℝ≥0∞)⁻¹ ^ (n + 1) * (if P then x else 0) := by
  by_cases h : P <;> [simp [h, hPQ h, pow_succ]; simp [h]]; ring
private theorem inv3_ite_zero (P Q : Prop) [Decidable P] [Decidable Q] (x : ℝ≥0∞)
    (h : ¬(P ∧ Q)) : (if P then (if Q then x else 0) * (3 : ℝ≥0∞)⁻¹ else 0) = 0 := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte, ite_mul, zero_mul, ite_eq_right_iff]
    exact fun hq ↦ absurd ⟨hp, hq⟩ h
  · simp [hp]
/-- Exact formula for `pmfConvPower (etaStarPMF motzkinXi motzkinEta) n`
(Section 5, proof of Model 5 in `arXiv:2611.12525v1`). -/
theorem pmfConvPower_etaStar_motzkin (n yNeg yZero yPos : ℕ) :
    pmfConvPower (etaStarPMF motzkinXi motzkinEta) n (yNeg, yZero, yPos) =
      if yNeg = yPos ∧ yZero + yPos ≤ n then (3 : ℝ≥0∞)⁻¹ ^ n * ((n.factorial : ℝ≥0∞) /
            ((yPos.factorial : ℝ≥0∞) * yZero.factorial * (n - yZero - yPos).factorial))
      else 0 := by
  classical
  induction n generalizing yNeg yZero yPos with
  | zero =>
    rw [pmfConvPower_zero, PMF.pure_apply]
    by_cases h0 : (yNeg, yZero, yPos) = 0
    · have : yNeg = 0 ∧ yZero = 0 ∧ yPos = 0 := by simp_all [Prod.ext_iff]
      simp [this]
    · have hnot : ¬(yNeg = yPos ∧ yZero + yPos ≤ 0) :=
        fun ⟨h1, h2⟩ ↦ h0 (by ext <;> simp <;> omega)
      simp only [h0, ↓reduceIte]; exact (ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot).symm
  | succ n ih =>
    rw [pmfConvPower_succ, PMF.bind_apply]
    have hinner : ∀ u : ℕ × ℕ × ℕ,
        (etaStarPMF motzkinXi motzkinEta).map (fun x ↦ u + x) (yNeg, yZero, yPos) =
          (if (yNeg, yZero, yPos) = u then (3 : ℝ≥0∞)⁻¹ else 0) +
            (if (yNeg, yZero, yPos) = u + (0, 1, 0) then (3 : ℝ≥0∞)⁻¹ else 0) +
            (if (yNeg, yZero, yPos) = u + (1, 0, 1) then (3 : ℝ≥0∞)⁻¹ else 0) := fun u ↦ by
      rw [PMF.map_apply, tsum_eq_sum (s := ({(0, 0, 0), (0, 1, 0), (1, 0, 1)} : Finset _))
        fun x hx ↦ by
          rcases x with ⟨x1, x2, x3⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          by_cases heq : (yNeg, yZero, yPos) = u + (x1, x2, x3)
          · simp only [heq, ↓reduceIte, etaStarPMF_motzkin_apply]
            exact ite_eq_right_iff.mpr fun hm ↦ by
              rcases hm with h | h | h <;> [exact absurd h hx.1; exact absurd h hx.2.1;
                exact absurd h hx.2.2]
          · simp [heq],
        Finset.sum_insert (by decide : (0, 0, 0) ∉ ({(0, 1, 0), (1, 0, 1)} : Finset _)),
        Finset.sum_insert (by decide : (0, 1, 0) ∉ ({(1, 0, 1)} : Finset _)),
        Finset.sum_singleton]
      simp [etaStarPMF_motzkin_apply, show u + (0, 0, 0) = u from by ext <;> simp, add_assoc]
    simp only [hinner, mul_add]; rw [CompleteLattice.summable.tsum_add CompleteLattice.summable,
      CompleteLattice.summable.tsum_add CompleteLattice.summable]
    have ht1 : (∑' u, pmfConvPower (etaStarPMF motzkinXi motzkinEta) n u *
          (if (yNeg, yZero, yPos) = u then (3 : ℝ≥0∞)⁻¹ else 0)) =
        pmfConvPower (etaStarPMF motzkinXi motzkinEta) n (yNeg, yZero, yPos) * (3 : ℝ≥0∞)⁻¹ := by
      rw [tsum_eq_single (yNeg, yZero, yPos) (fun u hu ↦ by simp [hu.symm]),
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    have ht2 := tsum_mul_ite_add_eq (pmfConvPower (etaStarPMF motzkinXi motzkinEta) n)
      (3 : ℝ≥0∞)⁻¹ (yNeg, yZero, yPos) (0, 1, 0)
    have ht3 := tsum_mul_ite_add_eq (pmfConvPower (etaStarPMF motzkinXi motzkinEta) n)
      (3 : ℝ≥0∞)⁻¹ (yNeg, yZero, yPos) (1, 0, 1)
    dsimp only at ht2 ht3; simp only [Nat.zero_le, Nat.sub_zero, true_and, and_true] at ht2 ht3
    rw [ht1, ht2, ht3, ih yNeg yZero yPos, ih yNeg (yZero - 1) yPos,
      ih (yNeg - 1) yZero (yPos - 1)]
    by_cases hcond : yNeg = yPos ∧ yZero + yPos ≤ n + 1
    · rcases hcond with ⟨rfl, hle⟩; simp only [hle, and_self, ↓reduceIte, true_and]
      rw [inv3_pow_mul_ite,
        inv3_branch (1 ≤ yZero) (yZero - 1 + yNeg ≤ n) n _ (fun hy ↦ by omega),
        inv3_branch (1 ≤ yNeg) (yZero + (yNeg - 1) ≤ n) n _ (fun hy ↦ by omega),
        ← mul_add, ← mul_add, trinom_pascal n yNeg yZero hle]
    · simp only [hcond, ↓reduceIte]
      have h01 : ¬(yNeg = yPos ∧ yZero + yPos ≤ n) := fun h ↦ hcond ⟨h.1, by omega⟩
      have h02 : ¬(1 ≤ yZero ∧ yNeg = yPos ∧ yZero - 1 + yPos ≤ n) :=
        fun h ↦ hcond ⟨h.2.1, by omega⟩
      have h03 : ¬((1 ≤ yNeg ∧ 1 ≤ yPos) ∧ yNeg - 1 = yPos - 1 ∧ yZero + (yPos - 1) ≤ n) :=
        fun h ↦ hcond ⟨by omega, by omega⟩
      simp only [h01, ↓reduceIte, zero_mul, zero_add]
      rw [inv3_ite_zero _ _ _ h02, inv3_ite_zero _ _ _ h03, add_zero]
private theorem motzkinEta_one_apply (s : Fin 1 → Step) :
    motzkinEta 1 s = if (s 0 : ℤ) = 0 then 1 else 0 := by
  rw [motzkinEta_one, PMF.pure_apply]; split_ifs with h1 h2 h3 <;>
    [rfl; exact absurd (by simp [h1]) h2;
     exact absurd (funext fun i ↦ Subtype.ext (by fin_cases i; simp [h3])) h1; rfl]
private theorem motzkinEta_two_apply (s : Fin 2 → Step) :
    motzkinEta 2 s = if (s 0 : ℤ) = -1 ∧ (s 1 : ℤ) = 1 then 1 else 0 := by
  rw [motzkinEta_two, PMF.pure_apply]; split_ifs with h1 h2 h3 <;>
    [rfl; exact absurd ⟨by rw [h1]; simp, by rw [h1]; simp⟩ h2;
     exact absurd (funext fun i ↦ Subtype.ext (by fin_cases i <;> simp [h3])) h1; rfl]
private theorem treeWeight_motzkin_aux (u : OrderedTree ℤ) :
    (IsCanonMotzkin u → treeWeight motzkinXi motzkinEta u = (3 : ℝ≥0∞)⁻¹ ^ numVertices u) ∧
    (¬IsCanonMotzkin u → treeWeight motzkinXi motzkinEta u = 0) := by
  induction u using OrderedTree.ind with
  | node l cs ih =>
    constructor
    · intro hm; rw [isCanonMotzkin_node_iff] at hm
      rcases hm with rfl | ⟨c, rfl, hl, hc⟩ | ⟨c₁, c₂, rfl, h1, h2, hc₁, hc₂⟩
      · have h0 : motzkinEta ([] : List (OrderedTree ℤ)).length =
            PMF.pure (fun _ ↦ stepZero) := by simp [motzkinEta]
        rw [treeWeight_node _ _ _ _ (fun i ↦ absurd i.2 (by simp)), h0, PMF.pure_apply]
        split_ifs with heq
        · simp [motzkinXi_apply, numVertices_node]
        · exact absurd (funext fun i ↦ absurd i.2 (by simp)) heq
      · have hinc : ∀ i : Fin ([c] : List (OrderedTree ℤ)).length,
            ([c] : List _)[i].label - l = -1 ∨ ([c] : List _)[i].label - l = 0 ∨
              ([c] : List _)[i].label - l = 1 := fun _ ↦ Or.inr (Or.inl (by simp; omega))
        rw [treeWeight_node _ _ _ _ hinc]; simp only [List.length_singleton, motzkinEta_one_apply]
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [hl] :
          (⟨([c] : List (OrderedTree ℤ))[0].label - l, hinc 0⟩ : Step).1 = 0) hn)]
        simp only [motzkinXi_apply, true_or, or_true, ↓reduceIte, mul_one, Fin.prod_univ_one,
          Fin.getElem_fin, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero,
          (ih c List.mem_cons_self).1 hc, numVertices_node, List.map_singleton,
          List.sum_singleton, pow_add, pow_one]
      · have hinc : ∀ i : Fin ([c₁, c₂] : List (OrderedTree ℤ)).length,
            ([c₁, c₂] : List _)[i].label - l = -1 ∨ ([c₁, c₂] : List _)[i].label - l = 0 ∨
              ([c₁, c₂] : List _)[i].label - l = 1 := fun i ↦ by
          fin_cases i <;> [exact Or.inl (by simp; omega); exact Or.inr (Or.inr (by simp; omega))]
        rw [treeWeight_node _ _ _ _ hinc]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, motzkinEta_two_apply]
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by constructor <;> simp [h1, h2] :
          (⟨([c₁, c₂] : List (OrderedTree ℤ))[0].label - l, hinc 0⟩ : Step).1 = -1 ∧
          (⟨([c₁, c₂] : List (OrderedTree ℤ))[1].label - l, hinc 1⟩ : Step).1 = 1) hn)]
        simp only [motzkinXi_apply, or_true, ↓reduceIte, mul_one, Fin.prod_univ_two,
          Fin.getElem_fin, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero,
          Nat.one_mod, List.getElem_cons_succ, (ih c₁ List.mem_cons_self).1 hc₁,
          (ih c₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1 hc₂, numVertices_node,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_add, pow_one]
    · intro hm; by_cases hwi : IsWellIncrement (.node l cs)
      · have hinc : ∀ i : Fin cs.length, cs[i].label - l = -1 ∨ cs[i].label - l = 0 ∨
            cs[i].label - l = 1 := fun i ↦
          ((isWellIncrement_node_iff l cs).mp hwi cs[i] (List.getElem_mem _)).1
        rw [treeWeight_node _ _ _ _ hinc]
        by_cases hcs : ∀ c ∈ cs, IsCanonMotzkin c
        · rcases cs with _ | ⟨c, _ | ⟨c₂, _ | ⟨c₃, cs'⟩⟩⟩
          · exact absurd ((isCanonMotzkin_node_iff l []).mpr (Or.inl rfl)) hm
          · have hne : c.label - l ≠ 0 := fun hl ↦ hm ((isCanonMotzkin_node_iff l [c]).mpr
              (Or.inr (Or.inl ⟨c, rfl, by omega, hcs c List.mem_cons_self⟩)))
            simp only [List.length_singleton, motzkinEta_one_apply, Fin.getElem_fin,
              Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero,
              ite_eq_right_iff.mpr (fun hp ↦ absurd hp hne), mul_zero, zero_mul]
          · have hne : ¬(c.label - l = -1 ∧ c₂.label - l = 1) := fun ⟨h1, h2⟩ ↦
              hm ((isCanonMotzkin_node_iff l [c, c₂]).mpr (Or.inr (Or.inr
                ⟨c, c₂, rfl, by omega, by omega, hcs c List.mem_cons_self,
                  hcs c₂ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)))
            simp only [List.length_cons, List.length_nil, Nat.reduceAdd, motzkinEta_two_apply,
              Fin.getElem_fin, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero,
              Nat.one_mod, List.getElem_cons_succ, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hne),
              mul_zero, zero_mul]
          · have hxi0 : motzkinXi (c :: c₂ :: c₃ :: cs').length = 0 := by simp [motzkinXi_apply]
            rw [hxi0, zero_mul, zero_mul]
        · push Not at hcs; rcases hcs with ⟨c, hc, hnotc⟩
          obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hc; rw [← hci] at hnotc
          rw [Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩)
            ((ih _ (List.getElem_mem hi)).2 hnotc), mul_zero]
      · exact treeWeight_eq_zero_of_not_isWellIncrement _ _ hwi
/-- **Model 5 tree weight formula**: under `(motzkinXi, motzkinEta)`, `bgwLaw` evaluates on `t`
with profile `x` (`N := ∑' p, x p.1 p.2`) to `3^{-(N + 1)}` if `IsCanonMotzkin t.1` and `0`
otherwise. -/
theorem bgwLaw_motzkin_eq (x : ℤ → ℤ → ℕ) (t : WellLabelledTree 0) (ht : HasEdgeProfile x t.1)
    [Decidable (IsCanonMotzkin t.1)] :
    bgwLaw motzkinXi motzkinEta motzkinXi_one_lt_one motzkinXi_mean_eq_one.le 0 t =
      if IsCanonMotzkin t.1 then (3 : ℝ≥0∞)⁻¹ ^ ((∑' p : ℤ × ℤ, x p.1 p.2) + 1) else 0 := by
  rw [bgwLaw_apply]; by_cases hm : IsCanonMotzkin t.1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hm hn), (treeWeight_motzkin_aux t.1).1 hm,
      numVertices_eq_of_hasEdgeProfile ht]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hm), (treeWeight_motzkin_aux t.1).2 hm]
end Papers.arxiv_2611_12525
