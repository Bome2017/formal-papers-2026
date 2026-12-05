/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "On Weighted
   Star--Convex Graphs", arXiv:2604.20900 (v1), https://arxiv.org/abs/2604.20900v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20900.Defs
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Lattice Operations and Extremal Weights on Star-Convex Graphs

Formalization of Propositions 2.1, 2.2, 2.3 (counterexample and sharp repairs), Corollary 2.4,
and Proposition 2.5 from Angshuman R. Goswami, *On Weighted Star--Convex Graphs*
(`arXiv:2604.20900v1`), under standard Lean axioms.

## Main declarations

- `prop2_1` (Proposition 2.1): For star-convex graphs $G_1 \le G_2$ on the same vertex set and
  weight function (with $G_1$ connected per the paper's standing hypothesis),
  $C(G_1) \subseteq C(G_2)$.
- `prop2_2_i`, `prop2_2_ii_counterexample`, `prop2_2_ii` (Proposition 2.2): When $G_1, G_2$ are
  star-convex with $C(G_1) \cap C(G_2) \neq \emptyset$ and non-empty leaf sets for $G_1 \cup G_2$
  and $G_1 \cap G_2$, the union $G_1 \sqcup G_2$ is star-convex, whereas the intersection
  $G_1 \sqcap G_2$ need not be star-convex (verified on the exact 5-vertex counterexample).
- `prop2_3_counterexample`, `prop2_same_monotonicity_of_ne`, `prop2_repaired_trichotomy`
  (Proposition 2.3): Counterexample on `starGraph (0 : Fin 4)` with weights `![1, 1, 2, 0]` showing
  that paths from $u \in C(T) \cap V_\ell(T)$ to leaves need not share the same monotonicity when
  $w(u) = w(v_1)$, together with the sharp strict-first-step and full trichotomy repairs.
- `cor2_4_nondecreasing`, `cor2_4_nonincreasing`, `cor2_4` (Corollary 2.4): Extremal weight
  identities on a finite star-convex tree when $C(T) \cap V_\ell(T) \neq \emptyset$.
- `prop2_5` (Proposition 2.5): Extremal weights of any finite star-convex tree $T$ are attained
  on $V_\ell(T) \cup C(T)$.

## Source correspondence

`Star_Convex_Graph.tex` (`arXiv:2604.20900v1`):
- Proposition 2.1 (`\Prp{0}`, line 154): `prop2_1`.
- Proposition 2.2 (`\Prp{1}`, lines 157–202): `prop2_2_i`, `prop2_2_ii_counterexample`,
  `prop2_2_ii`.
- Proposition 2.3 (`\Prp{2}`, lines 205–217): `prop2_3_counterexample`,
  `prop2_same_monotonicity_of_ne`, `prop2_repaired_trichotomy`.
- Corollary 2.4 (`\Cor{3}`, lines 218–236): `cor2_4_nondecreasing`, `cor2_4_nonincreasing`,
  `cor2_4`.
- Proposition 2.5 (`\Prp{4410}`, lines 238–246): `prop2_5`.

## Formalization Notes

Proposition 2.3 (`\Prp{2}`, line 205) omits the possibility $w(u) = w(v_1)$ on the unique edge
incident to $u \in C(T) \cap V_\ell(T)$, where paths from $u$ to distinct leaves can switch
between non-decreasing and non-increasing (`prop2_3_counterexample`; see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2604_20900

open SimpleGraph

section SubgraphAndLattice

variable {V α : Type*} [LinearOrder α]

/-- If `G₁ ≤ G₂`, `G₁` is connected, and `G₁` has at least one leaf (hence at least two vertices
and no isolated vertices), then every leaf of `G₂` is also a leaf of `G₁`. -/
lemma leafSet_subset_of_le_of_connected {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (hconn : G₁.Connected) (hleaf : G₁.leafSet.Nonempty) :
    G₂.leafSet ⊆ G₁.leafSet := by
  obtain ⟨v₀, hv₀⟩ := hleaf
  rw [mem_leafSet_iff, isLeaf_iff] at hv₀
  obtain ⟨w₀, hadj₀, _⟩ := hv₀
  intro v hv
  rw [mem_leafSet_iff, isLeaf_iff] at hv ⊢
  obtain ⟨u, hadj₂, huniq₂⟩ := hv
  have hne : ∃ z, G₁.Adj v z := by
    by_cases hvv₀ : v = v₀
    · exact ⟨w₀, hvv₀ ▸ hadj₀⟩
    · obtain ⟨p⟩ := hconn v v₀
      cases p with
      | nil => exact absurd rfl hvv₀
      | @cons _ z _ h _ => exact ⟨z, h⟩
  obtain ⟨z, hadj₁⟩ := hne
  have hzu : z = u := huniq₂ z (hle hadj₁)
  subst hzu
  exact ⟨z, hadj₁, fun y hy ↦ huniq₂ y (hle hy)⟩

/-- If `G₁ ≤ G₂` and `G₂.leafSet ⊆ G₁.leafSet`, then `core G₁ w ⊆ core G₂ w` for any weight
function `w : V → α`. -/
lemma core_subset_of_le {G₁ G₂ : SimpleGraph V} {w : V → α} (hle : G₁ ≤ G₂)
    (hleaf : G₂.leafSet ⊆ G₁.leafSet) :
    core G₁ w ⊆ core G₂ w := by
  intro u hu
  rw [mem_core_iff] at hu ⊢
  intro v hv
  obtain ⟨p, hp, hmon⟩ := hu v (hleaf hv)
  refine ⟨p.map (Hom.ofLE hle), hp.map (fun _ _ h ↦ h), ?_⟩
  rwa [isWeightedMonotoneWalk_map_iff]

/-- **Proposition 2.1** (`\Prp{0}`, line 154): If $G_1$ and $G_2$ are star-convex graphs with
$G_1 \le G_2$ (and $G_1$ connected per the paper's standing assumption), then
$C(G_1) \subseteq C(G_2)$. -/
theorem prop2_1 {G₁ G₂ : SimpleGraph V} {w : V → α} (hconn : G₁.Connected)
    (h₁ : IsStarConvex G₁ w) (_h₂ : IsStarConvex G₂ w) (hle : G₁ ≤ G₂) :
    core G₁ w ⊆ core G₂ w :=
  core_subset_of_le hle (leafSet_subset_of_le_of_connected hle hconn h₁.1)

/-- Every leaf of the graph union `G₁ ⊔ G₂` is a leaf of `G₁` or a leaf of `G₂`. -/
lemma leafSet_sup_subset (G₁ G₂ : SimpleGraph V) :
    (G₁ ⊔ G₂).leafSet ⊆ G₁.leafSet ∪ G₂.leafSet := by
  intro v hv
  rw [mem_leafSet_iff, isLeaf_iff] at hv
  obtain ⟨w, hadj, huniq⟩ := hv
  rcases hadj with h₁ | h₂
  · left
    rw [mem_leafSet_iff, isLeaf_iff]
    exact ⟨w, h₁, fun u hu ↦ huniq u (Or.inl hu)⟩
  · right
    rw [mem_leafSet_iff, isLeaf_iff]
    exact ⟨w, h₂, fun u hu ↦ huniq u (Or.inr hu)⟩

/-- The intersection of the cores of `G₁` and `G₂` is contained in the core of `G₁ ⊔ G₂`. -/
lemma inter_core_subset_core_sup (G₁ G₂ : SimpleGraph V) (w : V → α) :
    core G₁ w ∩ core G₂ w ⊆ core (G₁ ⊔ G₂) w := by
  intro u ⟨hu₁, hu₂⟩
  rw [mem_core_iff] at hu₁ hu₂ ⊢
  intro v hv
  rcases leafSet_sup_subset G₁ G₂ hv with hv₁ | hv₂
  · obtain ⟨p, hp, hmon⟩ := hu₁ v hv₁
    refine ⟨p.map (Hom.ofLE le_sup_left), hp.map (fun _ _ h ↦ h), ?_⟩
    rwa [isWeightedMonotoneWalk_map_iff]
  · obtain ⟨p, hp, hmon⟩ := hu₂ v hv₂
    refine ⟨p.map (Hom.ofLE le_sup_right), hp.map (fun _ _ h ↦ h), ?_⟩
    rwa [isWeightedMonotoneWalk_map_iff]

/-- **Proposition 2.2(i)** (`\Prp{1}(i)`, lines 157–165): If $G_1$ and $G_2$ are star-convex
graphs with $C(G_1) \cap C(G_2)$ non-empty and $V_\ell(G_1 \cup G_2)$ non-empty, then
$G_1 \cup G_2$ is star-convex. -/
theorem prop2_2_i {G₁ G₂ : SimpleGraph V} {w : V → α}
    (_h₁ : IsStarConvex G₁ w) (_h₂ : IsStarConvex G₂ w)
    (_hleaf_inter : (G₁ ⊓ G₂).leafSet.Nonempty)
    (hleaf_union : (G₁ ⊔ G₂).leafSet.Nonempty)
    (hcore : (core G₁ w ∩ core G₂ w).Nonempty) :
    IsStarConvex (G₁ ⊔ G₂) w := by
  rw [isStarConvex_iff]
  refine ⟨hleaf_union, ?_⟩
  obtain ⟨u, hu⟩ := hcore
  exact ⟨u, inter_core_subset_core_sup G₁ G₂ w hu⟩

/-- First 5-vertex graph $G_1$ from the counterexample in Proposition 2.2(ii) (lines 170–181),
with vertices $v_1, v_2, v_3, v_4, v_5$ indexed by `0, 1, 2, 3, 4 : Fin 5` and edges
$v_1 v_3, v_2 v_3, v_2 v_4, v_3 v_5, v_4 v_5$. -/
def counterexampleGraph₁ : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0, 2), s(1, 2), s(1, 3), s(2, 4), s(3, 4)}

/-- Second 5-vertex graph $G_2$ from the counterexample in Proposition 2.2(ii) (lines 183–194),
with vertices $v_1, v_2, v_3, v_4, v_5$ indexed by `0, 1, 2, 3, 4 : Fin 5` and edges
$v_1 v_3, v_2 v_3, v_2 v_4, v_3 v_5, v_3 v_4$. -/
def counterexampleGraph₂ : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0, 2), s(1, 2), s(1, 3), s(2, 4), s(2, 3)}

/-- Vertex weight function $w(v_1)=1, w(v_2)=1, w(v_3)=2, w(v_4)=2, w(v_5)=2$ from
Proposition 2.2(ii) (line 198). -/
def counterexampleWeight : Fin 5 → ℝ := ![1, 1, 2, 2, 2]

private lemma adj_counterexampleGraph₁_iff (a b : Fin 5) :
    counterexampleGraph₁.Adj a b ↔
      (s(a, b) = s(0, 2) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(1, 3) ∨
        s(a, b) = s(2, 4) ∨ s(a, b) = s(3, 4)) ∧ a ≠ b := by
  simp [counterexampleGraph₁, fromEdgeSet_adj]

private lemma adj_counterexampleGraph₂_iff (a b : Fin 5) :
    counterexampleGraph₂.Adj a b ↔
      (s(a, b) = s(0, 2) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(1, 3) ∨
        s(a, b) = s(2, 4) ∨ s(a, b) = s(2, 3)) ∧ a ≠ b := by
  simp [counterexampleGraph₂, fromEdgeSet_adj]

private instance : DecidableRel counterexampleGraph₁.Adj := fun a b ↦
  decidable_of_iff _ (adj_counterexampleGraph₁_iff a b).symm

private instance : DecidableRel counterexampleGraph₂.Adj := fun a b ↦
  decidable_of_iff _ (adj_counterexampleGraph₂_iff a b).symm

private lemma isLeaf_counterexampleGraph₁_iff (v : Fin 5) :
    counterexampleGraph₁.IsLeaf v ↔ v = 0 := by
  rw [isLeaf_iff_degree_eq_one]
  fin_cases v <;> decide

private lemma isLeaf_counterexampleGraph₂_iff (v : Fin 5) :
    counterexampleGraph₂.IsLeaf v ↔ v = 0 ∨ v = 4 := by
  rw [isLeaf_iff_degree_eq_one]
  fin_cases v <;> decide

private lemma isLeaf_counterexampleGraph_inter_iff (v : Fin 5) :
    (counterexampleGraph₁ ⊓ counterexampleGraph₂).IsLeaf v ↔ v = 0 ∨ v = 3 ∨ v = 4 := by
  rw [isLeaf_iff_degree_eq_one]
  fin_cases v <;> decide

private lemma isLeaf_counterexampleGraph_union_iff (v : Fin 5) :
    (counterexampleGraph₁ ⊔ counterexampleGraph₂).IsLeaf v ↔ v = 0 := by
  rw [isLeaf_iff_degree_eq_one]
  fin_cases v <;> decide

private lemma false_of_not_adj_inter {a b : Fin 5}
    (h : (counterexampleGraph₁ ⊓ counterexampleGraph₂).Adj a b)
    (hno : ¬ (counterexampleGraph₁ ⊓ counterexampleGraph₂).Adj a b := by decide) : False :=
  hno h

private lemma not_isWeightedMonotoneWalk_inter_of_step {a c : Fin 5} (ha : a ≠ c)
    (p : (counterexampleGraph₁ ⊓ counterexampleGraph₂).Walk a c)
    (h : ∀ (b : Fin 5) (hab : (counterexampleGraph₁ ⊓ counterexampleGraph₂).Adj a b)
      (q₁ : (counterexampleGraph₁ ⊓ counterexampleGraph₂).Walk b c),
      (Walk.cons hab q₁).IsPath →
      ¬ IsWeightedMonotoneWalk counterexampleWeight (Walk.cons hab q₁)) :
    ¬ IsWeightedMonotoneWalk counterexampleWeight p := by
  intro hmon
  have hmon' : IsWeightedMonotoneWalk counterexampleWeight p.bypass := by
    convert hmon.bypass
  have hq : p.bypass.IsPath := p.bypass_isPath
  generalize p.bypass = q at hmon' hq
  cases q with
  | nil => exact absurd rfl ha
  | @cons _ b _ hab q₁ => exact h b hab q₁ hq hmon'

private lemma not_isPath_cons_cons_start {G : SimpleGraph V} {u v w : V}
    (hab : G.Adj u v) (hbc : G.Adj v u) (q : G.Walk u w) :
    ¬ (Walk.cons hab (Walk.cons hbc q)).IsPath := by
  intro hq
  exact (List.nodup_cons.mp hq.support_nodup).1
    (List.mem_cons_of_mem _ (Walk.start_mem_support _))

private lemma path_two_three_inter_eq
    {q : (counterexampleGraph₁ ⊓ counterexampleGraph₂).Walk 2 3} (hq : q.IsPath) :
    q = Walk.cons (by decide : (counterexampleGraph₁ ⊓ counterexampleGraph₂).Adj 2 1)
      (Walk.cons (by decide : (counterexampleGraph₁ ⊓ counterexampleGraph₂).Adj 1 3) Walk.nil) := by
  cases q with
  | @cons _ c _ hbc q₂ =>
    revert hbc q₂ hq; fin_cases c
    all_goals intro hbc q₂ hq
    all_goals try exact False.elim (false_of_not_adj_inter hbc)
    · cases q₂ with
      | @cons _ d _ hcd q₃ =>
        revert hcd q₃ hq; fin_cases d
        all_goals intro hcd q₃ hq
        all_goals try exact False.elim (false_of_not_adj_inter hcd)
        exact False.elim (not_isPath_cons_cons_start hbc hcd q₃ hq)
    · cases q₂ with
      | @cons _ d _ hcd q₃ =>
        revert hcd q₃ hq; fin_cases d
        all_goals intro hcd q₃ hq
        all_goals try exact False.elim (false_of_not_adj_inter hcd)
        · exact False.elim (not_isPath_cons_cons_start hbc hcd q₃ hq)
        · cases q₃ with
          | nil => rfl
          | @cons _ e _ hde q₄ =>
            revert hde q₄ hq; fin_cases e
            all_goals intro hde q₄ hq
            all_goals try exact False.elim (false_of_not_adj_inter hde)
            exact False.elim (not_isPath_cons_cons_start hcd hde q₄ hq.of_cons)
    · cases q₂ with
      | @cons _ d _ hcd q₃ =>
        revert hcd q₃ hq; fin_cases d
        all_goals intro hcd q₃ hq
        all_goals try exact False.elim (false_of_not_adj_inter hcd)
        exact False.elim (not_isPath_cons_cons_start hbc hcd q₃ hq)

private lemma no_monotone_walk_zero_three_inter
    (p : (counterexampleGraph₁ ⊓ counterexampleGraph₂).Walk 0 3) :
    ¬ IsWeightedMonotoneWalk counterexampleWeight p := by
  refine not_isWeightedMonotoneWalk_inter_of_step (by decide) p fun b hab q₁ hq hmon' ↦ ?_
  revert hab q₁ hq hmon'; fin_cases b
  all_goals intro hab q₁ hq hmon'
  all_goals try exact false_of_not_adj_inter hab
  rw [path_two_three_inter_eq hq.of_cons] at hmon'
  rcases hmon' with hinc | hdec
  · rw [isWeightedNondecreasing_cons_iff, isWeightedNondecreasing_cons_iff] at hinc
    norm_num [counterexampleWeight] at hinc
  · rw [isWeightedNonincreasing_cons_iff] at hdec
    norm_num [counterexampleWeight] at hdec

private lemma no_monotone_walk_two_three_inter
    (p : (counterexampleGraph₁ ⊓ counterexampleGraph₂).Walk 2 3) :
    ¬ IsWeightedMonotoneWalk counterexampleWeight p := by
  intro hmon
  have hmon' : IsWeightedMonotoneWalk counterexampleWeight p.bypass := by
    convert hmon.bypass
  rw [path_two_three_inter_eq p.bypass_isPath] at hmon'
  rcases hmon' with hinc | hdec
  · rw [isWeightedNondecreasing_cons_iff] at hinc
    norm_num [counterexampleWeight] at hinc
  · rw [isWeightedNonincreasing_cons_iff, isWeightedNonincreasing_cons_iff] at hdec
    norm_num [counterexampleWeight] at hdec

private lemma no_monotone_walk_one_zero_inter
    (p : (counterexampleGraph₁ ⊓ counterexampleGraph₂).Walk 1 0) :
    ¬ IsWeightedMonotoneWalk counterexampleWeight p := by
  refine not_isWeightedMonotoneWalk_inter_of_step (by decide) p fun b hab q₁ hq hmon' ↦ ?_
  revert hab q₁ hq hmon'; fin_cases b
  all_goals intro hab q₁ hq hmon'
  all_goals try exact false_of_not_adj_inter hab
  · cases q₁ with
    | @cons _ c _ hbc q₂ =>
      revert hbc q₂ hq hmon'; fin_cases c
      all_goals intro hbc q₂ hq hmon'
      all_goals try exact false_of_not_adj_inter hbc
      · cases q₂ with
        | nil =>
          rcases hmon' with hinc | hdec
          · rw [isWeightedNondecreasing_cons_iff, isWeightedNondecreasing_cons_iff] at hinc
            norm_num [counterexampleWeight] at hinc
          · rw [isWeightedNonincreasing_cons_iff] at hdec
            norm_num [counterexampleWeight] at hdec
        | @cons _ d _ hcd q₃ =>
          revert hcd q₃ hq hmon'; fin_cases d
          all_goals intro hcd q₃ hq hmon'
          all_goals try exact false_of_not_adj_inter hcd
          exact not_isPath_cons_cons_start hbc hcd q₃ hq.of_cons
      · exact not_isPath_cons_cons_start hab hbc q₂ hq
      · cases q₂ with
        | @cons _ d _ hcd q₃ =>
          revert hcd q₃ hq hmon'; fin_cases d
          all_goals intro hcd q₃ hq hmon'
          all_goals try exact false_of_not_adj_inter hcd
          exact not_isPath_cons_cons_start hbc hcd q₃ hq.of_cons
  · cases q₁ with
    | @cons _ c _ hbc q₂ =>
      revert hbc q₂ hq hmon'; fin_cases c
      all_goals intro hbc q₂ hq hmon'
      all_goals try exact false_of_not_adj_inter hbc
      exact not_isPath_cons_cons_start hab hbc q₂ hq

private lemma no_monotone_walk_four_three_inter
    (p : (counterexampleGraph₁ ⊓ counterexampleGraph₂).Walk 4 3) :
    ¬ IsWeightedMonotoneWalk counterexampleWeight p := by
  refine not_isWeightedMonotoneWalk_inter_of_step (by decide) p fun b hab q₁ hq hmon' ↦ ?_
  revert hab q₁ hq hmon'; fin_cases b
  all_goals intro hab q₁ hq hmon'
  all_goals try exact false_of_not_adj_inter hab
  rw [path_two_three_inter_eq hq.of_cons] at hmon'
  rcases hmon' with hinc | hdec
  · rw [isWeightedNondecreasing_cons_iff, isWeightedNondecreasing_cons_iff] at hinc
    norm_num [counterexampleWeight] at hinc
  · rw [isWeightedNonincreasing_cons_iff, isWeightedNonincreasing_cons_iff] at hdec
    norm_num [counterexampleWeight] at hdec

private lemma core_counterexampleGraph_inter_eq_empty :
    core (counterexampleGraph₁ ⊓ counterexampleGraph₂) counterexampleWeight = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false, mem_core_iff, not_forall]
  have h0leaf : (0 : Fin 5) ∈ (counterexampleGraph₁ ⊓ counterexampleGraph₂).leafSet := by
    rw [mem_leafSet_iff, isLeaf_counterexampleGraph_inter_iff]; left; rfl
  have h3leaf : (3 : Fin 5) ∈ (counterexampleGraph₁ ⊓ counterexampleGraph₂).leafSet := by
    rw [mem_leafSet_iff, isLeaf_counterexampleGraph_inter_iff]; right; left; rfl
  fin_cases u
  · refine ⟨3, h3leaf, fun ⟨p, _, hp⟩ ↦ no_monotone_walk_zero_three_inter p hp⟩
  · refine ⟨0, h0leaf, fun ⟨p, _, hp⟩ ↦ no_monotone_walk_one_zero_inter p hp⟩
  · refine ⟨3, h3leaf, fun ⟨p, _, hp⟩ ↦ no_monotone_walk_two_three_inter p hp⟩
  · refine ⟨0, h0leaf, fun ⟨p, _, hp⟩ ↦
      no_monotone_walk_zero_three_inter p.reverse ((isWeightedMonotoneWalk_reverse_iff p).mpr hp)⟩
  · refine ⟨3, h3leaf, fun ⟨p, _, hp⟩ ↦ no_monotone_walk_four_three_inter p hp⟩

/-- Detailed verification of the 5-vertex counterexample in **Proposition 2.2(ii)** (`\Prp{1}(ii)`,
lines 170–201): `counterexampleGraph₁` and `counterexampleGraph₂` are both star-convex with common
core vertex $v_3$ (`2 : Fin 5`), both $V_\ell(G_1 \cap G_2)$ and $V_\ell(G_1 \cup G_2)$ are
non-empty, and yet $G_1 \cap G_2$ has empty core and is not star-convex. -/
theorem prop2_2_ii_counterexample :
    IsStarConvex counterexampleGraph₁ counterexampleWeight ∧
      IsStarConvex counterexampleGraph₂ counterexampleWeight ∧
      (counterexampleGraph₁ ⊓ counterexampleGraph₂).leafSet.Nonempty ∧
      (counterexampleGraph₁ ⊔ counterexampleGraph₂).leafSet.Nonempty ∧
      (2 : Fin 5) ∈
        core counterexampleGraph₁ counterexampleWeight ∩
          core counterexampleGraph₂ counterexampleWeight ∧
      ¬ IsStarConvex (counterexampleGraph₁ ⊓ counterexampleGraph₂) counterexampleWeight := by
  have h0_leaf₁ : (0 : Fin 5) ∈ counterexampleGraph₁.leafSet := by
    rw [mem_leafSet_iff, isLeaf_counterexampleGraph₁_iff]
  have h0_leaf₂ : (0 : Fin 5) ∈ counterexampleGraph₂.leafSet := by
    rw [mem_leafSet_iff, isLeaf_counterexampleGraph₂_iff]; left; rfl
  have h0_inter : (0 : Fin 5) ∈ (counterexampleGraph₁ ⊓ counterexampleGraph₂).leafSet := by
    rw [mem_leafSet_iff, isLeaf_counterexampleGraph_inter_iff]; left; rfl
  have h0_union : (0 : Fin 5) ∈ (counterexampleGraph₁ ⊔ counterexampleGraph₂).leafSet := by
    rw [mem_leafSet_iff, isLeaf_counterexampleGraph_union_iff]
  have h20₁ : counterexampleGraph₁.Adj 2 0 := by decide
  have h20₂ : counterexampleGraph₂.Adj 2 0 := by decide
  have h24₂ : counterexampleGraph₂.Adj 2 4 := by decide
  have hcore₁ : (2 : Fin 5) ∈ core counterexampleGraph₁ counterexampleWeight := by
    rw [mem_core_iff]
    intro v hv
    rw [mem_leafSet_iff, isLeaf_counterexampleGraph₁_iff] at hv
    subst hv
    refine ⟨Walk.cons h20₁ Walk.nil, ?_, Or.inr ?_⟩
    · simp
    · rw [isWeightedNonincreasing_cons_iff]
      refine ⟨?_, isWeightedNonincreasing_nil _ _⟩
      norm_num [counterexampleWeight]
  have hcore₂ : (2 : Fin 5) ∈ core counterexampleGraph₂ counterexampleWeight := by
    rw [mem_core_iff]
    intro v hv
    rw [mem_leafSet_iff, isLeaf_counterexampleGraph₂_iff] at hv
    rcases hv with rfl | rfl
    · refine ⟨Walk.cons h20₂ Walk.nil, ?_, Or.inr ?_⟩
      · simp
      · rw [isWeightedNonincreasing_cons_iff]
        refine ⟨?_, isWeightedNonincreasing_nil _ _⟩
        norm_num [counterexampleWeight]
    · refine ⟨Walk.cons h24₂ Walk.nil, ?_, Or.inl ?_⟩
      · simp
      · rw [isWeightedNondecreasing_cons_iff]
        refine ⟨?_, isWeightedNondecreasing_nil _ _⟩
        norm_num [counterexampleWeight]
  refine ⟨⟨⟨0, h0_leaf₁⟩, ⟨2, hcore₁⟩⟩, ⟨⟨0, h0_leaf₂⟩, ⟨2, hcore₂⟩⟩,
    ⟨0, h0_inter⟩, ⟨0, h0_union⟩, ⟨hcore₁, hcore₂⟩, ?_⟩
  rw [isStarConvex_iff, core_counterexampleGraph_inter_eq_empty]
  simp

/-- **Proposition 2.2(ii)** (`\Prp{1}(ii)`, line 161): There exist star-convex graphs $G_1, G_2$
with non-empty $C(G_1) \cap C(G_2)$, non-empty $V_\ell(G_1 \cap G_2)$, and non-empty
$V_\ell(G_1 \cup G_2)$ such that $G_1 \cap G_2$ is not star-convex. -/
theorem prop2_2_ii :
    ∃ (G₁ G₂ : SimpleGraph (Fin 5)) (w : Fin 5 → ℝ),
      IsStarConvex G₁ w ∧ IsStarConvex G₂ w ∧
      (G₁ ⊓ G₂).leafSet.Nonempty ∧ (G₁ ⊔ G₂).leafSet.Nonempty ∧
      (core G₁ w ∩ core G₂ w).Nonempty ∧ ¬ IsStarConvex (G₁ ⊓ G₂) w := by
  obtain ⟨h₁, h₂, hli, hlu, hc, hnot⟩ := prop2_2_ii_counterexample
  exact ⟨counterexampleGraph₁, counterexampleGraph₂, counterexampleWeight,
    h₁, h₂, hli, hlu, ⟨2, hc⟩, hnot⟩

end SubgraphAndLattice

section LeafCoreAndRepairedProp2

variable {V α : Type*} [LinearOrder α]

/-- **Counterexample to Proposition 2.3** (`\Prp{2}`, line 205): On the 4-vertex star graph
`starGraph (0 : Fin 4)` with weights `w = ![1, 1, 2, 0]`, the leaf $u = 1$ lies in
$C(T) \cap V_\ell(T)$, yet the path to leaf $2$ has weights $(1, 1, 2)$ (strictly non-decreasing,
not non-increasing) while the path to leaf $3$ has weights $(1, 1, 0)$ (strictly non-increasing,
not non-decreasing). -/
theorem prop2_3_counterexample :
    let T : SimpleGraph (Fin 4) := starGraph (0 : Fin 4)
    let w : Fin 4 → ℝ := ![1, 1, 2, 0]
    T.IsTree ∧
      IsStarConvex T w ∧
      (1 : Fin 4) ∈ core T w ∩ T.leafSet ∧
      (2 : Fin 4) ∈ T.leafSet ∧
      (3 : Fin 4) ∈ T.leafSet ∧
      (∃ (p₂ : T.Walk 1 2) (p₃ : T.Walk 1 3),
        p₂.IsPath ∧ p₃.IsPath ∧
        IsWeightedNondecreasing w p₂ ∧ ¬ IsWeightedNonincreasing w p₂ ∧
        IsWeightedNonincreasing w p₃ ∧ ¬ IsWeightedNondecreasing w p₃) := by
  intro T w
  have hT : T.IsTree := isTree_starGraph 0
  have hadj₁ : T.Adj 1 0 := by simp [T]
  have hadj₂ : T.Adj 0 2 := by simp [T]
  have hadj₃ : T.Adj 0 3 := by simp [T]
  have hleaf_iff : ∀ v : Fin 4, T.IsLeaf v ↔ v ≠ 0 := by
    intro v
    rw [isLeaf_iff]
    fin_cases v
    · simp only [T, starGraph_adj, Fin.zero_eta, Fin.isValue, ne_eq, not_true_eq_false, iff_false]
      intro ⟨w, _, huniq⟩
      have h1 : (1 : Fin 4) = w := huniq 1 (by decide)
      have h2 : (2 : Fin 4) = w := huniq 2 (by decide)
      exact absurd (h1.trans h2.symm) (by decide)
    · simp only [T, starGraph_adj, Fin.mk_one, Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true,
        iff_true]
      exact ⟨0, by decide, fun _ hw ↦ hw.2.resolve_left False.elim⟩
    · simp only [T, starGraph_adj, Fin.reduceFinMk, Fin.isValue, ne_eq, Fin.reduceEq,
        not_false_eq_true, iff_true]
      exact ⟨0, by decide, fun _ hw ↦ hw.2.resolve_left False.elim⟩
    · simp only [T, starGraph_adj, Fin.reduceFinMk, Fin.isValue, ne_eq, Fin.reduceEq,
        not_false_eq_true, iff_true]
      exact ⟨0, by decide, fun _ hw ↦ hw.2.resolve_left False.elim⟩
  have h1_leaf : (1 : Fin 4) ∈ T.leafSet := by rw [mem_leafSet_iff, hleaf_iff]; decide
  have h2_leaf : (2 : Fin 4) ∈ T.leafSet := by rw [mem_leafSet_iff, hleaf_iff]; decide
  have h3_leaf : (3 : Fin 4) ∈ T.leafSet := by rw [mem_leafSet_iff, hleaf_iff]; decide
  let p₂ : T.Walk 1 2 := Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
  let p₃ : T.Walk 1 3 := Walk.cons hadj₁ (Walk.cons hadj₃ Walk.nil)
  have hp₂_path : p₂.IsPath := by simp [p₂]
  have hp₃_path : p₃.IsPath := by simp [p₃]
  have hp₂_inc : IsWeightedNondecreasing w p₂ := by
    simp only [p₂, isWeightedNondecreasing_cons_iff]
    refine ⟨?_, ?_, isWeightedNondecreasing_nil _ _⟩ <;> norm_num [w]
  have hp₂_not_dec : ¬ IsWeightedNonincreasing w p₂ := by
    simp only [p₂, isWeightedNonincreasing_cons_iff]
    norm_num [w]
  have hp₃_dec : IsWeightedNonincreasing w p₃ := by
    simp only [p₃, isWeightedNonincreasing_cons_iff]
    refine ⟨?_, ?_, isWeightedNonincreasing_nil _ _⟩ <;> norm_num [w]
  have hp₃_not_inc : ¬ IsWeightedNondecreasing w p₃ := by
    simp only [p₃, isWeightedNondecreasing_cons_iff]
    norm_num [w]
  have h1_core : (1 : Fin 4) ∈ core T w := by
    rw [mem_core_iff]
    intro v hv
    rw [mem_leafSet_iff, hleaf_iff] at hv
    fin_cases v
    · contradiction
    · exact ⟨Walk.nil, Walk.IsPath.nil, isWeightedMonotoneWalk_nil w 1⟩
    · exact ⟨p₂, hp₂_path, Or.inl hp₂_inc⟩
    · exact ⟨p₃, hp₃_path, Or.inr hp₃_dec⟩
  exact ⟨hT, ⟨⟨1, h1_leaf⟩, ⟨1, h1_core⟩⟩, ⟨h1_core, h1_leaf⟩, h2_leaf, h3_leaf,
    ⟨p₂, p₃, hp₂_path, hp₃_path, hp₂_inc, hp₂_not_dec, hp₃_dec, hp₃_not_inc⟩⟩

/-- In a tree `T`, if `u` is a leaf with unique neighbor `v₁`, then for every `v ≠ u` the
unique path `hT.uniquePath u v` begins with the edge `u — v₁`. -/
lemma IsTree.uniquePath_eq_cons_of_isLeaf {T : SimpleGraph V} (hT : T.IsTree) {u v₁ v : V}
    (hu : T.IsLeaf u) (hadj : T.Adj u v₁) (hne : u ≠ v) :
    hT.uniquePath u v = Walk.cons hadj (hT.uniquePath v₁ v) := by
  have hp := hT.uniquePath_isPath u v
  cases h : hT.uniquePath u v with
  | nil => exact absurd rfl hne
  | @cons _ z _ huz q =>
    have hz : z = v₁ := hu.eq_of_adj huz hadj
    subst hz
    rw [h] at hp
    have hq : q.IsPath := hp.of_cons
    rw [hT.uniquePath_eq_of_isPath hq]

/-- **Sharp repair of Proposition 2.3 (strict first step)**: Let $T$ be a tree and
$u \in C(T) \cap V_\ell(T)$ with unique neighbor $v_1$. Whenever $w(u) \ne w(v_1)$, every leaf
$v \in V_\ell(T)$ has the same weighted monotonicity along the unique path from $u$ to $v$:
non-decreasing if $w(u) < w(v_1)$, and non-increasing if $w(v_1) < w(u)$. -/
theorem prop2_same_monotonicity_of_ne {T : SimpleGraph V} (hT : T.IsTree) {w : V → α}
    {u v₁ : V} (hu : u ∈ core T w ∩ T.leafSet) (hadj : T.Adj u v₁) (hne : w u ≠ w v₁) :
    (w u < w v₁ ∧ ∀ v ∈ T.leafSet, IsWeightedNondecreasing w (hT.uniquePath u v) ∧
      (v ≠ u → ¬ IsWeightedNonincreasing w (hT.uniquePath u v))) ∨
    (w v₁ < w u ∧ ∀ v ∈ T.leafSet, IsWeightedNonincreasing w (hT.uniquePath u v) ∧
      (v ≠ u → ¬ IsWeightedNondecreasing w (hT.uniquePath u v))) := by
  obtain ⟨hcore, hleaf⟩ := hu
  rw [mem_leafSet_iff] at hleaf
  rw [mem_core_iff] at hcore
  have hpath_mon : ∀ v ∈ T.leafSet, IsWeightedMonotoneWalk w (hT.uniquePath u v) := by
    intro v hv
    obtain ⟨p, hp, hmon⟩ := hcore v hv
    rwa [hT.uniquePath_eq_of_isPath hp] at hmon
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    refine ⟨hlt, fun v hv ↦ ?_⟩
    by_cases hvu : v = u
    · subst hvu
      rw [hT.uniquePath_self]
      exact ⟨isWeightedNondecreasing_nil w v, fun h ↦ absurd rfl h⟩
    · have hcons := IsTree.uniquePath_eq_cons_of_isLeaf hT hleaf hadj (Ne.symm hvu)
      have hmon := hpath_mon v hv
      rw [hcons, isWeightedMonotoneWalk_iff, isWeightedNondecreasing_cons_iff,
        isWeightedNonincreasing_cons_iff] at hmon
      rcases hmon with hinc | hdec
      · refine ⟨?_, ?_⟩
        · rw [hcons, isWeightedNondecreasing_cons_iff]; exact hinc
        · rw [hcons, isWeightedNonincreasing_cons_iff]; exact fun _ h' ↦ not_le_of_gt hlt h'.1
      · exact absurd hdec.1 (not_le_of_gt hlt)
  · right
    refine ⟨hgt, fun v hv ↦ ?_⟩
    by_cases hvu : v = u
    · subst hvu
      rw [hT.uniquePath_self]
      exact ⟨isWeightedNonincreasing_nil w v, fun h ↦ absurd rfl h⟩
    · have hcons := IsTree.uniquePath_eq_cons_of_isLeaf hT hleaf hadj (Ne.symm hvu)
      have hmon := hpath_mon v hv
      rw [hcons, isWeightedMonotoneWalk_iff, isWeightedNondecreasing_cons_iff,
        isWeightedNonincreasing_cons_iff] at hmon
      rcases hmon with hinc | hdec
      · exact absurd hinc.1 (not_le_of_gt hgt)
      · refine ⟨?_, ?_⟩
        · rw [hcons, isWeightedNonincreasing_cons_iff]; exact hdec
        · rw [hcons, isWeightedNondecreasing_cons_iff]; exact fun _ h' ↦ not_le_of_gt hgt h'.1

/-- **Full trichotomy repair of Proposition 2.3**: For any tree $T$, any
$u \in C(T) \cap V_\ell(T)$, and its unique neighbor $v_1$, either $w(u) < w(v_1)$ (all paths to
leaves are non-decreasing), $w(v_1) < w(u)$ (all paths to leaves are non-increasing), or
$w(u) = w(v_1)$, in which case $v_1 \in C(T)$ as well and the monotonicity of the path from $u$
to any leaf $v$ is determined by comparing $w(u)$ and $w(v)$. -/
theorem prop2_repaired_trichotomy {T : SimpleGraph V} (hT : T.IsTree) {w : V → α}
    {u v₁ : V} (hu : u ∈ core T w ∩ T.leafSet) (hadj : T.Adj u v₁) :
    (w u < w v₁ ∧ ∀ v ∈ T.leafSet, IsWeightedNondecreasing w (hT.uniquePath u v)) ∨
    (w v₁ < w u ∧ ∀ v ∈ T.leafSet, IsWeightedNonincreasing w (hT.uniquePath u v)) ∨
    (w u = w v₁ ∧ v₁ ∈ core T w ∧
      ∀ v ∈ T.leafSet,
        (w u ≤ w v → IsWeightedNondecreasing w (hT.uniquePath u v)) ∧
        (w v ≤ w u → IsWeightedNonincreasing w (hT.uniquePath u v))) := by
  by_cases hne : w u ≠ w v₁
  · rcases prop2_same_monotonicity_of_ne hT hu hadj hne with ⟨hlt, h⟩ | ⟨hgt, h⟩
    · exact Or.inl ⟨hlt, fun v hv ↦ (h v hv).1⟩
    · exact Or.inr (Or.inl ⟨hgt, fun v hv ↦ (h v hv).1⟩)
  · push Not at hne
    right; right
    obtain ⟨hcore, hleaf⟩ := hu
    rw [mem_leafSet_iff] at hleaf
    rw [mem_core_iff] at hcore
    have hv₁_core : v₁ ∈ core T w := by
      rw [mem_core_iff]
      intro v hv
      by_cases hvu : v = u
      · subst hvu
        refine ⟨Walk.cons hadj.symm Walk.nil, ?_, Or.inl ?_⟩
        · simp [T.ne_of_adj hadj.symm]
        · rw [isWeightedNondecreasing_cons_iff]
          exact ⟨le_of_eq hne.symm, isWeightedNondecreasing_nil w v⟩
      · obtain ⟨p, hp, hmon⟩ := hcore v hv
        rw [hT.uniquePath_eq_of_isPath hp] at hmon
        rw [IsTree.uniquePath_eq_cons_of_isLeaf hT hleaf hadj (Ne.symm hvu),
          isWeightedMonotoneWalk_iff, isWeightedNondecreasing_cons_iff,
          isWeightedNonincreasing_cons_iff] at hmon
        refine ⟨hT.uniquePath v₁ v, hT.uniquePath_isPath v₁ v, ?_⟩
        rcases hmon with ⟨_, hinc⟩ | ⟨_, hdec⟩
        · exact Or.inl hinc
        · exact Or.inr hdec
    refine ⟨hne, hv₁_core, fun v hv ↦ ?_⟩
    obtain ⟨p, hp, hmon⟩ := hcore v hv
    rw [hT.uniquePath_eq_of_isPath hp] at hmon
    refine ⟨fun huv ↦ ?_, fun hvu_le ↦ ?_⟩
    · rcases hmon with hinc | hdec
      · exact hinc
      · have huv_eq : w u = w v :=
          le_antisymm huv (hdec.mem_support_bounds (Walk.end_mem_support _)).2
        rw [isWeightedNondecreasing_iff, List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.length_map] at hi hj
        simp only [List.getElem_map]
        have hi_mem : (hT.uniquePath u v).support[i] ∈ (hT.uniquePath u v).support :=
          List.getElem_mem hi
        have hj_mem : (hT.uniquePath u v).support[j] ∈ (hT.uniquePath u v).support :=
          List.getElem_mem hj
        have hwi : w ((hT.uniquePath u v).support[i]) = w u :=
          le_antisymm (hdec.mem_support_bounds hi_mem).2
            (huv_eq ▸ (hdec.mem_support_bounds hi_mem).1)
        have hwj : w ((hT.uniquePath u v).support[j]) = w u :=
          le_antisymm (hdec.mem_support_bounds hj_mem).2
            (huv_eq ▸ (hdec.mem_support_bounds hj_mem).1)
        rw [hwi, hwj]
    · rcases hmon with hinc | hdec
      · have huv_eq : w u = w v :=
          le_antisymm (hinc.mem_support_bounds (Walk.end_mem_support _)).1 hvu_le
        rw [isWeightedNonincreasing_iff, List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.length_map] at hi hj
        simp only [List.getElem_map, ge_iff_le]
        have hi_mem : (hT.uniquePath u v).support[i] ∈ (hT.uniquePath u v).support :=
          List.getElem_mem hi
        have hj_mem : (hT.uniquePath u v).support[j] ∈ (hT.uniquePath u v).support :=
          List.getElem_mem hj
        have hwi : w ((hT.uniquePath u v).support[i]) = w u :=
          le_antisymm (huv_eq ▸ (hinc.mem_support_bounds hi_mem).2)
            (hinc.mem_support_bounds hi_mem).1
        have hwj : w ((hT.uniquePath u v).support[j]) = w u :=
          le_antisymm (huv_eq ▸ (hinc.mem_support_bounds hj_mem).2)
            (hinc.mem_support_bounds hj_mem).1
        rw [hwi, hwj]
      · exact hdec

end LeafCoreAndRepairedProp2

section ExtremalWeightsOnTrees

variable {V α : Type*} [LinearOrder α]

/-- On a finite tree `T` with at least one leaf, for any vertices `u` and `x`, there exists a
leaf `v ∈ T.leafSet` such that `x` lies on the unique path from `u` to `v`. -/
theorem IsTree.exists_leaf_mem_uniquePath_support [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hleaf : T.leafSet.Nonempty) (u x : V) :
    ∃ v ∈ T.leafSet, x ∈ (hT.uniquePath u v).support := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter fun y ↦ x ∈ (hT.uniquePath u y).support
  have hxS : x ∈ S := by
    simp [S, Walk.end_mem_support]
  obtain ⟨v, hvS, hvmax⟩ :=
    Finset.exists_max_image S (fun y ↦ (hT.uniquePath u y).length) ⟨x, hxS⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
  refine ⟨v, ?_, hvS⟩
  rw [mem_leafSet_iff]
  by_contra hnotleaf
  obtain ⟨v₀, hv₀⟩ := hleaf
  rw [mem_leafSet_iff, isLeaf_iff] at hv₀
  obtain ⟨w₀, hadj₀, _⟩ := hv₀
  have hdeg1 : ∃ z₁, T.Adj v z₁ := by
    by_cases hvv₀ : v = v₀
    · exact ⟨w₀, hvv₀ ▸ hadj₀⟩
    · obtain ⟨q⟩ := hT.connected v v₀
      cases q with
      | nil => exact absurd rfl hvv₀
      | @cons _ z₁ _ h _ => exact ⟨z₁, h⟩
  obtain ⟨z₁, hadj₁⟩ := hdeg1
  have hdeg2 : ∃ z₂, T.Adj v z₂ ∧ z₂ ≠ z₁ := by
    by_contra hno
    push Not at hno
    exact hnotleaf (isLeaf_iff.mpr ⟨z₁, hadj₁, fun y hy ↦ hno y hy⟩)
  obtain ⟨z₂, hadj₂, hz₂ne⟩ := hdeg2
  set p := hT.uniquePath u v
  have hp : p.IsPath := hT.uniquePath_isPath u v
  have hex_z : ∃ z, T.Adj v z ∧ z ≠ p.penultimate := by
    by_cases h1 : z₁ = p.penultimate
    · exact ⟨z₂, hadj₂, fun h2 ↦ hz₂ne (h2.trans h1.symm)⟩
    · exact ⟨z₁, hadj₁, h1⟩
  obtain ⟨z, hadj_z, hz_pen⟩ := hex_z
  have hz_not_supp : z ∉ p.support := fun hmem ↦
    hz_pen (hT.isAcyclic.eq_penultimate_of_adj_end hp hadj_z hmem)
  have hconcat_path : (p.concat hadj_z).IsPath := hp.concat hz_not_supp hadj_z
  have huniq_z : hT.uniquePath u z = p.concat hadj_z :=
    (hT.uniquePath_eq_of_isPath hconcat_path).symm
  have hzS : z ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, huniq_z]
    exact Walk.support_subset_support_concat p hadj_z hvS
  have hle := hvmax z hzS
  rw [huniq_z, Walk.length_concat] at hle
  omega

/-- Finite set of core vertices of a weighted graph `(G, w)` on a finite vertex type. -/
noncomputable def coreFinset [Fintype V] (G : SimpleGraph V) (w : V → α) : Finset V := by
  classical exact Finset.univ.filter (· ∈ core G w)

@[simp] lemma coe_coreFinset [Fintype V] (G : SimpleGraph V) (w : V → α) :
    (coreFinset G w : Set V) = core G w := by
  classical
  ext v
  simp [coreFinset]

@[simp] lemma mem_coreFinset [Fintype V] {G : SimpleGraph V} {w : V → α} {v : V} :
    v ∈ coreFinset G w ↔ v ∈ core G w := by
  classical
  simp [coreFinset]

/-- **Corollary 2.4 (non-decreasing branch, eq. (102))** (`\Cor{3}`, lines 226–229): When
$u \in C(T) \cap V_\ell(T)$ has unique neighbor $v_1$ with $w(u) < w(v_1)$ and $T$ has at least
one other leaf, the maximum weight on $V$ is attained on $V_\ell(T) \setminus \{u\}$ and the
minimum weight on $V$ equals $w(u) = \min_{v \in V_\ell(T)} w(v)$. -/
theorem cor2_4_nondecreasing [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {w : V → α} {u v₁ : V} (hu : u ∈ core T w ∩ T.leafSet) (hadj : T.Adj u v₁)
    (hlt : w u < w v₁) (hV : (Finset.univ : Finset V).Nonempty)
    (hL : T.leafFinset.Nonempty) (hLu : (T.leafFinset.erase u).Nonempty) :
    Finset.univ.sup' hV w = (T.leafFinset.erase u).sup' hLu w ∧
      Finset.univ.inf' hV w = T.leafFinset.inf' hL w ∧
      T.leafFinset.inf' hL w = w u := by
  rcases prop2_same_monotonicity_of_ne hT hu hadj (ne_of_lt hlt) with ⟨_, hinc⟩ | ⟨hgt, _⟩
  · have hleaf_ne : T.leafSet.Nonempty := ⟨u, hu.2⟩
    have hbounds : ∀ x : V, ∃ v ∈ T.leafSet, w u ≤ w x ∧ w x ≤ w v := by
      intro x
      obtain ⟨v, hv, hx⟩ := IsTree.exists_leaf_mem_uniquePath_support hT hleaf_ne u x
      exact ⟨v, hv, (hinc v hv).1.mem_support_bounds hx⟩
    have hsup : Finset.univ.sup' hV w = (T.leafFinset.erase u).sup' hLu w := by
      refine le_antisymm ?_
        (Finset.sup'_le hLu _ fun y _ ↦ Finset.le_sup' w (Finset.mem_univ y))
      refine Finset.sup'_le hV _ fun x _ ↦ ?_
      obtain ⟨v, hv, hux, hxv⟩ := hbounds x
      by_cases hvu : v = u
      · subst v
        obtain ⟨v', hv'⟩ := hLu
        have hv'_mem : v' ∈ T.leafSet ∧ v' ≠ u := by
          simpa [and_comm, mem_leafFinset, mem_leafSet_iff] using hv'
        have huv' : w u ≤ w v' := ((hinc v' hv'_mem.1).1.mem_support_bounds
          (Walk.end_mem_support _)).1
        exact (le_antisymm hxv hux).le.trans (huv'.trans (Finset.le_sup' w hv'))
      · have hv_mem : v ∈ T.leafFinset.erase u := by
          rw [Finset.mem_erase, mem_leafFinset, ← mem_leafSet_iff]
          exact ⟨hvu, hv⟩
        exact hxv.trans (Finset.le_sup' w hv_mem)
    have hmin_eq : T.leafFinset.inf' hL w = w u := by
      refine le_antisymm ?_ ?_
      · have huL : u ∈ T.leafFinset := by
          rw [mem_leafFinset, ← mem_leafSet_iff]; exact hu.2
        exact Finset.inf'_le w huL
      · refine Finset.le_inf' hL _ fun v hv ↦ ?_
        rw [mem_leafFinset, ← mem_leafSet_iff] at hv
        exact ((hinc v hv).1.mem_support_bounds (Walk.end_mem_support _)).1
    have hinf : Finset.univ.inf' hV w = T.leafFinset.inf' hL w := by
      refine le_antisymm
        (Finset.le_inf' hL _ fun y _ ↦ Finset.inf'_le w (Finset.mem_univ y)) ?_
      rw [hmin_eq]
      refine Finset.le_inf' hV _ fun x _ ↦ ?_
      obtain ⟨_, _, hux, _⟩ := hbounds x
      exact hux
    exact ⟨hsup, hinf, hmin_eq⟩
  · exact absurd hgt (not_lt_of_gt hlt)

/-- **Corollary 2.4 (non-increasing branch, eq. (103))** (`\Cor{3}`, lines 230–234): When
$u \in C(T) \cap V_\ell(T)$ has unique neighbor $v_1$ with $w(v_1) < w(u)$ and $T$ has at least
one other leaf, the maximum weight on $V$ equals $w(u) = \max_{v \in V_\ell(T)} w(v)$ and the
minimum weight on $V$ is attained on $V_\ell(T) \setminus \{u\}$. -/
theorem cor2_4_nonincreasing [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {w : V → α} {u v₁ : V} (hu : u ∈ core T w ∩ T.leafSet) (hadj : T.Adj u v₁)
    (hgt : w v₁ < w u) (hV : (Finset.univ : Finset V).Nonempty)
    (hL : T.leafFinset.Nonempty) (hLu : (T.leafFinset.erase u).Nonempty) :
    Finset.univ.sup' hV w = T.leafFinset.sup' hL w ∧
      T.leafFinset.sup' hL w = w u ∧
      Finset.univ.inf' hV w = (T.leafFinset.erase u).inf' hLu w := by
  rcases prop2_same_monotonicity_of_ne hT hu hadj (ne_of_gt hgt) with ⟨hlt, _⟩ | ⟨_, hdec⟩
  · exact absurd hlt (not_lt_of_gt hgt)
  · have hleaf_ne : T.leafSet.Nonempty := ⟨u, hu.2⟩
    have hbounds : ∀ x : V, ∃ v ∈ T.leafSet, w v ≤ w x ∧ w x ≤ w u := by
      intro x
      obtain ⟨v, hv, hx⟩ := IsTree.exists_leaf_mem_uniquePath_support hT hleaf_ne u x
      exact ⟨v, hv, (hdec v hv).1.mem_support_bounds hx⟩
    have hmax_eq : T.leafFinset.sup' hL w = w u := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hL _ fun v hv ↦ ?_
        rw [mem_leafFinset, ← mem_leafSet_iff] at hv
        exact ((hdec v hv).1.mem_support_bounds (Walk.end_mem_support _)).2
      · have huL : u ∈ T.leafFinset := by
          rw [mem_leafFinset, ← mem_leafSet_iff]; exact hu.2
        exact Finset.le_sup' w huL
    have hsup : Finset.univ.sup' hV w = T.leafFinset.sup' hL w := by
      refine le_antisymm ?_
        (Finset.sup'_le hL _ fun y _ ↦ Finset.le_sup' w (Finset.mem_univ y))
      rw [hmax_eq]
      refine Finset.sup'_le hV _ fun x _ ↦ ?_
      obtain ⟨_, _, _, hxu⟩ := hbounds x
      exact hxu
    have hinf : Finset.univ.inf' hV w = (T.leafFinset.erase u).inf' hLu w := by
      refine le_antisymm
        (Finset.le_inf' hLu _ fun y _ ↦ Finset.inf'_le w (Finset.mem_univ y)) ?_
      refine Finset.le_inf' hV _ fun x _ ↦ ?_
      obtain ⟨v, hv, hvx, hxu⟩ := hbounds x
      by_cases hvu : v = u
      · subst v
        obtain ⟨v', hv'⟩ := hLu
        have hv'_mem : v' ∈ T.leafSet ∧ v' ≠ u := by
          simpa [and_comm, mem_leafFinset, mem_leafSet_iff] using hv'
        have hv'u : w v' ≤ w u := ((hdec v' hv'_mem.1).1.mem_support_bounds
          (Walk.end_mem_support _)).2
        exact (Finset.inf'_le w hv').trans (hv'u.trans (le_antisymm hvx hxu).le)
      · have hv_mem : v ∈ T.leafFinset.erase u := by
          rw [Finset.mem_erase, mem_leafFinset, ← mem_leafSet_iff]
          exact ⟨hvu, hv⟩
        exact (Finset.inf'_le w hv_mem).trans hvx
    exact ⟨hsup, hmax_eq, hinf⟩

/-- **Proposition 2.5** (`\Prp{4410}`, lines 238–246): Let $T(V, E, w)$ be a finite star-convex
tree. Then the maximum and minimum vertex weights over $V$ are attained on $V_\ell(T) \cup C(T)$:
$$\max_{v \in V} w(v) = \max_{v \in V_\ell(T) \cup C(T)} w(v) \qquad\text{and}\qquad
  \min_{v \in V} w(v) = \min_{v \in V_\ell(T) \cup C(T)} w(v).$$ -/
theorem prop2_5 [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) {w : V → α}
    (hsc : IsStarConvex T w) (hV : (Finset.univ : Finset V).Nonempty)
    (hLC : (T.leafFinset ∪ coreFinset T w).Nonempty) :
    Finset.univ.sup' hV w = (T.leafFinset ∪ coreFinset T w).sup' hLC w ∧
      Finset.univ.inf' hV w = (T.leafFinset ∪ coreFinset T w).inf' hLC w := by
  obtain ⟨hleaf, u, hcore⟩ := hsc
  have hu_mem : u ∈ T.leafFinset ∪ coreFinset T w :=
    Finset.mem_union_right _ (mem_coreFinset.mpr hcore)
  refine ⟨le_antisymm ?_
      (Finset.sup'_le hLC _ fun y _ ↦ Finset.le_sup' w (Finset.mem_univ y)),
    le_antisymm
      (Finset.le_inf' hLC _ fun y _ ↦ Finset.inf'_le w (Finset.mem_univ y)) ?_⟩
  · refine Finset.sup'_le hV _ fun x _ ↦ ?_
    obtain ⟨v, hv, hx⟩ := IsTree.exists_leaf_mem_uniquePath_support hT hleaf u x
    obtain ⟨p, hp, hmon⟩ := hcore v hv
    rw [hT.uniquePath_eq_of_isPath hp] at hmon
    have hv_mem : v ∈ T.leafFinset ∪ coreFinset T w := by
      refine Finset.mem_union_left _ ?_
      rw [mem_leafFinset, ← mem_leafSet_iff]
      exact hv
    rcases hmon.mem_support_bounds hx with ⟨_, hxv⟩ | ⟨_, hxu⟩
    · exact hxv.trans (Finset.le_sup' w hv_mem)
    · exact hxu.trans (Finset.le_sup' w hu_mem)
  · refine Finset.le_inf' hV _ fun x _ ↦ ?_
    obtain ⟨v, hv, hx⟩ := IsTree.exists_leaf_mem_uniquePath_support hT hleaf u x
    obtain ⟨p, hp, hmon⟩ := hcore v hv
    rw [hT.uniquePath_eq_of_isPath hp] at hmon
    have hv_mem : v ∈ T.leafFinset ∪ coreFinset T w := by
      refine Finset.mem_union_left _ ?_
      rw [mem_leafFinset, ← mem_leafSet_iff]
      exact hv
    rcases hmon.mem_support_bounds hx with ⟨hux, _⟩ | ⟨hvx, _⟩
    · exact (Finset.inf'_le w hu_mem).trans hux
    · exact (Finset.inf'_le w hv_mem).trans hvx

/-- **Corollary 2.4** (`\Cor{3}`, lines 218–236): Let $T(V, E, w)$ be a finite star-convex tree
such that $C(T) \cap V_\ell(T)$ is non-empty. Then
$$\max_{v \in V} w(v) = \max_{v \in V_\ell(T) \cup C(T)} w(v) \qquad\text{and}\qquad
  \min_{v \in V} w(v) = \min_{v \in V_\ell(T) \cup C(T)} w(v).$$ -/
theorem cor2_4 [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) {w : V → α}
    (hsc : IsStarConvex T w) (_hinter : (core T w ∩ T.leafSet).Nonempty)
    (hV : (Finset.univ : Finset V).Nonempty)
    (hLC : (T.leafFinset ∪ coreFinset T w).Nonempty) :
    Finset.univ.sup' hV w = (T.leafFinset ∪ coreFinset T w).sup' hLC w ∧
      Finset.univ.inf' hV w = (T.leafFinset ∪ coreFinset T w).inf' hLC w :=
  prop2_5 hT hsc hV hLC

end ExtremalWeightsOnTrees

end Papers.arxiv_2604_20900
