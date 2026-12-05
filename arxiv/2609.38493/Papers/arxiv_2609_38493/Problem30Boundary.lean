module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Dunkelberg, "One and Seven-Eighths
   Divisibility Problems of Propp", arXiv:2609.38493, https://arxiv.org/abs/2609.38493. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedMatching.Basic
public import Papers.arxiv_2609_38493.Defs
public import Papers.arxiv_2609_38493.Problem30DivThree

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_38493.MatchingPeeling

/-!
# Problem 30: Boundary Decomposition and Divisibility by Three for $T_n$

This module completes Section 2 (`\label{three}` and its general subgraph corollary) of Dunkelberg's
*One and Seven-Eighths Divisibility Problems of Propp* (`arXiv:2609.38493`), formalizing the
boundary-crossing perfect-matching decomposition identity, the general attached-$V_n$ divisibility
corollary, `3`-divisibility of $\mathrm{M}(T_n)$ for $n \ge 1$, and a concrete 14-vertex
counterexample to the unedited boundary sum formula.

## Main declarations

1. **Repaired boundary decomposition identity**:
   - `BoundaryComplementVertex`, `boundaryComplementGraph`, `boundaryComplementGraph_adj`,
     `instDecidableRelBoundaryComplementGraphAdj`: complement graph $G \setminus (H \setminus S)$
     with edges internal to the boundary subset $S$ removed.
   - `perfectMatchingCount_eq_sum_boundary_sdiff`: exact partition identity equating
     `G.perfectMatchingCount` to `∑ S ∈ B.powerset` of the product of the induced count on
     `H \ S` and the count on `boundaryComplementGraph G H S`.
2. **General attached-$V_n$ corollary and Theorem `\label{three}`**:
   - `three_dvd_of_topThreeRowsGraph_attached`: if $H \subseteq V(G)$ is isomorphic to $V_n$ and
     every crossing edge meets $H$ on $\{\varphi(x_1), \dots, \varphi(x_n)\}$, then
     `3 ∣ G.perfectMatchingCount`.
   - `isoscelesTriangleGraph_three_dvd`: `3 ∣ (isoscelesTriangleGraph n).perfectMatchingCount` for
     all `n ≥ 1`.
3. **Counterexample to the unedited boundary sum formula**:
   - `CounterexampleVertex`, `counterexampleBoundaryGraph`, `uneditedBoundarySum`: 14-vertex graph
     consisting of $V_3$ with an edge from `x_3` to a $K_2$ pendant (`18` matchings vs. `24` in the
     unedited formula).
   - `counterexampleBoundaryGraph_perfectMatchingCount`,
     `counterexampleBoundaryGraph_unedited_sum`, `counterexampleBoundaryGraph_ne`.

## Source correspondence

- `arXiv:2609.38493`, Section 2 (`oneandseveneights.tex`, lines 237–257):
  - Theorem `\label{three}` (lines 237–245): `isoscelesTriangleGraph_three_dvd`.
  - Corollary (lines 249–257): `three_dvd_of_topThreeRowsGraph_attached`.

## Formalization Notes

- Section 2 (`oneandseveneights.tex`, lines 243 and 255): the boundary-sum equations write
  $\mathrm{M}(G \setminus (H \setminus S))$ for the second factor without deleting edges internal
  to $S$. When $G$ has edges between boundary vertices in $S$, matchings that pair two vertices of
  $S$ inside $H$ are double-counted in the unedited sum (once in the $S = \emptyset$ term and
  again when those vertices are placed in $S$). Deleting edges with both endpoints in $S$
  (`boundaryComplementGraph`) repairs the identity (`perfectMatchingCount_eq_sum_boundary_sdiff`)
  and preserves both Theorem `\label{three}` and the Corollary. The 14-vertex graph
  `counterexampleBoundaryGraph` (a copy of $V_3$ with a $K_2$ attached to `x_3`) has `18` perfect
  matchings whereas `uneditedBoundarySum` evaluates to `24` (`counterexampleBoundaryGraph_ne`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2609_38493

private lemma iso_perfectMatchingCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.perfectMatchingCount = H.perfectMatchingCount := by
  rw [SimpleGraph.perfectMatchingCount_def, SimpleGraph.perfectMatchingCount_def,
    Fintype.card_congr e.toEquiv]
  split_ifs
  · exact e.edgeMatchingCount_eq _
  · rfl

/-! ### 1. Repaired Boundary Decomposition Identity -/

section BoundaryDecomposition

/-- Vertex subtype for the boundary complement graph `G \ (H \ S)`, consisting of vertices `v`
with `v ∉ H ∨ v ∈ S`. -/
abbrev BoundaryComplementVertex {V : Type*} (H : Set V) (S : Finset V) : Type _ :=
  {v : V // v ∉ H ∨ v ∈ S}

/-- The boundary complement graph `G \ (H \ S)` with all edges having both endpoints in `S`
deleted (`¬ (u.1 ∈ S ∧ v.1 ∈ S)`). -/
def boundaryComplementGraph {V : Type*} (G : SimpleGraph V) (H : Set V)
    (S : Finset V) : SimpleGraph (BoundaryComplementVertex H S) where
  Adj u v := G.Adj u.1 v.1 ∧ ¬ (u.1 ∈ S ∧ v.1 ∈ S)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨hv, hu⟩ ↦ h.2 ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency characterization for `boundaryComplementGraph`. -/
@[simp, grind =]
theorem boundaryComplementGraph_adj {V : Type*} (G : SimpleGraph V) (H : Set V)
    (S : Finset V) (u v : BoundaryComplementVertex H S) :
    (boundaryComplementGraph G H S).Adj u v ↔ G.Adj u.1 v.1 ∧ ¬ (u.1 ∈ S ∧ v.1 ∈ S) :=
  Iff.rfl

/-- Decidable adjacency instance for `boundaryComplementGraph`. -/
instance instDecidableRelBoundaryComplementGraphAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Set V) (S : Finset V) :
    DecidableRel (boundaryComplementGraph G H S).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u.1 v.1 ∧ ¬ (u.1 ∈ S ∧ v.1 ∈ S)))

private lemma card_valid_eq_perfectMatchingCount' {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    [inst : Fintype {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)}] :
    @Fintype.card {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)} inst =
      G.perfectMatchingCount := by
  classical
  have hgen := SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount G (R := ℕ)
  rw [Nat.cast_id] at hgen
  rw [← hgen, WeightedGraph.EdgeWeight.matchingGenFun_def]
  have hwt (μ : TauCeti.PerfectMatching V) :
      (G.toEdgeWeight ℕ).matchingWeight μ = if ∀ v, G.Adj v (μ.val v) then 1 else 0 := by
    rw [WeightedGraph.EdgeWeight.matchingWeight_def]
    split_ifs with h
    · refine Finset.prod_eq_one fun e he ↦ ?_
      obtain ⟨v, rfl⟩ := (μ.mem_edgeFinset_iff e).mp he
      simp [h v]
    · push Not at h
      obtain ⟨v, hv⟩ := h
      exact Finset.prod_eq_zero (μ.self_mem_edgeFinset v) (by simp [hv])
  simp_rw [hwt, Finset.sum_boole, Nat.cast_id]
  convert Fintype.card_subtype (fun μ : TauCeti.PerfectMatching V ↦ ∀ v, G.Adj v (μ.val v))

private def boundarySetOf {V : Type*} (H : Set V) [DecidablePred (· ∈ H)] (B : Finset V)
    (μ : TauCeti.PerfectMatching V) : {S : Finset V // S ∈ B.powerset} :=
  ⟨B.filter fun b ↦ μ.val b ∉ H, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

private lemma boundary_in_notS {V : Type*} (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B)
    (μ : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)}) {v : V}
    (hvH : v ∈ H) (hvS : v ∉ (boundarySetOf H B μ.1).1) :
    μ.1.val v ∈ H ∧ μ.1.val v ∉ (boundarySetOf H B μ.1).1 := by
  have hmvH : μ.1.val v ∈ H := by
    by_contra hnot
    exact hvS (Finset.mem_filter.mpr ⟨hcross v (μ.1.val v) hvH hnot (μ.2 v), hnot⟩)
  refine ⟨hmvH, fun hmvS ↦ ?_⟩
  have hback : μ.1.val (μ.1.val v) ∉ H := (Finset.mem_filter.mp hmvS).2
  rw [μ.1.apply_apply] at hback
  exact hback hvH

private lemma boundary_out_orS {V : Type*} (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B)
    (μ : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)}) {v : V}
    (hv : v ∉ H ∨ v ∈ (boundarySetOf H B μ.1).1) :
    μ.1.val v ∉ H ∨ μ.1.val v ∈ (boundarySetOf H B μ.1).1 := by
  rcases hv with hvNotH | hvS
  · by_cases hmvH : μ.1.val v ∈ H
    · refine Or.inr (Finset.mem_filter.mpr
        ⟨hcross (μ.1.val v) v hmvH hvNotH (μ.2 v).symm, ?_⟩)
      rw [μ.1.apply_apply]
      exact hvNotH
    · exact Or.inl hmvH
  · exact Or.inl (Finset.mem_filter.mp hvS).2

private def boundaryDecompInlFun {V : Type*} (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B)
    (μ : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)})
    (v : {v : V // v ∈ H ∧ v ∉ (boundarySetOf H B μ.1).1}) :
    {v : V // v ∈ H ∧ v ∉ (boundarySetOf H B μ.1).1} :=
  ⟨μ.1.val v.1, boundary_in_notS G H B hcross μ v.2.1 v.2.2⟩

private lemma boundaryDecompInlFun_inv {V : Type*} (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B)
    (μ : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)}) :
    Function.Involutive (boundaryDecompInlFun G H B hcross μ) :=
  fun v ↦ Subtype.ext (μ.1.apply_apply v.1)

private lemma boundaryDecompInlFun_ne {V : Type*} (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B)
    (μ : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)})
    (v : {v : V // v ∈ H ∧ v ∉ (boundarySetOf H B μ.1).1}) :
    boundaryDecompInlFun G H B hcross μ v ≠ v :=
  fun hv ↦ μ.1.apply_ne v.1 (congrArg Subtype.val hv)

private def boundaryDecompInl {V : Type*} (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B)
    (μ : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)}) :
    {μ₁ : TauCeti.PerfectMatching {v : V // v ∈ H ∧ v ∉ (boundarySetOf H B μ.1).1} //
      ∀ v, (G.induce {v : V | v ∈ H ∧ v ∉ (boundarySetOf H B μ.1).1}).Adj v (μ₁.val v)} :=
  ⟨TauCeti.PerfectMatching.ofInvolutive
      (boundaryDecompInlFun_inv G H B hcross μ)
      (boundaryDecompInlFun_ne G H B hcross μ),
    fun v ↦ by
      change G.Adj v.1 ((TauCeti.PerfectMatching.ofInvolutive
        (boundaryDecompInlFun_inv G H B hcross μ)
        (boundaryDecompInlFun_ne G H B hcross μ)).val v).1
      rw [TauCeti.PerfectMatching.ofInvolutive_apply]
      exact μ.2 v.1⟩

private def boundaryDecompInrFun {V : Type*} (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B)
    (μ : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)})
    (v : BoundaryComplementVertex H (boundarySetOf H B μ.1).1) :
    BoundaryComplementVertex H (boundarySetOf H B μ.1).1 :=
  ⟨μ.1.val v.1, boundary_out_orS G H B hcross μ v.2⟩

private lemma boundaryDecompInrFun_inv {V : Type*} (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B)
    (μ : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)}) :
    Function.Involutive (boundaryDecompInrFun G H B hcross μ) :=
  fun v ↦ Subtype.ext (μ.1.apply_apply v.1)

private lemma boundaryDecompInrFun_ne {V : Type*} (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B)
    (μ : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)})
    (v : BoundaryComplementVertex H (boundarySetOf H B μ.1).1) :
    boundaryDecompInrFun G H B hcross μ v ≠ v :=
  fun hv ↦ μ.1.apply_ne v.1 (congrArg Subtype.val hv)

private def boundaryDecompInr {V : Type*} (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V) (hBH : ∀ b ∈ B, b ∈ H)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B)
    (μ : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)}) :
    {μ₂ : TauCeti.PerfectMatching (BoundaryComplementVertex H (boundarySetOf H B μ.1).1) //
      ∀ v, (boundaryComplementGraph G H (boundarySetOf H B μ.1).1).Adj v (μ₂.val v)} :=
  ⟨TauCeti.PerfectMatching.ofInvolutive
      (boundaryDecompInrFun_inv G H B hcross μ)
      (boundaryDecompInrFun_ne G H B hcross μ),
    fun v ↦ by
      change G.Adj v.1 ((TauCeti.PerfectMatching.ofInvolutive
        (boundaryDecompInrFun_inv G H B hcross μ)
        (boundaryDecompInrFun_ne G H B hcross μ)).val v).1 ∧
        ¬ (v.1 ∈ (boundarySetOf H B μ.1).1 ∧
          ((TauCeti.PerfectMatching.ofInvolutive
            (boundaryDecompInrFun_inv G H B hcross μ)
            (boundaryDecompInrFun_ne G H B hcross μ)).val v).1 ∈ (boundarySetOf H B μ.1).1)
      rw [TauCeti.PerfectMatching.ofInvolutive_apply]
      refine ⟨μ.2 v.1, fun ⟨hvS, hmvS⟩ ↦ ?_⟩
      have hmvNotH : μ.1.val v.1 ∉ H := (Finset.mem_filter.mp hvS).2
      have hmvInB : μ.1.val v.1 ∈ B := (Finset.mem_filter.mp hmvS).1
      exact hmvNotH (hBH _ hmvInB)⟩

private lemma boundaryMergeMemOr {V : Type*} (H : Set V) (S : Finset V)
    {v : V} (hv : ¬ (v ∈ H ∧ v ∉ S)) : v ∉ H ∨ v ∈ S := by
  by_cases hvH : v ∈ H
  · right; by_contra hvS; exact hv ⟨hvH, hvS⟩
  · left; exact hvH

private def boundaryMergeFun {V : Type*} [DecidableEq V] (H : Set V)
    [DecidablePred (· ∈ H)] (S : Finset V)
    (μ₁ : TauCeti.PerfectMatching {v : V // v ∈ H ∧ v ∉ S})
    (μ₂ : TauCeti.PerfectMatching (BoundaryComplementVertex H S)) (v : V) : V :=
  if hv : v ∈ H ∧ v ∉ S then (μ₁.val ⟨v, hv⟩).1
  else (μ₂.val ⟨v, boundaryMergeMemOr H S hv⟩).1

private lemma boundaryMergeFun_involutive {V : Type*} [DecidableEq V] (H : Set V)
    [DecidablePred (· ∈ H)] (S : Finset V)
    (μ₁ : TauCeti.PerfectMatching {v : V // v ∈ H ∧ v ∉ S})
    (μ₂ : TauCeti.PerfectMatching (BoundaryComplementVertex H S)) :
    Function.Involutive (boundaryMergeFun H S μ₁ μ₂) := by
  intro v
  dsimp only [boundaryMergeFun]
  by_cases hv : v ∈ H ∧ v ∉ S
  · rw [dite_eq_left hv, dite_eq_left (μ₁.val ⟨v, hv⟩).2]
    exact congrArg Subtype.val (μ₁.apply_apply ⟨v, hv⟩)
  · rw [dite_eq_right hv]
    have hmv : ¬ ((μ₂.val ⟨v, boundaryMergeMemOr H S hv⟩).1 ∈ H ∧
        (μ₂.val ⟨v, boundaryMergeMemOr H S hv⟩).1 ∉ S) := by
      intro h2
      rcases (μ₂.val ⟨v, boundaryMergeMemOr H S hv⟩).2 with hnotH | hmemS
      · exact hnotH h2.1
      · exact h2.2 hmemS
    rw [dite_eq_right hmv]
    exact congrArg Subtype.val (μ₂.apply_apply ⟨v, boundaryMergeMemOr H S hv⟩)

private lemma boundaryMergeFun_ne {V : Type*} [DecidableEq V] (H : Set V)
    [DecidablePred (· ∈ H)] (S : Finset V)
    (μ₁ : TauCeti.PerfectMatching {v : V // v ∈ H ∧ v ∉ S})
    (μ₂ : TauCeti.PerfectMatching (BoundaryComplementVertex H S)) (v : V) :
    boundaryMergeFun H S μ₁ μ₂ v ≠ v := by
  dsimp only [boundaryMergeFun]
  by_cases hv : v ∈ H ∧ v ∉ S
  · rw [dite_eq_left hv]
    exact fun heq ↦ μ₁.apply_ne ⟨v, hv⟩ (Subtype.ext heq)
  · rw [dite_eq_right hv]
    exact fun heq ↦ μ₂.apply_ne ⟨v, boundaryMergeMemOr H S hv⟩ (Subtype.ext heq)

private def boundaryDecompMerge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V)
    (p : Σ S : {S : Finset V // S ∈ B.powerset},
      {μ₁ : TauCeti.PerfectMatching {v : V // v ∈ H ∧ v ∉ S.1} //
        ∀ v, (G.induce {v : V | v ∈ H ∧ v ∉ S.1}).Adj v (μ₁.val v)} ×
      {μ₂ : TauCeti.PerfectMatching (BoundaryComplementVertex H S.1) //
        ∀ v, (boundaryComplementGraph G H S.1).Adj v (μ₂.val v)}) :
    {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)} :=
  ⟨TauCeti.PerfectMatching.ofInvolutive
      (boundaryMergeFun_involutive H p.1.1 p.2.1.1 p.2.2.1)
      (boundaryMergeFun_ne H p.1.1 p.2.1.1 p.2.2.1),
    fun v ↦ by
      rw [TauCeti.PerfectMatching.ofInvolutive_apply]
      dsimp only [boundaryMergeFun]
      by_cases hv : v ∈ H ∧ v ∉ p.1.1
      · rw [dite_eq_left hv]
        exact p.2.1.2 ⟨v, hv⟩
      · rw [dite_eq_right hv]
        exact (p.2.2.2 ⟨v, boundaryMergeMemOr H p.1.1 hv⟩).1⟩

private lemma boundaryDecompMerge_val {V : Type*} [DecidableEq V] (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V)
    (p : Σ S : {S : Finset V // S ∈ B.powerset},
      {μ₁ : TauCeti.PerfectMatching {v : V // v ∈ H ∧ v ∉ S.1} //
        ∀ v, (G.induce {v : V | v ∈ H ∧ v ∉ S.1}).Adj v (μ₁.val v)} ×
      {μ₂ : TauCeti.PerfectMatching (BoundaryComplementVertex H S.1) //
        ∀ v, (boundaryComplementGraph G H S.1).Adj v (μ₂.val v)}) (v : V) :
    (boundaryDecompMerge G H B p).1.val v =
      boundaryMergeFun H p.1.1 p.2.1.1 p.2.2.1 v :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ v

private lemma boundaryDecompInl_val {V : Type*} (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B)
    (μ : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)})
    (v : {v : V // v ∈ H ∧ v ∉ (boundarySetOf H B μ.1).1}) :
    ((boundaryDecompInl G H B hcross μ).1.val v).1 = μ.1.val v.1 :=
  congrArg Subtype.val
    (TauCeti.PerfectMatching.ofInvolutive_apply
      (boundaryDecompInlFun_inv G H B hcross μ)
      (boundaryDecompInlFun_ne G H B hcross μ) v)

private lemma boundaryDecompInr_val {V : Type*} (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V) (hBH : ∀ b ∈ B, b ∈ H)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B)
    (μ : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)})
    (v : BoundaryComplementVertex H (boundarySetOf H B μ.1).1) :
    ((boundaryDecompInr G H B hBH hcross μ).1.val v).1 = μ.1.val v.1 :=
  congrArg Subtype.val
    (TauCeti.PerfectMatching.ofInvolutive_apply
      (boundaryDecompInrFun_inv G H B hcross μ)
      (boundaryDecompInrFun_ne G H B hcross μ) v)

private lemma boundarySigmaExt {V : Type*} (G : SimpleGraph V) (H : Set V)
    (B : Finset V) {S T : {S : Finset V // S ∈ B.powerset}} (hTS : T = S)
    (p₁ : {μ₁ : TauCeti.PerfectMatching {v : V // v ∈ H ∧ v ∉ T.1} //
      ∀ v, (G.induce {v : V | v ∈ H ∧ v ∉ T.1}).Adj v (μ₁.val v)})
    (p₂ : {μ₂ : TauCeti.PerfectMatching (BoundaryComplementVertex H T.1) //
      ∀ v, (boundaryComplementGraph G H T.1).Adj v (μ₂.val v)})
    (μ₁ : {μ₁ : TauCeti.PerfectMatching {v : V // v ∈ H ∧ v ∉ S.1} //
      ∀ v, (G.induce {v : V | v ∈ H ∧ v ∉ S.1}).Adj v (μ₁.val v)})
    (μ₂ : {μ₂ : TauCeti.PerfectMatching (BoundaryComplementVertex H S.1) //
      ∀ v, (boundaryComplementGraph G H S.1).Adj v (μ₂.val v)})
    (hp₁ : ∀ (v : {v : V // v ∈ H ∧ v ∉ T.1}) (hvS : v.1 ∈ H ∧ v.1 ∉ S.1),
      (p₁.1.val v).1 = (μ₁.1.val ⟨v.1, hvS⟩).1)
    (hp₂ : ∀ (v : BoundaryComplementVertex H T.1) (hvS : v.1 ∉ H ∨ v.1 ∈ S.1),
      (p₂.1.val v).1 = (μ₂.1.val ⟨v.1, hvS⟩).1) :
    (⟨T, p₁, p₂⟩ : Σ S : {S : Finset V // S ∈ B.powerset},
      {μ₁ : TauCeti.PerfectMatching {v : V // v ∈ H ∧ v ∉ S.1} //
        ∀ v, (G.induce {v : V | v ∈ H ∧ v ∉ S.1}).Adj v (μ₁.val v)} ×
      {μ₂ : TauCeti.PerfectMatching (BoundaryComplementVertex H S.1) //
        ∀ v, (boundaryComplementGraph G H S.1).Adj v (μ₂.val v)}) =
      ⟨S, μ₁, μ₂⟩ := by
  subst hTS
  congr 1
  exact Prod.ext
    (Subtype.ext (Subtype.ext (Equiv.ext fun v ↦ Subtype.ext (hp₁ v v.2))))
    (Subtype.ext (Subtype.ext (Equiv.ext fun v ↦ Subtype.ext (hp₂ v v.2))))

private def boundaryDecompEquiv {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (H : Set V) [DecidablePred (· ∈ H)] (B : Finset V)
    (hBH : ∀ b ∈ B, b ∈ H)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B) :
    {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)} ≃
      Σ S : {S : Finset V // S ∈ B.powerset},
        {μ₁ : TauCeti.PerfectMatching {v : V // v ∈ H ∧ v ∉ S.1} //
          ∀ v, (G.induce {v : V | v ∈ H ∧ v ∉ S.1}).Adj v (μ₁.val v)} ×
        {μ₂ : TauCeti.PerfectMatching (BoundaryComplementVertex H S.1) //
          ∀ v, (boundaryComplementGraph G H S.1).Adj v (μ₂.val v)} where
  toFun μ :=
    ⟨boundarySetOf H B μ.1,
      boundaryDecompInl G H B hcross μ,
      boundaryDecompInr G H B hBH hcross μ⟩
  invFun := boundaryDecompMerge G H B
  left_inv μ := by
    refine Subtype.ext (Subtype.ext (Equiv.ext fun v ↦ ?_))
    rw [boundaryDecompMerge_val]
    dsimp only [boundaryMergeFun]
    by_cases hv : v ∈ H ∧ v ∉ (boundarySetOf H B μ.1).1
    · rw [dite_eq_left hv]
      exact boundaryDecompInl_val G H B hcross μ ⟨v, hv⟩
    · rw [dite_eq_right hv]
      exact boundaryDecompInr_val G H B hBH hcross μ ⟨v, boundaryMergeMemOr H _ hv⟩
  right_inv := fun ⟨S, μ₁, μ₂⟩ ↦ by
    have hSsub : S.1 ⊆ B := Finset.mem_powerset.mp S.2
    have hSeq : (boundarySetOf H B (boundaryDecompMerge G H B ⟨S, μ₁, μ₂⟩).1).1 = S.1 := by
      ext b
      dsimp only [boundarySetOf]
      rw [Finset.mem_filter, boundaryDecompMerge_val]
      dsimp only [boundaryMergeFun]
      constructor
      · rintro ⟨hbB, hbnot⟩
        by_contra hbS
        have hbH : b ∈ H := hBH b hbB
        rw [dite_eq_left (⟨hbH, hbS⟩ : b ∈ H ∧ b ∉ S.1)] at hbnot
        exact hbnot (μ₁.1.val ⟨b, hbH, hbS⟩).2.1
      · intro hbS
        refine ⟨hSsub hbS, ?_⟩
        have hbnot : ¬ (b ∈ H ∧ b ∉ S.1) := fun h ↦ h.2 hbS
        rw [dite_eq_right hbnot]
        have hadj := (μ₂.2 ⟨b, Or.inr hbS⟩).2
        rcases (μ₂.1.val ⟨b, Or.inr hbS⟩).2 with hnotH | hmemS
        · exact hnotH
        · exact False.elim (hadj ⟨hbS, hmemS⟩)
    have hSval : boundarySetOf H B (boundaryDecompMerge G H B ⟨S, μ₁, μ₂⟩).1 = S :=
      Subtype.ext hSeq
    refine boundarySigmaExt G H B hSval _ _ μ₁ μ₂ (fun v hvS ↦ ?_) (fun v hvS ↦ ?_)
    · rw [boundaryDecompInl_val, boundaryDecompMerge_val]
      dsimp only [boundaryMergeFun]
      rw [dite_eq_left hvS]
    · rw [boundaryDecompInr_val, boundaryDecompMerge_val]
      dsimp only [boundaryMergeFun]
      have hvnot : ¬ (v.1 ∈ H ∧ v.1 ∉ S.1) := by
        intro ⟨hvH, hvS'⟩
        rcases hvS with ha | hb
        · exact ha hvH
        · exact hvS' hb
      rw [dite_eq_right hvnot]

private lemma card_boundarySigma_term {V : Type*}
    (G : SimpleGraph V) (H : Set V) (S : Finset V)
    [Fintype {μ₁ : TauCeti.PerfectMatching {v : V // v ∈ H ∧ v ∉ S} //
        ∀ v, (G.induce {v : V | v ∈ H ∧ v ∉ S}).Adj v (μ₁.val v)}]
    [Fintype {μ₂ : TauCeti.PerfectMatching (BoundaryComplementVertex H S) //
        ∀ v, (boundaryComplementGraph G H S).Adj v (μ₂.val v)}]
    [Fintype {v : V // v ∈ H ∧ v ∉ S}]
    [Fintype (BoundaryComplementVertex H S)] :
    Fintype.card
      ({μ₁ : TauCeti.PerfectMatching {v : V // v ∈ H ∧ v ∉ S} //
          ∀ v, (G.induce {v : V | v ∈ H ∧ v ∉ S}).Adj v (μ₁.val v)} ×
        {μ₂ : TauCeti.PerfectMatching (BoundaryComplementVertex H S) //
          ∀ v, (boundaryComplementGraph G H S).Adj v (μ₂.val v)}) =
      (G.induce {v : V | v ∈ H ∧ v ∉ S}).perfectMatchingCount *
        (boundaryComplementGraph G H S).perfectMatchingCount := by
  rw [Fintype.card_prod]
  have h1 := card_valid_eq_perfectMatchingCount' (G.induce {v : V | v ∈ H ∧ v ∉ S})
  have h2 := card_valid_eq_perfectMatchingCount' (boundaryComplementGraph G H S)
  convert congrArg₂ (· * ·) h1 h2

/-- **Repaired Boundary Decomposition Identity**: if `H ⊆ V` has boundary `B ⊆ H` such that
every edge between `H` and `V \ H` meets `H` inside `B`, then `G.perfectMatchingCount` decomposes
over `S ∈ B.powerset` as `M(G[H \ S]) * M(boundaryComplementGraph G H S)`. -/
theorem perfectMatchingCount_eq_sum_boundary_sdiff
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (H : Set V)
    [DecidablePred (· ∈ H)] (B : Finset V) (hBH : ∀ b ∈ B, b ∈ H)
    (hcross : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B) :
    G.perfectMatchingCount =
      ∑ S ∈ B.powerset,
        (G.induce {v : V | v ∈ H ∧ v ∉ S}).perfectMatchingCount *
        (boundaryComplementGraph G H S).perfectMatchingCount := by
  classical
  have hcardG := card_valid_eq_perfectMatchingCount' G
  have heq1 := Fintype.card_congr (boundaryDecompEquiv G H B hBH hcross)
  rw [Fintype.card_sigma] at heq1
  have heq2 : (∑ S : {S : Finset V // S ∈ B.powerset},
      Fintype.card
        ({μ₁ : TauCeti.PerfectMatching {v : V // v ∈ H ∧ v ∉ S.1} //
            ∀ v, (G.induce {v : V | v ∈ H ∧ v ∉ S.1}).Adj v (μ₁.val v)} ×
          {μ₂ : TauCeti.PerfectMatching (BoundaryComplementVertex H S.1) //
            ∀ v, (boundaryComplementGraph G H S.1).Adj v (μ₂.val v)})) =
      ∑ S ∈ B.powerset,
        (G.induce {v : V | v ∈ H ∧ v ∉ S}).perfectMatchingCount *
        (boundaryComplementGraph G H S).perfectMatchingCount := by
    rw [← Finset.sum_coe_sort B.powerset]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    convert card_boundarySigma_term G H S.1
  exact hcardG.symm.trans (heq1.trans heq2)

end BoundaryDecomposition

/-! ### 2. Section 2 Corollary and Divisibility by Three for $T_n$ -/

section DivisibilityByThree

private lemma induceTopThreeRowsDeleteEq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (H : Set V) [DecidablePred (· ∈ H)]
    (φ : topThreeRowsGraph n ≃g G.induce H) (S_idx : Finset (Fin n)) :
    (G.induce
      {v : V | v ∈ H ∧ v ∉ S_idx.image (fun i ↦ (φ (topThreeBottom n i)).1)}).perfectMatchingCount =
      (topThreeRowsGraphDelete n S_idx).perfectMatchingCount := by
  let S := S_idx.image (fun i ↦ (φ (topThreeBottom n i)).1)
  let eqv : {v : V // v ∈ H ∧ v ∉ S} ≃ TopThreeRowsDeleteVertex n S_idx :=
    { toFun := fun v ↦ ⟨φ.symm ⟨v.1, v.2.1⟩, fun i hi heq ↦ by
        have h1 : (φ (φ.symm ⟨v.1, v.2.1⟩)).1 = (φ (topThreeBottom n i)).1 :=
          congrArg (fun x : H ↦ x.1) (congrArg φ heq)
        rw [φ.apply_symm_apply] at h1
        exact v.2.2 (Finset.mem_image.mpr ⟨i, hi, h1.symm⟩)⟩
      invFun := fun w ↦ ⟨(φ w.1).1, (φ w.1).2, fun hmem ↦ by
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
        exact w.2 i hi (φ.injective (Subtype.ext heq.symm))⟩
      left_inv := fun v ↦ Subtype.ext (by simp)
      right_inv := fun w ↦ Subtype.ext (φ.symm_apply_apply w.1) }
  have hiso : (G.induce {v : V | v ∈ H ∧ v ∉ S}) ≃g topThreeRowsGraphDelete n S_idx :=
    { toEquiv := eqv
      map_rel_iff' := fun {u v} ↦ (φ.symm.map_adj_iff
        (v := (⟨u.1, u.2.1⟩ : H)) (w := (⟨v.1, v.2.1⟩ : H))) }
  convert iso_perfectMatchingCount_eq hiso

/-- **Section 2 Corollary (`oneandseveneights.tex`, lines 249–251)**: if a finite graph `G`
contains an induced copy `H` of `topThreeRowsGraph n` via `φ` such that every crossing edge from
outside `H` to `w ∈ H` meets `H` at `φ (topThreeBottom n i)` for some `i : Fin n`, then `3`
divides `G.perfectMatchingCount`. -/
theorem three_dvd_of_topThreeRowsGraph_attached {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) (H : Set V)
    (φ : topThreeRowsGraph n ≃g G.induce H)
    (hcross : ∀ v w : V, v ∉ H → w ∈ H → G.Adj v w →
      ∃ i : Fin n, w = (φ (topThreeBottom n i)).1) :
    3 ∣ G.perfectMatchingCount := by
  classical
  let f : Fin n → V := fun i ↦ (φ (topThreeBottom n i)).1
  let B : Finset V := Finset.univ.image f
  have hBH : ∀ b ∈ B, b ∈ H := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact (φ (topThreeBottom n i)).2
  have hcross' : ∀ u v, u ∈ H → v ∉ H → G.Adj u v → u ∈ B := by
    intro u v hu hv hadj
    obtain ⟨i, hi⟩ := hcross v u hv hu hadj.symm
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩
  rw [perfectMatchingCount_eq_sum_boundary_sdiff G H B hBH hcross']
  refine Finset.dvd_sum fun S hS ↦ ?_
  have hSB : S ⊆ B := Finset.mem_powerset.mp hS
  let S_idx : Finset (Fin n) := Finset.univ.filter fun i ↦ f i ∈ S
  have hS_eq : S = S_idx.image f := by
    ext b
    simp only [Finset.mem_image, S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hbS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hSB hbS)
      exact ⟨i, hbS, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  rw [hS_eq, induceTopThreeRowsDeleteEq G n H φ S_idx]
  exact dvd_mul_of_dvd_left (topThreeRowsGraphDelete_three_dvd n S_idx) _

private def isoTopThreeToIsosceles (k : ℕ) :
    TopThreeRowsVertex k ≃
      {p : IsoscelesVertex (k + 2) | p.1.2.1 - p.1.1.1 ≤ 2} where
  toFun v := ⟨⟨v.1, v.2.1⟩, v.2.2⟩
  invFun w := ⟨w.1.1, w.1.2, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma isoTopThree_adj_iff (k : ℕ) (u v : TopThreeRowsVertex k) :
    (topThreeRowsGraph k).Adj u v ↔
      ((isoscelesTriangleGraph (k + 2)).induce
        {p : IsoscelesVertex (k + 2) | p.1.2.1 - p.1.1.1 ≤ 2}).Adj
        (isoTopThreeToIsosceles k u) (isoTopThreeToIsosceles k v) :=
  Iff.rfl

/-- **Theorem `\label{three}` (`oneandseveneights.tex`, line 238)**: for every `n ≥ 1`, `3`
divides the perfect matching count `(isoscelesTriangleGraph n).perfectMatchingCount`. -/
theorem isoscelesTriangleGraph_three_dvd (n : ℕ) (hn : 1 ≤ n) :
    3 ∣ (isoscelesTriangleGraph n).perfectMatchingCount := by
  rcases Nat.lt_trichotomy n 3 with hlt | heq | hgt
  · have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl
    · rw [SimpleGraph.perfectMatchingCount_of_odd _ (by
        rw [card_isoscelesVertex]; exact ⟨0, rfl⟩)]
      exact dvd_zero 3
    · rw [SimpleGraph.perfectMatchingCount_of_odd _ (by
        rw [card_isoscelesVertex]; exact ⟨1, rfl⟩)]
      exact dvd_zero 3
  · subst heq
    let k := 1
    let H : Set (IsoscelesVertex (k + 2)) :=
      {p : IsoscelesVertex (k + 2) | p.1.2.1 - p.1.1.1 ≤ 2}
    let φ : topThreeRowsGraph k ≃g (isoscelesTriangleGraph (k + 2)).induce H :=
      ⟨isoTopThreeToIsosceles k, fun {_ _} ↦ (isoTopThree_adj_iff k _ _).symm⟩
    refine three_dvd_of_topThreeRowsGraph_attached (isoscelesTriangleGraph (k + 2)) k H φ ?_
    intro v w hv hw _
    exfalso
    have hvle : v.1.1.1 ≤ v.1.2.1 := v.2
    have hvlt : v.1.2.1 < 3 := v.1.2.isLt
    rw [Set.mem_ofPred_eq] at hv
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    let H : Set (IsoscelesVertex (k + 2)) :=
      {p : IsoscelesVertex (k + 2) | p.1.2.1 - p.1.1.1 ≤ 2}
    let φ : topThreeRowsGraph k ≃g (isoscelesTriangleGraph (k + 2)).induce H :=
      ⟨isoTopThreeToIsosceles k, fun {_ _} ↦ (isoTopThree_adj_iff k _ _).symm⟩
    refine three_dvd_of_topThreeRowsGraph_attached (isoscelesTriangleGraph (k + 2)) k H φ ?_
    intro v w hv hw hadj
    rw [Set.mem_ofPred_eq] at hv hw
    rw [isoscelesTriangleGraph_adj] at hadj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hadj
    rcases hadj with ⟨_, hx, hy, hdiag⟩
    have hvle : v.1.1.1 ≤ v.1.2.1 := v.2
    have hwle : w.1.1.1 ≤ w.1.2.1 := w.2
    have hdiff : w.1.2.1 - w.1.1.1 = 2 := by
      rcases hdiag with hxeq | hyeq | heven
      · have : (v.1.1.1 : ℤ) = w.1.1.1 := congrArg (fun a : Fin (k + 2) ↦ (a.1 : ℤ)) hxeq
        omega
      · have : (v.1.2.1 : ℤ) = w.1.2.1 := congrArg (fun a : Fin (k + 2) ↦ (a.1 : ℤ)) hyeq
        omega
      · rw [Nat.even_iff] at heven
        omega
    have hw1 : w.1.1.1 < k := by
      have hw2 : w.1.2.1 < k + 2 := w.1.2.isLt
      omega
    refine ⟨⟨w.1.1.1, hw1⟩, Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
    · rfl
    · change w.1.2.1 = w.1.1.1 + 2
      omega

end DivisibilityByThree

/-! ### 3. Counterexample to the Unedited Boundary Sum Formula -/

section BoundaryCounterexample

/-- Vertex type of the 14-vertex counterexample graph: `TopThreeRowsVertex 3 ⊕ Fin 2`. -/
abbrev CounterexampleVertex : Type := TopThreeRowsVertex 3 ⊕ Fin 2

/-- The 14-vertex counterexample graph consisting of `topThreeRowsGraph 3` on `.inl`, `K_2` on
`.inr`, and a single bridge edge between `.inl (topThreeBottom 3 2)` and `.inr 0`. -/
def counterexampleBoundaryGraph : SimpleGraph CounterexampleVertex where
  Adj u v := match u, v with
    | .inl a, .inl b => (topThreeRowsGraph 3).Adj a b
    | .inr a, .inr b => a ≠ b
    | .inl a, .inr b => a = topThreeBottom 3 2 ∧ b = 0
    | .inr a, .inl b => a = 0 ∧ b = topThreeBottom 3 2
  symm := ⟨fun u v h ↦ by
    rcases u with a | a <;> rcases v with b | b
    · exact h.symm
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases u with a | a
    · exact (topThreeRowsGraph 3).loopless.irrefl a h
    · exact h rfl⟩

/-- Adjacency characterization for `counterexampleBoundaryGraph`. -/
@[simp, grind =]
theorem counterexampleBoundaryGraph_adj (u v : CounterexampleVertex) :
    counterexampleBoundaryGraph.Adj u v ↔ match u, v with
      | .inl a, .inl b => (topThreeRowsGraph 3).Adj a b
      | .inr a, .inr b => a ≠ b
      | .inl a, .inr b => a = topThreeBottom 3 2 ∧ b = 0
      | .inr a, .inl b => a = 0 ∧ b = topThreeBottom 3 2 :=
  Iff.rfl

/-- Decidable adjacency instance for `counterexampleBoundaryGraph`. -/
instance instDecidableRelCounterexampleBoundaryGraphAdj :
    DecidableRel counterexampleBoundaryGraph.Adj :=
  fun u v ↦ match u, v with
    | .inl a, .inl b => inferInstanceAs (Decidable ((topThreeRowsGraph 3).Adj a b))
    | .inr a, .inr b => inferInstanceAs (Decidable (a ≠ b))
    | .inl a, .inr b => inferInstanceAs (Decidable (a = topThreeBottom 3 2 ∧ b = 0))
    | .inr a, .inl b => inferInstanceAs (Decidable (a = 0 ∧ b = topThreeBottom 3 2))

/-- The unedited boundary sum formula written in Section 2 (`oneandseveneights.tex`, lines 243 and
255), taking `G.induce {v | v ∉ H ∨ v ∈ S}` without deleting edges internal to `S`. -/
noncomputable def uneditedBoundarySum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : Set V) (B : Finset V) : ℕ := by
  classical
  exact ∑ S ∈ B.powerset,
    (G.induce {v : V | v ∈ H ∧ v ∉ S}).perfectMatchingCount *
    (G.induce {v : V | v ∉ H ∨ v ∈ S}).perfectMatchingCount

/-- Unfolding equation for `uneditedBoundarySum`. -/
theorem uneditedBoundarySum_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : Set V) [DecidablePred (· ∈ H)] (B : Finset V) :
    uneditedBoundarySum G H B =
      ∑ S ∈ B.powerset,
        (G.induce {v : V | v ∈ H ∧ v ∉ S}).perfectMatchingCount *
        (G.induce {v : V | v ∉ H ∨ v ∈ S}).perfectMatchingCount := by
  classical
  simp only [uneditedBoundarySum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  · congr 1
    exact Subsingleton.elim _ _
  · congr 1
    exact Subsingleton.elim _ _

/-- The 14-vertex counterexample graph `counterexampleBoundaryGraph` has exactly `18` perfect
matchings. -/
theorem counterexampleBoundaryGraph_perfectMatchingCount :
    counterexampleBoundaryGraph.perfectMatchingCount = 18 := by
  have hpeel := one_neighbor_peel_perfectMatchingCount counterexampleBoundaryGraph
    (.inr (1 : Fin 2)) (.inr (0 : Fin 2)) (by decide) (by simp) (fun z hz hadj ↦ by
      rcases z with a | b
      · simp only [counterexampleBoundaryGraph_adj] at hadj
        have h01 : (1 : Fin 2) = 0 := hadj.1
        exact absurd h01 (by decide)
      · fin_cases b
        · exact hz rfl
        · exact absurd hadj (by decide))
  have hiso : (counterexampleBoundaryGraph.induce
      {x : CounterexampleVertex | x ≠ .inr (1 : Fin 2) ∧ x ≠ .inr (0 : Fin 2)}) ≃g
      topThreeRowsGraph 3 :=
    { toFun := fun x ↦ match x with
        | ⟨.inl a, _⟩ => a
        | ⟨.inr b, h⟩ => by
          exfalso
          fin_cases b
          · exact h.2 rfl
          · exact h.1 rfl
      invFun := fun a ↦ ⟨.inl a, by simp, by simp⟩
      left_inv := fun x ↦ by
        rcases x with ⟨a | b, h⟩
        · rfl
        · fin_cases b
          · exact False.elim (h.2 rfl)
          · exact False.elim (h.1 rfl)
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro x y
        rcases x with ⟨a₁ | b₁, h₁⟩
        · rcases y with ⟨a₂ | b₂, h₂⟩
          · simp
          · fin_cases b₂
            · exact False.elim (h₂.2 rfl)
            · exact False.elim (h₂.1 rfl)
        · fin_cases b₁
          · exact False.elim (h₁.2 rfl)
          · exact False.elim (h₁.1 rfl) }
  have htop : (topThreeRowsGraph 3).perfectMatchingCount = 18 := by
    have hdel : (topThreeRowsGraphDelete 3 ∅).perfectMatchingCount = 3 * 6 ^ 1 :=
      topThreeRowsGraphDelete_perfectMatchingCount 3 (by decide) ∅ ⟨1, by simp⟩
    have hiso0 : topThreeRowsGraphDelete 3 ∅ ≃g topThreeRowsGraph 3 :=
      { toFun := fun v ↦ v.1
        invFun := fun v ↦ ⟨v, fun i hi ↦ False.elim (Finset.notMem_empty i hi)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    rw [← iso_perfectMatchingCount_eq hiso0, hdel]
    norm_num
  rw [hpeel, iso_perfectMatchingCount_eq hiso, htop]

private def ceImage (S_idx : Finset (Fin 3)) : Finset CounterexampleVertex :=
  S_idx.image (fun i : Fin 3 ↦ (Sum.inl (topThreeBottom 3 i) : CounterexampleVertex))

private def ceB : Finset CounterexampleVertex := ceImage Finset.univ

private lemma ceB_subset_eq {S : Finset CounterexampleVertex} (hS : S ⊆ ceB) :
    ∃ S_idx : Finset (Fin 3), S = ceImage S_idx := by
  refine ⟨Finset.univ.filter (fun i : Fin 3 ↦
    (Sum.inl (topThreeBottom 3 i) : CounterexampleVertex) ∈ S), ?_⟩
  ext x
  simp only [ceImage, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hS hx)
    exact ⟨i, hx, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact hi

private lemma ceLeftFactor (S_idx : Finset (Fin 3)) :
    (counterexampleBoundaryGraph.induce
      {x : CounterexampleVertex | x.isLeft ∧ x ∉ ceImage S_idx}).perfectMatchingCount =
      (topThreeRowsGraphDelete 3 S_idx).perfectMatchingCount := by
  let S : Finset CounterexampleVertex := ceImage S_idx
  let e : {x : CounterexampleVertex // x.isLeft ∧ x ∉ S} ≃ TopThreeRowsDeleteVertex 3 S_idx :=
    { toFun := fun x ↦ match x with
        | ⟨.inl a, hx⟩ => ⟨a, fun i hi heq ↦ hx.2 (Finset.mem_image.mpr
            ⟨i, hi, congrArg Sum.inl heq.symm⟩)⟩
        | ⟨.inr _, hx⟩ => False.elim (by simp at hx)
      invFun := fun w ↦ ⟨.inl w.1, rfl, fun hmem ↦ by
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
        exact w.2 i hi (Sum.inl.inj heq).symm⟩
      left_inv := fun x ↦ by
        rcases x with ⟨a | b, hx⟩
        · rfl
        · exact False.elim (by simp at hx)
      right_inv := fun _ ↦ rfl }
  have hiso : (counterexampleBoundaryGraph.induce
      {x : CounterexampleVertex | x.isLeft ∧ x ∉ S}) ≃g topThreeRowsGraphDelete 3 S_idx :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨a₁ | b₁, hu⟩
        · rcases v with ⟨a₂ | b₂, hv⟩
          · rfl
          · exact False.elim (by simp at hv)
        · exact False.elim (by simp at hu) }
  convert iso_perfectMatchingCount_eq hiso

private lemma ceCompl_card (S_idx : Finset (Fin 3)) :
    Fintype.card {x : CounterexampleVertex // ¬ x.isLeft ∨ x ∈ ceImage S_idx} =
      2 + #S_idx := by
  classical
  let f : Fin 3 → CounterexampleVertex := fun i ↦ Sum.inl (topThreeBottom 3 i)
  let S := ceImage S_idx
  have hf_inj : Function.Injective f := fun _ _ h ↦ topThreeBottom_injective 3 (Sum.inl.inj h)
  let eqv : {x : CounterexampleVertex // ¬ x.isLeft ∨ x ∈ S} ≃ Fin 2 ⊕ S_idx :=
    { toFun := fun x ↦ match x with
        | ⟨.inr b, _⟩ => .inl b
        | ⟨.inl a, hx⟩ =>
          let i := Classical.choose (Finset.mem_image.mp (hx.resolve_left (by simp)))
          .inr ⟨i, (Classical.choose_spec (Finset.mem_image.mp (hx.resolve_left (by simp)))).1⟩
      invFun := Sum.elim (fun b ↦ ⟨.inr b, Or.inl (by simp)⟩)
        (fun i ↦ ⟨f i.1, Or.inr (Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩)⟩)
      left_inv := fun x ↦ by
        rcases x with ⟨a | b, hx⟩
        · dsimp only
          have hmem := Classical.choose_spec (Finset.mem_image.mp (hx.resolve_left (by simp)))
          exact Subtype.ext hmem.2
        · rfl
      right_inv := fun z ↦ by
        rcases z with b | ⟨i, hi⟩
        · rfl
        · dsimp only
          have hmem := Classical.choose_spec
            (Finset.mem_image.mp ((Or.inr (Finset.mem_image.mpr ⟨i, hi, rfl⟩) :
              ¬ (f i).isLeft ∨ f i ∈ S).resolve_left (by simp [f])))
          exact congrArg Sum.inr (Subtype.ext (hf_inj hmem.2)) }
  rw [Fintype.card_congr eqv, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]

private lemma topThreeBottom_adj_iff (i j : Fin 3) :
    (topThreeRowsGraph 3).Adj (topThreeBottom 3 i) (topThreeBottom 3 j) ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  simp only [topThreeRowsGraph_adj, isoscelesTriangleGraph_adj, ne_eq, Subtype.ext_iff,
    Prod.ext_iff, Fin.ext_iff, topThreeBottom_apply_fst, topThreeBottom_apply_snd,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases i <;> fin_cases j <;> decide

private lemma ceCompl_empty :
    (counterexampleBoundaryGraph.induce
      {x : CounterexampleVertex | ¬ x.isLeft ∨ x ∈ ceImage ∅}).perfectMatchingCount = 1 := by
  classical
  refine single_edge_perfectMatchingCount counterexampleBoundaryGraph _
    (.inr (0 : Fin 2)) (.inr (1 : Fin 2)) (by decide) (by simp) (fun x ↦ by
      rcases x with a | b
      · simp [ceImage]
      · fin_cases b <;> simp)

private lemma ceCompl_pair_01 :
    (counterexampleBoundaryGraph.induce
      {x : CounterexampleVertex | ¬ x.isLeft ∨ x ∈ ceImage {0, 1}}).perfectMatchingCount = 1 := by
  classical
  let S : Finset CounterexampleVertex := ceImage {0, 1}
  let P : CounterexampleVertex → Prop := fun x ↦ ¬ x.isLeft ∨ x ∈ S
  let G := counterexampleBoundaryGraph.induce {x : CounterexampleVertex | P x}
  have hmem0 : P (.inl (topThreeBottom 3 0)) :=
    Or.inr (Finset.mem_image.mpr ⟨0, by simp, rfl⟩)
  have hmem1 : P (.inl (topThreeBottom 3 1)) :=
    Or.inr (Finset.mem_image.mpr ⟨1, by simp, rfl⟩)
  have hmemR0 : P (.inr (0 : Fin 2)) := Or.inl (by simp)
  have hmemR1 : P (.inr (1 : Fin 2)) := Or.inl (by simp)
  let v0 : {x : CounterexampleVertex // P x} := ⟨.inl (topThreeBottom 3 0), hmem0⟩
  let v1 : {x : CounterexampleVertex // P x} := ⟨.inl (topThreeBottom 3 1), hmem1⟩
  let r0 : {x : CounterexampleVertex // P x} := ⟨.inr (0 : Fin 2), hmemR0⟩
  let r1 : {x : CounterexampleVertex // P x} := ⟨.inr (1 : Fin 2), hmemR1⟩
  have hv0_deg : ∀ z, z ≠ v1 → ¬ G.Adj v0 z := by
    intro z hz hadj
    rcases z with ⟨a | b, hzP⟩
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (hzP.resolve_left (by simp))
      have ha : a = topThreeBottom 3 i := (Sum.inl.inj heq).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · have h0 : (⟨Sum.inl a, hzP⟩ : {x // P x}) = v0 := Subtype.ext (congrArg Sum.inl ha)
        rw [h0] at hadj
        exact G.loopless.irrefl v0 hadj
      · exact hz (Subtype.ext (congrArg Sum.inl ha))
    · simp only [G, SimpleGraph.induce_adj, counterexampleBoundaryGraph_adj, v0] at hadj
      exact absurd (congrArg Fin.val (topThreeBottom_injective 3 hadj.1)) (by decide)
  rw [one_neighbor_peel_perfectMatchingCount G v0 v1
    (fun h ↦ absurd (topThreeBottom_injective 3 (Sum.inl.inj (congrArg Subtype.val h))) (by decide))
    ((topThreeBottom_adj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)) hv0_deg]
  refine single_edge_perfectMatchingCount G (fun x ↦ x ≠ v0 ∧ x ≠ v1) r0 r1
    (fun h ↦ by
      have h' : (0 : Fin 2) = 1 := Sum.inr.inj (congrArg Subtype.val h)
      exact absurd h' (by decide))
    (by simp [G, r0, r1])
    (fun ⟨x, hxP⟩ ↦ by
      rcases x with a | b
      · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (hxP.resolve_left (by simp))
        have ha : a = topThreeBottom 3 i := (Sum.inl.inj heq).symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · have h0 : (⟨Sum.inl a, hxP⟩ : {x // P x}) = v0 := Subtype.ext (congrArg Sum.inl ha)
          rw [h0]
          exact ⟨fun h ↦ False.elim (h.1 rfl),
            fun h ↦ h.elim (fun h' ↦ False.elim (Sum.inl_ne_inr (congrArg Subtype.val h')))
              (fun h' ↦ False.elim (Sum.inl_ne_inr (congrArg Subtype.val h')))⟩
        · have h1 : (⟨Sum.inl a, hxP⟩ : {x // P x}) = v1 := Subtype.ext (congrArg Sum.inl ha)
          rw [h1]
          exact ⟨fun h ↦ False.elim (h.2 rfl),
            fun h ↦ h.elim (fun h' ↦ False.elim (Sum.inl_ne_inr (congrArg Subtype.val h')))
              (fun h' ↦ False.elim (Sum.inl_ne_inr (congrArg Subtype.val h')))⟩
      · fin_cases b <;> simp [v0, v1, r0, r1])

private lemma ceCompl_pair_02 :
    (counterexampleBoundaryGraph.induce
      {x : CounterexampleVertex | ¬ x.isLeft ∨ x ∈ ceImage {0, 2}}).perfectMatchingCount = 0 := by
  classical
  let S : Finset CounterexampleVertex := ceImage {0, 2}
  let P : CounterexampleVertex → Prop := fun x ↦ ¬ x.isLeft ∨ x ∈ S
  let G := counterexampleBoundaryGraph.induce {x : CounterexampleVertex | P x}
  let v0 : {x : CounterexampleVertex // P x} :=
    ⟨.inl (topThreeBottom 3 0), Or.inr (Finset.mem_image.mpr ⟨0, by simp, rfl⟩)⟩
  have hv0_iso : ∀ u, ¬ G.Adj v0 u := by
    intro u hadj
    rcases u with ⟨a | b, huP⟩
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (huP.resolve_left (by simp))
      have ha : a = topThreeBottom 3 i := (Sum.inl.inj heq).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · have h0 : (⟨Sum.inl a, huP⟩ : {x // P x}) = v0 := Subtype.ext (congrArg Sum.inl ha)
        rw [h0] at hadj
        exact G.loopless.irrefl v0 hadj
      · simp only [G, SimpleGraph.induce_adj, counterexampleBoundaryGraph_adj, v0, ha] at hadj
        rw [topThreeBottom_adj_iff] at hadj
        rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> revert h <;> decide
    · simp only [G, SimpleGraph.induce_adj, counterexampleBoundaryGraph_adj, v0] at hadj
      exact absurd (congrArg Fin.val (topThreeBottom_injective 3 hadj.1)) (by decide)
  rw [← Nat.cast_id G.perfectMatchingCount,
    ← SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount G]
  exact WeightedGraph.EdgeWeight.matchingGenFun_eq_zero_of_isolated (G.toEdgeWeight ℕ) v0
    (fun u ↦ by simp [hv0_iso u])

private lemma ceCompl_pair_12 :
    (counterexampleBoundaryGraph.induce
      {x : CounterexampleVertex | ¬ x.isLeft ∨ x ∈ ceImage {1, 2}}).perfectMatchingCount = 1 := by
  classical
  let S : Finset CounterexampleVertex := ceImage {1, 2}
  let P : CounterexampleVertex → Prop := fun x ↦ ¬ x.isLeft ∨ x ∈ S
  let G := counterexampleBoundaryGraph.induce {x : CounterexampleVertex | P x}
  let v1 : {x : CounterexampleVertex // P x} :=
    ⟨.inl (topThreeBottom 3 1), Or.inr (Finset.mem_image.mpr ⟨1, by simp, rfl⟩)⟩
  let v2 : {x : CounterexampleVertex // P x} :=
    ⟨.inl (topThreeBottom 3 2), Or.inr (Finset.mem_image.mpr ⟨2, by simp, rfl⟩)⟩
  let r0 : {x : CounterexampleVertex // P x} := ⟨.inr (0 : Fin 2), Or.inl (by simp)⟩
  let r1 : {x : CounterexampleVertex // P x} := ⟨.inr (1 : Fin 2), Or.inl (by simp)⟩
  have hv1_deg : ∀ z, z ≠ v2 → ¬ G.Adj v1 z := by
    intro z hz hadj
    rcases z with ⟨a | b, hzP⟩
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (hzP.resolve_left (by simp))
      have ha : a = topThreeBottom 3 i := (Sum.inl.inj heq).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · have h1 : (⟨Sum.inl a, hzP⟩ : {x // P x}) = v1 := Subtype.ext (congrArg Sum.inl ha)
        rw [h1] at hadj
        exact G.loopless.irrefl v1 hadj
      · exact hz (Subtype.ext (congrArg Sum.inl ha))
    · simp only [G, SimpleGraph.induce_adj, counterexampleBoundaryGraph_adj, v1] at hadj
      exact absurd (congrArg Fin.val (topThreeBottom_injective 3 hadj.1)) (by decide)
  rw [one_neighbor_peel_perfectMatchingCount G v1 v2
    (fun h ↦ absurd (topThreeBottom_injective 3 (Sum.inl.inj (congrArg Subtype.val h))) (by decide))
    ((topThreeBottom_adj_iff 1 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hv1_deg]
  refine single_edge_perfectMatchingCount G (fun x ↦ x ≠ v1 ∧ x ≠ v2) r0 r1
    (fun h ↦ by
      have h' : (0 : Fin 2) = 1 := Sum.inr.inj (congrArg Subtype.val h)
      exact absurd h' (by decide))
    (by simp [G, r0, r1])
    (fun ⟨x, hxP⟩ ↦ by
      rcases x with a | b
      · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (hxP.resolve_left (by simp))
        have ha : a = topThreeBottom 3 i := (Sum.inl.inj heq).symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · have h1 : (⟨Sum.inl a, hxP⟩ : {x // P x}) = v1 := Subtype.ext (congrArg Sum.inl ha)
          rw [h1]
          exact ⟨fun h ↦ False.elim (h.1 rfl),
            fun h ↦ h.elim (fun h' ↦ False.elim (Sum.inl_ne_inr (congrArg Subtype.val h')))
              (fun h' ↦ False.elim (Sum.inl_ne_inr (congrArg Subtype.val h')))⟩
        · have h2 : (⟨Sum.inl a, hxP⟩ : {x // P x}) = v2 := Subtype.ext (congrArg Sum.inl ha)
          rw [h2]
          exact ⟨fun h ↦ False.elim (h.2 rfl),
            fun h ↦ h.elim (fun h' ↦ False.elim (Sum.inl_ne_inr (congrArg Subtype.val h')))
              (fun h' ↦ False.elim (Sum.inl_ne_inr (congrArg Subtype.val h')))⟩
      · fin_cases b <;> simp [v1, v2, r0, r1])

private lemma fin3_subset_of_card_two {S_idx : Finset (Fin 3)} (hcard2 : #S_idx = 2) :
    S_idx = {0, 1} ∨ S_idx = {0, 2} ∨ S_idx = {1, 2} := by
  have hcomp : #(Finset.univ \ S_idx) = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hcard2]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcomp
  have hS_eq (i : Fin 3) : i ∈ S_idx ↔ i ≠ k := by
    have hmem : i ∈ Finset.univ \ S_idx ↔ i = k := by rw [hk, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
    exact not_iff_not.mp (by simpa [not_not] using hmem)
  fin_cases k
  · right; right; ext i; fin_cases i <;> simp [hS_eq]
  · right; left; ext i; fin_cases i <;> simp [hS_eq]
  · left; ext i; fin_cases i <;> simp [hS_eq]

private lemma ceTerm_eq (S_idx : Finset (Fin 3)) :
    (topThreeRowsGraphDelete 3 S_idx).perfectMatchingCount *
      (counterexampleBoundaryGraph.induce
        {x : CounterexampleVertex | ¬ x.isLeft ∨ x ∈ ceImage S_idx}).perfectMatchingCount =
      if S_idx = ∅ then 18 else if S_idx = {0, 1} ∨ S_idx = {1, 2} then 3 else 0 := by
  have hL_empty : (topThreeRowsGraphDelete 3 ∅).perfectMatchingCount = 18 := by
    have h := topThreeRowsGraphDelete_perfectMatchingCount 3 (by decide) ∅ ⟨1, by simp⟩
    simpa using h
  have hL_pair (T : Finset (Fin 3)) (hT : #T = 2) :
      (topThreeRowsGraphDelete 3 T).perfectMatchingCount = 3 := by
    have h := topThreeRowsGraphDelete_perfectMatchingCount 3 (by decide) T ⟨0, by omega⟩
    simpa [hT] using h
  by_cases h0 : S_idx = ∅
  · subst h0
    simp only [↓reduceIte, hL_empty, ceCompl_empty, mul_one]
  · rw [ite_eq_right h0]
    rcases Nat.even_or_odd #S_idx with heven | hodd
    · have hle3 : #S_idx ≤ 3 := by simpa using Finset.card_le_univ S_idx
      have hcard2 : #S_idx = 2 := by
        obtain ⟨m, hm⟩ := heven
        have hpos : 0 < #S_idx := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        omega
      rcases fin3_subset_of_card_two hcard2 with rfl | rfl | rfl
      · simp only [true_or, ↓reduceIte, hL_pair {0, 1} (by decide), ceCompl_pair_01, mul_one]
      · have hne1 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
        have hne2 : ({0, 2} : Finset (Fin 3)) ≠ {1, 2} := by decide
        simp only [hne1, hne2, or_self, ↓reduceIte, ceCompl_pair_02, mul_zero]
      · simp only [or_true, ↓reduceIte, hL_pair {1, 2} (by decide), ceCompl_pair_12, mul_one]
    · have hne1 : S_idx ≠ {0, 1} := by
        intro h
        have hc : #({0, 1} : Finset (Fin 3)) = 2 := by decide
        rw [h, hc] at hodd
        exact Nat.not_even_iff_odd.mpr hodd ⟨1, rfl⟩
      have hne2 : S_idx ≠ {1, 2} := by
        intro h
        have hc : #({1, 2} : Finset (Fin 3)) = 2 := by decide
        rw [h, hc] at hodd
        exact Nat.not_even_iff_odd.mpr hodd ⟨1, rfl⟩
      rw [ite_eq_right (not_or.mpr ⟨hne1, hne2⟩)]
      have hR0 : (counterexampleBoundaryGraph.induce
          {x : CounterexampleVertex | ¬ x.isLeft ∨ x ∈ ceImage S_idx}).perfectMatchingCount =
          0 := by
        refine SimpleGraph.perfectMatchingCount_of_odd _ ?_
        have hcc :
            Fintype.card {x : CounterexampleVertex // ¬ x.isLeft ∨ x ∈ ceImage S_idx} =
              2 + #S_idx :=
          ceCompl_card S_idx
        obtain ⟨m, hm⟩ := hodd
        refine ⟨m + 1, ?_⟩
        change Fintype.card {x : CounterexampleVertex // ¬ x.isLeft ∨ x ∈ ceImage S_idx} =
          2 * (m + 1) + 1
        rw [hcc, hm]
        ring
      rw [hR0, mul_zero]

/-- On the 14-vertex graph `counterexampleBoundaryGraph` (taking `H = {x | x.isLeft}` and
`B = {inl (topThreeBottom 3 i) | i : Fin 3}`), the unedited boundary sum evaluates to `24`. -/
theorem counterexampleBoundaryGraph_unedited_sum :
    uneditedBoundarySum counterexampleBoundaryGraph {x : CounterexampleVertex | x.isLeft}
      (Finset.univ.image (fun i : Fin 3 ↦ Sum.inl (topThreeBottom 3 i))) = 24 := by
  classical
  rw [uneditedBoundarySum_def]
  let f : Fin 3 → CounterexampleVertex := fun i ↦ Sum.inl (topThreeBottom 3 i)
  have hf_inj : Function.Injective f := fun _ _ h ↦ topThreeBottom_injective 3 (Sum.inl.inj h)
  let g : Finset (Fin 3) → Finset CounterexampleVertex := fun S_idx ↦ S_idx.image f
  have hg_inj : Set.InjOn g (Finset.univ : Finset (Finset (Fin 3))) := by
    intro S₁ _ S₂ _ h
    exact Finset.image_injective hf_inj h
  let F : Finset CounterexampleVertex → ℕ := fun S ↦
    (counterexampleBoundaryGraph.induce
      {v : CounterexampleVertex | v ∈ ({x : CounterexampleVertex | x.isLeft} :
        Set CounterexampleVertex) ∧ v ∉ S}).perfectMatchingCount *
    (counterexampleBoundaryGraph.induce
      {v : CounterexampleVertex | v ∉ ({x : CounterexampleVertex | x.isLeft} :
        Set CounterexampleVertex) ∨ v ∈ S}).perfectMatchingCount
  change ∑ S ∈ (Finset.univ.image f).powerset, F S = 24
  rw [← Finset.sum_bij (fun S_idx _ ↦ g S_idx)
    (fun S_idx _ ↦ Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ _)))
    (fun S₁ h₁ S₂ h₂ h ↦ hg_inj h₁ h₂ h)
    (fun S hS ↦ by
      obtain ⟨S_idx, hEq⟩ := ceB_subset_eq (Finset.mem_powerset.mp hS)
      exact ⟨S_idx, Finset.mem_univ _, hEq.symm⟩)
    (fun S_idx _ ↦ rfl)]
  have hcongr : (∑ S_idx : Finset (Fin 3), F (g S_idx)) =
      ∑ S_idx : Finset (Fin 3),
        (if S_idx = ∅ then 18 else if S_idx = {0, 1} ∨ S_idx = {1, 2} then 3 else 0) := by
    refine Finset.sum_congr rfl fun S_idx _ ↦ ?_
    have hL := ceLeftFactor S_idx
    have hR := ceTerm_eq S_idx
    dsimp only [F, g, f]
    simp only [Set.mem_ofPred_eq]
    have hL' : (counterexampleBoundaryGraph.induce
        {v : CounterexampleVertex | v.isLeft ∧ v ∉ ceImage S_idx}).perfectMatchingCount =
        (topThreeRowsGraphDelete 3 S_idx).perfectMatchingCount := by
      convert hL
    have hR' : (counterexampleBoundaryGraph.induce
        {v : CounterexampleVertex | ¬v.isLeft ∨ v ∈ ceImage S_idx}).perfectMatchingCount =
        (counterexampleBoundaryGraph.induce
          {x : CounterexampleVertex | ¬x.isLeft ∨ x ∈ ceImage S_idx}).perfectMatchingCount := by
      congr 2
    exact (congrArg₂ (· * ·) hL' hR').trans hR
  rw [hcongr]
  have h1 : (∑ S_idx : Finset (Fin 3), if S_idx = ∅ then 18 else 0) = 18 := by
    simp
  have h2 : (∑ S_idx : Finset (Fin 3), if S_idx = {0, 1} ∨ S_idx = {1, 2} then 3 else 0) = 6 := by
    have hne : ({0, 1} : Finset (Fin 3)) ≠ {1, 2} := by decide
    have hsplit : ∀ S_idx : Finset (Fin 3),
        (if S_idx = {0, 1} ∨ S_idx = {1, 2} then 3 else 0) =
          (if S_idx = {0, 1} then 3 else 0) + (if S_idx = {1, 2} then 3 else 0) := by
      intro S_idx
      by_cases h01 : S_idx = {0, 1}
      · rw [ite_eq_left (Or.inl h01), ite_eq_left h01,
          ite_eq_right (fun h ↦ hne (h01.symm.trans h))]
      · by_cases h12 : S_idx = {1, 2}
        · rw [ite_eq_left (Or.inr h12), ite_eq_right h01, ite_eq_left h12]
        · rw [ite_eq_right (not_or.mpr ⟨h01, h12⟩), ite_eq_right h01, ite_eq_right h12]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_eq_left trivial]
  have hsplit0 : ∀ S_idx : Finset (Fin 3),
      (if S_idx = ∅ then 18 else if S_idx = {0, 1} ∨ S_idx = {1, 2} then 3 else 0) =
        (if S_idx = ∅ then 18 else 0) +
        (if S_idx = {0, 1} ∨ S_idx = {1, 2} then 3 else 0) := by
    intro S_idx
    by_cases h0 : S_idx = ∅
    · have hne1 : (∅ : Finset (Fin 3)) ≠ {0, 1} := by decide
      have hne2 : (∅ : Finset (Fin 3)) ≠ {1, 2} := by decide
      rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right (by rw [h0]; exact not_or.mpr ⟨hne1, hne2⟩)]
    · rw [ite_eq_right h0, ite_eq_right h0, zero_add]
  simp_rw [hsplit0, Finset.sum_add_distrib, h1, h2]

/-- Concrete counterexample showing that the unedited boundary sum formula of Section 2 differs
from the true perfect matching count (`18 ≠ 24`). -/
theorem counterexampleBoundaryGraph_ne :
    counterexampleBoundaryGraph.perfectMatchingCount ≠
      uneditedBoundarySum counterexampleBoundaryGraph {x : CounterexampleVertex | x.isLeft}
        (Finset.univ.image (fun i : Fin 3 ↦ Sum.inl (topThreeBottom 3 i))) := by
  rw [counterexampleBoundaryGraph_perfectMatchingCount, counterexampleBoundaryGraph_unedited_sum]
  decide

end BoundaryCounterexample

end Papers.arxiv_2609_38493
