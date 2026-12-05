/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Xin Cheng, Cheng Chi, Ervin
   Győri, Casey Tompkins, Yichen Wang, "The Turán number of the Cartesian product of a star and an
   edge", arXiv:2604.11366v1, https://arxiv.org/abs/2604.11366. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for `arXiv:2604.11366v1`

Canonical definitions and foundational API for formalizing
*The Turán number of the Cartesian product of a star and an edge* (`arXiv:2604.11366v1`).

## Main declarations

* `bookCycleGraph`: the book-like product graph $B_t = K_2 \mathbin{\square} S_t$, isomorphism
  $B_1 \simeq C_4$, bipartiteness, containment in $K_{t+1, t+1}$, and copy constructors.
* `blowUp`, `weightedBlowUp`, `bipBlowUp`, `randMatchBlowUp`: uniform, weighted, bipartite
  unbalanced, and random-matching blow-ups with exact edge counts.
* `commonNeighborsFinset`, `codegree`, `IsGoodSet`: codegrees and good sets ($d(S) \ge |S| + 1$).
* `fourCycles`, `fourCycleSubgraph`, `goodFourCycles`, `goodFourCycleCount`, `bipGoodFourCycles`,
  `bipGoodFourCycleCount`, `auxPairGraph`: counted $C_4$ subgraphs $N(C_4, G)$, $N_i(C_4, G)$,
  and the auxiliary pair graph $G_{uv}$.

## Source correspondence

* `fig:Bt`, `sec:intro`: `bookCycleGraph`
* `sec:lem and notation` (`Notation`): `commonNeighborsFinset`, `codegree`, `IsGoodSet`,
  `goodFourCycleCount`, `bipGoodFourCycleCount`
* `def:blow up`, `subsec: lower bound`: `blowUp`, `bipBlowUp`, `randMatchBlowUp`
* `sec: Bt`: `auxPairGraph`

## Formalization Notes

None.
-/

public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2604_11366

/-! ### The Book-Cycle Graph $B_t = K_2 \mathbin{\square} S_t$ -/

section BookCycleGraph

/-- The Cartesian product $B_t = K_2 \mathbin{\square} S_t$ of an edge $K_2$ and a star $S_t$
with $t$ edges ($t + 1$ vertices), consisting of $t$ copies of $C_4$ sharing one edge. -/
def bookCycleGraph (t : ℕ) : SimpleGraph (Fin 2 × Fin (t + 1)) :=
  (⊤ : SimpleGraph (Fin 2)) □ SimpleGraph.starGraph (0 : Fin (t + 1))

lemma bookCycleGraph_def (t : ℕ) :
    bookCycleGraph t = (⊤ : SimpleGraph (Fin 2)) □ SimpleGraph.starGraph (0 : Fin (t + 1)) := by
  rfl

@[simp]
lemma bookCycleGraph_adj {t : ℕ} {x y : Fin 2 × Fin (t + 1)} :
    (bookCycleGraph t).Adj x y ↔
      (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ ((x.2 ≠ y.2 ∧ (x.2 = 0 ∨ y.2 = 0)) ∧ x.1 = y.1) := by
  simp only [bookCycleGraph_def, SimpleGraph.boxProd_adj, SimpleGraph.top_adj,
    SimpleGraph.starGraph_adj]

private def bookCycleOneToCycleFourEquiv : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := match p with
    | (0, 0) => 0
    | (0, 1) => 1
    | (1, 1) => 2
    | (1, 0) => 3
  invFun i := match i with
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (1, 1)
    | 3 => (1, 0)
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Graph isomorphism between $B_1 = K_2 \mathbin{\square} S_1$ and the 4-cycle $C_4$. -/
def bookCycleGraphOneIsoCycleFour : bookCycleGraph 1 ≃g SimpleGraph.cycleGraph 4 where
  toEquiv := bookCycleOneToCycleFourEquiv
  map_rel_iff' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    rw [SimpleGraph.cycleGraph_adj, bookCycleGraph_adj]
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      dsimp [bookCycleOneToCycleFourEquiv] <;> decide

/-- Being $B_1$-free is equivalent to being $C_4$-free. -/
theorem free_bookCycleGraph_one_iff {V : Type*} {G : SimpleGraph V} :
    (bookCycleGraph 1).Free G ↔ (SimpleGraph.cycleGraph 4).Free G :=
  SimpleGraph.free_congr bookCycleGraphOneIsoCycleFour .refl

/-- Canonical bipartition of $B_t = K_2 \mathbin{\square} S_t$. -/
theorem isBipartiteWith_bookCycleGraph (t : ℕ) :
    (bookCycleGraph t).IsBipartiteWith
      {p : Fin 2 × Fin (t + 1) | (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 ≠ 0)}
      {p : Fin 2 × Fin (t + 1) | (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 ≠ 0)} := by
  constructor
  · rw [Set.disjoint_iff]
    rintro ⟨i, j⟩ ⟨hi1, hi2⟩
    rcases hi1 with ⟨rfl, rfl⟩ | ⟨rfl, hj⟩ <;> rcases hi2 with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> simp_all
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hxy
    rw [bookCycleGraph_adj] at hxy
    dsimp only at hxy ⊢
    rcases hxy with ⟨hne, rfl⟩ | ⟨⟨hne, rfl | rfl⟩, heq⟩
    · fin_cases i <;> fin_cases i'
      · exact absurd rfl hne
      · by_cases hj : j = 0 <;> simp [hj]
      · by_cases hj : j = 0 <;> simp [hj]
      · exact absurd rfl hne
    · subst heq
      fin_cases i
      · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, hne.symm⟩⟩
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, hne.symm⟩⟩
    · subst heq
      fin_cases i
      · exact Or.inr ⟨Or.inr ⟨rfl, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨Or.inr ⟨rfl, hne⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- For every $t \in \mathbb{N}$, $B_t$ is bipartite. -/
theorem isBipartite_bookCycleGraph (t : ℕ) : (bookCycleGraph t).IsBipartite :=
  (isBipartiteWith_bookCycleGraph t).isBipartite

/-- Every $B_t$ embeds into the balanced complete bipartite graph $K_{t+1, t+1}$. -/
theorem bookCycleGraph_isContained_completeBipartiteGraph (t : ℕ) :
    bookCycleGraph t ⊑ completeBipartiteGraph (Fin (t + 1)) (Fin (t + 1)) := by
  let f : Fin 2 × Fin (t + 1) → Fin (t + 1) ⊕ Fin (t + 1) := fun p ↦
    if p.1 = 0 then
      if p.2 = 0 then .inl 0 else .inr p.2
    else
      if p.2 = 0 then .inr 0 else .inl p.2
  refine ⟨{
    toHom :=
      { toFun := f
        map_rel' := by
          rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hxy
          rw [bookCycleGraph_adj] at hxy
          dsimp only at hxy
          rcases hxy with ⟨hne, rfl⟩ | ⟨⟨hne, rfl | rfl⟩, heq⟩
          · fin_cases i₁ <;> fin_cases i₂
            · exact absurd rfl hne
            · by_cases hj : j₁ = 0 <;> simp [f, hj]
            · by_cases hj : j₁ = 0 <;> simp [f, hj]
            · exact absurd rfl hne
          · subst heq
            fin_cases i₁ <;> simp [f, hne.symm]
          · subst heq
            fin_cases i₁ <;> simp [f, hne] }
    injective' := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ (h : f _ = f _)
      fin_cases i₁ <;> fin_cases i₂ <;> by_cases h₁ : j₁ = 0 <;> by_cases h₂ : j₂ = 0 <;>
        simp_all [f] }⟩

/-- Construct a copy of $B_t$ in $G$ from a root edge $uv$ and $t$ pairwise disjoint $4$-cycles
$u x_k y_k v$ ($k \in \mathrm{Fin}\,t$). -/
def copyBookCycleGraph {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (u v : V) (x y : Fin t → V)
    (huv : G.Adj u v)
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hux : ∀ k, u ≠ x k) (hvx : ∀ k, v ≠ x k)
    (huy : ∀ k, u ≠ y k) (hvy : ∀ k, v ≠ y k)
    (hxy_disj : ∀ j k, x j ≠ y k)
    (hadj_ux : ∀ k, G.Adj u (x k))
    (hadj_xy : ∀ k, G.Adj (x k) (y k))
    (hadj_yv : ∀ k, G.Adj (y k) v) :
    SimpleGraph.Copy (bookCycleGraph t) G :=
  let g : Fin 2 × Fin (t + 1) → V := fun p ↦ match p with
    | (0, ⟨0, _⟩) => u
    | (1, ⟨0, _⟩) => v
    | (0, ⟨k + 1, hk⟩) => x ⟨k, Nat.succ_lt_succ_iff.mp hk⟩
    | (1, ⟨k + 1, hk⟩) => y ⟨k, Nat.succ_lt_succ_iff.mp hk⟩
  { toHom :=
      { toFun := g
        map_rel' := by
          rintro ⟨i₁, ⟨j₁, hj₁⟩⟩ ⟨i₂, ⟨j₂, hj₂⟩⟩ hrel
          rw [bookCycleGraph_adj] at hrel
          fin_cases i₁ <;> fin_cases i₂ <;> rcases j₁ with _ | j₁ <;> rcases j₂ with _ | j₂ <;>
            dsimp only [g] at hrel ⊢
          · simp at hrel
          · exact hadj_ux _
          · exact (hadj_ux _).symm
          · exfalso; rcases hrel with ⟨h, _⟩ | ⟨⟨_, h | h⟩, _⟩ <;> simp_all
          · exact huv
          · exfalso; rcases hrel with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
          · exfalso; rcases hrel with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
          · rcases hrel with ⟨_, h⟩ | ⟨_, h⟩
            · have heq : (⟨j₁, Nat.succ_lt_succ_iff.mp hj₁⟩ : Fin t) =
                  ⟨j₂, Nat.succ_lt_succ_iff.mp hj₂⟩ := by simp_all [Fin.ext_iff]
              rw [heq]
              exact hadj_xy _
            · exact absurd h (by decide)
          · exact huv.symm
          · exfalso; rcases hrel with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
          · exfalso; rcases hrel with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
          · rcases hrel with ⟨_, h⟩ | ⟨_, h⟩
            · have heq : (⟨j₁, Nat.succ_lt_succ_iff.mp hj₁⟩ : Fin t) =
                  ⟨j₂, Nat.succ_lt_succ_iff.mp hj₂⟩ := by simp_all [Fin.ext_iff]
              rw [← heq]
              exact (hadj_xy _).symm
            · exact absurd h (by decide)
          · simp at hrel
          · exact (hadj_yv _).symm
          · exact hadj_yv _
          · exfalso; rcases hrel with ⟨h, _⟩ | ⟨⟨_, h | h⟩, _⟩ <;> simp_all }
    injective' := by
      rintro ⟨i₁, ⟨j₁, hj₁⟩⟩ ⟨i₂, ⟨j₂, hj₂⟩⟩ (h : g _ = g _)
      fin_cases i₁ <;> fin_cases i₂ <;> rcases j₁ with _ | j₁ <;> rcases j₂ with _ | j₂ <;>
        dsimp only [g] at h
      · rfl
      · exact absurd h (hux _)
      · exact absurd h.symm (hux _)
      · have := hx_inj h; simp_all [Fin.ext_iff]
      · exact absurd h huv.ne
      · exact absurd h (huy _)
      · exact absurd h.symm (hvx _)
      · exact absurd h (hxy_disj _ _)
      · exact absurd h.symm huv.ne
      · exact absurd h (hvx _)
      · exact absurd h.symm (huy _)
      · exact absurd h.symm (hxy_disj _ _)
      · rfl
      · exact absurd h (hvy _)
      · exact absurd h.symm (hvy _)
      · have := hy_inj h; simp_all [Fin.ext_iff] }

/-- Extract an explicit $B_t$ configuration from `¬ (bookCycleGraph t).Free G`. -/
theorem exists_of_not_free_bookCycleGraph {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (h : ¬ (bookCycleGraph t).Free G) :
    ∃ (u v : V) (x y : Fin t → V),
      G.Adj u v ∧
      Function.Injective x ∧ Function.Injective y ∧
      (∀ k, u ≠ x k) ∧ (∀ k, v ≠ x k) ∧
      (∀ k, u ≠ y k) ∧ (∀ k, v ≠ y k) ∧
      (∀ j k, x j ≠ y k) ∧
      (∀ k, G.Adj u (x k)) ∧ (∀ k, G.Adj (x k) (y k)) ∧ (∀ k, G.Adj (y k) v) := by
  rw [SimpleGraph.Free, not_not] at h
  obtain ⟨f⟩ := h
  refine ⟨f (0, 0), f (1, 0), fun k ↦ f (0, k.succ), fun k ↦ f (1, k.succ), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact f.toHom.map_adj (bookCycleGraph_adj.mpr (Or.inl ⟨by simp, rfl⟩))
  · intro j k hjk; exact Fin.succ_inj.mp (Prod.ext_iff.mp (f.injective hjk)).2
  · intro j k hjk; exact Fin.succ_inj.mp (Prod.ext_iff.mp (f.injective hjk)).2
  · intro k heq; exact absurd (Prod.ext_iff.mp (f.injective heq)).2 (Fin.succ_ne_zero k).symm
  · intro k heq
    have h1 : (1 : Fin 2) = 0 := (Prod.ext_iff.mp (f.injective heq)).1
    nomatch h1
  · intro k heq
    have h1 : (0 : Fin 2) = 1 := (Prod.ext_iff.mp (f.injective heq)).1
    nomatch h1
  · intro k heq; exact absurd (Prod.ext_iff.mp (f.injective heq)).2 (Fin.succ_ne_zero k).symm
  · intro j k heq
    have h1 : (0 : Fin 2) = 1 := (Prod.ext_iff.mp (f.injective heq)).1
    nomatch h1
  · intro k
    exact f.toHom.map_adj
      (bookCycleGraph_adj.mpr (Or.inr ⟨⟨(Fin.succ_ne_zero k).symm, Or.inl rfl⟩, rfl⟩))
  · intro k
    exact f.toHom.map_adj (bookCycleGraph_adj.mpr (Or.inl ⟨by simp, rfl⟩))
  · intro k
    exact f.toHom.map_adj
      (bookCycleGraph_adj.mpr (Or.inr ⟨⟨Fin.succ_ne_zero k, Or.inr rfl⟩, rfl⟩))

end BookCycleGraph

/-! ### Blow-Up Constructions -/

section BlowUps

/-- The uniform $s$-blow-up $G(s)$ of a graph $G$, replacing each vertex with an independent set
of size $s$ and each edge with $K_{s, s}$. -/
def blowUp {V : Type*} (G : SimpleGraph V) (s : ℕ) : SimpleGraph (V × Fin s) where
  Adj p q := G.Adj p.1 q.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p h ↦ G.loopless.irrefl p.1 h⟩

@[simp]
lemma blowUp_adj {V : Type*} {G : SimpleGraph V} {s : ℕ} {p q : V × Fin s} :
    (blowUp G s).Adj p q ↔ G.Adj p.1 q.1 := by
  rfl

/-- Decidable adjacency on `blowUp G s`. -/
instance instDecidableRelBlowUpAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) : DecidableRel (blowUp G s).Adj :=
  fun _ _ ↦ decidable_of_iff _ blowUp_adj.symm

/-- A bipartition $(X, Y)$ of $G$ lifts to a bipartition of $G(s)$. -/
theorem isBipartiteWith_blowUp {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (h : G.IsBipartiteWith X Y) (s : ℕ) :
    (blowUp G s).IsBipartiteWith {p : V × Fin s | p.1 ∈ X} {p : V × Fin s | p.1 ∈ Y} where
  disjoint := Set.disjoint_iff.mpr fun _ ⟨hpX, hpY⟩ ↦ Set.disjoint_left.mp h.disjoint hpX hpY
  mem_of_adj _ _ hadj := h.mem_of_adj (blowUp_adj.mp hadj)

/-- The uniform blow-up of a bipartite graph is bipartite. -/
theorem isBipartite_blowUp {V : Type*} {G : SimpleGraph V} (h : G.IsBipartite) (s : ℕ) :
    (blowUp G s).IsBipartite := by
  obtain ⟨X, Y, hXY⟩ := h.exists_isBipartiteWith
  exact (isBipartiteWith_blowUp hXY s).isBipartite

/-- The uniform $s$-blow-up multiplies the number of edges by $s^2$. -/
theorem card_edgeFinset_blowUp {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    #(blowUp G s).edgeFinset = s ^ 2 * #G.edgeFinset := by
  classical
  have hdeg (p : V × Fin s) : (blowUp G s).degree p = s * G.degree p.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (blowUp G s).neighborFinset p = G.neighborFinset p.1 ×ˢ Finset.univ := by
      ext q; simp
    rw [hset, Finset.card_product, Finset.card_fin, mul_comm]
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (blowUp G s)
  have hhandG := SimpleGraph.sum_degrees_eq_twice_card_edges G
  simp_rw [hdeg] at hhand
  rw [Fintype.sum_prod_type] at hhand
  have hsum : (∑ x : V, ∑ _ : Fin s, s * G.degree x) = s ^ 2 * ∑ x : V, G.degree x := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [hsum, hhandG] at hhand
  have : 2 * #(blowUp G s).edgeFinset = 2 * (s ^ 2 * #G.edgeFinset) := by
    calc
      2 * #(blowUp G s).edgeFinset = s ^ 2 * (2 * #G.edgeFinset) := hhand.symm
      _ = 2 * (s ^ 2 * #G.edgeFinset) := by ring
  omega

/-- Vertex-weighted blow-up replacing each vertex $u$ by an independent set of size $w(u)$. -/
def weightedBlowUp {V : Type*} (G : SimpleGraph V) (w : V → ℕ) :
    SimpleGraph (Σ u : V, Fin (w u)) where
  Adj p q := G.Adj p.1 q.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p h ↦ G.loopless.irrefl p.1 h⟩

@[simp]
lemma weightedBlowUp_adj {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {p q : Σ u : V, Fin (w u)} :
    (weightedBlowUp G w).Adj p q ↔ G.Adj p.1 q.1 := by
  rfl

/-- Decidable adjacency on `weightedBlowUp G w`. -/
instance instDecidableRelWeightedBlowUpAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) : DecidableRel (weightedBlowUp G w).Adj :=
  fun _ _ ↦ decidable_of_iff _ weightedBlowUp_adj.symm

/-- Unbalanced bipartite $(a, b)$-blow-up $G(a, b)$ with respect to a part $X \subseteq V$. -/
def bipBlowUp {V : Type*} (G : SimpleGraph V) (X : Set V) [DecidablePred (· ∈ X)]
    (a b : ℕ) : SimpleGraph (Σ u : V, Fin (if u ∈ X then a else b)) :=
  weightedBlowUp G (fun u ↦ if u ∈ X then a else b)

lemma bipBlowUp_def {V : Type*} (G : SimpleGraph V) (X : Set V) [DecidablePred (· ∈ X)]
    (a b : ℕ) :
    bipBlowUp G X a b = weightedBlowUp G (fun u ↦ if u ∈ X then a else b) := by
  rfl

@[simp]
lemma bipBlowUp_adj {V : Type*} {G : SimpleGraph V} {X : Set V} [DecidablePred (· ∈ X)]
    {a b : ℕ} {p q : Σ u : V, Fin (if u ∈ X then a else b)} :
    (bipBlowUp G X a b).Adj p q ↔ G.Adj p.1 q.1 := by
  rfl

/-- Decidable adjacency on `bipBlowUp G X a b`. -/
instance instDecidableRelBipBlowUpAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Set V) [DecidablePred (· ∈ X)] (a b : ℕ) : DecidableRel (bipBlowUp G X a b).Adj :=
  fun _ _ ↦ decidable_of_iff _ bipBlowUp_adj.symm

/-- Bipartition of $G(a, b)$ lifted from $(X, Y)$ of $G$. -/
theorem isBipartiteWith_bipBlowUp {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    [DecidablePred (· ∈ X)] (h : G.IsBipartiteWith X Y) (a b : ℕ) :
    (bipBlowUp G X a b).IsBipartiteWith
      {p : Σ u : V, Fin (if u ∈ X then a else b) | p.1 ∈ X}
      {p : Σ u : V, Fin (if u ∈ X then a else b) | p.1 ∈ Y} where
  disjoint := Set.disjoint_iff.mpr fun _ ⟨hpX, hpY⟩ ↦ Set.disjoint_left.mp h.disjoint hpX hpY
  mem_of_adj _ _ hadj := h.mem_of_adj (bipBlowUp_adj.mp hadj)

/-- The $(a, b)$-blow-up of a graph admitting a bipartition $(X, Y)$ is bipartite. -/
theorem isBipartite_bipBlowUp {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    [DecidablePred (· ∈ X)] (h : G.IsBipartiteWith X Y) (a b : ℕ) :
    (bipBlowUp G X a b).IsBipartite :=
  (isBipartiteWith_bipBlowUp h a b).isBipartite

/-- Exact edge count of the bipartite $(a, b)$-blow-up $G(a, b)$: $e(G(a, b)) = a b \cdot e(G)$. -/
theorem card_edgeFinset_bipBlowUp {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Set V} [DecidablePred (· ∈ X)]
    (h : G.IsBipartiteWith X Y) (a b : ℕ) :
    #(bipBlowUp G X a b).edgeFinset = a * b * #G.edgeFinset := by
  classical
  have hnb (p : Σ u : V, Fin (if u ∈ X then a else b)) :
      (bipBlowUp G X a b).neighborFinset p =
        (G.neighborFinset p.1).sigma (fun _ ↦ Finset.univ) := by
    ext q
    simp [SimpleGraph.mem_neighborFinset]
  have hdeg (p : Σ u : V, Fin (if u ∈ X then a else b)) :
      (bipBlowUp G X a b).degree p =
        ∑ v ∈ G.neighborFinset p.1, (if v ∈ X then a else b) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_sigma]
    simp
  have hdegX {u : V} (hu : u ∈ X) (i : Fin (if u ∈ X then a else b)) :
      (bipBlowUp G X a b).degree ⟨u, i⟩ = b * G.degree u := by
    rw [hdeg]
    have hsum : ∑ v ∈ G.neighborFinset u, (if v ∈ X then a else b) =
        ∑ _v ∈ G.neighborFinset u, b := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
      have hvY : v ∈ Y := h.mem_of_mem_adj hu hadj
      have hvX : v ∉ X := fun hx ↦ Set.disjoint_left.mp h.disjoint hx hvY
      simp [hvX]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, SimpleGraph.card_neighborFinset_eq_degree]
  have hdegNX {u : V} (hu : u ∉ X) (i : Fin (if u ∈ X then a else b)) :
      (bipBlowUp G X a b).degree ⟨u, i⟩ = a * G.degree u := by
    rw [hdeg]
    have hsum : ∑ v ∈ G.neighborFinset u, (if v ∈ X then a else b) =
        ∑ _v ∈ G.neighborFinset u, a := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
      rcases h.mem_of_adj hadj with ⟨hx, _⟩ | ⟨_, hx⟩
      · exact absurd hx hu
      · simp [hx]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, SimpleGraph.card_neighborFinset_eq_degree]
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (bipBlowUp G X a b)
  rw [Fintype.sum_sigma] at hhand
  let Xf : Finset V := Finset.univ.filter (· ∈ X)
  let Yf : Finset V := Finset.univ.filter (· ∈ Y)
  have hXf : (Xf : Set V) = X := by ext u; simp [Xf]
  have hYf : (Yf : Set V) = Y := by ext u; simp [Yf]
  have hXYf : G.IsBipartiteWith (Xf : Set V) (Yf : Set V) := by rwa [hXf, hYf]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ X))
    (f := fun u ↦ ∑ i : Fin (if u ∈ X then a else b), (bipBlowUp G X a b).degree ⟨u, i⟩)
  have hpartX : (∑ u ∈ Xf, ∑ i : Fin (if u ∈ X then a else b),
      (bipBlowUp G X a b).degree ⟨u, i⟩) = a * b * #G.edgeFinset := by
    have h1 : ∀ u ∈ Xf, ∑ i : Fin (if u ∈ X then a else b),
        (bipBlowUp G X a b).degree ⟨u, i⟩ = a * b * G.degree u := by
      intro u hu
      have huX : u ∈ X := (Finset.mem_filter.mp hu).2
      have hcon : ∀ i : Fin (if u ∈ X then a else b),
          (bipBlowUp G X a b).degree ⟨u, i⟩ = b * G.degree u := fun i ↦ hdegX huX i
      rw [Finset.sum_congr rfl fun i _ ↦ hcon i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      simp only [huX, ↓reduceIte, smul_eq_mul, mul_assoc]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
      SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hXYf]
  have hpartNX : (∑ u ∈ Finset.univ.filter (· ∉ X),
      ∑ i : Fin (if u ∈ X then a else b), (bipBlowUp G X a b).degree ⟨u, i⟩) =
      a * b * #G.edgeFinset := by
    have h1 : ∀ u ∈ Finset.univ.filter (· ∉ X),
        ∑ i : Fin (if u ∈ X then a else b), (bipBlowUp G X a b).degree ⟨u, i⟩ =
          a * b * G.degree u := by
      intro u hu
      have huX : u ∉ X := (Finset.mem_filter.mp hu).2
      have hcon : ∀ i : Fin (if u ∈ X then a else b),
          (bipBlowUp G X a b).degree ⟨u, i⟩ = a * G.degree u := fun i ↦ hdegNX huX i
      rw [Finset.sum_congr rfl fun i _ ↦ hcon i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      simp only [huX, ↓reduceIte, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have hsumY : ∑ u ∈ Finset.univ.filter (· ∉ X), G.degree u = ∑ u ∈ Yf, G.degree u := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (fun u hu ↦ ?_) (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Yf, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact fun hx ↦ Set.disjoint_left.mp h.disjoint hx hu
      · simp only [Yf, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        by_contra hne
        have hpos : 0 < G.degree u := Nat.pos_of_ne_zero hne
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hpos
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
        rcases h.mem_of_adj hadj with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact hu.1 hx
        · exact hu.2 hy
    rw [hsumY, SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hXYf]
  have hsum : ∑ u : V, ∑ i : Fin (if u ∈ X then a else b),
      (bipBlowUp G X a b).degree ⟨u, i⟩ = 2 * (a * b * #G.edgeFinset) := by
    rw [← hsplit]
    change (∑ u ∈ Xf, _) + (∑ u ∈ Finset.univ.filter (· ∉ X), _) = _
    rw [hpartX, hpartNX, two_mul]
  rw [hsum] at hhand
  omega

/-- Modified $(s, s+1)$-blow-up along $A \subseteq V(G)$ used for the $B_{2s}$-free lower bound:
vertices outside $A$ have $s$ copies, vertices in $A$ have $s + 1$ copies, and edges between
two vertices in $A$ form $K_{s+1, s+1}$ minus a perfect matching. -/
def randMatchBlowUp {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A : Finset V) (s : ℕ) :
    SimpleGraph (Σ u : V, Fin (if u ∈ A then s + 1 else s)) where
  Adj p q := G.Adj p.1 q.1 ∧ (p.1 ∈ A → q.1 ∈ A → p.2.val ≠ q.2.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hq hp heq ↦ h.2 hp hq heq.symm⟩⟩
  loopless := ⟨fun p h ↦ G.loopless.irrefl p.1 h.1⟩

@[simp]
lemma randMatchBlowUp_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    {s : ℕ} {p q : Σ u : V, Fin (if u ∈ A then s + 1 else s)} :
    (randMatchBlowUp G A s).Adj p q ↔
      G.Adj p.1 q.1 ∧ (p.1 ∈ A → q.1 ∈ A → p.2.val ≠ q.2.val) := by
  rfl

/-- Decidable adjacency on `randMatchBlowUp G A s`. -/
instance instDecidableRelRandMatchBlowUpAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (s : ℕ) :
    DecidableRel (randMatchBlowUp G A s).Adj :=
  fun _ _ ↦ decidable_of_iff _ randMatchBlowUp_adj.symm

/-- Exact edge count of the random-matching blow-up `randMatchBlowUp G A s`. -/
theorem card_edgeFinset_randMatchBlowUp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (s : ℕ) :
    #(randMatchBlowUp G A s).edgeFinset =
      s ^ 2 * #G.edgeFinset +
        s * #(G.edgeFinset.filter fun e ↦ ∃ u ∈ e, u ∈ A) := by
  classical
  let H := randMatchBlowUp G A s
  have hdegA {u : V} (hu : u ∈ A) (i : Fin (if u ∈ A then s + 1 else s)) :
      H.degree ⟨u, i⟩ = s * G.degree u := by
    have hnb : H.neighborFinset ⟨u, i⟩ =
        (G.neighborFinset u).sigma fun v ↦
          Finset.univ.filter fun j : Fin (if v ∈ A then s + 1 else s) ↦
            (v ∈ A → i.val ≠ j.val) := by
      ext q
      simp [H, SimpleGraph.mem_neighborFinset, hu]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_sigma]
    have hterm : ∀ v ∈ G.neighborFinset u,
        (Finset.univ.filter fun j : Fin (if v ∈ A then s + 1 else s) ↦
          (v ∈ A → i.val ≠ j.val)).card = s := by
      intro v _
      by_cases hv : v ∈ A
      · have hsub : (Finset.univ.filter fun j : Fin (if v ∈ A then s + 1 else s) ↦
            (v ∈ A → i.val ≠ j.val)) = Finset.univ.erase ⟨i.val, by
              simpa [hv] using (by simpa [hu] using i.isLt : i.val < s + 1)⟩ := by
          ext j
          simp [hv, Fin.ext_iff, eq_comm]
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
        simp only [hv, ↓reduceIte]
        omega
      · simp [hv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hdegNA {u : V} (hu : u ∉ A) (i : Fin (if u ∈ A then s + 1 else s)) :
      H.degree ⟨u, i⟩ = s * G.degree u + #(G.neighborFinset u ∩ A) := by
    have hnb : H.neighborFinset ⟨u, i⟩ =
        (G.neighborFinset u).sigma fun v ↦ Finset.univ := by
      ext q
      simp [H, SimpleGraph.mem_neighborFinset, hu]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_sigma]
    have hterm : ∀ v ∈ G.neighborFinset u,
        (Finset.univ : Finset (Fin (if v ∈ A then s + 1 else s))).card =
          s + (if v ∈ A then 1 else 0) := by
      intro v _
      rw [Finset.card_univ, Fintype.card_fin]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_comm, SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ ↦ x) ?_ ?_ ?_ ?_
    · intro x hx; simpa [Finset.mem_inter, Finset.mem_filter] using hx
    · intro _ _ _ _ h; exact h
    · intro x hx; exact ⟨x, by simpa [Finset.mem_inter, Finset.mem_filter] using hx, rfl⟩
    · intro _ _; rfl
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges H
  rw [Fintype.sum_sigma] at hhand
  have htermSum (u : V) :
      (∑ i : Fin (if u ∈ A then s + 1 else s), H.degree ⟨u, i⟩) =
        s ^ 2 * G.degree u +
          s * (if u ∈ A then G.degree u else #(G.neighborFinset u ∩ A)) := by
    by_cases hu : u ∈ A
    · have hcon : ∀ i : Fin (if u ∈ A then s + 1 else s), H.degree ⟨u, i⟩ = s * G.degree u :=
        fun i ↦ hdegA hu i
      rw [Finset.sum_congr rfl fun i _ ↦ hcon i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      simp only [hu, ↓reduceIte, smul_eq_mul]
      ring
    · have hcon : ∀ i : Fin (if u ∈ A then s + 1 else s),
          H.degree ⟨u, i⟩ = s * G.degree u + #(G.neighborFinset u ∩ A) :=
        fun i ↦ hdegNA hu i
      rw [Finset.sum_congr rfl fun i _ ↦ hcon i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      simp only [hu, ↓reduceIte, smul_eq_mul]
      ring
  simp_rw [htermSum, Finset.sum_add_distrib, ← Finset.mul_sum] at hhand
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges G] at hhand
  have hit : ∑ u : V, (if u ∈ A then G.degree u else #(G.neighborFinset u ∩ A)) =
      2 * #(G.edgeFinset.filter fun e ↦ ∃ u ∈ e, u ∈ A) := by
    have hcount : ∀ u : V, (if u ∈ A then G.degree u else #(G.neighborFinset u ∩ A)) =
        #(Finset.univ.filter fun v : V ↦ G.Adj u v ∧ (u ∈ A ∨ v ∈ A)) := by
      intro u
      by_cases hu : u ∈ A
      · simp only [hu, ↓reduceIte, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      · simp only [hu, ↓reduceIte]
        congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
    simp_rw [hcount]
    have hpair : (∑ u : V, #(Finset.univ.filter fun v : V ↦ G.Adj u v ∧ (u ∈ A ∨ v ∈ A))) =
        #(Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ (p.1 ∈ A ∨ p.2 ∈ A)) := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun ⟨u, v⟩ _ ↦ (u, v)) ?_ ?_ ?_
      · intro ⟨u, v⟩ huv; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
          true_and] at huv ⊢; exact huv
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; simp only [Prod.mk.injEq] at h; simp [h.1, h.2]
      · intro ⟨u, v⟩ huv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
        exact ⟨⟨u, v⟩, by simp [huv], rfl⟩
    rw [hpair]
    let E := G.edgeFinset.filter fun e ↦ ∃ u ∈ e, u ∈ A
    have hcardE : #(Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ (p.1 ∈ A ∨ p.2 ∈ A)) =
        ∑ e ∈ E, #((Finset.univ : Finset (V × V)).filter fun p ↦ s(p.1, p.2) = e) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, E,
          SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨huv, hA⟩
          refine ⟨s(u, v), ⟨huv, ?_⟩, rfl⟩
          rcases hA with hu | hv
          · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
          · exact ⟨v, Sym2.mem_mk_right u v, hv⟩
        · rintro ⟨e, ⟨heG, ⟨w, hw, hwA⟩⟩, rfl⟩
          refine ⟨heG, ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> tauto
      · intro e₁ _ e₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact hne (hp₁.2.symm.trans hp₂.2)
    rw [hcardE]
    have hfib : ∀ e ∈ E,
        #((Finset.univ : Finset (V × V)).filter fun p ↦ s(p.1, p.2) = e) = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp
          (Finset.mem_filter.mp he).1)
        have hne : u ≠ v := hadj.ne
        have hset : (Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) = s(u, v)) =
            {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
        rw [hset, Finset.card_pair]
        intro h; exact hne (Prod.ext_iff.mp h).1
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hit] at hhand
  have hgoal : 2 * #H.edgeFinset = 2 * (s ^ 2 * #G.edgeFinset +
      s * #(G.edgeFinset.filter fun e ↦ ∃ u ∈ e, u ∈ A)) := by
    calc
      2 * #H.edgeFinset = s ^ 2 * (2 * #G.edgeFinset) +
          s * (2 * #(G.edgeFinset.filter fun e ↦ ∃ u ∈ e, u ∈ A)) := hhand.symm
      _ = 2 * (s ^ 2 * #G.edgeFinset +
          s * #(G.edgeFinset.filter fun e ↦ ∃ u ∈ e, u ∈ A)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by decide) hgoal

end BlowUps

/-! ### Codegrees and Good Sets -/

section CodegreeAndGoodSets

variable {V : Type*} [Fintype V]

/-- Common neighbors $N_G(S) = \{v \in V \mid \forall u \in S,\, uv \in E(G)\}$ of a finite
vertex subset $S$. -/
def commonNeighborsFinset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ ∀ u ∈ S, G.Adj u v

lemma commonNeighborsFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    commonNeighborsFinset G S = Finset.univ.filter fun v ↦ ∀ u ∈ S, G.Adj u v := by
  rfl

@[simp]
lemma mem_commonNeighborsFinset {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v : V} :
    v ∈ commonNeighborsFinset G S ↔ ∀ u ∈ S, G.Adj u v := by
  simp [commonNeighborsFinset_def]

@[simp]
lemma commonNeighborsFinset_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    commonNeighborsFinset G {u} = G.neighborFinset u := by
  ext v; simp [SimpleGraph.mem_neighborFinset]

lemma commonNeighborsFinset_pair [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    commonNeighborsFinset G {u, v} = G.neighborFinset u ∩ G.neighborFinset v := by
  ext w; simp [SimpleGraph.mem_neighborFinset]

theorem not_mem_commonNeighborsFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {u : V} (hu : u ∈ S) : u ∉ commonNeighborsFinset G S :=
  fun h ↦ G.loopless.irrefl u ((mem_commonNeighborsFinset.mp h) u hu)

theorem disjoint_commonNeighborsFinset {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) :
    Disjoint S (commonNeighborsFinset G S) :=
  Finset.disjoint_left.mpr fun _ hu hN ↦ not_mem_commonNeighborsFinset hu hN

theorem commonNeighborsFinset_subset_of_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    commonNeighborsFinset G S₂ ⊆ commonNeighborsFinset G S₁ :=
  fun _ hv ↦ mem_commonNeighborsFinset.mpr fun u hu ↦ mem_commonNeighborsFinset.mp hv u (h hu)

/-- The codegree $d_G(S) = |N_G(S)|$ of a vertex set $S$. -/
def codegree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  #(commonNeighborsFinset G S)

lemma codegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    codegree G S = #(commonNeighborsFinset G S) := by
  rfl

@[simp]
lemma codegree_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    codegree G {u} = G.degree u := by
  rw [codegree_def, commonNeighborsFinset_singleton, SimpleGraph.card_neighborFinset_eq_degree]

lemma codegree_pair [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    codegree G {u, v} = #(G.neighborFinset u ∩ G.neighborFinset v) := by
  rw [codegree_def, commonNeighborsFinset_pair]

theorem codegree_le_of_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) : codegree G S₂ ≤ codegree G S₁ :=
  Finset.card_le_card (commonNeighborsFinset_subset_of_subset h)

/-- A vertex set $S$ is *good* in $G$ if its codegree satisfies $d(S) \ge |S| + 1$. -/
def IsGoodSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  S.card + 1 ≤ codegree G S

lemma isGoodSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    IsGoodSet G S = (S.card + 1 ≤ codegree G S) := by
  rfl

@[simp]
lemma isGoodSet_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} :
    IsGoodSet G S ↔ S.card + 1 ≤ codegree G S := by
  rfl

/-- Decidability of `IsGoodSet G S`. -/
instance instDecidableIsGoodSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Decidable (IsGoodSet G S) :=
  decidable_of_iff _ isGoodSet_iff.symm

end CodegreeAndGoodSets

/-! ### Good $C_4$ Subgraphs and Auxiliary Pair Graph $G_{uv}$ -/

section FourCyclesAndPairGraph

/-- Explicit $C_4$ subgraph of $G$ formed by opposite vertex pairs $\{u_1, u_2\}$ and
$\{v_1, v_2\}$ with all four cross edges present. -/
def fourCycleSubgraph {V : Type*} (G : SimpleGraph V) {u₁ u₂ v₁ v₂ : V}
    (hu₁v₁ : G.Adj u₁ v₁) (hu₁v₂ : G.Adj u₁ v₂)
    (hu₂v₁ : G.Adj u₂ v₁) (hu₂v₂ : G.Adj u₂ v₂) : G.Subgraph where
  verts := {u₁, u₂, v₁, v₂}
  Adj x y := ((x = u₁ ∨ x = u₂) ∧ (y = v₁ ∨ y = v₂)) ∨
      ((y = u₁ ∨ y = u₂) ∧ (x = v₁ ∨ x = v₂))
  adj_sub := by
    rintro x y (⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩)
    · exact hu₁v₁
    · exact hu₁v₂
    · exact hu₂v₁
    · exact hu₂v₂
    · exact hu₁v₁.symm
    · exact hu₁v₂.symm
    · exact hu₂v₁.symm
    · exact hu₂v₂.symm
  edge_vert := by
    rintro x y (⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩) <;> simp
  symm := ⟨by
    rintro x y (h | h)
    · exact Or.inr h
    · exact Or.inl h⟩

@[simp]
lemma verts_fourCycleSubgraph {V : Type*} (G : SimpleGraph V) {u₁ u₂ v₁ v₂ : V}
    (hu₁v₁ : G.Adj u₁ v₁) (hu₁v₂ : G.Adj u₁ v₂)
    (hu₂v₁ : G.Adj u₂ v₁) (hu₂v₂ : G.Adj u₂ v₂) :
    (fourCycleSubgraph G hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂).verts = {u₁, u₂, v₁, v₂} := by
  rfl

@[simp]
lemma adj_fourCycleSubgraph {V : Type*} (G : SimpleGraph V) {u₁ u₂ v₁ v₂ : V}
    (hu₁v₁ : G.Adj u₁ v₁) (hu₁v₂ : G.Adj u₁ v₂)
    (hu₂v₁ : G.Adj u₂ v₁) (hu₂v₂ : G.Adj u₂ v₂) (x y : V) :
    (fourCycleSubgraph G hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂).Adj x y ↔
      ((x = u₁ ∨ x = u₂) ∧ (y = v₁ ∨ y = v₂)) ∨
        ((y = u₁ ∨ y = u₂) ∧ (x = v₁ ∨ x = v₂)) := by
  rfl

/-- Equality criterion for two `fourCycleSubgraph` instances: their opposite pairs agree up to
swapping sides. -/
theorem fourCycleSubgraph_eq_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u₁ u₂ v₁ v₂ a₁ a₂ b₁ b₂ : V}
    (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂)
    (h11 : u₁ ≠ v₁) (h12 : u₁ ≠ v₂) (h21 : u₂ ≠ v₁) (h22 : u₂ ≠ v₂)
    (ha11 : a₁ ≠ b₁) (ha12 : a₁ ≠ b₂) (ha21 : a₂ ≠ b₁) (ha22 : a₂ ≠ b₂)
    (hu₁v₁ : G.Adj u₁ v₁) (hu₁v₂ : G.Adj u₁ v₂)
    (hu₂v₁ : G.Adj u₂ v₁) (hu₂v₂ : G.Adj u₂ v₂)
    (ha₁b₁ : G.Adj a₁ b₁) (ha₁b₂ : G.Adj a₁ b₂)
    (ha₂b₁ : G.Adj a₂ b₁) (ha₂b₂ : G.Adj a₂ b₂) :
    fourCycleSubgraph G hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂ =
        fourCycleSubgraph G ha₁b₁ ha₁b₂ ha₂b₁ ha₂b₂ ↔
      (({u₁, u₂} : Finset V) = {a₁, a₂} ∧ ({v₁, v₂} : Finset V) = {b₁, b₂}) ∨
        (({u₁, u₂} : Finset V) = {b₁, b₂} ∧ ({v₁, v₂} : Finset V) = {a₁, a₂}) := by
  constructor
  · intro heq
    have hvmem (x : V) :
        (x = u₁ ∨ x = u₂ ∨ x = v₁ ∨ x = v₂) ↔ (x = a₁ ∨ x = a₂ ∨ x = b₁ ∨ x = b₂) := by
      simpa only [verts_fourCycleSubgraph, Set.mem_insert_iff, Set.mem_singleton_iff] using
        Set.ext_iff.mp (congrArg SimpleGraph.Subgraph.verts heq) x
    have hadj_iff (x y : V) :
        (((x = u₁ ∨ x = u₂) ∧ (y = v₁ ∨ y = v₂)) ∨
          ((y = u₁ ∨ y = u₂) ∧ (x = v₁ ∨ x = v₂))) ↔
        (((x = a₁ ∨ x = a₂) ∧ (y = b₁ ∨ y = b₂)) ∨
          ((y = a₁ ∨ y = a₂) ∧ (x = b₁ ∨ x = b₂))) := by
      simpa only [adj_fourCycleSubgraph] using
        Eq.to_iff (congrFun (congrFun (congrArg SimpleGraph.Subgraph.Adj heq) x) y)
    have hu₁m : (u₁ = a₁ ∨ u₁ = a₂) ∨ (u₁ = b₁ ∨ u₁ = b₂) := by
      rcases (hvmem u₁).mp (Or.inl rfl) with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hu₂m : (u₂ = a₁ ∨ u₂ = a₂) ∨ (u₂ = b₁ ∨ u₂ = b₂) := by
      rcases (hvmem u₂).mp (Or.inr (Or.inl rfl)) with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hnot_u : ¬ (((u₁ = a₁ ∨ u₁ = a₂) ∧ (u₂ = b₁ ∨ u₂ = b₂)) ∨
        ((u₂ = a₁ ∨ u₂ = a₂) ∧ (u₁ = b₁ ∨ u₁ = b₂))) := by
      rw [← hadj_iff]
      simp [hu, h11, h12, h21, h22]
    have hadj_u₁v₁ : ((u₁ = a₁ ∨ u₁ = a₂) ∧ (v₁ = b₁ ∨ v₁ = b₂)) ∨
        ((v₁ = a₁ ∨ v₁ = a₂) ∧ (u₁ = b₁ ∨ u₁ = b₂)) :=
      (hadj_iff u₁ v₁).mp (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩)
    have hadj_u₁v₂ : ((u₁ = a₁ ∨ u₁ = a₂) ∧ (v₂ = b₁ ∨ v₂ = b₂)) ∨
        ((v₂ = a₁ ∨ v₂ = a₂) ∧ (u₁ = b₁ ∨ u₁ = b₂)) :=
      (hadj_iff u₁ v₂).mp (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩)
    have heqSet {p q x y : V} (hp : p = x ∨ p = y) (hq : q = x ∨ q = y) (hpq : p ≠ q) :
        ({p, q} : Finset V) = {x, y} := by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl hpq
      · rfl
      · exact Finset.pair_comm p q
      · exact absurd rfl hpq
    have hsplit : ((u₁ = a₁ ∨ u₁ = a₂) ∧ (u₂ = a₁ ∨ u₂ = a₂)) ∨
        ((u₁ = b₁ ∨ u₁ = b₂) ∧ (u₂ = b₁ ∨ u₂ = b₂)) := by
      rcases hu₁m with hu₁a | hu₁b <;> rcases hu₂m with hu₂a | hu₂b
      · exact Or.inl ⟨hu₁a, hu₂a⟩
      · exact absurd (Or.inl ⟨hu₁a, hu₂b⟩) hnot_u
      · exact absurd (Or.inr ⟨hu₂a, hu₁b⟩) hnot_u
      · exact Or.inr ⟨hu₁b, hu₂b⟩
    rcases hsplit with ⟨hu₁a, hu₂a⟩ | ⟨hu₁b, hu₂b⟩
    · have hu₁nb : ¬ (u₁ = b₁ ∨ u₁ = b₂) := by
        rcases hu₁a with rfl | rfl <;> rintro (h | h)
        · exact ha11 h
        · exact ha12 h
        · exact ha21 h
        · exact ha22 h
      have hv₁b : v₁ = b₁ ∨ v₁ = b₂ :=
        hadj_u₁v₁.elim (fun h ↦ h.2) (fun h ↦ absurd h.2 hu₁nb)
      have hv₂b : v₂ = b₁ ∨ v₂ = b₂ :=
        hadj_u₁v₂.elim (fun h ↦ h.2) (fun h ↦ absurd h.2 hu₁nb)
      exact Or.inl ⟨heqSet hu₁a hu₂a hu, heqSet hv₁b hv₂b hv⟩
    · have hu₁na : ¬ (u₁ = a₁ ∨ u₁ = a₂) := by
        rcases hu₁b with rfl | rfl <;> rintro (rfl | rfl)
        · exact ha11 rfl
        · exact ha21 rfl
        · exact ha12 rfl
        · exact ha22 rfl
      have hv₁a : v₁ = a₁ ∨ v₁ = a₂ :=
        hadj_u₁v₁.elim (fun h ↦ absurd h.1 hu₁na) (fun h ↦ h.1)
      have hv₂a : v₂ = a₁ ∨ v₂ = a₂ :=
        hadj_u₁v₂.elim (fun h ↦ absurd h.1 hu₁na) (fun h ↦ h.1)
      exact Or.inr ⟨heqSet hu₁b hu₂b hu, heqSet hv₁a hv₂a hv⟩
  · rintro (⟨hU, hV⟩ | ⟨hU, hV⟩)
    · have hU' (x : V) : (x = u₁ ∨ x = u₂) ↔ (x = a₁ ∨ x = a₂) := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hU x
      have hV' (x : V) : (x = v₁ ∨ x = v₂) ↔ (x = b₁ ∨ x = b₂) := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hV x
      refine SimpleGraph.Subgraph.ext ?_ ?_
      · ext x
        simp only [verts_fourCycleSubgraph, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← or_assoc (a := x = u₁), hU' x, or_assoc, hV' x, ← or_assoc]
      · ext x y
        simp only [adj_fourCycleSubgraph, hU', hV']
    · have hU' (x : V) : (x = u₁ ∨ x = u₂) ↔ (x = b₁ ∨ x = b₂) := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hU x
      have hV' (x : V) : (x = v₁ ∨ x = v₂) ↔ (x = a₁ ∨ x = a₂) := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hV x
      refine SimpleGraph.Subgraph.ext ?_ ?_
      · ext x
        simp only [verts_fourCycleSubgraph, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← or_assoc (a := x = u₁), hU' x, or_assoc, hV' x, ← or_assoc (a := x = b₁),
          or_comm (a := x = b₁ ∨ x = b₂), or_assoc]
      · ext x y
        simp only [adj_fourCycleSubgraph, hU', hV']
        exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩),
          fun h ↦ h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩)⟩

/-- Auxiliary graph $G_{uv}$ on $(N(u) \setminus \{v\}) \cup (N(v) \setminus \{u\})$ consisting of
all edges of $G$ between $N(u) \setminus \{v\}$ and $N(v) \setminus \{u\}$. -/
def auxPairGraph {W : Type*} (G : SimpleGraph W) (u v : W) : SimpleGraph W where
  Adj x y := G.Adj x y ∧
    ((G.Adj u x ∧ x ≠ v ∧ G.Adj v y ∧ y ≠ u) ∨
     (G.Adj v x ∧ x ≠ u ∧ G.Adj u y ∧ y ≠ v))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

@[simp]
lemma auxPairGraph_adj {W : Type*} {G : SimpleGraph W} {u v x y : W} :
    (auxPairGraph G u v).Adj x y ↔ G.Adj x y ∧
      ((G.Adj u x ∧ x ≠ v ∧ G.Adj v y ∧ y ≠ u) ∨
       (G.Adj v x ∧ x ≠ u ∧ G.Adj u y ∧ y ≠ v)) := by
  rfl

/-- Decidable adjacency on `auxPairGraph G u v`. -/
instance instDecidableRelAuxPairGraphAdj {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (u v : W) : DecidableRel (auxPairGraph G u v).Adj :=
  fun _ _ ↦ decidable_of_iff _ auxPairGraph_adj.symm

theorem auxPairGraph_le {W : Type*} (G : SimpleGraph W) (u v : W) : auxPairGraph G u v ≤ G :=
  fun _ _ h ↦ (auxPairGraph_adj.mp h).1

variable {V : Type*} [Fintype V]

/-- The finite set of all unlabelled copies of $C_4$ in $G$, represented as subgraphs of $G$
isomorphic to `SimpleGraph.cycleGraph 4`. -/
noncomputable def fourCycles (G : SimpleGraph V) : Finset G.Subgraph := by
  classical
  exact Finset.univ.filter fun C : G.Subgraph ↦ Nonempty (SimpleGraph.cycleGraph 4 ≃g C.coe)

@[simp]
lemma mem_fourCycles_iff {G : SimpleGraph V} {C : G.Subgraph} :
    C ∈ fourCycles G ↔ Nonempty (SimpleGraph.cycleGraph 4 ≃g C.coe) := by
  classical simp [fourCycles]

@[simp]
theorem card_fourCycles_eq_copyCount (G : SimpleGraph V) :
    #(fourCycles G) = G.copyCount (SimpleGraph.cycleGraph 4) := by
  classical
  rw [SimpleGraph.copyCount_eq_card_image_copyToSubgraph]
  congr 1
  refine Finset.coe_injective ?_
  simpa [fourCycles, -SimpleGraph.Copy.range_toSubgraph] using
    SimpleGraph.Copy.range_toSubgraph.symm

/-- A 4-cycle subgraph built from pairwise distinct opposite pairs belongs to `fourCycles G`. -/
theorem fourCycleSubgraph_mem_fourCycles (G : SimpleGraph V) {u₁ u₂ v₁ v₂ : V}
    (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂)
    (h11 : u₁ ≠ v₁) (h12 : u₁ ≠ v₂) (h21 : u₂ ≠ v₁) (h22 : u₂ ≠ v₂)
    (hu₁v₁ : G.Adj u₁ v₁) (hu₁v₂ : G.Adj u₁ v₂)
    (hu₂v₁ : G.Adj u₂ v₁) (hu₂v₂ : G.Adj u₂ v₂) :
    fourCycleSubgraph G hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂ ∈ fourCycles G := by
  rw [mem_fourCycles_iff]
  let C := fourCycleSubgraph G hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂
  let f : Fin 4 → C.verts := fun i ↦ match i with
    | 0 => ⟨u₁, by simp [C]⟩
    | 1 => ⟨v₁, by simp [C]⟩
    | 2 => ⟨u₂, by simp [C]⟩
    | 3 => ⟨v₂, by simp [C]⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f, Subtype.mk.injEq] at hij
      all_goals first | rfl | exact absurd hij hu | exact absurd hij.symm hu |
        exact absurd hij hv | exact absurd hij.symm hv | exact absurd hij h11 |
        exact absurd hij.symm h11 | exact absurd hij h12 | exact absurd hij.symm h12 |
        exact absurd hij h21 | exact absurd hij.symm h21 | exact absurd hij h22 |
        exact absurd hij.symm h22
    · rintro ⟨x, hx⟩
      simp only [C, verts_fourCycleSubgraph, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
  have hdisj {x y : V} (hx : x = u₁ ∨ x = u₂) (hy : y = v₁ ∨ y = v₂) : x ≠ y := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact h11
    · exact h12
    · exact h21
    · exact h22
  have hnot_u {x y : V} (hx : x = u₁ ∨ x = u₂) (hy : y = u₁ ∨ y = u₂) : ¬ C.Adj x y := by
    rw [adj_fourCycleSubgraph]
    rintro (⟨_, hy'⟩ | ⟨_, hx'⟩)
    · exact hdisj hy hy' rfl
    · exact hdisj hx hx' rfl
  have hnot_v {x y : V} (hx : x = v₁ ∨ x = v₂) (hy : y = v₁ ∨ y = v₂) : ¬ C.Adj x y := by
    rw [adj_fourCycleSubgraph]
    rintro (⟨hx', _⟩ | ⟨hy', _⟩)
    · exact hdisj hx' hx rfl
    · exact hdisj hy' hy rfl
  refine ⟨⟨Equiv.ofBijective f hbij, ?_⟩⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    first
    | refine iff_of_true ?_ (by decide)
      dsimp [f, C]
      rw [SimpleGraph.Subgraph.coe_adj, adj_fourCycleSubgraph]
      tauto
    | refine iff_of_false ?_ (by decide)
      dsimp [f]
      rw [SimpleGraph.Subgraph.coe_adj]
      first | exact hnot_u (by tauto) (by tauto) | exact hnot_v (by tauto) (by tauto)

/-- Any $C \in \mathrm{fourCycles}\,G$ is `fourCycleSubgraph G` for explicit vertices
$u_1, u_2, v_1, v_2$ whose opposite pairs $\{u_1, u_2\}$ and $\{v_1, v_2\}$ are the unique
non-adjacent vertex pairs in $C$. -/
theorem exists_of_mem_fourCycles {G : SimpleGraph V} {C : G.Subgraph}
    (hC : C ∈ fourCycles G) :
    ∃ u₁ u₂ v₁ v₂ : V,
      u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ ∧
      ∃ (hu₁v₁ : G.Adj u₁ v₁) (hu₁v₂ : G.Adj u₁ v₂)
        (hu₂v₁ : G.Adj u₂ v₁) (hu₂v₂ : G.Adj u₂ v₂),
        C = fourCycleSubgraph G hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂ := by
  obtain ⟨e⟩ := mem_fourCycles_iff.mp hC
  let u₁ := (e 0).1
  let v₁ := (e 1).1
  let u₂ := (e 2).1
  let v₂ := (e 3).1
  have hinj : ∀ i j : Fin 4, i ≠ j → (e i).1 ≠ (e j).1 := fun i j hij heq ↦
    hij (e.injective (Subtype.ext heq))
  have hadj (i j : Fin 4) (h : (SimpleGraph.cycleGraph 4).Adj i j) : C.Adj (e i).1 (e j).1 :=
    (e.map_rel_iff.mpr h).coe
  refine ⟨u₁, u₂, v₁, v₂, hinj 0 2 (by decide), hinj 1 3 (by decide), hinj 0 1 (by decide),
    hinj 0 3 (by decide), hinj 2 1 (by decide), hinj 2 3 (by decide),
    C.adj_sub (hadj 0 1 (by decide)), C.adj_sub (hadj 0 3 (by decide)),
    C.adj_sub (hadj 2 1 (by decide)), C.adj_sub (hadj 2 3 (by decide)), ?_⟩
  refine SimpleGraph.Subgraph.ext ?_ ?_
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      have hxi : x = (e i).1 := (congrArg Subtype.val hi).symm
      fin_cases i <;> simp [hxi, u₁, u₂, v₁, v₂]
    · intro hx
      simp only [verts_fourCycleSubgraph, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact (e _).2
  · ext x y
    constructor
    · intro hxy
      have hx : x ∈ C.verts := C.edge_vert hxy
      have hy : y ∈ C.verts := C.edge_vert hxy.symm
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
      have hij : (SimpleGraph.cycleGraph 4).Adj i j := by
        rw [← e.map_rel_iff]
        change C.Adj (e i).1 (e j).1
        rwa [hi, hj]
      have hxi : x = (e i).1 := (congrArg Subtype.val hi).symm
      have hyj : y = (e j).1 := (congrArg Subtype.val hj).symm
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | simp [hxi, hyj, u₁, u₂, v₁, v₂]
    · intro hxy
      rw [adj_fourCycleSubgraph] at hxy
      rcases hxy with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
      · exact hadj 0 1 (by decide)
      · exact hadj 0 3 (by decide)
      · exact hadj 2 1 (by decide)
      · exact hadj 2 3 (by decide)
      · exact hadj 1 0 (by decide)
      · exact hadj 3 0 (by decide)
      · exact hadj 1 2 (by decide)
      · exact hadj 3 2 (by decide)

/-- The set of copies of $C_4$ in $G$ having at least one pair of opposite vertices contained in
a good set $S$ of size $t$. -/
noncomputable def goodFourCycles (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    Finset G.Subgraph := by
  classical
  exact (fourCycles G).filter fun C ↦
    ∃ S : Finset V, S.card = t ∧ IsGoodSet G S ∧
      ∃ u₁ ∈ C.verts, ∃ u₂ ∈ C.verts, u₁ ≠ u₂ ∧ ¬ C.Adj u₁ u₂ ∧ u₁ ∈ S ∧ u₂ ∈ S

@[simp]
lemma mem_goodFourCycles_iff {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    {C : G.Subgraph} :
    C ∈ goodFourCycles G t ↔ C ∈ fourCycles G ∧
      ∃ S : Finset V, S.card = t ∧ IsGoodSet G S ∧
        ∃ u₁ ∈ C.verts, ∃ u₂ ∈ C.verts, u₁ ≠ u₂ ∧ ¬ C.Adj u₁ u₂ ∧ u₁ ∈ S ∧ u₂ ∈ S := by
  classical simp [goodFourCycles]

/-- Number $N(C_4, G)$ of copies of $C_4$ in $G$ with an opposite pair in a good set of size $t$. -/
noncomputable def goodFourCycleCount (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : ℕ :=
  #(goodFourCycles G t)

lemma goodFourCycleCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    goodFourCycleCount G t = #(goodFourCycles G t) := by
  rfl

theorem goodFourCycleCount_le_card_fourCycles (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    goodFourCycleCount G t ≤ #(fourCycles G) := by
  classical
  unfold goodFourCycleCount goodFourCycles
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The set of copies of $C_4$ in a bipartite graph $G$ whose intersection with part $X$ is
contained in a good set $S$ of size $t$. -/
noncomputable def bipGoodFourCycles (G : SimpleGraph V) [DecidableRel G.Adj] (X : Set V)
    (t : ℕ) : Finset G.Subgraph := by
  classical
  exact (fourCycles G).filter fun C ↦
    ∃ S : Finset V, S.card = t ∧ IsGoodSet G S ∧ ∀ v ∈ C.verts, v ∈ X → v ∈ S

@[simp]
lemma mem_bipGoodFourCycles_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X : Set V} {t : ℕ}
    {C : G.Subgraph} :
    C ∈ bipGoodFourCycles G X t ↔ C ∈ fourCycles G ∧
      ∃ S : Finset V, S.card = t ∧ IsGoodSet G S ∧ ∀ v ∈ C.verts, v ∈ X → v ∈ S := by
  classical simp [bipGoodFourCycles]

/-- Number $N_i(C_4, G)$ of copies of $C_4$ in $G$ whose intersection with part $X = V_i$ lies in
a good set of size $t$. -/
noncomputable def bipGoodFourCycleCount (G : SimpleGraph V) [DecidableRel G.Adj] (X : Set V)
    (t : ℕ) : ℕ :=
  #(bipGoodFourCycles G X t)

lemma bipGoodFourCycleCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (X : Set V) (t : ℕ) :
    bipGoodFourCycleCount G X t = #(bipGoodFourCycles G X t) := by
  rfl

theorem bipGoodFourCycleCount_le_card_fourCycles (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Set V) (t : ℕ) :
    bipGoodFourCycleCount G X t ≤ #(fourCycles G) := by
  classical
  unfold bipGoodFourCycleCount bipGoodFourCycles
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem support_auxPairGraph_subset [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    (auxPairGraph G u v).support ⊆
      ((G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u : Finset V) := by
  intro x hx
  rw [SimpleGraph.mem_support] at hx
  obtain ⟨y, hxy⟩ := hx
  rw [auxPairGraph_adj] at hxy
  simp only [Finset.coe_union, Finset.coe_erase, Set.mem_union, Set.mem_sdiff,
    SimpleGraph.coe_neighborFinset, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
  rcases hxy.2 with ⟨hux, hxv, _, _⟩ | ⟨hvx, hxu, _, _⟩
  · exact Or.inl ⟨hux, hxv⟩
  · exact Or.inr ⟨hvx, hxu⟩

end FourCyclesAndPairGraph

end Papers.arxiv_2604_11366
