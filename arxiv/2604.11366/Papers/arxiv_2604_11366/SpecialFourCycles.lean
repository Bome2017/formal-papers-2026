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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2604_11366.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_11366.CodegreeHypergraph

/-!
# Special $4$-Cycles and Asymptotic Good $C_4$ Lower Bound

Formalization of Section 2.3 (`main.tex:1010–1188`, Lemma 2.3 and Claims 2.6–2.9) from
`arXiv:2604.11366v1`, together with the bipartite Erdős–Stone $o(n^2)$ edge bound for $B_t$-free
graphs, unified opposite-side and same-side special-set analysis, and two compiling genuine-carrier
counterexamples documented in `README.md#formalization-notes`.

## Main declarations

* `eventually_card_edgeFinset_le_mul_sq_of_free_bookCycleGraph`: $B_t$-free $o(n^2)$ edge bound.
* `cliqueSevenGraph`, `free_bookCycleGraph_three_cliqueSevenGraph`,
  `exists_three_good_sets_same_pair_cliqueSevenGraph`: counterexample $K_7 \sqcup
  \overline{K_{n-7}}$ ($n \ge 7$) with a good $C_4$ counted three times from the same pair.
* `bipNineGraph`, `isBipartiteWith_bipNineGraph`, `free_bookCycleGraph_three_bipNineGraph`,
  `sum_goodSet_choose_two_lt_bipGoodFourCycleCount_bipNineGraph`: bipartite counterexample
  ($n \ge 9$) witnessing strict inequality in `eq: sum of dv 2`.
* `IsOppositeSpecialPair`, `IsSameSideCollisionPair`, `IsSpecialCore`, `IsSpecialSet`: collision
  predicates and unified special vertex sets of size $2t + 1$.
* `subset_union_commonNeighbors_of_isOppositeSpecialPair`, `codegree_eq_of_isOppositeSpecialPair`,
  `union_commonNeighbors_eq_of_isOppositeSpecialPair`,
  `subset_union_commonNeighbors_of_isSameSideCollisionPair`,
  `codegree_eq_of_isSameSideCollisionPair`, `union_commonNeighbors_eq_of_isSameSideCollisionPair`,
  `commonNeighbors_pair_subset_of_isSpecialSet`, `disjoint_edges_of_isSpecialSet_ne`,
  `eq_of_isSpecialSet_of_adj`, `eq_specialSet_of_shared_edge`: structural special-set claims
  (`cla: 311`–`cla: 314`).
* `mul_card_specialSets_le_card_edgeFinset`, `sum_goodSet_choose_two_le_goodFourCycleCount_add`,
  `eventually_goodFourCycleCount_add_mul_sq_ge`,
  `eventually_goodFourCycleCount_fin_add_mul_sq_ge`: quantitative bound and Lemma 2.3.

## Formalization Notes

* `main.tex:1013–1017`: same-side good-set collisions occur in non-bipartite $B_t$-free graphs for
  $t \ge 3$ (`cliqueSevenGraph`); unified handling via `IsSpecialCore` proves Lemma 2.3.
* `eq: sum of dv 2` (`main.tex:985`): strict inequality holds on `bipNineGraph` for $t = 3$.
-/

public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2604_11366

/-! ### Subquadratic Edge Bound for $B_t$-Free Graphs -/

section SubquadraticEdgeBound

/-- Every $B_t$-free finite graph on $n$ vertices has at most $\eta n^2$ edges once $n$ is
sufficiently large. -/
theorem eventually_card_edgeFinset_le_mul_sq_of_free_bookCycleGraph (t : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → (bookCycleGraph t).Free G →
          (#G.edgeFinset : ℝ) ≤ η * (n : ℝ) ^ 2 := by
  obtain ⟨n₀, hn₀⟩ := SimpleGraph.erdos_stone_completeBipartiteGraph (t + 1) hη
  rw [Filter.eventually_atTop]
  refine ⟨n₀, fun n hn {V} _ G _ hcard hfree ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hsub := hn₀ G (hcard ▸ hn) (by rw [hcard]; exact hlt.le)
  exact hfree ⟨((bookCycleGraph_isContained_completeBipartiteGraph t).trans hsub).some⟩

end SubquadraticEdgeBound

/-! ### Genuine-Carrier Counterexamples -/

section Counterexamples

/-- Auxiliary $4$-cycle subgraph built directly from disjoint $2$-element sets $P$ and $Q$ with all
cross edges present. -/
private def pairCycleSubgraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) {P Q : Finset V}
    (hadj : ∀ u ∈ P, ∀ w ∈ Q, G.Adj u w) : G.Subgraph where
  verts := (P ∪ Q : Finset V)
  Adj x y := (x ∈ P ∧ y ∈ Q) ∨ (y ∈ P ∧ x ∈ Q)
  adj_sub := fun {_ _} h ↦ h.elim (fun ⟨hx, hy⟩ ↦ hadj _ hx _ hy)
    fun ⟨hy, hx⟩ ↦ (hadj _ hy _ hx).symm
  edge_vert := fun {_ _} h ↦ h.elim (fun ⟨hx, _⟩ ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ hx))
    fun ⟨_, hx⟩ ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ hx)
  symm := ⟨fun _ _ h ↦ h.symm⟩

private lemma pairCycleSubgraph_eq_fourCycleSubgraph {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u₁ u₂ w₁ w₂ : V}
    (hu₁w₁ : G.Adj u₁ w₁) (hu₁w₂ : G.Adj u₁ w₂) (hu₂w₁ : G.Adj u₂ w₁) (hu₂w₂ : G.Adj u₂ w₂)
    (hadj : ∀ u ∈ ({u₁, u₂} : Finset V), ∀ w ∈ ({w₁, w₂} : Finset V), G.Adj u w) :
    pairCycleSubgraph G hadj = fourCycleSubgraph G hu₁w₁ hu₁w₂ hu₂w₁ hu₂w₂ :=
  SimpleGraph.Subgraph.ext (by ext x; simp [pairCycleSubgraph]; tauto)
    (by ext x y; simp [pairCycleSubgraph])

private lemma pairCycleSubgraph_mem_fourCycles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P Q : Finset V} (hP : #P = 2) (hQ : #Q = 2) (hdisj : Disjoint P Q)
    (hadj : ∀ u ∈ P, ∀ w ∈ Q, G.Adj u w) :
    pairCycleSubgraph G hadj ∈ fourCycles G := by
  obtain ⟨u₁, u₂, hu, rfl⟩ := Finset.card_eq_two.mp hP
  obtain ⟨w₁, w₂, hw, rfl⟩ := Finset.card_eq_two.mp hQ
  have hd : ∀ a ∈ ({u₁, u₂} : Finset V), ∀ b ∈ ({w₁, w₂} : Finset V), a ≠ b :=
    fun _ ha _ hb heq ↦ Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
  rw [pairCycleSubgraph_eq_fourCycleSubgraph (hadj u₁ (by simp) w₁ (by simp))
    (hadj u₁ (by simp) w₂ (by simp)) (hadj u₂ (by simp) w₁ (by simp))
    (hadj u₂ (by simp) w₂ (by simp)) hadj]
  exact fourCycleSubgraph_mem_fourCycles G hu hw (hd u₁ (by simp) w₁ (by simp))
    (hd u₁ (by simp) w₂ (by simp)) (hd u₂ (by simp) w₁ (by simp))
    (hd u₂ (by simp) w₂ (by simp)) _ _ _ _

/-- The graph $K_7 \sqcup \overline{K_{n-7}}$ on $\mathrm{Fin}\,n$, connecting distinct vertices
whose indices are strictly less than $7$. -/
def cliqueSevenGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val < 7 ∧ j.val < 7
  symm := ⟨fun _ _ ⟨hne, hi, hj⟩ ↦ ⟨hne.symm, hj, hi⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
lemma cliqueSevenGraph_adj {n : ℕ} {i j : Fin n} :
    (cliqueSevenGraph n).Adj i j ↔ i ≠ j ∧ i.val < 7 ∧ j.val < 7 := by rfl

/-- Decidable adjacency on `cliqueSevenGraph n`. -/
instance instDecidableRelCliqueSevenGraphAdj (n : ℕ) : DecidableRel (cliqueSevenGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff _ cliqueSevenGraph_adj.symm

/-- For every $n \in \mathbb{N}$, `cliqueSevenGraph n` is $B_3$-free because $B_3$ has $8$
non-isolated vertices whereas `cliqueSevenGraph n` has at most $7$ non-isolated vertices. -/
theorem free_bookCycleGraph_three_cliqueSevenGraph (n : ℕ) :
    (bookCycleGraph 3).Free (cliqueSevenGraph n) := by
  rintro ⟨c⟩
  have hlt : ∀ p : Fin 2 × Fin 4, (c p).val < 7 := fun ⟨i, j⟩ ↦ by
    have hpq : (bookCycleGraph 3).Adj (i, j) (if i = 0 then 1 else 0, j) :=
      bookCycleGraph_adj.mpr (Or.inl ⟨by fin_cases i <;> simp, rfl⟩)
    exact (cliqueSevenGraph_adj.mp (c.toHom.map_adj hpq)).2.1
  have hcard := Fintype.card_le_of_injective (fun p ↦ (⟨(c p).val, hlt p⟩ : Fin 7)) fun _ _ h ↦
    c.injective (Fin.ext (congrArg (fun x : Fin 7 ↦ x.val) h))
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard; omega

/-- For every $n \ge 7$, `cliqueSevenGraph n` contains a good $4$-cycle (for $t = 3$) with
opposite pairs $\{0, 1\}$ and $\{2, 3\}$ and three pairwise distinct good $3$-sets $X_1, X_2, X_3$
all containing $\{0, 1\}$ and having $\{2, 3\}$ among their common neighbors. -/
theorem exists_three_good_sets_same_pair_cliqueSevenGraph {n : ℕ} (hn : 7 ≤ n) :
    ∃ C ∈ goodFourCycles (cliqueSevenGraph n) 3,
      ∃ u₁ ∈ C.verts, ∃ u₂ ∈ C.verts, u₁ ≠ u₂ ∧ ¬ C.Adj u₁ u₂ ∧
        ∃ v₁ ∈ C.verts, ∃ v₂ ∈ C.verts, v₁ ≠ v₂ ∧ ¬ C.Adj v₁ v₂ ∧
          ∃ X₁ X₂ X₃ : Finset (Fin n),
            X₁ ≠ X₂ ∧ X₁ ≠ X₃ ∧ X₂ ≠ X₃ ∧
            ∀ X ∈ ({X₁, X₂, X₃} : Finset (Finset (Fin n))),
              #X = 3 ∧ IsGoodSet (cliqueSevenGraph n) X ∧
                ({u₁, u₂} : Finset (Fin n)) ⊆ X ∧
                ({v₁, v₂} : Finset (Fin n)) ⊆ commonNeighborsFinset (cliqueSevenGraph n) X := by
  let v : Fin 7 → Fin n := fun k ↦ ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
  have hv_inj : Function.Injective v := fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin n ↦ x.val) h)
  have hne_v : ∀ {i j : Fin 7}, i ≠ j → v i ≠ v j := fun hij h ↦ hij (hv_inj h)
  let K₇ : Finset (Fin n) := Finset.univ.image v
  have hK₇_card : #K₇ = 7 := by rw [Finset.card_image_of_injective _ hv_inj, Finset.card_fin]
  have hmem_K₇ : ∀ x : Fin n, x ∈ K₇ ↔ x.val < 7 := fun x ↦ by
    simp only [K₇, Finset.mem_image, Finset.mem_univ, true_and, v]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩
  have hcn_K₇ : ∀ {S : Finset (Fin n)}, S ⊆ K₇ → S.Nonempty →
      commonNeighborsFinset (cliqueSevenGraph n) S = K₇ \ S := fun {S} hS ⟨s₀, hs₀⟩ ↦ by
    ext w; simp only [mem_commonNeighborsFinset, Finset.mem_sdiff, hmem_K₇, cliqueSevenGraph_adj]
    exact ⟨fun hw ↦ ⟨(hw s₀ hs₀).2.2, fun hwS ↦ (hw w hwS).1 rfl⟩,
      fun ⟨hw7, hwnS⟩ u huS ↦ ⟨fun huw ↦ hwnS (huw ▸ huS), (hmem_K₇ u).mp (hS huS), hw7⟩⟩
  have hadj_v : ∀ {i j : Fin 7}, i ≠ j → (cliqueSevenGraph n).Adj (v i) (v j) :=
    fun {i j} hij ↦ cliqueSevenGraph_adj.mpr ⟨hne_v hij, i.isLt, j.isLt⟩
  let C := fourCycleSubgraph (cliqueSevenGraph n)
    (hadj_v (by decide : (0 : Fin 7) ≠ 2)) (hadj_v (by decide : (0 : Fin 7) ≠ 3))
    (hadj_v (by decide : (1 : Fin 7) ≠ 2)) (hadj_v (by decide : (1 : Fin 7) ≠ 3))
  have hX_props : ∀ k : Fin 7, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 →
      #({v 0, v 1, v k} : Finset (Fin n)) = 3 ∧
        IsGoodSet (cliqueSevenGraph n) {v 0, v 1, v k} ∧
        ({v 0, v 1} : Finset (Fin n)) ⊆ {v 0, v 1, v k} ∧
        ({v 2, v 3} : Finset (Fin n)) ⊆
          commonNeighborsFinset (cliqueSevenGraph n) {v 0, v 1, v k} := by
    intro k hk0 hk1 hk2 hk3
    let S : Finset (Fin n) := {v 0, v 1, v k}
    have hScard : #S = 3 := by
      dsimp [S]; rw [Finset.card_insert_of_notMem, Finset.card_pair (hne_v hk1.symm)]
      simp [hne_v (by decide : (0 : Fin 7) ≠ 1), hne_v hk0.symm]
    have hSsub : S ⊆ K₇ := fun x hx ↦ (hmem_K₇ x).mpr (by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (0 : Fin 7).isLt
      · exact (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ (1 : Fin 7).isLt)
          (fun h ↦ (Finset.mem_singleton.mp h) ▸ k.isLt))
    have hcn : commonNeighborsFinset (cliqueSevenGraph n) S = K₇ \ S :=
      hcn_K₇ hSsub ⟨v 0, by simp [S]⟩
    refine ⟨hScard, ?_, Finset.insert_subset (by simp) (Finset.singleton_subset_iff.mpr (by simp)),
      ?_⟩
    · rw [isGoodSet_iff, codegree_def, hcn, Finset.card_sdiff_of_subset hSsub, hK₇_card, hScard]
    · rw [hcn]; refine Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)
      · exact Finset.mem_sdiff.mpr ⟨(hmem_K₇ (v 2)).mpr (2 : Fin 7).isLt, by
          simp [S, hne_v (by decide : (2 : Fin 7) ≠ 0), hne_v (by decide : (2 : Fin 7) ≠ 1),
            hne_v hk2.symm]⟩
      · exact Finset.mem_sdiff.mpr ⟨(hmem_K₇ (v 3)).mpr (3 : Fin 7).isLt, by
          simp [S, hne_v (by decide : (3 : Fin 7) ≠ 0), hne_v (by decide : (3 : Fin 7) ≠ 1),
            hne_v hk3.symm]⟩
  have hne_X : ∀ {i j : Fin 7}, i ≠ 0 → i ≠ 1 → i ≠ j →
      ({v 0, v 1, v i} : Finset (Fin n)) ≠ {v 0, v 1, v j} := fun {i j} hi0 hi1 hij h ↦ by
    have hm : v i ∈ ({v 0, v 1, v j} : Finset (Fin n)) := by rw [← h]; simp
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact hne_v hi0 hm
    · exact (Finset.mem_insert.mp hm).elim (hne_v hi1)
        (fun hm' ↦ hne_v hij (Finset.mem_singleton.mp hm'))
  have hp4 := hX_props 4 (by decide) (by decide) (by decide) (by decide)
  have hp5 := hX_props 5 (by decide) (by decide) (by decide) (by decide)
  have hp6 := hX_props 6 (by decide) (by decide) (by decide) (by decide)
  have hnadj01 : ¬ C.Adj (v 0) (v 1) := by
    simp [C, hne_v (by decide : (0 : Fin 7) ≠ 2), hne_v (by decide : (0 : Fin 7) ≠ 3),
      hne_v (by decide : (1 : Fin 7) ≠ 2), hne_v (by decide : (1 : Fin 7) ≠ 3)]
  have hnadj23 : ¬ C.Adj (v 2) (v 3) := by
    simp [C, hne_v (by decide : (2 : Fin 7) ≠ 0), hne_v (by decide : (2 : Fin 7) ≠ 1),
      hne_v (by decide : (3 : Fin 7) ≠ 0), hne_v (by decide : (3 : Fin 7) ≠ 1)]
  have hCgood : C ∈ goodFourCycles (cliqueSevenGraph n) 3 :=
    mem_goodFourCycles_iff.mpr ⟨fourCycleSubgraph_mem_fourCycles (cliqueSevenGraph n)
        (hne_v (by decide)) (hne_v (by decide)) (hne_v (by decide)) (hne_v (by decide))
        (hne_v (by decide)) (hne_v (by decide)) _ _ _ _,
      {v 0, v 1, v 4}, hp4.1, hp4.2.1, v 0, by simp [C], v 1, by simp [C],
      hne_v (by decide), hnadj01, by simp, by simp⟩
  refine ⟨C, hCgood, v 0, by simp [C], v 1, by simp [C], hne_v (by decide), hnadj01,
    v 2, by simp [C], v 3, by simp [C], hne_v (by decide), hnadj23,
    {v 0, v 1, v 4}, {v 0, v 1, v 5}, {v 0, v 1, v 6},
    hne_X (by decide) (by decide) (by decide), hne_X (by decide) (by decide) (by decide),
    hne_X (by decide) (by decide) (by decide), fun X hX ↦ ?_⟩
  rcases Finset.mem_insert.mp hX with rfl | hX
  · exact hp4
  · exact (Finset.mem_insert.mp hX).elim (fun h ↦ h ▸ hp5)
      (fun h ↦ (Finset.mem_singleton.mp h) ▸ hp6)

/-- Bipartite graph on $\mathrm{Fin}\,n$ with parts $\{i \mid i < 3\}$ and $\{i \mid 3 \le i\}$
combining $K_{3, 4}$ on $\{0, 1, 2\} \times \{3, 4, 5, 6\}$ with $K_{2, 2}$ on
$\{0, 1\} \times \{7, 8\}$. -/
def bipNineGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    ((i.val < 3 ∧ 3 ≤ j.val ∧ j.val < 7) ∨ (i.val < 2 ∧ 7 ≤ j.val ∧ j.val < 9)) ∨
      ((j.val < 3 ∧ 3 ≤ i.val ∧ i.val < 7) ∨ (j.val < 2 ∧ 7 ≤ i.val ∧ i.val < 9))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with (⟨_, _, _⟩ | ⟨_, _, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega⟩

@[simp]
lemma bipNineGraph_adj {n : ℕ} {i j : Fin n} :
    (bipNineGraph n).Adj i j ↔
      ((i.val < 3 ∧ 3 ≤ j.val ∧ j.val < 7) ∨ (i.val < 2 ∧ 7 ≤ j.val ∧ j.val < 9)) ∨
        ((j.val < 3 ∧ 3 ≤ i.val ∧ i.val < 7) ∨ (j.val < 2 ∧ 7 ≤ i.val ∧ i.val < 9)) := by rfl

/-- Decidable adjacency on `bipNineGraph n`. -/
instance instDecidableRelBipNineGraphAdj (n : ℕ) : DecidableRel (bipNineGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff _ bipNineGraph_adj.symm

/-- `bipNineGraph n` is bipartite with parts $\{i \mid i < 3\}$ and $\{i \mid 3 \le i\}$. -/
theorem isBipartiteWith_bipNineGraph (n : ℕ) :
    (bipNineGraph n).IsBipartiteWith {i : Fin n | i.val < 3} {i : Fin n | 3 ≤ i.val} where
  disjoint := Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by dsimp at h1 h2; omega
  mem_of_adj := fun _ _ hadj ↦ by
    rcases bipNineGraph_adj.mp hadj with (⟨_, _, _⟩ | ⟨_, _, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩)
    · exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩
    · exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩
    · exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩
    · exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩

/-- For every $n \in \mathbb{N}$, `bipNineGraph n` is $B_3$-free because any copy of $B_3$ must
map one of its two $4$-vertex bipartition classes into $\{i \mid i < 3\}$. -/
theorem free_bookCycleGraph_three_bipNineGraph (n : ℕ) :
    (bookCycleGraph 3).Free (bipNineGraph n) := by
  rintro ⟨c⟩
  have hbip := isBipartiteWith_bipNineGraph n
  have hrefute : ∀ (i₀ i₁ : Fin 2), i₀ ≠ i₁ → (c (i₀, 0)).val < 3 → 3 ≤ (c (i₁, 0)).val →
      False := fun i₀ i₁ hne hi₀ hi₁ ↦ by
    let p : Fin 4 → Fin 2 × Fin 4 := fun k ↦ if k = 0 then (i₀, 0) else (i₁, k)
    have hp_inj : Function.Injective p := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [p, hne, hne.symm] at hab ⊢
    have hp_lt : ∀ k : Fin 4, (c (p k)).val < 3 := fun k ↦ by
      by_cases hk : k = 0
      · subst hk; exact hi₀
      · simp only [p, hk, ↓reduceIte]
        have hadj : (bookCycleGraph 3).Adj (i₁, 0) (i₁, k) :=
          bookCycleGraph_adj.mpr (Or.inr ⟨⟨Ne.symm hk, Or.inl rfl⟩, rfl⟩)
        exact hbip.symm.mem_of_mem_adj hi₁ (c.toHom.map_adj hadj)
    have hcard := Fintype.card_le_of_injective (fun k ↦ (⟨(c (p k)).val, hp_lt k⟩ : Fin 3))
      fun _ _ h ↦ hp_inj (c.injective (Fin.ext (congrArg (fun x : Fin 3 ↦ x.val) h)))
    simp only [Fintype.card_fin] at hcard; omega
  have hadj00_10 : (bipNineGraph n).Adj (c (0, 0)) (c (1, 0)) :=
    c.toHom.map_adj (bookCycleGraph_adj.mpr (Or.inl ⟨by decide, rfl⟩))
  rcases hbip.mem_of_adj hadj00_10 with ⟨h00, h10⟩ | ⟨h00, h10⟩
  · exact hrefute 0 1 (by decide) h00 h10
  · exact hrefute 1 0 (by decide) h10 h00

/-- For every $n \ge 9$, `bipNineGraph n` satisfies strict inequality between the codegree-binomial
sum over good $3$-subsets of $X = \{i \mid i < 3\}$ (equal to $18$) and
`bipGoodFourCycleCount (bipNineGraph n) X 3` (at least $19$). -/
theorem sum_goodSet_choose_two_lt_bipGoodFourCycleCount_bipNineGraph {n : ℕ} (hn : 9 ≤ n) :
    ∑ S ∈ (Finset.univ.filter (· ∈ {i : Fin n | i.val < 3})).powersetCard 3 with
        IsGoodSet (bipNineGraph n) S,
        (codegree (bipNineGraph n) S).choose 2 * (3 : ℕ).choose 2 <
      bipGoodFourCycleCount (bipNineGraph n) {i : Fin n | i.val < 3} 3 := by
  classical
  let G := bipNineGraph n
  let X : Set (Fin n) := {i : Fin n | i.val < 3}
  let v : Fin 9 → Fin n := fun k ↦ ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
  have hv_inj : Function.Injective v := fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin n ↦ x.val) h)
  have hne_v : ∀ {i j : Fin 9}, i ≠ j → v i ≠ v j := fun hij h ↦ hij (hv_inj h)
  let Xf : Finset (Fin n) := Finset.univ.filter (· ∈ X)
  let S₀ : Finset (Fin n) := {v 0, v 1, v 2}
  have hXf_eq : Xf = S₀ := by
    ext i; simp only [Xf, Finset.mem_filter, Finset.mem_univ, true_and, S₀, Finset.mem_insert,
      Finset.mem_singleton, v, Fin.ext_iff]; change i.val < 3 ↔ _; omega
  have hS₀_card : #S₀ = 3 := by
    dsimp [S₀]; rw [Finset.card_insert_of_notMem, Finset.card_pair (hne_v (by decide))]
    simp [hne_v (by decide : (0 : Fin 9) ≠ 1), hne_v (by decide : (0 : Fin 9) ≠ 2)]
  let N₀ : Finset (Fin n) := {v 3, v 4, v 5, v 6}
  have hN₀_card : #N₀ = 4 := by
    dsimp [N₀]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair (hne_v (by decide))]
    · simp [hne_v (by decide : (4 : Fin 9) ≠ 5), hne_v (by decide : (4 : Fin 9) ≠ 6)]
    · simp [hne_v (by decide : (3 : Fin 9) ≠ 4), hne_v (by decide : (3 : Fin 9) ≠ 5),
        hne_v (by decide : (3 : Fin 9) ≠ 6)]
  have hcn_S₀ : commonNeighborsFinset G S₀ = N₀ := by
    ext j; simp only [mem_commonNeighborsFinset, S₀, N₀]
    refine ⟨fun hj ↦ ?_, fun hj u hu ↦ ?_⟩
    · have h2 := bipNineGraph_adj.mp (hj (v 2) (by simp))
      simp only [v, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
      dsimp at h2 ⊢; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj hu
      rcases hu with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
        simp [G, bipNineGraph_adj, v]
  have hcodeg_S₀ : codegree G S₀ = 4 := by rw [codegree_def, hcn_S₀, hN₀_card]
  have hgood_S₀ : IsGoodSet G S₀ := by rw [isGoodSet_iff, hS₀_card, hcodeg_S₀]
  have hlhs : (∑ S ∈ Xf.powersetCard 3 with IsGoodSet G S,
      (codegree G S).choose 2 * (3 : ℕ).choose 2) = 18 := by
    rw [hXf_eq, ← hS₀_card, Finset.powersetCard_self, Finset.filter_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd hgood_S₀ h), Finset.sum_singleton, hS₀_card, hcodeg_S₀]
    decide
  rw [hlhs]
  let Pairs := S₀.powersetCard 2 ×ˢ N₀.powersetCard 2
  have hPairs_card : #Pairs = 18 := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hS₀_card,
      hN₀_card]; decide
  have hPairs_adj : ∀ p : Finset (Fin n) × Finset (Fin n), p ∈ Pairs →
      ∀ u ∈ p.1, ∀ w ∈ p.2, G.Adj u w := fun ⟨P, Q⟩ hp u hu w hw ↦ by
    obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hp
    exact mem_commonNeighborsFinset.mp
      (hcn_S₀.symm ▸ (Finset.mem_powersetCard.mp hQ).1 hw) u ((Finset.mem_powersetCard.mp hP).1 hu)
  let ψ : Finset (Fin n) × Finset (Fin n) → G.Subgraph := fun p ↦
    if hp : p ∈ Pairs then pairCycleSubgraph G (hPairs_adj p hp) else ⊥
  have hS₀_lt : ∀ x ∈ S₀, x.val < 3 := fun x hx ↦ by
    have hx' : x ∈ Xf := by rw [hXf_eq]; exact hx
    exact (Finset.mem_filter.mp hx').2
  have hN₀_ge : ∀ y ∈ N₀, ¬ y.val < 3 := fun y hy ↦ by
    simp only [N₀, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp [v]
  have hψ_inj : Set.InjOn ψ (Pairs : Set _) := by
    rintro ⟨P₁, Q₁⟩ hp₁ ⟨P₂, Q₂⟩ hp₂ heq
    have hp₁' : (P₁, Q₁) ∈ Pairs := Finset.mem_coe.mp hp₁
    have hp₂' : (P₂, Q₂) ∈ Pairs := Finset.mem_coe.mp hp₂
    dsimp only [ψ] at heq; simp only [hp₁', hp₂', ↓reduceDIte] at heq
    have hverts : (P₁ ∪ Q₁ : Finset (Fin n)) = P₂ ∪ Q₂ :=
      Finset.coe_injective (congrArg SimpleGraph.Subgraph.verts heq)
    have hrec : ∀ {P Q : Finset (Fin n)}, (P, Q) ∈ Pairs →
        (P ∪ Q).filter (fun x : Fin n ↦ x.val < 3) = P ∧
          (P ∪ Q).filter (fun x : Fin n ↦ ¬ x.val < 3) = Q := fun {P Q} hp ↦ by
      obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hp
      refine ⟨by ext x; simp only [Finset.mem_filter, Finset.mem_union]; exact
          ⟨fun ⟨hx, hlt⟩ ↦ hx.elim id fun hxQ ↦
            False.elim (hN₀_ge x ((Finset.mem_powersetCard.mp hQ).1 hxQ) hlt),
            fun hxP ↦ ⟨Or.inl hxP, hS₀_lt x ((Finset.mem_powersetCard.mp hP).1 hxP)⟩⟩,
        by ext x; simp only [Finset.mem_filter, Finset.mem_union]; exact
          ⟨fun ⟨hx, hge⟩ ↦ hx.elim (fun hxP ↦
            False.elim (hge (hS₀_lt x ((Finset.mem_powersetCard.mp hP).1 hxP)))) id,
            fun hxQ ↦ ⟨Or.inr hxQ, hN₀_ge x ((Finset.mem_powersetCard.mp hQ).1 hxQ)⟩⟩⟩
    exact Prod.ext (by rw [← (hrec hp₁').1, ← (hrec hp₂').1, hverts])
      (by rw [← (hrec hp₁').2, ← (hrec hp₂').2, hverts])
  have hψ_mem : ∀ p ∈ Pairs, ψ p ∈ bipGoodFourCycles G X 3 := by
    rintro ⟨P, Q⟩ hp
    dsimp only [ψ]; simp only [hp, ↓reduceDIte]
    obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hp
    obtain ⟨hP_sub, hP_card⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨hQ_sub, hQ_card⟩ := Finset.mem_powersetCard.mp hQ
    have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun x hxP hxQ ↦
      hN₀_ge x (hQ_sub hxQ) (hS₀_lt x (hP_sub hxP))
    exact mem_bipGoodFourCycles_iff.mpr ⟨pairCycleSubgraph_mem_fourCycles hP_card hQ_card hdisj _,
      S₀, hS₀_card, hgood_S₀, fun z _ hzX ↦ hXf_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzX⟩⟩
  have hadj07 : G.Adj (v 0) (v 7) := by simp [G, bipNineGraph_adj, v]
  have hadj08 : G.Adj (v 0) (v 8) := by simp [G, bipNineGraph_adj, v]
  have hadj17 : G.Adj (v 1) (v 7) := by simp [G, bipNineGraph_adj, v]
  have hadj18 : G.Adj (v 1) (v 8) := by simp [G, bipNineGraph_adj, v]
  let C_ex := fourCycleSubgraph G hadj07 hadj08 hadj17 hadj18
  have hC_ex_mem : C_ex ∈ bipGoodFourCycles G X 3 :=
    mem_bipGoodFourCycles_iff.mpr ⟨fourCycleSubgraph_mem_fourCycles G
        (hne_v (by decide)) (hne_v (by decide)) (hne_v (by decide)) (hne_v (by decide))
        (hne_v (by decide)) (hne_v (by decide)) hadj07 hadj08 hadj17 hadj18,
      S₀, hS₀_card, hgood_S₀, fun z _ hzX ↦ hXf_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzX⟩⟩
  have hC_ex_not_img : C_ex ∉ Pairs.image ψ := by
    intro hm
    obtain ⟨⟨P, Q⟩, hp, heq⟩ := Finset.mem_image.mp hm
    dsimp only [ψ] at heq; simp only [hp, ↓reduceDIte] at heq
    have hv7_mem : v 7 ∈ (pairCycleSubgraph G (hPairs_adj (P, Q) hp)).verts := by
      rw [heq]; simp [C_ex]
    obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hp
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hv7_mem) with hvP | hvQ
    · have hvS₀ : v 7 ∈ S₀ := (Finset.mem_powersetCard.mp hP).1 hvP
      simp [S₀, hne_v (by decide : (7 : Fin 9) ≠ 0), hne_v (by decide : (7 : Fin 9) ≠ 1),
        hne_v (by decide : (7 : Fin 9) ≠ 2)] at hvS₀
    · have hvN₀ : v 7 ∈ N₀ := (Finset.mem_powersetCard.mp hQ).1 hvQ
      simp [N₀, hne_v (by decide : (7 : Fin 9) ≠ 3), hne_v (by decide : (7 : Fin 9) ≠ 4),
        hne_v (by decide : (7 : Fin 9) ≠ 5), hne_v (by decide : (7 : Fin 9) ≠ 6)] at hvN₀
  have hcard_ins : #(insert C_ex (Pairs.image ψ)) = 19 := by
    rw [Finset.card_insert_of_notMem hC_ex_not_img, Finset.card_image_of_injOn hψ_inj, hPairs_card]
  have hle19 : 19 ≤ bipGoodFourCycleCount G X 3 := by
    rw [bipGoodFourCycleCount_def, ← hcard_ins]
    exact Finset.card_le_card (Finset.insert_subset hC_ex_mem (Finset.image_subset_iff.mpr hψ_mem))
  exact lt_of_lt_of_le (by decide) hle19

end Counterexamples

/-! ### Unified Special-Set Analysis -/

section SpecialSetsAndClaims

/-- Two good $t$-sets $X$ and $Y$ form an *opposite-side special pair* if there exist distinct
$x_1, x_2 \in X \cap N(Y)$ and distinct $y_1, y_2 \in Y \cap N(X)$, witnessing a $4$-cycle
counted from opposite vertex pairs via $X$ and $Y$. -/
def IsOppositeSpecialPair {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (X Y : Finset V) : Prop :=
  #X = t ∧ #Y = t ∧ IsGoodSet G X ∧ IsGoodSet G Y ∧
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧
      y₁ ∈ commonNeighborsFinset G X ∧ y₂ ∈ commonNeighborsFinset G X ∧
      x₁ ∈ commonNeighborsFinset G Y ∧ x₂ ∈ commonNeighborsFinset G Y

lemma isOppositeSpecialPair_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (X Y : Finset V) :
    IsOppositeSpecialPair G t X Y =
      (#X = t ∧ #Y = t ∧ IsGoodSet G X ∧ IsGoodSet G Y ∧
        ∃ x₁ ∈ X, ∃ x₂ ∈ X, ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧
          y₁ ∈ commonNeighborsFinset G X ∧ y₂ ∈ commonNeighborsFinset G X ∧
          x₁ ∈ commonNeighborsFinset G Y ∧ x₂ ∈ commonNeighborsFinset G Y) := by rfl

@[simp]
lemma isOppositeSpecialPair_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} {X Y : Finset V} :
    IsOppositeSpecialPair G t X Y ↔
      #X = t ∧ #Y = t ∧ IsGoodSet G X ∧ IsGoodSet G Y ∧
        ∃ x₁ ∈ X, ∃ x₂ ∈ X, ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧
          y₁ ∈ commonNeighborsFinset G X ∧ y₂ ∈ commonNeighborsFinset G X ∧
          x₁ ∈ commonNeighborsFinset G Y ∧ x₂ ∈ commonNeighborsFinset G Y := by rfl

/-- Symmetry of `IsOppositeSpecialPair`. -/
theorem IsOppositeSpecialPair.symm {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} {X Y : Finset V} (h : IsOppositeSpecialPair G t X Y) :
    IsOppositeSpecialPair G t Y X := by
  obtain ⟨hX, hY, hgX, hgY, x₁, hx₁, x₂, hx₂, y₁, hy₁, y₂, hy₂, hneX, hneY, hy₁X, hy₂X,
    hx₁Y, hx₂Y⟩ := isOppositeSpecialPair_iff.mp h
  exact isOppositeSpecialPair_iff.mpr ⟨hY, hX, hgY, hgX, y₁, hy₁, y₂, hy₂, x₁, hx₁, x₂, hx₂,
    hneY, hneX, hx₁Y, hx₂Y, hy₁X, hy₂X⟩

/-- Two distinct good $t$-sets $X$ and $X'$ form a *same-side collision pair* if they share two
distinct vertices $x_1, x_2 \in X \cap X'$ and two distinct common neighbors
$y_1, y_2 \in N(X) \cap N(X')$, witnessing a $4$-cycle counted twice from the same opposite pair. -/
def IsSameSideCollisionPair {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (X X' : Finset V) : Prop :=
  #X = t ∧ #X' = t ∧ X ≠ X' ∧ IsGoodSet G X ∧ IsGoodSet G X' ∧
    ∃ x₁ ∈ X ∩ X', ∃ x₂ ∈ X ∩ X',
      ∃ y₁ ∈ commonNeighborsFinset G X ∩ commonNeighborsFinset G X',
      ∃ y₂ ∈ commonNeighborsFinset G X ∩ commonNeighborsFinset G X', x₁ ≠ x₂ ∧ y₁ ≠ y₂

lemma isSameSideCollisionPair_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (X X' : Finset V) :
    IsSameSideCollisionPair G t X X' =
      (#X = t ∧ #X' = t ∧ X ≠ X' ∧ IsGoodSet G X ∧ IsGoodSet G X' ∧
        ∃ x₁ ∈ X ∩ X', ∃ x₂ ∈ X ∩ X',
          ∃ y₁ ∈ commonNeighborsFinset G X ∩ commonNeighborsFinset G X',
          ∃ y₂ ∈ commonNeighborsFinset G X ∩ commonNeighborsFinset G X',
            x₁ ≠ x₂ ∧ y₁ ≠ y₂) := by rfl

@[simp]
lemma isSameSideCollisionPair_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} {X X' : Finset V} :
    IsSameSideCollisionPair G t X X' ↔
      #X = t ∧ #X' = t ∧ X ≠ X' ∧ IsGoodSet G X ∧ IsGoodSet G X' ∧
        ∃ x₁ ∈ X ∩ X', ∃ x₂ ∈ X ∩ X',
          ∃ y₁ ∈ commonNeighborsFinset G X ∩ commonNeighborsFinset G X',
          ∃ y₂ ∈ commonNeighborsFinset G X ∩ commonNeighborsFinset G X',
            x₁ ≠ x₂ ∧ y₁ ≠ y₂ := by rfl

/-- Symmetry of `IsSameSideCollisionPair`. -/
theorem IsSameSideCollisionPair.symm {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} {X X' : Finset V} (h : IsSameSideCollisionPair G t X X') :
    IsSameSideCollisionPair G t X' X := by
  obtain ⟨hX, hX', hne, hgX, hgX', x₁, hx₁, x₂, hx₂, y₁, hy₁, y₂, hy₂, hnex, hney⟩ :=
    isSameSideCollisionPair_iff.mp h
  rw [Finset.inter_comm] at hx₁ hx₂ hy₁ hy₂
  exact isSameSideCollisionPair_iff.mpr
    ⟨hX', hX, hne.symm, hgX', hgX, x₁, hx₁, x₂, hx₂, y₁, hy₁, y₂, hy₂, hnex, hney⟩

/-- Unified structural core shared by both opposite-side and same-side collision pairs in a
$B_t$-free graph: distinct $t$-sets $X, W$ of exact codegree $t + 1$ with
$X \cup N(X) = W \cup N(W)$ and a vertex $z \in N(X)$ adjacent to two distinct vertices
$y_1, y_2 \in N(X)$. -/
def IsSpecialCore {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (X W : Finset V) : Prop :=
  2 ≤ t ∧ #X = t ∧ #W = t ∧ X ≠ W ∧ codegree G X = t + 1 ∧ codegree G W = t + 1 ∧
    X ∪ commonNeighborsFinset G X = W ∪ commonNeighborsFinset G W ∧
    ∃ y₁ ∈ commonNeighborsFinset G X, ∃ y₂ ∈ commonNeighborsFinset G X,
      ∃ z ∈ commonNeighborsFinset G X, y₁ ≠ y₂ ∧ z ≠ y₁ ∧ z ≠ y₂ ∧ G.Adj z y₁ ∧ G.Adj z y₂

lemma isSpecialCore_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (X W : Finset V) :
    IsSpecialCore G t X W =
      (2 ≤ t ∧ #X = t ∧ #W = t ∧ X ≠ W ∧ codegree G X = t + 1 ∧ codegree G W = t + 1 ∧
        X ∪ commonNeighborsFinset G X = W ∪ commonNeighborsFinset G W ∧
        ∃ y₁ ∈ commonNeighborsFinset G X, ∃ y₂ ∈ commonNeighborsFinset G X,
          ∃ z ∈ commonNeighborsFinset G X,
            y₁ ≠ y₂ ∧ z ≠ y₁ ∧ z ≠ y₂ ∧ G.Adj z y₁ ∧ G.Adj z y₂) := by rfl

@[simp]
lemma isSpecialCore_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} {X W : Finset V} :
    IsSpecialCore G t X W ↔
      2 ≤ t ∧ #X = t ∧ #W = t ∧ X ≠ W ∧ codegree G X = t + 1 ∧ codegree G W = t + 1 ∧
        X ∪ commonNeighborsFinset G X = W ∪ commonNeighborsFinset G W ∧
        ∃ y₁ ∈ commonNeighborsFinset G X, ∃ y₂ ∈ commonNeighborsFinset G X,
          ∃ z ∈ commonNeighborsFinset G X,
            y₁ ≠ y₂ ∧ z ≠ y₁ ∧ z ≠ y₂ ∧ G.Adj z y₁ ∧ G.Adj z y₂ := by rfl

/-- Decidability of `IsSpecialCore G t X W`. -/
instance instDecidableIsSpecialCore {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (X W : Finset V) :
    Decidable (IsSpecialCore G t X W) :=
  decidable_of_iff _ isSpecialCore_iff.symm

/-- A vertex subset $V_0 \subseteq V$ is a *special set* in $G$ if $V_0 = X \cup N(X)$ for some
pair $(X, W)$ satisfying `IsSpecialCore G t X W`. -/
def IsSpecialSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (V₀ : Finset V) : Prop :=
  ∃ X W : Finset V, IsSpecialCore G t X W ∧ V₀ = X ∪ commonNeighborsFinset G X

lemma isSpecialSet_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (V₀ : Finset V) :
    IsSpecialSet G t V₀ =
      (∃ X W : Finset V, IsSpecialCore G t X W ∧ V₀ = X ∪ commonNeighborsFinset G X) := by rfl

@[simp]
lemma isSpecialSet_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} {V₀ : Finset V} :
    IsSpecialSet G t V₀ ↔
      ∃ X W : Finset V, IsSpecialCore G t X W ∧ V₀ = X ∪ commonNeighborsFinset G X := by rfl

/-- Decidability of `IsSpecialSet G t V₀`. -/
instance instDecidableIsSpecialSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (V₀ : Finset V) :
    Decidable (IsSpecialSet G t V₀) :=
  decidable_of_iff _ isSpecialSet_iff.symm

/-- Shared $B_t$ constructor across root edge $x_0 v$ ($x_0 \in X$, $v \in N(X)$): combines one
explicit $4$-cycle $x_0 p_0 q_0 v$ with $(t - 1)$ biclique $4$-cycles pairing $B_0 \subseteq N(X)$
against $X \setminus \{x_0\}$. -/
private lemma not_free_of_one_cycle_and_cn {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {X B₀ : Finset V}
    (hX : #X = t) {x₀ v p₀ q₀ : V} (hx₀ : x₀ ∈ X) (hv : v ∈ commonNeighborsFinset G X)
    (hB₀_sub : B₀ ⊆ commonNeighborsFinset G X) (hB₀ : #B₀ = t - 1)
    (hup₀ : G.Adj x₀ p₀) (hp₀q₀ : G.Adj p₀ q₀) (hq₀v : G.Adj q₀ v)
    (hvp₀ : v ≠ p₀) (hv_nB : v ∉ B₀) (hp₀_nB : p₀ ∉ B₀) (hq₀_nB : q₀ ∉ B₀)
    (hp₀_nA : ∀ x ∈ X, x ≠ x₀ → p₀ ≠ x) (hq₀_nX : q₀ ∉ X) :
    ¬ (bookCycleGraph t).Free G := by
  classical
  have ht : 1 ≤ t := by have := Finset.card_pos.mpr ⟨x₀, hx₀⟩; omega
  let A₀ := X.erase x₀
  have hA₀ : #A₀ = t - 1 := by rw [Finset.card_erase_of_mem hx₀, hX]
  have hdisjXCN := disjoint_commonNeighborsFinset (G := G) X
  let eB : Fin (t - 1) ≃ B₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB₀])).symm
  let eA : Fin (t - 1) ≃ A₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA₀])).symm
  let p : Fin t → V := fun k ↦ if hk : k.1 = 0 then p₀ else (eB ⟨k.1 - 1, by omega⟩).1
  let q : Fin t → V := fun k ↦ if hk : k.1 = 0 then q₀ else (eA ⟨k.1 - 1, by omega⟩).1
  have hpq : ∀ k : Fin t, (k.1 = 0 ∧ p k = p₀ ∧ q k = q₀) ∨
      ∃ idx : Fin (t - 1), k.1 = idx.1 + 1 ∧ p k = (eB idx).1 ∧ q k = (eA idx).1 := fun k ↦ by
    by_cases hk : k.1 = 0
    · exact Or.inl ⟨hk, by simp [p, hk], by simp [q, hk]⟩
    · exact Or.inr ⟨⟨k.1 - 1, by omega⟩, by dsimp; omega, by simp [p, hk], by simp [q, hk]⟩
  have hp_inj : Function.Injective p := fun i j hij ↦ by
    rcases hpq i with ⟨_, hpi, _⟩ | ⟨idx₁, _, hpi, _⟩ <;>
      rcases hpq j with ⟨_, hpj, _⟩ | ⟨idx₂, _, hpj, _⟩ <;> rw [hpi, hpj] at hij
    · exact Fin.ext (by omega)
    · exact False.elim (hp₀_nB (by rw [hij]; exact (eB idx₂).2))
    · exact False.elim (hp₀_nB (by rw [← hij]; exact (eB idx₁).2))
    · have he := Fin.ext_iff.mp (eB.injective (Subtype.ext hij)); exact Fin.ext (by omega)
  have hq_inj : Function.Injective q := fun i j hij ↦ by
    rcases hpq i with ⟨_, _, hqi⟩ | ⟨idx₁, _, _, hqi⟩ <;>
      rcases hpq j with ⟨_, _, hqj⟩ | ⟨idx₂, _, _, hqj⟩ <;> rw [hqi, hqj] at hij
    · exact Fin.ext (by omega)
    · exact False.elim (hq₀_nX (by rw [hij]; exact Finset.mem_of_mem_erase (eA idx₂).2))
    · exact False.elim (hq₀_nX (by rw [← hij]; exact Finset.mem_of_mem_erase (eA idx₁).2))
    · have he := Fin.ext_iff.mp (eA.injective (Subtype.ext hij)); exact Fin.ext (by omega)
  intro hfree
  refine hfree ⟨copyBookCycleGraph x₀ v p q (mem_commonNeighborsFinset.mp hv x₀ hx₀) hp_inj hq_inj
    (fun k heq ↦ ?_) (fun k heq ↦ ?_) (fun k heq ↦ ?_) (fun k heq ↦ ?_)
    (fun j k heq ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)⟩
  · rcases hpq k with ⟨_, hpk, _⟩ | ⟨idx, _, hpk, _⟩ <;> rw [hpk] at heq
    · exact hup₀.ne heq
    · exact Finset.disjoint_left.mp hdisjXCN hx₀ (by rw [heq]; exact hB₀_sub (eB idx).2)
  · rcases hpq k with ⟨_, hpk, _⟩ | ⟨idx, _, hpk, _⟩ <;> rw [hpk] at heq
    · exact hvp₀ heq
    · exact hv_nB (by rw [heq]; exact (eB idx).2)
  · rcases hpq k with ⟨_, _, hqk⟩ | ⟨idx, _, _, hqk⟩ <;> rw [hqk] at heq
    · exact hq₀_nX (by rw [← heq]; exact hx₀)
    · exact (Finset.mem_erase.mp (eA idx).2).1 heq.symm
  · rcases hpq k with ⟨_, _, hqk⟩ | ⟨idx, _, _, hqk⟩ <;> rw [hqk] at heq
    · exact hq₀v.ne.symm heq
    · exact Finset.disjoint_right.mp hdisjXCN hv
        (by rw [heq]; exact Finset.mem_of_mem_erase (eA idx).2)
  · rcases hpq j with ⟨_, hpj, _⟩ | ⟨idx₁, _, hpj, _⟩ <;>
      rcases hpq k with ⟨_, _, hqk⟩ | ⟨idx₂, _, _, hqk⟩ <;> rw [hpj, hqk] at heq
    · exact hp₀q₀.ne heq
    · exact hp₀_nA _ (Finset.mem_of_mem_erase (eA idx₂).2) (Finset.mem_erase.mp (eA idx₂).2).1 heq
    · exact hq₀_nB (by rw [← heq]; exact (eB idx₁).2)
    · exact Finset.disjoint_right.mp hdisjXCN (hB₀_sub (eB idx₁).2)
        (by rw [heq]; exact Finset.mem_of_mem_erase (eA idx₂).2)
  · rcases hpq k with ⟨_, hpk, _⟩ | ⟨idx, _, hpk, _⟩ <;> rw [hpk]
    · exact hup₀
    · exact mem_commonNeighborsFinset.mp (hB₀_sub (eB idx).2) x₀ hx₀
  · rcases hpq k with ⟨_, hpk, hqk⟩ | ⟨idx, _, hpk, hqk⟩ <;> rw [hpk, hqk]
    · exact hp₀q₀
    · exact (mem_commonNeighborsFinset.mp (hB₀_sub (eB idx).2) _
        (Finset.mem_of_mem_erase (eA idx).2)).symm
  · rcases hpq k with ⟨_, _, hqk⟩ | ⟨idx, _, _, hqk⟩ <;> rw [hqk]
    · exact hq₀v
    · exact mem_commonNeighborsFinset.mp hv _ (Finset.mem_of_mem_erase (eA idx).2)

/-- If $Z \subseteq N(X)$ has size $t + 1$ with `#X = t` in a $B_t$-free graph $G$, then the
common neighbors of any two distinct vertices $z_1, z_2 \in Z$ lie inside $X \cup Z$. -/
private lemma commonNeighbors_pair_subset_of_subset_cn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (hfree : (bookCycleGraph t).Free G)
    {X Z : Finset V} (hX : #X = t) (hZ_sub : Z ⊆ commonNeighborsFinset G X) (hZ : #Z = t + 1)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z) (hne : z₁ ≠ z₂) :
    commonNeighborsFinset G {z₁, z₂} ⊆ X ∪ Z := by
  intro w hw
  by_contra hwn
  have h2le : 2 ≤ #Z := by
    have := Finset.card_le_card (Finset.insert_subset hz₁ (Finset.singleton_subset_iff.mpr hz₂))
    rwa [Finset.card_pair hne] at this
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < #X)
  let B₀ := (Z.erase z₁).erase z₂
  have hB₀_Z : B₀ ⊆ Z := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hB₀_card : #B₀ = t - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hz₂⟩),
      Finset.card_erase_of_mem hz₁, hZ]; omega
  exact not_free_of_one_cycle_and_cn hX hx₁ (hZ_sub hz₂) (hB₀_Z.trans hZ_sub) hB₀_card
    (mem_commonNeighborsFinset.mp (hZ_sub hz₁) x₁ hx₁)
    (mem_commonNeighborsFinset.mp hw z₁ (by simp))
    (mem_commonNeighborsFinset.mp hw z₂ (by simp)).symm hne.symm
    (fun hm ↦ (Finset.mem_erase.mp hm).1 rfl)
    (fun hm ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl)
    (fun hm ↦ hwn (Finset.mem_union_right _ (hB₀_Z hm)))
    (fun x hx _ h ↦
      Finset.disjoint_right.mp (disjoint_commonNeighborsFinset X) (hZ_sub hz₁) (h ▸ hx))
    (fun hm ↦ hwn (Finset.mem_union_left _ hm)) hfree

/-- Choose a $(t + 1)$-subset $Z \subseteq N(X)$ containing two prescribed distinct common
neighbors $y_1, y_2 \in N(X)$ whenever $X$ is a good $t$-set with $1 \le t$. -/
private lemma exists_subset_cn_card_succ_of_good {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {X : Finset V}
    (hX : #X = t) (hgX : IsGoodSet G X) {y₁ y₂ : V}
    (hy₁ : y₁ ∈ commonNeighborsFinset G X) (hy₂ : y₂ ∈ commonNeighborsFinset G X) (hne : y₁ ≠ y₂) :
    ∃ Z : Finset V, Z ⊆ commonNeighborsFinset G X ∧ #Z = t + 1 ∧ y₁ ∈ Z ∧ y₂ ∈ Z := by
  classical
  have hge : t + 1 ≤ #(commonNeighborsFinset G X) := by
    have hg := isGoodSet_iff.mp hgX; rwa [hX, codegree_def] at hg
  have hsdiff : t - 1 ≤ #(commonNeighborsFinset G X \ {y₁, y₂}) := by
    rw [Finset.card_sdiff_of_subset
        (Finset.insert_subset hy₁ (Finset.singleton_subset_iff.mpr hy₂)), Finset.card_pair hne]
    omega
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hsdiff
  have hy₁_nR : y₁ ∉ R := fun hm ↦ (Finset.mem_sdiff.mp (hR_sub hm)).2 (Finset.mem_insert_self _ _)
  have hy₂_nR : y₂ ∉ R := fun hm ↦
    (Finset.mem_sdiff.mp (hR_sub hm)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨insert y₁ (insert y₂ R),
    Finset.insert_subset hy₁ (Finset.insert_subset hy₂ (hR_sub.trans sdiff_subset)), ?_,
    Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  rw [Finset.card_insert_of_notMem (by simp [hne, hy₁_nR]),
    Finset.card_insert_of_notMem hy₂_nR, hR_card]; omega

/-- If $Z \subseteq N(X)$ has size $t + 1$ ($t \ge 2$) and contains a vertex $z \in Z$ adjacent to
two distinct vertices $y_1, y_2 \in Z$, then $N(X) = Z$ in any $B_t$-free graph. -/
private lemma eq_commonNeighborsFinset_of_triangle_in_cn {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hfree : (bookCycleGraph t).Free G) {X Z : Finset V} (hX : #X = t)
    (hZ_sub : Z ⊆ commonNeighborsFinset G X) (hZ : #Z = t + 1)
    {y₁ y₂ z : V} (hy₁ : y₁ ∈ Z) (hy₂ : y₂ ∈ Z) (hz : z ∈ Z)
    (hney : y₁ ≠ y₂) (hzy₁ : z ≠ y₁) (hzy₂ : z ≠ y₂) (hadj₁ : G.Adj z y₁) (hadj₂ : G.Adj z y₂) :
    commonNeighborsFinset G X = Z := by
  classical
  by_contra hne_eq
  obtain ⟨u_ex, hu_cn, hu_nZ⟩ := Finset.not_subset.mp fun hsub ↦
    hne_eq (Finset.Subset.antisymm hsub hZ_sub)
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < #X)
  let R := ((Z.erase y₁).erase y₂).erase z
  have hR_sub_Z : R ⊆ Z :=
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans (Finset.erase_subset _ _)
  have hR_card : #R = t - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzy₂, Finset.mem_erase.mpr ⟨hzy₁, hz⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hney.symm, hy₂⟩),
      Finset.card_erase_of_mem hy₁, hZ]; omega
  let B₀ := insert u_ex R
  have hB₀_card : #B₀ = t - 1 := by
    rw [Finset.card_insert_of_notMem (fun hm ↦ hu_nZ (hR_sub_Z hm)), hR_card]; omega
  exact not_free_of_one_cycle_and_cn hX hx₁ (hZ_sub hy₁)
    (Finset.insert_subset hu_cn (hR_sub_Z.trans hZ_sub)) hB₀_card
    (mem_commonNeighborsFinset.mp (hZ_sub hy₂) x₁ hx₁) hadj₂.symm hadj₁ hney
    (fun hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ hu_nZ (h ▸ hy₁)) fun hmR ↦
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmR))).1 rfl)
    (fun hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ hu_nZ (h ▸ hy₂)) fun hmR ↦
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmR)).1 rfl)
    (fun hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ hu_nZ (h ▸ hz)) fun hmR ↦
      (Finset.mem_erase.mp hmR).1 rfl)
    (fun x hx _ h ↦ Finset.disjoint_right.mp (disjoint_commonNeighborsFinset X)
      (hZ_sub hy₂) (h ▸ hx))
    (fun hm ↦ Finset.disjoint_left.mp (disjoint_commonNeighborsFinset X) hm (hZ_sub hz)) hfree

/-- Common neighbors of any two distinct vertices $u, v \in X$ lie in $X \cup N(X)$ whenever
$\#X = t \ge 2$, $\#N(X) = t + 1$, and $N(X)$ contains $z$ adjacent to distinct $y_1, y_2$. -/
private lemma commonNeighbors_pair_X_subset_of_triangle_in_cn {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hfree : (bookCycleGraph t).Free G) {X : Finset V} (hX : #X = t)
    (hZ : #(commonNeighborsFinset G X) = t + 1)
    {y₁ y₂ z : V} (hy₁ : y₁ ∈ commonNeighborsFinset G X)
    (hy₂ : y₂ ∈ commonNeighborsFinset G X) (hz : z ∈ commonNeighborsFinset G X)
    (hney : y₁ ≠ y₂) (hzy₁ : z ≠ y₁) (hzy₂ : z ≠ y₂) (hadj₁ : G.Adj z y₁) (hadj₂ : G.Adj z y₂)
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v) :
    commonNeighborsFinset G {u, v} ⊆ X ∪ commonNeighborsFinset G X := by
  intro w hw; by_contra hwn
  let Z := commonNeighborsFinset G X
  have hdisjXZ : Disjoint X Z := disjoint_commonNeighborsFinset X
  let B₀ := ((Z.erase y₁).erase y₂).erase z
  let A₀ := (X.erase u).erase v
  have hB₀_Z : B₀ ⊆ Z :=
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans (Finset.erase_subset _ _)
  have hA₀_X : A₀ ⊆ X := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hB₀_card : #B₀ = t - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzy₂, Finset.mem_erase.mpr ⟨hzy₁, hz⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hney.symm, hy₂⟩),
      Finset.card_erase_of_mem hy₁, hZ]; omega
  have hA₀_card : #A₀ = t - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
      Finset.card_erase_of_mem hu, hX]; omega
  let eB : Fin (t - 2) ≃ B₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB₀_card])).symm
  let eA : Fin (t - 2) ≃ A₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA₀_card])).symm
  let p : Fin t → V := fun k ↦
    if hk0 : k.1 = 0 then y₁ else if hk1 : k.1 = 1 then w else (eB ⟨k.1 - 2, by omega⟩).1
  let q : Fin t → V := fun k ↦
    if hk0 : k.1 = 0 then z else if hk1 : k.1 = 1 then v else (eA ⟨k.1 - 2, by omega⟩).1
  have hpq : ∀ k : Fin t, (k.1 = 0 ∧ p k = y₁ ∧ q k = z) ∨ (k.1 = 1 ∧ p k = w ∧ q k = v) ∨
      ∃ idx : Fin (t - 2), k.1 = idx.1 + 2 ∧ p k = (eB idx).1 ∧ q k = (eA idx).1 := fun k ↦ by
    by_cases hk0 : k.1 = 0
    · exact Or.inl ⟨hk0, by simp [p, hk0], by simp [q, hk0]⟩
    · by_cases hk1 : k.1 = 1
      · exact Or.inr (Or.inl ⟨hk1, by simp [p, hk1], by simp [q, hk1]⟩)
      · exact Or.inr (Or.inr ⟨⟨k.1 - 2, by omega⟩, by dsimp; omega,
          by simp [p, hk0, hk1], by simp [q, hk0, hk1]⟩)
  have hp_inj : Function.Injective p := fun i j hij ↦ by
    rcases hpq i with ⟨_, hpi, _⟩ | ⟨_, hpi, _⟩ | ⟨idx₁, _, hpi, _⟩ <;>
      rcases hpq j with ⟨_, hpj, _⟩ | ⟨_, hpj, _⟩ | ⟨idx₂, _, hpj, _⟩ <;> rw [hpi, hpj] at hij
    · exact Fin.ext (by omega)
    · exact False.elim (hwn (Finset.mem_union_right _ (hij ▸ hy₁)))
    · exact False.elim
        ((Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
          (hij ▸ (eB idx₂).2)))).1 rfl)
    · exact False.elim (hwn (Finset.mem_union_right _ (hij.symm ▸ hy₁)))
    · exact Fin.ext (by omega)
    · exact False.elim (hwn (Finset.mem_union_right _ (hB₀_Z (hij ▸ (eB idx₂).2))))
    · exact False.elim
        ((Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
          (hij.symm ▸ (eB idx₁).2)))).1 rfl)
    · exact False.elim (hwn (Finset.mem_union_right _ (hB₀_Z (hij.symm ▸ (eB idx₁).2))))
    · exact Fin.ext (by have := Fin.ext_iff.mp (eB.injective (Subtype.ext hij)); omega)
  have hq_inj : Function.Injective q := fun i j hij ↦ by
    rcases hpq i with ⟨_, _, hqi⟩ | ⟨_, _, hqi⟩ | ⟨idx₁, _, _, hqi⟩ <;>
      rcases hpq j with ⟨_, _, hqj⟩ | ⟨_, _, hqj⟩ | ⟨idx₂, _, _, hqj⟩ <;> rw [hqi, hqj] at hij
    · exact Fin.ext (by omega)
    · exact False.elim (Finset.disjoint_right.mp hdisjXZ hz (hij ▸ hv))
    · exact False.elim (Finset.disjoint_right.mp hdisjXZ hz (hij ▸ hA₀_X (eA idx₂).2))
    · exact False.elim (Finset.disjoint_right.mp hdisjXZ hz (hij.symm ▸ hv))
    · exact Fin.ext (by omega)
    · exact False.elim ((Finset.mem_erase.mp (hij ▸ (eA idx₂).2)).1 rfl)
    · exact False.elim (Finset.disjoint_right.mp hdisjXZ hz (hij.symm ▸ hA₀_X (eA idx₁).2))
    · exact False.elim ((Finset.mem_erase.mp (hij.symm ▸ (eA idx₁).2)).1 rfl)
    · exact Fin.ext (by have := Fin.ext_iff.mp (eA.injective (Subtype.ext hij)); omega)
  have huw : G.Adj u w := mem_commonNeighborsFinset.mp hw u (by simp)
  have hvw : G.Adj v w := mem_commonNeighborsFinset.mp hw v (by simp)
  refine hfree ⟨copyBookCycleGraph u y₂ p q (mem_commonNeighborsFinset.mp hy₂ u hu) hp_inj hq_inj
    (fun k heq ↦ ?_) (fun k heq ↦ ?_) (fun k heq ↦ ?_) (fun k heq ↦ ?_)
    (fun j k heq ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)⟩
  · rcases hpq k with ⟨_, hpk, _⟩ | ⟨_, hpk, _⟩ | ⟨idx, _, hpk, _⟩ <;> rw [hpk] at heq
    · exact Finset.disjoint_left.mp hdisjXZ hu (heq ▸ hy₁)
    · exact huw.ne heq
    · exact Finset.disjoint_left.mp hdisjXZ hu (heq ▸ hB₀_Z (eB idx).2)
  · rcases hpq k with ⟨_, hpk, _⟩ | ⟨_, hpk, _⟩ | ⟨idx, _, hpk, _⟩ <;> rw [hpk] at heq
    · exact hney.symm heq
    · exact hwn (Finset.mem_union_right _ (heq.symm ▸ hy₂))
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (heq ▸ (eB idx).2))).1 rfl
  · rcases hpq k with ⟨_, _, hqk⟩ | ⟨_, _, hqk⟩ | ⟨idx, _, _, hqk⟩ <;> rw [hqk] at heq
    · exact Finset.disjoint_left.mp hdisjXZ hu (heq ▸ hz)
    · exact huv heq
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (heq ▸ (eA idx).2))).1 rfl
  · rcases hpq k with ⟨_, _, hqk⟩ | ⟨_, _, hqk⟩ | ⟨idx, _, _, hqk⟩ <;> rw [hqk] at heq
    · exact hzy₂ heq.symm
    · exact Finset.disjoint_right.mp hdisjXZ hy₂ (heq ▸ hv)
    · exact Finset.disjoint_right.mp hdisjXZ hy₂ (heq ▸ hA₀_X (eA idx).2)
  · rcases hpq j with ⟨_, hpj, _⟩ | ⟨_, hpj, _⟩ | ⟨idx₁, _, hpj, _⟩ <;>
      rcases hpq k with ⟨_, _, hqk⟩ | ⟨_, _, hqk⟩ | ⟨idx₂, _, _, hqk⟩ <;> rw [hpj, hqk] at heq
    · exact hzy₁ heq.symm
    · exact Finset.disjoint_right.mp hdisjXZ hy₁ (heq ▸ hv)
    · exact Finset.disjoint_right.mp hdisjXZ hy₁ (heq ▸ hA₀_X (eA idx₂).2)
    · exact hwn (Finset.mem_union_right _ (heq ▸ hz))
    · exact hvw.ne.symm heq
    · exact hwn (Finset.mem_union_left _ (hA₀_X (heq ▸ (eA idx₂).2)))
    · exact (Finset.mem_erase.mp (heq.symm ▸ (eB idx₁).2)).1 rfl
    · exact Finset.disjoint_left.mp hdisjXZ hv (heq.symm ▸ hB₀_Z (eB idx₁).2)
    · exact Finset.disjoint_right.mp hdisjXZ (hB₀_Z (eB idx₁).2) (heq ▸ hA₀_X (eA idx₂).2)
  · rcases hpq k with ⟨_, hpk, _⟩ | ⟨_, hpk, _⟩ | ⟨idx, _, hpk, _⟩ <;> rw [hpk]
    · exact mem_commonNeighborsFinset.mp hy₁ u hu
    · exact huw
    · exact mem_commonNeighborsFinset.mp (hB₀_Z (eB idx).2) u hu
  · rcases hpq k with ⟨_, hpk, hqk⟩ | ⟨_, hpk, hqk⟩ | ⟨idx, _, hpk, hqk⟩ <;> rw [hpk, hqk]
    · exact hadj₁.symm
    · exact hvw.symm
    · exact (mem_commonNeighborsFinset.mp (hB₀_Z (eB idx).2) _ (hA₀_X (eA idx).2)).symm
  · rcases hpq k with ⟨_, _, hqk⟩ | ⟨_, _, hqk⟩ | ⟨idx, _, _, hqk⟩ <;> rw [hqk]
    · exact hadj₂
    · exact mem_commonNeighborsFinset.mp hy₂ v hv
    · exact mem_commonNeighborsFinset.mp hy₂ _ (hA₀_X (eA idx).2)

/-- Internal one-sided core proof for `IsOppositeSpecialPair`. -/
private lemma opposite_one_sided {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {X Y : Finset V} (h : IsOppositeSpecialPair G t X Y) :
    2 ≤ t ∧ X ≠ Y ∧ codegree G X = t + 1 ∧ Y ⊆ X ∪ commonNeighborsFinset G X ∧
      commonNeighborsFinset G Y ⊆ X ∪ commonNeighborsFinset G X ∧
      ∃ y₁ ∈ commonNeighborsFinset G X, ∃ y₂ ∈ commonNeighborsFinset G X,
        ∃ z ∈ commonNeighborsFinset G X, y₁ ≠ y₂ ∧ z ≠ y₁ ∧ z ≠ y₂ ∧ G.Adj z y₁ ∧ G.Adj z y₂ := by
  obtain ⟨hX, hY, hgX, hgY, x₁, hx₁, x₂, hx₂, y₁, hy₁, y₂, hy₂, hneX, hneY, hy₁X, hy₂X,
    _, hx₂Y⟩ := isOppositeSpecialPair_iff.mp h
  have ht2 : 2 ≤ t := by
    have hc := Finset.card_le_card (Finset.insert_subset hx₁ (Finset.singleton_subset_iff.mpr hx₂))
    rwa [Finset.card_pair hneX, hX] at hc
  obtain ⟨Z, hZ_sub, hZ_card, hy₁Z, hy₂Z⟩ :=
    exists_subset_cn_card_succ_of_good (by omega) hX hgX hy₁X hy₂X hneY
  have hNY_sub : commonNeighborsFinset G Y ⊆ X ∪ Z :=
    (commonNeighborsFinset_subset_of_subset
      (Finset.insert_subset hy₁ (Finset.singleton_subset_iff.mpr hy₂))).trans
      (commonNeighbors_pair_subset_of_subset_cn hfree hX hZ_sub hZ_card hy₁Z hy₂Z hneY)
  have hNY_ge : t + 1 ≤ #(commonNeighborsFinset G Y) := by
    have hg := isGoodSet_iff.mp hgY; rwa [hY, codegree_def] at hg
  obtain ⟨z, hzNY, hznX⟩ := Finset.not_subset.mp fun (hsub : commonNeighborsFinset G Y ⊆ X) ↦ by
    have hcard := Finset.card_le_card hsub; rw [hX] at hcard; omega
  have hzZ : z ∈ Z := (Finset.mem_union.mp (hNY_sub hzNY)).resolve_left hznX
  have hadj₁ : G.Adj z y₁ := (mem_commonNeighborsFinset.mp hzNY y₁ hy₁).symm
  have hadj₂ : G.Adj z y₂ := (mem_commonNeighborsFinset.mp hzNY y₂ hy₂).symm
  have hCN_eq : commonNeighborsFinset G X = Z :=
    eq_commonNeighborsFinset_of_triangle_in_cn ht2 hfree hX hZ_sub hZ_card
      hy₁Z hy₂Z hzZ hneY hadj₁.ne hadj₂.ne hadj₁ hadj₂
  have hY_sub : Y ⊆ X ∪ Z := fun yt hyt ↦ by
    by_contra hytn
    let B₀ := (Z.erase y₂).erase z
    have hB₀_Z : B₀ ⊆ Z := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hB₀_card : #B₀ = t - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hadj₂.ne, hzZ⟩),
        Finset.card_erase_of_mem hy₂Z, hZ_card]; omega
    exact not_free_of_one_cycle_and_cn hX hx₂ (hZ_sub hy₂Z) (hB₀_Z.trans hZ_sub) hB₀_card
      (mem_commonNeighborsFinset.mp hx₂Y yt hyt).symm
      (mem_commonNeighborsFinset.mp hzNY yt hyt) hadj₂
      (fun heq ↦ hytn (Finset.mem_union_right _ (heq ▸ hy₂Z)))
      (fun hm ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl)
      (fun hm ↦ hytn (Finset.mem_union_right _ (hB₀_Z hm)))
      (fun hm ↦ (Finset.mem_erase.mp hm).1 rfl)
      (fun x hx _ h ↦ hytn (Finset.mem_union_left _ (h ▸ hx)))
      (fun hm ↦ Finset.disjoint_left.mp (disjoint_commonNeighborsFinset X) hm (hZ_sub hzZ)) hfree
  have hXY_ne : X ≠ Y := fun heq ↦ not_mem_commonNeighborsFinset (heq.symm ▸ hy₁) hy₁X
  rw [← hCN_eq] at hY_sub hNY_sub hy₁Z hy₂Z hzZ
  exact ⟨ht2, hXY_ne, by rw [codegree_def, hCN_eq, hZ_card], hY_sub, hNY_sub,
    y₁, hy₁Z, y₂, hy₂Z, z, hzZ, hneY, hadj₁.ne, hadj₂.ne, hadj₁, hadj₂⟩

/-- In a $B_t$-free graph, if $(X, Y)$ is an opposite-side special pair, then both $Y$ and $N(Y)$
are contained in $X \cup N(X)$. -/
theorem subset_union_commonNeighbors_of_isOppositeSpecialPair {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {X Y : Finset V} (h : IsOppositeSpecialPair G t X Y) :
    Y ⊆ X ∪ commonNeighborsFinset G X ∧
      commonNeighborsFinset G Y ⊆ X ∪ commonNeighborsFinset G X := by
  obtain ⟨_, _, _, hY, hNY, _⟩ := opposite_one_sided hfree h; exact ⟨hY, hNY⟩

/-- In a $B_t$-free graph, every opposite-side special pair $(X, Y)$ has exact codegrees
$d(X) = t + 1$ and $d(Y) = t + 1$. -/
theorem codegree_eq_of_isOppositeSpecialPair {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (hfree : (bookCycleGraph t).Free G) {X Y : Finset V}
    (h : IsOppositeSpecialPair G t X Y) : codegree G X = t + 1 ∧ codegree G Y = t + 1 := by
  classical
  exact ⟨(opposite_one_sided hfree h).2.2.1, (opposite_one_sided hfree h.symm).2.2.1⟩

/-- In a $B_t$-free graph, every opposite-side special pair $(X, Y)$ satisfies
$X \cup N(X) = Y \cup N(Y)$. -/
theorem union_commonNeighbors_eq_of_isOppositeSpecialPair {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {X Y : Finset V} (h : IsOppositeSpecialPair G t X Y) :
    X ∪ commonNeighborsFinset G X = Y ∪ commonNeighborsFinset G Y := by
  obtain ⟨hY₁, hNY₁⟩ := subset_union_commonNeighbors_of_isOppositeSpecialPair hfree h
  obtain ⟨hX₂, hNX₂⟩ := subset_union_commonNeighbors_of_isOppositeSpecialPair hfree h.symm
  exact Finset.Subset.antisymm (Finset.union_subset hX₂ hNX₂) (Finset.union_subset hY₁ hNY₁)

/-- Every opposite-side special pair in a $B_t$-free graph forms a `IsSpecialCore`. -/
theorem isSpecialCore_of_isOppositeSpecialPair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {X Y : Finset V} (h : IsOppositeSpecialPair G t X Y) :
    IsSpecialCore G t X Y := by
  obtain ⟨ht2, hne, hcX, _, _, htri⟩ := opposite_one_sided hfree h
  obtain ⟨hX, hY, _⟩ := isOppositeSpecialPair_iff.mp h
  exact isSpecialCore_iff.mpr ⟨ht2, hX, hY, hne, hcX,
    (codegree_eq_of_isOppositeSpecialPair hfree h).2,
    union_commonNeighbors_eq_of_isOppositeSpecialPair hfree h, htri⟩

/-- Every opposite-side special pair in a $B_t$-free graph generates a special set
$X \cup N(X)$. -/
theorem isSpecialSet_of_isOppositeSpecialPair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {X Y : Finset V} (h : IsOppositeSpecialPair G t X Y) :
    IsSpecialSet G t (X ∪ commonNeighborsFinset G X) :=
  isSpecialSet_iff.mpr ⟨X, Y, isSpecialCore_of_isOppositeSpecialPair hfree h, rfl⟩

/-- Internal one-sided core proof for `IsSameSideCollisionPair`. -/
private lemma same_side_one_sided {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {X X' : Finset V} (h : IsSameSideCollisionPair G t X X') :
    2 ≤ t ∧ codegree G X = t + 1 ∧ X' ⊆ X ∪ commonNeighborsFinset G X ∧
      commonNeighborsFinset G X' ⊆ X ∪ commonNeighborsFinset G X ∧
      ∃ y₁ ∈ commonNeighborsFinset G X, ∃ y₂ ∈ commonNeighborsFinset G X,
        ∃ z ∈ commonNeighborsFinset G X, y₁ ≠ y₂ ∧ z ≠ y₁ ∧ z ≠ y₂ ∧ G.Adj z y₁ ∧ G.Adj z y₂ := by
  obtain ⟨hX, hX', hne, hgX, _, x₁, hx₁, x₂, hx₂, y₁, hy₁, y₂, hy₂, hnex, hney⟩ :=
    isSameSideCollisionPair_iff.mp h
  obtain ⟨hx₁X, hx₁X'⟩ := Finset.mem_inter.mp hx₁
  obtain ⟨hx₂X, hx₂X'⟩ := Finset.mem_inter.mp hx₂
  obtain ⟨hy₁X, hy₁X'⟩ := Finset.mem_inter.mp hy₁
  obtain ⟨hy₂X, hy₂X'⟩ := Finset.mem_inter.mp hy₂
  have ht2 : 2 ≤ t := by
    have hc :=
      Finset.card_le_card (Finset.insert_subset hx₁X (Finset.singleton_subset_iff.mpr hx₂X))
    rwa [Finset.card_pair hnex, hX] at hc
  obtain ⟨Z, hZ_sub, hZ_card, hy₁Z, hy₂Z⟩ :=
    exists_subset_cn_card_succ_of_good (by omega) hX hgX hy₁X hy₂X hney
  have hX'_cn : X' ⊆ commonNeighborsFinset G {y₁, y₂} := fun u hu ↦
    mem_commonNeighborsFinset.mpr fun w hw ↦ (Finset.mem_insert.mp hw).elim
      (fun hw1 ↦ (mem_commonNeighborsFinset.mp (hw1 ▸ hy₁X') u hu).symm)
      (fun hw2 ↦ (mem_commonNeighborsFinset.mp ((Finset.mem_singleton.mp hw2) ▸ hy₂X') u hu).symm)
  have hX'_sub : X' ⊆ X ∪ Z :=
    hX'_cn.trans (commonNeighbors_pair_subset_of_subset_cn hfree hX hZ_sub hZ_card hy₁Z hy₂Z hney)
  obtain ⟨z, hzX', hznX⟩ := Finset.not_subset.mp fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hX, hX'])).symm
  have hzZ : z ∈ Z := (Finset.mem_union.mp (hX'_sub hzX')).resolve_left hznX
  have hadj₁ : G.Adj z y₁ := mem_commonNeighborsFinset.mp hy₁X' z hzX'
  have hadj₂ : G.Adj z y₂ := mem_commonNeighborsFinset.mp hy₂X' z hzX'
  have hCN_eq : commonNeighborsFinset G X = Z :=
    eq_commonNeighborsFinset_of_triangle_in_cn ht2 hfree hX hZ_sub hZ_card
      hy₁Z hy₂Z hzZ hney hadj₁.ne hadj₂.ne hadj₁ hadj₂
  rw [← hCN_eq] at hX'_sub hy₁Z hy₂Z hzZ hZ_card
  have hNX'_sub : commonNeighborsFinset G X' ⊆ X ∪ commonNeighborsFinset G X :=
    (commonNeighborsFinset_subset_of_subset
      (Finset.insert_subset hx₁X' (Finset.singleton_subset_iff.mpr hx₂X'))).trans
      (commonNeighbors_pair_X_subset_of_triangle_in_cn ht2 hfree hX hZ_card
        hy₁Z hy₂Z hzZ hney hadj₁.ne hadj₂.ne hadj₁ hadj₂ hx₁X hx₂X hnex)
  exact ⟨ht2, by rw [codegree_def, hZ_card], hX'_sub, hNX'_sub,
    y₁, hy₁Z, y₂, hy₂Z, z, hzZ, hney, hadj₁.ne, hadj₂.ne, hadj₁, hadj₂⟩

/-- In a $B_t$-free graph, if $(X, X')$ is a same-side collision pair, then both $X'$ and
$N(X')$ are contained in $X \cup N(X)$. -/
theorem subset_union_commonNeighbors_of_isSameSideCollisionPair {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {X X' : Finset V} (h : IsSameSideCollisionPair G t X X') :
    X' ⊆ X ∪ commonNeighborsFinset G X ∧
      commonNeighborsFinset G X' ⊆ X ∪ commonNeighborsFinset G X := by
  obtain ⟨_, _, hX', hNX', _⟩ := same_side_one_sided hfree h; exact ⟨hX', hNX'⟩

/-- In a $B_t$-free graph, every same-side collision pair $(X, X')$ has exact codegrees
$d(X) = t + 1$ and $d(X') = t + 1$. -/
theorem codegree_eq_of_isSameSideCollisionPair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {X X' : Finset V} (h : IsSameSideCollisionPair G t X X') :
    codegree G X = t + 1 ∧ codegree G X' = t + 1 :=
  ⟨(same_side_one_sided hfree h).2.1, (same_side_one_sided hfree h.symm).2.1⟩

/-- In a $B_t$-free graph, every same-side collision pair $(X, X')$ satisfies
$X \cup N(X) = X' \cup N(X')$. -/
theorem union_commonNeighbors_eq_of_isSameSideCollisionPair {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {X X' : Finset V} (h : IsSameSideCollisionPair G t X X') :
    X ∪ commonNeighborsFinset G X = X' ∪ commonNeighborsFinset G X' := by
  obtain ⟨hX'₁, hNX'₁⟩ := subset_union_commonNeighbors_of_isSameSideCollisionPair hfree h
  obtain ⟨hX₂, hNX₂⟩ := subset_union_commonNeighbors_of_isSameSideCollisionPair hfree h.symm
  exact Finset.Subset.antisymm (Finset.union_subset hX₂ hNX₂) (Finset.union_subset hX'₁ hNX'₁)

/-- Every same-side collision pair in a $B_t$-free graph forms a `IsSpecialCore`. -/
theorem isSpecialCore_of_isSameSideCollisionPair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {X X' : Finset V} (h : IsSameSideCollisionPair G t X X') :
    IsSpecialCore G t X X' := by
  obtain ⟨ht2, hcX, _, _, htri⟩ := same_side_one_sided hfree h
  obtain ⟨hX, hX', hne, _⟩ := isSameSideCollisionPair_iff.mp h
  exact isSpecialCore_iff.mpr ⟨ht2, hX, hX', hne, hcX,
    (codegree_eq_of_isSameSideCollisionPair hfree h).2,
    union_commonNeighbors_eq_of_isSameSideCollisionPair hfree h, htri⟩

/-- Every same-side collision pair in a $B_t$-free graph generates a special set
$X \cup N(X)$. -/
theorem isSpecialSet_of_isSameSideCollisionPair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {X X' : Finset V} (h : IsSameSideCollisionPair G t X X') :
    IsSpecialSet G t (X ∪ commonNeighborsFinset G X) :=
  isSpecialSet_iff.mpr ⟨X, X', isSpecialCore_of_isSameSideCollisionPair hfree h, rfl⟩

/-- Under `IsSpecialCore G t X W`, every vertex $v \in N(X)$ has at least one neighbor inside
$N(X)$. -/
private lemma exists_adj_mem_cn_of_isSpecialCore {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {X W : Finset V}
    (hcore : IsSpecialCore G t X W) {v : V} (hv : v ∈ commonNeighborsFinset G X) :
    ∃ z' ∈ commonNeighborsFinset G X, G.Adj v z' := by
  obtain ⟨_, hX, hW, hXW, _, hcW, hunion, _⟩ := isSpecialCore_iff.mp hcore
  rcases Finset.mem_union.mp (hunion ▸ Finset.mem_union_right _ hv) with hvW | hvNW
  · obtain ⟨z', hz'NW, hz'nX⟩ :=
      Finset.not_subset.mp fun (hsub : commonNeighborsFinset G W ⊆ X) ↦ by
        have hc := Finset.card_le_card hsub; rw [← codegree_def, hcW, hX] at hc; omega
    have hz'U : z' ∈ X ∪ commonNeighborsFinset G X := by
      rw [hunion]; exact Finset.mem_union_right _ hz'NW
    exact ⟨z', (Finset.mem_union.mp hz'U).resolve_left hz'nX,
      mem_commonNeighborsFinset.mp hz'NW v hvW⟩
  · obtain ⟨z', hz'W, hz'nX⟩ := Finset.not_subset.mp fun hsub ↦
      hXW (Finset.eq_of_subset_of_card_le hsub (by rw [hX, hW])).symm
    have hz'U : z' ∈ X ∪ commonNeighborsFinset G X := by
      rw [hunion]; exact Finset.mem_union_left _ hz'W
    exact ⟨z', (Finset.mem_union.mp hz'U).resolve_left hz'nX,
      (mem_commonNeighborsFinset.mp hvNW z' hz'W).symm⟩

/-- Every special set $V_0$ in a $B_t$-free graph is closed under pairwise common neighborhoods:
for any two distinct $u, v \in V_0$, $N(\{u, v\}) \subseteq V_0$. -/
theorem commonNeighbors_pair_subset_of_isSpecialSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {V₀ : Finset V} (hV₀ : IsSpecialSet G t V₀)
    {u v : V} (hu : u ∈ V₀) (hv : v ∈ V₀) (huv : u ≠ v) :
    commonNeighborsFinset G {u, v} ⊆ V₀ := by
  obtain ⟨X, W, hcore, rfl⟩ := isSpecialSet_iff.mp hV₀
  obtain ⟨ht2, hX, _, _, hcX, _, _, y₁, hy₁, y₂, hy₂, z, hz, hney, hzy₁, hzy₂, hadj₁, hadj₂⟩ :=
    isSpecialCore_iff.mp hcore
  have hZ_card : #(commonNeighborsFinset G X) = t + 1 := by rwa [← codegree_def]
  have hmixed : ∀ {a b : V}, a ∈ X → b ∈ commonNeighborsFinset G X →
      commonNeighborsFinset G {a, b} ⊆ X ∪ commonNeighborsFinset G X := fun {a b} ha hb w hw ↦ by
    by_contra hwn
    let Z := commonNeighborsFinset G X
    obtain ⟨z', hz', hadj_bz'⟩ := exists_adj_mem_cn_of_isSpecialCore hcore hb
    let B₀ := (Z.erase b).erase z'
    have hB₀_Z : B₀ ⊆ Z := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hB₀_card : #B₀ = t - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hadj_bz'.ne.symm, hz'⟩),
        Finset.card_erase_of_mem hb, hZ_card]; omega
    exact not_free_of_one_cycle_and_cn hX ha hz' hB₀_Z hB₀_card
      (mem_commonNeighborsFinset.mp hw a (by simp))
      (mem_commonNeighborsFinset.mp hw b (by simp)).symm hadj_bz'
      (fun h ↦ hwn (Finset.mem_union_right _ (h ▸ hz')))
      (fun hm ↦ (Finset.mem_erase.mp hm).1 rfl)
      (fun hm ↦ hwn (Finset.mem_union_right _ (hB₀_Z hm)))
      (fun hm ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl)
      (fun x hx _ h ↦ hwn (Finset.mem_union_left _ (h ▸ hx)))
      (fun hm ↦ Finset.disjoint_left.mp (disjoint_commonNeighborsFinset X) hm hb) hfree
  rcases Finset.mem_union.mp hu with huX | huZ <;> rcases Finset.mem_union.mp hv with hvX | hvZ
  · exact commonNeighbors_pair_X_subset_of_triangle_in_cn ht2 hfree hX hZ_card
      hy₁ hy₂ hz hney hzy₁ hzy₂ hadj₁ hadj₂ huX hvX huv
  · exact hmixed huX hvZ
  · rw [Finset.pair_comm u v]; exact hmixed hvX huZ
  · exact commonNeighbors_pair_subset_of_subset_cn hfree hX subset_rfl hZ_card huZ hvZ huv

/-- Every special set in a $B_t$-free graph has cardinality $2t + 1$. -/
theorem card_eq_of_isSpecialSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {V₀ : Finset V}
    (hV₀ : IsSpecialSet G t V₀) : #V₀ = 2 * t + 1 := by
  obtain ⟨X, _, hcore, rfl⟩ := isSpecialSet_iff.mp hV₀
  obtain ⟨_, hX, _, _, hcX, _⟩ := isSpecialCore_iff.mp hcore
  rw [Finset.card_union_of_disjoint (disjoint_commonNeighborsFinset X), hX, ← codegree_def, hcX]
  omega

/-- Two distinct special sets in a $B_t$-free graph share no edges: their induced subgraphs are
edge-disjoint. -/
theorem disjoint_edges_of_isSpecialSet_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {V₁ V₂ : Finset V}
    (hV₁ : IsSpecialSet G t V₁) (hV₂ : IsSpecialSet G t V₂) (hne : V₁ ≠ V₂)
    {u v : V} (hu₁ : u ∈ V₁) (hv₁ : v ∈ V₁) (hu₂ : u ∈ V₂) (hv₂ : v ∈ V₂) : ¬ G.Adj u v := by
  intro hadj
  have hc₁ : #V₁ = 2 * t + 1 := card_eq_of_isSpecialSet hV₁
  have hc₂ : #V₂ = 2 * t + 1 := card_eq_of_isSpecialSet hV₂
  obtain ⟨X, W, hcore, hV₁_eq⟩ := isSpecialSet_iff.mp hV₁
  obtain ⟨ht2, hX, _, _, hcX, _⟩ := isSpecialCore_iff.mp hcore
  have hZ_card : #(commonNeighborsFinset G X) = t + 1 := by rwa [← codegree_def]
  have hcaseZ : ∀ {a b : V}, a ∈ commonNeighborsFinset G X → b ∈ commonNeighborsFinset G X →
      a ≠ b → a ∈ V₂ → b ∈ V₂ → False := fun {a b} ha hb hab ha₂ hb₂ ↦ by
    have hX_cn : X ⊆ commonNeighborsFinset G {a, b} := fun x hx ↦
      mem_commonNeighborsFinset.mpr fun w hw ↦ (Finset.mem_insert.mp hw).elim
        (fun hw1 ↦ (mem_commonNeighborsFinset.mp (hw1 ▸ ha) x hx).symm)
        (fun hw2 ↦ (mem_commonNeighborsFinset.mp ((Finset.mem_singleton.mp hw2) ▸ hb) x hx).symm)
    have hX_sub : X ⊆ V₂ :=
      hX_cn.trans (commonNeighbors_pair_subset_of_isSpecialSet hfree hV₂ ha₂ hb₂ hab)
    obtain ⟨x₁, hx₁, x₂, hx₂, hnex⟩ := Finset.one_lt_card.mp (by omega : 1 < #X)
    have hZ_sub : commonNeighborsFinset G X ⊆ V₂ :=
      (commonNeighborsFinset_subset_of_subset
        (Finset.insert_subset hx₁ (Finset.singleton_subset_iff.mpr hx₂))).trans
        (commonNeighbors_pair_subset_of_isSpecialSet hfree hV₂ (hX_sub hx₁) (hX_sub hx₂) hnex)
    exact hne (Finset.eq_of_subset_of_card_le (hV₁_eq ▸ Finset.union_subset hX_sub hZ_sub)
      (by rw [hc₁, hc₂]))
  have hcaseX : ∀ {a b : V}, a ∈ X → b ∈ X → a ≠ b → a ∈ V₂ → b ∈ V₂ → False :=
    fun {a b} ha hb hab ha₂ hb₂ ↦ by
      have hZ_sub : commonNeighborsFinset G X ⊆ V₂ :=
        (commonNeighborsFinset_subset_of_subset
          (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))).trans
          (commonNeighbors_pair_subset_of_isSpecialSet hfree hV₂ ha₂ hb₂ hab)
      obtain ⟨z₁, hz₁, z₂, hz₂, hnez⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < #(commonNeighborsFinset G X))
      exact hcaseZ hz₁ hz₂ hnez (hZ_sub hz₁) (hZ_sub hz₂)
  have hcaseMix : ∀ {a b : V}, a ∈ X → b ∈ commonNeighborsFinset G X →
      a ∈ V₂ → b ∈ V₂ → G.Adj a b → False := fun {a b} ha hb ha₂ hb₂ hab_adj ↦ by
    obtain ⟨z', hz', hadj_bz'⟩ := exists_adj_mem_cn_of_isSpecialCore hcore hb
    have hz'_cn : z' ∈ commonNeighborsFinset G {a, b} :=
      mem_commonNeighborsFinset.mpr fun w hw ↦ (Finset.mem_insert.mp hw).elim
        (fun hw1 ↦ hw1 ▸ mem_commonNeighborsFinset.mp hz' a ha)
        (fun hw2 ↦ (Finset.mem_singleton.mp hw2) ▸ hadj_bz')
    exact hcaseZ hb hz' hadj_bz'.ne hb₂
      (commonNeighbors_pair_subset_of_isSpecialSet hfree hV₂ ha₂ hb₂ hab_adj.ne hz'_cn)
  rw [hV₁_eq] at hu₁ hv₁
  rcases Finset.mem_union.mp hu₁ with huX | huZ <;> rcases Finset.mem_union.mp hv₁ with hvX | hvZ
  · exact hcaseX huX hvX hadj.ne hu₂ hv₂
  · exact hcaseMix huX hvZ hu₂ hv₂ hadj
  · exact hcaseMix hvX huZ hv₂ hu₂ hadj.symm
  · exact hcaseZ huZ hvZ hadj.ne hu₂ hv₂

/-- If two special sets in a $B_t$-free graph both contain the endpoints of an edge $uv$, then the
two special sets are equal. -/
theorem eq_of_isSpecialSet_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {V₁ V₂ : Finset V}
    (hV₁ : IsSpecialSet G t V₁) (hV₂ : IsSpecialSet G t V₂)
    {u v : V} (hu₁ : u ∈ V₁) (hv₁ : v ∈ V₁) (hu₂ : u ∈ V₂) (hv₂ : v ∈ V₂)
    (hadj : G.Adj u v) : V₁ = V₂ :=
  by_contra fun hne ↦ disjoint_edges_of_isSpecialSet_ne hfree hV₁ hV₂ hne hu₁ hv₁ hu₂ hv₂ hadj

/-- If two subgraphs $C_1, C_2$ supported in special sets $V_1, V_2$ of a $B_t$-free graph share
at least one edge, then $V_1 = V_2$. -/
theorem eq_specialSet_of_shared_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {V₁ V₂ : Finset V}
    (hV₁ : IsSpecialSet G t V₁) (hV₂ : IsSpecialSet G t V₂) {C₁ C₂ : G.Subgraph}
    (hC₁ : ∀ x ∈ C₁.verts, x ∈ V₁) (hC₂ : ∀ x ∈ C₂.verts, x ∈ V₂)
    (he : ∃ u v : V, C₁.Adj u v ∧ C₂.Adj u v) : V₁ = V₂ := by
  obtain ⟨u, v, h₁, h₂⟩ := he
  exact eq_of_isSpecialSet_of_adj hfree hV₁ hV₂ (hC₁ u (C₁.edge_vert h₁))
    (hC₁ v (C₁.edge_vert h₁.symm)) (hC₂ u (C₂.edge_vert h₂))
    (hC₂ v (C₂.edge_vert h₂.symm)) (C₁.adj_sub h₁)

end SpecialSetsAndClaims

/-! ### Quantitative Special-Set Hypergraph Bound and Asymptotic Good $C_4$ Lower Bound -/

section GoodFourCycleLowerBound

/-- Every special set spans at least $t(t + 1)$ edges of $G$, and distinct special sets are
edge-disjoint, so $t(t + 1)$ times the number of special sets is at most $\#E(G)$. -/
theorem mul_card_specialSets_le_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (hfree : (bookCycleGraph t).Free G) :
    t * (t + 1) * #(((Finset.univ : Finset V).powersetCard (2 * t + 1)).filter
      (IsSpecialSet G t)) ≤ #G.edgeFinset := by
  let SpecSets := ((Finset.univ : Finset V).powersetCard (2 * t + 1)).filter (IsSpecialSet G t)
  let spEdges : Finset V → Finset (Sym2 V) := fun V₀ ↦ G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ V₀
  have hdisj : (SpecSets : Set (Finset V)).PairwiseDisjoint spEdges := fun V₁ hV₁ V₂ hV₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨heG, hmem₁⟩ := Finset.mem_filter.mp he₁
      exact disjoint_edges_of_isSpecialSet_ne hfree
        (Finset.mem_filter.mp (Finset.mem_coe.mp hV₁)).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp hV₂)).2 hne
        (hmem₁ u (Sym2.mem_mk_left u v)) (hmem₁ v (Sym2.mem_mk_right u v))
        ((Finset.mem_filter.mp he₂).2 u (Sym2.mem_mk_left u v))
        ((Finset.mem_filter.mp he₂).2 v (Sym2.mem_mk_right u v)) (SimpleGraph.mem_edgeFinset.mp heG)
  have hlower : ∀ V₀ ∈ SpecSets, t * (t + 1) ≤ #(spEdges V₀) := fun V₀ hV₀ ↦ by
    obtain ⟨X, _, hcore, rfl⟩ := isSpecialSet_iff.mp (Finset.mem_filter.mp hV₀).2
    obtain ⟨_, hX, _, _, hcX, _⟩ := isSpecialCore_iff.mp hcore
    let Z := commonNeighborsFinset G X
    have hZ : #Z = t + 1 := by rwa [← codegree_def]
    let mkE : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
    have hmaps : Set.MapsTo mkE ((X ×ˢ Z : Finset (V × V)) : Set (V × V))
        (spEdges (X ∪ Z) : Set (Sym2 V)) := by
      rintro ⟨x, z⟩ hxz
      obtain ⟨hx, hz⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hxz)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
        (mem_commonNeighborsFinset.mp hz x hx), fun w hw ↦ (Sym2.mem_iff.mp hw).elim
          (fun h ↦ h ▸ Finset.mem_union_left _ hx) (fun h ↦ h ▸ Finset.mem_union_right _ hz)⟩)
    have hinj : Set.InjOn mkE ((X ×ˢ Z : Finset (V × V)) : Set (V × V)) := by
      rintro ⟨x₁, z₁⟩ h₁ ⟨x₂, z₂⟩ h₂ heq
      exact (Sym2.eq_iff.mp heq).elim (fun ⟨hx, hz⟩ ↦ Prod.ext hx hz) fun ⟨hxz, _⟩ ↦
        False.elim (Finset.disjoint_left.mp (disjoint_commonNeighborsFinset X)
          (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).1
          (hxz ▸ (Finset.mem_product.mp (Finset.mem_coe.mp h₂)).2))
    calc t * (t + 1) = #(X ×ˢ Z) := by rw [Finset.card_product, hX, hZ]
      _ ≤ #(spEdges (X ∪ Z)) := Finset.card_le_card_of_injOn mkE hmaps hinj
  calc t * (t + 1) * #SpecSets = ∑ _V₀ ∈ SpecSets, t * (t + 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ V₀ ∈ SpecSets, #(spEdges V₀) := Finset.sum_le_sum hlower
    _ = #(SpecSets.biUnion spEdges) := (Finset.card_biUnion hdisj).symm
    _ ≤ #G.edgeFinset := Finset.card_le_card
        (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)

/-- Quantitative deterministic bound relating the codegree-binomial sum over good $t$-sets to
`goodFourCycleCount G t` plus a $t$-dependent multiple of `#G.edgeFinset`. -/
theorem sum_goodSet_choose_two_le_goodFourCycleCount_add {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : (bookCycleGraph t).Free G) :
    t * (t + 1) *
        (∑ S ∈ (Finset.univ : Finset V).powersetCard t with IsGoodSet G S,
          (codegree G S).choose 2 * t.choose 2) ≤
      t * (t + 1) * goodFourCycleCount G t +
        (2 * t + 1).choose t * (2 * t + 1).choose 2 ^ 2 * #G.edgeFinset := by
  classical
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp
  · let GoodSets := {S ∈ (Finset.univ : Finset V).powersetCard t | IsGoodSet G S}
    let Triples := GoodSets.sigma fun S ↦
      S.powersetCard 2 ×ˢ (commonNeighborsFinset G S).powersetCard 2
    have hTriples_card : #Triples = ∑ S ∈ GoodSets, (codegree G S).choose 2 * t.choose 2 := by
      rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2, codegree_def, mul_comm]
    have hhadj : ∀ p : Σ _ : Finset V, Finset V × Finset V,
        ∀ u ∈ p.2.1, ∀ w ∈ p.2.2, p ∈ Triples → G.Adj u w := fun p u hu w hw hp ↦ by
      obtain ⟨hP, hQ⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hp).2
      exact mem_commonNeighborsFinset.mp
        ((Finset.mem_powersetCard.mp hQ).1 hw) u ((Finset.mem_powersetCard.mp hP).1 hu)
    let φ : (Σ _ : Finset V, Finset V × Finset V) → G.Subgraph := fun p ↦
      if hp : p ∈ Triples then pairCycleSubgraph G (fun u hu w hw ↦ hhadj p u hu w hw hp) else ⊥
    have hφ_good : ∀ p ∈ Triples, φ p ∈ goodFourCycles G t := fun ⟨S, P, Q⟩ hp ↦ by
      dsimp only [φ]; simp only [hp, ↓reduceDIte]
      obtain ⟨hS, hp2⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hP, _⟩ := Finset.mem_product.mp hp2
      obtain ⟨hP_sub, hP_card⟩ := Finset.mem_powersetCard.mp hP
      obtain ⟨hQ_sub, hQ_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hp2).2
      have hdisj : Disjoint P Q := (disjoint_commonNeighborsFinset S).mono hP_sub hQ_sub
      obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := Finset.one_lt_card.mp (by rw [hP_card]; decide)
      refine mem_goodFourCycles_iff.mpr ⟨pairCycleSubgraph_mem_fourCycles hP_card hQ_card hdisj _,
        S, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2, (Finset.mem_filter.mp hS).2,
        u₁, Finset.mem_coe.mpr (Finset.mem_union_left _ hu₁),
        u₂, Finset.mem_coe.mpr (Finset.mem_union_left _ hu₂), hu, ?_, hP_sub hu₁, hP_sub hu₂⟩
      rintro (⟨_, hu₂Q⟩ | ⟨_, hu₁Q⟩)
      · exact Finset.disjoint_left.mp hdisj hu₂ hu₂Q
      · exact Finset.disjoint_left.mp hdisj hu₁ hu₁Q
    have hcollide_spec : ∀ {p₁ p₂ : Σ _ : Finset V, Finset V × Finset V},
        p₁ ∈ Triples → p₂ ∈ Triples → p₁ ≠ p₂ → φ p₁ = φ p₂ →
        IsSpecialSet G t (p₁.1 ∪ commonNeighborsFinset G p₁.1) := by
      rintro ⟨S₁, P₁, Q₁⟩ ⟨S₂, P₂, Q₂⟩ hp₁ hp₂ hne heq
      dsimp only [φ] at heq; simp only [hp₁, hp₂, ↓reduceDIte] at heq
      obtain ⟨hS₁, hp₁2⟩ := Finset.mem_sigma.mp hp₁
      obtain ⟨hP₁_sub, hP₁_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁2).1
      obtain ⟨hQ₁_sub, hQ₁_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁2).2
      obtain ⟨hS₂, hp₂2⟩ := Finset.mem_sigma.mp hp₂
      obtain ⟨hP₂_sub, hP₂_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂2).1
      obtain ⟨hQ₂_sub, hQ₂_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂2).2
      obtain ⟨u₁, u₂, hu, rfl⟩ := Finset.card_eq_two.mp hP₁_card
      obtain ⟨w₁, w₂, hw, rfl⟩ := Finset.card_eq_two.mp hQ₁_card
      obtain ⟨a₁, a₂, ha, rfl⟩ := Finset.card_eq_two.mp hP₂_card
      obtain ⟨b₁, b₂, hb, rfl⟩ := Finset.card_eq_two.mp hQ₂_card
      have hd₁ : ∀ x ∈ ({u₁, u₂} : Finset V), ∀ y ∈ ({w₁, w₂} : Finset V), x ≠ y :=
        fun _ hx _ hy h ↦ Finset.disjoint_left.mp (disjoint_commonNeighborsFinset S₁)
          (hP₁_sub hx) (h ▸ hQ₁_sub hy)
      have hd₂ : ∀ x ∈ ({a₁, a₂} : Finset V), ∀ y ∈ ({b₁, b₂} : Finset V), x ≠ y :=
        fun _ hx _ hy h ↦ Finset.disjoint_left.mp (disjoint_commonNeighborsFinset S₂)
          (hP₂_sub hx) (h ▸ hQ₂_sub hy)
      have ha₁ := fun u hu' w hw' ↦ hhadj ⟨S₁, {u₁, u₂}, {w₁, w₂}⟩ u hu' w hw' hp₁
      have ha₂ := fun u hu' w hw' ↦ hhadj ⟨S₂, {a₁, a₂}, {b₁, b₂}⟩ u hu' w hw' hp₂
      rw [pairCycleSubgraph_eq_fourCycleSubgraph (ha₁ u₁ (by simp) w₁ (by simp))
            (ha₁ u₁ (by simp) w₂ (by simp)) (ha₁ u₂ (by simp) w₁ (by simp))
            (ha₁ u₂ (by simp) w₂ (by simp)) ha₁,
          pairCycleSubgraph_eq_fourCycleSubgraph (ha₂ a₁ (by simp) b₁ (by simp))
            (ha₂ a₁ (by simp) b₂ (by simp)) (ha₂ a₂ (by simp) b₁ (by simp))
            (ha₂ a₂ (by simp) b₂ (by simp)) ha₂,
          fourCycleSubgraph_eq_iff hu hw (hd₁ u₁ (by simp) w₁ (by simp))
            (hd₁ u₁ (by simp) w₂ (by simp)) (hd₁ u₂ (by simp) w₁ (by simp))
            (hd₁ u₂ (by simp) w₂ (by simp)) (hd₂ a₁ (by simp) b₁ (by simp))
            (hd₂ a₁ (by simp) b₂ (by simp)) (hd₂ a₂ (by simp) b₁ (by simp))
            (hd₂ a₂ (by simp) b₂ (by simp))] at heq
      have hS₁_card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).2
      have hS₁_good := (Finset.mem_filter.mp hS₁).2
      have hS₂_card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).2
      have hS₂_good := (Finset.mem_filter.mp hS₂).2
      rcases heq with ⟨hP_eq, hQ_eq⟩ | ⟨hPQ_eq, hQP_eq⟩
      · have hS_ne : S₁ ≠ S₂ := fun hS_eq ↦ by
          subst hS_eq; exact hne (Sigma.ext rfl (heq_of_eq (Prod.ext hP_eq hQ_eq)))
        have hP₂' : ({u₁, u₂} : Finset V) ⊆ S₂ := hP_eq.symm ▸ hP₂_sub
        have hQ₂' : ({w₁, w₂} : Finset V) ⊆ commonNeighborsFinset G S₂ := hQ_eq.symm ▸ hQ₂_sub
        exact isSpecialSet_of_isSameSideCollisionPair hfree
          (isSameSideCollisionPair_iff.mpr ⟨hS₁_card, hS₂_card, hS_ne, hS₁_good, hS₂_good,
            u₁, Finset.mem_inter.mpr ⟨hP₁_sub (by simp), hP₂' (by simp)⟩,
            u₂, Finset.mem_inter.mpr ⟨hP₁_sub (by simp), hP₂' (by simp)⟩,
            w₁, Finset.mem_inter.mpr ⟨hQ₁_sub (by simp), hQ₂' (by simp)⟩,
            w₂, Finset.mem_inter.mpr ⟨hQ₁_sub (by simp), hQ₂' (by simp)⟩, hu, hw⟩)
      · have hP₂' : ({u₁, u₂} : Finset V) ⊆ commonNeighborsFinset G S₂ := hPQ_eq.symm ▸ hQ₂_sub
        have hQ₂' : ({w₁, w₂} : Finset V) ⊆ S₂ := hQP_eq.symm ▸ hP₂_sub
        exact isSpecialSet_of_isOppositeSpecialPair hfree
          (isOppositeSpecialPair_iff.mpr ⟨hS₁_card, hS₂_card, hS₁_good, hS₂_good,
            u₁, hP₁_sub (by simp), u₂, hP₁_sub (by simp), w₁, hQ₂' (by simp),
            w₂, hQ₂' (by simp), hu, hw, hQ₁_sub (by simp), hQ₁_sub (by simp),
            hP₂' (by simp), hP₂' (by simp)⟩)
    let Colliding := Triples.filter fun p ↦ IsSpecialSet G t (p.1 ∪ commonNeighborsFinset G p.1)
    let NonColliding :=
      Triples.filter fun p ↦ ¬ IsSpecialSet G t (p.1 ∪ commonNeighborsFinset G p.1)
    have hsplit : #Colliding + #NonColliding = #Triples := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
        (Finset.sum_filter_add_sum_filter_not (s := Triples)
          (p := fun p ↦ IsSpecialSet G t (p.1 ∪ commonNeighborsFinset G p.1)) (f := fun _ ↦ 1) :
          (∑ x ∈ Colliding, 1) + ∑ x ∈ NonColliding, 1 = ∑ _x ∈ Triples, 1)
    have hNC_le : #NonColliding ≤ goodFourCycleCount G t := by
      rw [goodFourCycleCount_def]
      refine Finset.card_le_card_of_injOn φ
        (fun p hp ↦ Finset.mem_coe.mpr (hφ_good p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1))
        fun p₁ hp₁ p₂ hp₂ heq ↦ by_contra fun hne ↦
          (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
            (hcollide_spec (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1
              (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1 hne heq)
    let SpecSets := ((Finset.univ : Finset V).powersetCard (2 * t + 1)).filter (IsSpecialSet G t)
    let C_t := (2 * t + 1).choose t * (2 * t + 1).choose 2 ^ 2
    have hCol_le : #Colliding ≤ C_t * #SpecSets := by
      have hmaps : ∀ p ∈ Colliding, p.1 ∪ commonNeighborsFinset G p.1 ∈ SpecSets := fun p hp ↦
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          card_eq_of_isSpecialSet (Finset.mem_filter.mp hp).2⟩, (Finset.mem_filter.mp hp).2⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ V₀ ∈ SpecSets, #(Colliding.filter fun p ↦ p.1 ∪ commonNeighborsFinset G p.1 = V₀)
          ≤ ∑ _V₀ ∈ SpecSets, C_t := Finset.sum_le_sum fun V₀ hV₀ ↦ by
            have hV₀_card : #V₀ = 2 * t + 1 :=
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hV₀).1).2
            let Fib := Colliding.filter fun p ↦ p.1 ∪ commonNeighborsFinset G p.1 = V₀
            let Box := V₀.powersetCard t ×ˢ (V₀.powersetCard 2 ×ˢ V₀.powersetCard 2)
            let toTuple : (Σ _ : Finset V, Finset V × Finset V) →
                Finset V × Finset V × Finset V := fun p ↦ (p.1, p.2.1, p.2.2)
            have htup_maps : Set.MapsTo toTuple (Fib : Set _) (Box : Set _) := by
              rintro ⟨S, P, Q⟩ hp
              obtain ⟨hpC, hV₀_eq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
              obtain ⟨hS, hp2⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp hpC).1
              obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hp2
              have hS_sub : S ⊆ V₀ := hV₀_eq ▸ Finset.subset_union_left
              have hCN_sub : commonNeighborsFinset G S ⊆ V₀ := hV₀_eq ▸ Finset.subset_union_right
              obtain ⟨hP_sub, hP_card⟩ := Finset.mem_powersetCard.mp hP
              obtain ⟨hQ_sub, hQ_card⟩ := Finset.mem_powersetCard.mp hQ
              exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
                  ⟨hS_sub, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2⟩,
                Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hP_sub.trans hS_sub, hP_card⟩,
                  Finset.mem_powersetCard.mpr ⟨hQ_sub.trans hCN_sub, hQ_card⟩⟩⟩)
            have htup_inj : Set.InjOn toTuple (Fib : Set _) := fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h ↦ by
              simp only [toTuple, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
            calc #Fib ≤ #Box := Finset.card_le_card_of_injOn toTuple htup_maps htup_inj
              _ = C_t := by
                  rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard,
                    Finset.card_powersetCard, hV₀_card]; dsimp [C_t]; ring
        _ = C_t * #SpecSets := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hSpec_le := mul_card_specialSets_le_card_edgeFinset hfree
    have hCol_mul : t * (t + 1) * #Colliding ≤ C_t * #G.edgeFinset := by
      calc t * (t + 1) * #Colliding ≤ t * (t + 1) * (C_t * #SpecSets) :=
            Nat.mul_le_mul_left _ hCol_le
        _ = C_t * (t * (t + 1) * #SpecSets) := by ring
        _ ≤ C_t * #G.edgeFinset := Nat.mul_le_mul_left _ hSpec_le
    calc t * (t + 1) * ∑ S ∈ GoodSets, (codegree G S).choose 2 * t.choose 2
        = t * (t + 1) * #Triples := by rw [hTriples_card]
      _ = t * (t + 1) * #NonColliding + t * (t + 1) * #Colliding := by rw [← hsplit]; ring
      _ ≤ t * (t + 1) * goodFourCycleCount G t + C_t * #G.edgeFinset :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hNC_le) hCol_mul

private lemma two_mul_choose_two_real (d : ℕ) :
    2 * (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
  cases d with
  | zero => simp
  | succ k =>
    have h2 : 2 * (k + 1).choose 2 = (k + 1) * k := by
      have hdvd : 2 ∣ (k + 1) * k := by
        simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (k + 1)).two_dvd
      rw [Nat.choose_two_right (k + 1), Nat.add_sub_cancel, Nat.mul_div_cancel' hdvd]
    have hcast : ((2 * (k + 1).choose 2 : ℕ) : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at hcast ⊢; linarith

/-- For every $t \ge 1$ and $\varepsilon > 0$, every sufficiently large $B_t$-free graph $G$ on $n$
vertices satisfies
$N(C_4, G) + \varepsilon n^2 \ge \frac{1}{2} \binom{t}{2}
  \left(\sum_{u \in V} d(u)^2 - 2(4t - 1)e(G) - (t - 1)n^2\right)$. -/
theorem eventually_goodFourCycleCount_add_mul_sq_ge {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → (bookCycleGraph t).Free G →
          ((t.choose 2 : ℝ) / 2) *
              ((∑ u : V, (G.degree u : ℝ) ^ 2) -
                2 * (4 * (t : ℝ) - 1) * (#G.edgeFinset : ℝ) -
                ((t : ℝ) - 1) * (n : ℝ) ^ 2) ≤
            (goodFourCycleCount G t : ℝ) + ε * (n : ℝ) ^ 2 := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let D : ℝ := (t : ℝ) * ((t : ℝ) + 1)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let C_t : ℕ := (2 * t + 1).choose t * (2 * t + 1).choose 2 ^ 2
  let C_real : ℝ := ((2 * t + 1).choose t : ℝ) * ((2 * t + 1).choose 2 : ℝ) ^ 2
  let K : ℝ := C_real / D + 1
  have hK_pos : 0 < K := by dsimp [K, C_real, D]; positivity
  filter_upwards [eventually_card_edgeFinset_le_mul_sq_of_free_bookCycleGraph t
    (div_pos hε hK_pos)] with n hn V _ G _ hcard hfree
  classical
  have hedge : (#G.edgeFinset : ℝ) ≤ (ε / K) * (n : ℝ) ^ 2 := hn G hcard hfree
  have hdet_real : D * (∑ S ∈ (Finset.univ : Finset V).powersetCard t with IsGoodSet G S,
      ((codegree G S).choose 2 : ℝ) * (t.choose 2 : ℝ)) ≤
      D * (goodFourCycleCount G t : ℝ) + C_real * (#G.edgeFinset : ℝ) := by
    have hcast : ((t * (t + 1) *
        (∑ S ∈ (Finset.univ : Finset V).powersetCard t with IsGoodSet G S,
          (codegree G S).choose 2 * t.choose 2) : ℕ) : ℝ) ≤
        ((t * (t + 1) * goodFourCycleCount G t + C_t * #G.edgeFinset : ℕ) : ℝ) := by
      exact_mod_cast sum_goodSet_choose_two_le_goodFourCycleCount_add ht hfree
    dsimp only [C_t] at hcast; push_cast at hcast; exact hcast
  have hdiv : (∑ S ∈ (Finset.univ : Finset V).powersetCard t with IsGoodSet G S,
      ((codegree G S).choose 2 : ℝ) * (t.choose 2 : ℝ)) ≤
      (goodFourCycleCount G t : ℝ) + (C_real / D) * (#G.edgeFinset : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hD_pos
    have heq : D * ((goodFourCycleCount G t : ℝ) + (C_real / D) * (#G.edgeFinset : ℝ)) =
        D * (goodFourCycleCount G t : ℝ) + C_real * (#G.edgeFinset : ℝ) := by
      field_simp [hD_pos.ne']
    linarith
  have herr : (C_real / D) * (#G.edgeFinset : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    calc (C_real / D) * (#G.edgeFinset : ℝ) ≤ K * (#G.edgeFinset : ℝ) :=
          mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Nat.cast_nonneg _)
      _ ≤ K * ((ε / K) * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hedge hK_pos.le
      _ = ε * (n : ℝ) ^ 2 := by field_simp [hK_pos.ne']
  have hcodeg := sum_codegree_mul_sub_one_ge ht hfree
  rw [hcard] at hcodeg
  have hmul_codeg := mul_le_mul_of_nonneg_left hcodeg (by positivity : 0 ≤ (t.choose 2 : ℝ) / 2)
  have hsum_eq : ((t.choose 2 : ℝ) / 2) *
      (∑ S ∈ (Finset.univ : Finset V).powersetCard t with IsGoodSet G S,
        (codegree G S : ℝ) * ((codegree G S : ℝ) - 1)) =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard t with IsGoodSet G S,
        ((codegree G S).choose 2 : ℝ) * (t.choose 2 : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← two_mul_choose_two_real]; ring
  linarith

/-- Specialization of `eventually_goodFourCycleCount_add_mul_sq_ge` to graphs on $\mathrm{Fin}\,n$,
avoiding universe parameters. -/
theorem eventually_goodFourCycleCount_fin_add_mul_sq_ge {t : ℕ} (ht : 1 ≤ t) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (bookCycleGraph t).Free G →
          ((t.choose 2 : ℝ) / 2) *
              ((∑ u : Fin n, (G.degree u : ℝ) ^ 2) -
                2 * (4 * (t : ℝ) - 1) * (#G.edgeFinset : ℝ) -
                ((t : ℝ) - 1) * (n : ℝ) ^ 2) ≤
            (goodFourCycleCount G t : ℝ) + ε * (n : ℝ) ^ 2 := by
  filter_upwards [eventually_goodFourCycleCount_add_mul_sq_ge.{0} ht hε] with n hn G _ hfree
  exact hn G (Fintype.card_fin n) hfree

end GoodFourCycleLowerBound

end Papers.arxiv_2604_11366
