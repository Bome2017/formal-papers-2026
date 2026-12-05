module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Sandi Klavžar, Mirjana
   Mikalački, Andrej Taranenko, "Maker-Breaker Sabotage Game", arXiv:2606.27120,
   https://arxiv.org/abs/2606.27120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2606_27120.BasicClasses

/-!
# Triangle-Free Graphs with Sabotage Number Three

This module formalizes the three forbidden subgraphs of Figure `\ref{fig:forbidden}` and the
characterization of connected triangle-free graphs of order at least four with sabotage number
three from Section 2 of Jakovac, Klavžar, Mikalački, and
Taranenko, *Maker-Breaker Sabotage Game* (`arXiv:2606.27120`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_27120.forbiddenSubgraph1`,
  `Papers.arxiv_2606_27120.forbiddenSubgraph2`,
  `Papers.arxiv_2606_27120.forbiddenSubgraph3`: the three forbidden subgraphs on `Fin 8`,
  `Fin 7`, and `Fin 6`, together with their `@[simp]` adjacency characterizations, `DecidableRel`
  instances, connectedness proofs, and exact sabotage numbers (`= 4`).
* `Papers.arxiv_2606_27120.sabotageNumber_eq_three_iff_of_cliqueFree_three`: for a connected
  triangle-free finite graph `G` with `4 ≤ Fintype.card V`, `sabotageNumber G = 3` if and only if
  `3 ≤ G.maxDegree` and none of `forbiddenSubgraph1`, `forbiddenSubgraph2`, `forbiddenSubgraph3`
  is contained in `G` (`H ⊑ G`).

## Source correspondence

* `\label{fig:forbidden}`: `forbiddenSubgraph1`, `forbiddenSubgraph2`, `forbiddenSubgraph3`,
  `connected_forbiddenSubgraph1`, `connected_forbiddenSubgraph2`, `connected_forbiddenSubgraph3`,
  `four_le_sabotageNumber_forbiddenSubgraph1`, `four_le_sabotageNumber_forbiddenSubgraph2`,
  `four_le_sabotageNumber_forbiddenSubgraph3`, `sabotageNumber_forbiddenSubgraph1`,
  `sabotageNumber_forbiddenSubgraph2`, `sabotageNumber_forbiddenSubgraph3`.
* `\label{prp:delta=3-triangle-free}`: `sabotageNumber_eq_three_iff_of_cliqueFree_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_27120

open SimpleGraph

/-! ### Forbidden Subgraphs -/

section ForbiddenSubgraphs

/-- First forbidden subgraph on `Fin 8` from the triangle-free characterization: `0` is adjacent
to `1`, `1` is adjacent to `2, 3`, `2` is adjacent to `4, 5`, and `3` is adjacent to `6, 7`. -/
def forbiddenSubgraph1 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(1, 3), s(2, 4), s(2, 5), s(3, 6), s(3, 7)}

@[simp]
theorem forbiddenSubgraph1_adj (u v : Fin 8) :
    forbiddenSubgraph1.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(1, 3), s(2, 4), s(2, 5), s(3, 6), s(3, 7)} :
        Finset (Sym2 (Fin 8))) := by
  rw [forbiddenSubgraph1, SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton,
    and_iff_left_iff_imp]
  rintro (h | h | h | h | h | h | h) <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

instance instDecidableRelForbiddenSubgraph1Adj : DecidableRel forbiddenSubgraph1.Adj :=
  fun u v ↦ decidable_of_iff' _ (forbiddenSubgraph1_adj u v)

/-- Second forbidden subgraph on `Fin 7` from the triangle-free characterization: `0` is adjacent
to `1`, `1` is adjacent to `2, 3`, `2` is adjacent to `4, 5`, and `3` is adjacent to `5, 6`. -/
def forbiddenSubgraph2 : SimpleGraph (Fin 7) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(1, 3), s(2, 4), s(2, 5), s(3, 5), s(3, 6)}

@[simp]
theorem forbiddenSubgraph2_adj (u v : Fin 7) :
    forbiddenSubgraph2.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(1, 3), s(2, 4), s(2, 5), s(3, 5), s(3, 6)} :
        Finset (Sym2 (Fin 7))) := by
  rw [forbiddenSubgraph2, SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton,
    and_iff_left_iff_imp]
  rintro (h | h | h | h | h | h | h) <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

instance instDecidableRelForbiddenSubgraph2Adj : DecidableRel forbiddenSubgraph2.Adj :=
  fun u v ↦ decidable_of_iff' _ (forbiddenSubgraph2_adj u v)

/-- Third forbidden subgraph on `Fin 6` from the triangle-free characterization: `0` is adjacent
to `1`, `1` is adjacent to `2, 3`, `2` is adjacent to `4, 5`, and `3` is adjacent to `4, 5`. -/
def forbiddenSubgraph3 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(1, 3), s(2, 4), s(2, 5), s(3, 4), s(3, 5)}

@[simp]
theorem forbiddenSubgraph3_adj (u v : Fin 6) :
    forbiddenSubgraph3.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(1, 3), s(2, 4), s(2, 5), s(3, 4), s(3, 5)} :
        Finset (Sym2 (Fin 6))) := by
  rw [forbiddenSubgraph3, SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton,
    and_iff_left_iff_imp]
  rintro (h | h | h | h | h | h | h) <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

instance instDecidableRelForbiddenSubgraph3Adj : DecidableRel forbiddenSubgraph3.Adj :=
  fun u v ↦ decidable_of_iff' _ (forbiddenSubgraph3_adj u v)

private lemma connected_of_reachable_zero {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (h : ∀ v : Fin (n + 1), G.Reachable 0 v) : G.Connected where
  preconnected u v := (h u).symm.trans (h v)
  nonempty := ⟨0⟩

/-- The first forbidden subgraph `forbiddenSubgraph1` is connected. -/
theorem connected_forbiddenSubgraph1 : forbiddenSubgraph1.Connected := by
  refine connected_of_reachable_zero fun v ↦ ?_
  have h01 : forbiddenSubgraph1.Reachable 0 1 :=
    (by decide : forbiddenSubgraph1.Adj 0 1).reachable
  have h02 : forbiddenSubgraph1.Reachable 0 2 :=
    h01.trans (by decide : forbiddenSubgraph1.Adj 1 2).reachable
  have h03 : forbiddenSubgraph1.Reachable 0 3 :=
    h01.trans (by decide : forbiddenSubgraph1.Adj 1 3).reachable
  fin_cases v
  · exact Reachable.refl 0
  · exact h01
  · exact h02
  · exact h03
  · exact h02.trans (by decide : forbiddenSubgraph1.Adj 2 4).reachable
  · exact h02.trans (by decide : forbiddenSubgraph1.Adj 2 5).reachable
  · exact h03.trans (by decide : forbiddenSubgraph1.Adj 3 6).reachable
  · exact h03.trans (by decide : forbiddenSubgraph1.Adj 3 7).reachable

/-- The second forbidden subgraph `forbiddenSubgraph2` is connected. -/
theorem connected_forbiddenSubgraph2 : forbiddenSubgraph2.Connected := by
  refine connected_of_reachable_zero fun v ↦ ?_
  have h01 : forbiddenSubgraph2.Reachable 0 1 :=
    (by decide : forbiddenSubgraph2.Adj 0 1).reachable
  have h02 : forbiddenSubgraph2.Reachable 0 2 :=
    h01.trans (by decide : forbiddenSubgraph2.Adj 1 2).reachable
  have h03 : forbiddenSubgraph2.Reachable 0 3 :=
    h01.trans (by decide : forbiddenSubgraph2.Adj 1 3).reachable
  fin_cases v
  · exact Reachable.refl 0
  · exact h01
  · exact h02
  · exact h03
  · exact h02.trans (by decide : forbiddenSubgraph2.Adj 2 4).reachable
  · exact h02.trans (by decide : forbiddenSubgraph2.Adj 2 5).reachable
  · exact h03.trans (by decide : forbiddenSubgraph2.Adj 3 6).reachable

/-- The third forbidden subgraph `forbiddenSubgraph3` is connected. -/
theorem connected_forbiddenSubgraph3 : forbiddenSubgraph3.Connected := by
  refine connected_of_reachable_zero fun v ↦ ?_
  have h01 : forbiddenSubgraph3.Reachable 0 1 :=
    (by decide : forbiddenSubgraph3.Adj 0 1).reachable
  have h02 : forbiddenSubgraph3.Reachable 0 2 :=
    h01.trans (by decide : forbiddenSubgraph3.Adj 1 2).reachable
  have h03 : forbiddenSubgraph3.Reachable 0 3 :=
    h01.trans (by decide : forbiddenSubgraph3.Adj 1 3).reachable
  fin_cases v
  · exact Reachable.refl 0
  · exact h01
  · exact h02
  · exact h03
  · exact h02.trans (by decide : forbiddenSubgraph3.Adj 2 4).reachable
  · exact h02.trans (by decide : forbiddenSubgraph3.Adj 2 5).reachable

private lemma four_le_sabotageRunnerVal_of_branch {n : ℕ}
    {rem : Finset (Sym2 (Fin (n + 2)))} {b c₁ c₂ : Fin (n + 2)}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hc₁0 : c₁ ≠ 0) (hc₁1 : c₁ ≠ 1) (hc₁b : c₁ ≠ b)
    (hc₂0 : c₂ ≠ 0) (hc₂1 : c₂ ≠ 1) (hc₂b : c₂ ≠ b) (hc₁₂ : c₁ ≠ c₂)
    (h1b : s(1, b) ∈ rem) (hbc₁ : s(b, c₁) ∈ rem) (hbc₂ : s(b, c₂) ∈ rem) :
    4 ≤ sabotageRunnerVal (1 : Fin (n + 2)) {0, 1} rem := by
  refine le_trans ?_ (le_sabotageRunnerVal_of_mem hb1 h1b)
  set rem₂ := rem.erase s(1, b)
  have hne_1b : ∀ {c : Fin (n + 2)}, c ≠ 1 → s(b, c) ≠ s(1, b) := by
    intro c hc1 heq
    rcases Sym2.eq_iff.mp heq with ⟨hb1', _⟩ | ⟨_, hc1'⟩
    · exact hb1 hb1'
    · exact hc1 hc1'
  have hm₁ : s(b, c₁) ∈ rem₂ := Finset.mem_erase.mpr ⟨hne_1b hc₁1, hbc₁⟩
  have hm₂ : s(b, c₂) ∈ rem₂ := Finset.mem_erase.mpr ⟨hne_1b hc₂1, hbc₂⟩
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
  have hstep4 : ∀ {c : Fin (n + 2)}, c ≠ 0 → c ≠ 1 → c ≠ b → ∀ {e₂ : Sym2 (Fin (n + 2))},
      s(b, c) ∈ rem₂.erase e₂ →
      4 ≤ sabotageRunnerVal b (insert b ({0, 1} : Finset (Fin (n + 2)))) (rem₂.erase e₂) := by
    intro c hc0 hc1 hcb e₂ hm
    have hc_not : c ∉ insert b ({0, 1} : Finset (Fin (n + 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hcb, hc0, hc1⟩
    have hb_not : b ∉ ({0, 1} : Finset (Fin (n + 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hb0, hb1⟩
    have hcard4 : (insert c (insert b ({0, 1} : Finset (Fin (n + 2))))).card = 4 := by
      rw [Finset.card_insert_of_notMem hc_not, Finset.card_insert_of_notMem hb_not,
        Finset.card_pair h01]
    exact (hcard4 ▸ card_le_sabotageBlockerVal c _ _).trans (le_sabotageRunnerVal_of_mem hcb hm)
  rw [le_sabotageBlockerVal_iff ⟨s(b, c₁), hm₁⟩]
  intro e₂ _
  by_cases he₂ : e₂ = s(b, c₁)
  · refine hstep4 hc₂0 hc₂1 hc₂b (Finset.mem_erase.mpr ⟨?_, hm₂⟩)
    rw [he₂]; intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h21⟩ | ⟨_, hcb'⟩
    · exact hc₁₂ h21.symm
    · exact hc₂b hcb'
  · exact hstep4 hc₁0 hc₁1 hc₁b (Finset.mem_erase.mpr ⟨Ne.symm he₂, hm₁⟩)

private lemma four_le_sabotageNumber_of_two_branches {n : ℕ}
    {G : SimpleGraph (Fin (n + 2))} [DecidableRel G.Adj] (h01 : G.Adj 0 1)
    (b₂ c₂₁ c₂₂ b₃ c₃₁ c₃₂ : Fin (n + 2))
    (hb₂0 : b₂ ≠ 0) (hb₂1 : b₂ ≠ 1)
    (hc₂₁0 : c₂₁ ≠ 0) (hc₂₁1 : c₂₁ ≠ 1) (hc₂₁b : c₂₁ ≠ b₂)
    (hc₂₂0 : c₂₂ ≠ 0) (hc₂₂1 : c₂₂ ≠ 1) (hc₂₂b : c₂₂ ≠ b₂) (hc₂₁₂ : c₂₁ ≠ c₂₂)
    (hb₃0 : b₃ ≠ 0) (hb₃1 : b₃ ≠ 1)
    (hc₃₁0 : c₃₁ ≠ 0) (hc₃₁1 : c₃₁ ≠ 1) (hc₃₁b : c₃₁ ≠ b₃)
    (hc₃₂0 : c₃₂ ≠ 0) (hc₃₂1 : c₃₂ ≠ 1) (hc₃₂b : c₃₂ ≠ b₃) (hc₃₁₂ : c₃₁ ≠ c₃₂)
    (h1b₂ : s(1, b₂) ∈ G.edgeFinset.erase s(0, 1))
    (hb₂c₁ : s(b₂, c₂₁) ∈ G.edgeFinset.erase s(0, 1))
    (hb₂c₂ : s(b₂, c₂₂) ∈ G.edgeFinset.erase s(0, 1))
    (h1b₃ : s(1, b₃) ∈ G.edgeFinset.erase s(0, 1))
    (hb₃c₁ : s(b₃, c₃₁) ∈ G.edgeFinset.erase s(0, 1))
    (hb₃c₂ : s(b₃, c₃₂) ∈ G.edgeFinset.erase s(0, 1))
    (hdisj : Disjoint ({s(1, b₂), s(b₂, c₂₁), s(b₂, c₂₂)} : Finset (Sym2 (Fin (n + 2))))
      {s(1, b₃), s(b₃, c₃₁), s(b₃, c₃₂)}) :
    4 ≤ sabotageNumber G := by
  refine le_trans ?_ (le_sabotageNumber_of_adj h01)
  rw [le_sabotageBlockerVal_iff ⟨s(1, b₂), h1b₂⟩]
  intro e _
  by_cases hb₂ : e ∈ ({s(1, b₂), s(b₂, c₂₁), s(b₂, c₂₂)} : Finset (Sym2 (Fin (n + 2))))
  · have hnot₃ : e ∉ ({s(1, b₃), s(b₃, c₃₁), s(b₃, c₃₂)} : Finset (Sym2 (Fin (n + 2)))) :=
      Finset.disjoint_left.mp hdisj hb₂
    refine four_le_sabotageRunnerVal_of_branch hb₃0 hb₃1 hc₃₁0 hc₃₁1 hc₃₁b
      hc₃₂0 hc₃₂1 hc₃₂b hc₃₁₂ ?_ ?_ ?_
    · exact Finset.mem_erase.mpr ⟨fun h ↦ hnot₃ (by simp [h]), h1b₃⟩
    · exact Finset.mem_erase.mpr ⟨fun h ↦ hnot₃ (by simp [h]), hb₃c₁⟩
    · exact Finset.mem_erase.mpr ⟨fun h ↦ hnot₃ (by simp [h]), hb₃c₂⟩
  · refine four_le_sabotageRunnerVal_of_branch hb₂0 hb₂1 hc₂₁0 hc₂₁1 hc₂₁b
      hc₂₂0 hc₂₂1 hc₂₂b hc₂₁₂ ?_ ?_ ?_
    · exact Finset.mem_erase.mpr ⟨fun h ↦ hb₂ (by simp [h]), h1b₂⟩
    · exact Finset.mem_erase.mpr ⟨fun h ↦ hb₂ (by simp [h]), hb₂c₁⟩
    · exact Finset.mem_erase.mpr ⟨fun h ↦ hb₂ (by simp [h]), hb₂c₂⟩

/-- Runner forces at least `4` visited vertices on `forbiddenSubgraph1`. -/
theorem four_le_sabotageNumber_forbiddenSubgraph1 :
    4 ≤ sabotageNumber forbiddenSubgraph1 :=
  four_le_sabotageNumber_of_two_branches (by decide) 2 4 5 3 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Runner forces at least `4` visited vertices on `forbiddenSubgraph2`. -/
theorem four_le_sabotageNumber_forbiddenSubgraph2 :
    4 ≤ sabotageNumber forbiddenSubgraph2 :=
  four_le_sabotageNumber_of_two_branches (by decide) 2 4 5 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Runner forces at least `4` visited vertices on `forbiddenSubgraph3`. -/
theorem four_le_sabotageNumber_forbiddenSubgraph3 :
    4 ≤ sabotageNumber forbiddenSubgraph3 :=
  four_le_sabotageNumber_of_two_branches (by decide) 2 4 5 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma sabotageVal_le_card_union_of_closed {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ n : ℕ, ∀ (v : V) (vis C : Finset V) (rem : Finset (Sym2 V)),
      rem.card ≤ n → v ∈ C → (∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ rem) →
      sabotageRunnerVal v vis rem ≤ (vis ∪ C).card ∧
        sabotageBlockerVal v vis rem ≤ (vis ∪ C).card
  | 0, v, vis, C, rem, hcard, _, _ => by
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]
      simp [Finset.card_le_card Finset.subset_union_left]
  | n + 1, v, vis, C, rem, hcard, hvC, hclosed => by
      have hrunner : sabotageRunnerVal v vis rem ≤ (vis ∪ C).card := by
        rw [sabotageRunnerVal_le_iff]
        refine ⟨Finset.card_le_card Finset.subset_union_left, fun w _ hmem ↦ ?_⟩
        have hwC : w ∈ C := by by_contra hwC; exact hclosed v hvC w hwC hmem
        have hins : insert w vis ∪ C = vis ∪ C := by
          rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right vis hwC)]
        have hlt : (rem.erase s(v, w)).card ≤ n := by
          have := Finset.card_erase_lt_of_mem hmem; omega
        rw [← hins]
        exact (sabotageVal_le_card_union_of_closed n w (insert w vis) C (rem.erase s(v, w))
          hlt hwC fun x hx y hy hm ↦ hclosed x hx y hy (Finset.mem_of_mem_erase hm)).2
      refine ⟨hrunner, ?_⟩
      rcases rem.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · simpa using Finset.card_le_card Finset.subset_union_left
      · have hlt : (rem.erase e).card ≤ n := by have := Finset.card_erase_lt_of_mem he; omega
        exact (sabotageBlockerVal_le_of_mem he).trans
          (sabotageVal_le_card_union_of_closed n v vis C (rem.erase e) hlt hvC
            fun x hx y hy hm ↦ hclosed x hx y hy (Finset.mem_of_mem_erase hm)).1

private lemma sabotageBlockerVal_le_four_of_delete {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} {rem₀ : Finset (Sym2 V)} (e : Sym2 V) (C : Finset V) (he : e ∈ rem₀)
    (hvC : v ∈ C) (hcard : ({u, v} ∪ C).card ≤ 4)
    (hclosed : ∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ rem₀.erase e) :
    sabotageBlockerVal v {u, v} rem₀ ≤ 4 :=
  (sabotageBlockerVal_le_of_mem he).trans
    ((sabotageVal_le_card_union_of_closed _ v {u, v} C (rem₀.erase e) le_rfl hvC hclosed).1.trans
      hcard)

private lemma sabotageBlockerVal_le_four_of_step_delete {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} {rem₀ : Finset (Sym2 V)} (e₁ : Sym2 V) (w₀ : V) (e₂ : Sym2 V) (C : Finset V)
    (he₁ : e₁ ∈ rem₀)
    (honly : ∀ w, w ≠ v → s(v, w) ∈ rem₀.erase e₁ → w = w₀)
    (he₂ : e₂ ∈ (rem₀.erase e₁).erase s(v, w₀))
    (hw₀C : w₀ ∈ C) (hcard : ({u, v} ∪ C).card ≤ 4)
    (hclosed : ∀ z ∈ C, ∀ y ∉ C, s(z, y) ∉ ((rem₀.erase e₁).erase s(v, w₀)).erase e₂) :
    sabotageBlockerVal v {u, v} rem₀ ≤ 4 := by
  refine (sabotageBlockerVal_le_of_mem he₁).trans (sabotageRunnerVal_le_iff.mpr ⟨?_, ?_⟩)
  · exact (Finset.card_le_card Finset.subset_union_left).trans hcard
  · intro w hw hmem
    obtain rfl := honly w hw hmem
    have hins : insert w {u, v} ∪ C = {u, v} ∪ C := by
      rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right {u, v} hw₀C)]
    exact (sabotageBlockerVal_le_of_mem he₂).trans
      ((sabotageVal_le_card_union_of_closed _ w (insert w {u, v}) C
        (((rem₀.erase e₁).erase s(v, w)).erase e₂) le_rfl hw₀C hclosed).1.trans
        (hins ▸ hcard))

private lemma sabotageBlockerVal_le_four_of_two_step_delete {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} {rem₀ : Finset (Sym2 V)} (e₁ : Sym2 V) (w₁ : V) (e₂ : Sym2 V) (w₂ : V)
    (e₃ : Sym2 V) (C : Finset V)
    (he₁ : e₁ ∈ rem₀)
    (honly₁ : ∀ w, w ≠ v → s(v, w) ∈ rem₀.erase e₁ → w = w₁)
    (he₂ : e₂ ∈ (rem₀.erase e₁).erase s(v, w₁))
    (honly₂ : ∀ w, w ≠ w₁ → s(w₁, w) ∈ ((rem₀.erase e₁).erase s(v, w₁)).erase e₂ → w = w₂)
    (he₃ : e₃ ∈ (((rem₀.erase e₁).erase s(v, w₁)).erase e₂).erase s(w₁, w₂))
    (hw₂C : w₂ ∈ C) (hcard : (insert w₁ ({u, v} ∪ C)).card ≤ 4)
    (hclosed : ∀ z ∈ C, ∀ y ∉ C,
      s(z, y) ∉ ((((rem₀.erase e₁).erase s(v, w₁)).erase e₂).erase s(w₁, w₂)).erase e₃) :
    sabotageBlockerVal v {u, v} rem₀ ≤ 4 := by
  refine (sabotageBlockerVal_le_of_mem he₁).trans (sabotageRunnerVal_le_iff.mpr ⟨?_, ?_⟩)
  · exact (Finset.card_le_card (Finset.subset_union_left.trans (Finset.subset_insert _ _))).trans
      hcard
  · intro w hw hmem
    obtain rfl := honly₁ w hw hmem
    refine (sabotageBlockerVal_le_of_mem he₂).trans (sabotageRunnerVal_le_iff.mpr ⟨?_, ?_⟩)
    · have hsub : insert w {u, v} ⊆ insert w ({u, v} ∪ C) :=
        Finset.insert_subset_insert w Finset.subset_union_left
      exact (Finset.card_le_card hsub).trans hcard
    · intro x hx hmem₂
      obtain rfl := honly₂ x hx hmem₂
      have hins : insert x (insert w {u, v}) ∪ C = insert w ({u, v} ∪ C) := by
        rw [Finset.insert_union, Finset.insert_union,
          Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right {u, v} hw₂C))]
      exact (sabotageBlockerVal_le_of_mem he₃).trans
        ((sabotageVal_le_card_union_of_closed _ x (insert x (insert w {u, v})) C
          (((((rem₀.erase e₁).erase s(v, w)).erase e₂).erase s(w, x)).erase e₃)
          le_rfl hw₂C hclosed).1.trans (hins ▸ hcard))

private lemma blocker_le_four_del {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} {rem₀ : Finset (Sym2 V)} (e : Sym2 V) (C : Finset V)
    (he : e ∈ rem₀ := by decide) (hvC : v ∈ C := by decide)
    (hcard : ({u, v} ∪ C).card ≤ 4 := by decide)
    (hclosed : ∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ rem₀.erase e := by decide) :
    sabotageBlockerVal v {u, v} rem₀ ≤ 4 :=
  sabotageBlockerVal_le_four_of_delete e C he hvC hcard hclosed

private lemma blocker_le_four_step {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} {rem₀ : Finset (Sym2 V)} (e₁ : Sym2 V) (w₀ : V) (e₂ : Sym2 V) (C : Finset V)
    (he₁ : e₁ ∈ rem₀ := by decide)
    (honly : ∀ w, w ≠ v → s(v, w) ∈ rem₀.erase e₁ → w = w₀ := by decide)
    (he₂ : e₂ ∈ (rem₀.erase e₁).erase s(v, w₀) := by decide)
    (hw₀C : w₀ ∈ C := by decide) (hcard : ({u, v} ∪ C).card ≤ 4 := by decide)
    (hclosed : ∀ z ∈ C, ∀ y ∉ C, s(z, y) ∉ ((rem₀.erase e₁).erase s(v, w₀)).erase e₂ := by
      decide) :
    sabotageBlockerVal v {u, v} rem₀ ≤ 4 :=
  sabotageBlockerVal_le_four_of_step_delete e₁ w₀ e₂ C he₁ honly he₂ hw₀C hcard hclosed

private lemma blocker_le_four_two_step {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} {rem₀ : Finset (Sym2 V)} (e₁ : Sym2 V) (w₁ : V) (e₂ : Sym2 V) (w₂ : V)
    (e₃ : Sym2 V) (C : Finset V)
    (he₁ : e₁ ∈ rem₀ := by decide)
    (honly₁ : ∀ w, w ≠ v → s(v, w) ∈ rem₀.erase e₁ → w = w₁ := by decide)
    (he₂ : e₂ ∈ (rem₀.erase e₁).erase s(v, w₁) := by decide)
    (honly₂ : ∀ w, w ≠ w₁ → s(w₁, w) ∈ ((rem₀.erase e₁).erase s(v, w₁)).erase e₂ → w = w₂ := by
      decide)
    (he₃ : e₃ ∈ (((rem₀.erase e₁).erase s(v, w₁)).erase e₂).erase s(w₁, w₂) := by decide)
    (hw₂C : w₂ ∈ C := by decide) (hcard : (insert w₁ ({u, v} ∪ C)).card ≤ 4 := by decide)
    (hclosed : ∀ z ∈ C, ∀ y ∉ C,
      s(z, y) ∉ ((((rem₀.erase e₁).erase s(v, w₁)).erase e₂).erase s(w₁, w₂)).erase e₃ := by
      decide) :
    sabotageBlockerVal v {u, v} rem₀ ≤ 4 :=
  sabotageBlockerVal_le_four_of_two_step_delete e₁ w₁ e₂ w₂ e₃ C
    he₁ honly₁ he₂ honly₂ he₃ hw₂C hcard hclosed

/-- The first forbidden subgraph `forbiddenSubgraph1` has sabotage number `4`. -/
theorem sabotageNumber_forbiddenSubgraph1 : sabotageNumber forbiddenSubgraph1 = 4 := by
  apply le_antisymm _ four_le_sabotageNumber_forbiddenSubgraph1
  rw [sabotageNumber_le_iff_of_edgeSet_nonempty
    ⟨s(0, 1), forbiddenSubgraph1.mem_edgeSet.mpr (by decide)⟩]
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp only [forbiddenSubgraph1_adj] at huv <;> try contradiction
  · exact blocker_le_four_step s(1, 2) 3 s(3, 6) {1, 3, 7}
  · exact blocker_le_four_del s(1, 2) {0}
  · exact blocker_le_four_step s(2, 4) 5 s(0, 1) {2, 5}
  · exact blocker_le_four_step s(3, 6) 7 s(0, 1) {3, 7}
  · exact blocker_le_four_del s(1, 3) {0, 1}
  · exact blocker_le_four_del s(0, 1) {4}
  · exact blocker_le_four_del s(0, 1) {5}
  · exact blocker_le_four_del s(1, 2) {0, 1}
  · exact blocker_le_four_del s(0, 1) {6}
  · exact blocker_le_four_del s(0, 1) {7}
  · exact blocker_le_four_step s(1, 2) 5 s(0, 1) {2, 5}
  · exact blocker_le_four_step s(1, 2) 4 s(0, 1) {2, 4}
  · exact blocker_le_four_step s(1, 3) 7 s(0, 1) {3, 7}
  · exact blocker_le_four_step s(1, 3) 6 s(0, 1) {3, 6}

/-- The second forbidden subgraph `forbiddenSubgraph2` has sabotage number `4`. -/
theorem sabotageNumber_forbiddenSubgraph2 : sabotageNumber forbiddenSubgraph2 = 4 := by
  apply le_antisymm _ four_le_sabotageNumber_forbiddenSubgraph2
  rw [sabotageNumber_le_iff_of_edgeSet_nonempty
    ⟨s(0, 1), forbiddenSubgraph2.mem_edgeSet.mpr (by decide)⟩]
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp only [forbiddenSubgraph2_adj] at huv <;> try contradiction
  · exact blocker_le_four_step s(1, 2) 3 s(3, 5) {1, 3, 6}
  · exact blocker_le_four_del s(1, 2) {0}
  · exact blocker_le_four_step s(2, 5) 4 s(0, 1) {2, 4}
  · exact blocker_le_four_step s(3, 5) 6 s(0, 1) {3, 6}
  · exact blocker_le_four_del s(1, 3) {0, 1}
  · exact blocker_le_four_del s(0, 1) {4}
  · exact blocker_le_four_del s(3, 5) {5}
  · exact blocker_le_four_del s(1, 2) {0, 1}
  · exact blocker_le_four_del s(2, 5) {5}
  · exact blocker_le_four_del s(0, 1) {6}
  · exact blocker_le_four_step s(1, 2) 5 s(3, 5) {2, 5}
  · exact blocker_le_four_step s(1, 2) 4 s(0, 1) {2, 4}
  · exact blocker_le_four_step s(1, 3) 6 s(0, 1) {3, 6}
  · exact blocker_le_four_step s(1, 3) 5 s(2, 5) {3, 5}

/-- The third forbidden subgraph `forbiddenSubgraph3` has sabotage number `4`. -/
theorem sabotageNumber_forbiddenSubgraph3 : sabotageNumber forbiddenSubgraph3 = 4 := by
  apply le_antisymm _ four_le_sabotageNumber_forbiddenSubgraph3
  rw [sabotageNumber_le_iff_of_edgeSet_nonempty
    ⟨s(0, 1), forbiddenSubgraph3.mem_edgeSet.mpr (by decide)⟩]
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp only [forbiddenSubgraph3_adj] at huv <;> try contradiction
  · exact blocker_le_four_two_step s(1, 2) 3 s(3, 4) 5 s(2, 5) {5}
  · exact blocker_le_four_del s(1, 2) {0}
  · exact blocker_le_four_step s(2, 4) 5 s(3, 5) {2, 5}
  · exact blocker_le_four_step s(3, 4) 5 s(2, 5) {3, 5}
  · exact blocker_le_four_del s(1, 3) {0, 1}
  · exact blocker_le_four_del s(3, 4) {4}
  · exact blocker_le_four_del s(3, 5) {5}
  · exact blocker_le_four_del s(1, 2) {0, 1}
  · exact blocker_le_four_del s(2, 4) {4}
  · exact blocker_le_four_del s(2, 5) {5}
  · exact blocker_le_four_step s(1, 2) 5 s(3, 5) {2, 5}
  · exact blocker_le_four_step s(1, 3) 5 s(2, 5) {3, 5}
  · exact blocker_le_four_step s(1, 2) 4 s(3, 4) {2, 4}
  · exact blocker_le_four_step s(1, 3) 4 s(2, 4) {3, 4}

end ForbiddenSubgraphs

/-! ### Triangle-Free Sabotage Number Three Characterization -/

section TriangleFreeCharacterization

private lemma not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (htri : G.CliqueFree 3) {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) :
    ¬ G.Adj x z := by
  classical
  intro hxz
  have hcl : G.IsClique ({x, y, z} : Finset V) := by
    rw [Finset.coe_insert, Finset.coe_pair, SimpleGraph.isClique_iff, Set.Pairwise]
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab
    · exact absurd rfl hab
    · exact hxy
    · exact hxz
    · exact hxy.symm
    · exact absurd rfl hab
    · exact hyz
    · exact hxz.symm
    · exact hyz.symm
    · exact absurd rfl hab
  have hcard : ({x, y, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz.ne]
    simp [hxy.ne, hxz.ne]
  exact htri {x, y, z} ⟨hcl, hcard⟩

private lemma notMem_insert_of_ne {V : Type*} [DecidableEq V] {x y : V} {S : Finset V}
    (hxy : x ≠ y) (hxS : x ∉ S) : x ∉ insert y S :=
  Finset.mem_insert.not.mpr (not_or.mpr ⟨hxy, hxS⟩)

private lemma three_le_degree_of_four_le_sabotageBlockerVal_start {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v)
    (hval : 4 ≤ sabotageBlockerVal v {u, v} (G.edgeFinset.erase s(u, v))) :
    3 ≤ G.degree v := by
  by_contra hlt
  have hdeg : G.degree v ≤ 2 := by omega
  set rem₀ := G.edgeFinset.erase s(u, v)
  have hrem_v : ((G.neighborFinset v).erase u).card ≤ 1 := by
    have her := Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr huv.symm)
    rw [← card_neighborFinset_eq_degree] at hdeg; omega
  have hle2 : sabotageBlockerVal v {u, v} rem₀ ≤ 2 := by
    rcases rem₀.eq_empty_or_nonempty with hempty₀ | ⟨e₀, he₀⟩
    · rw [hempty₀, sabotageBlockerVal_empty, Finset.card_pair huv.ne]
    · rw [sabotageBlockerVal_le_iff ⟨e₀, he₀⟩]
      by_cases hother : ∃ w, w ≠ v ∧ s(v, w) ∈ rem₀
      · obtain ⟨w, _, hw_mem⟩ := hother
        refine ⟨s(v, w), hw_mem, ?_⟩
        rw [sabotageRunnerVal_eq_card_of_forall, Finset.card_pair huv.ne]
        intro z _ hz_mem
        obtain ⟨hz_ne_vw, hz_rem₀⟩ := Finset.mem_erase.mp hz_mem
        have her_mem : ∀ x : V, s(v, x) ∈ rem₀ → x ∈ (G.neighborFinset v).erase u :=
          fun x hx ↦ Finset.mem_erase.mpr
            ⟨fun hxu ↦ (Finset.mem_erase.mp hx).1 (hxu ▸ Sym2.eq_swap),
              (mem_neighborFinset G v x).mpr
                (G.mem_edgeSet.mp (mem_edgeFinset.mp (Finset.mem_of_mem_erase hx)))⟩
        exact hz_ne_vw (congrArg (fun x ↦ s(v, x))
          (Finset.card_le_one_iff.mp hrem_v (her_mem z hz_rem₀) (her_mem w hw_mem)))
      · push Not at hother; refine ⟨e₀, he₀, ?_⟩
        rw [sabotageRunnerVal_eq_card_of_forall, Finset.card_pair huv.ne]
        exact fun z hzv hz_mem ↦ hother z hzv (Finset.mem_of_mem_erase hz_mem)
  omega

private lemma exists_adj_three_le_degree_of_four_le_sabotageBlockerVal {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj]
    {u v z : V} (huv : G.Adj u v) (hvz : G.Adj v z) (hzu : z ≠ u)
    (hval : 4 ≤ sabotageBlockerVal v {u, v} (G.edgeFinset.erase s(u, v))) :
    ∃ x : V, G.Adj v x ∧ x ≠ u ∧ x ≠ z ∧ 3 ≤ G.degree x := by
  set rem₀ := G.edgeFinset.erase s(u, v)
  have hvz_mem : s(v, z) ∈ rem₀ :=
    Finset.mem_erase.mpr ⟨fun heq ↦ (Sym2.eq_iff.mp heq).elim
      (fun h ↦ huv.ne h.1.symm) (fun h ↦ hzu h.2), mem_edgeFinset.mpr (G.mem_edgeSet.mpr hvz)⟩
  have hrun : 4 ≤ sabotageRunnerVal v {u, v} (rem₀.erase s(v, z)) :=
    (le_sabotageBlockerVal_iff ⟨s(v, z), hvz_mem⟩).mp hval s(v, z) hvz_mem
  rcases le_sabotageRunnerVal_iff.mp hrun with hcard2 | ⟨x, hxv, hx_mem, hblk_x⟩
  · rw [Finset.card_pair huv.ne] at hcard2; omega
  · obtain ⟨hxz_edge, hx_rem₀⟩ := Finset.mem_erase.mp hx_mem
    obtain ⟨hxu_edge, hx_edge⟩ := Finset.mem_erase.mp hx_rem₀
    have hxz : x ≠ z := fun h ↦ hxz_edge (by rw [h])
    have hxu : x ≠ u := fun h ↦ hxu_edge (by rw [h, Sym2.eq_swap])
    have hvx : G.Adj v x := G.mem_edgeSet.mp (mem_edgeFinset.mp hx_edge)
    refine ⟨x, hvx, hxu, hxz, ?_⟩
    by_contra hlt
    have hdeg : G.degree x ≤ 2 := by omega
    set rem₂ := (rem₀.erase s(v, z)).erase s(v, x)
    have hx_not_uv : x ∉ ({u, v} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hxu, hxv⟩
    have hcard3 : (insert x ({u, v} : Finset V)).card = 3 := by
      rw [Finset.card_insert_of_notMem hx_not_uv, Finset.card_pair huv.ne]
    have hrem_x : ((G.neighborFinset x).erase v).card ≤ 1 := by
      have her := Finset.card_erase_of_mem ((mem_neighborFinset G x v).mpr hvx.symm)
      rw [← card_neighborFinset_eq_degree] at hdeg; omega
    have hle3 : sabotageBlockerVal x (insert x {u, v}) rem₂ ≤ 3 := by
      rcases rem₂.eq_empty_or_nonempty with hempty₂ | ⟨e₀, he₀⟩
      · rw [hempty₂, sabotageBlockerVal_empty, hcard3]
      · rw [sabotageBlockerVal_le_iff ⟨e₀, he₀⟩]
        by_cases hother : ∃ y, y ≠ x ∧ s(x, y) ∈ rem₂
        · obtain ⟨y, _, hy_mem⟩ := hother
          refine ⟨s(x, y), hy_mem, ?_⟩
          rw [sabotageRunnerVal_eq_card_of_forall, hcard3]
          intro w _ hw_mem
          obtain ⟨hw_ne_xy, hw_rem₂⟩ := Finset.mem_erase.mp hw_mem
          have her_mem : ∀ q : V, s(x, q) ∈ rem₂ → q ∈ (G.neighborFinset x).erase v := by
            intro q hq
            obtain ⟨hq_vx, hq_rem₁⟩ := Finset.mem_erase.mp hq
            have hqv : q ≠ v := fun h ↦ hq_vx (by rw [h, Sym2.eq_swap])
            have hq_edge := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_rem₁)
            exact Finset.mem_erase.mpr
              ⟨hqv, (mem_neighborFinset G x q).mpr (G.mem_edgeSet.mp (mem_edgeFinset.mp hq_edge))⟩
          exact hw_ne_xy (congrArg (fun q ↦ s(x, q))
            (Finset.card_le_one_iff.mp hrem_x (her_mem w hw_rem₂) (her_mem y hy_mem)))
        · push Not at hother; refine ⟨e₀, he₀, ?_⟩
          rw [sabotageRunnerVal_eq_card_of_forall, hcard3]
          exact fun w hwx hw_mem ↦ hother w hwx (Finset.mem_of_mem_erase hw_mem)
    omega

private lemma injective_of_card_le_image {n : ℕ} {V : Type*} [DecidableEq V]
    (f : Fin n → V) {S : Finset V} (hcard : S.card = n) (hsub : S ⊆ Finset.univ.image f) :
    Function.Injective f := by
  have hle1 : S.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
  have heq : (Finset.univ.image f).card = (Finset.univ : Finset (Fin n)).card := by
    have hle2 : (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hle2 ⊢; omega
  intro i j hij
  exact Finset.card_image_iff.mp heq (Finset.mem_univ i) (Finset.mem_univ j) hij

private lemma isContained_forbiddenSubgraph1_of_distinct {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v v₁ v₂ a₁ a₂ b₁ b₂ : V}
    (huv : G.Adj u v) (hvv₁ : G.Adj v v₁) (hvv₂ : G.Adj v v₂)
    (hv₁a₁ : G.Adj v₁ a₁) (hv₁a₂ : G.Adj v₁ a₂) (hv₂b₁ : G.Adj v₂ b₁) (hv₂b₂ : G.Adj v₂ b₂)
    (hcard8 : ({u, v, v₁, v₂, a₁, a₂, b₁, b₂} : Finset V).card = 8) :
    forbiddenSubgraph1 ⊑ G := by
  let f : Fin 8 → V := ![u, v, v₁, v₂, a₁, a₂, b₁, b₂]
  have hsub : ({u, v, v₁, v₂, a₁, a₂, b₁, b₂} : Finset V) ⊆ Finset.univ.image f := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨6, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨7, Finset.mem_univ _, rfl⟩
  refine ⟨⟨⟨f, ?_⟩, injective_of_card_le_image f hcard8 hsub⟩⟩
  intro i j hij
  rw [forbiddenSubgraph1_adj] at hij
  simp only [Finset.mem_insert, Finset.mem_singleton] at hij
  rcases hij with h | h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact huv
  · exact huv.symm
  · exact hvv₁
  · exact hvv₁.symm
  · exact hvv₂
  · exact hvv₂.symm
  · exact hv₁a₁
  · exact hv₁a₁.symm
  · exact hv₁a₂
  · exact hv₁a₂.symm
  · exact hv₂b₁
  · exact hv₂b₁.symm
  · exact hv₂b₂
  · exact hv₂b₂.symm

private lemma isContained_forbiddenSubgraph2_of_distinct {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v v₁ v₂ x₁ x₂ y₂ : V}
    (huv : G.Adj u v) (hvv₁ : G.Adj v v₁) (hvv₂ : G.Adj v v₂)
    (hv₁x₁ : G.Adj v₁ x₁) (hv₁x₂ : G.Adj v₁ x₂) (hv₂x₂ : G.Adj v₂ x₂) (hv₂y₂ : G.Adj v₂ y₂)
    (hcard7 : ({u, v, v₁, v₂, x₁, x₂, y₂} : Finset V).card = 7) :
    forbiddenSubgraph2 ⊑ G := by
  let f : Fin 7 → V := ![u, v, v₁, v₂, x₁, x₂, y₂]
  have hsub : ({u, v, v₁, v₂, x₁, x₂, y₂} : Finset V) ⊆ Finset.univ.image f := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨6, Finset.mem_univ _, rfl⟩
  refine ⟨⟨⟨f, ?_⟩, injective_of_card_le_image f hcard7 hsub⟩⟩
  intro i j hij
  rw [forbiddenSubgraph2_adj] at hij
  simp only [Finset.mem_insert, Finset.mem_singleton] at hij
  rcases hij with h | h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact huv
  · exact huv.symm
  · exact hvv₁
  · exact hvv₁.symm
  · exact hvv₂
  · exact hvv₂.symm
  · exact hv₁x₁
  · exact hv₁x₁.symm
  · exact hv₁x₂
  · exact hv₁x₂.symm
  · exact hv₂x₂
  · exact hv₂x₂.symm
  · exact hv₂y₂
  · exact hv₂y₂.symm

private lemma isContained_forbiddenSubgraph3_of_distinct {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v v₁ v₂ a₁ a₂ : V}
    (huv : G.Adj u v) (hvv₁ : G.Adj v v₁) (hvv₂ : G.Adj v v₂)
    (hv₁a₁ : G.Adj v₁ a₁) (hv₁a₂ : G.Adj v₁ a₂) (hv₂a₁ : G.Adj v₂ a₁) (hv₂a₂ : G.Adj v₂ a₂)
    (hcard6 : ({u, v, v₁, v₂, a₁, a₂} : Finset V).card = 6) :
    forbiddenSubgraph3 ⊑ G := by
  let f : Fin 6 → V := ![u, v, v₁, v₂, a₁, a₂]
  have hsub : ({u, v, v₁, v₂, a₁, a₂} : Finset V) ⊆ Finset.univ.image f := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩
  refine ⟨⟨⟨f, ?_⟩, injective_of_card_le_image f hcard6 hsub⟩⟩
  intro i j hij
  rw [forbiddenSubgraph3_adj] at hij
  simp only [Finset.mem_insert, Finset.mem_singleton] at hij
  rcases hij with h | h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact huv
  · exact huv.symm
  · exact hvv₁
  · exact hvv₁.symm
  · exact hvv₂
  · exact hvv₂.symm
  · exact hv₁a₁
  · exact hv₁a₁.symm
  · exact hv₁a₂
  · exact hv₁a₂.symm
  · exact hv₂a₁
  · exact hv₂a₁.symm
  · exact hv₂a₂
  · exact hv₂a₂.symm

/-- **Characterization of connected triangle-free graphs with sabotage number three**: a
connected triangle-free finite graph `G` of order at
least four satisfies `sabotageNumber G = 3` if and only if `3 ≤ G.maxDegree` and `G` contains
none of the three forbidden graphs `forbiddenSubgraph1`, `forbiddenSubgraph2`,
`forbiddenSubgraph3`. -/
theorem sabotageNumber_eq_three_iff_of_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (htri : G.CliqueFree 3)
    (hcard : 4 ≤ Fintype.card V) :
    sabotageNumber G = 3 ↔
      3 ≤ G.maxDegree ∧
        ¬(forbiddenSubgraph1 ⊑ G) ∧
        ¬(forbiddenSubgraph2 ⊑ G) ∧
        ¬(forbiddenSubgraph3 ⊑ G) := by
  classical
  have hcard_pos : 0 < Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  have : G.Preconnected := hconn.preconnected
  constructor
  · intro hsab
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hlt
      have := sabotageNumber_le_two_of_maxDegree_le_two (G := G) (by omega)
      omega
    · intro hsub
      have := four_le_sabotageNumber_forbiddenSubgraph1.trans
        (sabotageNumber_le_of_isContained connected_forbiddenSubgraph1 hsub)
      omega
    · intro hsub
      have := four_le_sabotageNumber_forbiddenSubgraph2.trans
        (sabotageNumber_le_of_isContained connected_forbiddenSubgraph2 hsub)
      omega
    · intro hsub
      have := four_le_sabotageNumber_forbiddenSubgraph3.trans
        (sabotageNumber_le_of_isContained connected_forbiddenSubgraph3 hsub)
      omega
  · rintro ⟨hmax, hno1, hno2, hno3⟩
    obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    have h3_le : 3 ≤ sabotageNumber G :=
      three_le_sabotageNumber_of_three_le_degree (G := G) (v := w) (by omega)
    apply le_antisymm _ h3_le
    by_contra hgt
    have h4_le : 4 ≤ sabotageNumber G := by omega
    have hedge_ne : G.edgeSet.Nonempty := by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp
        (by rw [card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset w).card)
      exact ⟨s(w, z), G.mem_edgeSet.mpr ((mem_neighborFinset G w z).mp hz)⟩
    obtain ⟨u, v, huv, hval⟩ := exists_adj_sabotageBlockerVal_eq hedge_ne
    have hval4 : 4 ≤ sabotageBlockerVal v {u, v} (G.edgeFinset.erase s(u, v)) := hval ▸ h4_le
    have hdeg_v : 3 ≤ G.degree v := three_le_degree_of_four_le_sabotageBlockerVal_start huv hval4
    obtain ⟨w₁, w₂, _, hvw₂, _, _, hw₂u⟩ := exists_adj_adj_ne_of_three_le_degree hdeg_v u
    obtain ⟨v₁, hvv₁, hv₁u, _, hdeg_v₁⟩ :=
      exists_adj_three_le_degree_of_four_le_sabotageBlockerVal huv hvw₂ hw₂u hval4
    obtain ⟨v₂, hvv₂, hv₂u, hv₂v₁, hdeg_v₂⟩ :=
      exists_adj_three_le_degree_of_four_le_sabotageBlockerVal huv hvv₁ hv₁u hval4
    obtain ⟨a₁, a₂, hv₁a₁, hv₁a₂, ha₁₂, ha₁v, ha₂v⟩ :=
      exists_adj_adj_ne_of_three_le_degree hdeg_v₁ v
    obtain ⟨b₁, b₂, hv₂b₁, hv₂b₂, hb₁₂, hb₁v, hb₂v⟩ :=
      exists_adj_adj_ne_of_three_le_degree hdeg_v₂ v
    have ha_not_base : ∀ a, G.Adj v₁ a → a ≠ v → a ∉ ({u, v, v₁, v₂} : Finset V) := by
      intro a hv₁a hav hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact not_adj_of_cliqueFree_three htri huv hvv₁ hv₁a.symm
      · exact hav rfl
      · exact hv₁a.ne rfl
      · exact not_adj_of_cliqueFree_three htri hvv₁.symm hvv₂ hv₁a
    have hb_not_base : ∀ b, G.Adj v₂ b → b ≠ v → b ∉ ({u, v, v₁, v₂} : Finset V) := by
      intro b hv₂b hbv hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact not_adj_of_cliqueFree_three htri huv hvv₂ hv₂b.symm
      · exact hbv rfl
      · exact not_adj_of_cliqueFree_three htri hvv₂.symm hvv₁ hv₂b
      · exact hv₂b.ne rfl
    have hbase4 : ({u, v, v₁, v₂} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hv₂v₁.symm]
      · simp [hvv₁.ne, hvv₂.ne]
      · simp [huv.ne, hv₁u.symm, hv₂u.symm]
    have hcase_eq : ∀ x₁ x₂, G.Adj v₁ x₁ → G.Adj v₁ x₂ → G.Adj v₂ x₁ → G.Adj v₂ x₂ →
        x₁ ≠ x₂ → x₁ ≠ v → x₂ ≠ v → False := by
      intro x₁ x₂ hv₁x₁ hv₁x₂ hv₂x₁ hv₂x₂ hx₁₂ hx₁v hx₂v
      have hx₁_not := ha_not_base x₁ hv₁x₁ hx₁v
      have hx₂_not := ha_not_base x₂ hv₁x₂ hx₂v
      have hcard6 : ({u, v, v₁, v₂, x₁, x₂} : Finset V).card = 6 := by
        have hswap : ({u, v, v₁, v₂, x₁, x₂} : Finset V) =
            insert x₁ (insert x₂ {u, v, v₁, v₂}) := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp,
            by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp⟩
        rw [hswap,
          Finset.card_insert_of_notMem (notMem_insert_of_ne hx₁₂ hx₁_not),
          Finset.card_insert_of_notMem hx₂_not, hbase4]
      exact hno3 (isContained_forbiddenSubgraph3_of_distinct huv hvv₁ hvv₂
        hv₁x₁ hv₁x₂ hv₂x₁ hv₂x₂ hcard6)
    have hcase_one : ∀ x₁ x₂ y₂, G.Adj v₁ x₁ → G.Adj v₁ x₂ → G.Adj v₂ x₂ → G.Adj v₂ y₂ →
        x₁ ≠ x₂ → x₁ ≠ y₂ → x₂ ≠ y₂ → x₁ ≠ v → x₂ ≠ v → y₂ ≠ v → False := by
      intro x₁ x₂ y₂ hv₁x₁ hv₁x₂ hv₂x₂ hv₂y₂ hx₁₂ hx₁y₂ hx₂y₂ hx₁v hx₂v hy₂v
      have hx₁_not := ha_not_base x₁ hv₁x₁ hx₁v
      have hx₂_not := ha_not_base x₂ hv₁x₂ hx₂v
      have hy₂_not := hb_not_base y₂ hv₂y₂ hy₂v
      have hcard7 : ({u, v, v₁, v₂, x₁, x₂, y₂} : Finset V).card = 7 := by
        have hswap : ({u, v, v₁, v₂, x₁, x₂, y₂} : Finset V) =
            insert x₁ (insert x₂ (insert y₂ {u, v, v₁, v₂})) := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp,
            by rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp⟩
        rw [hswap,
          Finset.card_insert_of_notMem
            (notMem_insert_of_ne hx₁₂ (notMem_insert_of_ne hx₁y₂ hx₁_not)),
          Finset.card_insert_of_notMem (notMem_insert_of_ne hx₂y₂ hx₂_not),
          Finset.card_insert_of_notMem hy₂_not, hbase4]
      exact hno2 (isContained_forbiddenSubgraph2_of_distinct huv hvv₁ hvv₂
        hv₁x₁ hv₁x₂ hv₂x₂ hv₂y₂ hcard7)
    by_cases h11 : a₁ = b₁
    · by_cases h22 : a₂ = b₂
      · exact hcase_eq a₁ a₂ hv₁a₁ hv₁a₂ (h11 ▸ hv₂b₁) (h22 ▸ hv₂b₂) ha₁₂ ha₁v ha₂v
      · exact hcase_one a₂ a₁ b₂ hv₁a₂ hv₁a₁ (h11 ▸ hv₂b₁) hv₂b₂
          ha₁₂.symm h22 (h11 ▸ hb₁₂) ha₂v ha₁v hb₂v
    · by_cases h12 : a₁ = b₂
      · by_cases h21 : a₂ = b₁
        · exact hcase_eq a₁ a₂ hv₁a₁ hv₁a₂ (h12 ▸ hv₂b₂) (h21 ▸ hv₂b₁) ha₁₂ ha₁v ha₂v
        · exact hcase_one a₂ a₁ b₁ hv₁a₂ hv₁a₁ (h12 ▸ hv₂b₂) hv₂b₁
            ha₁₂.symm h21 (h12 ▸ hb₁₂.symm) ha₂v ha₁v hb₁v
      · by_cases h21 : a₂ = b₁
        · exact hcase_one a₁ a₂ b₂ hv₁a₁ hv₁a₂ (h21 ▸ hv₂b₁) hv₂b₂
            ha₁₂ h12 (h21 ▸ hb₁₂) ha₁v ha₂v hb₂v
        · by_cases h22 : a₂ = b₂
          · exact hcase_one a₁ a₂ b₁ hv₁a₁ hv₁a₂ (h22 ▸ hv₂b₂) hv₂b₁
              ha₁₂ h11 (h22 ▸ hb₁₂.symm) ha₁v ha₂v hb₁v
          · have ha₁_not := ha_not_base a₁ hv₁a₁ ha₁v
            have ha₂_not := ha_not_base a₂ hv₁a₂ ha₂v
            have hb₁_not := hb_not_base b₁ hv₂b₁ hb₁v
            have hb₂_not := hb_not_base b₂ hv₂b₂ hb₂v
            have hcard8 : ({u, v, v₁, v₂, a₁, a₂, b₁, b₂} : Finset V).card = 8 := by
              have hswap : ({u, v, v₁, v₂, a₁, a₂, b₁, b₂} : Finset V) =
                  insert a₁ (insert a₂ (insert b₁ (insert b₂ {u, v, v₁, v₂}))) := by
                ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp,
                  by rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp⟩
              have h_a₂ : a₂ ∉ insert b₁ (insert b₂ ({u, v, v₁, v₂} : Finset V)) :=
                notMem_insert_of_ne h21 (notMem_insert_of_ne h22 ha₂_not)
              have h_a₁ : a₁ ∉ insert a₂ (insert b₁ (insert b₂ ({u, v, v₁, v₂} : Finset V))) :=
                notMem_insert_of_ne ha₁₂
                  (notMem_insert_of_ne h11 (notMem_insert_of_ne h12 ha₁_not))
              rw [hswap,
                Finset.card_insert_of_notMem h_a₁,
                Finset.card_insert_of_notMem h_a₂,
                Finset.card_insert_of_notMem (notMem_insert_of_ne hb₁₂ hb₁_not),
                Finset.card_insert_of_notMem hb₂_not, hbase4]
            exact hno1 (isContained_forbiddenSubgraph1_of_distinct huv hvv₁ hvv₂
              hv₁a₁ hv₁a₂ hv₂b₁ hv₂b₂ hcard8)

end TriangleFreeCharacterization

end Papers.arxiv_2606_27120
