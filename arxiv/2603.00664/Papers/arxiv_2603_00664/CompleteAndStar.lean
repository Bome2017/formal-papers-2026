module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrushali Shinde, Lata Kadam, "On the
   Transversal Coalition in r-Uniform Hypergraphs", arXiv:2603.00664,
   https://arxiv.org/abs/2603.00664. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00664.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Transversal Coalitions in Section 1 Examples, Complete Hypergraphs, and Stars

Formalizes the concrete introductory examples, general order bounds, complete `r`-uniform
hypergraph transversal coalition numbers ($K_n^r$), and `r`-uniform star transversal coalition
numbers ($K_{1,n}^r$) from Vrushali Shinde and Lata Kadam, *On the Transversal Coalition in
$r$-Uniform Hypergraphs* (`arXiv:2603.00664`, compiled lines 71–125).

## Main declarations

- **Introductory `3`-uniform examples**:
  - `exampleP3Hypergraph`, `isUniform_exampleP3Hypergraph`,
    `transversalCoalitionNumber_exampleP3Hypergraph`.
  - `exampleC3Hypergraph`, `isUniform_exampleC3Hypergraph`,
    `transversalCoalitionNumber_exampleC3Hypergraph`.
  - `exampleSelfCompHypergraph`, `isUniform_exampleSelfCompHypergraph`,
    `transversalCoalitionNumber_exampleSelfCompHypergraph`.
- **General order bounds and complete-graph prose discussion**:
  - `remark1_bounds`, `transversalCoalitionNumber_eq_one_iff_card_eq_one`.
  - `transversalCoalitionNumber_K4_4`, `transversalCoalitionNumber_K2_2`,
    `transversalCoalitionNumber_K4_ne_four`.
- **Complete `r`-uniform hypergraphs $K_n^r$**:
  - `theorem1_part1_eq`: $C_\tau(K_n^r) = r$ when $n = r \ge 1$.
  - `theorem1_part1_succ`: $C_\tau(K_n^r) = r + 1$ when $n = r + 1$ and $r \ge 1$.
  - `theorem1_part2`: $C_\tau(K_n^r) = r + 1$ when $r \ge 2$ and $n > r + 1$.
- **Star `r`-uniform hypergraphs $K_{1,n}^r$**:
  - `theorem2_part1`, `theorem2_part1_symm`: $C_\tau(K_{1,n}^r) = r$ when $n = r - 1$ and
    $r \ge 2$.
  - `theorem2_part2`, `theorem2_part2_symm`: $C_\tau(K_{1,n}^r) = r + 1$ when $n \ge r \ge 2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00664`, compiled lines
71–125):
- Lines 71–75: `exampleP3Hypergraph`, `isUniform_exampleP3Hypergraph`,
  `transversalCoalitionNumber_exampleP3Hypergraph`.
- Line 76: `exampleC3Hypergraph`, `isUniform_exampleC3Hypergraph`,
  `transversalCoalitionNumber_exampleC3Hypergraph`.
- Lines 77–81: `exampleSelfCompHypergraph`, `isUniform_exampleSelfCompHypergraph`,
  `transversalCoalitionNumber_exampleSelfCompHypergraph`.
- `\label{rem1}` and lines 88–93: `remark1_bounds`,
  `transversalCoalitionNumber_eq_one_iff_card_eq_one`, `transversalCoalitionNumber_K4_4`,
  `transversalCoalitionNumber_K2_2`, `transversalCoalitionNumber_K4_ne_four`.
- `\label{th1}` (lines 95–107): `theorem1_part1_eq`, `theorem1_part1_succ`, `theorem1_part2`.
- `\label{th2}` (lines 113–125): `theorem2_part1`, `theorem2_part2`, `theorem2_part1_symm`,
  `theorem2_part2_symm`.

## Formalization Notes

- Prose on lines 92–93 states $C_\tau(K_n) = n$ for the complete graph $K_n = K_n^2$ via the
  singleton partition; while $C_\tau(K_2^2) = 2$ and $C_\tau(K_3^2) = 3$, for $n \ge 4$ no pair
  of singletons covers the edges inside the remaining $n - 2 \ge 2$ vertices, and in fact
  $C_\tau(K_n^2) = 3$ (`transversalCoalitionNumber_K4_ne_four` establishes $C_\tau(K_4^2) = 3 \ne
  4$, and `theorem1_part2` establishes $C_\tau(K_n^r) = r + 1$ for all $r \ge 2$ and $n > r + 1$,
  generalizing the hypothesis $r \ge 3$ in `\label{th1}`(ii)).
-/

public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2603_00664

section PrivateHelpers

private lemma transversalCoalitionNumber_eq_card_of_bot {V : Type*} [Fintype V]
    {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hpart : ∀ x : V, H.IsVertexCover ({x} : Set V) ∨
      ∃ y : V, H.IsTransversalCoalition ({x} : Set V) ({y} : Set V)) :
    H.transversalCoalitionNumber = Fintype.card V := by
  classical
  have hle : H.transversalCoalitionNumber ≤ Fintype.card V := by
    have hord : H.order = Fintype.card V := by
      rw [Hypergraph.order_def, hV, Set.ncard_univ, Nat.card_eq_fintype_card]
    exact hord ▸ Hypergraph.transversalCoalitionNumber_le_order (Set.toFinite _)
  have hbot : H.IsTransversalCoalitionPartition (⊥ : Finpartition (Finset.univ : Finset V)) := by
    rw [Hypergraph.isTransversalCoalitionPartition_iff]
    refine ⟨Finset.coe_univ.trans hV.symm, fun A hA _ ↦ ?_, fun A hA hncov ↦ ?_⟩
    · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      simp
    · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      rcases hpart x with hvc | ⟨y, hy⟩
      · exact absurd hvc (by simpa using hncov)
      · exact ⟨{y}, Finpartition.mem_bot_iff.mpr ⟨y, Finset.mem_univ y, rfl⟩, by simpa using hy⟩
  have hge : Fintype.card V ≤ H.transversalCoalitionNumber := by
    simpa [Finpartition.card_bot] using Hypergraph.card_le_transversalCoalitionNumber hbot
  exact le_antisymm hle hge

private lemma ncard_univ_diff_coe {α : Type*} [Fintype α] (T : Finset α) :
    (Set.univ \ (T : Set α)).ncard = Fintype.card α - T.card := by
  classical
  have heq : (Set.univ \ (T : Set α)) = ((Finset.univ \ T : Finset α) : Set α) := by
    rw [Finset.coe_sdiff, Finset.coe_univ]
  rw [heq, Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ T),
    Finset.card_univ]

private lemma card_le_succ_of_coalition_sum {α : Type*} (Q : Finset (Finset α)) {m t : ℕ}
    (ht : 1 ≤ t) (hne : ∀ X ∈ Q, 1 ≤ X.card) (hsum : ∑ X ∈ Q, X.card = m)
    (hpair : ∀ X ∈ Q, ∃ Y ∈ Q, m - (X.card + Y.card) < t) :
    Q.card ≤ t + 1 := by
  classical
  by_contra hgt
  have hQcard : t + 2 ≤ Q.card := by omega
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨M, hMQ, hMmax⟩ := Q.exists_max_image Finset.card hQne
  let R : Finset (Finset α) := Q.erase M
  have hRcard_add : R.card + 1 = Q.card := Finset.card_erase_add_one hMQ
  have hRcard : t + 1 ≤ R.card := by omega
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hAR, hAmin⟩ := R.exists_min_image Finset.card hRne
  have hAQ : A ∈ Q := Finset.erase_subset _ _ hAR
  have hA1 : 1 ≤ A.card := hne A hAQ
  have hsum_split : M.card + ∑ X ∈ R, X.card = m :=
    (Finset.add_sum_erase Q Finset.card hMQ).trans hsum
  have hRsum : R.card * A.card ≤ ∑ X ∈ R, X.card := by
    simpa only [Finset.sum_const, smul_eq_mul] using
      (Finset.sum_le_sum fun X hX ↦ hAmin X hX)
  have hmul1 : (t + 1) * A.card ≤ R.card * A.card := Nat.mul_le_mul_right A.card hRcard
  have hmul2 : t ≤ t * A.card := by simpa using Nat.mul_le_mul_left t hA1
  have hmul3 : A.card + t ≤ (t + 1) * A.card := by
    calc A.card + t ≤ A.card + t * A.card := Nat.add_le_add_left hmul2 A.card
      _ = (t + 1) * A.card := by ring
  obtain ⟨Y, hYQ, hlt⟩ := hpair A hAQ
  have hYM : Y.card ≤ M.card := hMmax Y hYQ
  omega

private lemma complete_trc_eq_succ {V : Type*} [Fintype V] {r : ℕ} (hr : 2 ≤ r)
    (hn : r + 1 < Fintype.card V) :
    (TauCeti.UniformHypergraph.complete r V).toHypergraph.transversalCoalitionNumber = r + 1 := by
  classical
  let H := (TauCeti.UniformHypergraph.complete r V).toHypergraph
  have hsub : r ≤ (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hsub
  let P₁ : Finset V := Finset.univ \ S
  have hP₁_card : P₁.card = Fintype.card V - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
  have hP₁_ne : P₁ ≠ ⊥ := by
    rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty, ← Finset.card_pos]
    omega
  let π₀ : Finpartition (Finset.univ : Finset V) :=
    (⊥ : Finpartition S).extend hP₁_ne disjoint_sdiff_self_right
      (sup_sdiff_cancel_right (Finset.subset_univ S))
  have hπ₀_card : π₀.parts.card = r + 1 := by
    rw [Finpartition.card_extend, Finpartition.card_bot, hScard]
  have hP₁_ncov : ¬ H.IsVertexCover (P₁ : Set V) := by
    rw [isVertexCover_complete_iff, ncard_univ_diff_coe, hP₁_card]
    omega
  have hsing_ncov : ∀ x ∈ S, ¬ H.IsVertexCover ({x} : Set V) := fun x _ ↦ by
    rw [isVertexCover_complete_iff, ← Finset.coe_singleton, ncard_univ_diff_coe]
    simp only [Finset.card_singleton]
    omega
  have hcoal_P₁ : ∀ x ∈ S, H.IsTransversalCoalition (P₁ : Set V) ({x} : Set V) := by
    intro x hxS
    have hdisj_fin : Disjoint P₁ ({x} : Finset V) :=
      Finset.disjoint_singleton_right.mpr (fun hxP ↦ (Finset.mem_sdiff.mp hxP).2 hxS)
    rw [Hypergraph.isTransversalCoalition_iff]
    refine ⟨Set.disjoint_singleton_right.mpr (fun hxP ↦ (Finset.mem_sdiff.mp hxP).2 hxS),
      hP₁_ncov, hsing_ncov x hxS, ?_⟩
    have hunion : (P₁ : Set V) ∪ ({x} : Set V) = ((P₁ ∪ {x} : Finset V) : Set V) := by simp
    rw [hunion, isVertexCover_complete_iff, ncard_univ_diff_coe,
      Finset.card_union_of_disjoint hdisj_fin, hP₁_card, Finset.card_singleton]
    omega
  have hπ₀ : H.IsTransversalCoalitionPartition π₀ := by
    rw [Hypergraph.isTransversalCoalitionPartition_iff]
    refine ⟨by simp [H], fun A hA hcov ↦ ?_, fun A hA _ ↦ ?_⟩
    · rw [Finpartition.extend_parts, Finset.mem_insert] at hA
      rcases hA with rfl | hA
      · exact absurd hcov hP₁_ncov
      · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
        simp
    · rw [Finpartition.extend_parts, Finset.mem_insert] at hA
      rcases hA with rfl | hA
      · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x, hxS⟩ := hSne
        refine ⟨{x}, ?_, by simpa using hcoal_P₁ x hxS⟩
        rw [Finpartition.extend_parts]
        exact Finset.mem_insert_of_mem (Finpartition.mem_bot_iff.mpr ⟨x, hxS, rfl⟩)
      · obtain ⟨x, hxS, rfl⟩ := Finpartition.mem_bot_iff.mp hA
        refine ⟨P₁, ?_, by simpa using (hcoal_P₁ x hxS).symm⟩
        rw [Finpartition.extend_parts]
        exact Finset.mem_insert_self P₁ _
  refine le_antisymm ?_ (hπ₀_card ▸ Hypergraph.card_le_transversalCoalitionNumber hπ₀)
  obtain ⟨π, hπ, hcard⟩ := Hypergraph.exists_isTransversalCoalitionPartition_card_eq ⟨π₀, hπ₀⟩
  rw [← hcard]
  refine card_le_succ_of_coalition_sum π.parts (m := Fintype.card V) (t := r) (by omega)
    (fun X hX ↦ (π.nonempty_of_mem_parts hX).card_pos)
    (by simpa using π.sum_card_parts) (fun X hX ↦ ?_)
  have hXncov : ¬ H.IsVertexCover (X : Set V) := by
    intro hcov
    have hX1 := hπ.card_eq_one_of_isVertexCover hX hcov
    rw [isVertexCover_complete_iff, ncard_univ_diff_coe, hX1] at hcov
    omega
  obtain ⟨Y, hY, hXY⟩ := hπ.exists_isTransversalCoalition hX hXncov
  have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hXY.disjoint_sets
  have hcov_union : H.IsVertexCover ((X ∪ Y : Finset V) : Set V) := by
    simpa [Finset.coe_union] using hXY.isVertexCover_union
  rw [isVertexCover_complete_iff, ncard_univ_diff_coe,
    Finset.card_union_of_disjoint hdisj] at hcov_union
  exact ⟨Y, hY, hcov_union⟩

end PrivateHelpers

section Examples

/-- The `3`-uniform hypergraph on `Fin 5` with hyperedges `{0, 1, 2}`, `{1, 3, 4}`, `{0, 2, 4}`,
and `{2, 3, 4}`, containing a path of length `3`. -/
def exampleP3Hypergraph : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {1, 3, 4}, {0, 2, 4}, {2, 3, 4}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem exampleP3Hypergraph_vertexSet : V(exampleP3Hypergraph) = Set.univ := by
  unfold exampleP3Hypergraph; rfl

@[simp]
theorem exampleP3Hypergraph_edgeSet :
    E(exampleP3Hypergraph) = {{0, 1, 2}, {1, 3, 4}, {0, 2, 4}, {2, 3, 4}} := by
  unfold exampleP3Hypergraph; rfl

/-- `exampleP3Hypergraph` is `3`-uniform. -/
theorem isUniform_exampleP3Hypergraph : exampleP3Hypergraph.IsUniform 3 := by
  rintro e (rfl | rfl | rfl | rfl) <;> refine ⟨Set.toFinite _, ?_⟩ <;>
    simp [Set.ncard_insert_of_notMem]

/-- `exampleP3Hypergraph` has transversal coalition number `5`. -/
theorem transversalCoalitionNumber_exampleP3Hypergraph :
    exampleP3Hypergraph.transversalCoalitionNumber = 5 := by
  have hnot_vc :
      ∀ x : Fin 5, ¬ exampleP3Hypergraph.IsVertexCover ({x} : Set (Fin 5)) := by
    intro x hvc
    fin_cases x
    · obtain ⟨y, hy1, hy2⟩ := hvc {1, 3, 4} (Or.inr (Or.inl rfl)); simp_all
    · obtain ⟨y, hy1, hy2⟩ := hvc {0, 2, 4} (Or.inr (Or.inr (Or.inl rfl))); simp_all
    · obtain ⟨y, hy1, hy2⟩ := hvc {1, 3, 4} (Or.inr (Or.inl rfl)); simp_all
    · obtain ⟨y, hy1, hy2⟩ := hvc {0, 1, 2} (Or.inl rfl); simp_all
    · obtain ⟨y, hy1, hy2⟩ := hvc {0, 1, 2} (Or.inl rfl); simp_all
  have hcov_03 : exampleP3Hypergraph.IsVertexCover (({0} : Set (Fin 5)) ∪ {3}) := by
    rintro e (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨3, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨3, by simp, by simp⟩
  have hcov_14 : exampleP3Hypergraph.IsVertexCover (({1} : Set (Fin 5)) ∪ {4}) := by
    rintro e (rfl | rfl | rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨4, by simp, by simp⟩
    · exact ⟨4, by simp, by simp⟩
  have hcov_24 : exampleP3Hypergraph.IsVertexCover (({2} : Set (Fin 5)) ∪ {4}) := by
    rintro e (rfl | rfl | rfl | rfl)
    · exact ⟨2, by simp, by simp⟩
    · exact ⟨4, by simp, by simp⟩
    · exact ⟨2, by simp, by simp⟩
    · exact ⟨2, by simp, by simp⟩
  have h03 : exampleP3Hypergraph.IsTransversalCoalition ({0} : Set (Fin 5)) {3} :=
    Hypergraph.isTransversalCoalition_iff.mpr ⟨by simp, hnot_vc 0, hnot_vc 3, hcov_03⟩
  have h14 : exampleP3Hypergraph.IsTransversalCoalition ({1} : Set (Fin 5)) {4} :=
    Hypergraph.isTransversalCoalition_iff.mpr ⟨by simp, hnot_vc 1, hnot_vc 4, hcov_14⟩
  have h24 : exampleP3Hypergraph.IsTransversalCoalition ({2} : Set (Fin 5)) {4} :=
    Hypergraph.isTransversalCoalition_iff.mpr ⟨by simp, hnot_vc 2, hnot_vc 4, hcov_24⟩
  have h := transversalCoalitionNumber_eq_card_of_bot exampleP3Hypergraph_vertexSet fun x ↦ by
    fin_cases x
    · exact Or.inr ⟨3, h03⟩
    · exact Or.inr ⟨4, h14⟩
    · exact Or.inr ⟨4, h24⟩
    · exact Or.inr ⟨0, h03.symm⟩
    · exact Or.inr ⟨1, h14.symm⟩
  simpa using h

/-- The `3`-uniform hypergraph on `Fin 4` with hyperedges `{0, 1, 2}`, `{0, 1, 3}`, and
`{0, 2, 3}`, containing a cycle of length `3`. -/
def exampleC3Hypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem exampleC3Hypergraph_vertexSet : V(exampleC3Hypergraph) = Set.univ := by
  unfold exampleC3Hypergraph; rfl

@[simp]
theorem exampleC3Hypergraph_edgeSet :
    E(exampleC3Hypergraph) = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} := by
  unfold exampleC3Hypergraph; rfl

/-- `exampleC3Hypergraph` is `3`-uniform. -/
theorem isUniform_exampleC3Hypergraph : exampleC3Hypergraph.IsUniform 3 := by
  rintro e (rfl | rfl | rfl) <;> refine ⟨Set.toFinite _, ?_⟩ <;>
    simp [Set.ncard_insert_of_notMem]

/-- `exampleC3Hypergraph` has transversal coalition number `4`. -/
theorem transversalCoalitionNumber_exampleC3Hypergraph :
    exampleC3Hypergraph.transversalCoalitionNumber = 4 := by
  have hvc0 : exampleC3Hypergraph.IsVertexCover ({0} : Set (Fin 4)) := by
    rintro e (rfl | rfl | rfl) <;> exact ⟨0, by simp, by simp⟩
  have hnot1 : ¬ exampleC3Hypergraph.IsVertexCover ({1} : Set (Fin 4)) := fun hvc ↦ by
    obtain ⟨y, hy1, hy2⟩ := hvc {0, 2, 3} (Or.inr (Or.inr rfl)); simp_all
  have hnot2 : ¬ exampleC3Hypergraph.IsVertexCover ({2} : Set (Fin 4)) := fun hvc ↦ by
    obtain ⟨y, hy1, hy2⟩ := hvc {0, 1, 3} (Or.inr (Or.inl rfl)); simp_all
  have hnot3 : ¬ exampleC3Hypergraph.IsVertexCover ({3} : Set (Fin 4)) := fun hvc ↦ by
    obtain ⟨y, hy1, hy2⟩ := hvc {0, 1, 2} (Or.inl rfl); simp_all
  have h12 : exampleC3Hypergraph.IsTransversalCoalition ({1} : Set (Fin 4)) {2} := by
    rw [Hypergraph.isTransversalCoalition_iff]
    refine ⟨by simp, hnot1, hnot2, ?_⟩
    rintro e (rfl | rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨2, by simp, by simp⟩
  have h31 : exampleC3Hypergraph.IsTransversalCoalition ({3} : Set (Fin 4)) {1} := by
    rw [Hypergraph.isTransversalCoalition_iff]
    refine ⟨by simp, hnot3, hnot1, ?_⟩
    rintro e (rfl | rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨3, by simp, by simp⟩
  have h := transversalCoalitionNumber_eq_card_of_bot exampleC3Hypergraph_vertexSet fun x ↦ by
    fin_cases x
    · exact Or.inl hvc0
    · exact Or.inr ⟨2, h12⟩
    · exact Or.inr ⟨1, h12.symm⟩
    · exact Or.inr ⟨1, h31⟩
  simpa using h

/-- Self-complementary `3`-uniform hypergraph on `Fin 5` with hyperedges `{0, 1, 4}`, `{0, 3, 4}`,
`{1, 2, 4}`, `{0, 2, 3}`, and `{1, 2, 3}`. -/
def exampleSelfCompHypergraph : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 4}, {0, 3, 4}, {1, 2, 4}, {0, 2, 3}, {1, 2, 3}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem exampleSelfCompHypergraph_vertexSet : V(exampleSelfCompHypergraph) = Set.univ := by
  unfold exampleSelfCompHypergraph; rfl

@[simp]
theorem exampleSelfCompHypergraph_edgeSet :
    E(exampleSelfCompHypergraph) =
      {{0, 1, 4}, {0, 3, 4}, {1, 2, 4}, {0, 2, 3}, {1, 2, 3}} := by
  unfold exampleSelfCompHypergraph; rfl

/-- `exampleSelfCompHypergraph` is `3`-uniform. -/
theorem isUniform_exampleSelfCompHypergraph : exampleSelfCompHypergraph.IsUniform 3 := by
  rintro e (rfl | rfl | rfl | rfl | rfl) <;> refine ⟨Set.toFinite _, ?_⟩ <;>
    simp [Set.ncard_insert_of_notMem]

/-- `exampleSelfCompHypergraph` has transversal coalition number `5`. -/
theorem transversalCoalitionNumber_exampleSelfCompHypergraph :
    exampleSelfCompHypergraph.transversalCoalitionNumber = 5 := by
  have hnot_vc :
      ∀ x : Fin 5, ¬ exampleSelfCompHypergraph.IsVertexCover ({x} : Set (Fin 5)) := by
    intro x hvc
    fin_cases x
    · obtain ⟨y, hy1, hy2⟩ := hvc {1, 2, 4} (Or.inr (Or.inr (Or.inl rfl))); simp_all
    · obtain ⟨y, hy1, hy2⟩ := hvc {0, 3, 4} (Or.inr (Or.inl rfl)); simp_all
    · obtain ⟨y, hy1, hy2⟩ := hvc {0, 1, 4} (Or.inl rfl); simp_all
    · obtain ⟨y, hy1, hy2⟩ := hvc {0, 1, 4} (Or.inl rfl); simp_all
    · obtain ⟨y, hy1, hy2⟩ := hvc {0, 2, 3} (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); simp_all
  have h01 : exampleSelfCompHypergraph.IsTransversalCoalition ({0} : Set (Fin 5)) {1} := by
    rw [Hypergraph.isTransversalCoalition_iff]
    refine ⟨by simp, hnot_vc 0, hnot_vc 1, ?_⟩
    rintro e (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
  have h24 : exampleSelfCompHypergraph.IsTransversalCoalition ({2} : Set (Fin 5)) {4} := by
    rw [Hypergraph.isTransversalCoalition_iff]
    refine ⟨by simp, hnot_vc 2, hnot_vc 4, ?_⟩
    rintro e (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨4, by simp, by simp⟩
    · exact ⟨4, by simp, by simp⟩
    · exact ⟨2, by simp, by simp⟩
    · exact ⟨2, by simp, by simp⟩
    · exact ⟨2, by simp, by simp⟩
  have h31 : exampleSelfCompHypergraph.IsTransversalCoalition ({3} : Set (Fin 5)) {1} := by
    rw [Hypergraph.isTransversalCoalition_iff]
    refine ⟨by simp, hnot_vc 3, hnot_vc 1, ?_⟩
    rintro e (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨3, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨3, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
  have h := transversalCoalitionNumber_eq_card_of_bot exampleSelfCompHypergraph_vertexSet fun x ↦ by
    fin_cases x
    · exact Or.inr ⟨1, h01⟩
    · exact Or.inr ⟨0, h01.symm⟩
    · exact Or.inr ⟨4, h24⟩
    · exact Or.inr ⟨1, h31⟩
    · exact Or.inr ⟨2, h24.symm⟩
  simpa using h

end Examples

section Remark1

/-- For any hypergraph `H` on a nonempty finite vertex type `V` admitting a transversal coalition
partition of `Finset.univ`, `1 ≤ H.transversalCoalitionNumber ≤ Fintype.card V`, and
`2 ≤ H.transversalCoalitionNumber` whenever `2 ≤ Fintype.card V`. -/
theorem remark1_bounds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {H : Hypergraph V}
    (hex : ∃ π : Finpartition (Finset.univ : Finset V),
      H.IsTransversalCoalitionPartition π) :
    1 ≤ H.transversalCoalitionNumber ∧
      H.transversalCoalitionNumber ≤ Fintype.card V ∧
      (2 ≤ Fintype.card V → 2 ≤ H.transversalCoalitionNumber) := by
  obtain ⟨π₀, hπ₀⟩ := hex
  have hV : V(H) = Set.univ := hπ₀.vertexSet_eq.symm.trans Finset.coe_univ
  have hord : H.order = Fintype.card V := by
    rw [Hypergraph.order_def, hV, Set.ncard_univ, Nat.card_eq_fintype_card]
  refine ⟨Hypergraph.one_le_transversalCoalitionNumber Finset.univ_nonempty ⟨π₀, hπ₀⟩,
    hord ▸ Hypergraph.transversalCoalitionNumber_le_order (Set.toFinite _), fun h2 ↦ ?_⟩
  exact Hypergraph.two_le_transversalCoalitionNumber (by simpa using h2) ⟨π₀, hπ₀⟩

/-- For any hypergraph `H` on a finite vertex type `V` admitting a transversal coalition partition
of `Finset.univ`, `H` attains the lower bound `H.transversalCoalitionNumber = 1` if and only if
`Fintype.card V = 1`. -/
theorem transversalCoalitionNumber_eq_one_iff_card_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V}
    (hex : ∃ π : Finpartition (Finset.univ : Finset V),
      H.IsTransversalCoalitionPartition π) :
    H.transversalCoalitionNumber = 1 ↔ Fintype.card V = 1 := by
  obtain ⟨π₀, hπ₀⟩ := hex
  have hV : V(H) = Set.univ := hπ₀.vertexSet_eq.symm.trans Finset.coe_univ
  have hle : H.transversalCoalitionNumber ≤ Fintype.card V := by
    have hord : H.order = Fintype.card V := by
      rw [Hypergraph.order_def, hV, Set.ncard_univ, Nat.card_eq_fintype_card]
    exact hord ▸ Hypergraph.transversalCoalitionNumber_le_order (Set.toFinite _)
  constructor
  · intro h1
    by_cases h2 : 2 ≤ Fintype.card V
    · have := Hypergraph.two_le_transversalCoalitionNumber (by simpa using h2) ⟨π₀, hπ₀⟩
      omega
    · omega
  · intro hc1
    have hne : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    have hge1 := Hypergraph.one_le_transversalCoalitionNumber hne ⟨π₀, hπ₀⟩
    omega

/-- The complete `4`-uniform hypergraph $K_4^4$ on `Fin 4` has transversal coalition number `4`. -/
theorem transversalCoalitionNumber_K4_4 :
    (TauCeti.UniformHypergraph.complete 4 (Fin 4)).toHypergraph.transversalCoalitionNumber = 4 := by
  have h := transversalCoalitionNumber_eq_card_of_bot
    (TauCeti.UniformHypergraph.complete 4 (Fin 4)).toHypergraph_vertexSet fun x ↦ Or.inl <| by
      rw [isVertexCover_complete_iff, ← Finset.coe_singleton, ncard_univ_diff_coe]
      simp
  simpa using h

/-- The complete `2`-uniform hypergraph $K_2^2$ on `Fin 2` has transversal coalition number `2`. -/
theorem transversalCoalitionNumber_K2_2 :
    (TauCeti.UniformHypergraph.complete 2 (Fin 2)).toHypergraph.transversalCoalitionNumber = 2 := by
  have h := transversalCoalitionNumber_eq_card_of_bot
    (TauCeti.UniformHypergraph.complete 2 (Fin 2)).toHypergraph_vertexSet fun x ↦ Or.inl <| by
      rw [isVertexCover_complete_iff, ← Finset.coe_singleton, ncard_univ_diff_coe]
      simp
  simpa using h

/-- Counterexample on `Fin 4` to the prose claim $C_\tau(K_n) = n$: the complete `2`-uniform
hypergraph $K_4 = K_4^2$ has transversal coalition number `3`, hence not `4`. -/
theorem transversalCoalitionNumber_K4_ne_four :
    (TauCeti.UniformHypergraph.complete 2 (Fin 4)).toHypergraph.transversalCoalitionNumber = 3 ∧
      (TauCeti.UniformHypergraph.complete 2 (Fin 4)).toHypergraph.transversalCoalitionNumber ≠
        4 := by
  have h3 :
      (TauCeti.UniformHypergraph.complete 2 (Fin 4)).toHypergraph.transversalCoalitionNumber = 3 :=
    complete_trc_eq_succ (by decide) (by decide)
  exact ⟨h3, by omega⟩

end Remark1

section CompleteHypergraph

/-- For a complete `r`-uniform hypergraph $K_n^r$ with `1 ≤ r` and `Fintype.card V = r`, every
singleton is a vertex cover and the transversal coalition number is `r`. -/
theorem theorem1_part1_eq {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card V = r) :
    (TauCeti.UniformHypergraph.complete r V).toHypergraph.transversalCoalitionNumber = r := by
  classical
  have h := transversalCoalitionNumber_eq_card_of_bot
    (TauCeti.UniformHypergraph.complete r V).toHypergraph_vertexSet fun x ↦ Or.inl <| by
      rw [isVertexCover_complete_iff, ← Finset.coe_singleton, ncard_univ_diff_coe, hn]
      simp only [Finset.card_singleton]
      omega
  exact h.trans hn

/-- For a complete `r`-uniform hypergraph $K_n^r$ with `1 ≤ r` and `Fintype.card V = r + 1`, the
singleton partition is a transversal coalition partition and the transversal coalition number is
`r + 1`. -/
theorem theorem1_part1_succ {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card V = r + 1) :
    (TauCeti.UniformHypergraph.complete r V).toHypergraph.transversalCoalitionNumber = r + 1 := by
  classical
  let H := (TauCeti.UniformHypergraph.complete r V).toHypergraph
  have hncov : ∀ x : V, ¬ H.IsVertexCover ({x} : Set V) := fun x ↦ by
    rw [isVertexCover_complete_iff, ← Finset.coe_singleton, ncard_univ_diff_coe, hn]
    simp
  have h := transversalCoalitionNumber_eq_card_of_bot
    (TauCeti.UniformHypergraph.complete r V).toHypergraph_vertexSet fun x ↦ Or.inr <| by
      have hne_sdiff : ((Finset.univ : Finset V).erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hn]
        omega
      obtain ⟨y, hy⟩ := hne_sdiff
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      refine ⟨y, ?_⟩
      rw [Hypergraph.isTransversalCoalition_iff]
      refine ⟨Set.disjoint_singleton.mpr hyx.symm, hncov x, hncov y, ?_⟩
      have hunion : ({x} : Set V) ∪ {y} = (({x, y} : Finset V) : Set V) := by
        ext z; simp [or_comm]
      rw [hunion, isVertexCover_complete_iff, ncard_univ_diff_coe, Finset.card_pair hyx.symm, hn]
      omega
  exact h.trans hn

/-- For a complete `r`-uniform hypergraph $K_n^r$ with `2 ≤ r` and `r + 1 < Fintype.card V`, the
transversal coalition number is `r + 1`. -/
theorem theorem1_part2 {V : Type*} [Fintype V] {r : ℕ} (hr : 2 ≤ r)
    (hn : r + 1 < Fintype.card V) :
    (TauCeti.UniformHypergraph.complete r V).toHypergraph.transversalCoalitionNumber = r + 1 :=
  complete_trc_eq_succ hr hn

end CompleteHypergraph

section StarHypergraph

private lemma isVertexCover_star_iff {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ}
    (hr : 2 ≤ r) {T : Set (Unit ⊕ W)} :
    (completeBipartiteUniform r Unit W).toHypergraph.IsVertexCover T ↔
      Sum.inl () ∈ T ∨ (Set.univ \ (Sum.inr ⁻¹' T)).ncard < r - 1 := by
  rw [Hypergraph.isVertexCover_iff]
  constructor
  · intro hcov
    by_cases hcenter : Sum.inl () ∈ T
    · exact Or.inl hcenter
    · right
      by_contra hge
      have hle : r - 1 ≤ (Set.univ \ (Sum.inr ⁻¹' T)).ncard := by omega
      obtain ⟨F, hFsub, hFcard⟩ := Set.exists_subset_card_eq hle
      have hFne : F.Nonempty := (Set.ncard_pos (Set.toFinite F)).mp (by omega)
      obtain ⟨w₀, hw₀⟩ := hFne
      let e : Set (Unit ⊕ W) := insert (Sum.inl ()) (Sum.inr '' F)
      have hnotMem : (Sum.inl () : Unit ⊕ W) ∉ Sum.inr '' F := by simp
      have he_card : e.ncard = r := by
        rw [Set.ncard_insert_of_notMem hnotMem,
          Set.ncard_image_of_injective F Sum.inr_injective, hFcard]
        omega
      have heE : e ∈ E((completeBipartiteUniform r Unit W).toHypergraph) :=
        mem_toHypergraph_edgeSet_completeBipartiteUniform_iff.mpr
          ⟨he_card, ⟨(), Set.mem_insert _ _⟩,
            ⟨w₀, Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hw₀)⟩⟩
      obtain ⟨x, hxe, hxT⟩ := hcov e heE
      rcases Set.mem_insert_iff.mp hxe with rfl | ⟨w, hwF, rfl⟩
      · exact hcenter hxT
      · exact (hFsub hwF).2 hxT
  · rintro (hcenter | hlt) e he
    · obtain ⟨_, ⟨u, hu⟩, _⟩ := mem_toHypergraph_edgeSet_completeBipartiteUniform_iff.mp he
      cases u
      exact ⟨Sum.inl (), hu, hcenter⟩
    · obtain ⟨he_card, ⟨u, hu⟩, _⟩ := mem_toHypergraph_edgeSet_completeBipartiteUniform_iff.mp he
      cases u
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      let F : Set W := Sum.inr ⁻¹' e
      have he_eq : e = insert (Sum.inl ()) (Sum.inr '' F) := by
        ext x
        rcases x with ⟨⟩ | w
        · simp [hu]
        · simp [F]
      have hnotMem : (Sum.inl () : Unit ⊕ W) ∉ Sum.inr '' F := by simp
      have hF_card : F.ncard = r - 1 := by
        have hc := he_card
        rw [he_eq, Set.ncard_insert_of_notMem hnotMem,
          Set.ncard_image_of_injective F Sum.inr_injective] at hc
        omega
      have hF_sub : F ⊆ Set.univ \ (Sum.inr ⁻¹' T) := fun w hwF ↦ ⟨Set.mem_univ w, fun hwT ↦ by
        have hm : (Sum.inr w : Unit ⊕ W) ∈ e ∩ T := ⟨hwF, hwT⟩
        rw [hemp] at hm
        exact hm⟩
      have hle := Set.ncard_le_ncard hF_sub (Set.toFinite _)
      omega

private lemma preimage_inr_coe_eq {W : Type*} (X : Finset (Unit ⊕ W)) :
    Sum.inr ⁻¹' (X : Set (Unit ⊕ W)) =
      ((X.preimage Sum.inr Sum.inr_injective.injOn : Finset W) : Set W) := by
  ext w
  simp

private lemma card_preimage_inr_of_notMem_inl {W : Type*}
    {X : Finset (Unit ⊕ W)} (hnot : Sum.inl () ∉ X) :
    (X.preimage Sum.inr Sum.inr_injective.injOn).card = X.card := by
  classical
  have himg : (X.preimage Sum.inr Sum.inr_injective.injOn).image Sum.inr = X := by
    ext x
    rcases x with ⟨⟩ | w
    · simp [hnot]
    · simp
  calc (X.preimage Sum.inr Sum.inr_injective.injOn).card
      = ((X.preimage Sum.inr Sum.inr_injective.injOn).image Sum.inr).card :=
          (Finset.card_image_of_injective _ Sum.inr_injective).symm
    _ = X.card := congrArg Finset.card himg

/-- For an `r`-uniform star hypergraph $K_{1,n}^r$ (`completeBipartiteUniform r Unit W`) with
`2 ≤ r` and `Fintype.card W = r - 1`, every singleton is a vertex cover and the transversal
coalition number is `r`. -/
theorem theorem2_part1 {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ} (hr : 2 ≤ r)
    (hn : Fintype.card W = r - 1) :
    (completeBipartiteUniform r Unit W).toHypergraph.transversalCoalitionNumber = r := by
  have h := transversalCoalitionNumber_eq_card_of_bot
    (completeBipartiteUniform r Unit W).toHypergraph_vertexSet fun x ↦ Or.inl <| by
      rw [isVertexCover_star_iff hr]
      rcases x with ⟨⟩ | w
      · exact Or.inl (Set.mem_singleton _)
      · right
        have hpre : Sum.inr ⁻¹' ({Sum.inr w} : Set (Unit ⊕ W)) = (({w} : Finset W) : Set W) := by
          ext y; simp [eq_comm]
        rw [hpre, ncard_univ_diff_coe, hn, Finset.card_singleton]
        omega
  rw [h, Fintype.card_sum, Fintype.card_unit, hn]
  omega

/-- For an `r`-uniform star hypergraph $K_{1,n}^r$ (`completeBipartiteUniform r Unit W`) with
`2 ≤ r` and `r ≤ Fintype.card W`, the transversal coalition number is `r + 1`. -/
theorem theorem2_part2 {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ} (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card W) :
    (completeBipartiteUniform r Unit W).toHypergraph.transversalCoalitionNumber = r + 1 := by
  let H := (completeBipartiteUniform r Unit W).toHypergraph
  have hsub : r - 1 ≤ (Finset.univ : Finset W).card := by rw [Finset.card_univ]; omega
  obtain ⟨S₀, -, hS₀_card⟩ := Finset.exists_subset_card_eq hsub
  let S : Finset (Unit ⊕ W) := insert (Sum.inl ()) (S₀.image Sum.inr)
  have hnot_inl : (Sum.inl () : Unit ⊕ W) ∉ S₀.image Sum.inr := by simp
  have hS_card : S.card = r := by
    rw [Finset.card_insert_of_notMem hnot_inl,
      Finset.card_image_of_injective S₀ Sum.inr_injective, hS₀_card]
    omega
  let P₂ : Finset (Unit ⊕ W) := Finset.univ \ S
  have hP₂_card : P₂.card = Fintype.card W + 1 - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_sum, Fintype.card_unit, hS_card]
    omega
  have hP₂_ne : P₂ ≠ ⊥ := by
    rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty, ← Finset.card_pos]
    omega
  let π₀ : Finpartition (Finset.univ : Finset (Unit ⊕ W)) :=
    (⊥ : Finpartition S).extend hP₂_ne disjoint_sdiff_self_right
      (sup_sdiff_cancel_right (Finset.subset_univ S))
  have hπ₀_card : π₀.parts.card = r + 1 := by
    rw [Finpartition.card_extend, Finpartition.card_bot, hS_card]
  have hP₂_not_inl : Sum.inl () ∉ P₂ := fun h ↦
    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
  have hP₂_pre : P₂.preimage Sum.inr Sum.inr_injective.injOn = Finset.univ \ S₀ := by
    ext w
    simp [P₂, S]
  have hP₂_ncov : ¬ H.IsVertexCover (P₂ : Set (Unit ⊕ W)) := by
    rw [isVertexCover_star_iff hr]
    push Not
    refine ⟨by simpa using hP₂_not_inl, ?_⟩
    rw [preimage_inr_coe_eq, ncard_univ_diff_coe, hP₂_pre,
      Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ, hS₀_card]
    omega
  have hsing_ncov : ∀ w ∈ S₀, ¬ H.IsVertexCover ({Sum.inr w} : Set (Unit ⊕ W)) := by
    intro w _
    rw [isVertexCover_star_iff hr]
    push Not
    refine ⟨by simp, ?_⟩
    have hpre : Sum.inr ⁻¹' ({Sum.inr w} : Set (Unit ⊕ W)) = (({w} : Finset W) : Set W) := by
      ext y; simp [eq_comm]
    rw [hpre, ncard_univ_diff_coe, Finset.card_singleton]
    omega
  have hcoal_P₂ : ∀ w ∈ S₀,
      H.IsTransversalCoalition (P₂ : Set (Unit ⊕ W)) ({Sum.inr w} : Set (Unit ⊕ W)) := by
    intro w hwS₀
    have hwS : Sum.inr w ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem Sum.inr hwS₀)
    have hdisj_fin : Disjoint P₂ ({Sum.inr w} : Finset (Unit ⊕ W)) :=
      Finset.disjoint_singleton_right.mpr (fun hm ↦ (Finset.mem_sdiff.mp hm).2 hwS)
    rw [Hypergraph.isTransversalCoalition_iff]
    refine ⟨Set.disjoint_singleton_right.mpr (fun hm ↦ (Finset.mem_sdiff.mp hm).2 hwS),
      hP₂_ncov, hsing_ncov w hwS₀, ?_⟩
    have hunion : (P₂ : Set (Unit ⊕ W)) ∪ ({Sum.inr w} : Set (Unit ⊕ W)) =
        ((P₂ ∪ {Sum.inr w} : Finset (Unit ⊕ W)) : Set (Unit ⊕ W)) := by simp
    have hnot_u : Sum.inl () ∉ P₂ ∪ {Sum.inr w} := by simp [hP₂_not_inl]
    rw [hunion, isVertexCover_star_iff hr]
    right
    rw [preimage_inr_coe_eq, ncard_univ_diff_coe, card_preimage_inr_of_notMem_inl hnot_u,
      Finset.card_union_of_disjoint hdisj_fin, hP₂_card, Finset.card_singleton]
    omega
  have hπ₀ : H.IsTransversalCoalitionPartition π₀ := by
    rw [Hypergraph.isTransversalCoalitionPartition_iff]
    refine ⟨by simp [H], fun A hA hcov ↦ ?_, fun A hA hncov ↦ ?_⟩
    · rw [Finpartition.extend_parts, Finset.mem_insert] at hA
      rcases hA with rfl | hA
      · exact absurd hcov hP₂_ncov
      · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
        simp
    · rw [Finpartition.extend_parts, Finset.mem_insert] at hA
      rcases hA with rfl | hA
      · have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨w, hwS₀⟩ := hS₀_ne
        refine ⟨{Sum.inr w}, ?_, by simpa using hcoal_P₂ w hwS₀⟩
        rw [Finpartition.extend_parts]
        exact Finset.mem_insert_of_mem (Finpartition.mem_bot_iff.mpr
          ⟨Sum.inr w, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hwS₀), rfl⟩)
      · obtain ⟨x, hxS, rfl⟩ := Finpartition.mem_bot_iff.mp hA
        rcases Finset.mem_insert.mp hxS with rfl | hx_inr
        · have hvc_inl : H.IsVertexCover ({Sum.inl ()} : Set (Unit ⊕ W)) :=
            (isVertexCover_star_iff hr).mpr (Or.inl (Set.mem_singleton _))
          exact absurd hvc_inl (by simpa using hncov)
        · obtain ⟨w, hwS₀, rfl⟩ := Finset.mem_image.mp hx_inr
          refine ⟨P₂, ?_, by simpa using (hcoal_P₂ w hwS₀).symm⟩
          rw [Finpartition.extend_parts]
          exact Finset.mem_insert_self P₂ _
  refine le_antisymm ?_ (hπ₀_card ▸ Hypergraph.card_le_transversalCoalitionNumber hπ₀)
  obtain ⟨π, hπ, hcard⟩ := Hypergraph.exists_isTransversalCoalitionPartition_card_eq ⟨π₀, hπ₀⟩
  rw [← hcard]
  obtain ⟨C, hC, hcenterC⟩ := π.exists_mem (Finset.mem_univ (Sum.inl () : Unit ⊕ W))
  have hCcov : H.IsVertexCover (C : Set (Unit ⊕ W)) :=
    (isVertexCover_star_iff hr).mpr (Or.inl hcenterC)
  have hCcard1 : C.card = 1 := hπ.card_eq_one_of_isVertexCover hC hCcov
  let Q : Finset (Finset (Unit ⊕ W)) := π.parts.erase C
  have hQcard_add : Q.card + 1 = π.parts.card := Finset.card_erase_add_one hC
  have hQnot_inl : ∀ X ∈ Q, Sum.inl () ∉ X := fun X hX hinl ↦ by
    have hXC : X ≠ C := (Finset.mem_erase.mp hX).1
    exact Finset.disjoint_left.mp (π.disjoint (Finset.erase_subset _ _ hX) hC hXC) hinl hcenterC
  have hQsum : ∑ X ∈ Q, X.card = Fintype.card W := by
    have htot := π.sum_card_parts
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_unit] at htot
    have hsplit : C.card + ∑ X ∈ Q, X.card = ∑ X ∈ π.parts, X.card :=
      Finset.add_sum_erase π.parts Finset.card hC
    rw [htot, hCcard1] at hsplit
    omega
  have hQle : Q.card ≤ (r - 1) + 1 :=
    card_le_succ_of_coalition_sum Q (m := Fintype.card W) (t := r - 1) (by omega)
      (fun X hX ↦ (π.nonempty_of_mem_parts (Finset.erase_subset _ _ hX)).card_pos)
      hQsum (fun X hXQ ↦ by
        have hXπ : X ∈ π.parts := Finset.erase_subset _ _ hXQ
        have hXnot := hQnot_inl X hXQ
        have hXncov : ¬ H.IsVertexCover (X : Set (Unit ⊕ W)) := by
          intro hcov
          have hX1 := hπ.card_eq_one_of_isVertexCover hXπ hcov
          rcases (isVertexCover_star_iff hr).mp hcov with hinl | hlt
          · exact hXnot hinl
          · rw [preimage_inr_coe_eq, ncard_univ_diff_coe,
              card_preimage_inr_of_notMem_inl hXnot, hX1] at hlt
            omega
        obtain ⟨Y, hYπ, hXY⟩ := hπ.exists_isTransversalCoalition hXπ hXncov
        have hYC : Y ≠ C := fun heq ↦ hXY.not_isVertexCover_right (heq ▸ hCcov)
        have hYQ : Y ∈ Q := Finset.mem_erase.mpr ⟨hYC, hYπ⟩
        have hYnot := hQnot_inl Y hYQ
        have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hXY.disjoint_sets
        have hcov_u : H.IsVertexCover ((X ∪ Y : Finset (Unit ⊕ W)) : Set (Unit ⊕ W)) := by
          simpa [Finset.coe_union] using hXY.isVertexCover_union
        have hnot_u : Sum.inl () ∉ X ∪ Y := Finset.notMem_union.mpr ⟨hXnot, hYnot⟩
        rcases (isVertexCover_star_iff hr).mp hcov_u with hinl | hlt
        · exact absurd (Finset.mem_coe.mp hinl) hnot_u
        · rw [preimage_inr_coe_eq, ncard_univ_diff_coe, card_preimage_inr_of_notMem_inl hnot_u,
            Finset.card_union_of_disjoint hdisj] at hlt
          exact ⟨Y, hYQ, hlt⟩)
  omega

/-- Symmetric form of the `r`-uniform star equality $C_\tau(K_{n,1}^r) = r$ when
`Fintype.card U = r - 1` and `2 ≤ r`. -/
theorem theorem2_part1_symm {U : Type*} [Fintype U] [DecidableEq U] {r : ℕ} (hr : 2 ≤ r)
    (hm : Fintype.card U = r - 1) :
    (completeBipartiteUniform r U Unit).toHypergraph.transversalCoalitionNumber = r := by
  rw [transversalCoalitionNumber_completeBipartiteUniform_comm]
  exact theorem2_part1 hr hm

/-- Symmetric form of the `r`-uniform star equality $C_\tau(K_{n,1}^r) = r + 1$ when
`2 ≤ r` and `r ≤ Fintype.card U`. -/
theorem theorem2_part2_symm {U : Type*} [Fintype U] [DecidableEq U] {r : ℕ} (hr : 2 ≤ r)
    (hm : r ≤ Fintype.card U) :
    (completeBipartiteUniform r U Unit).toHypergraph.transversalCoalitionNumber = r + 1 := by
  rw [transversalCoalitionNumber_completeBipartiteUniform_comm]
  exact theorem2_part2 hr hm

end StarHypergraph

end Papers.arxiv_2603_00664
