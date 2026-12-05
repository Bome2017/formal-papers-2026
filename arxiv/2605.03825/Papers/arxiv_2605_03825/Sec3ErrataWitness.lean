module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Yichen Wang, Mei Lu, "A
   generalization of Erdős-Hajnal problem on paths with equal-degree endpoints",
   arXiv:2605.03825, https://arxiv.org/abs/2605.03825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03825.BetaGtNConclusion

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Discrepancy Witness Counterexamples for `arXiv:2605.03825`

This module constructs explicit finite-graph counterexamples witnessing the Section 3 conclusion
discrepancy (`main.tex` L637–651, `arXiv:2605.03825`) recorded in
`Papers/arxiv_2605_03825/README.md` (`## Formalization Notes`).

* `sec3ConclusionWitness` (`K_{n, n+1} + u₁u₂` on `Fin n ⊕ Fin (n + 1)`): for all `ℓ ≥ 3` and
  `n ≥ 4 * ℓ + 6`, satisfies `|V| = 2n + 1`, `n < deg u₁ = deg u₂ = maxDupDegree G`, `B' = B`,
  `D' = D`, `D₁ = D₂ = B₁ = B₂ = ∅`, all degree-sum bounds `main.tex` L625–629, all four
  emptiness properties of Claim 3.7, and the negativity bounds of L642, while attaining `α = 1`
  and `∑ v, G.degree v = 2 * n * (n + 1) + 2 > 2 * n * (n + 1)`.
* `sec3ConclusionMissingEdgeWitness` (`K_{n, n+1} + u₁u₂ - e` for one `(B', D')`-edge):
  additionally attains exact equality `∑ v, G.degree v = 2 * n * (n + 1)` while still having
  `α = 1 ≠ 0` (`adjInd G u₁ u₂ = 1`), showing that `S = 2n(n + 1)` does not force `α = 0`.

## Main declarations

* `Papers.arxiv_2605_03825.sec3ConclusionWitness`,
  `Papers.arxiv_2605_03825.sec3ConclusionWitness_counterexample`
* `Papers.arxiv_2605_03825.sec3ConclusionMissingEdgeWitness`,
  `Papers.arxiv_2605_03825.sec3ConclusionMissingEdgeWitness_counterexample`

## Source correspondence

Witnesses for `Papers/arxiv_2605_03825/README.md` (`## Formalization Notes`) corresponding to
`main.tex` (`arXiv:2605.03825`):
* L637–651: `sec3ConclusionWitness_counterexample`,
  `sec3ConclusionMissingEdgeWitness_counterexample`.

## Formalization notes

Documents and constructs witnesses for the Section 3 algebraic note listed in
`Papers/arxiv_2605_03825/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_03825

open Finset

section Sec3Witness

/-- Underlying asymmetric relation defining `sec3ConclusionWitness n` on `Fin n ⊕ Fin (n + 1)`
(`K_{n, n+1}` together with `s(Sum.inr 0, Sum.inr 1)` when `1 ≤ n`). -/
def sec3WitnessRel (n : ℕ) : Fin n ⊕ Fin (n + 1) → Fin n ⊕ Fin (n + 1) → Prop
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr i, Sum.inr j => i.1 = 0 ∧ j.1 = 1
  | _, _ => False

/-- Local decidable instance for `sec3WitnessRel n`. -/
local instance instDecidableRelSec3WitnessRel (n : ℕ) : DecidableRel (sec3WitnessRel n)
  | Sum.inl _, Sum.inr _ => inferInstanceAs (Decidable True)
  | Sum.inr i, Sum.inr j => inferInstanceAs (Decidable (i.1 = 0 ∧ j.1 = 1))
  | Sum.inl _, Sum.inl _ => inferInstanceAs (Decidable False)
  | Sum.inr _, Sum.inl _ => inferInstanceAs (Decidable False)

/-- Vertex type `Fin n ⊕ Fin (n + 1)` equipped with `K_{n, n+1}` plus the single extra edge
`s(Sum.inr 0, Sum.inr 1)` (`u₁ = Sum.inr 0`, `u₂ = Sum.inr 1`). -/
def sec3ConclusionWitness (n : ℕ) : SimpleGraph (Fin n ⊕ Fin (n + 1)) :=
  SimpleGraph.fromRel (sec3WitnessRel n)

/-- Local decidable adjacency instance for `sec3ConclusionWitness n`. -/
local instance instDecidableRelSec3Witness (n : ℕ) :
    DecidableRel (sec3ConclusionWitness n).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (sec3WitnessRel n x y ∨ sec3WitnessRel n y x)))

private lemma sec3Witness_adj_iff {n : ℕ} (hn : 1 ≤ n) (x y : Fin n ⊕ Fin (n + 1)) :
    (sec3ConclusionWitness n).Adj x y ↔
      x.isLeft ≠ y.isLeft ∨
        (x = Sum.inr 0 ∧ y = Sum.inr ⟨1, Nat.succ_lt_succ hn⟩) ∨
        (x = Sum.inr ⟨1, Nat.succ_lt_succ hn⟩ ∧ y = Sum.inr 0) := by
  have h01 : (0 : Fin (n + 1)) ≠ ⟨1, Nat.succ_lt_succ hn⟩ := by simp [Fin.ext_iff]
  simp only [sec3ConclusionWitness, SimpleGraph.fromRel_adj]
  rcases x with ix | jx <;> rcases y with iy | jy
  · simp [sec3WitnessRel]
  · simp [sec3WitnessRel]
  · simp [sec3WitnessRel]
  · simp only [sec3WitnessRel, Sum.isLeft_inr, ne_eq, not_true_eq_false, Sum.inr.injEq, false_or]
    constructor
    · rintro ⟨_, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
      · left; exact ⟨Fin.ext h0, Fin.ext h1⟩
      · right; exact ⟨Fin.ext h1, Fin.ext h0⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by simp [h01], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨by simp [h01.symm], Or.inr ⟨rfl, rfl⟩⟩

/-- **Section 3 degree-sum witness (`main.tex` L637–651)**: for any `ℓ ≥ 3` and `n ≥ 4 * ℓ + 6`,
`G = K_{n, n+1} + u₁u₂` on `Fin n ⊕ Fin (n + 1)` satisfies `|V| = 2n + 1`,
`n < deg u₁ = deg u₂ = maxDupDegree G`, `B' = B`, `D' = D`, `D₁ = D₂ = B₁ = B₂ = ∅`,
all four emptiness assertions of Claim 3.7, and both negativity conditions of `main.tex` L642,
while attaining `α = 1`, `∑ v, G.degree v = 2 * n * (n + 1) + 2 > 2 * n * (n + 1)`, and
`S > 2 * x₂ * (x₁ + 2) - 2 * α`. -/
theorem sec3ConclusionWitness_counterexample {ℓ n : ℕ} (hℓ : 3 ≤ ℓ) (hn : 4 * ℓ + 6 ≤ n) :
    let G := sec3ConclusionWitness n
    let u₁ : Fin n ⊕ Fin (n + 1) := Sum.inr 0
    let u₂ : Fin n ⊕ Fin (n + 1) := Sum.inr ⟨1, by omega⟩
    let b := #(B G u₁ u₂)
    let b' := #(B' G u₁ u₂ ℓ)
    let d := #(D G u₁ u₂)
    let d' := #(D' G u₁ u₂ ℓ)
    let d1 := #(D1 G u₁ u₂ ℓ)
    let d2 := #(D2 G u₁ u₂ ℓ)
    let x1 := d' + d2
    let x2 := d1 + b
    let α := adjInd G u₁ u₂
    let S := ∑ v, G.degree v
    Fintype.card (Fin n ⊕ Fin (n + 1)) = 2 * n + 1 ∧
      u₁ ≠ u₂ ∧ G.degree u₁ = G.degree u₂ ∧ n < G.degree u₁ ∧ G.degree u₁ = maxDupDegree G ∧
      B' G u₁ u₂ ℓ = B G u₁ u₂ ∧ D' G u₁ u₂ ℓ = D G u₁ u₂ ∧
      D1 G u₁ u₂ ℓ = ∅ ∧ D2 G u₁ u₂ ℓ = ∅ ∧
      B1 G u₁ u₂ = ∅ ∧ B2 G u₁ u₂ = ∅ ∧
      (∀ t ∈ B' G u₁ u₂ ℓ, Disjoint (G.neighborFinset t) (B G u₁ u₂)) ∧
      (∀ v ∈ D' G u₁ u₂ ℓ, ∀ w ∈ D' G u₁ u₂ ℓ, ¬ G.Adj v w) ∧
      d1 + 2 * ℓ + d2 + (b - b') < d / 2 ∧
      d2 + 2 + 2 * ℓ < b / 2 ∧
      α = 1 ∧
      S = 2 * n * (n + 1) + 2 ∧
      2 * n * (n + 1) < S ∧
      2 * x2 * (x1 + 2) - 2 * α < S := by
  intro G u₁ u₂ b b' d d' d1 d2 x1 x2 α S
  have hn1 : 1 ≤ n := by omega
  have hu_ne : u₁ ≠ u₂ := by simp [u₁, u₂, Fin.ext_iff]
  have hdegL : ∀ i : Fin n, G.degree (Sum.inl i) = n + 1 := fun i ↦ by
    have hnbr : G.neighborFinset (Sum.inl i) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext v
      rcases v with x | y <;>
        simp [G, SimpleGraph.mem_neighborFinset, sec3Witness_adj_iff hn1]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have hdeg_u1 : G.degree u₁ = n + 1 := by
    have hnbr : G.neighborFinset u₁ =
        insert u₂ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) := by
      ext v
      rcases v with x | y
      · simp [G, SimpleGraph.mem_neighborFinset, sec3Witness_adj_iff hn1, u₁, u₂]
      · simp only [SimpleGraph.mem_neighborFinset, G, sec3Witness_adj_iff hn1, u₁, u₂,
          Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro (h | ⟨_, h⟩ | ⟨h0, _⟩)
          · simp at h
          · exact Or.inl h
          · simp [Fin.ext_iff] at h0
        · rintro (h | ⟨x, _, h⟩)
          · exact Or.inr (Or.inl ⟨trivial, h⟩)
          · simp at h
    have hnot : u₂ ∉ Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by simp [u₂]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem hnot,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdeg_u2 : G.degree u₂ = n + 1 := by
    have hnbr : G.neighborFinset u₂ =
        insert u₁ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) := by
      ext v
      rcases v with x | y
      · simp [G, SimpleGraph.mem_neighborFinset, sec3Witness_adj_iff hn1, u₁, u₂]
      · simp only [SimpleGraph.mem_neighborFinset, G, sec3Witness_adj_iff hn1, u₁, u₂,
          Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro (h | ⟨h1, _⟩ | ⟨_, h⟩)
          · simp at h
          · simp [Fin.ext_iff] at h1
          · exact Or.inl h
        · rintro (h | ⟨x, _, h⟩)
          · exact Or.inr (Or.inr ⟨trivial, h⟩)
          · simp at h
    have hnot : u₁ ∉ Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by simp [u₁]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem hnot,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdeg_D_pt : ∀ j : Fin (n + 1), j.1 ≥ 2 → G.degree (Sum.inr j) = n := fun j hj ↦ by
    have hnbr : G.neighborFinset (Sum.inr j) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext v
      rcases v with x | y
      · simp [G, SimpleGraph.mem_neighborFinset, sec3Witness_adj_iff hn1]
      · simp only [SimpleGraph.mem_neighborFinset, G, sec3Witness_adj_iff hn1, Finset.mem_map,
          Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
        rintro (h | ⟨h0, _⟩ | ⟨h1, _⟩)
        · simp at h
        · have : j.1 = 0 := congrArg Fin.val (Sum.inr.inj h0)
          omega
        · have : j.1 = 1 := congrArg Fin.val (Sum.inr.inj h1)
          omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have hdeg_le : ∀ v : Fin n ⊕ Fin (n + 1), G.degree v ≤ n + 1 := by
    rintro (i | j)
    · rw [hdegL]
    · by_cases h0 : j.1 = 0
      · have : Sum.inr j = u₁ := by apply congrArg Sum.inr; ext; exact h0
        rw [this, hdeg_u1]
      · by_cases h1 : j.1 = 1
        · have : Sum.inr j = u₂ := by apply congrArg Sum.inr; ext; exact h1
          rw [this, hdeg_u2]
        · rw [hdeg_D_pt j (by omega)]; omega
  have hVcard : Fintype.card (Fin n ⊕ Fin (n + 1)) = 2 * n + 1 := by simp; omega
  have hmaxDup : G.degree u₁ = maxDupDegree G := by
    have hne : (dupDegrees G).Nonempty := dupDegrees_nonempty hn1 hVcard
    have hmem : n + 1 ∈ dupDegrees G := by
      rw [mem_dupDegrees_iff]
      refine ⟨by omega, ?_⟩
      have hsub : ({u₁, u₂} : Finset (Fin n ⊕ Fin (n + 1))) ⊆
          Finset.univ.filter fun v ↦ G.degree v = n + 1 := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · simp [hdeg_u1]
        · rw [Finset.mem_singleton.mp hv2]; simp [hdeg_u2]
      calc 2 = #({u₁, u₂} : Finset _) := (Finset.card_pair hu_ne).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hle : maxDupDegree G ≤ n + 1 := by
      rw [maxDupDegree_def, dite_eq_left_of_eq_true (eq_true hne)]
      refine Finset.max'_le _ _ _ fun k hk ↦ ?_
      have hk2 := (mem_dupDegrees_iff.mp hk).2
      have hpos : 0 < (Finset.univ.filter fun v : Fin n ⊕ Fin (n + 1) ↦ G.degree v = k).card := by
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      rw [← (Finset.mem_filter.mp hv).2]
      exact hdeg_le v
    have hge : n + 1 ≤ maxDupDegree G := by
      rw [maxDupDegree_def, dite_eq_left_of_eq_true (eq_true hne)]
      exact Finset.le_max' _ _ hmem
    omega
  have hB_eq : B G u₁ u₂ = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v
    rcases v with i | j
    · simp [G, u₁, u₂, sec3Witness_adj_iff hn1]
    · simp only [mem_B_iff, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, iff_false, not_and, not_or]
      intro h1 h2
      refine ⟨?_, ?_⟩
      · intro hadj
        rcases (sec3Witness_adj_iff hn1 _ _).mp hadj with h | ⟨h0, heq⟩ | ⟨h0, _⟩
        · simp [u₁] at h
        · exact h2 heq
        · exact absurd h0 (by simp [u₁])
      · intro hadj
        rcases (sec3Witness_adj_iff hn1 _ _).mp hadj with h | ⟨h0, _⟩ | ⟨h0, heq⟩
        · simp [u₂] at h
        · exact absurd h0 (by simp [u₂])
        · exact h1 heq
  have hD_eq :
      D G u₁ u₂ = ((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩).erase u₁).erase u₂ := by
    ext v
    rcases v with i | j
    · simp [G, u₁, u₂, sec3Witness_adj_iff hn1]
    · simp only [mem_D_iff, Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inr.injEq, exists_eq_right, u₁, u₂]
      constructor
      · rintro ⟨h1, h2, _, _⟩
        exact ⟨h2, h1, Finset.mem_univ j⟩
      · rintro ⟨h2, h1, _⟩
        refine ⟨h1, h2, ?_, ?_⟩
        · intro hadj
          rcases (sec3Witness_adj_iff hn1 _ _).mp hadj with h | ⟨_, heq⟩ | ⟨h0, _⟩
          · simp at h
          · exact h2 heq
          · exact absurd h0 hu_ne
        · intro hadj
          rcases (sec3Witness_adj_iff hn1 _ _).mp hadj with h | ⟨h0, _⟩ | ⟨_, heq⟩
          · simp at h
          · exact absurd h0 hu_ne.symm
          · exact h1 heq
  have hb_eq : b = n := by
    dsimp only [b]; rw [hB_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hd_eq : d = n - 1 := by
    dsimp only [d]; rw [hD_eq]
    have hu1_in : u₁ ∈ Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by simp [u₁]
    have hu2_in : u₂ ∈ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩).erase u₁ :=
      Finset.mem_erase.mpr ⟨hu_ne.symm, by simp [u₂]⟩
    rw [Finset.card_erase_of_mem hu2_in, Finset.card_erase_of_mem hu1_in, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hB'_eq : B' G u₁ u₂ ℓ = B G u₁ u₂ := by
    refine Finset.Subset.antisymm (B'_subset_B G u₁ u₂ ℓ) fun v hv ↦ ?_
    rw [mem_B'_iff]
    refine ⟨hv, ?_⟩
    have hv_left : ∃ i, v = Sum.inl i := by
      rw [hB_eq] at hv
      rcases Finset.mem_map.mp hv with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    rcases hv_left with ⟨i, rfl⟩
    have hdegD : degOn G (D G u₁ u₂) (Sum.inl i) = d := by
      rw [degOn_def]
      have hsub : D G u₁ u₂ ⊆ G.neighborFinset (Sum.inl i) := fun w hw ↦ by
        rw [SimpleGraph.mem_neighborFinset]
        rcases w with k | m
        · exfalso
          exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂)
            (hB_eq ▸ Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩) hw
        · exact (sec3Witness_adj_iff hn1 _ _).mpr (Or.inl (by simp))
      rw [Finset.inter_eq_right.mpr hsub]
    rw [hdegD]; omega
  have hD'_eq : D' G u₁ u₂ ℓ = D G u₁ u₂ := by
    refine Finset.Subset.antisymm (D'_subset_D G u₁ u₂ ℓ) fun w hw ↦ ?_
    rw [mem_D'_iff]
    refine ⟨hw, ?_⟩
    have hw_right : ∃ j : Fin (n + 1), w = Sum.inr j := by
      rcases w with i | j
      · exfalso
        exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂)
          (hB_eq ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩) hw
      · exact ⟨j, rfl⟩
    rcases hw_right with ⟨j, rfl⟩
    have hdegB : degOn G (B G u₁ u₂) (Sum.inr j) = b := by
      rw [degOn_def]
      have hsub : B G u₁ u₂ ⊆ G.neighborFinset (Sum.inr j) := fun v hv ↦ by
        rw [hB_eq] at hv
        rcases Finset.mem_map.mp hv with ⟨i, _, rfl⟩
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((sec3Witness_adj_iff hn1 _ _).mpr (Or.inl (by simp)))
      rw [Finset.inter_eq_right.mpr hsub]
    rw [hdegB]; change b + 4 * ℓ ≤ 2 * b; omega
  have hD1_eq : D1 G u₁ u₂ ℓ = ∅ := by
    ext w
    simp only [mem_D1_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hwD, hwD', _⟩
    exact hwD' (hD'_eq.symm ▸ hwD)
  have hD2_eq : D2 G u₁ u₂ ℓ = ∅ := by
    ext w
    simp only [mem_D2_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hwD, hwD', _⟩
    exact hwD' (hD'_eq.symm ▸ hwD)
  have hB1_eq : B1 G u₁ u₂ = ∅ := by
    ext v
    simp only [mem_B1_iff, Finset.notMem_empty, iff_false, not_and, not_not]
    intro hv2 hv1
    rcases v with i | j
    · exact (sec3Witness_adj_iff hn1 _ _).mpr (Or.inl (by simp [u₂]))
    · exfalso
      rcases (sec3Witness_adj_iff hn1 _ _).mp hv1 with h | ⟨_, heq⟩ | ⟨h0, _⟩
      · simp [u₁] at h
      · exact hv2 heq
      · exact absurd h0 hu_ne
  have hB2_eq : B2 G u₁ u₂ = ∅ := by
    rw [← B1_swap]
    ext v
    simp only [mem_B1_iff, Finset.notMem_empty, iff_false, not_and, not_not]
    intro hv1 hv2
    rcases v with i | j
    · exact (sec3Witness_adj_iff hn1 _ _).mpr (Or.inl (by simp [u₁]))
    · exfalso
      rcases (sec3Witness_adj_iff hn1 _ _).mp hv2 with h | ⟨h0, _⟩ | ⟨_, heq⟩
      · simp [u₂] at h
      · exact absurd h0 hu_ne.symm
      · exact hv1 heq
  have hBB_disj : ∀ t ∈ B' G u₁ u₂ ℓ, Disjoint (G.neighborFinset t) (B G u₁ u₂) := by
    intro t ht
    rw [hB'_eq, hB_eq] at ht
    rw [hB_eq]
    rcases Finset.mem_map.mp ht with ⟨i, _, rfl⟩
    rw [Finset.disjoint_left]
    intro w hw hwB
    rcases Finset.mem_map.mp hwB with ⟨k, _, rfl⟩
    have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    rcases (sec3Witness_adj_iff hn1 _ _).mp hadj with h | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  have hDD_empty : ∀ v ∈ D' G u₁ u₂ ℓ, ∀ w ∈ D' G u₁ u₂ ℓ, ¬ G.Adj v w := by
    intro v hv w hw hadj
    rw [hD'_eq, hD_eq] at hv hw
    have hv_not2 : v ≠ u₂ := (Finset.mem_erase.mp hv).1
    have hv_not1 : v ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    rcases Finset.mem_map.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2 with
      ⟨jv, _, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2 with
      ⟨jw, _, rfl⟩
    rcases (sec3Witness_adj_iff hn1 _ _).mp hadj with h | ⟨h, _⟩ | ⟨h, _⟩
    · simp at h
    · exact hv_not1 h
    · exact hv_not2 h
  have hα1 : α = 1 := by
    dsimp only [α]
    rw [adjInd_def]
    have hadj : G.Adj u₁ u₂ := (sec3Witness_adj_iff hn1 _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    simp only [hadj, ↓reduceIte]
  have hS_eq : S = 2 * n * (n + 1) + 2 := by
    dsimp only [S]
    rw [Fintype.sum_sum_type]
    have hsumL : ∑ i : Fin n, G.degree (Sum.inl i) = n * (n + 1) := by
      simp_rw [hdegL, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hsumR : ∑ j : Fin (n + 1), G.degree (Sum.inr j) = n * (n + 1) + 2 := by
      have hu1_in : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
      have hu2_in : (⟨1, Nat.succ_lt_succ hn1⟩ : Fin (n + 1)) ∈
          (Finset.univ : Finset (Fin (n + 1))).erase 0 :=
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have hrest : ∑ j ∈ ((Finset.univ : Finset (Fin (n + 1))).erase 0).erase
          ⟨1, Nat.succ_lt_succ hn1⟩, G.degree (Sum.inr j) = (n - 1) * n := by
        calc ∑ j ∈ ((Finset.univ : Finset (Fin (n + 1))).erase 0).erase
              ⟨1, Nat.succ_lt_succ hn1⟩, G.degree (Sum.inr j)
            = ∑ _ ∈ ((Finset.univ : Finset (Fin (n + 1))).erase 0).erase
                ⟨1, Nat.succ_lt_succ hn1⟩, n := by
                refine Finset.sum_congr rfl fun j hj ↦ hdeg_D_pt j ?_
                have hne1 : j ≠ ⟨1, Nat.succ_lt_succ hn1⟩ := (Finset.mem_erase.mp hj).1
                have hne0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                have hne1' : j.1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
                have hne0' : j.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
                omega
          _ = #(((Finset.univ : Finset (Fin (n + 1))).erase 0).erase
                ⟨1, Nat.succ_lt_succ hn1⟩) * n := by rw [Finset.sum_const, smul_eq_mul]
          _ = (n - 1) * n := by
                rw [Finset.card_erase_of_mem hu2_in, Finset.card_erase_of_mem hu1_in,
                  Finset.card_univ, Fintype.card_fin]
                congr 1
      have hadd := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin (n + 1))))
        (f := fun j ↦ G.degree (Sum.inr j)) hu1_in
      have hadd2 := Finset.add_sum_erase
        (s := (Finset.univ : Finset (Fin (n + 1))).erase 0)
        (f := fun j ↦ G.degree (Sum.inr j)) hu2_in
      have h1 : G.degree (Sum.inr 0) = n + 1 := hdeg_u1
      have h2 : G.degree (Sum.inr ⟨1, Nat.succ_lt_succ hn1⟩) = n + 1 := hdeg_u2
      have hid : (n + 1) + ((n + 1) + (n - 1) * n) = n * (n + 1) + 2 := by
        zify [show 1 ≤ n by omega]; ring
      omega
    rw [hsumL, hsumR]
    ring
  have hb'_eq : b' = n := by dsimp only [b']; rw [hB'_eq]; exact hb_eq
  have hd'_eq : d' = n - 1 := by dsimp only [d']; rw [hD'_eq]; exact hd_eq
  have hd1_eq : d1 = 0 := by dsimp only [d1]; rw [hD1_eq, Finset.card_empty]
  have hd2_eq : d2 = 0 := by dsimp only [d2]; rw [hD2_eq, Finset.card_empty]
  have hx1_eq : x1 = n - 1 := by dsimp only [x1]; omega
  have hx2_eq : x2 = n := by dsimp only [x2]; omega
  have hprod : 2 * x2 * (x1 + 2) = 2 * n * (n + 1) := by
    rw [hx1_eq, hx2_eq, show n - 1 + 2 = n + 1 by omega]
  have hlt1 : d1 + 2 * ℓ + d2 + (b - b') < d / 2 := by
    dsimp only [d1, d2, b, b', d] at *
    rw [hd1_eq, hd2_eq, hb_eq, hb'_eq, hd_eq]
    omega
  have hlt2 : d2 + 2 + 2 * ℓ < b / 2 := by
    dsimp only [d2, b] at *
    rw [hd2_eq, hb_eq]
    omega
  have hlt3 : 2 * x2 * (x1 + 2) - 2 * α < S := by
    rw [hprod, hα1, hS_eq]
    omega
  refine ⟨hVcard, hu_ne, hdeg_u1.trans hdeg_u2.symm, by omega, hmaxDup, hB'_eq, hD'_eq,
    hD1_eq, hD2_eq, hB1_eq, hB2_eq, hBB_disj, hDD_empty, hlt1, hlt2, hα1, hS_eq, ?_, hlt3⟩
  omega

/-- Underlying asymmetric relation defining `sec3ConclusionMissingEdgeWitness n`:
`K_{n, n+1} + u₁u₂` minus the single edge between `Sum.inl 0` and `Sum.inr 2`. -/
def sec3MissingRel (n : ℕ) : Fin n ⊕ Fin (n + 1) → Fin n ⊕ Fin (n + 1) → Prop
  | Sum.inl i, Sum.inr j => ¬ (i.1 = 0 ∧ j.1 = 2)
  | Sum.inr i, Sum.inr j => i.1 = 0 ∧ j.1 = 1
  | _, _ => False

/-- Local decidable instance for `sec3MissingRel n`. -/
local instance instDecidableRelSec3MissingRel (n : ℕ) : DecidableRel (sec3MissingRel n)
  | Sum.inl i, Sum.inr j => inferInstanceAs (Decidable (¬ (i.1 = 0 ∧ j.1 = 2)))
  | Sum.inr i, Sum.inr j => inferInstanceAs (Decidable (i.1 = 0 ∧ j.1 = 1))
  | Sum.inl _, Sum.inl _ => inferInstanceAs (Decidable False)
  | Sum.inr _, Sum.inl _ => inferInstanceAs (Decidable False)

/-- Variant of `sec3ConclusionWitness n` obtained by deleting the single `(B', D')`-edge
`s(Sum.inl 0, Sum.inr 2)`. Here `S = 2 * n * (n + 1)` exactly while `α = 1`, showing that
`S = 2n(n + 1)` does not imply `α = 0` (`main.tex` L651). -/
def sec3ConclusionMissingEdgeWitness (n : ℕ) : SimpleGraph (Fin n ⊕ Fin (n + 1)) :=
  SimpleGraph.fromRel (sec3MissingRel n)

/-- Local decidable adjacency instance for `sec3ConclusionMissingEdgeWitness n`. -/
local instance instDecidableRelSec3MissingWitness (n : ℕ) :
    DecidableRel (sec3ConclusionMissingEdgeWitness n).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (sec3MissingRel n x y ∨ sec3MissingRel n y x)))

private lemma sec3MissingWitness_adj_iff {n : ℕ} (hn : 2 ≤ n) (x y : Fin n ⊕ Fin (n + 1)) :
    (sec3ConclusionMissingEdgeWitness n).Adj x y ↔
      (sec3ConclusionWitness n).Adj x y ∧
        ¬ (x = Sum.inl ⟨0, by omega⟩ ∧ y = Sum.inr ⟨2, by omega⟩) ∧
        ¬ (x = Sum.inr ⟨2, by omega⟩ ∧ y = Sum.inl ⟨0, by omega⟩) := by
  have hn1 : 1 ≤ n := by omega
  simp only [sec3ConclusionMissingEdgeWitness, SimpleGraph.fromRel_adj, sec3Witness_adj_iff hn1]
  rcases x with ix | jx <;> rcases y with iy | jy
  · simp [sec3MissingRel]
  · simp only [sec3MissingRel, ne_eq, reduceCtorEq, not_false_eq_true, or_false, true_and,
      Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, Sum.inl.injEq, Sum.inr.injEq,
      false_and, and_true]
    constructor
    · intro h hpair
      exact h ⟨congrArg Fin.val hpair.1, congrArg Fin.val hpair.2⟩
    · intro h hpair
      exact h ⟨Fin.ext hpair.1, Fin.ext hpair.2⟩
  · simp only [sec3MissingRel, ne_eq, reduceCtorEq, not_false_eq_true, false_or, true_and,
      Sum.isLeft_inr, Sum.isLeft_inl, Bool.false_eq_true, Sum.inr.injEq, Sum.inl.injEq,
      false_and, true_or]
    constructor
    · intro h hpair
      exact h ⟨congrArg Fin.val hpair.2, congrArg Fin.val hpair.1⟩
    · intro h hpair
      exact h ⟨Fin.ext hpair.2, Fin.ext hpair.1⟩
  · have h01 : (0 : Fin (n + 1)) ≠ ⟨1, Nat.succ_lt_succ hn1⟩ := by simp [Fin.ext_iff]
    simp only [sec3MissingRel, Sum.isLeft_inr, ne_eq, not_true_eq_false, reduceCtorEq, false_and,
      and_false, not_false_eq_true, Sum.inr.injEq, false_or, and_true]
    constructor
    · rintro ⟨_, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
      · exact Or.inl ⟨Fin.ext h0, Fin.ext h1⟩
      · exact Or.inr ⟨Fin.ext h1, Fin.ext h0⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by simp [h01], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨by simp [h01.symm], Or.inr ⟨rfl, rfl⟩⟩

/-- **Section 3 equality-at-`α = 1` witness (`main.tex` L646–651)**: for any `ℓ ≥ 3` and
`n ≥ 4 * ℓ + 6`, `sec3ConclusionMissingEdgeWitness n` satisfies `|V| = 2n + 1`,
`n < deg u₁ = deg u₂ = maxDupDegree G`, `B' = B`, `D' = D`, `D₁ = D₂ = B₁ = B₂ = ∅`, Claim 3.7,
both bounds of `main.tex` L642, and `S = 2 * n * (n + 1)`, while having `α = 1 ≠ 0`. -/
theorem sec3ConclusionMissingEdgeWitness_counterexample {ℓ n : ℕ} (hℓ : 3 ≤ ℓ)
    (hn : 4 * ℓ + 6 ≤ n) :
    let G := sec3ConclusionMissingEdgeWitness n
    let u₁ : Fin n ⊕ Fin (n + 1) := Sum.inr 0
    let u₂ : Fin n ⊕ Fin (n + 1) := Sum.inr ⟨1, by omega⟩
    let b := #(B G u₁ u₂)
    let b' := #(B' G u₁ u₂ ℓ)
    let d := #(D G u₁ u₂)
    let d' := #(D' G u₁ u₂ ℓ)
    let d1 := #(D1 G u₁ u₂ ℓ)
    let d2 := #(D2 G u₁ u₂ ℓ)
    let x1 := d' + d2
    let x2 := d1 + b
    let α := adjInd G u₁ u₂
    let S := ∑ v, G.degree v
    Fintype.card (Fin n ⊕ Fin (n + 1)) = 2 * n + 1 ∧
      u₁ ≠ u₂ ∧ G.degree u₁ = G.degree u₂ ∧ n < G.degree u₁ ∧ G.degree u₁ = maxDupDegree G ∧
      B' G u₁ u₂ ℓ = B G u₁ u₂ ∧ D' G u₁ u₂ ℓ = D G u₁ u₂ ∧
      D1 G u₁ u₂ ℓ = ∅ ∧ D2 G u₁ u₂ ℓ = ∅ ∧
      B1 G u₁ u₂ = ∅ ∧ B2 G u₁ u₂ = ∅ ∧
      (∀ t ∈ B' G u₁ u₂ ℓ, Disjoint (G.neighborFinset t) (B G u₁ u₂)) ∧
      (∀ v ∈ D' G u₁ u₂ ℓ, ∀ w ∈ D' G u₁ u₂ ℓ, ¬ G.Adj v w) ∧
      d1 + 2 * ℓ + d2 + (b - b') < d / 2 ∧
      d2 + 2 + 2 * ℓ < b / 2 ∧
      S = 2 * n * (n + 1) ∧
      α = 1 ∧
      2 * x2 * (x1 + 2) - 2 * α < S := by
  intro G u₁ u₂ b b' d d' d1 d2 x1 x2 α S
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₂ : Fin (n + 1) := ⟨2, by omega⟩
  have hdeg_base : ∀ v : Fin n ⊕ Fin (n + 1),
      (sec3ConclusionWitness n).degree v =
        G.degree v + (if v = Sum.inl i₀ ∨ v = Sum.inr j₂ then 1 else 0) := by
    intro v
    have hadj0 : (sec3ConclusionWitness n).Adj (Sum.inl i₀) (Sum.inr j₂) :=
      (sec3Witness_adj_iff hn1 _ _).mpr (Or.inl (by simp))
    have hnbr_eq : ∀ w,
        G.Adj v w ↔ (sec3ConclusionWitness n).Adj v w ∧
          ¬ (v = Sum.inl i₀ ∧ w = Sum.inr j₂) ∧ ¬ (v = Sum.inr j₂ ∧ w = Sum.inl i₀) := fun w ↦
      sec3MissingWitness_adj_iff hn2 v w
    by_cases hv1 : v = Sum.inl i₀
    · subst hv1
      have hmem : Sum.inr j₂ ∈ (sec3ConclusionWitness n).neighborFinset (Sum.inl i₀) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj0
      have hG_nbr : G.neighborFinset (Sum.inl i₀) =
          ((sec3ConclusionWitness n).neighborFinset (Sum.inl i₀)).erase (Sum.inr j₂) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, hnbr_eq w]
        constructor
        · rintro ⟨h, h1, _⟩; exact ⟨fun hw ↦ h1 ⟨trivial, hw⟩, h⟩
        · rintro ⟨hw, h⟩; exact ⟨h, fun ⟨_, hw'⟩ ↦ hw hw', fun ⟨hc, _⟩ ↦ by simp at hc⟩
      have hcard_pos : 0 < ((sec3ConclusionWitness n).neighborFinset (Sum.inl i₀)).card :=
        Finset.card_pos.mpr ⟨_, hmem⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree, hG_nbr, Finset.card_erase_of_mem hmem]
      simp only [true_or, ↓reduceIte]
      omega
    · by_cases hv2 : v = Sum.inr j₂
      · subst hv2
        have hmem : Sum.inl i₀ ∈ (sec3ConclusionWitness n).neighborFinset (Sum.inr j₂) :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj0.symm
        have hG_nbr : G.neighborFinset (Sum.inr j₂) =
            ((sec3ConclusionWitness n).neighborFinset (Sum.inr j₂)).erase (Sum.inl i₀) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, hnbr_eq w]
          constructor
          · rintro ⟨h, _, h2⟩; exact ⟨fun hw ↦ h2 ⟨trivial, hw⟩, h⟩
          · rintro ⟨hw, h⟩; exact ⟨h, fun ⟨hc, _⟩ ↦ by simp at hc, fun ⟨_, hw'⟩ ↦ hw hw'⟩
        have hcard_pos : 0 < ((sec3ConclusionWitness n).neighborFinset (Sum.inr j₂)).card :=
          Finset.card_pos.mpr ⟨_, hmem⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree, hG_nbr, Finset.card_erase_of_mem hmem]
        simp only [or_true, ↓reduceIte]
        omega
      · have hG_nbr : G.neighborFinset v = (sec3ConclusionWitness n).neighborFinset v := by
          ext w; simp only [SimpleGraph.mem_neighborFinset, hnbr_eq w]; tauto
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree, hG_nbr]
        simp only [hv1, hv2, or_self, ↓reduceIte]
        omega
  have hu1_not_end : u₁ ≠ Sum.inl i₀ ∧ u₁ ≠ Sum.inr j₂ := by
    simp [u₁, j₂, Fin.ext_iff]
  have hu2_not_end : u₂ ≠ Sum.inl i₀ ∧ u₂ ≠ Sum.inr j₂ := by
    simp [u₂, j₂, Fin.ext_iff]
  have hbase_props := sec3ConclusionWitness_counterexample (ℓ := ℓ) (n := n) hℓ hn
  dsimp only at hbase_props
  obtain ⟨hVcard, hu_ne, hbase_deg, hbase_nlt, _, _, _, _, _, _, _, _, _, _, _, _,
    hbase_S, _, _⟩ := hbase_props
  have hdeg_u1_eq : G.degree u₁ = (sec3ConclusionWitness n).degree u₁ := by
    have h := hdeg_base u₁
    simp [hu1_not_end.1, hu1_not_end.2] at h
    exact h.symm
  have hdeg_u2_eq : G.degree u₂ = (sec3ConclusionWitness n).degree u₂ := by
    have h := hdeg_base u₂
    simp [hu2_not_end.1, hu2_not_end.2] at h
    exact h.symm
  have hdeg_eq : G.degree u₁ = G.degree u₂ := hdeg_u1_eq.trans (hbase_deg.trans hdeg_u2_eq.symm)
  have hdeg_nlt : n < G.degree u₁ := hdeg_u1_eq ▸ hbase_nlt
  have hdeg_le_base : ∀ v : Fin n ⊕ Fin (n + 1),
      G.degree v ≤ (sec3ConclusionWitness n).degree v := by
    intro v; have h := hdeg_base v; split_ifs at h <;> omega
  have hbase_le_n1 : ∀ v : Fin n ⊕ Fin (n + 1), (sec3ConclusionWitness n).degree v ≤ n + 1 := by
    intro v
    rcases v with i | j
    · have hnbr : (sec3ConclusionWitness n).neighborFinset (Sum.inl i) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext w; rcases w with a | b <;>
          simp [SimpleGraph.mem_neighborFinset, sec3Witness_adj_iff hn1]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
    · by_cases h0 : j = 0
      · have hj_eq : Sum.inr j = u₁ := by simp [u₁, h0]
        rw [hj_eq, ← hdeg_u1_eq]
        have hnbr : G.neighborFinset u₁ ⊆
            insert u₂ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset, sec3MissingWitness_adj_iff hn2,
            sec3Witness_adj_iff hn1] at hw
          rcases w with a | b
          · simp
          · rcases hw.1 with h' | ⟨_, h'⟩ | ⟨h', _⟩
            · simp [u₁] at h'
            · simp only [Finset.mem_insert, u₂]; left; exact h'
            · exact absurd h' hu_ne
        calc G.degree u₁ = #(G.neighborFinset u₁) :=
              (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
          _ ≤ #(insert u₂ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)) :=
              Finset.card_le_card hnbr
          _ ≤ 1 + #(Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) := by
              have := Finset.card_insert_le u₂ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
              omega
          _ = n + 1 := by simp [Finset.card_map, Fintype.card_fin]; omega
      · by_cases h1 : j = ⟨1, by omega⟩
        · have hj_eq : Sum.inr j = u₂ := by simp [u₂, h1]
          rw [hj_eq, ← hdeg_u2_eq, ← hdeg_eq]
          have hnbr : G.neighborFinset u₁ ⊆
              insert u₂ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) := by
            intro w hw
            rw [SimpleGraph.mem_neighborFinset, sec3MissingWitness_adj_iff hn2,
              sec3Witness_adj_iff hn1] at hw
            rcases w with a | b
            · simp
            · rcases hw.1 with h' | ⟨_, h'⟩ | ⟨h', _⟩
              · simp [u₁] at h'
              · simp only [Finset.mem_insert, u₂]; left; exact h'
              · exact absurd h' hu_ne
          calc G.degree u₁ = #(G.neighborFinset u₁) :=
                (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
            _ ≤ #(insert u₂ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)) :=
                Finset.card_le_card hnbr
            _ ≤ 1 + #(Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) := by
                have := Finset.card_insert_le u₂ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
                omega
            _ = n + 1 := by simp [Finset.card_map, Fintype.card_fin]; omega
        · have hnbr : (sec3ConclusionWitness n).neighborFinset (Sum.inr j) =
              Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
            ext w; rcases w with a | b
            · simp [SimpleGraph.mem_neighborFinset, sec3Witness_adj_iff hn1]
            · simp only [SimpleGraph.mem_neighborFinset, sec3Witness_adj_iff hn1, Finset.mem_map,
                Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
              rintro (h | ⟨ha, _⟩ | ⟨hb, _⟩)
              · simp at h
              · exact h0 (Sum.inr.inj ha)
              · exact h1 (Sum.inr.inj hb)
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_map, Finset.card_univ,
            Fintype.card_fin]
          omega
  have hdeg_u1_val : G.degree u₁ = n + 1 := by
    have hle := (hdeg_le_base u₁).trans (hbase_le_n1 u₁)
    omega
  have hmaxDup : G.degree u₁ = maxDupDegree G := by
    have hne : (dupDegrees G).Nonempty := dupDegrees_nonempty hn1 hVcard
    have hmem : G.degree u₁ ∈ dupDegrees G := by
      rw [mem_dupDegrees_iff]
      refine ⟨by omega, ?_⟩
      have hsub : ({u₁, u₂} : Finset (Fin n ⊕ Fin (n + 1))) ⊆
          Finset.univ.filter fun v ↦ G.degree v = G.degree u₁ := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · simp
        · rw [Finset.mem_singleton.mp hv2]; simp [hdeg_eq]
      calc 2 = #({u₁, u₂} : Finset _) := (Finset.card_pair hu_ne).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hle : maxDupDegree G ≤ n + 1 := by
      rw [maxDupDegree_def, dite_eq_left_of_eq_true (eq_true hne)]
      refine Finset.max'_le _ _ _ fun k hk ↦ ?_
      have hk2 := (mem_dupDegrees_iff.mp hk).2
      have hpos : 0 < (Finset.univ.filter fun v : Fin n ⊕ Fin (n + 1) ↦ G.degree v = k).card := by
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      rw [← (Finset.mem_filter.mp hv).2]
      exact (hdeg_le_base v).trans (hbase_le_n1 v)
    have hge : G.degree u₁ ≤ maxDupDegree G := by
      rw [maxDupDegree_def, dite_eq_left_of_eq_true (eq_true hne)]
      exact Finset.le_max' _ _ hmem
    omega
  have hB_eq : B G u₁ u₂ = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v
    have h1 : G.Adj u₁ v ↔ (sec3ConclusionWitness n).Adj u₁ v := by
      rw [sec3MissingWitness_adj_iff hn2]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨hc, _⟩ ↦ hu1_not_end.1 hc,
        fun ⟨hc, _⟩ ↦ hu1_not_end.2 hc⟩⟩
    have h2 : G.Adj u₂ v ↔ (sec3ConclusionWitness n).Adj u₂ v := by
      rw [sec3MissingWitness_adj_iff hn2]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨hc, _⟩ ↦ hu2_not_end.1 hc,
        fun ⟨hc, _⟩ ↦ hu2_not_end.2 hc⟩⟩
    simp only [mem_B_iff, h1, h2]
    rcases v with i | j
    · simp [u₁, u₂, sec3Witness_adj_iff hn1]
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, iff_false, not_and, not_or]
      intro hv1 hv2
      refine ⟨?_, ?_⟩
      · intro hadj
        rcases (sec3Witness_adj_iff hn1 _ _).mp hadj with h | ⟨h0, heq⟩ | ⟨h0, _⟩
        · simp [u₁] at h
        · exact hv2 heq
        · exact absurd h0 (by simp [u₁])
      · intro hadj
        rcases (sec3Witness_adj_iff hn1 _ _).mp hadj with h | ⟨h0, _⟩ | ⟨h0, heq⟩
        · simp [u₂] at h
        · exact absurd h0 (by simp [u₂])
        · exact hv1 heq
  have hD_eq :
      D G u₁ u₂ = ((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩).erase u₁).erase u₂ := by
    ext v
    have h1 : G.Adj u₁ v ↔ (sec3ConclusionWitness n).Adj u₁ v := by
      rw [sec3MissingWitness_adj_iff hn2]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨hc, _⟩ ↦ hu1_not_end.1 hc,
        fun ⟨hc, _⟩ ↦ hu1_not_end.2 hc⟩⟩
    have h2 : G.Adj u₂ v ↔ (sec3ConclusionWitness n).Adj u₂ v := by
      rw [sec3MissingWitness_adj_iff hn2]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨hc, _⟩ ↦ hu2_not_end.1 hc,
        fun ⟨hc, _⟩ ↦ hu2_not_end.2 hc⟩⟩
    simp only [mem_D_iff, h1, h2]
    rcases v with i | j
    · simp [u₁, u₂, sec3Witness_adj_iff hn1]
    · simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inr.injEq, exists_eq_right, u₁, u₂]
      constructor
      · rintro ⟨hv1, hv2, _, _⟩; exact ⟨hv2, hv1, Finset.mem_univ j⟩
      · rintro ⟨hv2, hv1, _⟩
        refine ⟨hv1, hv2, ?_, ?_⟩
        · intro hadj
          rcases (sec3Witness_adj_iff hn1 _ _).mp hadj with h | ⟨_, heq⟩ | ⟨h0, _⟩
          · simp at h
          · exact hv2 heq
          · exact absurd h0 hu_ne
        · intro hadj
          rcases (sec3Witness_adj_iff hn1 _ _).mp hadj with h | ⟨h0, _⟩ | ⟨_, heq⟩
          · simp at h
          · exact absurd h0 hu_ne.symm
          · exact hv1 heq
  have hb_eq : b = n := by
    dsimp only [b]; rw [hB_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hd_eq : d = n - 1 := by
    dsimp only [d]; rw [hD_eq]
    have hu1_in : u₁ ∈ Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by simp [u₁]
    have hu2_in : u₂ ∈ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩).erase u₁ :=
      Finset.mem_erase.mpr ⟨hu_ne.symm, by simp [u₂]⟩
    rw [Finset.card_erase_of_mem hu2_in, Finset.card_erase_of_mem hu1_in, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hB'_eq : B' G u₁ u₂ ℓ = B G u₁ u₂ := by
    refine Finset.Subset.antisymm (B'_subset_B G u₁ u₂ ℓ) fun v hv ↦ ?_
    rw [mem_B'_iff]
    refine ⟨hv, ?_⟩
    have hv_left : ∃ i, v = Sum.inl i := by
      rw [hB_eq] at hv
      rcases Finset.mem_map.mp hv with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    rcases hv_left with ⟨i, rfl⟩
    have hsub : (D G u₁ u₂).erase (Sum.inr j₂) ⊆ G.neighborFinset (Sum.inl i) := fun w hw ↦ by
      rw [SimpleGraph.mem_neighborFinset, sec3MissingWitness_adj_iff hn2]
      have hw_ne := (Finset.mem_erase.mp hw).1
      rcases w with k | m
      · exfalso
        exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂)
          (hB_eq ▸ Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩) (Finset.mem_of_mem_erase hw)
      · exact ⟨(sec3Witness_adj_iff hn1 _ _).mpr (Or.inl (by simp)),
          fun ⟨_, hw'⟩ ↦ hw_ne hw', fun ⟨hc, _⟩ ↦ by simp at hc⟩
    have hle : d - 1 ≤ degOn G (D G u₁ u₂) (Sum.inl i) := by
      rw [degOn_def]
      have hsub2 : (D G u₁ u₂).erase (Sum.inr j₂) ⊆ G.neighborFinset (Sum.inl i) ∩ D G u₁ u₂ :=
        Finset.subset_inter hsub (Finset.erase_subset _ _)
      have hcard := Finset.card_le_card hsub2
      have h1 : d - 1 ≤ #((D G u₁ u₂).erase (Sum.inr j₂)) := Finset.pred_card_le_card_erase
      omega
    change d + 4 * ℓ ≤ 2 * degOn G (D G u₁ u₂) (Sum.inl i)
    omega
  have hD'_eq : D' G u₁ u₂ ℓ = D G u₁ u₂ := by
    refine Finset.Subset.antisymm (D'_subset_D G u₁ u₂ ℓ) fun w hw ↦ ?_
    rw [mem_D'_iff]
    refine ⟨hw, ?_⟩
    have hw_right : ∃ j : Fin (n + 1), w = Sum.inr j := by
      rcases w with i | j
      · exfalso
        exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂)
          (hB_eq ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩) hw
      · exact ⟨j, rfl⟩
    rcases hw_right with ⟨j, rfl⟩
    have hsub : (B G u₁ u₂).erase (Sum.inl i₀) ⊆ G.neighborFinset (Sum.inr j) := fun v hv ↦ by
      rw [SimpleGraph.mem_neighborFinset, sec3MissingWitness_adj_iff hn2]
      have hv_ne := (Finset.mem_erase.mp hv).1
      rw [hB_eq] at hv
      rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hv) with ⟨i, _, rfl⟩
      exact ⟨(sec3Witness_adj_iff hn1 _ _).mpr (Or.inl (by simp)),
        fun ⟨hc, _⟩ ↦ by simp at hc, fun ⟨_, hv'⟩ ↦ hv_ne hv'⟩
    have hle : b - 1 ≤ degOn G (B G u₁ u₂) (Sum.inr j) := by
      rw [degOn_def]
      have hsub2 : (B G u₁ u₂).erase (Sum.inl i₀) ⊆ G.neighborFinset (Sum.inr j) ∩ B G u₁ u₂ :=
        Finset.subset_inter hsub (Finset.erase_subset _ _)
      have hcard := Finset.card_le_card hsub2
      have h1 : b - 1 ≤ #((B G u₁ u₂).erase (Sum.inl i₀)) := Finset.pred_card_le_card_erase
      omega
    change b + 4 * ℓ ≤ 2 * degOn G (B G u₁ u₂) (Sum.inr j)
    omega
  have hD1_eq : D1 G u₁ u₂ ℓ = ∅ := by
    ext w
    simp only [mem_D1_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hwD, hwD', _⟩
    exact hwD' (hD'_eq.symm ▸ hwD)
  have hD2_eq : D2 G u₁ u₂ ℓ = ∅ := by
    ext w
    simp only [mem_D2_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hwD, hwD', _⟩
    exact hwD' (hD'_eq.symm ▸ hwD)
  have hB1_eq : B1 G u₁ u₂ = ∅ := by
    ext v
    simp only [mem_B1_iff, Finset.notMem_empty, iff_false, not_and, not_not]
    intro hv2 hv1
    rw [sec3MissingWitness_adj_iff hn2] at hv1 ⊢
    rcases v with i | j
    · refine ⟨(sec3Witness_adj_iff hn1 _ _).mpr (Or.inl (by simp [u₂])),
        fun ⟨hc, _⟩ ↦ hu2_not_end.1 hc, fun ⟨hc, _⟩ ↦ hu2_not_end.2 hc⟩
    · exfalso
      rcases (sec3Witness_adj_iff hn1 _ _).mp hv1.1 with h | ⟨_, heq⟩ | ⟨h0, _⟩
      · simp [u₁] at h
      · exact hv2 heq
      · exact absurd h0 hu_ne
  have hB2_eq : B2 G u₁ u₂ = ∅ := by
    rw [← B1_swap]
    ext v
    simp only [mem_B1_iff, Finset.notMem_empty, iff_false, not_and, not_not]
    intro hv1 hv2
    rw [sec3MissingWitness_adj_iff hn2] at hv2 ⊢
    rcases v with i | j
    · refine ⟨(sec3Witness_adj_iff hn1 _ _).mpr (Or.inl (by simp [u₁])),
        fun ⟨hc, _⟩ ↦ hu1_not_end.1 hc, fun ⟨hc, _⟩ ↦ hu1_not_end.2 hc⟩
    · exfalso
      rcases (sec3Witness_adj_iff hn1 _ _).mp hv2.1 with h | ⟨h0, _⟩ | ⟨_, heq⟩
      · simp [u₂] at h
      · exact absurd h0 hu_ne.symm
      · exact hv1 heq
  have hBB_disj : ∀ t ∈ B' G u₁ u₂ ℓ, Disjoint (G.neighborFinset t) (B G u₁ u₂) := by
    intro t ht
    rw [hB'_eq, hB_eq] at ht
    rw [hB_eq]
    rcases Finset.mem_map.mp ht with ⟨i, _, rfl⟩
    rw [Finset.disjoint_left]
    intro w hw hwB
    rcases Finset.mem_map.mp hwB with ⟨k, _, rfl⟩
    have hadj := ((sec3MissingWitness_adj_iff hn2 _ _).mp
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)).1
    rcases (sec3Witness_adj_iff hn1 _ _).mp hadj with h | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  have hDD_empty : ∀ v ∈ D' G u₁ u₂ ℓ, ∀ w ∈ D' G u₁ u₂ ℓ, ¬ G.Adj v w := by
    intro v hv w hw hadj
    rw [hD'_eq, hD_eq] at hv hw
    have hv_not2 : v ≠ u₂ := (Finset.mem_erase.mp hv).1
    have hv_not1 : v ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    rcases Finset.mem_map.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2 with
      ⟨jv, _, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2 with
      ⟨jw, _, rfl⟩
    have hadj0 := ((sec3MissingWitness_adj_iff hn2 _ _).mp hadj).1
    rcases (sec3Witness_adj_iff hn1 _ _).mp hadj0 with h | ⟨h, _⟩ | ⟨h, _⟩
    · simp at h
    · exact hv_not1 h
    · exact hv_not2 h
  have hS_eq : S = 2 * n * (n + 1) := by
    have hsum_rel : ∑ v : Fin n ⊕ Fin (n + 1), (sec3ConclusionWitness n).degree v =
        S + ∑ v : Fin n ⊕ Fin (n + 1),
          (if v = Sum.inl i₀ ∨ v = Sum.inr j₂ then 1 else 0) := by
      dsimp only [S]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ hdeg_base v
    have hsum_two : ∑ v : Fin n ⊕ Fin (n + 1),
        (if v = Sum.inl i₀ ∨ v = Sum.inr j₂ then 1 else 0) = 2 := by
      have h1 : Sum.inl i₀ ∈ (Finset.univ : Finset (Fin n ⊕ Fin (n + 1))) := Finset.mem_univ _
      have h2 : Sum.inr j₂ ∈ (Finset.univ : Finset (Fin n ⊕ Fin (n + 1))).erase (Sum.inl i₀) :=
        Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
      have hrest : ∑ v ∈ ((Finset.univ : Finset (Fin n ⊕ Fin (n + 1))).erase (Sum.inl i₀)).erase
          (Sum.inr j₂), (if v = Sum.inl i₀ ∨ v = Sum.inr j₂ then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hne2 : v ≠ Sum.inr j₂ := (Finset.mem_erase.mp hv).1
        have hne1 : v ≠ Sum.inl i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        simp [hne1, hne2]
      have ha := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin n ⊕ Fin (n + 1))))
        (f := fun v ↦ if v = Sum.inl i₀ ∨ v = Sum.inr j₂ then 1 else 0) h1
      have ha2 := Finset.add_sum_erase
        (s := (Finset.univ : Finset (Fin n ⊕ Fin (n + 1))).erase (Sum.inl i₀))
        (f := fun v ↦ if v = Sum.inl i₀ ∨ v = Sum.inr j₂ then 1 else 0) h2
      simp only [true_or, or_true, ↓reduceIte] at ha ha2
      omega
    omega
  have hα1 : α = 1 := by
    dsimp only [α]
    rw [adjInd_def]
    have hadj : G.Adj u₁ u₂ := (sec3MissingWitness_adj_iff hn2 _ _).mpr
      ⟨(sec3Witness_adj_iff hn1 _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        fun ⟨hc, _⟩ ↦ hu1_not_end.1 hc, fun ⟨hc, _⟩ ↦ hu1_not_end.2 hc⟩
    simp only [hadj, ↓reduceIte]
  have hb'_eq : b' = n := by dsimp only [b']; rw [hB'_eq]; exact hb_eq
  have hd'_eq : d' = n - 1 := by dsimp only [d']; rw [hD'_eq]; exact hd_eq
  have hd1_eq : d1 = 0 := by dsimp only [d1]; rw [hD1_eq, Finset.card_empty]
  have hd2_eq : d2 = 0 := by dsimp only [d2]; rw [hD2_eq, Finset.card_empty]
  have hx1_eq : x1 = n - 1 := by dsimp only [x1]; omega
  have hx2_eq : x2 = n := by dsimp only [x2]; omega
  have hprod : 2 * x2 * (x1 + 2) = 2 * n * (n + 1) := by
    rw [hx1_eq, hx2_eq, show n - 1 + 2 = n + 1 by omega]
  have hlt1 : d1 + 2 * ℓ + d2 + (b - b') < d / 2 := by
    dsimp only [d1, d2, b, b', d] at *
    rw [hd1_eq, hd2_eq, hb_eq, hb'_eq, hd_eq]
    omega
  have hlt2 : d2 + 2 + 2 * ℓ < b / 2 := by
    dsimp only [d2, b] at *
    rw [hd2_eq, hb_eq]
    omega
  have hlt3 : 2 * x2 * (x1 + 2) - 2 * α < S := by
    have h1 : 2 * x2 * (x1 + 2) = 2 * n * (n + 1) := hprod
    have h2 : α = 1 := hα1
    have h3 : S = 2 * n * (n + 1) := hS_eq
    change 2 * x2 * (x1 + 2) - 2 * α < S
    calc 2 * x2 * (x1 + 2) - 2 * α
        = 2 * n * (n + 1) - 2 * 1 := by rw [h1, h2]
      _ < 2 * n * (n + 1) := by
          have hnn : 2 ≤ 2 * n * (n + 1) := by nlinarith
          omega
      _ = S := h3.symm
  exact ⟨hVcard, hu_ne, hdeg_eq, hdeg_nlt, hmaxDup, hB'_eq, hD'_eq, hD1_eq, hD2_eq,
    hB1_eq, hB2_eq, hBB_disj, hDD_empty, hlt1, hlt2, hS_eq, hα1, hlt3⟩

end Sec3Witness

end Papers.arxiv_2605_03825
