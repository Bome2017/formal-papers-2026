module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianying Xie, "A linear upper bound for
   Berge saturation numbers", arXiv:2610.11409, https://arxiv.org/abs/2610.11409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Berge
public import PaperLib.Combinatorics.Hypergraph.BergeFamily

import PaperLib.Combinatorics.Hypergraph.BergeSaturation
import Papers.arxiv_2610_11409.RemainingCase

/-!
# Main Theorem: Linear Upper Bound for Berge Saturation Numbers

This module formalizes Theorem 1.2 of Tianying Xie's *A linear upper bound
for Berge saturation numbers* (`arXiv:2610.11409`): for every fixed integer `k ≥ 2` and every
finite simple graph `F ≠ ⊥`, the `k`-uniform Berge saturation number satisfies
`sat_k(n, Berge-F) = O(n)` as `n → ∞`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). It also records the singleton-family specialization of
Conjecture 1.1 (`\label{conj:family}`, `TauCeti.UniformHypergraph.BergeFamilySaturationConjecture`).

## Main declarations

- `Papers.arxiv_2610_11409.bergeSaturationNumber_isBigO`: `sat_k(n, Berge-F) = O(n)` for all
  `k ≥ 2` and finite simple graphs `F ≠ ⊥`.
- `Papers.arxiv_2610_11409.bergeFamilySaturationNumber_unique_isBigO`: singleton-family
  (`Unique ι`) linear upper bound matching `bergeFamilySaturationNumber`.
- `Papers.arxiv_2610_11409.bergeFamilySaturationNumber_fin_one_isBigO`: `Fin 1`-indexed
  singleton case of `TauCeti.UniformHypergraph.BergeFamilySaturationConjecture`.

## Source correspondence

- `A_linear_upper_bound_for_Berge_saturation_numbers.tex`
  (`arXiv:2610.11409`, Sections 1, 2, and 3.2):
  - `\label{thm:main}`: `Papers.arxiv_2610_11409.bergeSaturationNumber_isBigO`.
  - `\label{conj:family}` (single-graph specialization):
    `Papers.arxiv_2610_11409.bergeFamilySaturationNumber_unique_isBigO`,
    `Papers.arxiv_2610_11409.bergeFamilySaturationNumber_fin_one_isBigO`.

## Formalization Notes

None.
-/

public section

open TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2610_11409

private lemma enat_le_of_lt_coe_succ {a : ℕ∞} {k : ℕ} (h : a < ((k + 1 : ℕ) : ℕ∞)) :
    a ≤ (k : ℕ∞) := by
  rcases eq_or_ne a ⊤ with rfl | hne
  · exact absurd h (not_lt_of_ge le_top)
  · lift a to ℕ using hne
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp h))

private lemma induce_support_ne_bot {W : Type*} {F : SimpleGraph W} (hF : F ≠ ⊥) :
    F.induce F.support ≠ ⊥ := by
  intro hbot
  apply hF
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro huv
  have hadj : (F.induce F.support).Adj ⟨u, huv.mem_support_left⟩ ⟨v, huv.mem_support_right⟩ :=
    huv
  rw [hbot] at hadj
  exact hadj

/-- For every integer `k ≥ 2` and every finite simple graph `F` with at least one edge
(`F ≠ ⊥`), the `k`-uniform Berge saturation number satisfies `sat_k(n, Berge-F) = O(n)` as
`n → ∞`. -/
theorem bergeSaturationNumber_isBigO {k : ℕ} {W : Type*} [Finite W] (hk : 2 ≤ k)
    (F : SimpleGraph W) (hF : F ≠ ⊥) :
    (fun n ↦ (bergeSaturationNumber k n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  by_cases hk2 : k = 2
  · subst hk2
    exact bergeSaturationNumber_two_isBigO hF
  · have hk3 : 3 ≤ k := by omega
    by_cases hcyc : ∀ C : (F.induce F.support).ConnectedComponent, ¬ C.toSimpleGraph.IsAcyclic
    · rw [bergeSaturationNumber_isBigO_induce_support_iff k F]
      by_cases hβ : ((k + 1 : ℕ) : ℕ∞) ≤ (F.induce F.support).vertexCoverNum
      · exact bergeSaturationNumber_isBigO_of_vertexCoverNum_ge hk3 (F.induce F.support) hβ
      · have hβ_le : (F.induce F.support).vertexCoverNum ≤ (k : ℕ∞) :=
          enat_le_of_lt_coe_succ (not_le.mp hβ)
        exact bergeSaturationNumber_isBigO_of_remaining hk3 (F.induce F.support)
          (induce_support_ne_bot hF) hβ_le hcyc
    · push Not at hcyc
      obtain ⟨C, hC⟩ := hcyc
      exact bergeSaturationNumber_isBigO_of_exists_acyclic_support_component F C hC

/-- Singleton-family (`Unique ι`) linear upper bound: every `1`-graph family `F` with
`∀ i, F i ≠ ⊥` satisfies `sat_k(n, Berge-F) = O(n)` for `k ≥ 2`. -/
theorem bergeFamilySaturationNumber_unique_isBigO {k : ℕ} {ι : Type*} [Unique ι]
    {W : ι → Type*} [∀ i, Finite (W i)] (hk : 2 ≤ k) (F : ∀ i, SimpleGraph (W i))
    (hF : ∀ i, F i ≠ ⊥) :
    (fun n ↦ (bergeFamilySaturationNumber k n F : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  have heq : (fun n ↦ (bergeFamilySaturationNumber k n F : ℝ)) =
      (fun n ↦ (bergeSaturationNumber k n (F default) : ℝ)) := by
    funext n
    rw [bergeFamilySaturationNumber_unique_eq]
  rw [heq]
  exact bergeSaturationNumber_isBigO hk (F default) (hF default)

/-- For `k ≥ 2` and any `Fin 1`-indexed family `F` of finite simple graphs with `∀ i, F i ≠ ⊥`,
`sat_k(n, Berge-F) = O(n)` as `n → ∞`, proving the singleton-family case of
`TauCeti.UniformHypergraph.BergeFamilySaturationConjecture`. -/
theorem bergeFamilySaturationNumber_fin_one_isBigO {k : ℕ} {W : Fin 1 → Type*}
    [∀ i, Finite (W i)] (hk : 2 ≤ k) (F : ∀ i, SimpleGraph (W i)) (hF : ∀ i, F i ≠ ⊥) :
    (fun n ↦ (bergeFamilySaturationNumber k n F : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  have heq : (fun n ↦ (bergeFamilySaturationNumber k n F : ℝ)) =
      (fun n ↦ (bergeSaturationNumber k n (F 0) : ℝ)) := by
    funext n
    rw [bergeFamilySaturationNumber_fin_one_eq]
  rw [heq]
  exact bergeSaturationNumber_isBigO hk (F 0) (hF 0)

end Papers.arxiv_2610_11409
