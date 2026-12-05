module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamaan Attwa, Matías Azócar Carvajal,
   Simona Boyadzhiyska, Théo Pierron, Anusch Taraz, "The density of graphs with no $\ell$-path
   connecting equal-degree vertices: a short proof", arXiv:2605.09798,
   https://arxiv.org/abs/2605.09798. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2605_09798.Defs
public import Papers.arxiv_2605_09798.LargeVerticesPaths

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper Bound for Even-Length Equal-Degree Paths

Formalizes the even-length case $\ell = 2k$ ($k \ge 3$) of the upper bound on the number of edges
in an $n$-vertex simple graph containing no two distinct equal-degree vertices joined by a path
of length $2k$.

## Main declarations

* `Papers.arxiv_2605_09798.card_edgeFinset_le_of_not_hasEqualDegreePath_even`: proves that for
  `3 ≤ k`, any finite simple graph `G` with `¬ HasEqualDegreePath G (2 * k)` satisfies
  `4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 + (4 * k + 4) * Fintype.card V`.
* `Papers.arxiv_2605_09798.extremalEqualDegreePathEdges_even_le`: deduces the extremal upper
  bound `4 * extremalEqualDegreePathEdges (2 * k) n ≤ n ^ 2 + (4 * k + 4) * n` for `3 ≤ k`.

## Source correspondence

* Section 2.1 (`thm:asymptotic`, even-length case $\ell = 2k$ for $k \ge 3$):
  `card_edgeFinset_le_of_not_hasEqualDegreePath_even`, `extremalEqualDegreePathEdges_even_le`
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2605_09798

/-- For `3 ≤ k`, any finite simple graph `G` on `n = Fintype.card V` vertices containing no two
distinct equal-degree vertices joined by a path of length `2 * k` satisfies
`4 * G.edgeFinset.card ≤ n ^ 2 + (4 * k + 4) * n`. -/
theorem card_edgeFinset_le_of_not_hasEqualDegreePath_even
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hG : ¬ HasEqualDegreePath G (2 * k)) :
    4 * G.edgeFinset.card ≤
      Fintype.card V ^ 2 + (4 * k + 4) * Fintype.card V := by
  classical
  set n := Fintype.card V
  have hsum_eq : 2 * G.edgeFinset.card = ∑ v : V, G.degree v :=
    (sum_degrees_eq_twice_card_edges G).symm
  by_cases hn : n < k - 1
  · have hdeg_sum : ∑ v : V, G.degree v ≤ n * n := by
      calc ∑ v : V, G.degree v ≤ ∑ _v : V, n :=
            Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le
        _ = n * n := by simp [n]
    have hn_le : n ≤ 4 * k + 4 := by omega
    have hmul : n * n ≤ (4 * k + 4) * n := Nat.mul_le_mul_right n hn_le
    nlinarith
  · have hn_ge : k - 1 ≤ n := by omega
    obtain ⟨B, Δ, hB_card, hB_deg, hB_le, hΔ_le⟩ := exists_top_degree_subset G hn_ge
    have hΔ_le_n : Δ ≤ n := by
      have h1 : 1 ≤ k - 1 := by omega
      have h2 := hΔ_le h1
      omega
    by_cases hΔ : 2 * Δ < n + 2 * k + 2
    · set t := k - 1
      have hk_eq : k = t + 1 := by omega
      set m := (Finset.univ \ B).card
      have hm_eq : m + t = n := by
        have h1 : m = n - B.card := by
          dsimp [m, n]
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
        omega
      have hpart : ∑ v : V, G.degree v =
          (∑ v ∈ B, G.degree v) + (∑ v ∈ Finset.univ \ B, G.degree v) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ B), add_comm]
      have hB_sum : ∑ v ∈ B, G.degree v ≤ t * n := by
        calc ∑ v ∈ B, G.degree v ≤ ∑ _v ∈ B, n :=
              Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le
          _ = t * n := by simp [hB_card]
      have hcomp_sum : ∑ v ∈ Finset.univ \ B, G.degree v ≤ m * Δ := by
        calc ∑ v ∈ Finset.univ \ B, G.degree v ≤ ∑ _v ∈ Finset.univ \ B, Δ := by
              refine Finset.sum_le_sum fun v hv ↦ hB_le v ?_
              rw [Finset.mem_sdiff] at hv
              exact hv.2
          _ = m * Δ := by simp [m]
      have h2Δ : 2 * Δ ≤ m + 3 * t + 3 := by omega
      have hm2Δ : m * (2 * Δ) ≤ m * (m + 3 * t + 3) := Nat.mul_le_mul_left m h2Δ
      have h4G : 4 * G.edgeFinset.card ≤ 2 * t * (m + t) + m * (m + 3 * t + 3) := by
        rw [← hm_eq] at hB_sum
        nlinarith
      have halg : 2 * t * (m + t) + m * (m + 3 * t + 3) ≤
          (m + t) ^ 2 + (4 * (t + 1) + 4) * (m + t) := by
        nlinarith
      rw [← hm_eq, hk_eq]
      exact h4G.trans halg
    · have hΔ_big : n + 2 * k + 2 ≤ 2 * Δ := by omega
      have hinj : ∀ x y : V, x ∉ B → x ∉ (∅ : Finset V) → y ∉ B → y ∉ (∅ : Finset V) →
          x ≠ y → n - Δ + (k + 3) ≤ G.degree x → n - Δ + (k + 3) ≤ G.degree y →
          G.degree x ≠ G.degree y := by
        intro x y hxB _ hyB _ hxy hx_deg hy_deg hdeg_eq
        have hx_deg' : n + (k - 1) + 4 ≤ Δ + G.degree x := by omega
        have hy_deg' : n + (k - 1) + 4 ≤ Δ + G.degree y := by omega
        obtain ⟨p, hp, hlen⟩ := large_vertices_path_even G (by omega : 2 ≤ k - 1)
          (by omega : k - 1 ≤ k) hΔ_big B hB_card hB_deg x y hxy hxB hyB hx_deg' hy_deg'
        have hlen' : p.length = 2 * k := by omega
        exact hG ((hasEqualDegreePath_iff_degree G (2 * k)).mpr
          ⟨x, y, p, hxy, hdeg_eq, hp, hlen'⟩)
      have hbound := four_mul_card_edgeFinset_le_of_injOn_high G B ∅ Δ (k + 3)
        (by omega : 3 ≤ k + 3) hΔ_le_n hB_le hinj
      have hcoeff : 2 * (B.card + (∅ : Finset V).card + (k + 3)) = 4 * k + 4 := by
        simp only [Finset.card_empty]
        omega
      rw [hcoeff] at hbound
      exact hbound

/-- For `3 ≤ k` and any `n`, the extremal edge count `extremalEqualDegreePathEdges (2 * k) n`
satisfies `4 * extremalEqualDegreePathEdges (2 * k) n ≤ n ^ 2 + (4 * k + 4) * n`. -/
theorem extremalEqualDegreePathEdges_even_le {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    4 * extremalEqualDegreePathEdges (2 * k) n ≤ n ^ 2 + (4 * k + 4) * n := by
  obtain ⟨G, _, hG, hcard⟩ :=
    exists_graph_card_edgeFinset_eq_extremalEqualDegreePathEdges (by omega : 1 ≤ 2 * k) n
  rw [← hcard]
  simpa using card_edgeFinset_le_of_not_hasEqualDegreePath_even G hk hG

end Papers.arxiv_2605_09798
