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

public import Papers.arxiv_2605_03825.BetaGtNMissing

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (`β > n`): Claims 3.2 and 3.3 (`d > n^{0.9}` and Equal `D`-Degree in `B12`)

This module proves Claim 3.2 (`claim_lower_bound_D`) and Claim 3.3 (`claim_exists_eq_dD_B12`,
`exists_two_eq_maxDupDegD`), together with `eq_missing_B12_D`, `card_extra_missing_le`, and
`eq_original_extra_linear_term`.

## Main declarations

* `Papers.arxiv_2605_03825.claim_lower_bound_D`: Claim 3.2 (`n ^ (18 / 20) < #(D G u₁ u₂)`).
* `Papers.arxiv_2605_03825.claim_exists_eq_dD_B12`,
  `Papers.arxiv_2605_03825.exists_two_eq_maxDupDegD`: Claim 3.3 and maximum repeated
  `D`-degree `maxDupDegD`.
* `Papers.arxiv_2605_03825.eq_missing_B12_D`: missing-edge bound `eq: M[B12,D]`.
* `Papers.arxiv_2605_03825.card_extra_missing_le`,
  `Papers.arxiv_2605_03825.eq_original_extra_linear_term`: combined missing-edge budget
  `c^2 + n^2 - 29 ℓ n ≤ |M| ≤ n^2` and extra-missing-edge upper bound `≤ 29 ℓ n`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.03825`), Section 3:
* L244–300 (`claim: lower bound of D`): `claim_lower_bound_D`.
* L303–326 (`claim: v1 v2 in B12`): `claim_exists_eq_dD_B12`, `exists_two_eq_maxDupDegD`.
* L348–372 (`eq: M[B12,D]`, `eq: original extra linear term`): `eq_missing_B12_D`,
  `card_extra_missing_le`, `eq_original_extra_linear_term`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_03825

open Finset
open SimpleGraph (IsEqualDegreePathFree isEqualDegreePathFree_def)

/-! ### 1. Claim 3.2: Lower Bound `d > n^{0.9}` -/

section ClaimLowerBoundD

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper factoring the `r := (n : ℝ) ^ (1 / 20 : ℝ)` threshold facts from `hℓ` and `hn`. -/
private theorem threshold_rpow_facts_deg {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n) :
    let r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
    500 * (ℓ : ℝ) ≤ r ∧ (3 : ℝ) ≤ (ℓ : ℝ) ∧ 1500 ≤ r ∧ (n : ℝ) = r ^ 20 := by
  intro r
  have hr : 500 * (ℓ : ℝ) ≤ r := by
    have hpow : (500 * ℓ) ^ 20 ≤ n := by simpa [thresholdPoly_eq] using hn
    simpa [r] using nat_le_rpow_inv_twenty hpow
  have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hr1500 : (1500 : ℝ) ≤ r := by linarith
  have hn_eq : (n : ℝ) = r ^ 20 := by
    rw [show (n : ℝ) = (n : ℝ) ^ (((20 : ℕ) : ℝ) / 20) by norm_num, rpow_div_twenty_eq 20]
  exact ⟨hr, hℓr, hr1500, hn_eq⟩

/-- Helper for Claim 3.2: two distinct equal-degree vertices `x, y` with at least `0.2 n`
neighbors each inside `W` force `|M[W]| ≥ 0.004 n^2`. -/
private theorem missingOn_ge_of_two_high_deg_in {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {W : Finset V} {n ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hW : #W ≤ n) (hxy : x ≠ y) (hdeg : G.degree x = G.degree y)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hxW : (n : ℝ) / 5 ≤ (degOn G W x : ℝ)) (hyW : (n : ℝ) / 5 ≤ (degOn G W y : ℝ)) :
    (4 : ℝ) / 1000 * (n : ℝ) ^ 2 ≤ (#(missingOn G W) : ℝ) := by
  set A1 : Finset V := (G.neighborFinset x ∩ W).erase y
  set A2 : Finset V := (G.neighborFinset y ∩ W).erase x
  have hA1_sub : A1 ⊆ W := fun z hz ↦ (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)).2
  have hA2_sub : A2 ⊆ W := fun z hz ↦ (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)).2
  have hxA1 : x ∉ A1 := fun h ↦
    ((SimpleGraph.mem_neighborFinset _ _ _).mp
      (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).1).ne rfl
  have hyA1 : y ∉ A1 := Finset.notMem_erase y _
  have hxA2 : x ∉ A2 := Finset.notMem_erase x _
  have hyA2 : y ∉ A2 := fun h ↦
    ((SimpleGraph.mem_neighborFinset _ _ _).mp
      (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).1).ne rfl
  have hA1_card : (n : ℝ) / 5 - 1 ≤ (#A1 : ℝ) := by
    have h1 : degOn G W x - 1 ≤ #A1 := by
      rw [degOn_def]; exact Finset.pred_card_le_card_erase
    have h2 : (degOn G W x : ℝ) - 1 ≤ (#A1 : ℝ) := by
      by_cases h0 : degOn G W x = 0
      · have h0' : (degOn G W x : ℝ) = 0 := by exact_mod_cast h0
        linarith [Nat.cast_nonneg (α := ℝ) #A1]
      · have : degOn G W x ≤ #A1 + 1 := by omega
        have hcast : (degOn G W x : ℝ) ≤ (#A1 : ℝ) + 1 := by exact_mod_cast this
        linarith
    linarith
  have hA2_card : (n : ℝ) / 5 - 1 ≤ (#A2 : ℝ) := by
    have h1 : degOn G W y - 1 ≤ #A2 := by
      rw [degOn_def]; exact Finset.pred_card_le_card_erase
    have h2 : (degOn G W y : ℝ) - 1 ≤ (#A2 : ℝ) := by
      by_cases h0 : degOn G W y = 0
      · have h0' : (degOn G W y : ℝ) = 0 := by exact_mod_cast h0
        linarith [Nat.cast_nonneg (α := ℝ) #A2]
      · have : degOn G W y ≤ #A2 + 1 := by omega
        have hcast : (degOn G W y : ℝ) ≤ (#A2 : ℝ) + 1 := by exact_mod_cast this
        linarith
    linarith
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓr, hr1500, hn_eq⟩ := threshold_rpow_facts_deg hℓ hn
  have hfree' : IsEqualDegreePathFree G ((2 * ℓ - 1) + 2) := by
    convert hfree using 1; omega
  have hodd : Odd (2 * ℓ - 1) := ⟨ℓ - 1, by omega⟩
  have hk1 : 1 ≤ 2 * ℓ - 1 := by omega
  have hln_le : (ℓ : ℝ) * (n : ℝ) ≤ (1 : ℝ) / 500 * r ^ 21 := by
    rw [hn_eq]; nlinarith
  have hr21_le : r ^ 21 ≤ (n : ℝ) ^ 2 / 1500 := by
    have hr0 : 0 ≤ r := by linarith
    have hr1 : 1 ≤ r := by linarith
    have hr19 : 1500 ≤ r ^ 19 := by
      have h18 : (1 : ℝ) ≤ r ^ 18 := one_le_pow₀ hr1
      nlinarith
    have hr21_r40 : r ^ 21 * 1500 ≤ r ^ 20 * r ^ 20 := by
      calc r ^ 21 * 1500 ≤ r ^ 21 * r ^ 19 :=
            mul_le_mul_of_nonneg_left hr19 (pow_nonneg hr0 21)
        _ = r ^ 20 * r ^ 20 := by ring
    rw [← hn_eq] at hr21_r40
    nlinarith
  by_cases hcap : (n : ℝ) / 10 - 1 ≤ (#(A1 ∩ A2) : ℝ)
  · have hsub : A1 ∩ A2 ⊆ W := Finset.Subset.trans Finset.inter_subset_left hA1_sub
    have hI_free : (G.induce ((A1 ∩ A2 : Finset V) : Set V)).IsPathGraphFree (2 * ℓ - 1) := by
      refine isPathGraphFree_induce_of_common_nbrs hfree' hxy hdeg
        (fun h ↦ hxA1 (Finset.mem_inter.mp h).1) (fun h ↦ hyA1 (Finset.mem_inter.mp h).1) ?_
      intro s hs
      have hs1 := (Finset.mem_inter.mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hs).1)).1
      have hs2 := (Finset.mem_inter.mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hs).2)).1
      exact ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hs1,
        (SimpleGraph.mem_neighborFinset _ _ _).mp hs2⟩
    have hEG := two_mul_card_inducedEdgeFinset_le_of_isPathGraphFree G hk1 hI_free
    have hsum := card_inducedEdgeFinset_add_card_missingOn G (A1 ∩ A2)
    have hcard_le : #(A1 ∩ A2) ≤ n := le_trans (Finset.card_le_card hsub) hW
    have hmono : #(missingOn G (A1 ∩ A2)) ≤ #(missingOn G W) :=
      Finset.card_le_card (missingOn_subset_missingOn G hsub)
    have hch : (2 * (#(A1 ∩ A2)).choose 2 : ℝ) =
        (#(A1 ∩ A2) : ℝ) * ((#(A1 ∩ A2) : ℝ) - 1) := by
      have hnat : 2 * (#(A1 ∩ A2)).choose 2 = #(A1 ∩ A2) * (#(A1 ∩ A2) - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      by_cases h0 : #(A1 ∩ A2) = 0
      · simp [h0]
      · have h1 : 1 ≤ #(A1 ∩ A2) := Nat.pos_of_ne_zero h0
        have hcast : ((2 * (#(A1 ∩ A2)).choose 2 : ℕ) : ℝ) =
            ((#(A1 ∩ A2) * (#(A1 ∩ A2) - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast [Nat.cast_sub h1] at hcast
        exact hcast
    have hEG' : (2 * #(inducedEdgeFinset G (A1 ∩ A2)) : ℝ) ≤ 2 * (ℓ : ℝ) * (n : ℝ) := by
      have h1 : (2 * ℓ - 1 - 1) * #(A1 ∩ A2) ≤ (2 * ℓ) * n :=
        Nat.mul_le_mul (by omega) hcard_le
      have h2 : 2 * #(inducedEdgeFinset G (A1 ∩ A2)) ≤ 2 * ℓ * n := le_trans hEG h1
      exact_mod_cast h2
    have hsum' : (#(inducedEdgeFinset G (A1 ∩ A2)) : ℝ) + (#(missingOn G (A1 ∩ A2)) : ℝ) =
        ((#(A1 ∩ A2)).choose 2 : ℝ) := by exact_mod_cast hsum
    have hmono' : (#(missingOn G (A1 ∩ A2)) : ℝ) ≤ (#(missingOn G W) : ℝ) := by
      exact_mod_cast hmono
    have hn_ge : (1500 : ℝ) ^ 2 ≤ (n : ℝ) := by
      rw [hn_eq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr1500 20)
    have hquad : (4 : ℝ) / 1000 * (n : ℝ) ^ 2 ≤
        ((n : ℝ) / 10 - 1) * (((n : ℝ) / 10 - 1) - 1) / 2 - (ℓ : ℝ) * (n : ℝ) := by
      nlinarith
    have hcard_nn : (0 : ℝ) ≤ (#(A1 ∩ A2) : ℝ) := Nat.cast_nonneg _
    have hch_lb : ((n : ℝ) / 10 - 1) * (((n : ℝ) / 10 - 1) - 1) ≤
        (#(A1 ∩ A2) : ℝ) * ((#(A1 ∩ A2) : ℝ) - 1) := by nlinarith
    linarith
  · push Not at hcap
    have hdisj : Disjoint (A1 \ A2) (A2 \ A1) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_sdiff.mp hz2).1
    have h1_card : (n : ℝ) / 10 ≤ (#(A1 \ A2) : ℝ) := by
      have hnat : #(A1 \ A2) + #(A1 ∩ A2) = #A1 := Finset.card_sdiff_add_card_inter A1 A2
      have hcast : (#(A1 \ A2) : ℝ) + (#(A1 ∩ A2) : ℝ) = (#A1 : ℝ) := by exact_mod_cast hnat
      linarith
    have h2_card : (n : ℝ) / 10 ≤ (#(A2 \ A1) : ℝ) := by
      have hnat : #(A2 \ A1) + #(A2 ∩ A1) = #A2 := Finset.card_sdiff_add_card_inter A2 A1
      rw [Finset.inter_comm] at hnat
      have hcast : (#(A2 \ A1) : ℝ) + (#(A1 ∩ A2) : ℝ) = (#A2 : ℝ) := by exact_mod_cast hnat
      linarith
    have hB_free : (bipartiteGraph G (A1 \ A2) (A2 \ A1)).IsPathGraphFree (2 * ℓ - 1) := by
      refine isPathGraphFree_bipartite_of_nbrs hfree' hxy hdeg hdisj hodd
        (fun h ↦ hxA1 (Finset.mem_sdiff.mp h).1) (fun h ↦ hxA2 (Finset.mem_sdiff.mp h).1)
        (fun h ↦ hyA1 (Finset.mem_sdiff.mp h).1) (fun h ↦ hyA2 (Finset.mem_sdiff.mp h).1)
        (fun s hs ↦ (SimpleGraph.mem_neighborFinset _ _ _).mp
          (Finset.mem_inter.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hs).1)).1)
        (fun t ht ↦ (SimpleGraph.mem_neighborFinset _ _ _).mp
          (Finset.mem_inter.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp ht).1)).1)
    have hEG := two_mul_card_bipartiteEdgeFinset_le_of_isPathGraphFree G hdisj hk1 hB_free
    have hsum := card_bipartiteEdgeFinset_add_card_missingBetween G hdisj
    have hsub1 : A1 \ A2 ⊆ W := Finset.Subset.trans Finset.sdiff_subset hA1_sub
    have hsub2 : A2 \ A1 ⊆ W := Finset.Subset.trans Finset.sdiff_subset hA2_sub
    have hmono : #(missingBetween G (A1 \ A2) (A2 \ A1)) ≤ #(missingOn G W) :=
      Finset.card_le_card (missingBetween_subset_missingOn G hsub1 hsub2)
    have hcard_le : #(A1 \ A2) + #(A2 \ A1) ≤ 2 * n := by
      have c1 := le_trans (Finset.card_le_card hsub1) hW
      have c2 := le_trans (Finset.card_le_card hsub2) hW
      omega
    have hEG' : (#(bipartiteEdgeFinset G (A1 \ A2) (A2 \ A1)) : ℝ) ≤ 2 * (ℓ : ℝ) * (n : ℝ) := by
      have h1 : (2 * ℓ - 1 - 1) * (#(A1 \ A2) + #(A2 \ A1)) ≤ (2 * ℓ) * (2 * n) :=
        Nat.mul_le_mul (by omega) hcard_le
      have h2 : 2 * #(bipartiteEdgeFinset G (A1 \ A2) (A2 \ A1)) ≤ 2 * (2 * ℓ * n) := by
        calc 2 * #(bipartiteEdgeFinset G (A1 \ A2) (A2 \ A1)) ≤ (2 * ℓ) * (2 * n) :=
              le_trans hEG h1
          _ = 2 * (2 * ℓ * n) := by ring
      have h3 : #(bipartiteEdgeFinset G (A1 \ A2) (A2 \ A1)) ≤ 2 * ℓ * n := by omega
      exact_mod_cast h3
    have hsum' : (#(bipartiteEdgeFinset G (A1 \ A2) (A2 \ A1)) : ℝ) +
        (#(missingBetween G (A1 \ A2) (A2 \ A1)) : ℝ) =
        (#(A1 \ A2) : ℝ) * (#(A2 \ A1) : ℝ) := by exact_mod_cast hsum
    have hmono' : (#(missingBetween G (A1 \ A2) (A2 \ A1)) : ℝ) ≤ (#(missingOn G W) : ℝ) := by
      exact_mod_cast hmono
    have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hprod : (n : ℝ) / 10 * ((n : ℝ) / 10) ≤ (#(A1 \ A2) : ℝ) * (#(A2 \ A1) : ℝ) := by
      nlinarith
    linarith

/-- Helper for Claim 3.2: if a vertex subset `S` has `|S| ≤ n`, cut `≤ 3 r^38`, and at most 2
vertices of each degree `> 0.6 n`, then its degree sum is `≤ 0.85 n^2 + 60 r^38 + 3 n`. -/
private theorem sum_deg_le_of_no_three_eq_deg {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {r : ℝ}
    (hV : Fintype.card V = 2 * n + 1) (hr : (1500 : ℝ) ≤ r) (hn_eq : (n : ℝ) = r ^ 20)
    (hS : #S ≤ n) (hcut : (#(bipartiteEdgeFinset G S (Finset.univ \ S)) : ℝ) ≤ 3 * r ^ 38)
    (hno3 : ∀ k : ℕ, 6 * n / 10 < k → (S.filter fun v ↦ G.degree v = k).card ≤ 2) :
    (∑ v ∈ S, (G.degree v : ℝ)) ≤ (85 : ℝ) / 100 * (n : ℝ) ^ 2 + 60 * r ^ 38 + 3 * (n : ℝ) := by
  let S_hi : Finset V := S.filter fun v ↦ 11 * n / 10 < G.degree v
  let S_lo : Finset V := S \ S_hi
  have hcut_eq : #(bipartiteEdgeFinset G S (Finset.univ \ S)) =
      ∑ v ∈ S, degOn G (Finset.univ \ S) v :=
    card_bipartiteEdgeFinset_eq_sum_degOn G Finset.disjoint_sdiff
  have hhi_deg : ∀ v ∈ S_hi, (n : ℝ) / 10 ≤ (degOn G (Finset.univ \ S) v : ℝ) := by
    intro v hv
    have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
    have hgt : 11 * n / 10 < G.degree v := (Finset.mem_filter.mp hv).2
    have hsplit : degOn G S v + degOn G (Finset.univ \ S) v = G.degree v := by
      rw [degOn_def, degOn_def, ← Finset.card_union_of_disjoint]
      · rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset (Finset.subset_univ _),
          Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
      · exact Finset.disjoint_of_subset_right Finset.inter_subset_right
          (Finset.disjoint_of_subset_left Finset.inter_subset_right Finset.disjoint_sdiff)
    have hleS : degOn G S v ≤ n := le_trans (degOn_le_card G S v) hS
    have hdiv : 11 * n ≤ 10 * G.degree v := by omega
    have hcast1 : (11 * n : ℝ) ≤ 10 * (G.degree v : ℝ) := by exact_mod_cast hdiv
    have hcast2 : (degOn G S v : ℝ) + (degOn G (Finset.univ \ S) v : ℝ) = (G.degree v : ℝ) := by
      exact_mod_cast hsplit
    have hcast3 : (degOn G S v : ℝ) ≤ (n : ℝ) := by exact_mod_cast hleS
    linarith
  have hhi_card : (#S_hi : ℝ) ≤ 30 * r ^ 18 := by
    have hsub : ∑ v ∈ S_hi, (degOn G (Finset.univ \ S) v : ℝ) ≤
        ∑ v ∈ S, (degOn G (Finset.univ \ S) v : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    have hlb : (#S_hi : ℝ) * ((n : ℝ) / 10) ≤ ∑ v ∈ S_hi, (degOn G (Finset.univ \ S) v : ℝ) := by
      calc (#S_hi : ℝ) * ((n : ℝ) / 10)
          = ∑ _ ∈ S_hi, ((n : ℝ) / 10) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ S_hi, (degOn G (Finset.univ \ S) v : ℝ) := Finset.sum_le_sum hhi_deg
    have hcut' : ∑ v ∈ S, (degOn G (Finset.univ \ S) v : ℝ) ≤ 3 * r ^ 38 := by
      have : (∑ v ∈ S, degOn G (Finset.univ \ S) v : ℝ) =
          (#(bipartiteEdgeFinset G S (Finset.univ \ S)) : ℝ) := by exact_mod_cast hcut_eq.symm
      rw [← this] at hcut
      simpa using hcut
    have hmul : (#S_hi : ℝ) * (n : ℝ) ≤ 30 * r ^ 38 := by linarith
    have hpow38 : 30 * r ^ 38 = (30 * r ^ 18) * r ^ 20 := by ring
    have hr20_pos : (0 : ℝ) < r ^ 20 := pow_pos (by linarith) 20
    have hle : (#S_hi : ℝ) * r ^ 20 ≤ (30 * r ^ 18) * r ^ 20 := by
      calc (#S_hi : ℝ) * r ^ 20 = (#S_hi : ℝ) * (n : ℝ) := by rw [← hn_eq]
        _ ≤ 30 * r ^ 38 := hmul
        _ = (30 * r ^ 18) * r ^ 20 := hpow38
    exact le_of_mul_le_mul_right hle hr20_pos
  have hsum_hi : ∑ v ∈ S_hi, (G.degree v : ℝ) ≤ 60 * r ^ 38 := by
    calc ∑ v ∈ S_hi, (G.degree v : ℝ)
        ≤ ∑ _ ∈ S_hi, (2 * (n : ℝ)) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hlt := G.degree_lt_card_verts v
            rw [hV] at hlt
            have : G.degree v ≤ 2 * n := by omega
            exact_mod_cast this
      _ = (#S_hi : ℝ) * (2 * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (30 * r ^ 18) * (2 * r ^ 20) := by
            rw [hn_eq]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ r) 20]
      _ = 60 * r ^ 38 := by ring
  have hsum_lo_nat : ∑ v ∈ S_lo, G.degree v ≤
      (6 * n / 10) * #S_lo + 2 * ∑ k ∈ Finset.Ioc (6 * n / 10) (11 * n / 10), (k - 6 * n / 10) := by
    refine sum_le_of_card_fiber_le S_lo (fun v ↦ G.degree v) ?_ ?_
    · intro v hv
      have h := Finset.mem_sdiff.mp hv
      simp only [S_hi, Finset.mem_filter, not_and, not_lt] at h
      exact h.2 h.1
    · intro k hk _
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
        (hno3 k hk)
  rw [two_mul_sum_Ioc_sub] at hsum_lo_nat
  have hlo_card : #S_lo ≤ n := le_trans (Finset.card_le_card Finset.sdiff_subset) hS
  have hsum_lo : ∑ v ∈ S_lo, (G.degree v : ℝ) ≤ (85 : ℝ) / 100 * (n : ℝ) ^ 2 + 3 * (n : ℝ) := by
    have hcast : (∑ v ∈ S_lo, (G.degree v : ℝ)) ≤
        ((6 * n / 10 : ℕ) : ℝ) * (#S_lo : ℝ) +
        ((11 * n / 10 - 6 * n / 10 : ℕ) : ℝ) * (((11 * n / 10 - 6 * n / 10 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hsum_lo_nat
    have ht : ((6 * n / 10 : ℕ) : ℝ) ≤ (6 : ℝ) / 10 * (n : ℝ) := by
      have : 10 * (6 * n / 10) ≤ 6 * n := Nat.mul_div_le (6 * n) 10
      have : (10 : ℝ) * ((6 * n / 10 : ℕ) : ℝ) ≤ 6 * (n : ℝ) := by exact_mod_cast this
      linarith
    have hdiff : ((11 * n / 10 - 6 * n / 10 : ℕ) : ℝ) ≤ (5 : ℝ) / 10 * (n : ℝ) + 1 := by
      have h1 : 10 * (11 * n / 10) ≤ 11 * n := Nat.mul_div_le (11 * n) 10
      have h2 : 6 * n < 10 * (6 * n / 10 + 1) := by omega
      have h3 : 10 * (11 * n / 10 - 6 * n / 10) ≤ 5 * n + 10 := by omega
      have h4 : (10 : ℝ) * ((11 * n / 10 - 6 * n / 10 : ℕ) : ℝ) ≤ 5 * (n : ℝ) + 10 := by
        exact_mod_cast h3
      linarith
    have hlo_le : (#S_lo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo_card
    have hn_ge : (1500 : ℝ) ^ 2 ≤ (n : ℝ) := by
      rw [hn_eq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr 20)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlo_nn : (0 : ℝ) ≤ (#S_lo : ℝ) := Nat.cast_nonneg _
    have hd_nn : (0 : ℝ) ≤ ((11 * n / 10 - 6 * n / 10 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpart : S_lo ∪ S_hi = S := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  have hdisj : Disjoint S_lo S_hi := Finset.sdiff_disjoint
  rw [← hpart, Finset.sum_union hdisj]
  linarith

/-- Cut bound helper for `B1 G x y`: edges leaving `B1 G x y` total at most
`n + 8 ℓ n + n * |D G x y|`. -/
private theorem cut_bound_B1 {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hℓ : 1 ≤ ℓ) (hxy : x ≠ y)
    (hdegxy : G.degree x = G.degree y) (hβxy : n < G.degree x)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    #(bipartiteEdgeFinset G (B1 G x y) (Finset.univ \ B1 G x y)) ≤
      n + 8 * ℓ * n + n * #(D G x y) := by
  have hcross' := card_B_cross_edges_le hV hℓ hxy hdegxy hβxy hfree
  obtain ⟨_, _, _, _, _, hb1D', _⟩ := eq_using_c hV hxy hdegxy hβxy
  have hcov : bipartiteEdgeFinset G (B1 G x y) (Finset.univ \ B1 G x y) ⊆
      bipartiteEdgeFinset G (B1 G x y) {x} ∪
      bipartiteEdgeFinset G (B1 G x y) (B12 G x y) ∪
      bipartiteEdgeFinset G (B1 G x y) (B2 G x y) ∪
      bipartiteEdgeFinset G (B1 G x y) (D G x y) := by
    intro e he
    rw [mem_bipartiteEdgeFinset_iff] at he
    rcases he with ⟨heG, s, hs, t, ht, rfl⟩
    have hs_t : G.Adj s t := SimpleGraph.mem_edgeFinset.mp heG
    have ht_not : t ∉ B1 G x y := (Finset.mem_sdiff.mp ht).2
    by_cases htx : t = x
    · subst htx
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (mem_bipartiteEdgeFinset_iff.mpr ⟨heG, s, hs, t, Finset.mem_singleton_self _, rfl⟩)))
    by_cases hty : t = y
    · subst hty
      exact absurd hs_t.symm (mem_B1_iff.mp hs).2.2
    by_cases h1 : G.Adj x t <;> by_cases h2 : G.Adj y t
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_bipartiteEdgeFinset_iff.mpr ⟨heG, s, hs, t, mem_B12_iff.mpr ⟨h1, h2⟩, rfl⟩)))
    · exact absurd (mem_B1_iff.mpr ⟨hty, h1, h2⟩) ht_not
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_bipartiteEdgeFinset_iff.mpr ⟨heG, s, hs, t, mem_B2_iff.mpr ⟨htx, h2, h1⟩, rfl⟩))
    · exact Finset.mem_union_right _
        (mem_bipartiteEdgeFinset_iff.mpr ⟨heG, s, hs, t, mem_D_iff.mpr ⟨htx, hty, h1, h2⟩, rfl⟩)
  have hdisj_x : Disjoint (B1 G x y) ({x} : Finset V) := by
    rw [Finset.disjoint_singleton_right]
    exact fun h ↦ (mem_B1_iff.mp h).2.1.ne rfl
  have hdisj_D : Disjoint (B1 G x y) (D G x y) :=
    Finset.disjoint_of_subset_left
      (fun z hz ↦ mem_B_iff.mpr ⟨(mem_B1_iff.mp hz).2.1.ne.symm, (mem_B1_iff.mp hz).1,
        Or.inl (mem_B1_iff.mp hz).2.1⟩)
      (B_disjoint_D G x y)
  have c1 := card_bipartiteEdgeFinset_le_mul G hdisj_x
  have c4 := card_bipartiteEdgeFinset_le_mul G hdisj_D
  have hle := Finset.card_le_card hcov
  have cu := @Finset.card_union_le (Sym2 V) _
  have u1 := cu
    (bipartiteEdgeFinset G (B1 G x y) {x} ∪ bipartiteEdgeFinset G (B1 G x y) (B12 G x y) ∪
      bipartiteEdgeFinset G (B1 G x y) (B2 G x y))
    (bipartiteEdgeFinset G (B1 G x y) (D G x y))
  have u2 := cu
    (bipartiteEdgeFinset G (B1 G x y) {x} ∪ bipartiteEdgeFinset G (B1 G x y) (B12 G x y))
    (bipartiteEdgeFinset G (B1 G x y) (B2 G x y))
  have u3 := cu
    (bipartiteEdgeFinset G (B1 G x y) {x}) (bipartiteEdgeFinset G (B1 G x y) (B12 G x y))
  have hb1_le : #(B1 G x y) ≤ n := by omega
  have hmul : #(B1 G x y) * #(D G x y) ≤ n * #(D G x y) := Nat.mul_le_mul_right _ hb1_le
  simp only [Finset.card_singleton, mul_one] at c1
  omega

/-- Helper 1 for Claim 3.2: assuming `d ≤ r^18`, `|B1| ≥ n - r^19`. -/
private theorem claim_lower_bound_D_b1_ge {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hd_le : (#(D G u₁ u₂) : ℝ) ≤ ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 18) :
    let r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
    (n : ℝ) - r ^ 19 ≤ (#(B1 G u₁ u₂) : ℝ) ∧
      (4 : ℝ) * (n : ℝ) + (#(B1 G u₁ u₂) : ℝ) ^ 2 + 3 * r ^ 38 -
        (#(missingOn G (B1 G u₁ u₂)) : ℝ) - (#(missingOn G (B2 G u₁ u₂)) : ℝ) ≥
        (n : ℝ) ^ 2 + (n : ℝ) := by
  intro r
  obtain ⟨hr, hℓr, hr1500, hn_eq⟩ := threshold_rpow_facts_deg hℓ hn
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hr1 : (1 : ℝ) ≤ r := by linarith
  obtain ⟨hb12, _, hB, hBD, _, hb1D, _⟩ := eq_using_c hV hu_ne hdeg hβ
  have hcross := card_B_cross_edges_le hV (by omega) hu_ne hdeg hβ hfree
  have hpart := card_edgeFinset_le_partition G u₁ u₂
  have hD_ind : #(inducedEdgeFinset G (D G u₁ u₂)) ≤ (#(D G u₁ u₂)).choose 2 :=
    card_inducedEdgeFinset_le_choose_two G _
  have hBD_bip : #(bipartiteEdgeFinset G (B G u₁ u₂) (D G u₁ u₂)) ≤
      #(B G u₁ u₂) * #(D G u₁ u₂) :=
    card_bipartiteEdgeFinset_le_mul G (B_disjoint_D G u₁ u₂)
  have hD_edges : #(inducedEdgeFinset G (D G u₁ u₂)) +
      #(bipartiteEdgeFinset G (B G u₁ u₂) (D G u₁ u₂)) ≤ 2 * n * #(D G u₁ u₂) := by
    have hch : #(inducedEdgeFinset G (D G u₁ u₂)) ≤ #(D G u₁ u₂) * #(D G u₁ u₂) := by
      have h1 : (#(D G u₁ u₂)).choose 2 ≤ #(D G u₁ u₂) * #(D G u₁ u₂) := by
        rw [Nat.choose_two_right]
        exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      exact le_trans hD_ind h1
    have hsum : #(D G u₁ u₂) + #(B G u₁ u₂) ≤ 2 * n := by omega
    calc #(inducedEdgeFinset G (D G u₁ u₂)) +
          #(bipartiteEdgeFinset G (B G u₁ u₂) (D G u₁ u₂))
        ≤ #(D G u₁ u₂) * #(D G u₁ u₂) + #(B G u₁ u₂) * #(D G u₁ u₂) := Nat.add_le_add hch hBD_bip
      _ = (#(D G u₁ u₂) + #(B G u₁ u₂)) * #(D G u₁ u₂) := by ring
      _ ≤ (2 * n) * #(D G u₁ u₂) := Nat.mul_le_mul_right _ hsum
  have hdeg_le : G.degree u₁ ≤ 2 * n := by
    have := G.degree_lt_card_verts u₁; omega
  have hM1 := card_inducedEdgeFinset_add_card_missingOn G (B1 G u₁ u₂)
  have hM2 := card_inducedEdgeFinset_add_card_missingOn G (B2 G u₁ u₂)
  have hch_b1 : ((#(B1 G u₁ u₂)).choose 2 : ℝ) + ((#(B2 G u₁ u₂)).choose 2 : ℝ) ≤
      (#(B1 G u₁ u₂) : ℝ) ^ 2 := by
    rw [← hb12]
    have hnat : 2 * (#(B1 G u₁ u₂)).choose 2 ≤ #(B1 G u₁ u₂) * #(B1 G u₁ u₂) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hcast : (2 * (#(B1 G u₁ u₂)).choose 2 : ℝ) ≤ (#(B1 G u₁ u₂) : ℝ) ^ 2 := by
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hnat
    linarith
  have h8ln : (8 * ℓ * n : ℝ) ≤ r ^ 38 := by
    rw [hn_eq]
    have h1 : (8 * (ℓ : ℝ)) ≤ r := by linarith
    have h2 : r ^ 21 ≤ r ^ 38 := pow_le_pow_right₀ hr1 (by decide)
    nlinarith [pow_nonneg hr0 20]
  have hlb_eq : (n : ℝ) ^ 2 + (n : ℝ) ≤ 4 * (n : ℝ) + (#(B1 G u₁ u₂) : ℝ) ^ 2 + 3 * r ^ 38 -
      (#(missingOn G (B1 G u₁ u₂)) : ℝ) - (#(missingOn G (B2 G u₁ u₂)) : ℝ) := by
    have hE' : (n : ℝ) ^ 2 + (n : ℝ) ≤ (#G.edgeFinset : ℝ) := by exact_mod_cast hE
    have hpart' : (#G.edgeFinset : ℝ) ≤ (G.degree u₁ : ℝ) + (G.degree u₂ : ℝ) +
        (#(inducedEdgeFinset G (B1 G u₁ u₂)) : ℝ) + (#(inducedEdgeFinset G (B2 G u₁ u₂)) : ℝ) +
        (8 * ℓ * n : ℝ) + (2 * (n : ℝ) * (#(D G u₁ u₂) : ℝ)) := by
      have hnat : #G.edgeFinset ≤ G.degree u₁ + G.degree u₂ +
          #(inducedEdgeFinset G (B1 G u₁ u₂)) + #(inducedEdgeFinset G (B2 G u₁ u₂)) +
          8 * ℓ * n + 2 * n * #(D G u₁ u₂) := by omega
      exact_mod_cast hnat
    have hM1' : (#(inducedEdgeFinset G (B1 G u₁ u₂)) : ℝ) +
        (#(missingOn G (B1 G u₁ u₂)) : ℝ) = ((#(B1 G u₁ u₂)).choose 2 : ℝ) := by exact_mod_cast hM1
    have hM2' : (#(inducedEdgeFinset G (B2 G u₁ u₂)) : ℝ) +
        (#(missingOn G (B2 G u₁ u₂)) : ℝ) = ((#(B2 G u₁ u₂)).choose 2 : ℝ) := by exact_mod_cast hM2
    have h2nd : 2 * (n : ℝ) * (#(D G u₁ u₂) : ℝ) ≤ 2 * r ^ 38 := by
      rw [hn_eq]; nlinarith [pow_nonneg hr0 20]
    have hdeg' : (G.degree u₁ : ℝ) + (G.degree u₂ : ℝ) ≤ 4 * (n : ℝ) := by
      have : G.degree u₁ + G.degree u₂ ≤ 4 * n := by omega
      exact_mod_cast this
    linarith
  have hb1_ge : (n : ℝ) - r ^ 19 ≤ (#(B1 G u₁ u₂) : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hpos : (0 : ℝ) ≤ (#(B1 G u₁ u₂) : ℝ) := Nat.cast_nonneg _
    have hr_le_n : r ^ 19 ≤ (n : ℝ) := by
      rw [hn_eq]; exact pow_le_pow_right₀ hr1 (by decide)
    have hsq : (#(B1 G u₁ u₂) : ℝ) ^ 2 < ((n : ℝ) - r ^ 19) ^ 2 := by nlinarith
    have hr39_def : r ^ 39 = r * r ^ 38 := by ring
    have hr39 : r ^ 38 * 1500 ≤ r ^ 39 := by
      rw [hr39_def]; nlinarith [pow_nonneg hr0 38]
    have hr20_le : r ^ 20 ≤ r ^ 38 := pow_le_pow_right₀ hr1 (by decide)
    have hMnonneg1 : (0 : ℝ) ≤ (#(missingOn G (B1 G u₁ u₂)) : ℝ) := Nat.cast_nonneg _
    have hMnonneg2 : (0 : ℝ) ≤ (#(missingOn G (B2 G u₁ u₂)) : ℝ) := Nat.cast_nonneg _
    have hn_r19_20 : (n : ℝ) * r ^ 19 = r ^ 39 := by rw [hn_eq]; ring
    have hexp : ((n : ℝ) - r ^ 19) ^ 2 = (n : ℝ) ^ 2 - 2 * r ^ 39 + r ^ 38 := by
      calc ((n : ℝ) - r ^ 19) ^ 2 = (n : ℝ) ^ 2 - 2 * ((n : ℝ) * r ^ 19) + (r ^ 19) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 - 2 * r ^ 39 + r ^ 38 := by rw [hn_r19_20]; ring
    have hn_le_r38 : (n : ℝ) ≤ r ^ 38 := by rw [hn_eq]; exact hr20_le
    linarith
  exact ⟨hb1_ge, hlb_eq⟩

/-- Helper 2 for Claim 3.2: assuming `d ≤ r^18` and `|B1| ≥ n - r^19`, there exist 3 vertices of
the same degree `> 0.6 n` inside `B1` or `B2`. -/
private theorem claim_lower_bound_D_exists_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hd_le : (#(D G u₁ u₂) : ℝ) ≤ ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 18)
    (hb1_ge : (n : ℝ) - ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 19 ≤ (#(B1 G u₁ u₂) : ℝ)) :
    let Out : Finset V := Finset.univ \ (B1 G u₁ u₂ ∪ B2 G u₁ u₂)
    (#Out : ℝ) ≤ 2 * ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 19 + 1 ∧
      ∃ (S : Finset V), (S = B1 G u₁ u₂ ∨ S = B2 G u₁ u₂) ∧
        ∃ k : ℕ, 6 * n / 10 < k ∧ 3 ≤ (S.filter fun v ↦ G.degree v = k).card := by
  intro Out
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓr, hr1500, hn_eq⟩ := threshold_rpow_facts_deg hℓ hn
  have hr : 500 * (ℓ : ℝ) ≤ r := hr
  have hr1500 : (1500 : ℝ) ≤ r := hr1500
  have hn_eq : (n : ℝ) = r ^ 20 := hn_eq
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hr1 : (1 : ℝ) ≤ r := by linarith
  obtain ⟨hb12, _, _, _, _, _, _⟩ := eq_using_c hV hu_ne hdeg hβ
  have h8ln : (8 * ℓ * n : ℝ) ≤ r ^ 38 := by
    rw [hn_eq]
    have h1 : (8 * (ℓ : ℝ)) ≤ r := by linarith
    have h2 : r ^ 21 ≤ r ^ 38 := pow_le_pow_right₀ hr1 (by decide)
    nlinarith [pow_nonneg hr0 20]
  have hr20_38 : (n : ℝ) ≤ r ^ 38 := by rw [hn_eq]; exact pow_le_pow_right₀ hr1 (by decide)
  have hnd : (n : ℝ) * (#(D G u₁ u₂) : ℝ) ≤ r ^ 38 := by
    calc (n : ℝ) * (#(D G u₁ u₂) : ℝ) ≤ r ^ 20 * r ^ 18 := by
          rw [hn_eq]; exact mul_le_mul_of_nonneg_left hd_le (pow_nonneg hr0 20)
      _ = r ^ 38 := by ring
  have hcut1 : (#(bipartiteEdgeFinset G (B1 G u₁ u₂) (Finset.univ \ B1 G u₁ u₂)) : ℝ) ≤
      3 * r ^ 38 := by
    have h1 : (#(bipartiteEdgeFinset G (B1 G u₁ u₂) (Finset.univ \ B1 G u₁ u₂)) : ℝ) ≤
        (n : ℝ) + (8 * ℓ * n : ℝ) + (n : ℝ) * (#(D G u₁ u₂) : ℝ) := by
      exact_mod_cast cut_bound_B1 hV (by omega) hu_ne hdeg hβ hfree
    linarith
  have hcut2 : (#(bipartiteEdgeFinset G (B2 G u₁ u₂) (Finset.univ \ B2 G u₁ u₂)) : ℝ) ≤
      3 * r ^ 38 := by
    rw [← B1_swap]
    have h1 : (#(bipartiteEdgeFinset G (B1 G u₂ u₁) (Finset.univ \ B1 G u₂ u₁)) : ℝ) ≤
        (n : ℝ) + (8 * ℓ * n : ℝ) + (n : ℝ) * (#(D G u₂ u₁) : ℝ) := by
      exact_mod_cast cut_bound_B1 hV (by omega) hu_ne.symm hdeg.symm (hdeg ▸ hβ) hfree
    rw [D_swap G u₁ u₂] at h1
    linarith
  have hOut_card : (#Out : ℝ) ≤ 2 * r ^ 19 + 1 := by
    have hnat : #Out + (#(B1 G u₁ u₂) + #(B2 G u₁ u₂)) = 2 * n + 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (B1 G u₁ u₂ ∪ B2 G u₁ u₂))
      rw [Finset.card_union_of_disjoint (B1_disjoint_B2 G u₁ u₂), Finset.card_univ, hV] at h1
      exact h1
    have hcast : (#Out : ℝ) + (#(B1 G u₁ u₂) : ℝ) + (#(B2 G u₁ u₂) : ℝ) = 2 * (n : ℝ) + 1 := by
      have : (#Out + #(B1 G u₁ u₂) + #(B2 G u₁ u₂) : ℕ) = 2 * n + 1 := by omega
      exact_mod_cast this
    have hb2_ge : (n : ℝ) - r ^ 19 ≤ (#(B2 G u₁ u₂) : ℝ) := by rwa [← hb12]
    linarith
  refine ⟨hOut_card, ?_⟩
  by_contra hno
  push Not at hno
  have hno1 : ∀ k : ℕ, 6 * n / 10 < k →
      ((B1 G u₁ u₂).filter fun v ↦ G.degree v = k).card ≤ 2 := fun k hk ↦
    Nat.lt_succ_iff.mp (hno (B1 G u₁ u₂) (Or.inl rfl) k hk)
  have hno2 : ∀ k : ℕ, 6 * n / 10 < k →
      ((B2 G u₁ u₂).filter fun v ↦ G.degree v = k).card ≤ 2 := fun k hk ↦
    Nat.lt_succ_iff.mp (hno (B2 G u₁ u₂) (Or.inr rfl) k hk)
  have hs1 := sum_deg_le_of_no_three_eq_deg hV hr1500 hn_eq (by omega) hcut1 hno1
  have hs2 := sum_deg_le_of_no_three_eq_deg hV hr1500 hn_eq (by omega) hcut2 hno2
  have hsOut : ∑ v ∈ Out, (G.degree v : ℝ) ≤ (2 * r ^ 19 + 1) * (2 * (n : ℝ)) := by
    calc ∑ v ∈ Out, (G.degree v : ℝ)
        ≤ ∑ _ ∈ Out, (2 * (n : ℝ)) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hlt := G.degree_lt_card_verts v
            rw [hV] at hlt
            have : G.degree v ≤ 2 * n := by omega
            exact_mod_cast this
      _ = (#Out : ℝ) * (2 * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * r ^ 19 + 1) * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hOut_card (by positivity)
  have htot : ∑ v : V, (G.degree v : ℝ) =
      ∑ v ∈ B1 G u₁ u₂, (G.degree v : ℝ) + ∑ v ∈ B2 G u₁ u₂, (G.degree v : ℝ) +
      ∑ v ∈ Out, (G.degree v : ℝ) := by
    have hu : (B1 G u₁ u₂ ∪ B2 G u₁ u₂) ∪ Out = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [← hu, Finset.sum_union Finset.disjoint_sdiff,
      Finset.sum_union (B1_disjoint_B2 G u₁ u₂)]
  have hsum_ge : 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 : 2 * (n ^ 2 + n) ≤ ∑ v : V, G.degree v := by omega
    have h3 : ((2 * (n ^ 2 + n) : ℕ) : ℝ) ≤ ((∑ v : V, G.degree v : ℕ) : ℝ) := by
      exact_mod_cast h2
    have h4 : ((2 * (n ^ 2 + n) : ℕ) : ℝ) = 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; ring
    have h5 : ((∑ v : V, G.degree v : ℕ) : ℝ) = ∑ v : V, (G.degree v : ℝ) := Nat.cast_sum _ _
    linarith
  have hsOut' : ∑ v ∈ Out, (G.degree v : ℝ) ≤ 4 * r ^ 39 + 2 * (n : ℝ) := by
    have hcalc : (2 * r ^ 19 + 1) * (2 * (n : ℝ)) = 4 * r ^ 39 + 2 * (n : ℝ) := by
      calc (2 * r ^ 19 + 1) * (2 * (n : ℝ)) = 4 * (r ^ 19 * (n : ℝ)) + 2 * (n : ℝ) := by ring
        _ = 4 * (r ^ 19 * r ^ 20) + 2 * (n : ℝ) := by rw [hn_eq]
        _ = 4 * r ^ 39 + 2 * (n : ℝ) := by ring
    linarith
  have hn_sq_r : r ^ 20 * r ^ 20 = (n : ℝ) ^ 2 := by rw [← hn_eq, sq]
  have hr39_le : r ^ 39 ≤ (n : ℝ) ^ 2 / 1500 := by
    have hr19_le : r ^ 19 * 1500 ≤ r ^ 20 := by
      calc r ^ 19 * 1500 ≤ r ^ 19 * r := mul_le_mul_of_nonneg_left hr1500 (pow_nonneg hr0 19)
        _ = r ^ 20 := by ring
    have hmul := mul_le_mul_of_nonneg_left hr19_le (pow_nonneg hr0 20)
    have hpow : r ^ 20 * (r ^ 19 * 1500) = r ^ 39 * 1500 := by ring
    linarith
  have hr38_le : r ^ 38 ≤ (n : ℝ) ^ 2 / (1500 ^ 2) := by
    have h1 : r ^ 38 * 1500 ≤ r ^ 39 := by
      calc r ^ 38 * 1500 ≤ r ^ 38 * r := mul_le_mul_of_nonneg_left hr1500 (pow_nonneg hr0 38)
        _ = r ^ 39 := by ring
    linarith
  have hsum_ub : ∑ v : V, (G.degree v : ℝ) ≤
      (170 : ℝ) / 100 * (n : ℝ) ^ 2 + 120 * r ^ 38 + 6 * (n : ℝ) + 4 * r ^ 39 + 2 * (n : ℝ) := by
    linarith [htot, hs1, hs2, hsOut']
  have hn_ge_1500 : (1500 : ℝ) ≤ (n : ℝ) := by
    have hr_le : r ≤ r ^ 20 := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ 20 := pow_le_pow_right₀ hr1 (by decide : 1 ≤ 20)
    linarith only [hr1500, hn_eq, hr_le]
  have hn_le_nsq : 1500 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hn_ge_1500 (Nat.cast_nonneg n)
    simpa [sq] using hmul
  have hnsq_pos : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by linarith only [hn_ge_1500, hn_le_nsq]
  linarith only [hsum_ub, hsum_ge, hr39_le, hr38_le, hn_le_nsq, hnsq_pos]

/-- Claim 3.2 (`claim: lower bound of D`, L244–300): `d > n^{0.9}` (`n ^ (18 / 20)`). -/
theorem claim_lower_bound_D {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    (n : ℝ) ^ ((18 : ℝ) / 20) < (#(D G u₁ u₂) : ℝ) := by
  by_contra hd_le
  push Not at hd_le
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓr, hr1500, hn_eq⟩ := threshold_rpow_facts_deg hℓ hn
  have hr1500 : (1500 : ℝ) ≤ r := hr1500
  have hn_eq : (n : ℝ) = r ^ 20 := hn_eq
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hd_r : (#(D G u₁ u₂) : ℝ) ≤ r ^ 18 := by
    rw [show (18 : ℝ) / 20 = ((18 : ℕ) : ℝ) / 20 by norm_num, rpow_div_twenty_eq 18] at hd_le
    exact hd_le
  obtain ⟨hb1_ge, hlb_eq⟩ :=
    claim_lower_bound_D_b1_ge hV hE hℓ hn hu_ne hdeg hβ hfree hd_r
  obtain ⟨hOut_card, hex3⟩ :=
    claim_lower_bound_D_exists_three hV hE hℓ hn hu_ne hdeg hβ hfree hd_r hb1_ge
  obtain ⟨hb12, _, _, _, _, _, _⟩ := eq_using_c hV hu_ne hdeg hβ
  set Out : Finset V := Finset.univ \ (B1 G u₁ u₂ ∪ B2 G u₁ u₂)
  rcases hex3 with ⟨S, _, k, hk, hcard3⟩
  set F : Finset V := S.filter fun v ↦ G.degree v = k
  have h1lt : 1 < #F := by omega
  obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := Finset.one_lt_card.mp h1lt
  have hpos3 : 0 < #(F.erase v₁ |>.erase v₂) := by
    have h2 : v₂ ∈ F.erase v₁ := Finset.mem_erase.mpr ⟨h12.symm, hv₂⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hv₁]
    omega
  obtain ⟨v₃, hv₃'⟩ := Finset.card_pos.mp hpos3
  have hv₃ : v₃ ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₃')
  have h32 : v₃ ≠ v₂ := (Finset.mem_erase.mp hv₃').1
  have h31 : v₃ ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv₃')).1
  have hdeg_eq : ∀ v ∈ F, G.degree v = k := fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hsplit_deg : ∀ v ∈ F,
      (n : ℝ) / 5 ≤ (degOn G (B1 G u₁ u₂) v : ℝ) ∨
        (n : ℝ) / 5 ≤ (degOn G (B2 G u₁ u₂) v : ℝ) := by
    intro v hv
    have hsum : degOn G (B1 G u₁ u₂) v + degOn G (B2 G u₁ u₂) v + degOn G Out v = G.degree v := by
      have hdisj1 : Disjoint (G.neighborFinset v ∩ B1 G u₁ u₂) (G.neighborFinset v ∩ B2 G u₁ u₂) :=
        Finset.disjoint_of_subset_right Finset.inter_subset_right
          (Finset.disjoint_of_subset_left Finset.inter_subset_right (B1_disjoint_B2 G u₁ u₂))
      have hdisj2 : Disjoint (G.neighborFinset v ∩ (B1 G u₁ u₂ ∪ B2 G u₁ u₂))
          (G.neighborFinset v ∩ Out) :=
        Finset.disjoint_of_subset_right Finset.inter_subset_right
          (Finset.disjoint_of_subset_left Finset.inter_subset_right Finset.disjoint_sdiff)
      rw [degOn_def, degOn_def, degOn_def, ← Finset.card_union_of_disjoint hdisj1,
        ← Finset.inter_union_distrib_left, ← Finset.card_union_of_disjoint hdisj2,
        ← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset (Finset.subset_univ _),
        Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
    have hout_le : (degOn G Out v : ℝ) ≤ (#Out : ℝ) := by exact_mod_cast degOn_le_card G Out v
    have hdeg_ge : (6 : ℝ) / 10 * (n : ℝ) ≤ (G.degree v : ℝ) := by
      rw [hdeg_eq v hv]
      have : 6 * n < 10 * k := by omega
      have : (6 * n : ℝ) ≤ (10 * k : ℝ) := by exact_mod_cast (le_of_lt this)
      linarith
    have hsum' : (degOn G (B1 G u₁ u₂) v : ℝ) + (degOn G (B2 G u₁ u₂) v : ℝ) +
        (degOn G Out v : ℝ) = (G.degree v : ℝ) := by exact_mod_cast hsum
    have hr19_le : 2 * r ^ 19 + 1 ≤ (2 : ℝ) / 10 * (n : ℝ) := by
      rw [hn_eq]
      have h1 : r ^ 19 * 1500 ≤ r ^ 20 := by
        calc r ^ 19 * 1500 ≤ r ^ 19 * r := mul_le_mul_of_nonneg_left hr1500 (by positivity)
          _ = r ^ 20 := by ring
      have h2 : (1 : ℝ) ≤ r ^ 19 := one_le_pow₀ hr1
      linarith
    by_contra hboth
    push Not at hboth
    linarith
  have hM_big : (4 : ℝ) / 1000 * (n : ℝ) ^ 2 ≤
      (#(missingOn G (B1 G u₁ u₂)) : ℝ) + (#(missingOn G (B2 G u₁ u₂)) : ℝ) := by
    have hM1_nn : (0 : ℝ) ≤ (#(missingOn G (B1 G u₁ u₂)) : ℝ) := Nat.cast_nonneg _
    have hM2_nn : (0 : ℝ) ≤ (#(missingOn G (B2 G u₁ u₂)) : ℝ) := Nat.cast_nonneg _
    rcases hsplit_deg v₁ hv₁ with h1a | h1b <;>
      rcases hsplit_deg v₂ hv₂ with h2a | h2b <;>
      rcases hsplit_deg v₃ hv₃ with h3a | h3b
    · linarith [missingOn_ge_of_two_high_deg_in hℓ hn (by omega) h12
        ((hdeg_eq v₁ hv₁).trans (hdeg_eq v₂ hv₂).symm) hfree h1a h2a]
    · linarith [missingOn_ge_of_two_high_deg_in hℓ hn (by omega) h12
        ((hdeg_eq v₁ hv₁).trans (hdeg_eq v₂ hv₂).symm) hfree h1a h2a]
    · linarith [missingOn_ge_of_two_high_deg_in hℓ hn (by omega) h31.symm
        ((hdeg_eq v₁ hv₁).trans (hdeg_eq v₃ hv₃).symm) hfree h1a h3a]
    · linarith [missingOn_ge_of_two_high_deg_in hℓ hn (by omega) h32.symm
        ((hdeg_eq v₂ hv₂).trans (hdeg_eq v₃ hv₃).symm) hfree h2b h3b]
    · linarith [missingOn_ge_of_two_high_deg_in hℓ hn (by omega) h32.symm
        ((hdeg_eq v₂ hv₂).trans (hdeg_eq v₃ hv₃).symm) hfree h2a h3a]
    · linarith [missingOn_ge_of_two_high_deg_in hℓ hn (by omega) h31.symm
        ((hdeg_eq v₁ hv₁).trans (hdeg_eq v₃ hv₃).symm) hfree h1b h3b]
    · linarith [missingOn_ge_of_two_high_deg_in hℓ hn (by omega) h12
        ((hdeg_eq v₁ hv₁).trans (hdeg_eq v₂ hv₂).symm) hfree h1b h2b]
    · linarith [missingOn_ge_of_two_high_deg_in hℓ hn (by omega) h12
        ((hdeg_eq v₁ hv₁).trans (hdeg_eq v₂ hv₂).symm) hfree h1b h2b]
  have hb1_le : (#(B1 G u₁ u₂) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show #(B1 G u₁ u₂) ≤ n by omega)
  have hn_sq_r : r ^ 20 * r ^ 20 = (n : ℝ) ^ 2 := by rw [← hn_eq, sq]
  have hr38_le : 3 * r ^ 38 ≤ (1 : ℝ) / 1000 * (n : ℝ) ^ 2 := by
    have hr2_le : (3000 : ℝ) ≤ r ^ 2 := by
      have h := mul_le_mul hr1500 hr1500 (by norm_num) hr0
      linarith only [h, show r ^ 2 = r * r from sq r]
    have hmul := mul_le_mul_of_nonneg_right hr2_le (pow_nonneg hr0 38)
    have hpow : r ^ 2 * r ^ 38 = r ^ 20 * r ^ 20 := by ring
    linarith only [hmul, hpow, hn_sq_r]
  have hn_ge_4000 : (4000 : ℝ) ≤ (n : ℝ) := by
    have hr2_ge : (4000 : ℝ) ≤ r ^ 2 := by
      have h := mul_le_mul hr1500 hr1500 (by norm_num) hr0
      linarith only [h, show r ^ 2 = r * r from sq r]
    have hr_le : r ^ 2 ≤ r ^ 20 := pow_le_pow_right₀ hr1 (by decide : 2 ≤ 20)
    linarith only [hr2_ge, hr_le, hn_eq]
  have h4n_le : 4 * (n : ℝ) ≤ (1 : ℝ) / 1000 * (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hn_ge_4000 (Nat.cast_nonneg n)
    have hsq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := (sq _).symm
    linarith only [hmul, hsq]
  have hb1_sq : (#(B1 G u₁ u₂) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h0 : 0 ≤ (#(B1 G u₁ u₂) : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul hb1_le hb1_le h0 (Nat.cast_nonneg n)
    simpa [sq] using hmul
  have hlb_eq' : (4 : ℝ) * (n : ℝ) + (#(B1 G u₁ u₂) : ℝ) ^ 2 + 3 * r ^ 38 -
      (#(missingOn G (B1 G u₁ u₂)) : ℝ) - (#(missingOn G (B2 G u₁ u₂)) : ℝ) ≥
      (n : ℝ) ^ 2 + (n : ℝ) := hlb_eq
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnsq_pos : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by linarith only [hn_ge_4000, h4n_le]
  linarith only [hlb_eq', hM_big, hb1_sq, hr38_le, h4n_le, hn_nn, hnsq_pos]

end ClaimLowerBoundD

/-! ### 2. Claim 3.3, `eq: M[B12,D]`, and `eq: original extra linear term` -/

section ClaimExistsEqD

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Claim 3.3 (`claim: v1 v2 in B12`, L303–326): there exist two distinct vertices in `B12`
having the same number of neighbors in `D`. -/
theorem claim_exists_eq_dD_B12 {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    ∃ v₁ ∈ B12 G u₁ u₂, ∃ v₂ ∈ B12 G u₁ u₂,
      v₁ ≠ v₂ ∧ degOn G (D G u₁ u₂) v₁ = degOn G (D G u₁ u₂) v₂ := by
  by_contra hno
  push Not at hno
  obtain ⟨hb12, _, _, _, hB12_eq, hb1D, hβeq⟩ := eq_using_c hV hu_ne hdeg hβ
  have hd_lb := claim_lower_bound_D hV hE hℓ hn hu_ne hdeg hβ hfree
  set d : ℕ := #(D G u₁ u₂)
  set c : ℕ := G.degree u₁ - n - adjInd G u₁ u₂
  have hinj : Set.InjOn (degOn G (D G u₁ u₂)) (B12 G u₁ u₂ : Set V) := by
    intro a ha b hb hab
    by_contra hne
    exact hno a ha b hb hne hab
  have him_sub : (B12 G u₁ u₂).image (degOn G (D G u₁ u₂)) ⊆ Finset.range (d + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨v, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (degOn_le_card G _ v))
  have him_card : ((B12 G u₁ u₂).image (degOn G (D G u₁ u₂))).card = #(B12 G u₁ u₂) :=
    Finset.card_image_of_injOn hinj
  have hle_d1 : #(B12 G u₁ u₂) ≤ d + 1 := by
    rw [← him_card]
    simpa using Finset.card_le_card him_sub
  have hc0 : c = 0 := by omega
  have hB12_d1 : #(B12 G u₁ u₂) = d + 1 := by omega
  have him_eq : (B12 G u₁ u₂).image (degOn G (D G u₁ u₂)) = Finset.range (d + 1) :=
    Finset.eq_of_subset_of_card_le him_sub (by rw [him_card, hB12_d1, Finset.card_range])
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓr, hr1500, hn_eq⟩ := threshold_rpow_facts_deg hℓ hn
  have hd_r : r ^ 18 < (d : ℝ) := by
    rw [show (18 : ℝ) / 20 = ((18 : ℕ) : ℝ) / 20 by norm_num, rpow_div_twenty_eq 18] at hd_lb
    exact hd_lb
  have hd_ge2 : 2 ≤ d := by
    have h1 : (2 : ℝ) < r ^ 18 := by
      calc (2 : ℝ) < 1500 := by norm_num
        _ ≤ r := hr1500
        _ = r * 1 := by ring
        _ ≤ r * r ^ 17 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by linarith)
        _ = r ^ 18 := by ring
    have : (2 : ℝ) < (d : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hd_mem : d ∈ (B12 G u₁ u₂).image (degOn G (D G u₁ u₂)) := by
    rw [him_eq]; exact Finset.mem_range.mpr (by omega)
  have hd1_mem : d - 1 ∈ (B12 G u₁ u₂).image (degOn G (D G u₁ u₂)) := by
    rw [him_eq]; exact Finset.mem_range.mpr (by omega)
  rcases Finset.mem_image.mp hd_mem with ⟨w₀, hw₀, hdeg0⟩
  rcases Finset.mem_image.mp hd1_mem with ⟨w₁, hw₁, hdeg1⟩
  have hw01 : w₀ ≠ w₁ := fun h ↦ by subst h; omega
  have hw₀_all : ∀ x ∈ D G u₁ u₂, G.Adj w₀ x := by
    intro x hx
    have hsub : G.neighborFinset w₀ ∩ D G u₁ u₂ = D G u₁ u₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [← degOn_def, hdeg0])
    have hx' : x ∈ G.neighborFinset w₀ ∩ D G u₁ u₂ := by rwa [hsub]
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx').1
  have hw₁_one : ∀ x ∈ D G u₁ u₂, ∀ y ∈ D G u₁ u₂, x ≠ y → G.Adj w₁ x ∨ G.Adj w₁ y := by
    intro x hx y hy hxy
    by_contra hboth
    push Not at hboth
    have hsub : G.neighborFinset w₁ ∩ D G u₁ u₂ ⊆ ((D G u₁ u₂).erase x).erase y := by
      intro z hz
      have hzN := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hz).1
      have hzD := (Finset.mem_inter.mp hz).2
      exact Finset.mem_erase.mpr ⟨fun h ↦ hboth.2 (h ▸ hzN),
        Finset.mem_erase.mpr ⟨fun h ↦ hboth.1 (h ▸ hzN), hzD⟩⟩
    have hcard := Finset.card_le_card hsub
    have hy' : y ∈ (D G u₁ u₂).erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, ← degOn_def, hdeg1] at hcard
    omega
  have hD_free : (G.induce (D G u₁ u₂ : Set V)).IsPathGraphFree (2 * ℓ - 3) := by
    rw [isEqualDegreePathFree_def] at hfree
    rw [SimpleGraph.isPathGraphFree_iff_not_exists_isPath_length_eq]
    rintro ⟨a, b, p, hp, hlen⟩
    obtain ⟨q, hq, hqlen, hqsupp⟩ := exists_walk_in_graph_of_induce_walk p hp
    have hab : a.1 ≠ b.1 := by
      intro heq
      have hsub : a = b := Subtype.ext heq
      subst hsub
      cases p with
      | nil => simp at hlen; omega
      | cons hadj' p' =>
        have hnodup := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 p'.end_mem_support
    have hnotin_D : ∀ z ∈ B12 G u₁ u₂, z ∉ q.support := fun z hz hmem ↦ by
      have hzD := hqsupp z hmem
      have hzB : z ∈ B G u₁ u₂ := mem_B_iff.mpr ⟨(mem_B12_iff.mp hz).1.ne.symm,
        (mem_B12_iff.mp hz).2.ne.symm, Or.inl (mem_B12_iff.mp hz).1⟩
      exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) hzB hzD
    have hu_not_D : ∀ u : V, (u = u₁ ∨ u = u₂) → u ∉ q.support := fun u hu hmem ↦ by
      have huD := mem_D_iff.mp (hqsupp u hmem)
      rcases hu with rfl | rfl
      · exact huD.1 rfl
      · exact huD.2.1 rfl
    have hmk : ∀ v_a ∈ B12 G u₁ u₂, ∀ v_b ∈ B12 G u₁ u₂, v_a ≠ v_b →
        G.Adj v_a a.1 → G.Adj b.1 v_b → False := by
      intro va hva vb hvb hvab hvaa hbbv
      obtain ⟨q1, hq1, hq1len, hq1supp⟩ := extend_path_both_ends q hq hvaa hbbv hvab
        (hnotin_D va hva) (hnotin_D vb hvb)
      have hu1_not : u₁ ∉ q1.support := fun h ↦ by
        rcases hq1supp u₁ h with rfl | rfl | hq'
        · exact (mem_B12_iff.mp hva).1.ne rfl
        · exact (mem_B12_iff.mp hvb).1.ne rfl
        · exact hu_not_D u₁ (Or.inl rfl) hq'
      have hu2_not : u₂ ∉ q1.support := fun h ↦ by
        rcases hq1supp u₂ h with rfl | rfl | hq'
        · exact (mem_B12_iff.mp hva).2.ne rfl
        · exact (mem_B12_iff.mp hvb).2.ne rfl
        · exact hu_not_D u₂ (Or.inr rfl) hq'
      obtain ⟨q2, hq2, hq2len, _⟩ := extend_path_both_ends q1 hq1 (mem_B12_iff.mp hva).1
        (mem_B12_iff.mp hvb).2.symm hu_ne hu1_not hu2_not
      exact hfree hu_ne hdeg q2 hq2 (by omega)
    rcases hw₁_one a.1 a.2 b.1 b.2 hab with h1a | h1b
    · exact hmk w₁ hw₁ w₀ hw₀ hw01.symm h1a (hw₀_all b.1 b.2).symm
    · exact hmk w₀ hw₀ w₁ hw₁ hw01 (hw₀_all a.1 a.2) h1b.symm
  have hEG_D := two_mul_card_inducedEdgeFinset_le_of_isPathGraphFree G (by omega) hD_free
  have hD_ind_le : #(inducedEdgeFinset G (D G u₁ u₂)) ≤ 2 * ℓ * n := by
    have h1 : (2 * ℓ - 3 - 1) * d ≤ (2 * ℓ) * (2 * n) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 * #(inducedEdgeFinset G (D G u₁ u₂)) ≤ 2 * (2 * ℓ * n) := by
      calc 2 * #(inducedEdgeFinset G (D G u₁ u₂)) ≤ (2 * ℓ - 3 - 1) * #(D G u₁ u₂) := hEG_D
        _ = (2 * ℓ - 3 - 1) * d := rfl
        _ ≤ (2 * ℓ) * (2 * n) := h1
        _ = 2 * (2 * ℓ * n) := by ring
    omega
  have hB12_D : 2 * #(bipartiteEdgeFinset G (B12 G u₁ u₂) (D G u₁ u₂)) = d * (d + 1) := by
    have hdisj : Disjoint (B12 G u₁ u₂) (D G u₁ u₂) :=
      Finset.disjoint_of_subset_left (fun _ hz ↦ mem_B_iff.mpr ⟨(mem_B12_iff.mp hz).1.ne.symm,
        (mem_B12_iff.mp hz).2.ne.symm, Or.inl (mem_B12_iff.mp hz).1⟩)
        (B_disjoint_D G u₁ u₂)
    rw [card_bipartiteEdgeFinset_eq_sum_degOn G hdisj]
    have hsum : ∑ v ∈ B12 G u₁ u₂, degOn G (D G u₁ u₂) v = ∑ k ∈ Finset.range (d + 1), k := by
      rw [← him_eq, Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
    rw [hsum, mul_comm, Finset.sum_range_id_mul_two]
    simp only [Nat.add_sub_cancel]
    ring
  have hBD_split : #(bipartiteEdgeFinset G (B G u₁ u₂) (D G u₁ u₂)) ≤
      #(bipartiteEdgeFinset G (B12 G u₁ u₂) (D G u₁ u₂)) +
      #(bipartiteEdgeFinset G (B1 G u₁ u₂) (D G u₁ u₂)) +
      #(bipartiteEdgeFinset G (B2 G u₁ u₂) (D G u₁ u₂)) := by
    have hcov : bipartiteEdgeFinset G (B G u₁ u₂) (D G u₁ u₂) ⊆
        bipartiteEdgeFinset G (B12 G u₁ u₂) (D G u₁ u₂) ∪
        bipartiteEdgeFinset G (B1 G u₁ u₂) (D G u₁ u₂) ∪
        bipartiteEdgeFinset G (B2 G u₁ u₂) (D G u₁ u₂) := by
      intro e he
      rw [mem_bipartiteEdgeFinset_iff] at he
      rcases he with ⟨heG, s, hs, t, ht, rfl⟩
      by_cases h1 : G.Adj u₁ s <;> by_cases h2 : G.Adj u₂ s
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_bipartiteEdgeFinset_iff.mpr ⟨heG, s, mem_B12_iff.mpr ⟨h1, h2⟩, t, ht, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_bipartiteEdgeFinset_iff.mpr ⟨heG, s, mem_B1_iff.mpr ⟨(mem_B_iff.mp hs).2.1, h1, h2⟩,
            t, ht, rfl⟩))
      · exact Finset.mem_union_right _
          (mem_bipartiteEdgeFinset_iff.mpr ⟨heG, s, mem_B2_iff.mpr ⟨(mem_B_iff.mp hs).1, h2, h1⟩,
            t, ht, rfl⟩)
      · exact absurd (mem_B_iff.mp hs).2.2 (not_or.mpr ⟨h1, h2⟩)
    have hle := Finset.card_le_card hcov
    have cu := @Finset.card_union_le (Sym2 V) _
    have u1 := cu
      (bipartiteEdgeFinset G (B12 G u₁ u₂) (D G u₁ u₂) ∪
        bipartiteEdgeFinset G (B1 G u₁ u₂) (D G u₁ u₂))
      (bipartiteEdgeFinset G (B2 G u₁ u₂) (D G u₁ u₂))
    have u2 := cu
      (bipartiteEdgeFinset G (B12 G u₁ u₂) (D G u₁ u₂))
      (bipartiteEdgeFinset G (B1 G u₁ u₂) (D G u₁ u₂))
    omega
  have hB1_D_le : #(bipartiteEdgeFinset G (B1 G u₁ u₂) (D G u₁ u₂)) ≤ #(B1 G u₁ u₂) * d :=
    card_bipartiteEdgeFinset_le_mul G (Finset.disjoint_of_subset_left
      (fun _ hz ↦ mem_B_iff.mpr ⟨(mem_B1_iff.mp hz).2.1.ne.symm, (mem_B1_iff.mp hz).1,
        Or.inl (mem_B1_iff.mp hz).2.1⟩) (B_disjoint_D G u₁ u₂))
  have hB2_D_le : #(bipartiteEdgeFinset G (B2 G u₁ u₂) (D G u₁ u₂)) ≤ #(B2 G u₁ u₂) * d :=
    card_bipartiteEdgeFinset_le_mul G (Finset.disjoint_of_subset_left
      (fun _ hz ↦ mem_B_iff.mpr ⟨(mem_B2_iff.mp hz).1, (mem_B2_iff.mp hz).2.1.ne.symm,
        Or.inr (mem_B2_iff.mp hz).2.1⟩) (B_disjoint_D G u₁ u₂))
  have hcross := card_B_cross_edges_le hV (by omega) hu_ne hdeg hβ hfree
  have hpart := card_edgeFinset_le_partition G u₁ u₂
  have hB1_ind := card_inducedEdgeFinset_le_choose_two G (B1 G u₁ u₂)
  have hB2_ind := card_inducedEdgeFinset_le_choose_two G (B2 G u₁ u₂)
  have hdeg_le : G.degree u₁ ≤ 2 * n := by
    have := G.degree_lt_card_verts u₁; omega
  have hch_b1 : 2 * (#(B1 G u₁ u₂)).choose 2 ≤ #(B1 G u₁ u₂) * #(B1 G u₁ u₂) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2E : 2 * (n ^ 2 + n) ≤ 8 * n + 2 * (#(B1 G u₁ u₂) * #(B1 G u₁ u₂)) +
      20 * ℓ * n + d * (d + 1) + 4 * #(B1 G u₁ u₂) * d := by
    have hch_b2 : 2 * (#(B2 G u₁ u₂)).choose 2 ≤ #(B1 G u₁ u₂) * #(B1 G u₁ u₂) := by
      rwa [← hb12]
    have h2B2D : 2 * #(bipartiteEdgeFinset G (B2 G u₁ u₂) (D G u₁ u₂)) ≤
        2 * (#(B1 G u₁ u₂) * d) := by
      rw [← hb12] at hB2_D_le
      exact Nat.mul_le_mul_left 2 hB2_D_le
    have h4 : 4 * #(B1 G u₁ u₂) * d = 2 * (#(B1 G u₁ u₂) * d) + 2 * (#(B1 G u₁ u₂) * d) := by
      ring
    have h20 : 2 * (8 * ℓ * n + 2 * ℓ * n) = 20 * ℓ * n := by ring
    omega
  have h2E' : (2 * ((n : ℝ) ^ 2 + (n : ℝ))) ≤
      8 * (n : ℝ) + 2 * (#(B1 G u₁ u₂) : ℝ) ^ 2 + 20 * (ℓ : ℝ) * (n : ℝ) +
      (d : ℝ) * ((d : ℝ) + 1) + 4 * (#(B1 G u₁ u₂) : ℝ) * (d : ℝ) := by
    have hcast : ((2 * (n ^ 2 + n) : ℕ) : ℝ) ≤
        ((8 * n + 2 * (#(B1 G u₁ u₂) * #(B1 G u₁ u₂)) +
          20 * ℓ * n + d * (d + 1) + 4 * #(B1 G u₁ u₂) * d : ℕ) : ℝ) := by
      exact_mod_cast h2E
    push_cast at hcast
    linarith
  have hb1_eq : (#(B1 G u₁ u₂) : ℝ) = (n : ℝ) - (d : ℝ) - 1 := by
    have h1 : #(B1 G u₁ u₂) + d + 1 = n := by omega
    have h2 : (#(B1 G u₁ u₂) : ℝ) + (d : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
    linarith
  rw [hb1_eq] at h2E'
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show d ≤ n by omega)
  have hd2_le : (d : ℝ) ^ 2 ≤ (20 * (ℓ : ℝ) + 10) * (n : ℝ) := by nlinarith
  have hd2_gt : r ^ 36 < (d : ℝ) ^ 2 := by
    calc r ^ 36 = (r ^ 18) ^ 2 := by ring
      _ < (d : ℝ) ^ 2 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ r) 18]
  have hr21 : (20 * (ℓ : ℝ) + 10) * (n : ℝ) ≤ r ^ 21 := by
    rw [hn_eq]
    have : 20 * (ℓ : ℝ) + 10 ≤ r := by linarith
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ r) 20]
  have hr21_36 : r ^ 21 ≤ r ^ 36 := by
    have : (1 : ℝ) ≤ r ^ 15 := one_le_pow₀ (by linarith)
    calc r ^ 21 = r ^ 21 * 1 := by ring
      _ ≤ r ^ 21 * r ^ 15 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = r ^ 36 := by ring
  linarith

/-- Existence of two distinct `v₁, v₂ ∈ B12` achieving `maxDupDegD G u₁ u₂`, together with
uniqueness of `D`-degrees strictly above `maxDupDegD G u₁ u₂`. -/
theorem exists_two_eq_maxDupDegD {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    maxDupDegD G u₁ u₂ ≤ #(D G u₁ u₂) ∧
      (∃ v₁ ∈ B12 G u₁ u₂, ∃ v₂ ∈ B12 G u₁ u₂,
        v₁ ≠ v₂ ∧ degOn G (D G u₁ u₂) v₁ = maxDupDegD G u₁ u₂ ∧
        degOn G (D G u₁ u₂) v₂ = maxDupDegD G u₁ u₂) ∧
      ∀ k : ℕ, maxDupDegD G u₁ u₂ < k →
        ((B12 G u₁ u₂).filter fun v ↦ degOn G (D G u₁ u₂) v = k).card ≤ 1 := by
  obtain ⟨w₁, hw₁, w₂, hw₂, hw12, hweq⟩ :=
    claim_exists_eq_dD_B12 hV hE hℓ hn hu_ne hdeg hβ hfree
  have hne : (dupDegsD G u₁ u₂).Nonempty := by
    refine ⟨degOn G (D G u₁ u₂) w₁, mem_dupDegsD_iff.mpr ⟨degOn_le_card G _ w₁, ?_⟩⟩
    have hsub : {w₁, w₂} ⊆ (B12 G u₁ u₂).filter fun v ↦
        degOn G (D G u₁ u₂) v = degOn G (D G u₁ u₂) w₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨hw₁, rfl⟩
      · rw [Finset.mem_singleton] at hx; subst hx
        exact Finset.mem_filter.mpr ⟨hw₂, hweq.symm⟩
    have h2 := Finset.card_le_card hsub
    rwa [Finset.card_pair hw12] at h2
  have hmax_mem : maxDupDegD G u₁ u₂ ∈ dupDegsD G u₁ u₂ := by
    rw [maxDupDegD_def, dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.max'_mem _ hne
  obtain ⟨hle_d, hcard2⟩ := mem_dupDegsD_iff.mp hmax_mem
  have h1lt : 1 < ((B12 G u₁ u₂).filter fun v ↦
      degOn G (D G u₁ u₂) v = maxDupDegD G u₁ u₂).card := by omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp h1lt
  refine ⟨hle_d, ⟨v₁, (Finset.mem_filter.mp hv₁).1, v₂, (Finset.mem_filter.mp hv₂).1, hv12,
    (Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2⟩, ?_⟩
  intro k hk
  by_contra hnot
  by_cases hkd : k ≤ #(D G u₁ u₂)
  · have hmem : k ∈ dupDegsD G u₁ u₂ := mem_dupDegsD_iff.mpr ⟨hkd, by omega⟩
    have hle : k ≤ (dupDegsD G u₁ u₂).max' hne := Finset.le_max' _ k hmem
    rw [maxDupDegD_def, dite_eq_left_of_eq_true (eq_true hne)] at hk
    omega
  · have hemp : ((B12 G u₁ u₂).filter fun v ↦ degOn G (D G u₁ u₂) v = k).card = 0 := by
      rw [Finset.card_filter_eq_zero_iff]
      intro v _ heq
      have := degOn_le_card G (D G u₁ u₂) v
      omega
    omega

/-- Equation `eq: M[B12,D]` (L348–356): lower bound on `|\mathcal{M}[B_{12}, D]|`. -/
theorem eq_missing_B12_D {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    let c := G.degree u₁ - n - adjInd G u₁ u₂
    let γ := maxDupDegD G u₁ u₂
    ((( #(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) - ((γ.choose 2 : ℕ) : ℝ) -
        2 * (n : ℝ) * (c : ℝ) - 2 * (n : ℝ) ≤
      (#(missingBetween G (B12 G u₁ u₂) (D G u₁ u₂)) : ℝ) := by
  intro c γ
  obtain ⟨_, hb1_sum, _, _, hB12_eq, _, _⟩ := eq_using_c hV hu_ne hdeg hβ
  obtain ⟨hγ_le, _, huniq⟩ := exists_two_eq_maxDupDegD hV hE hℓ hn hu_ne hdeg hβ hfree
  have hdisj : Disjoint (B12 G u₁ u₂) (D G u₁ u₂) :=
    Finset.disjoint_of_subset_left (fun _ hz ↦ mem_B_iff.mpr ⟨(mem_B12_iff.mp hz).1.ne.symm,
      (mem_B12_iff.mp hz).2.ne.symm, Or.inl (mem_B12_iff.mp hz).1⟩) (B_disjoint_D G u₁ u₂)
  have hsum_deg := sum_le_of_card_fiber_le (B12 G u₁ u₂) (degOn G (D G u₁ u₂))
    (t := γ) (M := #(D G u₁ u₂)) (m := 1)
    (fun v _ ↦ degOn_le_card G _ v) (fun k hk _ ↦ huniq k hk)
  have hIoc := two_mul_sum_Ioc_sub γ #(D G u₁ u₂)
  have hbip := card_bipartiteEdgeFinset_add_card_missingBetween G hdisj
  rw [card_bipartiteEdgeFinset_eq_sum_degOn G hdisj] at hbip
  have hraw_nat : 2 * (#(B12 G u₁ u₂) * #(D G u₁ u₂)) ≤
      2 * #(missingBetween G (B12 G u₁ u₂) (D G u₁ u₂)) +
      2 * (γ * #(B12 G u₁ u₂)) + (#(D G u₁ u₂) - γ) * (#(D G u₁ u₂) - γ + 1) := by
    have h1 : 2 * ∑ v ∈ B12 G u₁ u₂, degOn G (D G u₁ u₂) v ≤
        2 * (γ * #(B12 G u₁ u₂)) + (#(D G u₁ u₂) - γ) * (#(D G u₁ u₂) - γ + 1) := by
      have hmul : 2 * (γ * #(B12 G u₁ u₂) + 1 * ∑ k ∈ Finset.Ioc γ #(D G u₁ u₂), (k - γ)) =
          2 * (γ * #(B12 G u₁ u₂)) +
            2 * ∑ k ∈ Finset.Ioc γ #(D G u₁ u₂), (k - γ) := by ring
      omega
    omega
  have hraw : (#(B12 G u₁ u₂) : ℝ) * ((#(D G u₁ u₂) : ℝ) - (γ : ℝ)) -
      ((#(D G u₁ u₂) : ℝ) - (γ : ℝ)) * ((#(D G u₁ u₂) : ℝ) - (γ : ℝ) + 1) / 2 ≤
      (#(missingBetween G (B12 G u₁ u₂) (D G u₁ u₂)) : ℝ) := by
    have hcast : 2 * ((#(B12 G u₁ u₂) : ℝ) * (#(D G u₁ u₂) : ℝ)) ≤
        2 * (#(missingBetween G (B12 G u₁ u₂) (D G u₁ u₂)) : ℝ) +
          2 * ((γ : ℝ) * (#(B12 G u₁ u₂) : ℝ)) +
          ((#(D G u₁ u₂) : ℝ) - (γ : ℝ)) * ((#(D G u₁ u₂) : ℝ) - (γ : ℝ) + 1) := by
      have h0 : ((2 * (#(B12 G u₁ u₂) * #(D G u₁ u₂)) : ℕ) : ℝ) ≤
          ((2 * #(missingBetween G (B12 G u₁ u₂) (D G u₁ u₂)) +
            2 * (γ * #(B12 G u₁ u₂)) + (#(D G u₁ u₂) - γ) * (#(D G u₁ u₂) - γ + 1) : ℕ) : ℝ) := by
        exact_mod_cast hraw_nat
      have hsub : ((#(D G u₁ u₂) - γ : ℕ) : ℝ) = (#(D G u₁ u₂) : ℝ) - (γ : ℝ) :=
        Nat.cast_sub hγ_le
      push_cast at h0
      rwa [hsub] at h0
    have hmul1 : (#(B12 G u₁ u₂) : ℝ) * (#(D G u₁ u₂) : ℝ) -
        (γ : ℝ) * (#(B12 G u₁ u₂) : ℝ) =
        (#(B12 G u₁ u₂) : ℝ) * ((#(D G u₁ u₂) : ℝ) - (γ : ℝ)) := by ring
    linarith [hcast, hmul1]
  have halg := eq_missing_B12_D_alg (n := n) hB12_eq (by omega) hγ_le
  linarith

/-- Disjointness of the three main missing-edge pieces (`M[B ∪ {u₁,u₂}]`, `M[B12, D]`, `M[Y]`)
and an extra missing-edge set `E_extra ⊆ Gᶜ.edgeFinset`: yields `#E_extra ≤ 29 ℓ n` and
`eq: original extra linear term`. -/
theorem card_extra_missing_le {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    {u₁ u₂ v₁ v₂ : V} {n ℓ : ℕ} {E_extra : Finset (Sym2 V)}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hv₁ : v₁ ∈ B12 G u₁ u₂) (hv₂ : v₂ ∈ B12 G u₁ u₂) (hv12 : v₁ ≠ v₂)
    (hd₁ : degOn G (D G u₁ u₂) v₁ = maxDupDegD G u₁ u₂)
    (hd₂ : degOn G (D G u₁ u₂) v₂ = maxDupDegD G u₁ u₂)
    (hsub : E_extra ⊆ Gᶜ.edgeFinset)
    (hdB : Disjoint E_extra (missingOn G (B G u₁ u₂ ∪ {u₁, u₂})))
    (hdBD : Disjoint E_extra (missingBetween G (B12 G u₁ u₂) (D G u₁ u₂)))
    (hdY : Disjoint E_extra (missingOn G (Y G u₁ u₂ v₁ v₂))) :
    let c := G.degree u₁ - n - adjInd G u₁ u₂
    (c : ℝ) ^ 2 + (n : ℝ) ^ 2 - 29 * (ℓ : ℝ) * (n : ℝ) + (#E_extra : ℝ) ≤
        (#Gᶜ.edgeFinset : ℝ) ∧
      (#E_extra : ℝ) ≤ 29 * (ℓ : ℝ) * (n : ℝ) := by
  intro c
  have hB := eq_missing_B_tight hV (by omega) hu_ne hdeg hβ hfree
  have hBD := eq_missing_B12_D hV hE hℓ hn hu_ne hdeg hβ hfree
  have hY := (eq_missing_Y hV hℓ hu_ne hdeg hβ hfree hv₁ hv₂ hv12 hd₁ hd₂).1
  have hMle : (#Gᶜ.edgeFinset : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast card_compl_edgeFinset_le_sq hV hE
  set M_B := missingOn G (B G u₁ u₂ ∪ {u₁, u₂})
  set M_BD := missingBetween G (B12 G u₁ u₂) (D G u₁ u₂)
  set M_Y := missingOn G (Y G u₁ u₂ v₁ v₂)
  have hY_D : Y G u₁ u₂ v₁ v₂ ⊆ D G u₁ u₂ := (Y_card_eq hd₁ hd₂).2.2.2.2.2.2
  have hB12_Bu : B12 G u₁ u₂ ⊆ B G u₁ u₂ ∪ {u₁, u₂} := fun _ hx ↦
    Finset.mem_union_left _ (mem_B_iff.mpr ⟨(mem_B12_iff.mp hx).1.ne.symm,
      (mem_B12_iff.mp hx).2.ne.symm, Or.inl (mem_B12_iff.mp hx).1⟩)
  have hd_B_BD : Disjoint M_B M_BD :=
    disjoint_missingOn_missingBetween (Or.inr (B_pair_disjoint_D G u₁ u₂))
  have hd_B_Y : Disjoint M_B M_Y := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ a b =>
      have ha1 := (mem_missingOn_iff.mp he1).2 a (Sym2.mem_mk_left a b)
      have ha2 := hY_D ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a b))
      exact Finset.disjoint_left.mp (B_pair_disjoint_D G u₁ u₂) ha1 ha2
  have hd_BD_Y : Disjoint M_BD M_Y :=
    (disjoint_missingOn_missingBetween
      (Or.inl (Finset.disjoint_of_subset_right hB12_Bu
        (Finset.disjoint_of_subset_left hY_D (B_pair_disjoint_D G u₁ u₂).symm)))).symm
  have hsub_all : M_B ∪ M_BD ∪ M_Y ∪ E_extra ⊆ Gᶜ.edgeFinset :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset
      (missingOn_subset_compl_edgeFinset G _)
      (missingBetween_subset_compl_edgeFinset G _ _))
      (missingOn_subset_compl_edgeFinset G _)) hsub
  have hcard_all : #M_B + #M_BD + #M_Y + #E_extra ≤ #Gᶜ.edgeFinset := by
    have hle := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdB.symm, hdBD.symm⟩, hdY.symm⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_B_Y, hd_BD_Y⟩),
      Finset.card_union_of_disjoint hd_B_BD] at hle
    exact hle
  have hcard_r : (#M_B : ℝ) + (#M_BD : ℝ) + (#M_Y : ℝ) + (#E_extra : ℝ) ≤
      (#Gᶜ.edgeFinset : ℝ) := by exact_mod_cast hcard_all
  have hℓ3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hB' : ((c : ℝ) + (n : ℝ)) ^ 2 - (((#(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) -
      8 * (ℓ : ℝ) * (n : ℝ) ≤ (#M_B : ℝ) := by
    have hcn' : ((c + n : ℕ) : ℝ) = (c : ℝ) + (n : ℝ) := by push_cast; rfl
    dsimp only at hB
    rwa [hcn'] at hB
  have hB'' : (c : ℝ) ^ 2 + 2 * (n : ℝ) * (c : ℝ) + (n : ℝ) ^ 2 -
      (((#(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) - 8 * (ℓ : ℝ) * (n : ℝ) ≤ (#M_B : ℝ) := by
    linarith [show ((c : ℝ) + (n : ℝ)) ^ 2 = (c : ℝ) ^ 2 + 2 * (n : ℝ) * (c : ℝ) + (n : ℝ) ^ 2 by
      ring]
  have h1 : (c : ℝ) ^ 2 + (n : ℝ) ^ 2 - 29 * (ℓ : ℝ) * (n : ℝ) + (#E_extra : ℝ) ≤
      (#Gᶜ.edgeFinset : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨h1, by nlinarith⟩

end ClaimExistsEqD

section EqOriginalExtraLinearTerm

variable {V : Type*} [Fintype V]

/-- Equation `eq: original extra linear term` (L368–372):
`c^2 + n^2 - 29 ℓ n ≤ |M| ≤ n^2`. -/
theorem eq_original_extra_linear_term {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    let c := G.degree u₁ - n - adjInd G u₁ u₂
    (c : ℝ) ^ 2 + (n : ℝ) ^ 2 - 29 * (ℓ : ℝ) * (n : ℝ) ≤ (#Gᶜ.edgeFinset : ℝ) ∧
      (#Gᶜ.edgeFinset : ℝ) ≤ (n : ℝ) ^ 2 := by
  classical
  obtain ⟨_, ⟨v₁, hv₁, v₂, hv₂, hv12, hd₁, hd₂⟩, _⟩ :=
    exists_two_eq_maxDupDegD hV hE hℓ hn hu_ne hdeg hβ hfree
  have h := (card_extra_missing_le (E_extra := ∅) hV hE hℓ hn hu_ne hdeg hβ hfree
    hv₁ hv₂ hv12 hd₁ hd₂ (Finset.empty_subset _) (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)).1
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at h
  exact ⟨h, by exact_mod_cast card_compl_edgeFinset_le_sq hV hE⟩

end EqOriginalExtraLinearTerm

end Papers.arxiv_2605_03825
