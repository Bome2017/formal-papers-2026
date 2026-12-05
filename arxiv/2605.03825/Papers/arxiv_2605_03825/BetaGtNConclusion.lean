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

public import Papers.arxiv_2605_03825.BetaGtNClaims

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conclusion of the `β > n` Case of `arXiv:2605.03825`

This module completes Section 3 (`β > n`) of Zhao, Wang, and Lu, *A generalization of
Erdős-Hajnal problem on paths with equal-degree endpoints* (`arXiv:2605.03825`), `main.tex`
L621–653.

## Main declarations

* `Papers.arxiv_2605_03825.beta_gt_n_structure_of_ge`: under `n < G.degree u₁ = G.degree u₂`,
  `2 * n * (n + 1) ≤ ∑ v, G.degree v` forces `B' = B`, `D1 = ∅`, `D2 = ∅`, `B2 = ∅`,
  `adjInd G u₁ u₂ = 0`, `∑ v, G.degree v = 2 * n * (n + 1)`, and
  `{#B, #D' + 2} = {n, n + 1}` (eliminating `α = 1` via the exact degree sum on `B`, accounting
  for `∑_{v ∈ B} d_{{u₁,u₂}}(v) = 2b - 2b₂` alongside `2β = 2(b - b₂ + α)` to handle the
  `α = 1, b₂ = 0` boundary, and a `P_{2ℓ+2}` joining two equal-degree vertices in `B' = B12`
  across `u₁u₂`).
* `Papers.arxiv_2605_03825.beta_gt_n_conclusion`: when `n < maxDupDegree G` under the
  standing hypotheses of Theorem `thm: main 2n+1`, `#G.edgeFinset = n ^ 2 + n` and
  `Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin (n + 1)))`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.03825`), Section 3:
* L621–653: `beta_gt_n_structure_of_ge`, `beta_gt_n_conclusion`.

## Formalization notes

`main.tex` L637–651 replaces `2β` by `2(b - α)` instead of
`2(b - b₂ + α)` and omits `- 2b₂` from the degree sum on `B`; see
`Papers/arxiv_2605_03825/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2605_03825/Sec3ErrataWitness.lean`.
-/

public section

namespace Papers.arxiv_2605_03825

open Finset
open SimpleGraph (IsEqualDegreePathFree isEqualDegreePathFree_def)

/-! ### 1. Degree-Sum Bound, `α = 1` Elimination, and `K_{n,n+1}` Isomorphism -/

section BetaGtNConclusion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: `r := (n : ℝ) ^ (1 / 20 : ℝ)` threshold bounds from `3 ≤ ℓ` and
`thresholdPoly ℓ ≤ n`. -/
private theorem concl_rpow_facts {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n) :
    let r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
    500 * (ℓ : ℝ) ≤ r ∧ (3 : ℝ) ≤ (ℓ : ℝ) ∧ 1500 ≤ r ∧ (n : ℝ) = r ^ 20 ∧
      Real.sqrt (n : ℝ) = r ^ 10 ∧ (n : ℝ) ^ ((12 : ℝ) / 20) = r ^ 12 := by
  intro r
  have hr : 500 * (ℓ : ℝ) ≤ r := by
    have hpow : (500 * ℓ) ^ 20 ≤ n := by simpa [thresholdPoly_eq] using hn
    simpa [r] using nat_le_rpow_inv_twenty hpow
  have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hr1500 : (1500 : ℝ) ≤ r := by linarith only [hr, hℓr]
  have hn_eq : (n : ℝ) = r ^ 20 := by
    rw [show (n : ℝ) = (n : ℝ) ^ (((20 : ℕ) : ℝ) / 20) by norm_num, rpow_div_twenty_eq 20]
  have hsqrt_eq : Real.sqrt (n : ℝ) = r ^ 10 := by
    rw [sqrt_eq_rpow_ten_div_twenty, show (10 : ℝ) / 20 = ((10 : ℕ) : ℝ) / 20 by norm_num,
      rpow_div_twenty_eq]
  have hr12_eq : (n : ℝ) ^ ((12 : ℝ) / 20) = r ^ 12 := by
    rw [show (12 : ℝ) / 20 = ((12 : ℕ) : ℝ) / 20 by norm_num, rpow_div_twenty_eq]
  exact ⟨hr, hℓr, hr1500, hn_eq, hsqrt_eq, hr12_eq⟩

/-- Bipartite edge symmetry for `degOn`: `∑ v ∈ S, degOn G T v = ∑ w ∈ T, degOn G S w`
whenever `S` and `T` are disjoint. -/
private theorem sum_degOn_comm {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hdisj : Disjoint S T) :
    ∑ v ∈ S, degOn G T v = ∑ w ∈ T, degOn G S w := by
  have h1 := card_bipartiteEdgeFinset_eq_sum_degOn G hdisj
  have h2 := card_bipartiteEdgeFinset_eq_sum_degOn G hdisj.symm
  rw [bipartiteEdgeFinset_comm] at h1
  omega

/-- Every vertex `v` in `V` decomposes its degree over `{u₁, u₂}`, `B'`, `B \ B'`, `D'`, `D1`,
and `D2`. -/
private theorem degree_eq_sum_six_parts {G : SimpleGraph V} [DecidableRel G.Adj]
    (u₁ u₂ : V) (ℓ : ℕ) (v : V) :
    G.degree v =
      degOn G {u₁, u₂} v + degOn G (B' G u₁ u₂ ℓ) v +
        degOn G (B G u₁ u₂ \ B' G u₁ u₂ ℓ) v + degOn G (D' G u₁ u₂ ℓ) v +
        degOn G (D1 G u₁ u₂ ℓ) v + degOn G (D2 G u₁ u₂ ℓ) v := by
  have hD_part := D_partition G u₁ u₂ ℓ
  have hcov :
      ({u₁, u₂} : Finset V) ∪ B' G u₁ u₂ ℓ ∪ (B G u₁ u₂ \ B' G u₁ u₂ ℓ) ∪
        D' G u₁ u₂ ℓ ∪ D1 G u₁ u₂ ℓ ∪ D2 G u₁ u₂ ℓ = Finset.univ := by
    have hB : B' G u₁ u₂ ℓ ∪ (B G u₁ u₂ \ B' G u₁ u₂ ℓ) = B G u₁ u₂ :=
      Finset.union_sdiff_of_subset (B'_subset_B G u₁ u₂ ℓ)
    have hU := B_pair_union_D G u₁ u₂
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hx := hU ▸ Finset.mem_univ x
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with (hxB | hxU) | hxD
    · have : x ∈ B' G u₁ u₂ ℓ ∪ (B G u₁ u₂ \ B' G u₁ u₂ ℓ) := hB.symm ▸ hxB
      rcases Finset.mem_union.mp this with h1 | h2
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hxU))))
    · have : x ∈ D' G u₁ u₂ ℓ ∪ D1 G u₁ u₂ ℓ ∪ D2 G u₁ u₂ ℓ := hD_part.2.2.2.symm ▸ hxD
      rcases Finset.mem_union.mp this with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
  have hd_uB : Disjoint ({u₁, u₂} : Finset V) (B G u₁ u₂) := by
    rw [Finset.disjoint_left]; intro x hx hxB
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact (mem_B_iff.mp hxB).1 rfl
    · rw [Finset.mem_singleton] at hx2; subst hx2
      exact (mem_B_iff.mp hxB).2.1 rfl
  have hd_uD : Disjoint ({u₁, u₂} : Finset V) (D G u₁ u₂) :=
    Finset.disjoint_of_subset_left Finset.subset_union_right (B_pair_disjoint_D G u₁ u₂)
  have hBD := B_disjoint_D G u₁ u₂
  have hd_B' : Disjoint (B' G u₁ u₂ ℓ) (B G u₁ u₂ \ B' G u₁ u₂ ℓ) :=
    Finset.sdiff_disjoint.symm
  have hdisj_all :
      Disjoint ({u₁, u₂} : Finset V) (B' G u₁ u₂ ℓ) ∧
      Disjoint ({u₁, u₂} ∪ B' G u₁ u₂ ℓ) (B G u₁ u₂ \ B' G u₁ u₂ ℓ) ∧
      Disjoint ({u₁, u₂} ∪ B' G u₁ u₂ ℓ ∪ (B G u₁ u₂ \ B' G u₁ u₂ ℓ)) (D' G u₁ u₂ ℓ) ∧
      Disjoint ({u₁, u₂} ∪ B' G u₁ u₂ ℓ ∪ (B G u₁ u₂ \ B' G u₁ u₂ ℓ) ∪ D' G u₁ u₂ ℓ)
        (D1 G u₁ u₂ ℓ) ∧
      Disjoint ({u₁, u₂} ∪ B' G u₁ u₂ ℓ ∪ (B G u₁ u₂ \ B' G u₁ u₂ ℓ) ∪
        D' G u₁ u₂ ℓ ∪ D1 G u₁ u₂ ℓ) (D2 G u₁ u₂ ℓ) := by
    refine ⟨Finset.disjoint_of_subset_right (B'_subset_B G u₁ u₂ ℓ) hd_uB, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hd_uB, hd_B'⟩
    · refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.disjoint_of_subset_right (D'_subset_D G u₁ u₂ ℓ) hd_uD
      · exact Finset.disjoint_of_subset_left (B'_subset_B G u₁ u₂ ℓ)
          (Finset.disjoint_of_subset_right (D'_subset_D G u₁ u₂ ℓ) hBD)
      · exact Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right (D'_subset_D G u₁ u₂ ℓ) hBD)
    · refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩, hD_part.1⟩
      · exact Finset.disjoint_of_subset_right (D1_subset_D G u₁ u₂ ℓ) hd_uD
      · exact Finset.disjoint_of_subset_left (B'_subset_B G u₁ u₂ ℓ)
          (Finset.disjoint_of_subset_right (D1_subset_D G u₁ u₂ ℓ) hBD)
      · exact Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right (D1_subset_D G u₁ u₂ ℓ) hBD)
    · refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩,
          hD_part.2.1⟩, hD_part.2.2.1⟩
      · exact Finset.disjoint_of_subset_right (D2_subset_D G u₁ u₂ ℓ) hd_uD
      · exact Finset.disjoint_of_subset_left (B'_subset_B G u₁ u₂ ℓ)
          (Finset.disjoint_of_subset_right (D2_subset_D G u₁ u₂ ℓ) hBD)
      · exact Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right (D2_subset_D G u₁ u₂ ℓ) hBD)
  have hinter : ∀ S T : Finset V, Disjoint S T →
      #(G.neighborFinset v ∩ (S ∪ T)) = #(G.neighborFinset v ∩ S) + #(G.neighborFinset v ∩ T) := by
    intro S T hST
    rw [Finset.inter_union_distrib_left]
    exact Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hST))
  have h1 := hinter _ _ hdisj_all.2.2.2.2
  have h2 := hinter _ _ hdisj_all.2.2.2.1
  have h3 := hinter _ _ hdisj_all.2.2.1
  have h4 := hinter _ _ hdisj_all.2.1
  have h5 := hinter _ _ hdisj_all.1
  have huniv : #(G.neighborFinset v) = #(G.neighborFinset v ∩ Finset.univ) := by
    rw [Finset.inter_univ]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, huniv, ← hcov]
  simp only [degOn_def]
  omega

/-- Exact count of `degOn G {u₁, u₂}` summed over any subset `S ⊆ B`:
each `v ∈ S ∩ B1` has `degOn G {u₁, u₂} v = 1`, each `v ∈ S ∩ B2` has `= 1`,
and each `v ∈ S ∩ B12` has `= 2`, so `∑ v ∈ B, degOn G {u₁, u₂} v = 2 * #B - #B1 - #B2`. -/
private theorem sum_B_degOn_u1_u2_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (u₁ u₂ : V) (hu_ne : u₁ ≠ u₂) :
    ∑ v ∈ B G u₁ u₂, degOn G {u₁, u₂} v =
      2 * #(B G u₁ u₂) - #(B1 G u₁ u₂) - #(B2 G u₁ u₂) := by
  have hsum_single : ∀ v ∈ B G u₁ u₂,
      degOn G {u₁, u₂} v = (if G.Adj u₁ v then 1 else 0) + (if G.Adj u₂ v then 1 else 0) := by
    intro v _
    rw [degOn_def]
    have hsplit : {u₁, u₂} = insert u₁ ({u₂} : Finset V) := rfl
    have hinter : G.neighborFinset v ∩ {u₁, u₂} =
        (G.neighborFinset v ∩ {u₁}) ∪ (G.neighborFinset v ∩ {u₂}) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hdisj : Disjoint (G.neighborFinset v ∩ {u₁}) (G.neighborFinset v ∩ {u₂}) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : x = u₁ := Finset.mem_singleton.mp (Finset.mem_inter.mp hx1).2
      have h2 : x = u₂ := Finset.mem_singleton.mp (Finset.mem_inter.mp hx2).2
      exact hu_ne (h1.symm.trans h2)
    rw [hinter, Finset.card_union_of_disjoint hdisj]
    have hc1 : #(G.neighborFinset v ∩ {u₁}) = if G.Adj u₁ v then 1 else 0 := by
      by_cases h : G.Adj u₁ v
      · have heq : G.neighborFinset v ∩ {u₁} = {u₁} := by
          ext x; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, h]
        simp [heq, h]
      · have heq : G.neighborFinset v ∩ {u₁} = ∅ := by
          ext x; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, h]
        simp [heq, h]
    have hc2 : #(G.neighborFinset v ∩ {u₂}) = if G.Adj u₂ v then 1 else 0 := by
      by_cases h : G.Adj u₂ v
      · have heq : G.neighborFinset v ∩ {u₂} = {u₂} := by
          ext x; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, h]
        simp [heq, h]
      · have heq : G.neighborFinset v ∩ {u₂} = ∅ := by
          ext x; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, h]
        simp [heq, h]
    rw [hc1, hc2]
  have hB12_disj1 := B1_disjoint_B12 G u₁ u₂
  have hB12_disj2 := B2_disjoint_B12 G u₁ u₂
  have hB1_B2 := B1_disjoint_B2 G u₁ u₂
  have hB_def : B G u₁ u₂ = B1 G u₁ u₂ ∪ B2 G u₁ u₂ ∪ B12 G u₁ u₂ := by
    ext x
    simp only [Finset.mem_union, mem_B_iff, mem_B1_iff, mem_B2_iff, mem_B12_iff]
    constructor
    · rintro ⟨hx1, hx2, h1 | h2⟩
      · by_cases h2' : G.Adj u₂ x
        · exact Or.inr ⟨h1, h2'⟩
        · exact Or.inl (Or.inl ⟨hx2, h1, h2'⟩)
      · by_cases h1' : G.Adj u₁ x
        · exact Or.inr ⟨h1', h2⟩
        · exact Or.inl (Or.inr ⟨hx1, h2, h1'⟩)
    · rintro ((⟨hx2, h1, _⟩ | ⟨hx1, h2, _⟩) | ⟨h1, h2⟩)
      · exact ⟨h1.ne.symm, hx2, Or.inl h1⟩
      · exact ⟨hx1, h2.ne.symm, Or.inr h2⟩
      · exact ⟨h1.ne.symm, h2.ne.symm, Or.inl h1⟩
  rw [Finset.sum_congr rfl hsum_single, hB_def,
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hB12_disj1, hB12_disj2⟩),
    Finset.sum_union hB1_B2]
  have hs1 : ∑ v ∈ B1 G u₁ u₂,
      ((if G.Adj u₁ v then 1 else 0) + (if G.Adj u₂ v then 1 else 0)) = #(B1 G u₁ u₂) := by
    calc ∑ v ∈ B1 G u₁ u₂, ((if G.Adj u₁ v then 1 else 0) + (if G.Adj u₂ v then 1 else 0))
        = ∑ _ ∈ B1 G u₁ u₂, 1 := Finset.sum_congr rfl fun v hv ↦ by
            have := mem_B1_iff.mp hv
            simp [this.2.1, this.2.2]
      _ = #(B1 G u₁ u₂) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hs2 : ∑ v ∈ B2 G u₁ u₂,
      ((if G.Adj u₁ v then 1 else 0) + (if G.Adj u₂ v then 1 else 0)) = #(B2 G u₁ u₂) := by
    calc ∑ v ∈ B2 G u₁ u₂, ((if G.Adj u₁ v then 1 else 0) + (if G.Adj u₂ v then 1 else 0))
        = ∑ _ ∈ B2 G u₁ u₂, 1 := Finset.sum_congr rfl fun v hv ↦ by
            have := mem_B2_iff.mp hv
            simp [this.2.1, this.2.2]
      _ = #(B2 G u₁ u₂) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hs12 : ∑ v ∈ B12 G u₁ u₂,
      ((if G.Adj u₁ v then 1 else 0) + (if G.Adj u₂ v then 1 else 0)) = 2 * #(B12 G u₁ u₂) := by
    calc ∑ v ∈ B12 G u₁ u₂, ((if G.Adj u₁ v then 1 else 0) + (if G.Adj u₂ v then 1 else 0))
        = ∑ _ ∈ B12 G u₁ u₂, 2 := Finset.sum_congr rfl fun v hv ↦ by
            have := mem_B12_iff.mp hv
            simp [this.1, this.2]
      _ = 2 * #(B12 G u₁ u₂) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hB_card : #(B G u₁ u₂) = #(B1 G u₁ u₂) + #(B2 G u₁ u₂) + #(B12 G u₁ u₂) := by
    have hdisj12 : Disjoint (B1 G u₁ u₂ ∪ B2 G u₁ u₂) (B12 G u₁ u₂) :=
      Finset.disjoint_union_left.mpr ⟨hB12_disj1, hB12_disj2⟩
    rw [hB_def, Finset.card_union_of_disjoint hdisj12, Finset.card_union_of_disjoint hB1_B2]
  rw [← hB_def, hs1, hs2, hs12]
  omega

/-- Upper bound on `∑ v ∈ D2, degOn G D' v`: each `v ∈ D2` has `< 2` neighbors in `D'`,
i.e. `≤ 1`. -/
private theorem sum_D2_degOn_D'_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (u₁ u₂ : V) (ℓ : ℕ) :
    ∑ v ∈ D2 G u₁ u₂ ℓ, degOn G (D' G u₁ u₂ ℓ) v ≤ #(D2 G u₁ u₂ ℓ) := by
  calc ∑ v ∈ D2 G u₁ u₂ ℓ, degOn G (D' G u₁ u₂ ℓ) v
      ≤ ∑ _ ∈ D2 G u₁ u₂ ℓ, 1 := Finset.sum_le_sum fun v hv ↦ by
          have := (mem_D2_iff.mp hv).2.2; omega
    _ = #(D2 G u₁ u₂ ℓ) := by rw [Finset.sum_const, smul_eq_mul, mul_one]

/-- Five-part degree-sum upper bound (`main.tex` L623–636) with exact `2 * (b - b₂ + α)` for
`{u₁, u₂}` and exact `∑_{v ∈ B} degOn G {u₁, u₂} v = 2b - 2b₂`. -/
private theorem five_part_degree_sum_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    let b := #(B G u₁ u₂)
    let b' := #(B' G u₁ u₂ ℓ)
    let b2 := #(B2 G u₁ u₂)
    let d := #(D G u₁ u₂)
    let d' := #(D' G u₁ u₂ ℓ)
    let d1 := #(D1 G u₁ u₂ ℓ)
    let d2 := #(D2 G u₁ u₂ ℓ)
    let α := adjInd G u₁ u₂
    ∑ v : V, G.degree v + 2 * b2 ≤
      2 * (b - b2 + α) + b' * (d' + d2 + 2) +
        (b - b') * (d / 2 + 2 * ℓ + 2 + (b - b')) +
        (d' * (b + d1) + d2) + d1 * (d' + d2) +
        d2 * (1 + d2 + d1 + b / 2 + 2 + 2 * ℓ) := by
  intro b b' b2 d d' d1 d2 α
  obtain ⟨hb12, hb1_sum, hB_eq, hBD, _, _, hβeq⟩ := eq_using_c hV hu_ne hdeg hβ
  obtain ⟨hE1, hE2, hE3, hE4⟩ := claim_empty_sets hV hE hℓ hn hu_ne hdeg hβ hfree
  have hD_part := D_partition G u₁ u₂ ℓ
  have hB_split : b' + #(B G u₁ u₂ \ B' G u₁ u₂ ℓ) = b := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (B'_subset_B G u₁ u₂ ℓ)
  have hd_uB : Disjoint ({u₁, u₂} : Finset V) (B G u₁ u₂) := by
    rw [Finset.disjoint_left]; intro x hx hxB
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact (mem_B_iff.mp hxB).1 rfl
    · rw [Finset.mem_singleton] at hx2; subst hx2
      exact (mem_B_iff.mp hxB).2.1 rfl
  have hd_uD : Disjoint ({u₁, u₂} : Finset V) (D G u₁ u₂) :=
    Finset.disjoint_of_subset_left Finset.subset_union_right (B_pair_disjoint_D G u₁ u₂)
  have hBD_disj := B_disjoint_D G u₁ u₂
  have hd_B' : Disjoint (B' G u₁ u₂ ℓ) (B G u₁ u₂ \ B' G u₁ u₂ ℓ) :=
    Finset.sdiff_disjoint.symm
  have hdisj_all :
      Disjoint ({u₁, u₂} : Finset V) (B' G u₁ u₂ ℓ) ∧
      Disjoint ({u₁, u₂} ∪ B' G u₁ u₂ ℓ) (B G u₁ u₂ \ B' G u₁ u₂ ℓ) ∧
      Disjoint ({u₁, u₂} ∪ B' G u₁ u₂ ℓ ∪ (B G u₁ u₂ \ B' G u₁ u₂ ℓ)) (D' G u₁ u₂ ℓ) ∧
      Disjoint ({u₁, u₂} ∪ B' G u₁ u₂ ℓ ∪ (B G u₁ u₂ \ B' G u₁ u₂ ℓ) ∪ D' G u₁ u₂ ℓ)
        (D1 G u₁ u₂ ℓ) ∧
      Disjoint ({u₁, u₂} ∪ B' G u₁ u₂ ℓ ∪ (B G u₁ u₂ \ B' G u₁ u₂ ℓ) ∪
        D' G u₁ u₂ ℓ ∪ D1 G u₁ u₂ ℓ) (D2 G u₁ u₂ ℓ) := by
    refine ⟨Finset.disjoint_of_subset_right (B'_subset_B G u₁ u₂ ℓ) hd_uB, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hd_uB, hd_B'⟩
    · refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.disjoint_of_subset_right (D'_subset_D G u₁ u₂ ℓ) hd_uD
      · exact Finset.disjoint_of_subset_left (B'_subset_B G u₁ u₂ ℓ)
          (Finset.disjoint_of_subset_right (D'_subset_D G u₁ u₂ ℓ) hBD_disj)
      · exact Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right (D'_subset_D G u₁ u₂ ℓ) hBD_disj)
    · refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩, hD_part.1⟩
      · exact Finset.disjoint_of_subset_right (D1_subset_D G u₁ u₂ ℓ) hd_uD
      · exact Finset.disjoint_of_subset_left (B'_subset_B G u₁ u₂ ℓ)
          (Finset.disjoint_of_subset_right (D1_subset_D G u₁ u₂ ℓ) hBD_disj)
      · exact Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right (D1_subset_D G u₁ u₂ ℓ) hBD_disj)
    · refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩,
          hD_part.2.1⟩, hD_part.2.2.1⟩
      · exact Finset.disjoint_of_subset_right (D2_subset_D G u₁ u₂ ℓ) hd_uD
      · exact Finset.disjoint_of_subset_left (B'_subset_B G u₁ u₂ ℓ)
          (Finset.disjoint_of_subset_right (D2_subset_D G u₁ u₂ ℓ) hBD_disj)
      · exact Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right (D2_subset_D G u₁ u₂ ℓ) hBD_disj)
  have hcov_univ :
      ({u₁, u₂} : Finset V) ∪ B' G u₁ u₂ ℓ ∪ (B G u₁ u₂ \ B' G u₁ u₂ ℓ) ∪
        D' G u₁ u₂ ℓ ∪ D1 G u₁ u₂ ℓ ∪ D2 G u₁ u₂ ℓ = Finset.univ := by
    have hB : B' G u₁ u₂ ℓ ∪ (B G u₁ u₂ \ B' G u₁ u₂ ℓ) = B G u₁ u₂ :=
      Finset.union_sdiff_of_subset (B'_subset_B G u₁ u₂ ℓ)
    have hU := B_pair_union_D G u₁ u₂
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hx := hU ▸ Finset.mem_univ x
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with (hxB | hxU) | hxD
    · have : x ∈ B' G u₁ u₂ ℓ ∪ (B G u₁ u₂ \ B' G u₁ u₂ ℓ) := hB.symm ▸ hxB
      rcases Finset.mem_union.mp this with h1 | h2
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hxU))))
    · have : x ∈ D' G u₁ u₂ ℓ ∪ D1 G u₁ u₂ ℓ ∪ D2 G u₁ u₂ ℓ := hD_part.2.2.2.symm ▸ hxD
      rcases Finset.mem_union.mp this with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
  have hS_split : ∑ v : V, G.degree v =
      ∑ v ∈ ({u₁, u₂} : Finset V), G.degree v +
      ∑ v ∈ B' G u₁ u₂ ℓ, G.degree v +
      ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, G.degree v +
      ∑ v ∈ D' G u₁ u₂ ℓ, G.degree v +
      ∑ v ∈ D1 G u₁ u₂ ℓ, G.degree v +
      ∑ v ∈ D2 G u₁ u₂ ℓ, G.degree v := by
    rw [← hcov_univ, Finset.sum_union hdisj_all.2.2.2.2,
      Finset.sum_union hdisj_all.2.2.2.1, Finset.sum_union hdisj_all.2.2.1,
      Finset.sum_union hdisj_all.2.1, Finset.sum_union hdisj_all.1]
  have hS_u : ∑ v ∈ ({u₁, u₂} : Finset V), G.degree v = 2 * (b - b2 + α) := by
    rw [Finset.sum_pair hu_ne, ← hdeg]
    omega
  have h_zero_degOn : ∀ {S T : Finset V}, (∀ s ∈ S, ∀ t ∈ T, ¬ G.Adj s t) →
      ∀ s ∈ S, degOn G T s = 0 := fun h s hs ↦ by
    rw [degOn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ht
    exact h s hs t ht.2 ht.1
  have hS_B_exact :
      ∑ v ∈ B' G u₁ u₂ ℓ, G.degree v + ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, G.degree v + 2 * b2 ≤
        b' * (d' + d2 + 2) + (b - b') * (d / 2 + 2 * ℓ + 2 + (b - b')) := by
    have hB_u : ∑ v ∈ B G u₁ u₂, degOn G {u₁, u₂} v = 2 * b - 2 * b2 := by
      have h := sum_B_degOn_u1_u2_eq (G := G) u₁ u₂ hu_ne
      omega
    have hB_u_split : ∑ v ∈ B' G u₁ u₂ ℓ, degOn G {u₁, u₂} v +
        ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, degOn G {u₁, u₂} v = 2 * b - 2 * b2 := by
      rw [← Finset.sum_union hd_B',
        Finset.union_sdiff_of_subset (B'_subset_B G u₁ u₂ ℓ), hB_u]
    have hB'_rest : ∑ v ∈ B' G u₁ u₂ ℓ, (G.degree v - degOn G {u₁, u₂} v) ≤
        b' * (d' + d2) := by
      calc ∑ v ∈ B' G u₁ u₂ ℓ, (G.degree v - degOn G {u₁, u₂} v)
          ≤ ∑ _ ∈ B' G u₁ u₂ ℓ, (d' + d2) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hdec := degree_eq_sum_six_parts (G := G) u₁ u₂ ℓ v
            have h2 : degOn G (B' G u₁ u₂ ℓ) v = 0 := h_zero_degOn
              (fun s hs t ht hadj ↦ Finset.disjoint_left.mp (hE1 s hs)
                ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj) (B'_subset_B G u₁ u₂ ℓ ht)) v hv
            have h3 : degOn G (B G u₁ u₂ \ B' G u₁ u₂ ℓ) v = 0 := h_zero_degOn
              (fun s hs t ht hadj ↦ Finset.disjoint_left.mp (hE1 s hs)
                ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj) (Finset.sdiff_subset ht)) v hv
            have h4 : degOn G (D' G u₁ u₂ ℓ) v ≤ d' := degOn_le_card G _ v
            have h5 : degOn G (D1 G u₁ u₂ ℓ) v = 0 := h_zero_degOn
              (fun s hs t ht hadj ↦ hE4 t ht s (B'_subset_B G u₁ u₂ ℓ hs) hadj.symm) v hv
            have h6 : degOn G (D2 G u₁ u₂ ℓ) v ≤ d2 := degOn_le_card G _ v
            omega
        _ = b' * (d' + d2) := by rw [Finset.sum_const, smul_eq_mul]
    have hBsdiff_rest : ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, (G.degree v - degOn G {u₁, u₂} v) ≤
        (b - b') * (d / 2 + 2 * ℓ + (b - b')) := by
      calc ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, (G.degree v - degOn G {u₁, u₂} v)
          ≤ ∑ _ ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, (d / 2 + 2 * ℓ + (b - b')) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hdec := degree_eq_sum_six_parts (G := G) u₁ u₂ ℓ v
            have hv' := Finset.mem_sdiff.mp hv
            have h2 : degOn G (B' G u₁ u₂ ℓ) v = 0 := h_zero_degOn
              (fun s hs t ht hadj ↦ Finset.disjoint_left.mp (hE1 t ht)
                ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm)
                (Finset.sdiff_subset hs)) v hv
            have h3 : degOn G (B G u₁ u₂ \ B' G u₁ u₂ ℓ) v ≤ b - b' := by
              have := degOn_le_card G (B G u₁ u₂ \ B' G u₁ u₂ ℓ) v; omega
            have hD_lt : 2 * degOn G (D G u₁ u₂) v < d + 4 * ℓ := by
              by_contra hge
              exact hv'.2 (mem_B'_iff.mpr ⟨hv'.1, by omega⟩)
            have hD_sum : degOn G (D' G u₁ u₂ ℓ) v + degOn G (D1 G u₁ u₂ ℓ) v +
                degOn G (D2 G u₁ u₂ ℓ) v = degOn G (D G u₁ u₂) v := by
              have hinter : ∀ S T : Finset V, Disjoint S T →
                  #(G.neighborFinset v ∩ (S ∪ T)) =
                    #(G.neighborFinset v ∩ S) + #(G.neighborFinset v ∩ T) := by
                intro S T hST
                rw [Finset.inter_union_distrib_left]
                exact Finset.card_union_of_disjoint
                  (Finset.disjoint_of_subset_left Finset.inter_subset_right
                    (Finset.disjoint_of_subset_right Finset.inter_subset_right hST))
              have ha := hinter _ _ (Finset.disjoint_union_left.mpr ⟨hD_part.2.1, hD_part.2.2.1⟩)
              have hb := hinter _ _ hD_part.1
              simp only [degOn_def, ← hD_part.2.2.2]
              omega
            omega
        _ = (b - b') * (d / 2 + 2 * ℓ + (b - b')) := by
            rw [Finset.sum_const, smul_eq_mul]; congr 1; omega
    have hsplit1 : ∑ v ∈ B' G u₁ u₂ ℓ, G.degree v =
        ∑ v ∈ B' G u₁ u₂ ℓ, degOn G {u₁, u₂} v +
        ∑ v ∈ B' G u₁ u₂ ℓ, (G.degree v - degOn G {u₁, u₂} v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hdec := degree_eq_sum_six_parts (G := G) u₁ u₂ ℓ v
      omega
    have hsplit2 : ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, G.degree v =
        ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, degOn G {u₁, u₂} v +
        ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, (G.degree v - degOn G {u₁, u₂} v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hdec := degree_eq_sum_six_parts (G := G) u₁ u₂ ℓ v
      omega
    have h2b2_le : 2 * b2 ≤ 2 * b := by omega
    have hsum_deg_b : ∑ v ∈ B' G u₁ u₂ ℓ, G.degree v +
        ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, G.degree v + 2 * b2 ≤
        2 * b + b' * (d' + d2) + (b - b') * (d / 2 + 2 * ℓ + (b - b')) := by
      rw [hsplit1, hsplit2]
      calc ∑ v ∈ B' G u₁ u₂ ℓ, degOn G {u₁, u₂} v +
            ∑ v ∈ B' G u₁ u₂ ℓ, (G.degree v - degOn G {u₁, u₂} v) +
            (∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, degOn G {u₁, u₂} v +
              ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, (G.degree v - degOn G {u₁, u₂} v)) + 2 * b2
          = (∑ v ∈ B' G u₁ u₂ ℓ, degOn G {u₁, u₂} v +
              ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, degOn G {u₁, u₂} v + 2 * b2) +
            (∑ v ∈ B' G u₁ u₂ ℓ, (G.degree v - degOn G {u₁, u₂} v) +
              ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, (G.degree v - degOn G {u₁, u₂} v)) := by ring
        _ = 2 * b + (∑ v ∈ B' G u₁ u₂ ℓ, (G.degree v - degOn G {u₁, u₂} v) +
              ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, (G.degree v - degOn G {u₁, u₂} v)) := by
            rw [hB_u_split, Nat.sub_add_cancel h2b2_le]
        _ ≤ 2 * b + (b' * (d' + d2) + (b - b') * (d / 2 + 2 * ℓ + (b - b'))) :=
            Nat.add_le_add_left (Nat.add_le_add hB'_rest hBsdiff_rest) (2 * b)
        _ = 2 * b + b' * (d' + d2) + (b - b') * (d / 2 + 2 * ℓ + (b - b')) := by ring
    have hmul_b : b' * (d' + d2 + 2) + (b - b') * (d / 2 + 2 * ℓ + 2 + (b - b')) =
        2 * b + b' * (d' + d2) + (b - b') * (d / 2 + 2 * ℓ + (b - b')) := by
      have hsub := Nat.add_sub_of_le (Finset.card_le_card (B'_subset_B G u₁ u₂ ℓ))
      have hsub' : b' + (b - b') = b := hsub
      calc b' * (d' + d2 + 2) + (b - b') * (d / 2 + 2 * ℓ + 2 + (b - b'))
          = 2 * (b' + (b - b')) + b' * (d' + d2) +
              (b - b') * (d / 2 + 2 * ℓ + (b - b')) := by ring
        _ = 2 * b + b' * (d' + d2) + (b - b') * (d / 2 + 2 * ℓ + (b - b')) := by rw [hsub']
    exact hsum_deg_b.trans_eq hmul_b.symm
  have hS_D' : ∑ v ∈ D' G u₁ u₂ ℓ, G.degree v ≤ d' * (b + d1) + d2 := by
    have hsum_step : ∑ v ∈ D' G u₁ u₂ ℓ, G.degree v =
        ∑ v ∈ D' G u₁ u₂ ℓ, (degOn G (B' G u₁ u₂ ℓ) v +
          degOn G (B G u₁ u₂ \ B' G u₁ u₂ ℓ) v + degOn G (D1 G u₁ u₂ ℓ) v +
          degOn G (D2 G u₁ u₂ ℓ) v) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hdec := degree_eq_sum_six_parts (G := G) u₁ u₂ ℓ v
      have h1 : degOn G {u₁, u₂} v = 0 := by
        rw [degOn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
        have hDv := mem_D_iff.mp (D'_subset_D G u₁ u₂ ℓ hv)
        rcases Finset.mem_insert.mp hx.2 with rfl | hx2
        · exact hDv.2.2.1 hx.1.symm
        · rw [Finset.mem_singleton] at hx2; subst hx2
          exact hDv.2.2.2 hx.1.symm
      have h4 : degOn G (D' G u₁ u₂ ℓ) v = 0 := h_zero_degOn hE2 v hv
      omega
    have hcomm : ∑ v ∈ D' G u₁ u₂ ℓ, degOn G (D2 G u₁ u₂ ℓ) v ≤ d2 := by
      rw [sum_degOn_comm hD_part.2.1]
      exact sum_D2_degOn_D'_le u₁ u₂ ℓ
    have hper : ∀ v ∈ D' G u₁ u₂ ℓ,
        degOn G (B' G u₁ u₂ ℓ) v + degOn G (B G u₁ u₂ \ B' G u₁ u₂ ℓ) v +
          degOn G (D1 G u₁ u₂ ℓ) v ≤ b + d1 := fun v _ ↦ by
      have hB1 := degOn_le_card G (B' G u₁ u₂ ℓ) v
      have hB2 := degOn_le_card G (B G u₁ u₂ \ B' G u₁ u₂ ℓ) v
      have hD1 := degOn_le_card G (D1 G u₁ u₂ ℓ) v
      omega
    calc ∑ v ∈ D' G u₁ u₂ ℓ, G.degree v
        = ∑ v ∈ D' G u₁ u₂ ℓ, (degOn G (B' G u₁ u₂ ℓ) v +
            degOn G (B G u₁ u₂ \ B' G u₁ u₂ ℓ) v + degOn G (D1 G u₁ u₂ ℓ) v) +
          ∑ v ∈ D' G u₁ u₂ ℓ, degOn G (D2 G u₁ u₂ ℓ) v := by
            rw [hsum_step, ← Finset.sum_add_distrib]
      _ ≤ ∑ _ ∈ D' G u₁ u₂ ℓ, (b + d1) + d2 :=
          Nat.add_le_add (Finset.sum_le_sum hper) hcomm
      _ = d' * (b + d1) + d2 := by rw [Finset.sum_const, smul_eq_mul]
  have hS_D1 : ∑ v ∈ D1 G u₁ u₂ ℓ, G.degree v ≤ d1 * (d' + d2) := by
    calc ∑ v ∈ D1 G u₁ u₂ ℓ, G.degree v
        ≤ ∑ _ ∈ D1 G u₁ u₂ ℓ, (d' + d2) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hdec := degree_eq_sum_six_parts (G := G) u₁ u₂ ℓ v
          have h1 : degOn G {u₁, u₂} v = 0 := by
            rw [degOn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
            have hDv := mem_D_iff.mp (D1_subset_D G u₁ u₂ ℓ hv)
            rcases Finset.mem_insert.mp hx.2 with rfl | hx2
            · exact hDv.2.2.1 hx.1.symm
            · rw [Finset.mem_singleton] at hx2; subst hx2
              exact hDv.2.2.2 hx.1.symm
          have h2 : degOn G (B' G u₁ u₂ ℓ) v = 0 := h_zero_degOn
            (fun s hs t ht hadj ↦ hE4 s hs t (B'_subset_B G u₁ u₂ ℓ ht) hadj) v hv
          have h3 : degOn G (B G u₁ u₂ \ B' G u₁ u₂ ℓ) v = 0 := h_zero_degOn
            (fun s hs t ht hadj ↦ hE4 s hs t (Finset.sdiff_subset ht) hadj) v hv
          have h4 : degOn G (D' G u₁ u₂ ℓ) v ≤ d' := degOn_le_card G _ v
          have h5 : degOn G (D1 G u₁ u₂ ℓ) v = 0 := h_zero_degOn hE3 v hv
          have h6 : degOn G (D2 G u₁ u₂ ℓ) v ≤ d2 := degOn_le_card G _ v
          omega
      _ = d1 * (d' + d2) := by rw [Finset.sum_const, smul_eq_mul]
  have hS_D2 : ∑ v ∈ D2 G u₁ u₂ ℓ, G.degree v ≤
      d2 * (1 + d2 + d1 + b / 2 + 2 + 2 * ℓ) := by
    calc ∑ v ∈ D2 G u₁ u₂ ℓ, G.degree v
        ≤ ∑ _ ∈ D2 G u₁ u₂ ℓ, (1 + d2 + d1 + b / 2 + 2 + 2 * ℓ) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hdec := degree_eq_sum_six_parts (G := G) u₁ u₂ ℓ v
          have hv' := mem_D2_iff.mp hv
          have h1 : degOn G {u₁, u₂} v = 0 := by
            rw [degOn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
            have hDv := mem_D_iff.mp hv'.1
            rcases Finset.mem_insert.mp hx.2 with rfl | hx2
            · exact hDv.2.2.1 hx.1.symm
            · rw [Finset.mem_singleton] at hx2; subst hx2
              exact hDv.2.2.2 hx.1.symm
          have hB_lt : 2 * degOn G (B G u₁ u₂) v < b + 4 * ℓ := by
            by_contra hge
            exact hv'.2.1 (mem_D'_iff.mpr ⟨hv'.1, by omega⟩)
          have hB_sum : degOn G (B' G u₁ u₂ ℓ) v +
              degOn G (B G u₁ u₂ \ B' G u₁ u₂ ℓ) v = degOn G (B G u₁ u₂) v := by
            rw [degOn_def, degOn_def, degOn_def, ← Finset.card_union_of_disjoint
              (Finset.disjoint_of_subset_left Finset.inter_subset_right
                (Finset.disjoint_of_subset_right Finset.inter_subset_right hd_B')),
              ← Finset.inter_union_distrib_left,
              Finset.union_sdiff_of_subset (B'_subset_B G u₁ u₂ ℓ)]
          have h4 : degOn G (D' G u₁ u₂ ℓ) v ≤ 1 := by omega
          have h5 : degOn G (D1 G u₁ u₂ ℓ) v ≤ d1 := degOn_le_card G _ v
          have h6 : degOn G (D2 G u₁ u₂ ℓ) v ≤ d2 := degOn_le_card G _ v
          omega
      _ = d2 * (1 + d2 + d1 + b / 2 + 2 + 2 * ℓ) := by rw [Finset.sum_const, smul_eq_mul]
  calc ∑ v : V, G.degree v + 2 * b2
      = ∑ v ∈ ({u₁, u₂} : Finset V), G.degree v +
          (∑ v ∈ B' G u₁ u₂ ℓ, G.degree v +
            ∑ v ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, G.degree v + 2 * b2) +
          ∑ v ∈ D' G u₁ u₂ ℓ, G.degree v +
          ∑ v ∈ D1 G u₁ u₂ ℓ, G.degree v +
          ∑ v ∈ D2 G u₁ u₂ ℓ, G.degree v := by rw [hS_split]; ring
    _ ≤ 2 * (b - b2 + α) +
          (b' * (d' + d2 + 2) + (b - b') * (d / 2 + 2 * ℓ + 2 + (b - b'))) +
          (d' * (b + d1) + d2) + d1 * (d' + d2) +
          d2 * (1 + d2 + d1 + b / 2 + 2 + 2 * ℓ) := by
          rw [hS_u]
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.add_le_add (le_refl _) hS_B_exact) hS_D') hS_D1) hS_D2
    _ = 2 * (b - b2 + α) + b' * (d' + d2 + 2) +
          (b - b') * (d / 2 + 2 * ℓ + 2 + (b - b')) +
          (d' * (b + d1) + d2) + d1 * (d' + d2) +
          d2 * (1 + d2 + d1 + b / 2 + 2 + 2 * ℓ) := by ring

/-- Purely algebraic tightening (`main.tex` L637–651):
`S + 4 * b₂ ≤ 2 * n * (n + 1) + 2 * α`, and `2 * n * (n + 1) ≤ S` forces `b' = b`,
`d1 = 0`, `d2 = 0`, `b2 = 0`, and `{b, d' + 2} = {n, n + 1}`. -/
private theorem degree_sum_algebraic_exact
    {b b' b2 d d' d1 d2 α ℓ n S : ℕ}
    (hV : 2 + b + d = 2 * n + 1) (hb_split : b' ≤ b) (hb2_le : b2 ≤ b)
    (hd_split : d' + d1 + d2 = d) (hα : α ≤ 1) (hℓ : 2 ≤ ℓ)
    (hneg1 : d1 + 2 * ℓ + (b - b') + 4 ≤ d / 2)
    (hneg2 : d2 + 7 + 2 * ℓ ≤ b / 2)
    (hS : S + 2 * b2 ≤ 2 * (b - b2 + α) + b' * (d' + d2 + 2) +
        (b - b') * (d / 2 + 2 * ℓ + 2 + (b - b')) +
        (d' * (b + d1) + d2) + d1 * (d' + d2) +
        d2 * (1 + d2 + d1 + b / 2 + 2 + 2 * ℓ)) :
    S + 4 * b2 ≤ 2 * n * (n + 1) + 2 * α ∧
      (2 * n * (n + 1) ≤ S →
        b' = b ∧ d1 = 0 ∧ d2 = 0 ∧ b2 = 0 ∧
        ((b = n ∧ d' + 2 = n + 1) ∨ (b = n + 1 ∧ d' + 2 = n))) := by
  have hS_z : (S : ℤ) + 2 * (b2 : ℤ) ≤ 2 * ((b : ℤ) - (b2 : ℤ) + (α : ℤ)) +
      (b' : ℤ) * ((d' : ℤ) + (d2 : ℤ) + 2) +
      ((b : ℤ) - (b' : ℤ)) * ((d : ℤ) / 2 + 2 * (ℓ : ℤ) + 2 + ((b : ℤ) - (b' : ℤ))) +
      ((d' : ℤ) * ((b : ℤ) + (d1 : ℤ)) + (d2 : ℤ)) + (d1 : ℤ) * ((d' : ℤ) + (d2 : ℤ)) +
      (d2 : ℤ) * (1 + (d2 : ℤ) + (d1 : ℤ) + (b : ℤ) / 2 + 2 + 2 * (ℓ : ℤ)) := by
    have hcast : (S : ℤ) + 2 * (b2 : ℤ) ≤ ((2 * (b - b2 + α) + b' * (d' + d2 + 2) +
        (b - b') * (d / 2 + 2 * ℓ + 2 + (b - b')) +
        (d' * (b + d1) + d2) + d1 * (d' + d2) +
        d2 * (1 + d2 + d1 + b / 2 + 2 + 2 * ℓ) : ℕ) : ℤ) := by exact_mod_cast hS
    push_cast [Nat.cast_sub hb2_le, Nat.cast_sub hb_split] at hcast
    exact hcast
  have hV_z : (2 : ℤ) + (b : ℤ) + (d : ℤ) = 2 * (n : ℤ) + 1 := by exact_mod_cast hV
  have hd_z : (d' : ℤ) + (d1 : ℤ) + (d2 : ℤ) = (d : ℤ) := by exact_mod_cast hd_split
  have hbb'_nn : (0 : ℤ) ≤ (b : ℤ) - (b' : ℤ) := by omega
  have hd2_nn : (0 : ℤ) ≤ (d2 : ℤ) := Int.natCast_nonneg _
  have hd1_nn : (0 : ℤ) ≤ (d1 : ℤ) := Int.natCast_nonneg _
  have hℓ_z : (2 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
  have hneg1_z : (d1 : ℤ) + 2 * (ℓ : ℤ) + ((b : ℤ) - (b' : ℤ)) + 4 ≤ (d : ℤ) / 2 := by omega
  have hneg2_z : (d2 : ℤ) + 7 + 2 * (ℓ : ℤ) ≤ (b : ℤ) / 2 := by omega
  have hgap1 : (d : ℤ) / 2 + 2 * (ℓ : ℤ) + 2 + ((b : ℤ) - (b' : ℤ)) + 4 ≤
      (d' : ℤ) + (d2 : ℤ) + 2 := by omega
  have hterm1 : ((b : ℤ) - (b' : ℤ)) * ((d : ℤ) / 2 + 2 * (ℓ : ℤ) + 2 + ((b : ℤ) - (b' : ℤ))) +
      4 * ((b : ℤ) - (b' : ℤ)) ≤ ((b : ℤ) - (b' : ℤ)) * ((d' : ℤ) + (d2 : ℤ) + 2) := by
    have hmul := mul_le_mul_of_nonneg_left hgap1 hbb'_nn
    linarith only [hmul]
  have hgap2 : 1 + (1 + (d2 : ℤ) + (d1 : ℤ) + (b : ℤ) / 2 + 2 + 2 * (ℓ : ℤ)) + 3 ≤
      (b : ℤ) + (d1 : ℤ) := by omega
  have hterm2 : (d2 : ℤ) + (d2 : ℤ) * (1 + (d2 : ℤ) + (d1 : ℤ) + (b : ℤ) / 2 + 2 + 2 * (ℓ : ℤ)) +
      3 * (d2 : ℤ) ≤ (d2 : ℤ) * ((b : ℤ) + (d1 : ℤ)) := by
    have hmul := mul_le_mul_of_nonneg_left hgap2 hd2_nn
    linarith only [hmul]
  set x1 : ℤ := (d' : ℤ) + (d2 : ℤ)
  set x2 : ℤ := (d1 : ℤ) + (b : ℤ)
  have halg : (b' : ℤ) * ((d' : ℤ) + (d2 : ℤ) + 2) +
      ((b : ℤ) - (b' : ℤ)) * ((d' : ℤ) + (d2 : ℤ) + 2) +
      (d' : ℤ) * ((b : ℤ) + (d1 : ℤ)) + (d1 : ℤ) * ((d' : ℤ) + (d2 : ℤ)) +
      (d2 : ℤ) * ((b : ℤ) + (d1 : ℤ)) + 2 * (b : ℤ) =
      2 * x2 * (x1 + 2) - 4 * (d1 : ℤ) := by dsimp [x1, x2]; ring
  have hS_clean : (S : ℤ) + 4 * (b2 : ℤ) - 2 * (α : ℤ) + 4 * (d1 : ℤ) +
      4 * ((b : ℤ) - (b' : ℤ)) + 3 * (d2 : ℤ) ≤ 2 * x2 * (x1 + 2) := by
    linarith only [hS_z, hterm1, hterm2, halg]
  have hx_sum : x2 + (x1 + 2) = 2 * (n : ℤ) + 1 := by
    dsimp [x1, x2]; linarith only [hV_z, hd_z]
  have hsq_id : 4 * (2 * x2 * (x1 + 2)) =
      2 * (x2 + (x1 + 2)) ^ 2 - 2 * (x2 - (x1 + 2)) ^ 2 := by ring
  have hdiff_sq : (1 : ℤ) ≤ (x2 - (x1 + 2)) ^ 2 := by
    have hodd : x2 - (x1 + 2) ≠ 0 := by omega
    have h1 : 1 ≤ |x2 - (x1 + 2)| := Int.one_le_abs hodd
    have h2 : 1 ≤ |x2 - (x1 + 2)| ^ 2 := by
      calc (1 : ℤ) = 1 * 1 := by ring
        _ ≤ |x2 - (x1 + 2)| * |x2 - (x1 + 2)| := mul_le_mul h1 h1 (by norm_num) (abs_nonneg _)
        _ = |x2 - (x1 + 2)| ^ 2 := (sq _).symm
    rwa [sq_abs] at h2
  have hbound_x : 2 * x2 * (x1 + 2) ≤ 2 * (n : ℤ) * ((n : ℤ) + 1) := by
    have h4 : 4 * (2 * x2 * (x1 + 2)) ≤ 4 * (2 * (n : ℤ) * ((n : ℤ) + 1)) := by
      rw [hsq_id, hx_sum]
      have hexp : 2 * (2 * (n : ℤ) + 1) ^ 2 - 2 = 4 * (2 * (n : ℤ) * ((n : ℤ) + 1)) := by ring
      linarith only [hdiff_sq, hexp]
    linarith only [h4]
  have hmain_z : (S : ℤ) + 4 * (b2 : ℤ) ≤ 2 * (n : ℤ) * ((n : ℤ) + 1) + 2 * (α : ℤ) := by
    linarith only [hS_clean, hbound_x, hd1_nn, hbb'_nn, hd2_nn]
  refine ⟨by exact_mod_cast hmain_z, fun hSeq ↦ ?_⟩
  have hSeq_z : 2 * (n : ℤ) * ((n : ℤ) + 1) ≤ (S : ℤ) := by exact_mod_cast hSeq
  have hα_z : (α : ℤ) ≤ 1 := by exact_mod_cast hα
  have hb2_nn : (0 : ℤ) ≤ (b2 : ℤ) := Int.natCast_nonneg _
  have hd1_0 : (d1 : ℤ) = 0 := by omega
  have hbb'_0 : (b : ℤ) = (b' : ℤ) := by omega
  have hd2_0 : (d2 : ℤ) = 0 := by omega
  have hb2_0 : (b2 : ℤ) = 0 := by omega
  have hdiff_lt9 : (x2 - (x1 + 2)) ^ 2 < 9 := by
    have h2x_lb : 2 * (n : ℤ) * ((n : ℤ) + 1) - 2 ≤ 2 * x2 * (x1 + 2) := by
      linarith only [hS_clean, hSeq_z, hα_z, hb2_nn, hd1_nn, hbb'_nn, hd2_nn]
    by_contra h9
    have h4 : 4 * (2 * x2 * (x1 + 2)) ≤ 4 * (2 * (n : ℤ) * ((n : ℤ) + 1)) - 16 := by
      rw [hsq_id, hx_sum]
      have hexp : 2 * (2 * (n : ℤ) + 1) ^ 2 - 2 = 4 * (2 * (n : ℤ) * ((n : ℤ) + 1)) := by ring
      linarith only [h9, hexp]
    linarith only [h4, h2x_lb]
  have hdiff_eq1 : (x2 - (x1 + 2)) ^ 2 = 1 := by
    have hmod : (x2 - (x1 + 2)) ^ 2 = 1 ∨ 9 ≤ (x2 - (x1 + 2)) ^ 2 := by
      have hodd : x2 - (x1 + 2) ≠ 0 := by omega
      have h1 : 1 ≤ |x2 - (x1 + 2)| := Int.one_le_abs hodd
      rcases eq_or_lt_of_le h1 with h | h
      · left
        have hsq : |x2 - (x1 + 2)| ^ 2 = 1 ^ 2 := by rw [← h]
        simpa [sq_abs] using hsq
      · right
        have h2 : 2 ≤ |x2 - (x1 + 2)| := by omega
        have hodd_abs : |x2 - (x1 + 2)| ≠ 2 := by
          intro heq
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp heq with hpm | hpm <;> omega
        have h3 : 3 ≤ |x2 - (x1 + 2)| := by omega
        have h9 : 9 ≤ |x2 - (x1 + 2)| ^ 2 := by
          calc (9 : ℤ) = 3 * 3 := by ring
            _ ≤ |x2 - (x1 + 2)| * |x2 - (x1 + 2)| := mul_le_mul h3 h3 (by norm_num) (abs_nonneg _)
            _ = |x2 - (x1 + 2)| ^ 2 := (sq _).symm
        rwa [sq_abs] at h9
    omega
  have hpm : x2 - (x1 + 2) = 1 ∨ x2 - (x1 + 2) = -1 := by
    have hfac : (x2 - (x1 + 2) - 1) * (x2 - (x1 + 2) + 1) = 0 := by
      linarith only [hdiff_eq1]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rcases hpm with h1 | hm1
  · right
    dsimp [x1, x2] at h1 hx_sum
    omega
  · left
    dsimp [x1, x2] at hm1 hx_sum
    omega

/-- Eliminating `α = 1` (`G.Adj u₁ u₂`) when `B' = B`, `D1 = ∅`, `D2 = ∅`, `B2 = ∅`
(`B = B12`), `{#B, #D' + 2} = {n, n + 1}`, and `2n(n+1) ≤ ∑ v, G.degree v`:
almost every vertex in `B'` has degree `#D + 2`, leaving `ℓ + 1` vertices `t₀, ..., t_ℓ ∈ B'`
of equal degree joined by `t₀ — u₁ — u₂ — t₁ — w₁ — ... — t_ℓ` of length `2ℓ + 1`. -/
private theorem alpha_one_extremal_false {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hadj : G.Adj u₁ u₂) (hB'eq : B' G u₁ u₂ ℓ = B G u₁ u₂)
    (hD1eq : D1 G u₁ u₂ ℓ = ∅) (hD2eq : D2 G u₁ u₂ ℓ = ∅)
    (hb2_0 : #(B2 G u₁ u₂) = 0)
    (hpart_n : (#(B G u₁ u₂) = n ∧ #(D' G u₁ u₂ ℓ) + 2 = n + 1) ∨
      (#(B G u₁ u₂) = n + 1 ∧ #(D' G u₁ u₂ ℓ) + 2 = n))
    (hS_ge : 2 * n * (n + 1) ≤ ∑ v : V, G.degree v) : False := by
  obtain ⟨hb12, _, _, hBD, _, _, _⟩ := eq_using_c hV hu_ne hdeg hβ
  obtain ⟨hE1, hE2, _, _⟩ := claim_empty_sets hV hE hℓ hn hu_ne hdeg hβ hfree
  have hD_eq : D' G u₁ u₂ ℓ = D G u₁ u₂ := by
    have hp := (D_partition G u₁ u₂ ℓ).2.2.2
    rw [hD1eq, hD2eq, Finset.union_empty, Finset.union_empty] at hp
    exact hp
  have hb1_0 : #(B1 G u₁ u₂) = 0 := by omega
  have hB_eq_B12 : B G u₁ u₂ = B12 G u₁ u₂ := by
    have h1 : B1 G u₁ u₂ = ∅ := Finset.card_eq_zero.mp hb1_0
    have h2 : B2 G u₁ u₂ = ∅ := Finset.card_eq_zero.mp hb2_0
    ext x
    simp only [mem_B_iff, mem_B12_iff]
    constructor
    · rintro ⟨hx1, hx2, ha1 | ha2⟩
      · by_cases h : G.Adj u₂ x
        · exact ⟨ha1, h⟩
        · have hxB1 : x ∈ B1 G u₁ u₂ := mem_B1_iff.mpr ⟨hx2, ha1, h⟩
          rw [h1] at hxB1; exact absurd hxB1 (Finset.notMem_empty _)
      · by_cases h : G.Adj u₁ x
        · exact ⟨h, ha2⟩
        · have hxB2 : x ∈ B2 G u₁ u₂ := mem_B2_iff.mpr ⟨hx1, ha2, h⟩
          rw [h2] at hxB2; exact absurd hxB2 (Finset.notMem_empty _)
    · rintro ⟨ha1, ha2⟩
      exact ⟨ha1.ne.symm, ha2.ne.symm, Or.inl ha1⟩
  have hD'_card : #(D' G u₁ u₂ ℓ) = #(D G u₁ u₂) := by rw [hD_eq]
  have hS_prod_eq : 2 * #(B G u₁ u₂) + 2 + #(B G u₁ u₂) * (#(D G u₁ u₂) + 2) +
      #(D G u₁ u₂) * #(B G u₁ u₂) = 2 * n * (n + 1) + 2 := by
    rcases hpart_n with ⟨hbn, hdn⟩ | ⟨hbn, hdn⟩
    · have hdz : (#(D G u₁ u₂) : ℤ) = (n : ℤ) - 1 := by omega
      have hbz : (#(B G u₁ u₂) : ℤ) = (n : ℤ) := by omega
      zify
      rw [hbz, hdz]
      ring
    · have hdz : (#(D G u₁ u₂) : ℤ) = (n : ℤ) - 2 := by omega
      have hbz : (#(B G u₁ u₂) : ℤ) = (n : ℤ) + 1 := by omega
      zify
      rw [hbz, hdz]
      ring
  have hu_deg_eq : G.degree u₁ = #(B G u₁ u₂) + 1 := by
    have h1 := (eq_using_c hV hu_ne hdeg hβ).2.1
    have h2 := (eq_using_c hV hu_ne hdeg hβ).2.2.2.2.2.2
    have hα1 : adjInd G u₁ u₂ = 1 := by simp [adjInd_def, hadj]
    have hB_card : #(B G u₁ u₂) = #(B12 G u₁ u₂) := by rw [hB_eq_B12]
    omega
  have hdeg_B_le : ∀ v ∈ B G u₁ u₂, G.degree v ≤ #(D G u₁ u₂) + 2 := by
    intro v hv
    have hdec := degree_eq_sum_six_parts (G := G) u₁ u₂ ℓ v
    have hvB' : v ∈ B' G u₁ u₂ ℓ := hB'eq ▸ hv
    have h1 : degOn G {u₁, u₂} v ≤ 2 :=
      le_trans (degOn_le_card G {u₁, u₂} v) Finset.card_le_two
    have h2 : degOn G (B' G u₁ u₂ ℓ) v = 0 := by
      rw [degOn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      exact Finset.disjoint_left.mp (hE1 v hvB')
        ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1) (B'_subset_B G u₁ u₂ ℓ hw.2)
    have h3 : B G u₁ u₂ \ B' G u₁ u₂ ℓ = ∅ := by rw [hB'eq, Finset.sdiff_self]
    have h4 : degOn G (D' G u₁ u₂ ℓ) v ≤ #(D G u₁ u₂) := by
      rw [← hD'_card]; exact degOn_le_card G _ v
    have hzero : degOn G (∅ : Finset V) v = 0 := by simp [degOn_def]
    rw [h3, hD1eq, hD2eq, hzero] at hdec
    omega
  have hdeg_D_le : ∀ w ∈ D G u₁ u₂, G.degree w ≤ #(B G u₁ u₂) := by
    intro w hw
    have hdec := degree_eq_sum_six_parts (G := G) u₁ u₂ ℓ w
    have hwD' : w ∈ D' G u₁ u₂ ℓ := hD_eq ▸ hw
    have h1 : degOn G {u₁, u₂} w = 0 := by
      rw [degOn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
      have hDw := mem_D_iff.mp hw
      rcases Finset.mem_insert.mp hx.2 with rfl | hx2
      · exact hDw.2.2.1 hx.1.symm
      · rw [Finset.mem_singleton] at hx2; subst hx2
        exact hDw.2.2.2 hx.1.symm
    have h3 : B G u₁ u₂ \ B' G u₁ u₂ ℓ = ∅ := by rw [hB'eq, Finset.sdiff_self]
    have h4 : degOn G (D' G u₁ u₂ ℓ) w = 0 := by
      rw [degOn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
      exact hE2 w hwD' z hz.2 hz.1
    have h2 : degOn G (B' G u₁ u₂ ℓ) w ≤ #(B G u₁ u₂) := by
      rw [hB'eq]; exact degOn_le_card G _ w
    rw [h3, hD1eq, hD2eq] at hdec
    have hzero3 : degOn G (∅ : Finset V) w = 0 := by simp [degOn_def]
    rw [h1, h4, hzero3, add_zero, zero_add] at hdec
    exact hdec ▸ h2
  have hd_uB : Disjoint ({u₁, u₂} : Finset V) (B G u₁ u₂) := by
    rw [Finset.disjoint_left]; intro x hx hxB
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact (mem_B_iff.mp hxB).1 rfl
    · rw [Finset.mem_singleton] at hx2; subst hx2
      exact (mem_B_iff.mp hxB).2.1 rfl
  have hS_split : ∑ v : V, G.degree v =
      ∑ v ∈ ({u₁, u₂} : Finset V), G.degree v +
      ∑ v ∈ B G u₁ u₂, G.degree v +
      ∑ v ∈ D G u₁ u₂, G.degree v := by
    have hcov : ({u₁, u₂} : Finset V) ∪ B G u₁ u₂ ∪ D G u₁ u₂ = Finset.univ := by
      rw [← B_pair_union_D G u₁ u₂]
      ext x; simp [or_comm]
    have hdisj1 : Disjoint (({u₁, u₂} : Finset V) ∪ B G u₁ u₂) (D G u₁ u₂) := by
      rw [Finset.union_comm]
      exact B_pair_disjoint_D G u₁ u₂
    rw [← hcov, Finset.sum_union hdisj1, Finset.sum_union hd_uB]
  have hS_u : ∑ v ∈ ({u₁, u₂} : Finset V), G.degree v = 2 * #(B G u₁ u₂) + 2 := by
    rw [Finset.sum_pair hu_ne, ← hdeg, hu_deg_eq]; ring
  have hS_D : ∑ w ∈ D G u₁ u₂, G.degree w ≤ #(D G u₁ u₂) * #(B G u₁ u₂) := by
    calc ∑ w ∈ D G u₁ u₂, G.degree w
        ≤ ∑ _ ∈ D G u₁ u₂, #(B G u₁ u₂) := Finset.sum_le_sum hdeg_D_le
      _ = #(D G u₁ u₂) * #(B G u₁ u₂) := by rw [Finset.sum_const, smul_eq_mul]
  set B_good : Finset V := (B G u₁ u₂).filter fun v ↦ G.degree v = #(D G u₁ u₂) + 2
  set B_bad : Finset V := (B G u₁ u₂).filter fun v ↦ G.degree v < #(D G u₁ u₂) + 2
  have hB_sum_bound :
      ∑ v ∈ B G u₁ u₂, G.degree v ≤ #(B G u₁ u₂) * (#(D G u₁ u₂) + 2) - #B_bad := by
    have hpart : B_good ∪ B_bad = B G u₁ u₂ ∧ Disjoint B_good B_bad := by
      constructor
      · ext v
        simp only [Finset.mem_union, Finset.mem_filter, B_good, B_bad]
        constructor
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
        · intro hv
          have := hdeg_B_le v hv
          by_cases heq : G.degree v = #(D G u₁ u₂) + 2
          · exact Or.inl ⟨hv, heq⟩
          · exact Or.inr ⟨hv, by omega⟩
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 := (Finset.mem_filter.mp hv1).2
        have h2 := (Finset.mem_filter.mp hv2).2
        omega
    have h1 : ∑ v ∈ B_good, G.degree v = #B_good * (#(D G u₁ u₂) + 2) := by
      calc ∑ v ∈ B_good, G.degree v
          = ∑ _ ∈ B_good, (#(D G u₁ u₂) + 2) :=
              Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = #B_good * (#(D G u₁ u₂) + 2) := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : ∑ v ∈ B_bad, G.degree v ≤ #B_bad * (#(D G u₁ u₂) + 1) := by
      calc ∑ v ∈ B_bad, G.degree v
          ≤ ∑ _ ∈ B_bad, (#(D G u₁ u₂) + 1) :=
              Finset.sum_le_sum fun v hv ↦ by
                have := (Finset.mem_filter.mp hv).2; omega
        _ = #B_bad * (#(D G u₁ u₂) + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_b : #B_good + #B_bad = #(B G u₁ u₂) := by
      rw [← Finset.card_union_of_disjoint hpart.2, hpart.1]
    have hmul_b : #B_good * (#(D G u₁ u₂) + 2) + #B_bad * (#(D G u₁ u₂) + 1) + #B_bad =
        #(B G u₁ u₂) * (#(D G u₁ u₂) + 2) := by
      calc #B_good * (#(D G u₁ u₂) + 2) + #B_bad * (#(D G u₁ u₂) + 1) + #B_bad
          = (#B_good + #B_bad) * (#(D G u₁ u₂) + 2) := by ring
        _ = #(B G u₁ u₂) * (#(D G u₁ u₂) + 2) := by rw [hcard_b]
    have hsum_add : ∑ v ∈ B G u₁ u₂, G.degree v + #B_bad ≤
        #(B G u₁ u₂) * (#(D G u₁ u₂) + 2) := by
      calc ∑ v ∈ B G u₁ u₂, G.degree v + #B_bad
          = ∑ v ∈ B_good ∪ B_bad, G.degree v + #B_bad := by rw [hpart.1]
        _ = ∑ v ∈ B_good, G.degree v + ∑ v ∈ B_bad, G.degree v + #B_bad := by
            rw [Finset.sum_union hpart.2]
        _ ≤ #B_good * (#(D G u₁ u₂) + 2) + #B_bad * (#(D G u₁ u₂) + 1) + #B_bad :=
            Nat.add_le_add_right (Nat.add_le_add (le_of_eq h1) h2) _
        _ = #(B G u₁ u₂) * (#(D G u₁ u₂) + 2) := hmul_b
    exact Nat.le_sub_of_add_le hsum_add
  have hB_bad_le2 : #B_bad ≤ 2 := by
    have hbb_le : #B_bad ≤ #(B G u₁ u₂) * (#(D G u₁ u₂) + 2) := by
      have hcard_b : #B_good + #B_bad = #(B G u₁ u₂) := by
        have hdisj : Disjoint B_good B_bad := by
          rw [Finset.disjoint_left]; intro v h1 h2
          have a := (Finset.mem_filter.mp h1).2
          have b := (Finset.mem_filter.mp h2).2
          omega
        have hu : B_good ∪ B_bad = B G u₁ u₂ := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter, B_good, B_bad]
          constructor
          · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          · intro hv
            have := hdeg_B_le v hv
            by_cases h : G.degree v = #(D G u₁ u₂) + 2
            · exact Or.inl ⟨hv, h⟩
            · exact Or.inr ⟨hv, by omega⟩
        rw [← Finset.card_union_of_disjoint hdisj, hu]
      exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hB_good_ge : ℓ + 1 ≤ #B_good := by
    have hcard_b : #B_good + #B_bad = #(B G u₁ u₂) := by
      have hdisj : Disjoint B_good B_bad := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        omega
      have hu : B_good ∪ B_bad = B G u₁ u₂ := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, B_good, B_bad]
        constructor
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
        · intro hv
          have := hdeg_B_le v hv
          by_cases h : G.degree v = #(D G u₁ u₂) + 2
          · exact Or.inl ⟨hv, h⟩
          · exact Or.inr ⟨hv, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hu]
    have hpow : (500 * ℓ) ^ 20 ≤ n := by simpa [thresholdPoly_eq] using hn
    have h500 : 500 * ℓ ≤ (500 * ℓ) ^ 20 := Nat.le_self_pow (by decide) _
    have hℓn : ℓ + 3 ≤ n := by omega
    rcases hpart_n with ⟨hbn, _⟩ | ⟨hbn, _⟩ <;> omega
  have : Nonempty V := ⟨u₁⟩
  obtain ⟨g, hg_mem, hg_inj⟩ := exists_inj_seq_of_card_ge hB_good_ge
  let t : ℕ → V := fun i ↦ g i
  have ht_B' : ∀ i ≤ ℓ - 1, t (i + 1) ∈ B' G u₁ u₂ ℓ := fun i hi ↦ by
    rw [hB'eq]
    exact (Finset.mem_filter.mp (hg_mem (i + 1) (by omega))).1
  have ht_inj : ∀ a ≤ ℓ - 1, ∀ b ≤ ℓ - 1, t (a + 1) = t (b + 1) → a = b :=
    fun a ha b hb heq ↦ by
      have := hg_inj (a + 1) (by omega) (b + 1) (by omega) heq
      omega
  have hdisjBD : Disjoint (B' G u₁ u₂ ℓ) (D G u₁ u₂) :=
    Finset.disjoint_of_subset_left (B'_subset_B G u₁ u₂ ℓ) (B_disjoint_D G u₁ u₂)
  have hdeg_t : ∀ i ≤ ℓ - 1, #(D G u₁ u₂) + 4 * ℓ ≤ 2 * degOn G (D G u₁ u₂) (t (i + 1)) :=
    fun i hi ↦ (mem_B'_iff.mp (ht_B' i hi)).2
  obtain ⟨p, usedD, hp, hplen, _, hused_spec, hpsupp⟩ :=
    exists_alternating_path_of_common_nbrs hdisjBD (fun i ↦ t (i + 1)) ∅ (ℓ - 1)
      ht_B' ht_inj (common_nbr_of_half_plus_two_ell hdeg_t (by simp; omega))
  have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
  let p' : G.Walk (t 1) (t ℓ) := p.copy rfl (congrArg t hℓ1)
  have hp' : p'.IsPath := (SimpleGraph.Walk.isPath_copy p rfl (congrArg t hℓ1)).mpr hp
  have hp'len : p'.length = 2 * (ℓ - 1) := by simp [p', hplen]
  have hp'_supp : ∀ z : V, z ∈ p'.support → z ∈ p.support := by
    intro z hz; simpa [p'] using hz
  have ht0_good := hg_mem 0 (by omega)
  have htℓ_good := hg_mem ℓ (by omega)
  have ht0_B12 : t 0 ∈ B12 G u₁ u₂ :=
    hB_eq_B12 ▸ (Finset.mem_filter.mp ht0_good).1
  have ht1_B12 : t 1 ∈ B12 G u₁ u₂ := by
    have := (Finset.mem_filter.mp (hg_mem 1 (by omega))).1
    exact hB_eq_B12 ▸ this
  have ht0_not_p : t 0 ∉ p'.support := fun hm ↦ by
    rcases hpsupp (t 0) (hp'_supp _ hm) with hmU | ⟨i, hi, hti⟩
    · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂)
        (Finset.mem_filter.mp ht0_good).1 (hused_spec (t 0) hmU).1
    · have := hg_inj 0 (by omega) (i + 1) (by omega) hti
      omega
  have hu_not_p : ∀ u : V, (u = u₁ ∨ u = u₂) → u ∉ p'.support := fun u hu hm ↦ by
    rcases hpsupp u (hp'_supp _ hm) with hmU | ⟨i, hi, hui⟩
    · have huD := mem_D_iff.mp (hused_spec u hmU).1
      rcases hu with rfl | rfl
      · exact huD.1 rfl
      · exact huD.2.1 rfl
    · have huB := mem_B_iff.mp (B'_subset_B G u₁ u₂ ℓ (hui ▸ ht_B' i hi))
      rcases hu with rfl | rfl
      · exact huB.1 rfl
      · exact huB.2.1 rfl
  have hu₁_not_p : u₁ ∉ p'.support := hu_not_p u₁ (Or.inl rfl)
  have hu₂_not_p : u₂ ∉ p'.support := hu_not_p u₂ (Or.inr rfl)
  let p1 : G.Walk u₂ (t ℓ) := SimpleGraph.Walk.cons (mem_B12_iff.mp ht1_B12).2 p'
  have hp1 : p1.IsPath := SimpleGraph.Walk.IsPath.cons hp' hu₂_not_p
  have hu₁_not_p1 : u₁ ∉ p1.support := by
    simp only [p1, SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
    exact ⟨hu_ne, hu₁_not_p⟩
  let p2 : G.Walk u₁ (t ℓ) := SimpleGraph.Walk.cons hadj p1
  have hp2 : p2.IsPath := SimpleGraph.Walk.IsPath.cons hp1 hu₁_not_p1
  have ht0_not_p2 : t 0 ∉ p2.support := by
    simp only [p2, p1, SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
    refine ⟨(mem_B12_iff.mp ht0_B12).1.ne.symm, (mem_B12_iff.mp ht0_B12).2.ne.symm, ht0_not_p⟩
  let q : G.Walk (t 0) (t ℓ) := SimpleGraph.Walk.cons (mem_B12_iff.mp ht0_B12).1.symm p2
  have hq : q.IsPath := SimpleGraph.Walk.IsPath.cons hp2 ht0_not_p2
  have ht0_ne_tℓ : t 0 ≠ t ℓ := fun h ↦ by
    have := hg_inj 0 (by omega) ℓ (by omega) h
    omega
  have hdeg_0ℓ : G.degree (t 0) = G.degree (t ℓ) :=
    (Finset.mem_filter.mp ht0_good).2.trans (Finset.mem_filter.mp htℓ_good).2.symm
  have hqlen : q.length = 2 * ℓ + 1 := by
    simp only [q, p2, p1, SimpleGraph.Walk.length_cons]
    omega
  rw [isEqualDegreePathFree_def] at hfree
  exact hfree ht0_ne_tℓ hdeg_0ℓ q hq hqlen

/-- Under `n < G.degree u₁ = G.degree u₂`, `2 * n * (n + 1) ≤ ∑ v, G.degree v` forces the
exact extremal partition structure: `B' = B`, `D1 = ∅`, `D2 = ∅`, `B2 = ∅`, `adjInd G u₁ u₂ = 0`,
`∑ v, G.degree v = 2 * n * (n + 1)`, and `{#B, #D' + 2} = {n, n + 1}`. -/
theorem beta_gt_n_structure_of_ge {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    B' G u₁ u₂ ℓ = B G u₁ u₂ ∧ D1 G u₁ u₂ ℓ = ∅ ∧ D2 G u₁ u₂ ℓ = ∅ ∧
      B1 G u₁ u₂ = ∅ ∧ B2 G u₁ u₂ = ∅ ∧ adjInd G u₁ u₂ = 0 ∧
      ∑ v : V, G.degree v = 2 * n * (n + 1) ∧
      ((#(B G u₁ u₂) = n ∧ #(D' G u₁ u₂ ℓ) + 2 = n + 1) ∨
       (#(B G u₁ u₂) = n + 1 ∧ #(D' G u₁ u₂ ℓ) + 2 = n)) := by
  have hS_ge : 2 * n * (n + 1) ≤ ∑ v : V, G.degree v := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hid : 2 * n * (n + 1) = 2 * (n ^ 2 + n) := by ring
    omega
  obtain ⟨hb12, _, _, hBD, _, _, _⟩ := eq_using_c hV hu_ne hdeg hβ
  have hd_lb := claim_lower_bound_D hV hE hℓ hn hu_ne hdeg hβ hfree
  have hb_sdiff := claim_B_sdiff_B' hV hE hℓ hn hu_ne hdeg hβ hfree
  have hd_sdiff := claim_D_sdiff_D' hV hE hℓ hn hu_ne hdeg hβ hfree
  have hfive := five_part_degree_sum_bound hV hE hℓ hn hu_ne hdeg hβ hfree
  dsimp only at hfive
  have hD_part := D_partition G u₁ u₂ ℓ
  have hD_split : #(D' G u₁ u₂ ℓ) + #(D1 G u₁ u₂ ℓ) + #(D2 G u₁ u₂ ℓ) = #(D G u₁ u₂) := by
    rw [← hD_part.2.2.2,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD_part.2.1, hD_part.2.2.1⟩),
      Finset.card_union_of_disjoint hD_part.1]
  have hB_split : #(B' G u₁ u₂ ℓ) ≤ #(B G u₁ u₂) := Finset.card_le_card (B'_subset_B G u₁ u₂ ℓ)
  have hb2_le : #(B2 G u₁ u₂) ≤ #(B G u₁ u₂) := by
    have := (eq_using_c hV hu_ne hdeg hβ).2.2.1; omega
  have hV_sum : 2 + #(B G u₁ u₂) + #(D G u₁ u₂) = 2 * n + 1 := by omega
  have hb_diff : #(B G u₁ u₂) - #(B' G u₁ u₂ ℓ) = #(B G u₁ u₂ \ B' G u₁ u₂ ℓ) :=
    (Finset.card_sdiff_of_subset (B'_subset_B G u₁ u₂ ℓ)).symm
  have hd_diff : #(D G u₁ u₂) - #(D' G u₁ u₂ ℓ) = #(D G u₁ u₂ \ D' G u₁ u₂ ℓ) :=
    (Finset.card_sdiff_of_subset (D'_subset_D G u₁ u₂ ℓ)).symm
  have hd12_le_diff : #(D1 G u₁ u₂ ℓ) + #(D2 G u₁ u₂ ℓ) ≤ #(D G u₁ u₂ \ D' G u₁ u₂ ℓ) := by
    omega
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓr, hr1500, hn_eq, _, hr12_eq⟩ := concl_rpow_facts hℓ hn
  have hr : 500 * (ℓ : ℝ) ≤ r := hr
  have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := hℓr
  have hr1500 : (1500 : ℝ) ≤ r := hr1500
  have hn_eq : (n : ℝ) = r ^ 20 := hn_eq
  have hr12_eq : (n : ℝ) ^ ((12 : ℝ) / 20) = r ^ 12 := hr12_eq
  have hneg1 : #(D1 G u₁ u₂ ℓ) + 2 * ℓ + (#(B G u₁ u₂) - #(B' G u₁ u₂ ℓ)) + 4 ≤
      #(D G u₁ u₂) / 2 := by
    have hd_r : r ^ 18 < (#(D G u₁ u₂) : ℝ) := by
      rw [show (18 : ℝ) / 20 = ((18 : ℕ) : ℝ) / 20 by norm_num, rpow_div_twenty_eq 18] at hd_lb
      exact hd_lb
    rw [hr12_eq, betaGtNConst_eq] at hb_sdiff hd_sdiff
    have hr0 : (0 : ℝ) ≤ r := by linarith only [hr1500]
    have h7C : 7 * (300 * (ℓ : ℝ)) * r ^ 12 ≤ 5 * r ^ 13 := by
      have h1 : 7 * (300 * (ℓ : ℝ)) ≤ 5 * r := by linarith only [hr]
      have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 12)
      linarith only [hmul, show 5 * r * r ^ 12 = 5 * r ^ 13 by ring]
    have h5r13 : 5 * r ^ 13 + 2 * (ℓ : ℝ) + 5 ≤ r ^ 18 / 2 := by
      have hℓ5 : 2 * (ℓ : ℝ) + 5 ≤ r := by linarith only [hr, hℓr]
      have hr12 : (1 : ℝ) ≤ r ^ 12 := one_le_pow₀ (by linarith only [hr1500])
      have hℓ13 : 2 * (ℓ : ℝ) + 5 ≤ r ^ 13 := by
        calc 2 * (ℓ : ℝ) + 5 ≤ r := hℓ5
          _ = r * 1 := by ring
          _ ≤ r * r ^ 12 := mul_le_mul_of_nonneg_left hr12 hr0
          _ = r ^ 13 := by ring
      have h12 : 12 * r ^ 13 ≤ r ^ 18 := by
        have hr4 : (1 : ℝ) ≤ r ^ 4 := one_le_pow₀ (by linarith only [hr1500])
        have hr5 : (12 : ℝ) ≤ r ^ 5 := by
          calc (12 : ℝ) ≤ 1500 := by norm_num
            _ ≤ r := hr1500
            _ = r * 1 := by ring
            _ ≤ r * r ^ 4 := mul_le_mul_of_nonneg_left hr4 hr0
            _ = r ^ 5 := by ring
        rw [show (18 : ℕ) = 13 + 5 by decide, pow_add]
        have hmul := mul_le_mul_of_nonneg_left hr5 (pow_nonneg hr0 13)
        linarith only [hmul, show r ^ 13 * 12 = 12 * r ^ 13 by ring]
      linarith only [hℓ13, h12]
    have hreal : (#(D1 G u₁ u₂ ℓ) : ℝ) + 2 * (ℓ : ℝ) +
        (#(B G u₁ u₂ \ B' G u₁ u₂ ℓ) : ℝ) + 4 ≤ (#(D G u₁ u₂) : ℝ) / 2 - 1 := by
      have h12_cast : (#(D1 G u₁ u₂ ℓ) : ℝ) ≤ (#(D G u₁ u₂ \ D' G u₁ u₂ ℓ) : ℝ) := by
        exact_mod_cast (show #(D1 G u₁ u₂ ℓ) ≤ #(D G u₁ u₂ \ D' G u₁ u₂ ℓ) by omega)
      linarith only [hd_r, hb_sdiff, hd_sdiff, h7C, h5r13, h12_cast]
    have h2_real : ((2 * (#(D1 G u₁ u₂ ℓ) + 2 * ℓ + #(B G u₁ u₂ \ B' G u₁ u₂ ℓ) + 4) + 1 : ℕ) : ℝ) ≤
        (#(D G u₁ u₂) : ℝ) := by
      push_cast
      linarith only [hreal]
    have hlt : 2 * (#(D1 G u₁ u₂ ℓ) + 2 * ℓ + #(B G u₁ u₂ \ B' G u₁ u₂ ℓ) + 4) + 1 ≤
        #(D G u₁ u₂) := by exact_mod_cast h2_real
    omega
  have hneg2 : #(D2 G u₁ u₂ ℓ) + 7 + 2 * ℓ ≤ #(B G u₁ u₂) / 2 := by
    have hb_ge_n : n ≤ #(B G u₁ u₂) := by
      have := (eq_using_c hV hu_ne hdeg hβ).2.1
      have := (eq_using_c hV hu_ne hdeg hβ).2.2.1
      omega
    rw [hr12_eq, betaGtNConst_eq] at hd_sdiff
    have hr0 : (0 : ℝ) ≤ r := by linarith only [hr1500]
    have hC13 : 300 * (ℓ : ℝ) * r ^ 12 ≤ r ^ 13 := by
      have h1 : 300 * (ℓ : ℝ) ≤ r := by linarith only [hr]
      have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 12)
      linarith only [hmul, show r * r ^ 12 = r ^ 13 by ring]
    have hsum_r : r ^ 13 + 7 + 2 * (ℓ : ℝ) ≤ (n : ℝ) / 2 - 1 := by
      have hℓ7 : 7 + 2 * (ℓ : ℝ) ≤ r := by linarith only [hr, hℓr]
      have hr12 : (1 : ℝ) ≤ r ^ 12 := one_le_pow₀ (by linarith only [hr1500])
      have hℓ13 : 7 + 2 * (ℓ : ℝ) ≤ r ^ 13 := by
        calc 7 + 2 * (ℓ : ℝ) ≤ r := hℓ7
          _ = r * 1 := by ring
          _ ≤ r * r ^ 12 := mul_le_mul_of_nonneg_left hr12 hr0
          _ = r ^ 13 := by ring
      have h5 : 5 * r ^ 13 ≤ r ^ 20 := by
        have hr6 : (1 : ℝ) ≤ r ^ 6 := one_le_pow₀ (by linarith only [hr1500])
        have hr7 : (5 : ℝ) ≤ r ^ 7 := by
          calc (5 : ℝ) ≤ 1500 := by norm_num
            _ ≤ r := hr1500
            _ = r * 1 := by ring
            _ ≤ r * r ^ 6 := mul_le_mul_of_nonneg_left hr6 hr0
            _ = r ^ 7 := by ring
        rw [show (20 : ℕ) = 13 + 7 by decide, pow_add]
        have hmul := mul_le_mul_of_nonneg_left hr7 (pow_nonneg hr0 13)
        linarith only [hmul, show r ^ 13 * 5 = 5 * r ^ 13 by ring]
      have h1r : (1 : ℝ) ≤ r ^ 13 := one_le_pow₀ (by linarith only [hr1500])
      rw [hn_eq]; linarith only [hℓ13, h5, h1r]
    have h2_cast : (#(D2 G u₁ u₂ ℓ) : ℝ) ≤ (#(D G u₁ u₂ \ D' G u₁ u₂ ℓ) : ℝ) := by
      exact_mod_cast (show #(D2 G u₁ u₂ ℓ) ≤ #(D G u₁ u₂ \ D' G u₁ u₂ ℓ) by omega)
    have hn_cast : (n : ℝ) ≤ (#(B G u₁ u₂) : ℝ) := by exact_mod_cast hb_ge_n
    have hreal : (#(D2 G u₁ u₂ ℓ) : ℝ) + 7 + 2 * (ℓ : ℝ) ≤ (#(B G u₁ u₂) : ℝ) / 2 - 1 := by
      linarith only [hd_sdiff, hC13, hsum_r, h2_cast, hn_cast]
    have h2_real : ((2 * (#(D2 G u₁ u₂ ℓ) + 7 + 2 * ℓ) + 1 : ℕ) : ℝ) ≤ (#(B G u₁ u₂) : ℝ) := by
      push_cast
      linarith only [hreal]
    have hnat : 2 * (#(D2 G u₁ u₂ ℓ) + 7 + 2 * ℓ) + 1 ≤ #(B G u₁ u₂) := by
      exact_mod_cast h2_real
    omega
  obtain ⟨hS_ub, hchar⟩ := degree_sum_algebraic_exact hV_sum hB_split hb2_le hD_split
    (adjInd_le_one G u₁ u₂) (by omega) hneg1 hneg2 hfive
  obtain ⟨hb'_eq, hd1_0, hd2_0, hb2_0, hpart⟩ := hchar hS_ge
  have hB'eq : B' G u₁ u₂ ℓ = B G u₁ u₂ :=
    Finset.eq_of_subset_of_card_le (B'_subset_B G u₁ u₂ ℓ) (by omega)
  have hD1eq : D1 G u₁ u₂ ℓ = ∅ := Finset.card_eq_zero.mp hd1_0
  have hD2eq : D2 G u₁ u₂ ℓ = ∅ := Finset.card_eq_zero.mp hd2_0
  have hB2eq : B2 G u₁ u₂ = ∅ := Finset.card_eq_zero.mp hb2_0
  have hB1eq : B1 G u₁ u₂ = ∅ := Finset.card_eq_zero.mp (by omega)
  have hα0 : adjInd G u₁ u₂ = 0 := by
    by_contra hne
    have hadj : G.Adj u₁ u₂ := by
      by_contra hnadj
      have : adjInd G u₁ u₂ = 0 := by simp [adjInd_def, hnadj]
      exact hne this
    exact alpha_one_extremal_false hV hE hℓ hn hu_ne hdeg hβ hfree hadj
      hB'eq hD1eq hD2eq hb2_0 hpart hS_ge
  have hS_eq : ∑ v : V, G.degree v = 2 * n * (n + 1) := by omega
  exact ⟨hB'eq, hD1eq, hD2eq, hB1eq, hB2eq, hα0, hS_eq, hpart⟩

end BetaGtNConclusion

section MainBetaGtNConclusion

variable {V : Type*} [Fintype V]

/-- **Main Section 3 conclusion (`arXiv:2605.03825`, Section 3, L621–653)**:
under the standing hypotheses of Theorem `thm: main 2n+1`, if `n < maxDupDegree G` (`β > n`),
then `#G.edgeFinset =
  n ^ 2 + n` and `Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin (n + 1)))`. -/
theorem beta_gt_n_conclusion {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ}
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n) (hV : Fintype.card V = 2 * n + 1)
    (hE : n ^ 2 + n ≤ #G.edgeFinset) (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hβ : n < maxDupDegree G) :
    #G.edgeFinset = n ^ 2 + n ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin (n + 1))) := by
  classical
  have hn1 : 1 ≤ n := by
    have hpow : (500 * ℓ) ^ 20 ≤ n := by simpa [thresholdPoly_eq] using hn
    have h1 : 1 ≤ 500 * ℓ := by omega
    have h500 : 500 * ℓ ≤ (500 * ℓ) ^ 20 := Nat.le_self_pow (by decide) _
    omega
  obtain ⟨⟨u₁, u₂, hu_ne, hdu₁, hdu₂⟩, _⟩ := exists_two_eq_maxDupDegree (G := G) hn1 hV
  have hdeg : G.degree u₁ = G.degree u₂ := hdu₁.trans hdu₂.symm
  have hβu : n < G.degree u₁ := hdu₁ ▸ hβ
  obtain ⟨hB'eq, hD1eq, hD2eq, hB1eq, hB2eq, hα0, hS_eq, hpart⟩ :=
    beta_gt_n_structure_of_ge hV hE hℓ hn hu_ne hdeg hβu hfree
  obtain ⟨hE1, hE2, _, _⟩ := claim_empty_sets hV hE hℓ hn hu_ne hdeg hβu hfree
  have hD_part := D_partition G u₁ u₂ ℓ
  have hD_eq : D' G u₁ u₂ ℓ = D G u₁ u₂ := by
    have hp := hD_part.2.2.2
    rw [hD1eq, hD2eq, Finset.union_empty, Finset.union_empty] at hp
    exact hp
  have hedges : #G.edgeFinset = n ^ 2 + n := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have h2 : 2 * #G.edgeFinset = 2 * (n ^ 2 + n) := by
      calc 2 * #G.edgeFinset = ∑ v : V, G.degree v := hsum.symm
        _ = 2 * n * (n + 1) := hS_eq
        _ = 2 * (n ^ 2 + n) := by ring
    omega
  refine ⟨hedges, ?_⟩
  have hnot_u : ¬ G.Adj u₁ u₂ := by
    intro hadj
    have : adjInd G u₁ u₂ = 1 := by simp [adjInd_def, hadj]
    omega
  set Ys : Finset V := D G u₁ u₂ ∪ {u₁, u₂}
  have hdisj : Disjoint (B G u₁ u₂) Ys := by
    rw [Finset.disjoint_left]
    intro x hx hxY
    rcases Finset.mem_union.mp hxY with hxD | hxU
    · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) hx hxD
    · rcases Finset.mem_insert.mp hxU with rfl | hx2
      · exact (mem_B_iff.mp hx).1 rfl
      · rw [Finset.mem_singleton] at hx2; subst hx2
        exact (mem_B_iff.mp hx).2.1 rfl
  have huniv_BY : B G u₁ u₂ ∪ Ys = Finset.univ := by
    rw [← B_pair_union_D G u₁ u₂]
    ext x; simp [Ys, or_comm]
  have hYs_card : #Ys = #(D' G u₁ u₂ ℓ) + 2 := by
    have hdu : Disjoint (D G u₁ u₂) ({u₁, u₂} : Finset V) :=
      Finset.disjoint_of_subset_right Finset.subset_union_right (B_pair_disjoint_D G u₁ u₂).symm
    rw [Finset.card_union_of_disjoint hdu, Finset.card_pair hu_ne, ← hD_eq]
  have hBB_empty : ∀ x ∈ B G u₁ u₂, ∀ y ∈ B G u₁ u₂, ¬ G.Adj x y := by
    intro x hx y hy hadj
    exact Finset.disjoint_left.mp (hE1 x (hB'eq ▸ hx))
      ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj) hy
  have hYY_empty : ∀ x ∈ Ys, ∀ y ∈ Ys, ¬ G.Adj x y := by
    intro x hx y hy hadj
    rcases Finset.mem_union.mp hx with hxD | hxU <;>
      rcases Finset.mem_union.mp hy with hyD | hyU
    · exact hE2 x (hD_eq ▸ hxD) y (hD_eq ▸ hyD) hadj
    · rcases Finset.mem_insert.mp hyU with rfl | hy2
      · exact (mem_D_iff.mp hxD).2.2.1 hadj.symm
      · rw [Finset.mem_singleton] at hy2; subst hy2
        exact (mem_D_iff.mp hxD).2.2.2 hadj.symm
    · rcases Finset.mem_insert.mp hxU with rfl | hx2
      · exact (mem_D_iff.mp hyD).2.2.1 hadj
      · rw [Finset.mem_singleton] at hx2; subst hx2
        exact (mem_D_iff.mp hyD).2.2.2 hadj
    · rcases Finset.mem_insert.mp hxU with rfl | hx2 <;>
        rcases Finset.mem_insert.mp hyU with rfl | hy2
      · exact hadj.ne rfl
      · rw [Finset.mem_singleton] at hy2; subst hy2; exact hnot_u hadj
      · rw [Finset.mem_singleton] at hx2; subst hx2; exact hnot_u hadj.symm
      · rw [Finset.mem_singleton] at hx2 hy2; subst hx2 hy2; exact hadj.ne rfl
  have hBY_all : ∀ x ∈ B G u₁ u₂, ∀ y ∈ Ys, G.Adj x y := by
    have hcov_bip : G.edgeFinset ⊆ bipartiteEdgeFinset G (B G u₁ u₂) Ys := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        have ha : a ∈ B G u₁ u₂ ∪ Ys := huniv_BY ▸ Finset.mem_univ a
        have hb : b ∈ B G u₁ u₂ ∪ Ys := huniv_BY ▸ Finset.mem_univ b
        rcases Finset.mem_union.mp ha with haB | haY <;>
          rcases Finset.mem_union.mp hb with hbB | hbY
        · exact absurd hadj (hBB_empty a haB b hbB)
        · exact mem_bipartiteEdgeFinset_iff.mpr ⟨he, a, haB, b, hbY, rfl⟩
        · exact mem_bipartiteEdgeFinset_iff.mpr ⟨he, b, hbB, a, haY, Sym2.eq_swap⟩
        · exact absurd hadj (hYY_empty a haY b hbY)
    have hcard_bip : #(bipartiteEdgeFinset G (B G u₁ u₂) Ys) = #(B G u₁ u₂) * #Ys := by
      have h1 := Finset.card_le_card hcov_bip
      have h2 := card_bipartiteEdgeFinset_le_mul G hdisj
      have h3 : #(B G u₁ u₂) * #Ys = n ^ 2 + n := by
        rw [hYs_card]
        rcases hpart with ⟨hb, hy⟩ | ⟨hb, hy⟩ <;> rw [hb, hy] <;> ring
      omega
    have hmiss0 : #(missingBetween G (B G u₁ u₂) Ys) = 0 := by
      have h := card_bipartiteEdgeFinset_add_card_missingBetween G hdisj
      omega
    intro x hx y hy
    by_contra hnadj
    have hmem : s(x, y) ∈ missingBetween G (B G u₁ u₂) Ys := by
      refine mem_missingBetween_iff.mpr ⟨?_, x, hx, y, hy, rfl⟩
      change Gᶜ.Adj x y
      exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy), hnadj⟩
    rw [Finset.card_eq_zero.mp hmiss0] at hmem
    exact Finset.notMem_empty _ hmem
  rcases hpart with ⟨hb_n, hy_n1⟩ | ⟨hb_n1, hy_n⟩
  · exact iso_completeBipartite_of_partition hdisj huniv_BY hb_n
      (by rw [hYs_card, hy_n1]) hBB_empty hYY_empty hBY_all
  · exact iso_completeBipartite_of_partition hdisj.symm
      (by rw [Finset.union_comm, huniv_BY])
      (by rw [hYs_card, hy_n]) hb_n1 hYY_empty hBB_empty (fun y hy x hx ↦ (hBY_all x hx y hy).symm)

end MainBetaGtNConclusion

end Papers.arxiv_2605_03825
