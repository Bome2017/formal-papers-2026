module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.DecompInvariant
import Papers.arxiv_2602_15015.ConcurrentFlowLP
import Papers.arxiv_2602_15015.HeavyCut
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 Correctness, Proposition 3.6, Lemma 3.11, and Exact Theorems 3.1 & 1.1

This module completes the mathematical analysis of **Algorithm 1** from
Section 3 of Nikhil Bansal, Arun Jambulapati, and Thatchaphol Saranurak, *Expander Decomposition
with Almost Optimal Overhead* (`arXiv:2602.15015`):

- **Proposition 3.6**: every connected component `U` of `G - C` has `A|_U` being
  `(φ / 2)`-flow-expanding in `(G - C)[U]` and `G[U]`.
- **Lemma 3.11**: `|C| ≤ φ · β(|A|) · |A| · log₂ |A|` with
  `β(|A|) = 16 · 8^L · L² · γ² = exp(O(√(log₂ log₂ |A|)))`.
- **Exact Theorems 3.1 & 1.1**: unconditional expander decomposition existence from exact LP
  duality (upgraded to polynomial-time computability in `PolyTimeMWU.lean` and `PolyTimeED.lean`).

## Main results

- `Papers.arxiv_2602_15015.exists_expander_decomp_on_parametrized`
- `Papers.arxiv_2602_15015.expander_decomp_algorithm1` (**Proposition 3.6 & Lemma 3.11**)
- `Papers.arxiv_2602_15015.thm_main_body_exact` (**Theorem 3.1**, exact LP version)
- `Papers.arxiv_2602_15015.thm_main_intro_exact` (**Theorem 1.1**, exact LP version)
-/

public section

namespace Papers.arxiv_2602_15015

open Finset

section Algorithm1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Parametrized Algorithm 1 (Proposition 3.6 + Lemma 3.11)** for any monotone parameter schedule
`(γ_fn, L_fn)` satisfying `1 < γ_fn N`, `1 ≤ L_fn N`, and `log₂ N < (γ_fn N)^(L_fn N)` for
`N ≥ 3`. Proves existence of `C ⊆ E(G[W])` satisfying `IsExpanderDecompOn G A (φ / 2) W C` and
`|C| ≤ φ · β(|A|_W|) · |A|_W| · log₂ |A|_W|` (with `|C| = 0` when `|A|_W| ≤ 1`). -/
theorem exists_expander_decomp_on_parametrized (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : V → ℕ) {φ : ℝ} (hφ : 0 < φ)
    (γ_fn : ℕ → ℝ) (L_fn : ℕ → ℕ)
    (hγ_gt1 : ∀ N : ℕ, 1 < γ_fn N) (hL_ge1 : ∀ N : ℕ, 1 ≤ L_fn N)
    (hγ_mono : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → γ_fn N₁ ≤ γ_fn N₂)
    (hL_mono : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → L_fn N₁ ≤ L_fn N₂)
    (hγL : ∀ N : ℕ, 3 ≤ N → Real.logb 2 (N : ℝ) < (γ_fn N) ^ (L_fn N)) :
    ∀ W : Finset V, ∃ C : Finset (Sym2 V),
      IsExpanderDecompOn G A (φ / 2) W C ∧
      (#C : ℝ) ≤
        if totalNatWeight (restrictNat A W) ≤ 1 then 0
        else φ * edBeta (γ_fn (totalNatWeight (restrictNat A W)))
              (L_fn (totalNatWeight (restrictNat A W))) *
            (totalNatWeight (restrictNat A W) : ℝ) *
            Real.logb 2 (totalNatWeight (restrictNat A W) : ℝ) := by
  classical
  suffices hstrong : ∀ N : ℕ, ∀ W : Finset V, totalNatWeight (restrictNat A W) = N →
      ∃ C : Finset (Sym2 V),
        IsExpanderDecompOn G A (φ / 2) W C ∧
        (#C : ℝ) ≤
          if N ≤ 1 then 0
          else φ * edBeta (γ_fn N) (L_fn N) * (N : ℝ) * Real.logb 2 (N : ℝ) by
    intro W
    exact hstrong (totalNatWeight (restrictNat A W)) W rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro W hN
    have hpot_le : ∀ {k : ℕ} {M : ℝ}, k ≤ N → (k : ℝ) ≤ M → 1 ≤ M →
        (if k ≤ 1 then (0 : ℝ)
         else φ * edBeta (γ_fn k) (L_fn k) * (k : ℝ) * Real.logb 2 (k : ℝ)) ≤
        φ * edBeta (γ_fn N) (L_fn N) * (k : ℝ) * Real.logb 2 M := by
      intro k M hkN hkM hM1
      have hβN_nn : 0 ≤ edBeta (γ_fn N) (L_fn N) := by
        linarith [twelve_le_edBeta (hγ_gt1 N) (hL_ge1 N)]
      have hlogM_nn : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
      split_ifs with hk1
      · positivity
      · have hk2 : 2 ≤ k := by omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hβ_le : edBeta (γ_fn k) (L_fn k) ≤ edBeta (γ_fn N) (L_fn N) :=
          edBeta_mono (by linarith [hγ_gt1 k]) (hγ_mono hkN) (hL_mono hkN)
        have hlog_le : Real.logb 2 (k : ℝ) ≤ Real.logb 2 M :=
          Real.logb_le_logb_of_le (by norm_num) hk_pos hkM
        have hlogk_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ k by omega))
        calc φ * edBeta (γ_fn k) (L_fn k) * (k : ℝ) * Real.logb 2 (k : ℝ)
            ≤ φ * edBeta (γ_fn N) (L_fn N) * (k : ℝ) * Real.logb 2 (k : ℝ) := by gcongr
          _ ≤ φ * edBeta (γ_fn N) (L_fn N) * (k : ℝ) * Real.logb 2 M := by gcongr
    by_cases hN1 : N ≤ 1
    · refine ⟨∅, isExpanderDecompOn_of_total_le_one G A (by positivity) W (by omega), ?_⟩
      simp [hN1]
    · have hN2 : 2 ≤ N := by omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      let H := restrictGraph G W
      let AW := restrictNat A W
      have hW_eq : totalWeight (natWeight AW) = (N : ℝ) := by
        rw [totalWeight_natWeight, hN]
      have hW_pos : 0 < totalWeight (natWeight AW) := by rw [hW_eq]; exact hN_pos
      -- Shared 2-way sparse cut combiner (used for disconnected components and Lemma 3.7).
      have htwo_way : ∀ S' : Finset V,
          0 < nodeWeightSum (natWeight AW) S' →
          nodeWeightSum (natWeight AW) S' < totalWeight (natWeight AW) →
          (cutSize H S' : ℝ) ≤
            12 * φ * min (nodeWeightSum (natWeight AW) S') (nodeWeightSum (natWeight AW) S'ᶜ) →
          ∃ C : Finset (Sym2 V),
            IsExpanderDecompOn G A (φ / 2) W C ∧
            (#C : ℝ) ≤ φ * edBeta (γ_fn N) (L_fn N) * (N : ℝ) * Real.logb 2 (N : ℝ) := by
        intro S' hS'_pos hS'_lt hS'_cut
        let P₁ : Finset V := W ∩ S'
        let P₂ : Finset V := W \ S'
        have hP1_W :
            nodeWeightSum (natWeight AW) S' = (totalNatWeight (restrictNat A P₁) : ℝ) := by
          rw [nodeWeightSum_restrictNat_eq, nodeWeightSum_natWeight, totalNatWeight_restrictNat]
        have hP2_W :
            nodeWeightSum (natWeight AW) S'ᶜ = (totalNatWeight (restrictNat A P₂) : ℝ) := by
          rw [nodeWeightSum_restrictNat_eq, nodeWeightSum_natWeight, totalNatWeight_restrictNat]
          have hEq : W ∩ S'ᶜ = P₂ := by ext u; simp [P₂, Finset.mem_sdiff]
          rw [hEq]
        let n₁ := totalNatWeight (restrictNat A P₁)
        let n₂ := totalNatWeight (restrictNat A P₂)
        have hn12 : n₁ + n₂ = N := by
          have hadd := nodeWeightSum_add_compl (natWeight AW) S'
          rw [hP1_W, hP2_W, hW_eq] at hadd
          exact_mod_cast hadd
        have hn1_pos : 0 < n₁ := by
          have : (0 : ℝ) < (n₁ : ℝ) := by rwa [← hP1_W]
          exact_mod_cast this
        have hn1_lt : n₁ < N := by
          have : (n₁ : ℝ) < (N : ℝ) := by rwa [← hP1_W, ← hW_eq]
          exact_mod_cast this
        have hn2_lt : n₂ < N := by omega
        have hn2_pos : 0 < n₂ := by omega
        obtain ⟨C₁, hdec₁, hbound₁⟩ := ih n₁ hn1_lt P₁ rfl
        obtain ⟨C₂, hdec₂, hbound₂⟩ := ih n₂ hn2_lt P₂ rfl
        let C_top := cutEdges H S'
        let pieces : Finset (Finset V) := {P₁, P₂}
        let C_piece : Finset V → Finset (Sym2 V) := fun P => if P = P₁ then C₁ else C₂
        have hP12_ne : P₁ ≠ P₂ := by
          intro heq
          have : n₁ = 0 := by
            have hdisj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun u h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
            rw [heq] at hdisj
            have hP2e : P₂ = ∅ := disjoint_self.mp hdisj
            rw [show n₁ = totalNatWeight (restrictNat A P₁) from rfl, heq, hP2e,
              totalNatWeight_restrictNat]
            simp
          omega
        have hdecomp : IsExpanderDecompOn G A (φ / 2) W (C_top ∪ pieces.biUnion C_piece) := by
          refine isExpanderDecompOn_of_partition G A W pieces ?_ ?_ ?_ C_top
            (cutEdges_subset_edgeFinset H S') ?_ ?_ C_piece ?_
          · intro P hP
            rcases Finset.mem_insert.mp hP with rfl | hP'
            · exact Finset.inter_subset_left
            · rw [Finset.mem_singleton.mp hP']; exact Finset.sdiff_subset
          · intro P hP Q hQ hPQ
            rcases Finset.mem_insert.mp hP with rfl | hP' <;>
              rcases Finset.mem_insert.mp hQ with rfl | hQ'
            · exact absurd rfl hPQ
            · rw [Finset.mem_singleton.mp hQ']
              exact Finset.disjoint_left.mpr fun u h1 h2 =>
                (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
            · rw [Finset.mem_singleton.mp hP']
              exact Finset.disjoint_left.mpr fun u h1 h2 =>
                (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
            · rw [Finset.mem_singleton.mp hP', Finset.mem_singleton.mp hQ'] at hPQ
              exact absurd rfl hPQ
          · intro u hu
            by_cases huS : u ∈ S'
            · exact ⟨P₁, Finset.mem_insert_self _ _, Finset.mem_inter.mpr ⟨hu, huS⟩⟩
            · exact ⟨P₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
                Finset.mem_sdiff.mpr ⟨hu, huS⟩⟩
          · intro P hP u hu v hvW hvnot hadj
            rw [mem_cutEdges_iff]
            have huW : u ∈ W := by
              rcases Finset.mem_insert.mp hP with rfl | hP'
              · exact (Finset.mem_inter.mp hu).1
              · rw [Finset.mem_singleton.mp hP'] at hu; exact (Finset.mem_sdiff.mp hu).1
            refine ⟨(restrictGraph_adj_iff G W u v).mpr ⟨huW, hvW, hadj⟩, ?_⟩
            rcases Finset.mem_insert.mp hP with rfl | hP'
            · refine Or.inl ⟨(Finset.mem_inter.mp hu).2, fun hvS =>
                hvnot (Finset.mem_inter.mpr ⟨hvW, hvS⟩)⟩
            · rw [Finset.mem_singleton.mp hP'] at hu hvnot
              have hvS : v ∈ S' := by
                by_contra hns; exact hvnot (Finset.mem_sdiff.mpr ⟨hvW, hns⟩)
              exact Or.inr ⟨hvS, (Finset.mem_sdiff.mp hu).2⟩
          · intro P hP u hu v hv hmem
            rw [mem_cutEdges_iff] at hmem
            rcases Finset.mem_insert.mp hP with rfl | hP'
            · rcases hmem.2 with ⟨_, hvn⟩ | ⟨_, hun⟩
              · exact hvn (Finset.mem_inter.mp hv).2
              · exact hun (Finset.mem_inter.mp hu).2
            · rw [Finset.mem_singleton.mp hP'] at hu hv
              rcases hmem.2 with ⟨huS, _⟩ | ⟨hvS, _⟩
              · exact (Finset.mem_sdiff.mp hu).2 huS
              · exact (Finset.mem_sdiff.mp hv).2 hvS
          · intro P hP
            rcases Finset.mem_insert.mp hP with rfl | hP'
            · simpa [C_piece] using hdec₁
            · rw [Finset.mem_singleton.mp hP']
              simpa [C_piece, hP12_ne.symm] using hdec₂
        refine ⟨C_top ∪ pieces.biUnion C_piece, hdecomp, ?_⟩
        have hcard_le : (#(C_top ∪ pieces.biUnion C_piece) : ℝ) ≤
            (cutSize H S' : ℝ) + (#C₁ : ℝ) + (#C₂ : ℝ) := by
          have hbi : pieces.biUnion C_piece = C₁ ∪ C₂ := by simp [pieces, C_piece, hP12_ne.symm]
          rw [hbi]
          have hnat : #(C_top ∪ (C₁ ∪ C₂)) ≤ cutSize H S' + #C₁ + #C₂ := by
            rw [← card_cutEdges_eq_cutSize H S']
            calc #(C_top ∪ (C₁ ∪ C₂)) ≤ #C_top + #(C₁ ∪ C₂) := Finset.card_union_le _ _
              _ ≤ #C_top + (#C₁ + #C₂) := Nat.add_le_add_left (Finset.card_union_le _ _) _
              _ = #C_top + #C₁ + #C₂ := by omega
          exact_mod_cast hnat
        have hβ12 : 12 ≤ edBeta (γ_fn N) (L_fn N) := twelve_le_edBeta (hγ_gt1 N) (hL_ge1 N)
        have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        have hlog_half : Real.logb 2 ((N : ℝ) / 2) = Real.logb 2 (N : ℝ) - 1 := by
          rw [Real.logb_div hN_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
        have hN_cast : (n₁ : ℝ) + (n₂ : ℝ) = (N : ℝ) := by exact_mod_cast hn12
        rw [hP1_W, hP2_W] at hS'_cut
        refine hcard_le.trans ?_
        rcases le_total n₁ n₂ with h12 | h21
        · have hn1_half : (n₁ : ℝ) ≤ (N : ℝ) / 2 := by
            have : (2 : ℝ) * (n₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * n₁ ≤ N by omega)
            linarith
          have hc1 : (#C₁ : ℝ) ≤
              φ * edBeta (γ_fn N) (L_fn N) * (n₁ : ℝ) * (Real.logb 2 (N : ℝ) - 1) := by
            rw [← hlog_half]; exact hbound₁.trans (hpot_le hn1_lt.le hn1_half (by linarith))
          have hc2 : (#C₂ : ℝ) ≤
              φ * edBeta (γ_fn N) (L_fn N) * (n₂ : ℝ) * Real.logb 2 (N : ℝ) :=
            hbound₂.trans (hpot_le hn2_lt.le (by exact_mod_cast hn2_lt.le) (by linarith))
          have hcut_le : (cutSize H S' : ℝ) ≤ 12 * φ * (n₁ : ℝ) := by
            rwa [min_eq_left (show (n₁ : ℝ) ≤ (n₂ : ℝ) by exact_mod_cast h12)] at hS'_cut
          have hdiff : 12 * φ * (n₁ : ℝ) ≤ φ * edBeta (γ_fn N) (L_fn N) * (n₁ : ℝ) := by
            have hpn : 0 < φ * (n₁ : ℝ) := mul_pos hφ (by positivity)
            nlinarith
          have hsum_log :
              φ * edBeta (γ_fn N) (L_fn N) * (n₁ : ℝ) * (Real.logb 2 (N : ℝ) - 1) +
                φ * edBeta (γ_fn N) (L_fn N) * (n₂ : ℝ) * Real.logb 2 (N : ℝ) =
              φ * edBeta (γ_fn N) (L_fn N) * (N : ℝ) * Real.logb 2 (N : ℝ) -
                φ * edBeta (γ_fn N) (L_fn N) * (n₁ : ℝ) := by
            rw [← hN_cast]; ring
          linarith
        · have hn2_half : (n₂ : ℝ) ≤ (N : ℝ) / 2 := by
            have : (2 : ℝ) * (n₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * n₂ ≤ N by omega)
            linarith
          have hc2 : (#C₂ : ℝ) ≤
              φ * edBeta (γ_fn N) (L_fn N) * (n₂ : ℝ) * (Real.logb 2 (N : ℝ) - 1) := by
            rw [← hlog_half]; exact hbound₂.trans (hpot_le hn2_lt.le hn2_half (by linarith))
          have hc1 : (#C₁ : ℝ) ≤
              φ * edBeta (γ_fn N) (L_fn N) * (n₁ : ℝ) * Real.logb 2 (N : ℝ) :=
            hbound₁.trans (hpot_le hn1_lt.le (by exact_mod_cast hn1_lt.le) (by linarith))
          have hcut_le : (cutSize H S' : ℝ) ≤ 12 * φ * (n₂ : ℝ) := by
            rwa [min_eq_right (show (n₂ : ℝ) ≤ (n₁ : ℝ) by exact_mod_cast h21)] at hS'_cut
          have hdiff : 12 * φ * (n₂ : ℝ) ≤ φ * edBeta (γ_fn N) (L_fn N) * (n₂ : ℝ) := by
            have hpn : 0 < φ * (n₂ : ℝ) := mul_pos hφ (by positivity)
            nlinarith
          have hsum_log :
              φ * edBeta (γ_fn N) (L_fn N) * (n₁ : ℝ) * Real.logb 2 (N : ℝ) +
                φ * edBeta (γ_fn N) (L_fn N) * (n₂ : ℝ) * (Real.logb 2 (N : ℝ) - 1) =
              φ * edBeta (γ_fn N) (L_fn N) * (N : ℝ) * Real.logb 2 (N : ℝ) -
                φ * edBeta (γ_fn N) (L_fn N) * (n₂ : ℝ) := by
            rw [← hN_cast]; ring
          linarith
      -- Check if `supp(AW)` spans multiple connected components of `H` (0-cut split).
      by_cases hreach_all : ∀ u v : V,
          0 < (productDemand (natWeight AW) (natWeight_nonneg AW)).val u v → H.Reachable u v
      · -- Step 1: Concurrent Flow LP strong duality on `(H, D_AW)`.
        obtain ⟨κ, _, hRout, _, ℓ, hℓ_len, hdual_eq⟩ :=
          concurrent_flow_strong_duality H
            (productDemand (natWeight AW) (natWeight_nonneg AW)) hreach_all
        by_cases hκ : κ < 1 / φ
        · refine ⟨∅, isExpanderDecompOn_of_routable G A hφ W (hRout.mono hκ.le), ?_⟩
          simp only [hN1, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
          have hβN_nn : 0 ≤ edBeta (γ_fn N) (L_fn N) := by
            linarith [twelve_le_edBeta (hγ_gt1 N) (hL_ge1 N)]
          have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
          positivity
        · have hdual : 1 / φ ≤ unorderedPairSum (fun u v =>
              (productDemand (natWeight AW) (natWeight_nonneg AW)).val u v *
                weightedDistReal H ℓ u v) := hdual_eq.symm ▸ not_lt.mp hκ
          have hdual2 : 1 / (2 * φ) ≤ unorderedPairSum (fun u v =>
              (productDemand (natWeight AW) (natWeight_nonneg AW)).val u v *
                weightedDistReal H ℓ u v) := by
            have hhalf : 1 / (2 * φ) ≤ 1 / φ := by
              rw [div_le_div_iff₀ (by positivity) hφ]; linarith
            exact hhalf.trans hdual
          by_cases hheavy : ∃ x ∈ weightSupport (natWeight AW),
              totalWeight (natWeight AW) / 2 ≤
                nodeWeightSum (natWeight AW)
                  (ball H ℓ x (radiusThresh φ (totalWeight (natWeight AW)) 0))
          · -- Heavy-component case (Lemma 3.7 + 2-way recursion).
            rcases hheavy with ⟨x, _, hx_heavy⟩
            have hx_heavy' : totalWeight (natWeight AW) / 2 ≤
                nodeWeightSum (natWeight AW)
                  (ball H ℓ x (1 / (4 * φ * totalWeight (natWeight AW)))) := by
              simpa [radiusThresh_eq] using hx_heavy
            obtain ⟨S', _, hS'_pos, hS'_lt, hS'_cut⟩ :=
              heavy_cut_lemma H ℓ (natWeight_nonneg AW) hW_pos hφ hℓ_len hdual2 x hx_heavy'
            obtain ⟨C, hdec, hb⟩ := htwo_way S' hS'_pos hS'_lt hS'_cut
            exact ⟨C, hdec, by simpa [hN1] using hb⟩
          · -- Balanced case (Steps 4–8 + Lemmas 3.8–3.11).
            push Not at hheavy
            have hN3 : 3 ≤ N := by
              have hex_x : ∃ x : V, x ∈ weightSupport (natWeight AW) := by
                by_contra hnone
                push Not at hnone
                have h0 : totalWeight (natWeight AW) = 0 := by
                  rw [totalWeight_eq_sum]
                  exact Finset.sum_eq_zero fun x _ =>
                    le_antisymm (not_lt.mp (by simpa [mem_weightSupport_iff] using hnone x))
                      (natWeight_nonneg AW x)
                linarith
              obtain ⟨x, hx⟩ := hex_x
              have h1 := ball_mass_ge_one_of_mem_supp (G := H) (ℓ := ℓ) hx
                (radiusThresh φ (totalWeight (natWeight AW)) 0)
              have hlt := hheavy x hx
              rw [hW_eq] at h1 hlt
              have : (2 : ℝ) < (N : ℝ) := by linarith
              have : 2 < N := by exact_mod_cast this
              omega
            have hγL_N : Real.logb 2 (totalWeight (natWeight AW)) < (γ_fn N) ^ (L_fn N) := by
              rw [hW_eq]; exact hγL N hN3
            obtain ⟨jStar, Nnet, clusterOf, hj1, hjL, hclust_disj, hbal, hclust_size, hclust_cut⟩ :=
              balanced_clustering_step H ℓ AW hφ (hγ_gt1 N) (hL_ge1 N) hℓ_len hW_pos hγL_N hheavy
            let Pof : V → Finset V := fun v => W ∩ clusterOf v
            let Vclust : Finset V := Nnet.biUnion Pof
            let Prem : Finset V := W \ Vclust
            have hPof_mass : ∀ v ∈ Nnet,
                (totalNatWeight (restrictNat A (Pof v)) : ℝ) =
                  nodeWeightSum (natWeight AW) (clusterOf v) := by
              intro v _
              rw [nodeWeightSum_restrictNat_eq, nodeWeightSum_natWeight, totalNatWeight_restrictNat]
            have hVclust_mass :
                (totalNatWeight (restrictNat A Vclust) : ℝ) =
                  nodeWeightSum (natWeight AW) (Nnet.biUnion clusterOf) := by
              have hEq : W ∩ Nnet.biUnion clusterOf = Vclust := by
                ext u
                simp only [Vclust, Pof, Finset.mem_inter, Finset.mem_biUnion]
                exact ⟨fun ⟨hu, a, ha, hc⟩ => ⟨a, ha, hu, hc⟩,
                  fun ⟨a, ha, hu, hc⟩ => ⟨hu, a, ha, hc⟩⟩
              rw [nodeWeightSum_restrictNat_eq, hEq, nodeWeightSum_natWeight,
                totalNatWeight_restrictNat]
            have hPof_disj : ∀ u ∈ Nnet, ∀ v ∈ Nnet, u ≠ v → Disjoint (Pof u) (Pof v) :=
              fun u hu v hv huv =>
                Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
                  (hclust_disj u hu v hv huv)
            let a_lim : ℝ := massThresh (N : ℝ) (γ_fn N) ((jStar : ℤ) - 2)
            have ha_lt_N : a_lim < (N : ℝ) := by
              rw [show a_lim = massThresh (N : ℝ) (γ_fn N) ((jStar : ℤ) - 2) from rfl,
                massThresh_eq, div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
              have hgt1 : (1 : ℝ) < (2 : ℝ) ^ ((γ_fn N) ^ ((jStar : ℤ) - 2)) := by
                have hpos_exp : 0 < (γ_fn N) ^ ((jStar : ℤ) - 2) :=
                  zpow_pos (by linarith [hγ_gt1 N]) _
                calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
                  _ < (2 : ℝ) ^ ((γ_fn N) ^ ((jStar : ℤ) - 2)) :=
                    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hpos_exp
              nlinarith
            have hPof_lt : ∀ v ∈ Nnet, totalNatWeight (restrictNat A (Pof v)) < N := by
              intro v hv
              have hle : (totalNatWeight (restrictNat A (Pof v)) : ℝ) ≤ a_lim := by
                rw [hPof_mass v hv]
                simpa [a_lim, hW_eq] using hclust_size v hv
              have : (totalNatWeight (restrictNat A (Pof v)) : ℝ) < (N : ℝ) :=
                lt_of_le_of_lt hle ha_lt_N
              exact_mod_cast this
            have hVclust_ge : (N : ℝ) / (L_fn N : ℝ) ^ 2 ≤
                (totalNatWeight (restrictNat A Vclust) : ℝ) := by
              rw [hVclust_mass]
              simpa [hW_eq] using hbal
            have hVclust_pos : 0 < totalNatWeight (restrictNat A Vclust) := by
              have hL2_pos : (0 : ℝ) < (L_fn N : ℝ) ^ 2 := by
                have : (0 : ℝ) < (L_fn N : ℝ) := by
                  exact_mod_cast (show 0 < L_fn N by linarith [hL_ge1 N])
                positivity
              have : (0 : ℝ) < (totalNatWeight (restrictNat A Vclust) : ℝ) :=
                lt_of_lt_of_le (div_pos hN_pos hL2_pos) hVclust_ge
              exact_mod_cast this
            have hsum_Pof_eq :
                ∑ v ∈ Nnet, totalNatWeight (restrictNat A (Pof v)) =
                  totalNatWeight (restrictNat A Vclust) := by
              simp_rw [totalNatWeight_restrictNat]
              exact (Finset.sum_biUnion fun u hu v hv huv => hPof_disj u hu v hv huv).symm
            have ha_ge1 : (1 : ℝ) ≤ a_lim := by
              obtain ⟨v₀, hv₀N, hv₀_pos⟩ :
                  ∃ v₀ ∈ Nnet, 0 < totalNatWeight (restrictNat A (Pof v₀)) := by
                by_contra hnone
                push Not at hnone
                have : ∑ v ∈ Nnet, totalNatWeight (restrictNat A (Pof v)) = 0 :=
                  Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (hnone v hv)
                omega
              have h1 : (1 : ℝ) ≤ (totalNatWeight (restrictNat A (Pof v₀)) : ℝ) := by
                exact_mod_cast hv₀_pos
              have hle : (totalNatWeight (restrictNat A (Pof v₀)) : ℝ) ≤ a_lim := by
                rw [hPof_mass v₀ hv₀N]
                simpa [a_lim, hW_eq] using hclust_size v₀ hv₀N
              exact h1.trans hle
            have hrem_add : totalNatWeight (restrictNat A Vclust) +
                totalNatWeight (restrictNat A Prem) = N := by
              rw [← hN, totalNatWeight_restrictNat, totalNatWeight_restrictNat,
                totalNatWeight_restrictNat]
              have hsubV : Vclust ⊆ W :=
                Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsubV]
            have hPrem_lt : totalNatWeight (restrictNat A Prem) < N := by omega
            have hrec_P : ∀ P : Finset V, totalNatWeight (restrictNat A P) < N →
                ∃ C : Finset (Sym2 V),
                  IsExpanderDecompOn G A (φ / 2) P C ∧
                  (#C : ℝ) ≤
                    if totalNatWeight (restrictNat A P) ≤ 1 then 0
                    else φ * edBeta (γ_fn (totalNatWeight (restrictNat A P)))
                          (L_fn (totalNatWeight (restrictNat A P))) *
                        (totalNatWeight (restrictNat A P) : ℝ) *
                        Real.logb 2 (totalNatWeight (restrictNat A P) : ℝ) :=
              fun P hlt => ih (totalNatWeight (restrictNat A P)) hlt P rfl
            let C_of_P : Finset V → Finset (Sym2 V) := fun P =>
              if h : totalNatWeight (restrictNat A P) < N then (hrec_P P h).choose else ∅
            have hC_of_P_spec : ∀ P : Finset V, totalNatWeight (restrictNat A P) < N →
                IsExpanderDecompOn G A (φ / 2) P (C_of_P P) ∧
                (#(C_of_P P) : ℝ) ≤
                  if totalNatWeight (restrictNat A P) ≤ 1 then 0
                  else φ * edBeta (γ_fn (totalNatWeight (restrictNat A P)))
                        (L_fn (totalNatWeight (restrictNat A P))) *
                      (totalNatWeight (restrictNat A P) : ℝ) *
                      Real.logb 2 (totalNatWeight (restrictNat A P) : ℝ) := by
              intro P hlt
              dsimp only [C_of_P]
              simp only [hlt, ↓reduceDIte]
              exact (hrec_P P hlt).choose_spec
            let nonemptyClusters : Finset (Finset V) :=
              (Nnet.image Pof).filter Finset.Nonempty
            let pieces : Finset (Finset V) :=
              if Prem.Nonempty then insert Prem nonemptyClusters else nonemptyClusters
            let C_top : Finset (Sym2 V) := Nnet.biUnion fun v => cutEdges H (Pof v)
            have hPof_cut_eq : ∀ v ∈ Nnet, cutEdges H (Pof v) = cutEdges H (clusterOf v) := by
              intro v _
              ext e
              induction e using Sym2.ind with
              | _ a b =>
                simp only [mem_cutEdges_iff, H, restrictGraph_adj_iff, Pof, Finset.mem_inter]
                tauto
            have hmem_pieces : ∀ X ∈ pieces, X = Prem ∨ ∃ v ∈ Nnet, X = Pof v := by
              intro X hX
              dsimp only [pieces] at hX
              split_ifs at hX
              · rcases Finset.mem_insert.mp hX with rfl | hXc
                · exact Or.inl rfl
                · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hXc).1
                  exact Or.inr ⟨v, hv, rfl⟩
              · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hX).1
                exact Or.inr ⟨v, hv, rfl⟩
            have hdecomp : IsExpanderDecompOn G A (φ / 2) W (C_top ∪ pieces.biUnion C_of_P) := by
              refine isExpanderDecompOn_of_partition G A W pieces ?_ ?_ ?_ C_top ?_ ?_ ?_ C_of_P ?_
              · intro P hP
                rcases hmem_pieces P hP with rfl | ⟨_, _, rfl⟩
                · exact Finset.sdiff_subset
                · exact Finset.inter_subset_left
              · intro P hP Q hQ hPQ
                rcases hmem_pieces P hP with rfl | ⟨u, hu, rfl⟩ <;>
                  rcases hmem_pieces Q hQ with rfl | ⟨v, hv, rfl⟩
                · exact absurd rfl hPQ
                · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem Pof hv)
                    Finset.sdiff_disjoint
                · exact Disjoint.mono_left (Finset.subset_biUnion_of_mem Pof hu)
                    Finset.disjoint_sdiff
                · exact hPof_disj u hu v hv fun huv => hPQ (by rw [huv])
              · intro u hu
                by_cases huC : u ∈ Vclust
                · obtain ⟨v, hvN, huv⟩ := Finset.mem_biUnion.mp huC
                  refine ⟨Pof v, ?_, huv⟩
                  have hne : (Pof v).Nonempty := ⟨u, huv⟩
                  have hmem : Pof v ∈ nonemptyClusters :=
                    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, hvN, rfl⟩, hne⟩
                  dsimp only [pieces]
                  split_ifs
                  · exact Finset.mem_insert_of_mem hmem
                  · exact hmem
                · have huP : u ∈ Prem := Finset.mem_sdiff.mpr ⟨hu, huC⟩
                  refine ⟨Prem, ?_, huP⟩
                  have hne : Prem.Nonempty := ⟨u, huP⟩
                  dsimp only [pieces]
                  simp [hne]
              · exact Finset.biUnion_subset.mpr fun v _ => cutEdges_subset_edgeFinset H (Pof v)
              · intro P hP u hu v hvW hvnot hadj
                rcases hmem_pieces P hP with rfl | ⟨w, hwN, rfl⟩
                · have hvC : v ∈ Vclust := by
                    by_contra hnc; exact hvnot (Finset.mem_sdiff.mpr ⟨hvW, hnc⟩)
                  obtain ⟨w, hwN, hvw⟩ := Finset.mem_biUnion.mp hvC
                  refine Finset.mem_biUnion.mpr ⟨w, hwN, ?_⟩
                  rw [mem_cutEdges_iff]
                  have hunw : u ∉ Pof w := fun h =>
                    (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨w, hwN, h⟩)
                  exact ⟨(restrictGraph_adj_iff G W u v).mpr
                    ⟨(Finset.mem_sdiff.mp hu).1, hvW, hadj⟩, Or.inr ⟨hvw, hunw⟩⟩
                · refine Finset.mem_biUnion.mpr ⟨w, hwN, ?_⟩
                  rw [mem_cutEdges_iff]
                  exact ⟨(restrictGraph_adj_iff G W u v).mpr
                    ⟨(Finset.mem_inter.mp hu).1, hvW, hadj⟩, Or.inl ⟨hu, hvnot⟩⟩
              · intro P hP u hu v hv hmem
                obtain ⟨w, hwN, hcutw⟩ := Finset.mem_biUnion.mp hmem
                rw [mem_cutEdges_iff] at hcutw
                rcases hmem_pieces P hP with rfl | ⟨z, hzN, rfl⟩
                · rcases hcutw.2 with ⟨huw, _⟩ | ⟨hvw, _⟩
                  · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨w, hwN, huw⟩)
                  · exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨w, hwN, hvw⟩)
                · by_cases hzw : z = w
                  · subst hzw
                    rcases hcutw.2 with ⟨_, hvn⟩ | ⟨_, hun⟩
                    · exact hvn hv
                    · exact hun hu
                  · rcases hcutw.2 with ⟨huw, _⟩ | ⟨hvw, _⟩
                    · exact Finset.disjoint_left.mp (hPof_disj z hzN w hwN hzw) hu huw
                    · exact Finset.disjoint_left.mp (hPof_disj z hzN w hwN hzw) hv hvw
              · intro P hP
                rcases hmem_pieces P hP with rfl | ⟨w, hwN, rfl⟩
                · exact (hC_of_P_spec Prem hPrem_lt).1
                · exact (hC_of_P_spec (Pof w) (hPof_lt w hwN)).1
            refine ⟨C_top ∪ pieces.biUnion C_of_P, hdecomp, ?_⟩
            simp only [hN1, ↓reduceIte]
            have hcard_top : (#C_top : ℝ) ≤ ∑ v ∈ Nnet, (cutSize H (clusterOf v) : ℝ) := by
              have h1 : #C_top ≤ ∑ v ∈ Nnet, #(cutEdges H (Pof v)) := Finset.card_biUnion_le
              have h2 : ∑ v ∈ Nnet, #(cutEdges H (Pof v)) =
                  ∑ v ∈ Nnet, cutSize H (clusterOf v) := by
                apply Finset.sum_congr rfl
                intro v hv
                rw [hPof_cut_eq v hv, card_cutEdges_eq_cutSize]
              rw [h2] at h1
              exact_mod_cast h1
            have hcard_pieces :
                (#(pieces.biUnion C_of_P) : ℝ) ≤
                  (∑ v ∈ Nnet, (#(C_of_P (Pof v)) : ℝ)) + (#(C_of_P Prem) : ℝ) := by
              have h1 : #(pieces.biUnion C_of_P) ≤ ∑ P ∈ pieces, #(C_of_P P) :=
                Finset.card_biUnion_le
              have h2 : ∑ P ∈ pieces, #(C_of_P P) ≤
                  (∑ P ∈ nonemptyClusters, #(C_of_P P)) + #(C_of_P Prem) := by
                dsimp only [pieces]
                split_ifs with hne
                · by_cases hmem : Prem ∈ nonemptyClusters
                  · rw [Finset.insert_eq_of_mem hmem]; omega
                  · rw [Finset.sum_insert hmem]; omega
                · omega
              have h3 : ∑ P ∈ nonemptyClusters, #(C_of_P P) ≤
                  ∑ v ∈ Nnet, #(C_of_P (Pof v)) := by
                have hinj : Set.InjOn Pof ({v ∈ Nnet | (Pof v).Nonempty} : Finset V) := by
                  intro u hu v hv huv
                  by_contra hne
                  have hu' := Finset.mem_filter.mp hu
                  have hv' := Finset.mem_filter.mp hv
                  have hdisj := hPof_disj u hu'.1 v hv'.1 hne
                  rw [huv] at hdisj
                  exact hv'.2.ne_empty (disjoint_self.mp hdisj)
                have himg : nonemptyClusters =
                    (Nnet.filter fun v => (Pof v).Nonempty).image Pof := by
                  ext P
                  simp only [nonemptyClusters, Finset.mem_filter, Finset.mem_image]
                  constructor
                  · rintro ⟨⟨v, hv, rfl⟩, hne⟩; exact ⟨v, ⟨hv, hne⟩, rfl⟩
                  · rintro ⟨v, ⟨hv, hne⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, hne⟩
                rw [himg, Finset.sum_image (fun u hu v hv => hinj hu hv)]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                  Nat.zero_le _
              have htot : #(pieces.biUnion C_of_P) ≤
                  (∑ v ∈ Nnet, #(C_of_P (Pof v))) + #(C_of_P Prem) :=
                h1.trans (h2.trans (Nat.add_le_add_right h3 _))
              exact_mod_cast htot
            have hcard_all : (#(C_top ∪ pieces.biUnion C_of_P) : ℝ) ≤
                (#C_top : ℝ) + (#(pieces.biUnion C_of_P) : ℝ) := by
              exact_mod_cast Finset.card_union_le C_top (pieces.biUnion C_of_P)
            have htop_bound : (#C_top : ℝ) ≤
                φ * edBeta (γ_fn N) (L_fn N) * (totalNatWeight (restrictNat A Vclust) : ℝ) *
                  Real.logb 2 ((N : ℝ) / a_lim) := by
              have hcut' : ∑ v ∈ Nnet, (cutSize H (clusterOf v) : ℝ) ≤
                  16 * φ * (8 : ℝ) ^ (L_fn N) * (γ_fn N) ^ 2 * (N : ℝ) *
                    Real.logb 2 ((N : ℝ) / a_lim) := by
                simpa [a_lim, hW_eq] using hclust_cut
              have hL2_pos : (0 : ℝ) < (L_fn N : ℝ) ^ 2 := by
                have : (0 : ℝ) < (L_fn N : ℝ) := by
                  exact_mod_cast (show 0 < L_fn N by linarith [hL_ge1 N])
                positivity
              have hN_le_L2V : (N : ℝ) ≤ (L_fn N : ℝ) ^ 2 *
                  (totalNatWeight (restrictNat A Vclust) : ℝ) := by
                have := (div_le_iff₀ hL2_pos).mp hVclust_ge
                linarith
              have hlog_nn : 0 ≤ Real.logb 2 ((N : ℝ) / a_lim) := by
                apply Real.logb_nonneg (by norm_num)
                rw [one_le_div (by linarith)]
                exact ha_lt_N.le
              calc (#C_top : ℝ)
                  ≤ ∑ v ∈ Nnet, (cutSize H (clusterOf v) : ℝ) := hcard_top
                _ ≤ 16 * φ * (8 : ℝ) ^ (L_fn N) * (γ_fn N) ^ 2 * (N : ℝ) *
                      Real.logb 2 ((N : ℝ) / a_lim) := hcut'
                _ ≤ 16 * φ * (8 : ℝ) ^ (L_fn N) * (γ_fn N) ^ 2 *
                      ((L_fn N : ℝ) ^ 2 * (totalNatWeight (restrictNat A Vclust) : ℝ)) *
                      Real.logb 2 ((N : ℝ) / a_lim) := by gcongr
                _ = φ * edBeta (γ_fn N) (L_fn N) * (totalNatWeight (restrictNat A Vclust) : ℝ) *
                      Real.logb 2 ((N : ℝ) / a_lim) := by rw [edBeta_eq]; ring
            have hclust_rec_bound :
                ∑ v ∈ Nnet, (#(C_of_P (Pof v)) : ℝ) ≤
                  φ * edBeta (γ_fn N) (L_fn N) * (totalNatWeight (restrictNat A Vclust) : ℝ) *
                    Real.logb 2 a_lim := by
              have hterm : ∀ v ∈ Nnet,
                  (#(C_of_P (Pof v)) : ℝ) ≤
                    φ * edBeta (γ_fn N) (L_fn N) *
                      (totalNatWeight (restrictNat A (Pof v)) : ℝ) * Real.logb 2 a_lim := by
                intro v hv
                have hspec := (hC_of_P_spec (Pof v) (hPof_lt v hv)).2
                have hle_a : (totalNatWeight (restrictNat A (Pof v)) : ℝ) ≤ a_lim := by
                  rw [hPof_mass v hv]; simpa [a_lim, hW_eq] using hclust_size v hv
                exact hspec.trans (hpot_le (hPof_lt v hv).le hle_a ha_ge1)
              calc ∑ v ∈ Nnet, (#(C_of_P (Pof v)) : ℝ)
                  ≤ ∑ v ∈ Nnet, φ * edBeta (γ_fn N) (L_fn N) *
                      (totalNatWeight (restrictNat A (Pof v)) : ℝ) * Real.logb 2 a_lim :=
                    Finset.sum_le_sum hterm
                _ = φ * edBeta (γ_fn N) (L_fn N) *
                      (∑ v ∈ Nnet, (totalNatWeight (restrictNat A (Pof v)) : ℝ)) *
                      Real.logb 2 a_lim := by
                    rw [Finset.mul_sum, Finset.sum_mul]
                _ = φ * edBeta (γ_fn N) (L_fn N) *
                      (totalNatWeight (restrictNat A Vclust) : ℝ) * Real.logb 2 a_lim := by
                    rw [← Nat.cast_sum, hsum_Pof_eq]
            have hrem_bound :
                (#(C_of_P Prem) : ℝ) ≤
                  φ * edBeta (γ_fn N) (L_fn N) * (totalNatWeight (restrictNat A Prem) : ℝ) *
                    Real.logb 2 (N : ℝ) :=
              (hC_of_P_spec Prem hPrem_lt).2.trans
                (hpot_le hPrem_lt.le (by exact_mod_cast hPrem_lt.le)
                  (by exact_mod_cast (show 1 ≤ N by omega)))
            have hlog_add :
                Real.logb 2 ((N : ℝ) / a_lim) + Real.logb 2 a_lim = Real.logb 2 (N : ℝ) := by
              rw [Real.logb_div hN_pos.ne' (by linarith)]
              ring
            have hrem_cast : (totalNatWeight (restrictNat A Vclust) : ℝ) +
                (totalNatWeight (restrictNat A Prem) : ℝ) = (N : ℝ) := by
              exact_mod_cast hrem_add
            calc (#(C_top ∪ pieces.biUnion C_of_P) : ℝ)
                ≤ (#C_top : ℝ) + (∑ v ∈ Nnet, (#(C_of_P (Pof v)) : ℝ)) + (#(C_of_P Prem) : ℝ) := by
                  linarith
              _ ≤ φ * edBeta (γ_fn N) (L_fn N) * (totalNatWeight (restrictNat A Vclust) : ℝ) *
                    Real.logb 2 ((N : ℝ) / a_lim) +
                  φ * edBeta (γ_fn N) (L_fn N) * (totalNatWeight (restrictNat A Vclust) : ℝ) *
                    Real.logb 2 a_lim +
                  φ * edBeta (γ_fn N) (L_fn N) * (totalNatWeight (restrictNat A Prem) : ℝ) *
                    Real.logb 2 (N : ℝ) := by linarith
              _ = φ * edBeta (γ_fn N) (L_fn N) * (totalNatWeight (restrictNat A Vclust) : ℝ) *
                    (Real.logb 2 ((N : ℝ) / a_lim) + Real.logb 2 a_lim) +
                  φ * edBeta (γ_fn N) (L_fn N) * (totalNatWeight (restrictNat A Prem) : ℝ) *
                    Real.logb 2 (N : ℝ) := by ring
              _ = φ * edBeta (γ_fn N) (L_fn N) *
                    ((totalNatWeight (restrictNat A Vclust) : ℝ) +
                      (totalNatWeight (restrictNat A Prem) : ℝ)) * Real.logb 2 (N : ℝ) := by
                  rw [hlog_add]; ring
              _ = φ * edBeta (γ_fn N) (L_fn N) * (N : ℝ) * Real.logb 2 (N : ℝ) := by
                  rw [hrem_cast]
      · -- Disconnected support case: some `u₀, v₀` have `D(u₀, v₀) > 0` and are unreachable in `H`.
        push Not at hreach_all
        rcases hreach_all with ⟨u₀, v₀, hD_pos, hnot_reach⟩
        have huv_ne : u₀ ≠ v₀ := fun h => hnot_reach (h ▸ SimpleGraph.Reachable.refl _)
        rw [productDemand_val_of_ne _ huv_ne] at hD_pos
        have hmul_pos : 0 < natWeight AW u₀ * natWeight AW v₀ :=
          (div_pos_iff_of_pos_right hW_pos).mp hD_pos
        have hu_pos : 0 < natWeight AW u₀ := by
          by_contra hle
          have h0 : natWeight AW u₀ = 0 := le_antisymm (not_lt.mp hle) (natWeight_nonneg AW u₀)
          rw [h0, zero_mul] at hmul_pos; exact lt_irrefl 0 hmul_pos
        have hv_pos : 0 < natWeight AW v₀ := by
          by_contra hle
          have h0 : natWeight AW v₀ = 0 := le_antisymm (not_lt.mp hle) (natWeight_nonneg AW v₀)
          rw [h0, mul_zero] at hmul_pos; exact lt_irrefl 0 hmul_pos
        let S' : Finset V := Finset.univ.filter fun w => H.Reachable u₀ w
        have huS : u₀ ∈ S' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
        have hvSc : v₀ ∈ S'ᶜ := Finset.mem_compl.mpr fun h => hnot_reach (Finset.mem_filter.mp h).2
        have hS'_pos : 0 < nodeWeightSum (natWeight AW) S' := by
          rw [nodeWeightSum_eq_sum]
          exact lt_of_lt_of_le hu_pos (Finset.single_le_sum (fun w _ => natWeight_nonneg AW w) huS)
        have hSc_pos : 0 < nodeWeightSum (natWeight AW) S'ᶜ := by
          rw [nodeWeightSum_eq_sum]
          exact lt_of_lt_of_le hv_pos (Finset.single_le_sum (fun w _ => natWeight_nonneg AW w) hvSc)
        have hS'_lt : nodeWeightSum (natWeight AW) S' < totalWeight (natWeight AW) := by
          linarith [nodeWeightSum_add_compl (natWeight AW) S']
        have hS'_cut0 : cutSize H S' = 0 := by
          rw [cutSize_eq_card_interedges, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro ⟨a, b⟩ hab
          rw [SimpleGraph.mem_interedges_iff, Finset.mem_compl] at hab
          exact hab.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hab.1).2.trans hab.2.2.reachable⟩)
        have hS'_cut : (cutSize H S' : ℝ) ≤
            12 * φ * min (nodeWeightSum (natWeight AW) S') (nodeWeightSum (natWeight AW) S'ᶜ) := by
          rw [hS'_cut0, Nat.cast_zero]
          exact mul_nonneg (by positivity) (le_min hS'_pos.le hSc_pos.le)
        obtain ⟨C, hdec, hb⟩ := htwo_way S' hS'_pos hS'_lt hS'_cut
        exact ⟨C, hdec, by simpa [hN1] using hb⟩

/-- **Algorithm 1 Correctness (Proposition 3.6 & Lemma 3.11)** of `arXiv:2602.15015`:
for any finite graph `G`, integral node-weighting `A : V → ℕ`, and `φ > 0`, Algorithm 1 produces
`C ⊆ E(G)` such that:
1. **(Proposition 3.6)** for every connected component `U` of `G - C`, `A|_U` is
   `(φ / 2)`-flow-expanding in `(G - C)[U]` (and in `G[U]`), and
2. **(Lemma 3.11)** `|C| ≤ φ · β(|A|) · |A| · log₂ |A|` (and `|C| = 0` for `|A| ≤ 1`). -/
theorem expander_decomp_algorithm1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : V → ℕ) {φ : ℝ} (hφ : 0 < φ) :
    ∃ C : Finset (Sym2 V),
      C ⊆ G.edgeFinset ∧
      (#C : ℝ) ≤
        (if totalNatWeight A ≤ 1 then 0
         else φ * edBetaExact (totalNatWeight A) * (totalNatWeight A : ℝ) *
           Real.logb 2 (totalNatWeight A : ℝ)) ∧
      ∀ U : (G.deleteEdges (C : Set (Sym2 V))).ConnectedComponent,
        IsFlowExpanding ((G.deleteEdges (C : Set (Sym2 V))).induce U.supp)
          (fun v : U.supp => (A v.1 : ℝ)) (φ / 2) ∧
        IsFlowExpanding (G.induce U.supp) (fun v : U.supp => (A v.1 : ℝ)) (φ / 2) := by
  obtain ⟨C, hdec, hbound⟩ :=
    exists_expander_decomp_on_parametrized G A hφ edGammaExact edLExact
      one_lt_edGammaExact one_le_edLExact edGammaExact_mono edLExact_mono
      (fun _ h3 => logb_lt_edGammaExact_pow_edLExact h3) Finset.univ
  have hC_sub : C ⊆ G.edgeFinset := by
    intro e he
    have := hdec.subset_edgeFinset he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at this ⊢
      exact ((restrictGraph_adj_iff G Finset.univ a b).mp this).2.2
  refine ⟨C, hC_sub, ?_, fun U => isFlowExpanding_induce_of_isExpanderDecompOn G A hdec U⟩
  rw [restrictNat_univ] at hbound
  simpa [edBetaExact_eq] using hbound

/-- **Theorem 3.1 (exact LP version)**: for any finite graph `G`, integral
node-weighting `A : V → ℕ`, and `φ > 0`, there exists `C ⊆ E(G)` such that every connected
component `U` of `G - C` has `A|_U` being `φ`-flow-expanding in `G[U]` (and `(G - C)[U]`), with
`|C| ≤ φ · |A| · log₂(|A|) · exp(39 √(log₂ log₂ |A|))` whenever `3 ≤ |A|` (and explicit small-`|A|`
bound `|C| = 0` for `|A| ≤ 1`, `|C| ≤ 2048 φ` for `|A| = 2`). -/
theorem thm_main_body_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : V → ℕ) {φ : ℝ} (hφ : 0 < φ) :
    ∃ C : Finset (Sym2 V),
      C ⊆ G.edgeFinset ∧
      (totalNatWeight A ≤ 1 → #C = 0) ∧
      (3 ≤ totalNatWeight A →
        (#C : ℝ) ≤ φ * (totalNatWeight A : ℝ) * Real.logb 2 (totalNatWeight A : ℝ) *
          Real.exp (39 * Real.sqrt (Real.logb 2 (Real.logb 2 (totalNatWeight A : ℝ))))) ∧
      (#C : ℝ) ≤
        (if totalNatWeight A ≤ 1 then 0
         else 2 * φ * edBetaExact (totalNatWeight A) * (totalNatWeight A : ℝ) *
           Real.logb 2 (totalNatWeight A : ℝ)) ∧
      ∀ U : (G.deleteEdges (C : Set (Sym2 V))).ConnectedComponent,
        IsFlowExpanding ((G.deleteEdges (C : Set (Sym2 V))).induce U.supp)
          (fun v : U.supp => (A v.1 : ℝ)) φ ∧
        IsFlowExpanding (G.induce U.supp) (fun v : U.supp => (A v.1 : ℝ)) φ := by
  obtain ⟨C, hsub, hbound, hexp⟩ := expander_decomp_algorithm1 G A (show 0 < 2 * φ by positivity)
  have h2half : 2 * φ / 2 = φ := by ring
  simp only [h2half] at hexp
  refine ⟨C, hsub, ?_, ?_, hbound, hexp⟩
  · intro h1
    simp only [h1, ↓reduceIte] at hbound
    have h0 : (#C : ℝ) = 0 := le_antisymm hbound (Nat.cast_nonneg _)
    exact_mod_cast h0
  · intro h3
    have hnot1 : ¬(totalNatWeight A ≤ 1) := by omega
    simp only [hnot1, ↓reduceIte] at hbound
    let u := Real.sqrt (Real.logb 2 (Real.logb 2 (totalNatWeight A : ℝ)))
    have hu : 1 / 2 < u := half_lt_sqrt_logb_logb_of_three_le h3
    have h2e : (2 : ℝ) ≤ Real.exp (2 * u) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    have hβ := edBetaExact_le_exp h3
    have hlog_nn : 0 ≤ Real.logb 2 (totalNatWeight A : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ totalNatWeight A by omega))
    calc (#C : ℝ)
        ≤ 2 * φ * edBetaExact (totalNatWeight A) * (totalNatWeight A : ℝ) *
            Real.logb 2 (totalNatWeight A : ℝ) := hbound
      _ ≤ 2 * φ * Real.exp (37 * u) * (totalNatWeight A : ℝ) *
            Real.logb 2 (totalNatWeight A : ℝ) := by gcongr
      _ = φ * (totalNatWeight A : ℝ) * Real.logb 2 (totalNatWeight A : ℝ) *
            (2 * Real.exp (37 * u)) := by ring
      _ ≤ φ * (totalNatWeight A : ℝ) * Real.logb 2 (totalNatWeight A : ℝ) *
            (Real.exp (2 * u) * Real.exp (37 * u)) := by gcongr
      _ = φ * (totalNatWeight A : ℝ) * Real.logb 2 (totalNatWeight A : ℝ) *
            Real.exp (39 * u) := by rw [← Real.exp_add]; congr 2; ring

/-- **Theorem 1.1 (exact LP version)**: setting `A = deg_G` in
Theorem 3.1, for any finite `n`-vertex, `m`-edge graph `G` (`n ≥ 3`) and `φ > 0`, there exists
`C ⊆ E(G)` such that every connected component of `G - C` is a `φ`-flow-expander and
`|C| ≤ φ · (log₂ n · exp(80 √(log₂ log₂ n))) · m`. -/
theorem thm_main_intro_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    {φ : ℝ} (hφ : 0 < φ) (hn : 3 ≤ Fintype.card V) :
    ∃ C : Finset (Sym2 V),
      C ⊆ G.edgeFinset ∧
      (#C : ℝ) ≤
        φ * (Real.logb 2 (Fintype.card V : ℝ) *
          Real.exp (80 * Real.sqrt (Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ))))) *
          (#G.edgeFinset : ℝ) ∧
      ∀ U : (G.deleteEdges (C : Set (Sym2 V))).ConnectedComponent,
        IsFlowExpander ((G.deleteEdges (C : Set (Sym2 V))).induce U.supp) φ := by
  classical
  let A : V → ℕ := fun v => G.degree v
  have hAtot : totalNatWeight A = 2 * #G.edgeFinset := by
    rw [totalNatWeight_eq_sum]
    exact G.sum_degrees_eq_twice_card_edges
  obtain ⟨C, hsub, hle1, hge3, hbound, hexp⟩ := thm_main_body_exact G A hφ
  refine ⟨C, hsub, ?_, ?_⟩
  · let n := Fintype.card V
    let m := #G.edgeFinset
    let u := Real.sqrt (Real.logb 2 (Real.logb 2 (n : ℝ)))
    have hu : 1 / 2 < u := half_lt_sqrt_logb_logb_of_three_le hn
    have hlogn_gt1 : (1 : ℝ) < Real.logb 2 (n : ℝ) := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [logb_three_gt_three_halves,
        Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hn3]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    by_cases hm0 : m = 0
    · have hA0 : totalNatWeight A ≤ 1 := by omega
      rw [hle1 hA0, Nat.cast_zero]
      have hm0' : (#G.edgeFinset : ℝ) = 0 := by exact_mod_cast hm0
      rw [hm0', mul_zero]
    · by_cases hm1 : m = 1
      · have hA2 : totalNatWeight A = 2 := by omega
        rw [hA2] at hbound
        norm_num at hbound
        rw [edBetaExact_two] at hbound
        have h2048 : (2048 : ℝ) ≤ Real.exp (80 * u) := by
          have h1 : (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
          have h2 : (2 : ℝ) ^ 11 ≤ Real.exp 11 := by
            have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) h2e 11
            rw [← Real.exp_nat_mul] at this
            simpa using this
          rw [h1]
          exact h2.trans (Real.exp_le_exp.mpr (by linarith))
        have hm1R : (#G.edgeFinset : ℝ) = 1 := by exact_mod_cast hm1
        rw [hm1R, mul_one]
        calc (#C : ℝ) ≤ 2 * φ * 512 * 2 := hbound
          _ = φ * 2048 := by ring
          _ ≤ φ * (1 * Real.exp (80 * u)) := by nlinarith
          _ ≤ φ * (Real.logb 2 (n : ℝ) * Real.exp (80 * u)) := by
              have hexp_pos : 0 ≤ Real.exp (80 * u) := (Real.exp_pos _).le
              gcongr
      · have hA3 : 3 ≤ totalNatWeight A := by omega
        have hC_ge3 := hge3 hA3
        have h2m_le_n2 : (totalNatWeight A : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hnat : totalNatWeight A ≤ n * n := by
            rw [totalNatWeight_eq_sum]
            calc ∑ v : V, G.degree v ≤ ∑ _v : V, n :=
                  Finset.sum_le_sum fun v _ => (G.degree_lt_card_verts v).le
              _ = n * n := by simp [n]
          simpa [sq] using (show (totalNatWeight A : ℝ) ≤ (n * n : ℕ) by exact_mod_cast hnat)
        have hA_pos : (0 : ℝ) < (totalNatWeight A : ℝ) := by positivity
        have hlogA_le : Real.logb 2 (totalNatWeight A : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
          calc Real.logb 2 (totalNatWeight A : ℝ)
              ≤ Real.logb 2 ((n : ℝ) ^ 2) :=
                Real.logb_le_logb_of_le (by norm_num) hA_pos h2m_le_n2
            _ = 2 * Real.logb 2 (n : ℝ) := by
                rw [Real.logb_pow]; norm_num
        have hloglogA_le :
            Real.logb 2 (Real.logb 2 (totalNatWeight A : ℝ)) ≤
              3 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
          have hlogA_pos : 0 < Real.logb 2 (totalNatWeight A : ℝ) := by
            have : (3 : ℝ) ≤ (totalNatWeight A : ℝ) := by exact_mod_cast hA3
            linarith [logb_three_gt_three_halves,
              Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) this]
          have h1 : Real.logb 2 (Real.logb 2 (totalNatWeight A : ℝ)) ≤
              Real.logb 2 (2 * Real.logb 2 (n : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hlogA_pos hlogA_le
          rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at h1
          linarith [half_lt_logb_logb_of_three_le hn]
        have hsqrt_le :
            Real.sqrt (Real.logb 2 (Real.logb 2 (totalNatWeight A : ℝ))) ≤ (7 / 4) * u := by
          have h3 : Real.logb 2 (Real.logb 2 (totalNatWeight A : ℝ)) ≤
              (7 / 4 : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
            have hll_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) :=
              lt_trans (by norm_num) (half_lt_logb_logb_of_three_le hn)
            nlinarith
          calc Real.sqrt (Real.logb 2 (Real.logb 2 (totalNatWeight A : ℝ)))
              ≤ Real.sqrt ((7 / 4 : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 (n : ℝ))) :=
                Real.sqrt_le_sqrt h3
            _ = Real.sqrt ((7 / 4 : ℝ) ^ 2) * u := Real.sqrt_mul (by norm_num) _
            _ = (7 / 4) * u := by rw [Real.sqrt_sq (by norm_num)]
        have h4e : (4 : ℝ) ≤ Real.exp (4 * u) := by
          have h2 : (4 : ℝ) ≤ Real.exp 2 := by
            have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) h2e 2
            rw [← Real.exp_nat_mul] at this
            norm_num at this
            exact this
          exact h2.trans (Real.exp_le_exp.mpr (by linarith))
        have hA_cast : (totalNatWeight A : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hAtot
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hlogA_nn : 0 ≤ Real.logb 2 (totalNatWeight A : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ totalNatWeight A by omega))
        have hlogA_le' : Real.logb 2 (2 * (m : ℝ)) ≤ 2 * Real.logb 2 (n : ℝ) :=
          hA_cast ▸ hlogA_le
        have hsqrt_le' :
            Real.sqrt (Real.logb 2 (Real.logb 2 (2 * (m : ℝ)))) ≤ (7 / 4) * u :=
          hA_cast ▸ hsqrt_le
        calc (#C : ℝ)
            ≤ φ * (totalNatWeight A : ℝ) * Real.logb 2 (totalNatWeight A : ℝ) *
                Real.exp (39 * Real.sqrt (Real.logb 2 (Real.logb 2 (totalNatWeight A : ℝ)))) :=
              hC_ge3
          _ = φ * (2 * (m : ℝ)) * Real.logb 2 (2 * (m : ℝ)) *
                Real.exp (39 * Real.sqrt (Real.logb 2 (Real.logb 2 (2 * (m : ℝ))))) := by
              rw [hA_cast]
          _ ≤ φ * (2 * (m : ℝ)) * (2 * Real.logb 2 (n : ℝ)) *
                Real.exp (39 * ((7 / 4) * u)) := by
              have hlog2m_nn : 0 ≤ Real.logb 2 (2 * (m : ℝ)) := hA_cast ▸ hlogA_nn
              gcongr
          _ = φ * (Real.logb 2 (n : ℝ) * (4 * Real.exp (39 * ((7 / 4) * u)))) * (m : ℝ) := by ring
          _ ≤ φ * (Real.logb 2 (n : ℝ) * (Real.exp (4 * u) * Real.exp (39 * ((7 / 4) * u)))) *
                (m : ℝ) := by gcongr
          _ ≤ φ * (Real.logb 2 (n : ℝ) * Real.exp (80 * u)) * (m : ℝ) := by
              rw [← Real.exp_add]
              have hexp_le : Real.exp (4 * u + 39 * ((7 / 4) * u)) ≤ Real.exp (80 * u) :=
                Real.exp_le_exp.mpr (by linarith)
              gcongr
  · intro U
    have hU := (hexp U).1
    have hdeg_le : ∀ x : U.supp, degWeight ((G.deleteEdges (C : Set (Sym2 V))).induce U.supp) x ≤
        (A x.1 : ℝ) := by
      intro x
      rw [degWeight_apply]
      norm_cast
      have hsub_n : #(((G.deleteEdges (C : Set (Sym2 V))).induce U.supp).neighborFinset x) ≤
          #(G.neighborFinset x.1) := by
        calc #(((G.deleteEdges (C : Set (Sym2 V))).induce U.supp).neighborFinset x)
            = #((((G.deleteEdges (C : Set (Sym2 V))).induce U.supp).neighborFinset x).image
                Subtype.val) :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ #(G.neighborFinset x.1) := by
              apply Finset.card_le_card
              intro y hy
              rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
              rw [SimpleGraph.mem_neighborFinset] at hw ⊢
              exact hw.1
      simpa [A, SimpleGraph.card_neighborFinset_eq_degree] using hsub_n
    rw [isFlowExpander_iff]
    exact hU.mono_weight hdeg_le

end Algorithm1

end Papers.arxiv_2602_15015
