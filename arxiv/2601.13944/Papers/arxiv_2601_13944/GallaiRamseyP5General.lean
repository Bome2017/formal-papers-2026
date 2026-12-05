module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Wang, Lanyanni Zhang, Meiqin Wei, Mark
   Budden, "Gallai-Ramsey Numbers for $\ell$-Connected Graphs", arXiv:2601.13944,
   https://arxiv.org/abs/2601.13944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13944.Defs
public import Papers.arxiv_2601_13944.ConnectivityAndK5
public import Papers.arxiv_2601_13944.GallaiRamseyClaw
public import Papers.arxiv_2601_13944.RainbowP5Structure
public import Papers.arxiv_2601_13944.RainbowP5Induction
public import Papers.arxiv_2601_13944.RainbowP5Extraction

import Papers.arxiv_2601_13944.MatulaConnectivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Gallai–Ramsey Numbers for Rainbow $P_5$ and $\ell$-Connected Graphs: General $\ell$

Formalization of Section 2's general-connectivity results (`\label{Tm:k=l}` and Theorem 2.6,
lines 260–302) of *Gallai-Ramsey Numbers for $\ell$-Connected Graphs*, using standard Lean axioms.

## Main declarations

- Section 2 bounds and exact values for $k = 3$ and $k \ge 6$ (`ℓ ≥ 2`):
  `gallaiRamseyConnectivity_three_pathGraph_five_bounds`,
  `gallaiRamseyConnectivity_pathGraph_five_le_order`,
  `gallaiRamseyConnectivity_six_pathGraph_five_eq`, and
  `gallaiRamseyConnectivity_seven_le_pathGraph_five_eq`.
- Theorem 2.5 (`\label{Tm:k=l}`, `ℓ ≥ 5`), valid upper bounds, monotone-threshold repairs,
  small-$k$ exactness, and disproofs of the literal Case 1 lower bound and Case 2 equality:
  `forall_rainbow_pathGraph_five_or_vertexConnected_of_case1`,
  `gallaiRamseyConnectivity_pathGraph_five_case1_le`,
  `exists_exact_pathGraph_five_avoiding_vertexConnected_two_mul_sub_one`,
  `two_mul_le_of_forall_ge_rainbow_pathGraph_five_or_vertexConnected`,
  `le_gallaiRamseyConnectivity_pathGraph_five_case1_of_le_five`,
  `exists_thm25_case1_ge_six_witness`,
  `gallaiRamseyConnectivity_pathGraph_five_lt_two_mul_of_six_le`,
  `not_thm25_case1_lower_literal`, `exists_exact_pathGraph_five_avoiding_vertexConnected_succ`,
  `forall_rainbow_pathGraph_five_or_vertexConnected_of_case2`,
  `gallaiRamseyConnectivity_pathGraph_five_case2_le`,
  `add_two_le_of_forall_ge_rainbow_pathGraph_five_or_vertexConnected`,
  `gallaiRamseyConnectivity_five_pathGraph_five_case2_eq`, `exists_thm25_case2_ge_six_witness`,
  `gallaiRamseyConnectivity_pathGraph_five_lt_add_two_of_six_le`, `not_thm25_case2_literal`,
  `forall_rainbow_pathGraph_five_or_vertexConnected_of_case3`,
  `gallaiRamseyConnectivity_pathGraph_five_case3_eq`, and
  `gallaiRamseyConnectivity_pathGraph_five_general_bounds`.
- Theorem 2.6 (lines 293–302), valid upper bounds, `k = 5, ℓ = 2` sharpness, disproofs of the
  literal equality and monotone threshold, and explicit refutation of the line-297 coloring:
  `forall_rainbow_pathGraph_five_or_vertexConnectedOrder_ge`,
  `gallaiRamseyConnectivityOrder_pathGraph_five_le`,
  `forall_rainbow_pathGraph_five_or_vertexConnectedOrder_succ_le_of_three_le`,
  `gallaiRamseyConnectivityOrder_pathGraph_five_le_succ_of_three_le`,
  `gallaiRamseyConnectivityOrder_five_pathGraph_five_two`, `exists_thm26_hypothesis_witness`,
  `gallaiRamseyConnectivityOrder_five_three_six_le`,
  `gallaiRamseyConnectivityOrder_pathGraph_five_lt_of_three_le`,
  `gallaiRamseyConnectivityOrder_pathGraph_five_lt_of_six_le`, `not_thm26_literal`,
  `not_thm26_monotone_threshold_eq_literal`, `thm26Line297Coloring`,
  `thm26Line297Coloring_isExactEdgeLabeling`, and
  `thm26Line297Coloring_hasRainbowCopy_pathGraph_five`.

## Source correspondence

`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex`
(`arXiv:2601.13944v1`):
- Section 2 (lines 260, 291): `gallaiRamseyConnectivity_three_pathGraph_five_bounds` and
  `gallaiRamseyConnectivity_pathGraph_five_le_order`.
- Theorem 2.5 (`\label{Tm:k=l}`, lines 262–289): Case 1–3 bounds, repairs, and disproofs.
- Theorem 2.6 (lines 293–302): fixed-order bounds, `k = 5, ℓ = 2` sharpness, and disproofs.

## Formalization Notes

1. In Theorem 2.5 (`\label{Tm:k=l}`, lines 262–270, 275, 281), Case 1 states
   `2ℓ ≤ gr_k(P_5 : ℱ^ℓ)` for all `4 ≤ k ≤ ⌈ℓ/2⌉ + 1` and Case 2 states
   `gr_k(P_5 : ℱ^ℓ) = ℓ + 2` for all `⌈ℓ/2⌉ + 2 ≤ k ≤ ℓ + 1`. For `k ≥ 6`, exact `k`-colorings
   on `K_5` (when `k = 6`) and `K_{basicLowerBound k}` (when `k ≥ 7`) already force rainbow `P_5`,
   so `gr_k(P_5 : ℱ^ℓ) = 5` (`k = 6`) and `gr_k(P_5 : ℱ^ℓ) = basicLowerBound k` (`k ≥ 7`),
   strictly below `2ℓ` and `ℓ + 2` (`not_thm25_case1_lower_literal`, `not_thm25_case2_literal`).
   The `K_{2ℓ-1}` and `K_{ℓ+1}` constructions instead establish the monotone threshold bounds
   `2ℓ ≤ n₀` and `ℓ + 2 ≤ n₀` for all `n ≥ n₀`, while the literal statements hold for `k ≤ 5`.
2. In Theorem 2.6 (lines 293–302), `gr_k(P_5 : ℱ_n^ℓ) = n + ℓ - 1` is claimed for
   `n ≥ ℓ + 3`, `2 ≤ ℓ ≤ 2k - 4`, `n ≥ k ≥ 5`. The literal equality holds at `k = 5, ℓ = 2`
   (`n + 1`), but fails whenever `ℓ ≥ 3` (where `n + 1` suffices) or `k ≥ 6` (where `gr_6 ≤ 5` and
   `gr_k = basicLowerBound k` for `k ≥ 7`; `not_thm26_literal`,
   `not_thm26_monotone_threshold_eq_literal`), and the line-297 coloring already contains a rainbow
   `P_5` `u₁ - v₁ - u₂ - u₃ - v₂` (`thm26Line297Coloring_hasRainbowCopy_pathGraph_five`).
-/

public section

namespace Papers.arxiv_2601_13944

open Finset Function
open scoped SimpleGraph

/-! ### 1. Arithmetic Helpers, Shared Constructions, and `k = 3`, `k ≥ 6` Exact Values -/

section SharedHelpersAndGeneralK

private lemma two_mul_choose_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma basicLowerBound_eq_four_of_le_six {k : ℕ} (hk4 : 4 ≤ k) (hk6 : k ≤ 6) :
    basicLowerBound k = 4 := by
  apply le_antisymm
  · rw [basicLowerBound_le_iff]; exact ⟨by omega, by have := two_mul_choose_two_eq 4; omega⟩
  · by_contra! hlt
    have hle := (basicLowerBound_le_iff.mp (Nat.lt_succ_iff.mp hlt)).2
    have hch := two_mul_choose_two_eq 3; omega

private lemma basicLowerBound_four_eq : basicLowerBound 4 = 4 :=
  basicLowerBound_eq_four_of_le_six (by decide) (by decide)
private lemma basicLowerBound_five_eq : basicLowerBound 5 = 4 :=
  basicLowerBound_eq_four_of_le_six (by decide) (by decide)
private lemma basicLowerBound_six_eq : basicLowerBound 6 = 4 :=
  basicLowerBound_eq_four_of_le_six (by decide) (by decide)

private lemma not_hasMonochromaticFamilyCopy_vertexConnectedFamily_four {k ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    (C : SimpleGraph.TopEdgeLabeling (Fin 4) (Fin k)) :
    ¬ HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  rw [hasMonochromaticFamilyCopy_vertexConnectedFamily_iff]
  rintro ⟨_, H, hH⟩
  have : Fintype H.verts := Fintype.ofFinite H.verts
  have h1 := Nat.card_eq_fintype_card (α := H.verts) ▸ hH.add_one_le_natCard
  have hle4 : Fintype.card H.verts ≤ 4 :=
    (Fintype.card_le_of_injective (Subtype.val : H.verts → Fin 4) Subtype.val_injective).trans_eq
      (Fintype.card_fin 4)
  omega

private lemma basicLowerBound_le_sub_one_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    basicLowerBound k ≤ k - 1 := by
  rw [basicLowerBound_le_iff]
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 5 := ⟨k - 5, by omega⟩
  have hch := two_mul_choose_two_eq (t + 4)
  have hsub : t + 4 - 1 = t + 3 := by omega
  rw [hsub] at hch
  have hmul : 2 * (t + 5) ≤ (t + 4) * (t + 3) := by nlinarith
  have hk1 : t + 5 - 1 = t + 4 := by omega
  rw [hk1]; exact ⟨by omega, by omega⟩

private lemma five_le_basicLowerBound_of_seven_le {k : ℕ} (hk : 7 ≤ k) :
    5 ≤ basicLowerBound k := by
  by_contra! hlt
  have hle := (basicLowerBound_le_iff.mp (Nat.lt_succ_iff.mp hlt)).2
  have hch := two_mul_choose_two_eq 4
  omega

private lemma sqrt_eleven_thirds_gt_nineteen_tenths : (19 : ℝ) / 10 < Real.sqrt (11 / 3) := by
  have hsq : Real.sqrt (11 / 3) ^ 2 = 11 / 3 := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (11 / 3) := Real.sqrt_nonneg _
  nlinarith

private lemma two_mul_sub_one_le_of_isDominantColorPartition {V : Type*} [Fintype V] {k : ℕ}
    {C : SimpleGraph.TopEdgeLabeling V (Fin k)} (hC : IsExactEdgeLabeling C)
    {d : Fin k} (hdom : IsDominantColorPartition C d) : 2 * (k - 1) ≤ Fintype.card V := by
  classical
  rw [isDominantColorPartition_def] at hdom
  obtain ⟨P, hPpart, hPwithin, hPcross⟩ := hdom
  let I : Finset (Fin k) := Finset.univ.erase d
  let Q : Fin k → Finset V := fun i ↦ Finset.univ.filter (· ∈ P i)
  have hdisj : (I : Set (Fin k)).PairwiseDisjoint Q := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    obtain ⟨_, _, huniq⟩ := hPpart v
    exact hij ((huniq i (Finset.mem_filter.mp hvi).2).trans
      (huniq j (Finset.mem_filter.mp hvj).2).symm)
  have htwo : ∀ i ∈ I, 2 ≤ (Q i).card := fun i hi ↦ by
    have hid : i ≠ d := (Finset.mem_erase.mp hi).1
    have hnc := two_le_ncard_parts_of_isDominantColorPartition hC hPpart hPwithin hPcross hid
    have hcoe : (Q i : Set V) = P i := by ext x; simp [Q]
    have hcard : (P i).ncard = (Q i).card := by rw [← hcoe, Set.ncard_coe_finset]
    omega
  have hIcard : I.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ, Fintype.card_fin]
  have hsum : 2 * (k - 1) ≤ (I.biUnion Q).card := by
    rw [Finset.card_biUnion hdisj]
    have h1 : ∑ _i ∈ I, 2 ≤ ∑ i ∈ I, (Q i).card := Finset.sum_le_sum htwo
    rwa [Finset.sum_const, hIcard, smul_eq_mul, mul_comm] at h1
  exact hsum.trans ((Finset.card_le_univ _).trans_eq (Finset.card_univ (α := V)))

private def starCliqueColoring (k m : ℕ) (hk : 3 ≤ k) (_hm : k ≤ m) :
    SimpleGraph.TopEdgeLabeling (Fin m) (Fin k) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦
      if x.1 = 0 then ⟨min y.1 (k - 1), by omega⟩
      else if y.1 = 0 then ⟨min x.1 (k - 1), by omega⟩
      else ⟨0, by omega⟩)
    (fun x y _ ↦ by
      by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0 <;> simp [hx, hy])

private lemma starCliqueColoring_isExactEdgeLabeling {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) :
    IsExactEdgeLabeling (starCliqueColoring k m hk hm) := by
  rw [isExactEdgeLabeling_top_iff]
  intro c
  by_cases hc0 : c.1 = 0
  · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], ?_⟩
    have h10 : (1 : ℕ) ≠ 0 := by decide
    have h20 : (2 : ℕ) ≠ 0 := by decide
    simp only [starCliqueColoring, SimpleGraph.EdgeLabeling.get_mk, h10, h20, ↓reduceIte]
    exact Fin.ext hc0.symm
  · refine ⟨⟨0, by omega⟩, ⟨c.1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
    simp only [starCliqueColoring, SimpleGraph.EdgeLabeling.get_mk, ↓reduceIte]
    exact Fin.ext (Nat.min_eq_left (by have := c.isLt; omega))

private lemma starCliqueColoring_isNearlyMonochromatic {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) :
    IsNearlyMonochromatic (starCliqueColoring k m hk hm) := by
  rw [isNearlyMonochromatic_iff]
  refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, fun {x y} _ hx hy ↦ ?_⟩
  have hx0 : x.1 ≠ 0 := fun h ↦ hx (Fin.ext h)
  have hy0 : y.1 ≠ 0 := fun h ↦ hy (Fin.ext h)
  simp only [starCliqueColoring, SimpleGraph.EdgeLabeling.get_mk, hx0, hy0, ↓reduceIte]

private lemma starCliqueColoring_not_hasMonochromaticFamilyCopy_of_le_succ {k m ℓ : ℕ}
    (hk : 3 ≤ k) (hm : k ≤ m) (hℓ : 2 ≤ ℓ) (hmℓ : m ≤ ℓ + 1) :
    ¬ HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) (starCliqueColoring k m hk hm) := by
  classical
  rw [hasMonochromaticFamilyCopy_vertexConnectedFamily_iff]
  rintro ⟨i, H, hH⟩
  have : Fintype H.verts := Fintype.ofFinite H.verts
  have hcardH : ℓ + 1 ≤ Fintype.card H.verts :=
    Nat.card_eq_fintype_card (α := H.verts) ▸ hH.add_one_le_natCard
  have hle_m : Fintype.card H.verts ≤ m := by
    have := Fintype.card_le_of_injective (Subtype.val : H.verts → Fin m) Subtype.val_injective
    simpa only [Fintype.card_fin] using this
  have hm_eq : m = ℓ + 1 := by omega
  have hcard_eq : Fintype.card H.verts = ℓ + 1 := by omega
  by_cases hi0 : i = ⟨0, by omega⟩
  · let z0 : Fin m := ⟨0, by omega⟩
    have hiso : ∀ w : Fin m, ¬ ((starCliqueColoring k m hk hm).labelGraph i).Adj z0 w :=
      fun w hadj ↦ by
        rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj
        have hne : w.1 ≠ 0 := fun h ↦ hadj.1 (Fin.ext h.symm)
        have hc := congrArg Fin.val (hadj.2.trans hi0)
        simp only [starCliqueColoring, SimpleGraph.EdgeLabeling.get_mk, z0, ↓reduceIte] at hc
        omega
    obtain ⟨f⟩ := isContained_induce_compl_singleton_of_isolated (by omega : 1 ≤ ℓ) hH
      H.coe_isContained hiso
    have hcard_le := Fintype.card_le_of_injective f f.injective
    have hcompl : Fintype.card ↑({z0}ᶜ : Set (Fin m)) = m - 1 := by
      change Fintype.card {x : Fin m // ¬ x = z0} = m - 1
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  · have hex : ∃ w : H.verts, w.1.1 ≠ 0 := by
      by_contra! hall
      have hinj : Function.Injective (fun _ : H.verts ↦ (0 : Fin 1)) := fun a b _ ↦
        Subtype.ext (Fin.ext ((hall a).trans (hall b).symm))
      have h1 := (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_fin 1)
      omega
    obtain ⟨w, hw0⟩ := hex
    have hdeg : ℓ ≤ (H.coe.neighborFinset w).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      convert le_degree_of_isVertexConnected hH w
    have hsub : H.coe.neighborFinset w ⊆ Finset.univ.filter fun u : H.verts ↦ u.1.1 = 0 := by
      intro u hu
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hadj := H.adj_sub ((H.coe.mem_neighborFinset w u).mp hu)
      rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj
      have hc := hadj.2
      simp only [starCliqueColoring, SimpleGraph.EdgeLabeling.get_mk, hw0, ↓reduceIte] at hc
      split_ifs at hc with hu0
      · exact hu0
      · exfalso; exact hi0 hc.symm
    have hcard1 : (Finset.univ.filter fun u : H.verts ↦ u.1.1 = 0).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact Subtype.ext (Fin.ext (ha.2.trans hb.2.symm))
    have hdeg_le : (H.coe.neighborFinset w).card ≤ 1 :=
      (Finset.card_le_card hsub).trans hcard1
    omega

private lemma starCliqueColoring_not_vertexConnectedOrderFamily {k m ℓ n : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) (hℓ : 2 ≤ ℓ) :
    ¬ HasMonochromaticFamilyCopy (vertexConnectedOrderFamily ℓ n)
      (starCliqueColoring k m hk hkm) := by
  classical
  rw [hasMonochromaticFamilyCopy_vertexConnectedOrderFamily_iff_induce]
  rintro ⟨i, S, hScard, hconn⟩
  have hSle : S.card ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
  have hm_eq : m = n := by omega
  have hmem_univ : ∀ x : Fin m, x ∈ (S : Set (Fin m)) := fun x ↦ by
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; omega)
    simp [hSuniv]
  by_cases hi0 : i = ⟨0, by omega⟩
  · let z0 : ↑(S : Set (Fin m)) := ⟨⟨0, by omega⟩, hmem_univ _⟩
    have hiso : ∀ w : ↑(S : Set (Fin m)),
        ¬ (((starCliqueColoring k m hk hkm).labelGraph i).induce
            (S : Set (Fin m))).Adj z0 w := fun w hadj ↦ by
      rw [SimpleGraph.induce_adj, SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj
      have hne : w.1.1 ≠ 0 := fun h ↦ hadj.1 (Fin.ext h.symm)
      have hc := congrArg Fin.val (hadj.2.trans hi0)
      simp only [starCliqueColoring, SimpleGraph.EdgeLabeling.get_mk, z0, ↓reduceIte] at hc
      omega
    obtain ⟨f⟩ := isContained_induce_compl_singleton_of_isolated (by omega : 1 ≤ ℓ) hconn
      (SimpleGraph.IsContained.refl _) hiso
    have hcard_le := Fintype.card_le_of_injective f f.injective
    have hcompl : Fintype.card ↑({z0}ᶜ : Set ↑(S : Set (Fin m))) =
        Fintype.card ↑(S : Set (Fin m)) - 1 := by
      change Fintype.card {x : ↑(S : Set (Fin m)) // ¬ x = z0} =
        Fintype.card ↑(S : Set (Fin m)) - 1
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hS_card : Fintype.card ↑(S : Set (Fin m)) = n := by simpa using hScard
    omega
  · let w : ↑(S : Set (Fin m)) := ⟨⟨1, by omega⟩, hmem_univ _⟩
    have hdeg : ℓ ≤ ((((starCliqueColoring k m hk hkm).labelGraph i).induce
        (S : Set (Fin m))).neighborFinset w).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact le_degree_of_isVertexConnected hconn w
    have hsub : (((starCliqueColoring k m hk hkm).labelGraph i).induce
          (S : Set (Fin m))).neighborFinset w ⊆
        Finset.univ.filter fun u : ↑(S : Set (Fin m)) ↦ u.1.1 = 0 := by
      intro u hu
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
        SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hu
      have hc := hu.2
      simp only [starCliqueColoring, SimpleGraph.EdgeLabeling.get_mk, w,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hc
      split_ifs at hc with hu0
      · exact hu0
      · exfalso; exact hi0 hc.symm
    have hcard1 : (Finset.univ.filter fun u : ↑(S : Set (Fin m)) ↦ u.1.1 = 0).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact Subtype.ext (Fin.ext (ha.2.trans hb.2.symm))
    have hdeg_le : ((((starCliqueColoring k m hk hkm).labelGraph i).induce
        (S : Set (Fin m))).neighborFinset w).card ≤ 1 :=
      (Finset.card_le_card hsub).trans hcard1
    omega

/-- Section 2 (line 260): for `5 ≤ ℓ`,
`6 * ℓ - 5 ≤ gr_3(P_5 : ℱ^ℓ) ≤ 10 * ℓ - 10`. -/
theorem gallaiRamseyConnectivity_three_pathGraph_five_bounds {ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    6 * ℓ - 5 ≤ gallaiRamseyConnectivity 3 (SimpleGraph.pathGraph 5) ℓ ∧
      gallaiRamseyConnectivity 3 (SimpleGraph.pathGraph 5) ℓ ≤ 10 * ℓ - 10 := by
  rw [gallaiRamseyConnectivity_eq_connectivityRamseyNumber_of_lt_four
    (by decide) (by decide) (by omega)]
  obtain ⟨hlo, hhi⟩ := connectivityRamseyNumber_bounds (k := 3) (ℓ := ℓ) (by decide) (by omega)
  refine ⟨by omega, ?_⟩
  have hlt_real : (connectivityRamseyNumber 3 ℓ : ℝ) < ((10 * ℓ - 9 : ℕ) : ℝ) := by
    have hℓ1 : 1 ≤ ℓ := by omega
    have h10 : ((10 * ℓ - 9 : ℕ) : ℝ) =
        ((10 : ℝ) / 3) * (3 : ℝ) * ((ℓ - 1 : ℕ) : ℝ) + 1 := by
      have hsub : 10 * ℓ - 9 = 10 * (ℓ - 1) + 1 := by omega
      rw [hsub]
      push_cast
      ring
    linarith
  have hlt : connectivityRamseyNumber 3 ℓ < 10 * ℓ - 9 := by exact_mod_cast hlt_real
  omega

/-- Section 2 (line 291): for `1 ≤ k` and `ℓ + 1 ≤ n`,
`gr_k(P_5 : ℱ^ℓ) ≤ gr_k(P_5 : ℱ_n^ℓ)`. -/
theorem gallaiRamseyConnectivity_pathGraph_five_le_order {k ℓ n : ℕ} (hk : 1 ≤ k)
    (hn : ℓ + 1 ≤ n) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ ≤
      gallaiRamseyConnectivityOrder k (SimpleGraph.pathGraph 5) ℓ n :=
  gallaiRamseyConnectivity_le_gallaiRamseyConnectivityOrder (SimpleGraph.pathGraph 5) hk hn

/-- For `2 ≤ ℓ`, `gr_6(P_5 : ℱ^ℓ) = 5`. -/
theorem gallaiRamseyConnectivity_six_pathGraph_five_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    gallaiRamseyConnectivity 6 (SimpleGraph.pathGraph 5) ℓ = 5 := by
  classical
  rw [gallaiRamseyConnectivity_def]
  apply le_antisymm
  · refine gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5) (by decide)
      ((exists_isExactEdgeLabeling_fin_iff (by decide)).mpr
        (by rw [basicLowerBound_six_eq]; decide))
      fun C hC ↦ Or.inl (hasRainbowCopy_pathGraph_five_of_isExactEdgeLabeling_six_fin_five C hC)
  · rw [le_gallaiRamseyNumber_iff (SimpleGraph.pathGraph 5) (by decide)
      (exists_vertexConnectedFamily ℓ)]
    intro n _ hnb hlt
    rw [basicLowerBound_six_eq] at hnb
    have hn4 : n = 4 := by omega
    subst hn4
    obtain ⟨C, hC⟩ := (exists_isExactEdgeLabeling_fin_iff (k := 6) (by decide)).mpr
      (by rw [basicLowerBound_six_eq])
    refine ⟨C, hC, not_hasRainbowCopy_pathGraph_five_of_card_le_four (by simp), ?_⟩
    rw [hasMonochromaticFamilyCopy_vertexConnectedFamily_iff]
    rintro ⟨i, H, hH⟩
    have : Fintype H.verts := Fintype.ofFinite H.verts
    have hcard : Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet = Fintype.card (Fin 6) := by
      rw [← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_fin, Fintype.card_fin]; decide
    have hinj : Function.Injective C :=
      ((Fintype.bijective_iff_surjective_and_card C).mpr
        ⟨isExactEdgeLabeling_iff.mp hC, hcard⟩).1
    have hsub : Subsingleton (C.labelGraph i).edgeSet := ⟨fun e₁ e₂ ↦ Subtype.ext (by
      rcases e₁ with ⟨ed₁, hed₁⟩; rcases e₂ with ⟨ed₂, hed₂⟩
      induction ed₁ using Sym2.inductionOn with | hf x₁ y₁ =>
      induction ed₂ using Sym2.inductionOn with | hf x₂ y₂ =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hed₁ hed₂
      exact congrArg (fun e : (⊤ : SimpleGraph (Fin 4)).edgeSet ↦ e.1)
        (hinj (hed₁.2.trans hed₂.2.symm)))⟩
    have hle1 : (C.labelGraph i).edgeFinset.card ≤ 1 := by
      rw [SimpleGraph.edgeFinset_card, Fintype.card_le_one_iff_subsingleton]
      exact hsub
    have hleH : H.coe.edgeFinset.card ≤ (C.labelGraph i).edgeFinset.card := by
      rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
      obtain ⟨f⟩ := H.coe_isContained
      exact Fintype.card_le_of_injective _ f.mapEdgeSet.injective
    have h3 : 3 ≤ H.coe.edgeFinset.card := three_le_card_edgeFinset_of_isVertexConnected_two hℓ hH
    omega

private lemma forall_exact_hasRainbowCopy_pathGraph_five_of_seven_le {k : ℕ} (hk : 7 ≤ k)
    (C : SimpleGraph.TopEdgeLabeling (Fin (basicLowerBound k)) (Fin k))
    (hC : IsExactEdgeLabeling C) : HasRainbowCopy (SimpleGraph.pathGraph 5) C := by
  by_contra hno
  have h5 : 5 ≤ basicLowerBound k := five_le_basicLowerBound_of_seven_le hk
  have hlt_k : basicLowerBound k < k := by
    have hle := basicLowerBound_le_sub_one_of_five_le (by omega : 5 ≤ k)
    omega
  have hlt_two := basicLowerBound_lt_two_mul_sub_one (by omega : 4 ≤ k)
  rcases rainbow_pathGraph_five_exact_five_le (by omega) (by simpa using h5) C hC hno with
    ⟨_, _, hpart⟩ | hnm
  · have hle := two_mul_sub_one_le_of_isDominantColorPartition hC hpart
    rw [Fintype.card_fin] at hle
    omega
  · have hle := le_of_isNearlyMonochromatic_of_isExactEdgeLabeling hC hnm
    omega

/-- For `7 ≤ k`, `gr_k(P_5 : ℱ^ℓ) = basicLowerBound k`. -/
theorem gallaiRamseyConnectivity_seven_le_pathGraph_five_eq {k ℓ : ℕ} (hk : 7 ≤ k) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ = basicLowerBound k := by
  rw [gallaiRamseyConnectivity_def]
  refine le_antisymm ?_ (basicLowerBound_le_gallaiRamseyNumber (SimpleGraph.pathGraph 5)
    (by omega) (exists_vertexConnectedFamily ℓ))
  exact gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5)
    (le_trans (by decide : 1 ≤ 2) (two_le_basicLowerBound (by omega)))
    ((exists_isExactEdgeLabeling_fin_iff (by omega)).mpr le_rfl)
    fun C hC ↦ Or.inl (forall_exact_hasRainbowCopy_pathGraph_five_of_seven_le hk C hC)

end SharedHelpersAndGeneralK

/-! ### 2. Theorem 2.5 (`\label{Tm:k=l}`, `ℓ ≥ 5`) -/

section Theorem25

private lemma hasMonochromaticFamilyCopy_of_isDominantColor_of_lt {k ℓ n : ℕ} (hℓ : 3 ≤ ℓ)
    (hn : (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) - 1 < (n : ℝ))
    {C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)} {d : Fin k} (hdom : IsDominantColor C d) :
    HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  let f : Fin k → Fin 2 := fun c ↦ if c = d then 0 else 1
  have hdisj : ∀ ⦃c₁ c₂ : Fin k⦄, f c₁ = f c₂ → c₁ ≠ c₂ →
      Disjoint (colorIncidentVerts C c₁) (colorIncidentVerts C c₂) := by
    intro c₁ c₂ hfeq hcne
    have hc1 : c₁ ≠ d := fun h ↦ by
      have hc2 : c₂ ≠ d := fun h2 ↦ hcne (h.trans h2.symm)
      dsimp only [f] at hfeq; simp [h, hc2] at hfeq
    have hc2 : c₂ ≠ d := fun h2 ↦ by
      dsimp only [f] at hfeq; simp [hc1, h2] at hfeq
    exact (isDominantColor_def C d ▸ hdom) hc1 hc2 hcne
  obtain ⟨c', m, H, hH, hsub⟩ :=
    matula_two_color_ramsey_upper_isContained_of_lt hℓ hn (C.compRight f)
  exact hasMonochromaticFamilyCopy_vertexConnectedFamily_of_merge_disjoint_parts
    (by omega) hdisj
    (hasMonochromaticFamilyCopy_iff.mpr ⟨c', m, H, vertexConnectedFamily_iff.mpr hH, hsub⟩)

private lemma add_four_le_of_matula_lt {ℓ n : ℕ} (hℓ : 5 ≤ ℓ)
    (hn : (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) - 1 < (n : ℝ)) : ℓ + 4 ≤ n := by
  have hs := sqrt_eleven_thirds_gt_nineteen_tenths
  have h1 : (4 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ ℓ - 1)
  have hℓ_eq : (ℓ : ℝ) = ((ℓ - 1 : ℕ) : ℝ) + 1 := by
    have : ℓ = (ℓ - 1) + 1 := by omega
    exact_mod_cast this
  have hgt : ((ℓ + 3 : ℕ) : ℝ) < (n : ℝ) := by push_cast; nlinarith
  have hlt : ℓ + 3 < n := by exact_mod_cast hgt
  omega

private lemma forall_rainbow_pathGraph_five_or_vertexConnected_of_case1_lt {k ℓ n : ℕ}
    (hℓ : 5 ≤ ℓ) (hk4 : 4 ≤ k)
    (hn : (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) - 1 < (n : ℝ))
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) (hC : IsExactEdgeLabeling C) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
      HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  by_cases hrain : HasRainbowCopy (SimpleGraph.pathGraph 5) C
  · exact Or.inl hrain
  · right
    have hn4 : ℓ + 4 ≤ n := add_four_le_of_matula_lt hℓ hn
    by_cases hk_eq : k = 4
    · subst hk_eq
      rcases rainbow_pathGraph_five_exact_four_of_six_le (by simp; omega) C hC hrain with
        ⟨d, hdom, _⟩ | hnm | hD | hE
      · exact hasMonochromaticFamilyCopy_of_isDominantColor_of_lt (by omega) hn hdom
      · exact hasMonochromaticFamilyCopy_of_isNearlyMonochromatic (by simp; omega) hnm
      · exact hasMonochromaticFamilyCopy_of_isP5TypeD (by simp; omega) hD
      · exact hasMonochromaticFamilyCopy_of_isP5TypeE (by simp; omega) hE
    · rcases rainbow_pathGraph_five_exact_five_le (by omega) (by simp; omega) C hC hrain with
        ⟨d, hdom, _⟩ | hnm
      · exact hasMonochromaticFamilyCopy_of_isDominantColor_of_lt (by omega) hn hdom
      · exact hasMonochromaticFamilyCopy_of_isNearlyMonochromatic (by simp; omega) hnm

/-- Theorem 2.5, Case 1 monotone upper dichotomy (`5 ≤ ℓ`, `4 ≤ k`):
every exact `k`-coloring of `K_n` with `n ≥ (3 + √(11 / 3)) * (ℓ - 1)` contains a rainbow `P_5`
or a monochromatic `ℓ`-vertex-connected subgraph. -/
theorem forall_rainbow_pathGraph_five_or_vertexConnected_of_case1 {k ℓ n : ℕ}
    (hℓ : 5 ≤ ℓ) (hk4 : 4 ≤ k)
    (hn : (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) (hC : IsExactEdgeLabeling C) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
      HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C :=
  forall_rainbow_pathGraph_five_or_vertexConnected_of_case1_lt hℓ hk4 (by linarith) C hC

/-- Theorem 2.5, Case 1 upper bound (`5 ≤ ℓ`, `4 ≤ k ≤ ⌈ℓ / 2⌉ + 1`):
`gr_k(P_5 : ℱ^ℓ) ≤ (3 + √(11 / 3)) * (ℓ - 1)`. -/
theorem gallaiRamseyConnectivity_pathGraph_five_case1_le {k ℓ : ℕ} (hℓ : 5 ≤ ℓ) (hk4 : 4 ≤ k)
    (hk_ub : k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1) :
    (gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ : ℝ) ≤
      (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) := by
  let B : ℝ := (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ)
  let N : ℕ := Nat.floor B
  have hBpos : 0 ≤ B := by positivity
  have hN_le : (N : ℝ) ≤ B := Nat.floor_le hBpos
  have hB_lt : B < (N : ℝ) + 1 := Nat.lt_floor_add_one B
  have hN_gt : B - 1 < (N : ℝ) := by linarith
  have hN_ge : ℓ + 4 ≤ N := add_four_le_of_matula_lt hℓ hN_gt
  have h2k := two_mul_sub_two_le_sub_one_of_le_ceil_half_add_one (by omega) hk_ub
  have hbk_le : basicLowerBound k ≤ N := by
    by_cases hk4' : k = 4
    · subst hk4'; rw [basicLowerBound_four_eq]; omega
    · have := basicLowerBound_le_sub_one_of_five_le (by omega : 5 ≤ k)
      omega
  have hmem_le : gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ ≤ N := by
    rw [gallaiRamseyConnectivity_def]
    exact gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5) (by omega)
      ((exists_isExactEdgeLabeling_fin_iff (by omega)).mpr hbk_le)
      (forall_rainbow_pathGraph_five_or_vertexConnected_of_case1_lt hℓ hk4 hN_gt)
  exact le_trans (by exact_mod_cast hmem_le) hN_le

/-- Theorem 2.5, Case 1 `K_{2ℓ-1}` avoidance construction (`5 ≤ ℓ`,
`4 ≤ k ≤ ⌈ℓ / 2⌉ + 1`). -/
theorem exists_exact_pathGraph_five_avoiding_vertexConnected_two_mul_sub_one {k ℓ : ℕ}
    (hℓ : 5 ≤ ℓ) (hk4 : 4 ≤ k) (hk_ub : k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1) :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin (2 * ℓ - 1)) (Fin k),
      IsExactEdgeLabeling C ∧
      ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C ∧
      ¬ HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  have h2k := two_mul_sub_two_le_sub_one_of_le_ceil_half_add_one (by omega) hk_ub
  obtain ⟨C, hCex, hdom, hno⟩ := exists_dominantColor_avoiding_vertexConnectedFamily hk4 h2k
  exact ⟨C, hCex, not_hasRainbowCopy_pathGraph_five_of_isDominantColor hdom, hno⟩

/-- Monotone-threshold repair of Theorem 2.5 Case 1 lower bound (`5 ≤ ℓ`, `4 ≤ k ≤ ⌈ℓ / 2⌉ + 1`):
any threshold `n₀` forcing rainbow `P_5` or monochromatic `ℱ^ℓ` for all `n ≥ n₀` satisfies
`2 * ℓ ≤ n₀`. -/
theorem two_mul_le_of_forall_ge_rainbow_pathGraph_five_or_vertexConnected {k ℓ n₀ : ℕ}
    (hℓ : 5 ≤ ℓ) (hk4 : 4 ≤ k) (hk_ub : k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1)
    (hall : ∀ n : ℕ, n₀ ≤ n → ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
      IsExactEdgeLabeling C →
        HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
          HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C) :
    2 * ℓ ≤ n₀ := by
  by_contra! hlt
  obtain ⟨C, hCex, hCr, hCm⟩ :=
    exists_exact_pathGraph_five_avoiding_vertexConnected_two_mul_sub_one hℓ hk4 hk_ub
  exact (hall (2 * ℓ - 1) (by omega) C hCex).elim hCr hCm

/-- Valid `k ≤ 5` Case 1 lower bound for Theorem 2.5 (`5 ≤ ℓ`, `4 ≤ k ≤ 5`,
`k ≤ ⌈ℓ / 2⌉ + 1`): `2 * ℓ ≤ gr_k(P_5 : ℱ^ℓ)`. -/
theorem le_gallaiRamseyConnectivity_pathGraph_five_case1_of_le_five {k ℓ : ℕ} (hℓ : 5 ≤ ℓ)
    (hk4 : 4 ≤ k) (hk5 : k ≤ 5) (hk_ub : k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1) :
    2 * ℓ ≤ gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ := by
  rw [gallaiRamseyConnectivity_def,
    le_gallaiRamseyNumber_iff (SimpleGraph.pathGraph 5) (by omega)
      (exists_vertexConnectedFamily ℓ)]
  intro n _ hnb hlt
  have h2k := two_mul_sub_two_le_sub_one_of_le_ceil_half_add_one (by omega) hk_ub
  have hn4 : 4 ≤ n := by
    rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl
    · rwa [basicLowerBound_four_eq] at hnb
    · rwa [basicLowerBound_five_eq] at hnb
  by_cases h4 : n = 4
  · subst h4
    obtain ⟨C, hC⟩ := (exists_isExactEdgeLabeling_fin_iff (by omega)).mpr hnb
    exact ⟨C, hC, not_hasRainbowCopy_pathGraph_five_of_card_le_four (by simp),
      not_hasMonochromaticFamilyCopy_vertexConnectedFamily_four (by omega) C⟩
  · by_cases hmid : n < 2 * (k - 1)
    · have hk_le_n : k ≤ n := by omega
      have hn_le_ℓ : n ≤ ℓ := by
        rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl <;> omega
      let C := starCliqueColoring k n (by omega) hk_le_n
      refine ⟨C, starCliqueColoring_isExactEdgeLabeling (by omega) hk_le_n,
        not_hasRainbowCopy_pathGraph_five_of_isNearlyMonochromatic
          (starCliqueColoring_isNearlyMonochromatic (by omega) hk_le_n),
        starCliqueColoring_not_hasMonochromaticFamilyCopy_of_le_succ (by omega) hk_le_n
          (by omega) (by omega)⟩
    · have hlo : 2 * (k - 1) ≤ n := by omega
      obtain ⟨C, hCex, hdom, hno⟩ := exists_dominantColor_avoiding_vertexConnectedFamily_of_le
        hk4 h2k hlo (by omega)
      exact ⟨C, hCex, not_hasRainbowCopy_pathGraph_five_of_isDominantColor hdom, hno⟩

/-- Non-vacuity witness for the `6 ≤ k` counterexample regime of Theorem 2.5 Case 1
(`k = 6, ℓ = 9`). -/
theorem exists_thm25_case1_ge_six_witness :
    ∃ k ℓ : ℕ, 5 ≤ ℓ ∧ 6 ≤ k ∧ k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1 := by
  refine ⟨6, 9, by decide, by decide, ?_⟩
  have hge5 : 5 ≤ Nat.ceil (((9 : ℕ) : ℝ) / 2) := Nat.lt_ceil.mpr (by norm_num)
  omega

/-- For every `k ≥ 6` in Theorem 2.5 Case 1 (`5 ≤ ℓ`, `k ≤ ⌈ℓ / 2⌉ + 1`),
`gr_k(P_5 : ℱ^ℓ) < 2 * ℓ`, refuting the literal Case 1 lower bound. -/
theorem gallaiRamseyConnectivity_pathGraph_five_lt_two_mul_of_six_le {k ℓ : ℕ} (hℓ : 5 ≤ ℓ)
    (hk6 : 6 ≤ k) (hk_ub : k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ < 2 * ℓ := by
  by_cases hk_eq : k = 6
  · subst hk_eq
    rw [gallaiRamseyConnectivity_six_pathGraph_five_eq (by omega)]
    omega
  · rw [gallaiRamseyConnectivity_seven_le_pathGraph_five_eq (by omega)]
    have hlt := basicLowerBound_lt_two_mul_sub_one (by omega : 4 ≤ k)
    have h2k := two_mul_sub_two_le_sub_one_of_le_ceil_half_add_one (by omega) hk_ub
    omega

/-- Disproof of the literal Case 1 lower bound of Theorem 2.5 (`\label{Tm:k=l}`, lines 263, 275)
under standard Lean axioms. -/
theorem not_thm25_case1_lower_literal :
    ¬ (∀ k ℓ : ℕ, 5 ≤ ℓ → 4 ≤ k → k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1 →
      2 * ℓ ≤ gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ) := by
  intro hall
  obtain ⟨k, ℓ, hℓ, hk6, hk_ub⟩ := exists_thm25_case1_ge_six_witness
  exact (gallaiRamseyConnectivity_pathGraph_five_lt_two_mul_of_six_le hℓ hk6 hk_ub).not_ge
    (hall k ℓ hℓ (by omega) hk_ub)

/-- Theorem 2.5, Case 2 `K_{ℓ+1}` avoidance construction (`5 ≤ ℓ`,
`⌈ℓ / 2⌉ + 2 ≤ k ≤ ℓ + 1`). -/
theorem exists_exact_pathGraph_five_avoiding_vertexConnected_succ {k ℓ : ℕ} (hℓ : 5 ≤ ℓ)
    (hk_lb : Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ k) (hk_ub : k ≤ ℓ + 1) :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin (ℓ + 1)) (Fin k),
      IsExactEdgeLabeling C ∧
      ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C ∧
      ¬ HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  have hceil : 3 ≤ Nat.ceil ((ℓ : ℝ) / 2) := Nat.lt_ceil.mpr (by
    have : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith)
  have hk3 : 3 ≤ k := by omega
  refine ⟨starCliqueColoring k (ℓ + 1) hk3 hk_ub,
    starCliqueColoring_isExactEdgeLabeling hk3 hk_ub,
    not_hasRainbowCopy_pathGraph_five_of_isNearlyMonochromatic
      (starCliqueColoring_isNearlyMonochromatic hk3 hk_ub),
    starCliqueColoring_not_hasMonochromaticFamilyCopy_of_le_succ hk3 hk_ub (by omega) le_rfl⟩

/-- Theorem 2.5, Case 2 monotone upper dichotomy (`5 ≤ ℓ`,
`⌈ℓ / 2⌉ + 2 ≤ k`, `ℓ + 2 ≤ n`). -/
theorem forall_rainbow_pathGraph_five_or_vertexConnected_of_case2 {k ℓ n : ℕ} (hℓ : 5 ≤ ℓ)
    (hk_lb : Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ k) (hn : ℓ + 2 ≤ n)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) (hC : IsExactEdgeLabeling C) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
      HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  by_cases hrain : HasRainbowCopy (SimpleGraph.pathGraph 5) C
  · exact Or.inl hrain
  · right
    have hℓ2k := le_two_mul_sub_two_of_ceil_half_add_two_le hk_lb
    have hk5 : 5 ≤ k := by omega
    rcases rainbow_pathGraph_five_exact_five_le hk5 (by simp; omega) C hC hrain with
      ⟨_, _, hpart⟩ | hnm
    · exact hasMonochromaticFamilyCopy_of_isDominantColorPartition (by omega) hℓ2k hC hpart
    · exact hasMonochromaticFamilyCopy_of_isNearlyMonochromatic (by simp; omega) hnm

/-- Theorem 2.5, Case 2 upper bound (`5 ≤ ℓ`, `⌈ℓ / 2⌉ + 2 ≤ k ≤ ℓ + 1`):
`gr_k(P_5 : ℱ^ℓ) ≤ ℓ + 2`. -/
theorem gallaiRamseyConnectivity_pathGraph_five_case2_le {k ℓ : ℕ} (hℓ : 5 ≤ ℓ)
    (hk_lb : Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ k) (hk_ub : k ≤ ℓ + 1) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ ≤ ℓ + 2 := by
  rw [gallaiRamseyConnectivity_def]
  have hℓ2k := le_two_mul_sub_two_of_ceil_half_add_two_le hk_lb
  have hk5 : 5 ≤ k := by omega
  have hbk := (basicLowerBound_le_sub_one_of_five_le hk5).trans (by omega : k - 1 ≤ ℓ + 2)
  exact gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5) (by omega)
    ((exists_isExactEdgeLabeling_fin_iff (by omega)).mpr hbk)
    (forall_rainbow_pathGraph_five_or_vertexConnected_of_case2 hℓ hk_lb le_rfl)

/-- Monotone-threshold repair of Theorem 2.5 Case 2 lower bound (`5 ≤ ℓ`,
`⌈ℓ / 2⌉ + 2 ≤ k ≤ ℓ + 1`): any threshold `n₀` forcing rainbow `P_5` or monochromatic `ℱ^ℓ`
for all `n ≥ n₀` satisfies `ℓ + 2 ≤ n₀`. -/
theorem add_two_le_of_forall_ge_rainbow_pathGraph_five_or_vertexConnected {k ℓ n₀ : ℕ}
    (hℓ : 5 ≤ ℓ) (hk_lb : Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ k) (hk_ub : k ≤ ℓ + 1)
    (hall : ∀ n : ℕ, n₀ ≤ n → ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
      IsExactEdgeLabeling C →
        HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
          HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C) :
    ℓ + 2 ≤ n₀ := by
  by_contra! hlt
  obtain ⟨C, hCex, hCr, hCm⟩ :=
    exists_exact_pathGraph_five_avoiding_vertexConnected_succ hℓ hk_lb hk_ub
  exact (hall (ℓ + 1) (by omega) C hCex).elim hCr hCm

/-- Exact Case 2 value of Theorem 2.5 at `k = 5` (`5 ≤ ℓ ≤ 6`):
`gr_5(P_5 : ℱ^ℓ) = ℓ + 2`. -/
theorem gallaiRamseyConnectivity_five_pathGraph_five_case2_eq {ℓ : ℕ} (hℓ5 : 5 ≤ ℓ)
    (hℓ6 : ℓ ≤ 6) :
    gallaiRamseyConnectivity 5 (SimpleGraph.pathGraph 5) ℓ = ℓ + 2 := by
  have hceil : Nat.ceil ((ℓ : ℝ) / 2) ≤ 3 := Nat.ceil_le.mpr (by
    have : (ℓ : ℝ) ≤ 6 := by exact_mod_cast hℓ6
    linarith)
  have hk_lb : Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ 5 := by omega
  apply le_antisymm (gallaiRamseyConnectivity_pathGraph_five_case2_le hℓ5 hk_lb (by omega))
  rw [gallaiRamseyConnectivity_def,
    le_gallaiRamseyNumber_iff (SimpleGraph.pathGraph 5) (by decide)
      (exists_vertexConnectedFamily ℓ)]
  intro n _ hnb hlt
  rw [basicLowerBound_five_eq] at hnb
  by_cases h4 : n = 4
  · subst h4
    obtain ⟨C, hC⟩ := (exists_isExactEdgeLabeling_fin_iff (k := 5) (by decide)).mpr
      (by rw [basicLowerBound_five_eq])
    exact ⟨C, hC, not_hasRainbowCopy_pathGraph_five_of_card_le_four (by simp),
      not_hasMonochromaticFamilyCopy_vertexConnectedFamily_four (by omega) C⟩
  · have h5n : 5 ≤ n := by omega
    let C := starCliqueColoring 5 n (by decide) h5n
    refine ⟨C, starCliqueColoring_isExactEdgeLabeling (by decide) h5n,
      not_hasRainbowCopy_pathGraph_five_of_isNearlyMonochromatic
        (starCliqueColoring_isNearlyMonochromatic (by decide) h5n),
      starCliqueColoring_not_hasMonochromaticFamilyCopy_of_le_succ (by decide) h5n
        (by omega) (by omega)⟩

/-- Non-vacuity witness for the `6 ≤ k` counterexample regime of Theorem 2.5 Case 2
(`k = 6, ℓ = 5`). -/
theorem exists_thm25_case2_ge_six_witness :
    ∃ k ℓ : ℕ, 5 ≤ ℓ ∧ 6 ≤ k ∧ Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ k ∧ k ≤ ℓ + 1 := by
  refine ⟨6, 5, by decide, by decide, ?_, by decide⟩
  have hceil : Nat.ceil (((5 : ℕ) : ℝ) / 2) ≤ 3 := Nat.ceil_le.mpr (by norm_num)
  omega

/-- For every `k ≥ 6` in Theorem 2.5 Case 2 (`5 ≤ ℓ`, `⌈ℓ / 2⌉ + 2 ≤ k ≤ ℓ + 1`),
`gr_k(P_5 : ℱ^ℓ) < ℓ + 2`, refuting the literal Case 2 equality. -/
theorem gallaiRamseyConnectivity_pathGraph_five_lt_add_two_of_six_le {k ℓ : ℕ} (hℓ : 5 ≤ ℓ)
    (hk6 : 6 ≤ k) (hk_ub : k ≤ ℓ + 1) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ < ℓ + 2 := by
  by_cases hk_eq : k = 6
  · subst hk_eq
    rw [gallaiRamseyConnectivity_six_pathGraph_five_eq (by omega)]
    omega
  · rw [gallaiRamseyConnectivity_seven_le_pathGraph_five_eq (by omega)]
    have hbk := basicLowerBound_le_sub_one_of_five_le (by omega : 5 ≤ k)
    omega

/-- Disproof of the literal Case 2 equality of Theorem 2.5 (`\label{Tm:k=l}`, lines 266, 281)
under standard Lean axioms. -/
theorem not_thm25_case2_literal :
    ¬ (∀ k ℓ : ℕ, 5 ≤ ℓ → Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ k → k ≤ ℓ + 1 →
      gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ = ℓ + 2) := by
  intro hall
  obtain ⟨k, ℓ, hℓ, hk6, hk_lb, hk_ub⟩ := exists_thm25_case2_ge_six_witness
  exact (gallaiRamseyConnectivity_pathGraph_five_lt_add_two_of_six_le hℓ hk6 hk_ub).ne
    (hall k ℓ hℓ hk_lb hk_ub)

/-- Theorem 2.5, Case 3 monotone dichotomy (`5 ≤ ℓ`, `ℓ + 2 ≤ k`): every exact
`k`-coloring of `K_n` contains a rainbow `P_5` or a monochromatic `ℓ`-vertex-connected subgraph. -/
theorem forall_rainbow_pathGraph_five_or_vertexConnected_of_case3 {k ℓ n : ℕ} (hℓ : 5 ≤ ℓ)
    (hk_lb : ℓ + 2 ≤ k) (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k))
    (hC : IsExactEdgeLabeling C) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
      HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  by_cases hrain : HasRainbowCopy (SimpleGraph.pathGraph 5) C
  · exact Or.inl hrain
  · right
    have hk7 : 7 ≤ k := by omega
    have hnb : basicLowerBound k ≤ n := (exists_isExactEdgeLabeling_fin_iff (by omega)).mp ⟨C, hC⟩
    have h5 : 5 ≤ n := (five_le_basicLowerBound_of_seven_le hk7).trans hnb
    rcases rainbow_pathGraph_five_exact_five_le (by omega) (by simp; omega) C hC hrain with
      ⟨_, _, hpart⟩ | hnm
    · exact hasMonochromaticFamilyCopy_of_isDominantColorPartition (by omega) (by omega) hC hpart
    · have hkn := le_of_isNearlyMonochromatic_of_isExactEdgeLabeling hC hnm
      exact hasMonochromaticFamilyCopy_of_isNearlyMonochromatic (by simp; omega) hnm

/-- Theorem 2.5, Case 3 exact value (`5 ≤ ℓ`, `ℓ + 2 ≤ k`):
`gr_k(P_5 : ℱ^ℓ) = basicLowerBound k`. -/
theorem gallaiRamseyConnectivity_pathGraph_five_case3_eq {k ℓ : ℕ} (hℓ : 5 ≤ ℓ)
    (hk_lb : ℓ + 2 ≤ k) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ = basicLowerBound k :=
  gallaiRamseyConnectivity_seven_le_pathGraph_five_eq (by omega)

/-- Bundled Theorem 2.5 (`\label{Tm:k=l}`, `ℓ ≥ 5`): combines the `k = 3` bounds, Case 1 upper
bound, monotone-threshold repair, and `k ≤ 5` lower bound, Case 2 upper bound, monotone-threshold
repair, and `k = 5` exactness, and Case 3 exact value. -/
theorem gallaiRamseyConnectivity_pathGraph_five_general_bounds {k ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    (k = 3 →
      6 * ℓ - 5 ≤ gallaiRamseyConnectivity 3 (SimpleGraph.pathGraph 5) ℓ ∧
        gallaiRamseyConnectivity 3 (SimpleGraph.pathGraph 5) ℓ ≤ 10 * ℓ - 10) ∧
    (4 ≤ k → k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1 →
      (gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ : ℝ) ≤
        (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) ∧
      (∀ n₀ : ℕ,
        (∀ n : ℕ, n₀ ≤ n → ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
          IsExactEdgeLabeling C →
            HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
              HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C) →
        2 * ℓ ≤ n₀) ∧
      (∀ n : ℕ,
        (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) ≤ (n : ℝ) →
        ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
          IsExactEdgeLabeling C →
            HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
              HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C) ∧
      (k ≤ 5 → 2 * ℓ ≤ gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ)) ∧
    (Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ k → k ≤ ℓ + 1 →
      gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ ≤ ℓ + 2 ∧
      (∀ n₀ : ℕ,
        (∀ n : ℕ, n₀ ≤ n → ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
          IsExactEdgeLabeling C →
            HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
              HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C) →
        ℓ + 2 ≤ n₀) ∧
      (∀ n : ℕ, ℓ + 2 ≤ n →
        ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
          IsExactEdgeLabeling C →
            HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
              HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C) ∧
      (k = 5 → gallaiRamseyConnectivity 5 (SimpleGraph.pathGraph 5) ℓ = ℓ + 2)) ∧
    (ℓ + 2 ≤ k →
      gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ = basicLowerBound k ∧
      (∀ n : ℕ, basicLowerBound k ≤ n →
        ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
          IsExactEdgeLabeling C →
            HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
              HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C)) := by
  refine ⟨fun _ ↦ gallaiRamseyConnectivity_three_pathGraph_five_bounds hℓ,
    fun hk4 hk_ub ↦ ?_, fun hk_lb hk_ub ↦ ?_, fun hk_lb ↦ ?_⟩
  · exact ⟨gallaiRamseyConnectivity_pathGraph_five_case1_le hℓ hk4 hk_ub,
      fun _ hall ↦ two_mul_le_of_forall_ge_rainbow_pathGraph_five_or_vertexConnected
        hℓ hk4 hk_ub hall,
      fun _ hn C hC ↦ forall_rainbow_pathGraph_five_or_vertexConnected_of_case1 hℓ hk4 hn C hC,
      fun hk5 ↦ le_gallaiRamseyConnectivity_pathGraph_five_case1_of_le_five hℓ hk4 hk5 hk_ub⟩
  · refine ⟨gallaiRamseyConnectivity_pathGraph_five_case2_le hℓ hk_lb hk_ub,
      fun _ hall ↦ add_two_le_of_forall_ge_rainbow_pathGraph_five_or_vertexConnected
        hℓ hk_lb hk_ub hall,
      fun _ hn C hC ↦ forall_rainbow_pathGraph_five_or_vertexConnected_of_case2 hℓ hk_lb hn C hC,
      fun hk5 ↦ ?_⟩
    subst hk5
    have hreal : (ℓ : ℝ) / 2 ≤ ((3 : ℕ) : ℝ) := Nat.ceil_le.mp (by omega)
    exact gallaiRamseyConnectivity_five_pathGraph_five_case2_eq hℓ
      (by exact_mod_cast (by push_cast at hreal; linarith : (ℓ : ℝ) ≤ 6))
  · exact ⟨gallaiRamseyConnectivity_pathGraph_five_case3_eq hℓ hk_lb,
      fun _ _ C hC ↦ forall_rainbow_pathGraph_five_or_vertexConnected_of_case3 hℓ hk_lb C hC⟩

end Theorem25

/-! ### 3. Theorem 2.6 (Fixed-Order $\ell$-Connected Subgraphs, Lines 293–302) -/

section Theorem26

private lemma forall_rainbow_pathGraph_five_or_vertexConnectedOrder_succ {k ℓ n m : ℕ}
    (hk5 : 5 ≤ k) (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ 2 * k - 4) (hℓn : ℓ + 3 ≤ n) (hnm : n + 1 ≤ m)
    (C : SimpleGraph.TopEdgeLabeling (Fin m) (Fin k)) (hC : IsExactEdgeLabeling C) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
      HasMonochromaticFamilyCopy (vertexConnectedOrderFamily ℓ n) C := by
  by_cases hrain : HasRainbowCopy (SimpleGraph.pathGraph 5) C
  · exact Or.inl hrain
  · right
    rcases rainbow_pathGraph_five_exact_five_le hk5 (by simp; omega) C hC hrain with
      ⟨_, _, hpart⟩ | hnm_col
    · exact hasMonochromaticFamilyCopy_vertexConnectedOrderFamily_of_isDominantColorPartition
        (by omega) hℓn (by omega) hC hpart
    · exact hasMonochromaticFamilyCopy_vertexConnectedOrderFamily_of_isNearlyMonochromatic
        (by omega) (by simp; omega) hnm_col

/-- Theorem 2.6 (lines 293–302), valid monotone upper dichotomy (`n ≥ ℓ + 3`,
`2 ≤ ℓ ≤ 2k - 4`, `k ≥ 5`): every exact `k`-coloring of `K_m` (`m ≥ n + ℓ - 1`) contains a
rainbow `P_5` or a monochromatic `ℓ`-vertex-connected subgraph of order `n`. -/
theorem forall_rainbow_pathGraph_five_or_vertexConnectedOrder_ge {k ℓ n m : ℕ} (hk5 : 5 ≤ k)
    (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ 2 * k - 4) (hℓn : ℓ + 3 ≤ n) (hm : n + ℓ - 1 ≤ m)
    (C : SimpleGraph.TopEdgeLabeling (Fin m) (Fin k)) (hC : IsExactEdgeLabeling C) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
      HasMonochromaticFamilyCopy (vertexConnectedOrderFamily ℓ n) C :=
  forall_rainbow_pathGraph_five_or_vertexConnectedOrder_succ hk5 hℓ hℓk hℓn (by omega) C hC

/-- Theorem 2.6 (lines 293–302), valid upper bound:
`gr_k(P_5 : ℱ_n^ℓ) ≤ n + ℓ - 1` whenever `5 ≤ k ≤ n`, `2 ≤ ℓ ≤ 2k - 4`, `ℓ + 3 ≤ n`. -/
theorem gallaiRamseyConnectivityOrder_pathGraph_five_le {k ℓ n : ℕ} (hk5 : 5 ≤ k) (hkn : k ≤ n)
    (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ 2 * k - 4) (hℓn : ℓ + 3 ≤ n) :
    gallaiRamseyConnectivityOrder k (SimpleGraph.pathGraph 5) ℓ n ≤ n + ℓ - 1 := by
  rw [gallaiRamseyConnectivityOrder_def]
  have hbk : basicLowerBound k ≤ n + ℓ - 1 :=
    (basicLowerBound_le_sub_one_of_five_le hk5).trans (by omega)
  exact gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5) (by omega)
    ((exists_isExactEdgeLabeling_fin_iff (by omega)).mpr hbk)
    (forall_rainbow_pathGraph_five_or_vertexConnectedOrder_ge hk5 hℓ hℓk hℓn le_rfl)

/-- Stronger monotone upper dichotomy when `ℓ ≥ 3`: `m ≥ n + 1` already suffices for rainbow `P_5`
or monochromatic `ℱ_n^ℓ`. -/
theorem forall_rainbow_pathGraph_five_or_vertexConnectedOrder_succ_le_of_three_le {k ℓ n m : ℕ}
    (hk5 : 5 ≤ k) (hℓ3 : 3 ≤ ℓ) (hℓk : ℓ ≤ 2 * k - 4) (hℓn : ℓ + 3 ≤ n)
    (hm : n + 1 ≤ m) (C : SimpleGraph.TopEdgeLabeling (Fin m) (Fin k))
    (hC : IsExactEdgeLabeling C) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
      HasMonochromaticFamilyCopy (vertexConnectedOrderFamily ℓ n) C :=
  forall_rainbow_pathGraph_five_or_vertexConnectedOrder_succ hk5 (by omega) hℓk hℓn hm C hC

/-- Stronger upper bound when `ℓ ≥ 3`: `gr_k(P_5 : ℱ_n^ℓ) ≤ n + 1`. -/
theorem gallaiRamseyConnectivityOrder_pathGraph_five_le_succ_of_three_le {k ℓ n : ℕ}
    (hk5 : 5 ≤ k) (hkn : k ≤ n) (hℓ3 : 3 ≤ ℓ) (hℓk : ℓ ≤ 2 * k - 4) (hℓn : ℓ + 3 ≤ n) :
    gallaiRamseyConnectivityOrder k (SimpleGraph.pathGraph 5) ℓ n ≤ n + 1 := by
  rw [gallaiRamseyConnectivityOrder_def]
  have hbk : basicLowerBound k ≤ n + 1 :=
    (basicLowerBound_le_sub_one_of_five_le hk5).trans (by omega)
  exact gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5) (by omega)
    ((exists_isExactEdgeLabeling_fin_iff (by omega)).mpr hbk)
    (forall_rainbow_pathGraph_five_or_vertexConnectedOrder_succ_le_of_three_le
      hk5 hℓ3 hℓk hℓn le_rfl)

/-- Exactness of Theorem 2.6 at `k = 5, ℓ = 2` (`n ≥ 5`):
`gr_5(P_5 : ℱ_n^2) = n + 1`. -/
theorem gallaiRamseyConnectivityOrder_five_pathGraph_five_two {n : ℕ} (hn : 5 ≤ n) :
    gallaiRamseyConnectivityOrder 5 (SimpleGraph.pathGraph 5) 2 n = n + 1 := by
  apply le_antisymm
  · exact (gallaiRamseyConnectivityOrder_pathGraph_five_le (by decide) hn (by decide)
      (by decide) hn).trans (by omega)
  · have hfam : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), vertexConnectedOrderFamily 2 n H :=
      ⟨n, ⊤, vertexConnectedOrderFamily_iff.mpr
        ⟨rfl, by rw [isVertexConnected_top_nat_iff, Fintype.card_fin]; omega⟩⟩
    rw [gallaiRamseyConnectivityOrder_def,
      le_gallaiRamseyNumber_iff (SimpleGraph.pathGraph 5) (by decide) hfam]
    intro m _ hmb hlt
    rw [basicLowerBound_five_eq] at hmb
    by_cases hm4 : m = 4
    · subst hm4
      obtain ⟨C, hC⟩ := (exists_isExactEdgeLabeling_fin_iff (k := 5) (by decide)).mpr
        (by rw [basicLowerBound_five_eq])
      refine ⟨C, hC, not_hasRainbowCopy_pathGraph_five_of_card_le_four (by simp), ?_⟩
      rw [hasMonochromaticFamilyCopy_vertexConnectedOrderFamily_iff_induce]
      rintro ⟨_, S, hScard, _⟩
      have hSle : S.card ≤ 4 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 4)
      omega
    · have h5m : 5 ≤ m := by omega
      let C := starCliqueColoring 5 m (by decide) h5m
      refine ⟨C, starCliqueColoring_isExactEdgeLabeling (by decide) h5m,
        not_hasRainbowCopy_pathGraph_five_of_isNearlyMonochromatic
          (starCliqueColoring_isNearlyMonochromatic (by decide) h5m),
        starCliqueColoring_not_vertexConnectedOrderFamily (by decide) h5m (by omega) (by decide)⟩

/-- Non-vacuity witness showing the Theorem 2.6 hypotheses are jointly inhabited
(`k = 5, ℓ = 3, n = 6`). -/
theorem exists_thm26_hypothesis_witness :
    ∃ k ℓ n : ℕ, ℓ + 3 ≤ n ∧ 2 ≤ ℓ ∧ ℓ ≤ 2 * k - 4 ∧ 5 ≤ k ∧ k ≤ n :=
  ⟨5, 3, 6, by decide, by decide, by decide, by decide, by decide⟩

/-- Concrete counterexample to Theorem 2.6 at `k = 5, ℓ = 3, n = 6`:
`gr_5(P_5 : ℱ_6^3) ≤ 7 < 6 + 3 - 1 = 8`. -/
theorem gallaiRamseyConnectivityOrder_five_three_six_le :
    gallaiRamseyConnectivityOrder 5 (SimpleGraph.pathGraph 5) 3 6 ≤ 7 :=
  gallaiRamseyConnectivityOrder_pathGraph_five_le_succ_of_three_le
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every parameter triple `(k, ℓ, n)` in Theorem 2.6 with `3 ≤ ℓ` satisfies
`gr_k(P_5 : ℱ_n^ℓ) < n + ℓ - 1`. -/
theorem gallaiRamseyConnectivityOrder_pathGraph_five_lt_of_three_le {k ℓ n : ℕ} (hk5 : 5 ≤ k)
    (hkn : k ≤ n) (hℓ3 : 3 ≤ ℓ) (hℓk : ℓ ≤ 2 * k - 4) (hℓn : ℓ + 3 ≤ n) :
    gallaiRamseyConnectivityOrder k (SimpleGraph.pathGraph 5) ℓ n < n + ℓ - 1 := by
  have hle := gallaiRamseyConnectivityOrder_pathGraph_five_le_succ_of_three_le
    hk5 hkn hℓ3 hℓk hℓn
  omega

/-- Every `6 ≤ k ≤ n` and `2 ≤ ℓ` (in particular every Theorem 2.6 triple with `6 ≤ k`) satisfies
`gr_k(P_5 : ℱ_n^ℓ) < n + ℓ - 1`. -/
theorem gallaiRamseyConnectivityOrder_pathGraph_five_lt_of_six_le {k ℓ n : ℕ} (hk6 : 6 ≤ k)
    (hkn : k ≤ n) (hℓ : 2 ≤ ℓ) :
    gallaiRamseyConnectivityOrder k (SimpleGraph.pathGraph 5) ℓ n < n + ℓ - 1 := by
  rw [gallaiRamseyConnectivityOrder_def]
  by_cases hk_eq : k = 6
  · subst hk_eq
    have hle5 : gallaiRamseyNumber 6 (SimpleGraph.pathGraph 5)
        (vertexConnectedOrderFamily ℓ n) ≤ 5 :=
      gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5) (by decide)
        ((exists_isExactEdgeLabeling_fin_iff (by decide)).mpr
          (by rw [basicLowerBound_six_eq]; decide))
        fun C hC ↦ Or.inl (hasRainbowCopy_pathGraph_five_of_isExactEdgeLabeling_six_fin_five C hC)
    omega
  · have hle_bk : gallaiRamseyNumber k (SimpleGraph.pathGraph 5)
        (vertexConnectedOrderFamily ℓ n) ≤ basicLowerBound k :=
      gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5)
        (le_trans (by decide : 1 ≤ 2) (two_le_basicLowerBound (by omega)))
        ((exists_isExactEdgeLabeling_fin_iff (by omega)).mpr le_rfl)
        fun C hC ↦ Or.inl (forall_exact_hasRainbowCopy_pathGraph_five_of_seven_le (by omega) C hC)
    have hbk := basicLowerBound_le_sub_one_of_five_le (by omega : 5 ≤ k)
    omega

/-- Disproof of the literal equality `gr_k(P_5 : ℱ_n^ℓ) = n + ℓ - 1` claimed in Theorem 2.6
(lines 293–302) under standard Lean axioms. -/
theorem not_thm26_literal :
    ¬ (∀ k ℓ n : ℕ, ℓ + 3 ≤ n → 2 ≤ ℓ → ℓ ≤ 2 * k - 4 → 5 ≤ k → k ≤ n →
      gallaiRamseyConnectivityOrder k (SimpleGraph.pathGraph 5) ℓ n = n + ℓ - 1) := by
  intro hall
  obtain ⟨k, ℓ, n, hℓn, hℓ, hℓk, hk5, hkn⟩ := exists_thm26_hypothesis_witness
  have h536 : gallaiRamseyConnectivityOrder 5 (SimpleGraph.pathGraph 5) 3 6 ≤ 7 :=
    gallaiRamseyConnectivityOrder_five_three_six_le
  have heq := hall 5 3 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  omega

/-- Disproof even of the monotone-threshold version of Theorem 2.6: on `K_{n+ℓ-2}` at
`k = 5, ℓ = 3, n = 6` (`n + ℓ - 2 = 7`), every exact `5`-coloring contains a rainbow `P_5` or a
monochromatic `ℱ_6^3`. -/
theorem not_thm26_monotone_threshold_eq_literal :
    ¬ (∀ k ℓ n : ℕ, ℓ + 3 ≤ n → 2 ≤ ℓ → ℓ ≤ 2 * k - 4 → 5 ≤ k → k ≤ n →
      ¬ (∀ C : SimpleGraph.TopEdgeLabeling (Fin (n + ℓ - 2)) (Fin k),
        IsExactEdgeLabeling C →
          HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
            HasMonochromaticFamilyCopy (vertexConnectedOrderFamily ℓ n) C)) := by
  intro hall
  refine hall 5 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) fun C hC ↦ ?_
  exact forall_rainbow_pathGraph_five_or_vertexConnectedOrder_succ_le_of_three_le
    (by decide) (by decide) (by decide) (by decide) le_rfl C hC

/-- Explicit edge coloring on `K_{n + ℓ - 2}` constructed on line 297 in the proof of
Theorem 2.6 (`u₁, ..., u_{n-1}` mapped to `0 .. n-2`, `v₁, ..., v_{ℓ-1}` mapped to
`n-1 .. n+ℓ-3`, and paper colors `1, ..., k` shifted to `0, ..., k - 1`). -/
def thm26Line297Coloring (k ℓ n : ℕ) (hk5 : 5 ≤ k) (_hkn : k ≤ n) (_hℓ3 : 3 ≤ ℓ)
    (_hℓn : ℓ + 3 ≤ n) : SimpleGraph.TopEdgeLabeling (Fin (n + ℓ - 2)) (Fin k) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦
      if x.1 < n - 1 then
        if y.1 < n - 1 then ⟨0, by omega⟩
        else ⟨min (x.1 + 1) (k - 1), by omega⟩
      else
        if y.1 < n - 1 then ⟨min (y.1 + 1) (k - 1), by omega⟩
        else ⟨0, by omega⟩)
    (fun x y _ ↦ by
      by_cases hx : x.1 < n - 1 <;> by_cases hy : y.1 < n - 1 <;> simp [hx, hy])

/-- The line-297 coloring `thm26Line297Coloring` is an exact `k`-edge-coloring of `K_{n + ℓ - 2}`
(when `5 ≤ k ≤ n`, `3 ≤ ℓ`, `ℓ + 3 ≤ n`). -/
theorem thm26Line297Coloring_isExactEdgeLabeling {k ℓ n : ℕ} (hk5 : 5 ≤ k) (hkn : k ≤ n)
    (hℓ3 : 3 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) :
    IsExactEdgeLabeling (thm26Line297Coloring k ℓ n hk5 hkn hℓ3 hℓn) := by
  rw [isExactEdgeLabeling_top_iff]
  intro c
  by_cases hc0 : c.1 = 0
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], ?_⟩
    have h0 : (0 : ℕ) < n - 1 := by omega
    have h1 : (1 : ℕ) < n - 1 := by omega
    simp only [thm26Line297Coloring, SimpleGraph.EdgeLabeling.get_mk, h0, h1, ↓reduceIte]
    exact Fin.ext hc0.symm
  · refine ⟨⟨c.1 - 1, by omega⟩, ⟨n - 1, by omega⟩,
      Fin.ne_of_val_ne (by dsimp; have := c.isLt; omega), ?_⟩
    have hc_lt : c.1 - 1 < n - 1 := by have := c.isLt; omega
    have hn_not : ¬ (n - 1 < n - 1) := lt_irrefl _
    simp only [thm26Line297Coloring, SimpleGraph.EdgeLabeling.get_mk, hc_lt, hn_not, ↓reduceIte]
    have hc_eq : min (c.1 - 1 + 1) (k - 1) = c.1 := by have := c.isLt; omega
    exact Fin.ext hc_eq

/-- Refutation of the line-297 claim that `thm26Line297Coloring` avoids a rainbow `P_5`:
the path `u₁ - v₁ - u₂ - u₃ - v₂` (`0, n - 1, 1, 2, n`) has pairwise distinct colors `1, 2, 0, 3`
(paper colors `2, 3, 1, 4`). -/
theorem thm26Line297Coloring_hasRainbowCopy_pathGraph_five {k ℓ n : ℕ} (hk5 : 5 ≤ k)
    (hkn : k ≤ n) (hℓ3 : 3 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) :
    HasRainbowCopy (SimpleGraph.pathGraph 5)
      (thm26Line297Coloring k ℓ n hk5 hkn hℓ3 hℓn) := by
  rw [hasRainbowCopy_pathGraph_five_iff]
  let u1 : Fin (n + ℓ - 2) := ⟨0, by omega⟩
  let v1 : Fin (n + ℓ - 2) := ⟨n - 1, by omega⟩
  let u2 : Fin (n + ℓ - 2) := ⟨1, by omega⟩
  let u3 : Fin (n + ℓ - 2) := ⟨2, by omega⟩
  let v2 : Fin (n + ℓ - 2) := ⟨n, by omega⟩
  have h01 : u1 ≠ v1 := Fin.ne_of_val_ne (by dsimp [u1, v1]; omega)
  have h12 : v1 ≠ u2 := Fin.ne_of_val_ne (by dsimp [v1, u2]; omega)
  have h23 : u2 ≠ u3 := Fin.ne_of_val_ne (by dsimp [u2, u3]; omega)
  have h34 : u3 ≠ v2 := Fin.ne_of_val_ne (by dsimp [u3, v2]; omega)
  refine ⟨u1, v1, u2, u3, v2, h01, h12, h23, h34, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨h01, Fin.ne_of_val_ne (by dsimp [u1, u2]; omega),
      Fin.ne_of_val_ne (by dsimp [u1, u3]; omega),
      Fin.ne_of_val_ne (by dsimp [u1, v2]; omega)⟩,
      ⟨h12, Fin.ne_of_val_ne (by dsimp [v1, u3]; omega),
      Fin.ne_of_val_ne (by dsimp [v1, v2]; omega)⟩,
      ⟨h23, Fin.ne_of_val_ne (by dsimp [u2, v2]; omega)⟩, h34⟩
  · have c01 : (thm26Line297Coloring k ℓ n hk5 hkn hℓ3 hℓn).get u1 v1 h01 = ⟨1, by omega⟩ := by
      simp only [thm26Line297Coloring, SimpleGraph.EdgeLabeling.get_mk, u1, v1,
        show (0 : ℕ) < n - 1 by omega, show ¬ (n - 1 < n - 1) from lt_irrefl _, ↓reduceIte]
      exact Fin.ext (Nat.min_eq_left (by omega))
    have c12 : (thm26Line297Coloring k ℓ n hk5 hkn hℓ3 hℓn).get v1 u2 h12 = ⟨2, by omega⟩ := by
      simp only [thm26Line297Coloring, SimpleGraph.EdgeLabeling.get_mk, v1, u2,
        show ¬ (n - 1 < n - 1) from lt_irrefl _, show (1 : ℕ) < n - 1 by omega, ↓reduceIte]
      exact Fin.ext (Nat.min_eq_left (by omega))
    have c23 : (thm26Line297Coloring k ℓ n hk5 hkn hℓ3 hℓn).get u2 u3 h23 = ⟨0, by omega⟩ := by
      simp only [thm26Line297Coloring, SimpleGraph.EdgeLabeling.get_mk, u2, u3,
        show (1 : ℕ) < n - 1 by omega, show (2 : ℕ) < n - 1 by omega, ↓reduceIte]
    have c34 : (thm26Line297Coloring k ℓ n hk5 hkn hℓ3 hℓn).get u3 v2 h34 = ⟨3, by omega⟩ := by
      simp only [thm26Line297Coloring, SimpleGraph.EdgeLabeling.get_mk, u3, v2,
        show (2 : ℕ) < n - 1 by omega, show ¬ (n < n - 1) by omega, ↓reduceIte]
      exact Fin.ext (Nat.min_eq_left (by omega))
    rw [c01, c12, c23, c34]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega),
      Fin.ne_of_val_ne (by dsimp; omega)⟩, ⟨Fin.ne_of_val_ne (by dsimp; omega),
      Fin.ne_of_val_ne (by dsimp; omega)⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩

end Theorem26

end Papers.arxiv_2601_13944
