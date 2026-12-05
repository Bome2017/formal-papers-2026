module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Person, "Another proof that the two
   color bipartite Ramsey number is $O(2^t)$", arXiv:2609.40288,
   https://arxiv.org/abs/2609.40288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40288.Defs
public import Papers.arxiv_2609_40288.AuxiliaryLemmas
public import Papers.arxiv_2609_40288.InitializationEstimates
public import Papers.arxiv_2609_40288.RecursiveCore

/-!
# Main Density Bound, Bipartite Ramsey Bounds, and Zarankiewicz Consequence

This module formalizes the main density theorem and its consequences from Yury Person,
*Another proof that the two color bipartite Ramsey number is $O(2^t)$* (`arXiv:2609.40288`),
under standard Lean axioms:

1. **Main density bound**: `density_bound_hasBiclique` and `density_bound` (canonical
   `completeBipartiteGraph (Fin t) (Fin t) ⊑ G` statement), proved via direct common-neighbor
   averaging for small targets $t < 64$ and spine initialization coupled with
   `recursive_density_bound_of_ge` for $t \ge 64$.
2. **Two-color bipartite Ramsey bound**: `bipartiteRamsey_le_128_mul_two_pow` and
   `multiBipartiteRamsey_two_le`, establishing $b_2(t) \le 128 \cdot 2^t$.
3. **Multi-color bipartite Ramsey bound**: `exists_monochromatic_biclique_of_card_ge` and
   `multiBipartiteRamsey_le`, establishing $b_q(t) \le 128 q^t$ for all $q \ge 2$ and $t \ge 1$.
4. **Zarankiewicz upper bound**: `zarankiewicz_lt` and its diagonal specialization
   `zarankiewicz_diag_lt`, establishing $z(n_1, n_2; t, t) < 128^{1/t} n_1 n_2 n_*^{-1/t}$ in
   the dense regime $n_* = \min\{n_1, n_2\} \ge 128 \cdot 2^t$.
5. **Non-vacuity witnesses**: `nonvacuous_density_bound` and
   `nonvacuous_recursive_density_bound`.
-/

public section

namespace Papers.arxiv_2609_40288

open Finset SimpleGraph
open PaperLib

/-! ### 1. Private Combinatorial and Analytic Helpers -/

private lemma card_filter_adj_right_eq_degree {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (x : V₁) :
    #(Finset.univ.filter fun y : V₂ ↦ G.Adj (Sum.inl x) (Sum.inr y)) =
      G.degree (Sum.inl x) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ Sum.inr y) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy
    rw [SimpleGraph.mem_neighborFinset]
    exact hy.2
  · intro y₁ _ y₂ _ h
    exact Sum.inr.inj h
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    have hadj := hG hv
    cases v with
    | inl _ =>
      simp [completeBipartiteGraph_adj] at hadj
    | inr y =>
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hv⟩, rfl⟩

private lemma degree_inl_le_inducedBipartite_sdiff_add_card {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (H : Finset V₁) (U : Finset V₂) (x : ↥H) :
    G.degree (Sum.inl x.1) ≤
      (inducedBipartite G H (Finset.univ \ U)).degree (Sum.inl x) + #U := by
  have hind := inducedBipartite_le_completeBipartiteGraph hG H (Finset.univ \ U)
  rw [← card_filter_adj_right_eq_degree hG x.1, ← card_filter_adj_right_eq_degree hind x]
  have hcard_sdiff :
      #(Finset.univ.filter fun y : ↥(Finset.univ \ U) ↦
          (inducedBipartite G H (Finset.univ \ U)).Adj (Sum.inl x) (Sum.inr y)) =
        #((Finset.univ \ U).filter fun y : V₂ ↦ G.Adj (Sum.inl x.1) (Sum.inr y)) := by
    refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨y.2, (inducedBipartite_adj_inl_inr ..).mp hy.2⟩
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact ⟨⟨y, hy.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inducedBipartite_adj_inl_inr ..).mpr hy.2⟩,
        rfl⟩
  rw [hcard_sdiff]
  have hsub :
      (Finset.univ.filter fun y : V₂ ↦ G.Adj (Sum.inl x.1) (Sum.inr y)) ⊆
        ((Finset.univ \ U).filter fun y : V₂ ↦ G.Adj (Sum.inl x.1) (Sum.inr y)) ∪ U := by
    intro y hy
    rw [Finset.mem_filter] at hy
    by_cases hyU : y ∈ U
    · exact Finset.mem_union_right _ hyU
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyU⟩, hy.2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma card_ge_of_128_mul_rpow {V : Type*} [Fintype V] {p : ℝ} {t : ℕ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hn : 128 * p ^ (-(t : ℝ)) ≤ (Fintype.card V : ℝ)) :
    t ≤ Fintype.card V := by
  have hinv_le : (2 : ℝ) ≤ p⁻¹ := by
    have := inv_anti₀ hp₀ hp₁
    have h2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rwa [h2] at this
  have hpow : (2 : ℝ) ^ t ≤ p ^ (-(t : ℝ)) := by
    rw [Real.rpow_neg hp₀.le, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) hinv_le t
  have ht_lt : (t : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self (n := t)
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have ht_le : (t : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
  exact_mod_cast ht_le

private lemma card_edgeFinset_completeBipartiteGraph {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableRel (completeBipartiteGraph V₁ V₂).Adj] :
    #(completeBipartiteGraph V₁ V₂).edgeFinset = Fintype.card V₁ * Fintype.card V₂ := by
  rw [← SimpleGraph.sum_degree_inl_eq_card_edgeFinset le_rfl]
  have hdeg : ∀ x : V₁, (completeBipartiteGraph V₁ V₂).degree (Sum.inl x) = Fintype.card V₂ := by
    intro x
    rw [← card_filter_adj_right_eq_degree le_rfl x]
    simp [completeBipartiteGraph_adj]
  simp [hdeg]

/-! ### 2. Main Density Bound -/

/-- Oriented density bound: if $t \ge 1$, $0 < p \le 1/2$, and $G$ is a bipartite graph on
$V_1 \dot\cup V_2$ with edge density at least $p$ and $\min\{|V_1|, |V_2|\} \ge 128 p^{-t}$, then
$G$ contains an oriented $K_{t,t}$. -/
theorem density_bound_hasBiclique.{u, v} {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    {t : ℕ} {p : ℝ}
    (ht : 1 ≤ t) (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hG : G ≤ completeBipartiteGraph V₁ V₂)
    (hdens : p ≤ bipartiteEdgeDensity G)
    (hmin : 128 * p ^ (-(t : ℝ)) ≤ min (Fintype.card V₁ : ℝ) (Fintype.card V₂ : ℝ)) :
    HasBiclique G t t := by
  have hn₁ : 128 * p ^ (-(t : ℝ)) ≤ (Fintype.card V₁ : ℝ) := le_trans hmin (min_le_left _ _)
  have hn₂ : 128 * p ^ (-(t : ℝ)) ≤ (Fintype.card V₂ : ℝ) := le_trans hmin (min_le_right _ _)
  have ht_le_n₁ : t ≤ Fintype.card V₁ := card_ge_of_128_mul_rpow hp₀ hp₁ hn₁
  have ht_le_n₂ : t ≤ Fintype.card V₂ := card_ge_of_128_mul_rpow hp₀ hp₁ hn₂
  by_cases ht64 : t < 64
  · obtain ⟨U, hU, havg⟩ := exists_card_commonNeighborsLeft_ge hG ht ht_le_n₁
    have hgt : (t : ℝ) <
        (Fintype.card V₂ : ℝ) * posPart (p - ((t : ℝ) - 1) / (Fintype.card V₁ : ℝ)) ^ t :=
      small_target_common_neighbors_gt ht ht64 hp₀ hp₁ hn₁ hn₂
    have hmono :
        (Fintype.card V₂ : ℝ) * posPart (p - ((t : ℝ) - 1) / (Fintype.card V₁ : ℝ)) ^ t ≤
          (Fintype.card V₂ : ℝ) *
            posPart (bipartiteEdgeDensity G - ((t : ℝ) - 1) / (Fintype.card V₁ : ℝ)) ^ t := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (posPart_nonneg _) (posPart_mono (by linarith)) t
    have hcard_gt : (t : ℝ) < (#(commonNeighborsLeft G U) : ℝ) :=
      lt_of_lt_of_le hgt (hmono.trans havg)
    have hcard_ge : t ≤ #(commonNeighborsLeft G U) := by exact_mod_cast hcard_gt.le
    exact (hasBiclique_iff_exists_commonNeighborsLeft_card_ge G t t).mpr ⟨U, hU, hcard_ge⟩
  · push Not at ht64
    classical
    set w : ℝ := initW t with hw_def
    set b : ℝ := initB p t with hb_def
    set s : ℕ := gStep b t with hs_def
    set a : ℕ := t - s with ha_def
    have hb : 2 ≤ b := two_le_initB hp₀ hp₁ ht
    have hb₀ : 0 < b := by linarith
    have hs_lt_t : s < t := init_gStep_lt_self hb ht64
    have ha1 : 1 ≤ a := by omega
    have ha_le_t : a ≤ t := Nat.sub_le t s
    have ha_le_n₂ : a ≤ Fintype.card V₂ := ha_le_t.trans ht_le_n₂
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hs_div : (s : ℝ) / (t : ℝ) ≤ 1 / 3 := by
      have h1 : (s : ℝ) ≤ (t : ℝ) / 3 := init_gStep_le_div_three hb ht64
      rw [div_le_iff₀ ht_pos]
      linarith
    have hw_s : 2 / 3 ≤ w ^ s := by
      have h1 := initW_pow_ge_one_sub ht s
      linarith
    have hn₂_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) := by
      have : 0 < 128 * p ^ (-(t : ℝ)) := by positivity
      linarith
    let V₁_high : Finset V₁ := Finset.univ.filter fun x : V₁ ↦
      (p * w) * (Fintype.card V₂ : ℝ) ≤ (G.degree (Sum.inl x) : ℝ)
    obtain ⟨U, hU, hhigh⟩ := exists_high_commonNeighborsRight_card_ge hG ha1 ha_le_n₂
      (mul_nonneg hp₀.le (initW_pos t).le)
    let H : Finset V₁ := commonNeighborsRight G U ∩ V₁_high
    have hH_avg :
        (Fintype.card V₁ : ℝ) *
            (posPart (p - ((a : ℝ) - 1) / (Fintype.card V₂ : ℝ)) ^ a - (p * w) ^ a) ≤
          (#H : ℝ) := by
      have hmono :
          posPart (p - ((a : ℝ) - 1) / (Fintype.card V₂ : ℝ)) ^ a ≤
            posPart (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₂ : ℝ)) ^ a :=
        pow_le_pow_left₀ (posPart_nonneg _) (posPart_mono (by linarith)) a
      have hle :
          (Fintype.card V₁ : ℝ) *
              (posPart (p - ((a : ℝ) - 1) / (Fintype.card V₂ : ℝ)) ^ a - (p * w) ^ a) ≤
            (Fintype.card V₁ : ℝ) *
              (posPart (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₂ : ℝ)) ^ a -
                (p * w) ^ a) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      exact hle.trans hhigh
    set δ : ℝ := (a : ℝ) ^ 2 / (p * (Fintype.card V₂ : ℝ)) with hδ_def
    have hdelta := init_delta_lt ht64 ha_le_t hp₀ hp₁ hn₂
    have hδ_lt : δ < 1 / 1000 := hdelta.2.2
    have hH_ge : (Fintype.card V₁ : ℝ) * p ^ a * (1 - δ - w ^ a) ≤ (#H : ℝ) :=
      (init_high_count_ge ht64 ha_le_t hp₀ hp₁ (Nat.cast_nonneg _) hn₂).trans hH_avg
    have hα_ge : 128 * (w ^ s - 1 / 2 - δ) ≤ (#H : ℝ) / b ^ s :=
      init_alpha_ge ht64 hp₀ hp₁ hs_lt_t.le ha_def hn₁ hn₂_pos hδ_def hδ_lt hw_s hH_ge
    have hH_rough_pair := init_H_rough ht64 hb hs_def hδ_lt hw_s hα_ge
    have hH_rough : 20 * b * (t : ℝ) ^ 3 ≤ (#H : ℝ) := hH_rough_pair.2
    have hβ_gt : 63 < ((Fintype.card V₂ : ℝ) - (a : ℝ)) / b ^ t :=
      init_beta_gt_63 ht64 ha_le_t hp₀ hp₁ hn₂
    let B₂ : Finset V₂ := Finset.univ \ U
    have hB₂_card_real : (#B₂ : ℝ) = (Fintype.card V₂ : ℝ) - (a : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hU,
        Nat.cast_sub ha_le_n₂]
    have hH_pos : (0 : ℝ) < (#H : ℝ) := by
      have : 0 < 20 * b * (t : ℝ) ^ 3 := by positivity
      linarith
    have hB₂_pos : (0 : ℝ) < (#B₂ : ℝ) := by
      have hbt_pos : 0 < b ^ t := pow_pos hb₀ t
      have h63 : 63 * b ^ t < (#B₂ : ℝ) := by
        rw [hB₂_card_real]
        exact (lt_div_iff₀ hbt_pos).mp hβ_gt
      have : 0 < 63 * b ^ t := by positivity
      linarith
    let G_res := inducedBipartite G H B₂
    have hG_res : G_res ≤ completeBipartiteGraph ↥H ↥B₂ :=
      inducedBipartite_le_completeBipartiteGraph hG H B₂
    have hdens_res : (1 - 2 / (t : ℝ) ^ 2) / b ≤ bipartiteEdgeDensity G_res := by
      rw [bipartiteEdgeDensity_def, Fintype.card_coe, Fintype.card_coe,
        le_div_iff₀ (mul_pos hH_pos hB₂_pos)]
      have hedges : (#G_res.edgeFinset : ℝ) = ∑ x : ↥H, (G_res.degree (Sum.inl x) : ℝ) := by
        exact_mod_cast (SimpleGraph.sum_degree_inl_eq_card_edgeFinset hG_res).symm
      rw [hedges]
      have hinh := init_inherited_density_ge ht64 ha_le_t hp₀ hp₁ hn₂
      have hdeg_each : ∀ x : ↥H,
          (1 - 2 / (t : ℝ) ^ 2) / b * (#B₂ : ℝ) ≤ (G_res.degree (Sum.inl x) : ℝ) := by
        intro x
        have hx_high : x.1 ∈ V₁_high := (Finset.mem_inter.mp x.2).2
        have hdeg_high : p * w * (Fintype.card V₂ : ℝ) ≤ (G.degree (Sum.inl x.1) : ℝ) :=
          (Finset.mem_filter.mp hx_high).2
        have hdeg_sub : (G.degree (Sum.inl x.1) : ℝ) - (a : ℝ) ≤
            (G_res.degree (Sum.inl x) : ℝ) := by
          have hnat := degree_inl_le_inducedBipartite_sdiff_add_card hG H U x
          rw [hU] at hnat
          have hreal : (G.degree (Sum.inl x.1) : ℝ) ≤
              (G_res.degree (Sum.inl x) : ℝ) + (a : ℝ) := by exact_mod_cast hnat
          linarith
        rw [hB₂_card_real]
        linarith
      calc
        (1 - 2 / (t : ℝ) ^ 2) / b * ((#H : ℝ) * (#B₂ : ℝ))
          = (#H : ℝ) * ((1 - 2 / (t : ℝ) ^ 2) / b * (#B₂ : ℝ)) := by ring
        _ = ∑ _x : ↥H, ((1 - 2 / (t : ℝ) ^ 2) / b * (#B₂ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ ∑ x : ↥H, (G_res.degree (Sum.inl x) : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ hdeg_each x
    have hres_biclique : HasBiclique G_res t s := by
      by_cases hs56 : s ≤ 56
      · have ht_le_H : t ≤ Fintype.card ↥H := by
          rw [Fintype.card_coe]
          have ht1_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          have ht_le_cube : (t : ℝ) ≤ (t : ℝ) ^ 3 := le_self_pow₀ ht1_real (by decide)
          have hcube_le : (t : ℝ) ^ 3 ≤ 20 * b * (t : ℝ) ^ 3 :=
            le_mul_of_one_le_left (pow_nonneg ht_pos.le 3) (by linarith)
          have hle : (t : ℝ) ≤ (#H : ℝ) := by linarith
          exact_mod_cast hle
        obtain ⟨U', hU', havg'⟩ := exists_card_commonNeighborsLeft_ge hG_res ht ht_le_H
        set β : ℝ := (#B₂ : ℝ) / b ^ t
        have hβ_gt' : 63 < β := by simpa only [β, hB₂_card_real] using hβ_gt
        have hbt_pos : 0 < b ^ t := pow_pos hb₀ t
        have hm₂_ge : β * b ^ t ≤ (Fintype.card ↥B₂ : ℝ) := by
          rw [Fintype.card_coe]
          exact (div_mul_cancel₀ (#B₂ : ℝ) hbt_pos.ne').le
        have hH_ge' : 20 * b * (t : ℝ) ^ 3 ≤ (Fintype.card ↥H : ℝ) := by
          simpa only [Fintype.card_coe] using hH_rough
        have hgt := init_small_s_common_neighbors_gt ht64 hb hs56 hβ_gt' hH_ge' hm₂_ge hdens_res
        have hcard_gt : (s : ℝ) - 1 < (#(commonNeighborsLeft G_res U') : ℝ) :=
          lt_of_lt_of_le hgt havg'
        have hcard_ge : s ≤ #(commonNeighborsLeft G_res U') := by
          by_contra hlt
          push Not at hlt
          have hle : #(commonNeighborsLeft G_res U') + 1 ≤ s := hlt
          have hle' : (#(commonNeighborsLeft G_res U') : ℝ) + 1 ≤ (s : ℝ) := by
            exact_mod_cast hle
          linarith
        exact (hasBiclique_iff_exists_commonNeighborsLeft_card_ge G_res t s).mpr
          ⟨U', hU', hcard_ge⟩
      · push Not at hs56
        have hα62 : 62 < (#H : ℝ) / b ^ s :=
          init_large_s_alpha_gt_62 ht64 hp₀ hp₁ hs56 hδ_lt hα_ge
        have hbs_pos : 0 < b ^ s := pow_pos hb₀ s
        have hbt_pos : 0 < b ^ t := pow_pos hb₀ t
        have hH_62 : 62 * b ^ s ≤ (Fintype.card ↥H : ℝ) := by
          rw [Fintype.card_coe]
          exact ((lt_div_iff₀ hbs_pos).mp hα62).le
        have hB₂_62 : 62 * b ^ t ≤ (Fintype.card ↥B₂ : ℝ) := by
          rw [Fintype.card_coe, hB₂_card_real]
          have h63 := (lt_div_iff₀ hbt_pos).mp hβ_gt
          nlinarith
        exact recursive_density_bound_of_ge hb (by omega : 16 ≤ t) hH_62 hB₂_62 hG_res hdens_res
    have hHU : ∀ x ∈ H, ∀ u ∈ U, G.Adj (Sum.inl x) (Sum.inr u) := by
      intro x hx u hu
      exact (mem_commonNeighborsRight.mp (Finset.mem_inter.mp hx).1) u hu
    have hbic := hres_biclique.adjoin_spine_right Finset.sdiff_disjoint hU hHU
    rwa [ha_def, Nat.add_sub_of_le hs_lt_t.le] at hbic

/-- Main density bound in canonical Mathlib subgraph-containment form: if $t \ge 1$,
$0 < p \le 1/2$, and $G$ is a bipartite graph on $V_1 \dot\cup V_2$ with edge density at least $p$
and $\min\{|V_1|, |V_2|\} \ge 128 p^{-t}$, then `completeBipartiteGraph (Fin t) (Fin t) ⊑ G`. -/
theorem density_bound.{u, v} {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    {t : ℕ} {p : ℝ}
    (ht : 1 ≤ t) (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hG : G ≤ completeBipartiteGraph V₁ V₂)
    (hdens : p ≤ bipartiteEdgeDensity G)
    (hmin : 128 * p ^ (-(t : ℝ)) ≤ min (Fintype.card V₁ : ℝ) (Fintype.card V₂ : ℝ)) :
    completeBipartiteGraph (Fin t) (Fin t) ⊑ G :=
  (hasBiclique_self_iff_isContained hG t).mp
    (density_bound_hasBiclique ht hp₀ hp₁ hG hdens hmin)

/-! ### 3. Two-Color Bipartite Ramsey Bound -/

/-- Two-color bipartite Ramsey bound: for every integer $t \ge 1$,
`SimpleGraph.bipartiteRamsey t ≤ 128 * 2 ^ t`. -/
theorem bipartiteRamsey_le_128_mul_two_pow {t : ℕ} (ht : 1 ≤ t) :
    SimpleGraph.bipartiteRamsey t ≤ 128 * 2 ^ t := by
  classical
  set N : ℕ := 128 * 2 ^ t with hN_def
  rw [SimpleGraph.bipartiteRamsey_le_iff, SimpleGraph.isBipartiteRamsey_iff_isContained]
  intro G hG
  let K := completeBipartiteGraph (Fin N) (Fin N)
  have hK_edges : #K.edgeFinset = N * N := by
    simpa [Fintype.card_fin] using
      card_edgeFinset_completeBipartiteGraph (V₁ := Fin N) (V₂ := Fin N)
  have hsub : G.edgeFinset ⊆ K.edgeFinset := SimpleGraph.edgeFinset_mono hG
  have hsdiff : (K \ G).edgeFinset = K.edgeFinset \ G.edgeFinset := by
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  have hsum_edges : #G.edgeFinset + #(K \ G).edgeFinset = N * N := by
    rw [hsdiff, Finset.card_sdiff_of_subset hsub, hK_edges]
    have hle : #G.edgeFinset ≤ N * N := by
      rw [← hK_edges]
      exact Finset.card_le_card hsub
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hmin : 128 * (1 / 2 : ℝ) ^ (-(t : ℝ)) ≤
      min (Fintype.card (Fin N) : ℝ) (Fintype.card (Fin N) : ℝ) := by
    have hpow : (1 / 2 : ℝ) ^ (-(t : ℝ)) = (2 : ℝ) ^ t := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, inv_inv]
    rw [hpow, min_self, Fintype.card_fin, hN_def]
    push_cast
    exact le_rfl
  have hsum_real : (#G.edgeFinset : ℝ) + (#(K \ G).edgeFinset : ℝ) = (N : ℝ) * (N : ℝ) := by
    exact_mod_cast hsum_edges
  by_cases hhalf : (1 / 2 : ℝ) * ((N : ℝ) * (N : ℝ)) ≤ (#G.edgeFinset : ℝ)
  · left
    have hdens : (1 / 2 : ℝ) ≤ bipartiteEdgeDensity G := by
      rw [bipartiteEdgeDensity_def, Fintype.card_fin, le_div_iff₀ (mul_pos hN_pos hN_pos)]
      exact hhalf
    exact density_bound ht (by norm_num) le_rfl hG hdens hmin
  · right
    have hdens : (1 / 2 : ℝ) ≤ bipartiteEdgeDensity (K \ G) := by
      rw [bipartiteEdgeDensity_def, Fintype.card_fin, le_div_iff₀ (mul_pos hN_pos hN_pos)]
      have h1 : (1 / 2 : ℝ) * ((N : ℝ) * (N : ℝ)) ≤ (#(K \ G).edgeFinset : ℝ) := by
        linarith [not_le.mp hhalf]
      convert h1
    exact density_bound ht (by norm_num) le_rfl sdiff_le hdens hmin

/-- Two-color specialization of `multiBipartiteRamsey`: for every integer $t \ge 1$,
`multiBipartiteRamsey 2 t ≤ 128 * 2 ^ t`. -/
theorem multiBipartiteRamsey_two_le {t : ℕ} (ht : 1 ≤ t) :
    multiBipartiteRamsey 2 t ≤ 128 * 2 ^ t := by
  rw [multiBipartiteRamsey_two]
  exact bipartiteRamsey_le_128_mul_two_pow ht

/-! ### 4. Multi-Color Bipartite Ramsey Bound -/

/-- Multi-color bipartite Ramsey theorem on arbitrary finite vertex classes: for $q \ge 2$ and
$t \ge 1$, every $q$-coloring of $V_1 \times V_2$ with $|V_1|, |V_2| \ge 128 q^t$ contains a
monochromatic $K_{t,t}$. -/
theorem exists_monochromatic_biclique_of_card_ge.{u, v} {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [Fintype V₂] {q t : ℕ}
    (hq : 2 ≤ q) (ht : 1 ≤ t)
    (hn₁ : 128 * q ^ t ≤ Fintype.card V₁) (hn₂ : 128 * q ^ t ≤ Fintype.card V₂)
    (c : V₁ × V₂ → Fin q) :
    ∃ (color : Fin q) (A : Finset V₁) (B : Finset V₂),
      #A = t ∧ #B = t ∧ ∀ a ∈ A, ∀ b ∈ B, c (a, b) = color := by
  classical
  let E : Fin q → Finset (V₁ × V₂) := fun k ↦ Finset.univ.filter fun e ↦ c e = k
  have hsum_E : ∑ k : Fin q, #(E k) = Fintype.card V₁ * Fintype.card V₂ := by
    calc
      ∑ k : Fin q, #(E k)
        = ∑ k : Fin q, ∑ e : V₁ × V₂, if c e = k then 1 else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ e : V₁ × V₂, ∑ k : Fin q, if c e = k then 1 else 0 := Finset.sum_comm
      _ = ∑ _e : V₁ × V₂, 1 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp
      _ = Fintype.card V₁ * Fintype.card V₂ := by
          simp [Fintype.card_prod]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hcolor : ∃ color : Fin q,
      ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) / (q : ℝ) ≤ (#(E color) : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hsum_lt :
        ∑ k : Fin q, (#(E k) : ℝ) <
          ∑ _k : Fin q, ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) / (q : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ hlt k
    have hlhs : ∑ k : Fin q, (#(E k) : ℝ) = (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) := by
      exact_mod_cast hsum_E
    have hrhs :
        ∑ _k : Fin q, ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) / (q : ℝ) =
          (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hq_pos.ne']
    linarith
  obtain ⟨color, hE_ge⟩ := hcolor
  let G : SimpleGraph (V₁ ⊕ V₂) :=
    { Adj := fun u v ↦ match u, v with
        | Sum.inl x, Sum.inr y => c (x, y) = color
        | Sum.inr y, Sum.inl x => c (x, y) = color
        | Sum.inl _, Sum.inl _ => False
        | Sum.inr _, Sum.inr _ => False
      symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
      loopless := ⟨by rintro (x | y) h <;> exact h⟩ }
  have hG : G ≤ completeBipartiteGraph V₁ V₂ := by
    rintro (x | y) (x' | y') h <;> simp [G, completeBipartiteGraph_adj] at h ⊢
  have hedges : #G.edgeFinset = #(E color) := by
    rw [← SimpleGraph.sum_degree_inl_eq_card_edgeFinset hG]
    have hE_eq : #(E color) = ∑ x : V₁, ∑ y : V₂, if c (x, y) = color then 1 else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [hE_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← card_filter_adj_right_eq_degree hG x, Finset.card_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [G]
  have hp₀ : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hq_pos
  have hp₁ : (q : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hq)
  have hqpow_pos : 0 < 128 * q ^ t := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hn₁_pos : (0 : ℝ) < (Fintype.card V₁ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hqpow_pos hn₁
  have hn₂_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hqpow_pos hn₂
  have hdens : (q : ℝ)⁻¹ ≤ bipartiteEdgeDensity G := by
    rw [bipartiteEdgeDensity_def, hedges, le_div_iff₀ (mul_pos hn₁_pos hn₂_pos)]
    have : (q : ℝ)⁻¹ * ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) =
        ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) / (q : ℝ) := by ring
    linarith
  have hmin : 128 * ((q : ℝ)⁻¹) ^ (-(t : ℝ)) ≤
      min (Fintype.card V₁ : ℝ) (Fintype.card V₂ : ℝ) := by
    have hpow : ((q : ℝ)⁻¹) ^ (-(t : ℝ)) = (q : ℝ) ^ t := by
      rw [Real.rpow_neg hp₀.le, Real.rpow_natCast, inv_pow, inv_inv]
    rw [hpow]
    exact le_min (by exact_mod_cast hn₁) (by exact_mod_cast hn₂)
  obtain ⟨A, B, hA, hB, hAB⟩ :=
    (hasBiclique_iff G t t).mp (density_bound_hasBiclique ht hp₀ hp₁ hG hdens hmin)
  exact ⟨color, A, B, hA, hB, hAB⟩

/-- Multi-color bipartite Ramsey bound: for all integers $q \ge 2$ and $t \ge 1$,
`multiBipartiteRamsey q t ≤ 128 * q ^ t`. -/
theorem multiBipartiteRamsey_le {q t : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) :
    multiBipartiteRamsey q t ≤ 128 * q ^ t := by
  refine multiBipartiteRamsey_le_of_isMultiBipartiteRamsey ?_
  rw [isMultiBipartiteRamsey_iff]
  intro c
  exact exists_monochromatic_biclique_of_card_ge hq ht (by simp) (by simp) c

/-! ### 5. Zarankiewicz Upper Bound -/

/-- Uniform Zarankiewicz bound in the dense regime: for positive integers $t, n_1, n_2$ with
$n_* = \min\{n_1, n_2\} \ge 128 \cdot 2^t$,
$z(n_1, n_2; t, t) < 128^{1/t} n_1 n_2 n_*^{-1/t}$. -/
theorem zarankiewicz_lt {t n₁ n₂ : ℕ}
    (ht : 1 ≤ t) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hmin : 128 * 2 ^ t ≤ min n₁ n₂) :
    (SimpleGraph.zarankiewicz n₁ n₂ t t : ℝ) <
      (128 : ℝ) ^ ((1 : ℝ) / (t : ℝ)) * (n₁ : ℝ) * (n₂ : ℝ) *
        (min n₁ n₂ : ℝ) ^ (-(1 : ℝ) / (t : ℝ)) := by
  set nstar : ℕ := min n₁ n₂ with hnstar_def
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : 0 < n₁)
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast (by omega : 0 < n₂)
  have hnstar_ge : (128 : ℝ) * (2 : ℝ) ^ t ≤ (nstar : ℝ) := by exact_mod_cast hmin
  have hnstar_pos : (0 : ℝ) < (nstar : ℝ) := by
    have : (0 : ℝ) < (128 : ℝ) * (2 : ℝ) ^ t := by positivity
    linarith
  set p : ℝ := (128 / (nstar : ℝ)) ^ ((1 : ℝ) / (t : ℝ)) with hp_def
  have hp₀ : 0 < p := Real.rpow_pos_of_pos (by positivity) _
  have hp₁ : p ≤ 1 / 2 := by
    have hdiv : 128 / (nstar : ℝ) ≤ (1 / 2 : ℝ) ^ (t : ℝ) := by
      rw [Real.rpow_natCast, one_div, inv_pow, div_le_iff₀ hnstar_pos]
      have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      calc
        (128 : ℝ) = ((2 : ℝ) ^ t)⁻¹ * (128 * (2 : ℝ) ^ t) := by field_simp [h2t_pos.ne']
        _ ≤ ((2 : ℝ) ^ t)⁻¹ * (nstar : ℝ) :=
          mul_le_mul_of_nonneg_left hnstar_ge (inv_nonneg.mpr h2t_pos.le)
    have hrpow := Real.rpow_le_rpow (z := (1 : ℝ) / (t : ℝ)) (by positivity) hdiv (by positivity)
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel ht_pos.ne', Real.rpow_one] at hrpow
    exact hrpow
  have h128_eq : 128 * p ^ (-(t : ℝ)) = (nstar : ℝ) := by
    rw [hp_def, ← Real.rpow_mul (by positivity)]
    have hexp : (1 : ℝ) / (t : ℝ) * (-(t : ℝ)) = -1 := by field_simp [ht_pos.ne']
    rw [hexp, Real.rpow_neg_one, inv_div]
    field_simp
  have hB_eq : p * (n₁ : ℝ) * (n₂ : ℝ) =
      (128 : ℝ) ^ ((1 : ℝ) / (t : ℝ)) * (n₁ : ℝ) * (n₂ : ℝ) *
        (nstar : ℝ) ^ (-(1 : ℝ) / (t : ℝ)) := by
    rw [hp_def, Real.div_rpow (by norm_num) hnstar_pos.le, neg_div,
      Real.rpow_neg hnstar_pos.le, div_eq_mul_inv]
    ring
  rw [← Nat.cast_min, ← hnstar_def, ← hB_eq]
  by_contra hle
  push Not at hle
  have hB_pos : 0 < p * (n₁ : ℝ) * (n₂ : ℝ) := by positivity
  set k : ℕ := ⌈p * (n₁ : ℝ) * (n₂ : ℝ)⌉₊
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr hB_pos
  have hk_le : k ≤ SimpleGraph.zarankiewicz n₁ n₂ t t := Nat.ceil_le.mpr hle
  have hk_lt : k - 1 < SimpleGraph.zarankiewicz n₁ n₂ t t := by omega
  obtain ⟨G, _, hG, hfree, hcard_lt⟩ :=
    (SimpleGraph.lt_zarankiewicz_iff (Fintype.card_fin n₁) (Fintype.card_fin n₂)
      (Fintype.card_fin t) (Fintype.card_fin t) (k - 1)).mp hk_lt
  have hk_le_edges : k ≤ #G.edgeFinset := by omega
  have hB_le_edges : p * (n₁ : ℝ) * (n₂ : ℝ) ≤ (#G.edgeFinset : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk_le_edges)
  have hdens : p ≤ bipartiteEdgeDensity G := by
    rw [bipartiteEdgeDensity_def, Fintype.card_fin, Fintype.card_fin,
      le_div_iff₀ (mul_pos hn₁_pos hn₂_pos)]
    linarith
  have hmin' : 128 * p ^ (-(t : ℝ)) ≤
      min (Fintype.card (Fin n₁) : ℝ) (Fintype.card (Fin n₂) : ℝ) := by
    rw [h128_eq, Fintype.card_fin, Fintype.card_fin, hnstar_def, Nat.cast_min]
  exact hfree (density_bound ht hp₀ hp₁ hG hdens hmin')

/-- Diagonal specialization of the uniform Zarankiewicz bound: for integers $t \ge 1$ and
$n \ge 128 \cdot 2^t$, $z(n, n; t, t) < 128^{1/t} n^{2 - 1/t}$. -/
theorem zarankiewicz_diag_lt {t n : ℕ} (ht : 1 ≤ t) (hn : 128 * 2 ^ t ≤ n) :
    (SimpleGraph.zarankiewicz n n t t : ℝ) <
      (128 : ℝ) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) ^ ((2 : ℝ) - 1 / (t : ℝ)) := by
  have hn1 : 1 ≤ n := by
    have : 1 ≤ 128 * 2 ^ t := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    omega
  have hlt := zarankiewicz_lt ht hn1 hn1 (by simpa using hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow :
      (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (t : ℝ)) =
        (n : ℝ) ^ ((2 : ℝ) - 1 / (t : ℝ)) := by
    rw [Real.rpow_sub hn_pos, Real.rpow_two, neg_div, Real.rpow_neg hn_pos.le, sq]
    ring
  rw [min_self] at hlt
  calc
    (SimpleGraph.zarankiewicz n n t t : ℝ)
      < (128 : ℝ) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) * (n : ℝ) *
          (n : ℝ) ^ (-(1 : ℝ) / (t : ℝ)) := hlt
    _ = (128 : ℝ) ^ ((1 : ℝ) / (t : ℝ)) *
          ((n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (t : ℝ))) := by ring
    _ = (128 : ℝ) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) ^ ((2 : ℝ) - 1 / (t : ℝ)) := by
        rw [hpow]

/-! ### 6. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `density_bound`: a strictly proper bipartite subgraph of
$K_{512, 512}$ of edge density exactly $1/2$ satisfies all hypotheses of `density_bound` at
$t = 2$, $p = 1/2$, and therefore contains $K_{2, 2}$. -/
theorem nonvacuous_density_bound :
    ∃ (G : SimpleGraph (Fin 512 ⊕ Fin 512)) (_ : DecidableRel G.Adj),
      G < completeBipartiteGraph (Fin 512) (Fin 512) ∧
      (1 / 2 : ℝ) ≤ bipartiteEdgeDensity G ∧
      128 * (1 / 2 : ℝ) ^ (-(2 : ℕ) : ℝ) ≤
        min (Fintype.card (Fin 512) : ℝ) (Fintype.card (Fin 512) : ℝ) ∧
      completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G := by
  let G : SimpleGraph (Fin 512 ⊕ Fin 512) :=
    { Adj := fun u v ↦ match u, v with
        | Sum.inl x, Sum.inr _ => x.1 < 256
        | Sum.inr _, Sum.inl x => x.1 < 256
        | Sum.inl _, Sum.inl _ => False
        | Sum.inr _, Sum.inr _ => False
      symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
      loopless := ⟨by rintro (x | y) h <;> exact h⟩ }
  let _inst : DecidableRel G.Adj := fun u v ↦ by
    cases u <;> cases v <;> dsimp [G] <;> infer_instance
  have hG_le : G ≤ completeBipartiteGraph (Fin 512) (Fin 512) := by
    rintro (x | y) (x' | y') h <;> simp [G, completeBipartiteGraph_adj] at h ⊢
  have hG_lt : G < completeBipartiteGraph (Fin 512) (Fin 512) := by
    refine lt_of_le_of_ne hG_le fun heq ↦ ?_
    have hadj : (completeBipartiteGraph (Fin 512) (Fin 512)).Adj
        (Sum.inl ⟨256, by decide⟩) (Sum.inr ⟨0, by decide⟩) := by
      simp [completeBipartiteGraph_adj]
    rw [← heq] at hadj
    simp [G] at hadj
  have hdeg : ∀ x : Fin 512, G.degree (Sum.inl x) = if x.1 < 256 then 512 else 0 := by
    intro x
    rw [← card_filter_adj_right_eq_degree hG_le x]
    split_ifs with hx
    · simp [G, hx]
    · simp [G, hx]
  have hfilter : #(Finset.univ.filter fun x : Fin 512 ↦ x.1 < 256) = 256 := by
    refine (Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_).trans (Finset.card_range 256)
    · intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h
      exact Fin.ext h
    · intro k hk
      have hk' : k < 256 := Finset.mem_range.mp hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
  have hedges : #G.edgeFinset = 256 * 512 := by
    rw [← SimpleGraph.sum_degree_inl_eq_card_edgeFinset hG_le]
    have hsum : ∑ x : Fin 512, (if x.1 < 256 then (512 : ℕ) else 0) = 256 * 512 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hfilter]
    simpa [hdeg] using hsum
  have hdens : (1 / 2 : ℝ) ≤ bipartiteEdgeDensity G := by
    rw [bipartiteEdgeDensity_def, hedges, Fintype.card_fin]
    norm_num
  have hmin : 128 * (1 / 2 : ℝ) ^ (-(2 : ℕ) : ℝ) ≤
      min (Fintype.card (Fin 512) : ℝ) (Fintype.card (Fin 512) : ℝ) := by
    rw [Fintype.card_fin, min_self]
    norm_num
  have hcont : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G :=
    density_bound (t := 2) (p := 1 / 2) (by decide) (by norm_num) le_rfl hG_le hdens hmin
  exact ⟨G, inferInstance, hG_lt, hdens, hmin, hcont⟩

/-- Non-vacuity witness for `recursive_density_bound`: a strictly proper bipartite subgraph of
$K_{n_1, n_2}$ of edge density $1/2$ with $b = 2$, $r = 16$, $\alpha = \beta = 62$,
$n_1 = 62 \cdot 2^{g_2(16)}$, and $n_2 = 62 \cdot 2^{16}$ satisfies every hypothesis of
`recursive_density_bound`. -/
theorem nonvacuous_recursive_density_bound :
    ∃ (n₁ n₂ : ℕ) (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) (_ : DecidableRel G.Adj),
      (Fintype.card (Fin n₁) : ℝ) = 62 * (2 : ℝ) ^ gStep 2 16 ∧
      (Fintype.card (Fin n₂) : ℝ) = 62 * (2 : ℝ) ^ 16 ∧
      G < completeBipartiteGraph (Fin n₁) (Fin n₂) ∧
      (1 - 2 / (16 : ℝ) ^ 2) / 2 ≤ bipartiteEdgeDensity G ∧
      HasBiclique G 16 (gStep 2 16) := by
  let half : ℕ := 31 * 2 ^ gStep 2 16
  let n₁ : ℕ := 62 * 2 ^ gStep 2 16
  let n₂ : ℕ := 62 * 2 ^ 16
  have hhalf_lt : half < n₁ := by
    have hpos : 0 < 2 ^ gStep 2 16 := pow_pos (by decide) _
    dsimp [half, n₁]
    omega
  have hn₂_pos_nat : 0 < n₂ := by
    dsimp [n₂]
    positivity
  let G : SimpleGraph (Fin n₁ ⊕ Fin n₂) :=
    { Adj := fun u v ↦ match u, v with
        | Sum.inl x, Sum.inr _ => x.1 < half
        | Sum.inr _, Sum.inl x => x.1 < half
        | Sum.inl _, Sum.inl _ => False
        | Sum.inr _, Sum.inr _ => False
      symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
      loopless := ⟨by rintro (x | y) h <;> exact h⟩ }
  let _inst : DecidableRel G.Adj := fun u v ↦ by
    cases u <;> cases v <;> dsimp [G] <;> infer_instance
  have hG_le : G ≤ completeBipartiteGraph (Fin n₁) (Fin n₂) := by
    rintro (x | y) (x' | y') h <;> simp [G, completeBipartiteGraph_adj] at h ⊢
  have hG_lt : G < completeBipartiteGraph (Fin n₁) (Fin n₂) := by
    refine lt_of_le_of_ne hG_le fun heq ↦ ?_
    have hadj : (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj
        (Sum.inl ⟨half, hhalf_lt⟩) (Sum.inr ⟨0, hn₂_pos_nat⟩) := by
      simp [completeBipartiteGraph_adj]
    rw [← heq] at hadj
    simp [G] at hadj
  have hn₁ : (Fintype.card (Fin n₁) : ℝ) = 62 * (2 : ℝ) ^ gStep 2 16 := by
    simp only [Fintype.card_fin, n₁, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hn₂ : (Fintype.card (Fin n₂) : ℝ) = 62 * (2 : ℝ) ^ 16 := by
    simp only [Fintype.card_fin, n₂, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hdeg : ∀ x : Fin n₁, G.degree (Sum.inl x) = if x.1 < half then n₂ else 0 := by
    intro x
    rw [← card_filter_adj_right_eq_degree hG_le x]
    split_ifs with hx
    · simp [G, hx]
    · simp [G, hx]
  have hfilter : #(Finset.univ.filter fun x : Fin n₁ ↦ x.1 < half) = half := by
    refine (Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_).trans (Finset.card_range half)
    · intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h
      exact Fin.ext h
    · intro k hk
      have hk' : k < half := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_trans hk' hhalf_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
  have hedges : #G.edgeFinset = half * n₂ := by
    rw [← SimpleGraph.sum_degree_inl_eq_card_edgeFinset hG_le]
    have hsum : ∑ x : Fin n₁, (if x.1 < half then n₂ else 0) = half * n₂ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hfilter]
    simpa [hdeg] using hsum
  have hdens : (1 - 2 / (16 : ℝ) ^ 2) / 2 ≤ bipartiteEdgeDensity G := by
    rw [bipartiteEdgeDensity_def, hedges, Fintype.card_fin, Fintype.card_fin]
    have hn₁_eq : (n₁ : ℝ) = 2 * (half : ℝ) := by
      simp only [n₁, half, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    have hhalf_pos : (0 : ℝ) < (half : ℝ) := by
      have : 0 < half := by dsimp [half]; positivity
      exact_mod_cast this
    have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast hn₂_pos_nat
    rw [Nat.cast_mul, hn₁_eq]
    have hval : (half : ℝ) * (n₂ : ℝ) / (2 * (half : ℝ) * (n₂ : ℝ)) = 1 / 2 := by
      field_simp
    rw [hval]
    norm_num
  have hbic : HasBiclique G 16 (gStep 2 16) :=
    recursive_density_bound (b := 2) (α := 62) (β := 62) (r := 16)
      le_rfl le_rfl le_rfl le_rfl hn₁ hn₂ hG_le hdens
  exact ⟨n₁, n₂, G, inferInstance, hn₁, hn₂, hG_lt, hdens, hbic⟩

end Papers.arxiv_2609_40288
