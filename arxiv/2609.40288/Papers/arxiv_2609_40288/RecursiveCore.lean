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
public import Papers.arxiv_2609_40288.RecursiveEstimates

/-!
# Recursive Density Core (Lemma 4.1)

This module formalizes Lemma 4.1 from Section 4 of Yury Person,
*Another proof that the two color bipartite Ramsey number is $O(2^t)$* (`arXiv:2609.40288`),
under standard Lean axioms:

1. **Terminal case $s \le 56$ (`recursive_density_terminal`)**: a single application of
   common-neighbor averaging (`exists_card_commonNeighborsLeft_ge`) together with
   `terminal_common_neighbors_gt` yields an $r$-set in $V_1$ with at least $s = g_b(r)$ common
   neighbors in $V_2$.
2. **Non-terminal step $s \ge 57$ (`recursive_density_step`)**: assuming $G$ has no oriented
   $K_{r,s}$, combines the lower-tail moment bound (`avg_scaledDegreeVar_pow_le`,
   `avg_posPart_one_sub_le`), bad-vertex deletion
   (`bipartiteEdgeDensity_le_inducedBipartite_filter_right`), spine extraction
   (`exists_card_commonNeighborsLeft_ge`, `spine_factor_ge`), inherited degree preservation
   (`inherited_degree_ge`), and class exchange (`swapBipartite`) to produce a smaller
   $K_{s, g_b(s)}$-free bipartite graph with controlled normalized-size loss $\lambda_s < J(s)$.
3. **Descending strong induction (`recursive_density_bound`, `recursive_density_bound_of_ge`)**:
   iterates the step on strictly decreasing targets $r > s > g_b(s) > \cdots$ while tracking
   cumulative losses via `sixty_two_mul_prod_gt_56`, and lifts the result to arbitrary universes
   `{V₁ : Type u} {V₂ : Type v}`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_40288

/-! ### 1. Private Combinatorial Helpers -/

private lemma card_filter_adj_left_eq_degree {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (y : V₂) :
    #(Finset.univ.filter fun x : V₁ ↦ G.Adj (Sum.inl x) (Sum.inr y)) =
      G.degree (Sum.inr y) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ Sum.inl x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [SimpleGraph.mem_neighborFinset]
    exact hx.2.symm
  · intro x₁ _ x₂ _ h
    exact Sum.inl.inj h
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    have hadj := hG hv
    cases v with
    | inl x =>
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hv.symm⟩, rfl⟩
    | inr _ =>
      simp [completeBipartiteGraph_adj] at hadj

private lemma degree_le_inducedBipartite_sdiff_add_card {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (U : Finset V₁) (W : Finset V₂) (y : ↥W) :
    G.degree (Sum.inr y.1) ≤
      (inducedBipartite G (Finset.univ \ U) W).degree (Sum.inr y) + #U := by
  have hind := inducedBipartite_le_completeBipartiteGraph hG (Finset.univ \ U) W
  rw [← card_filter_adj_left_eq_degree hG y.1, ← card_filter_adj_left_eq_degree hind y]
  have hcard_sdiff :
      #(Finset.univ.filter fun x : ↥(Finset.univ \ U) ↦
          (inducedBipartite G (Finset.univ \ U) W).Adj (Sum.inl x) (Sum.inr y)) =
        #((Finset.univ \ U).filter fun x : V₁ ↦ G.Adj (Sum.inl x) (Sum.inr y.1)) := by
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨x.2, (inducedBipartite_adj_inl_inr ..).mp hx.2⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact ⟨⟨x, hx.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inducedBipartite_adj_inl_inr ..).mpr hx.2⟩,
        rfl⟩
  rw [hcard_sdiff]
  have hsub :
      (Finset.univ.filter fun x : V₁ ↦ G.Adj (Sum.inl x) (Sum.inr y.1)) ⊆
        ((Finset.univ \ U).filter fun x : V₁ ↦ G.Adj (Sum.inl x) (Sum.inr y.1)) ∪ U := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_cases hxU : x ∈ U
    · exact Finset.mem_union_right _ hxU
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩, hx.2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma le_card_of_ge_56_mul_b_mul_cube {V₁ : Type*} [Fintype V₁]
    {b : ℝ} {r : ℕ} (hb : 2 ≤ b) (hr : 16 ≤ r)
    (hn₁ : 56 * b * (r : ℝ) ^ 3 ≤ (Fintype.card V₁ : ℝ)) :
    r ≤ Fintype.card V₁ := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have h1 : (r : ℝ) ≤ (r : ℝ) ^ 3 := le_self_pow₀ hr1 (by decide)
  have h2 : (r : ℝ) ^ 3 ≤ 56 * b * (r : ℝ) ^ 3 :=
    le_mul_of_one_le_left (pow_nonneg (by linarith) 3) (by linarith)
  have hle : (r : ℝ) ≤ (Fintype.card V₁ : ℝ) := by linarith
  exact_mod_cast hle

/-! ### 2. Terminal Case $s \le 56$ -/

/-- Terminal case of Lemma 4.1 (`\eqref{eq:terminal}`): when $s = g_b(r) \le 56$,
$\alpha, \beta \ge 56$, $n_1 = \alpha b^s$, $n_2 = \beta b^r$, and
$\mathrm{d}(V_1, V_2) \ge (1 - 2 / r^2) / b$, $G$ contains an oriented $K_{r, s}$. -/
theorem recursive_density_terminal {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj] {b α β : ℝ} {r : ℕ}
    (hb : 2 ≤ b) (hr : 16 ≤ r) (hs : gStep b r ≤ 56)
    (hα : 56 ≤ α) (hβ : 56 ≤ β)
    (hn₁ : (Fintype.card V₁ : ℝ) = α * b ^ gStep b r)
    (hn₂ : (Fintype.card V₂ : ℝ) = β * b ^ r)
    (hG : G ≤ completeBipartiteGraph V₁ V₂)
    (hdens : (1 - 2 / (r : ℝ) ^ 2) / b ≤ bipartiteEdgeDensity G) :
    HasBiclique G r (gStep b r) := by
  have hn₁_ge : 56 * b * (r : ℝ) ^ 3 ≤ (Fintype.card V₁ : ℝ) :=
    n1_ge_56_mul_b_mul_cube hb (by omega) hα hn₁.ge
  have hr_le : r ≤ Fintype.card V₁ := le_card_of_ge_56_mul_b_mul_cube hb hr hn₁_ge
  obtain ⟨U, hU, havg⟩ := exists_card_commonNeighborsLeft_ge hG (by omega : 1 ≤ r) hr_le
  have hgt : (gStep b r : ℝ) - 1 <
      (Fintype.card V₂ : ℝ) *
        posPart (bipartiteEdgeDensity G - ((r : ℝ) - 1) / (Fintype.card V₁ : ℝ)) ^ r :=
    terminal_common_neighbors_gt hb hr hs hα hβ hn₁.ge hn₂.ge hdens
  have hcard_gt : (gStep b r : ℝ) - 1 < (#(commonNeighborsLeft G U) : ℝ) := lt_of_lt_of_le hgt havg
  have hcard_ge : gStep b r ≤ #(commonNeighborsLeft G U) := by
    by_contra hlt
    push Not at hlt
    have hle : #(commonNeighborsLeft G U) + 1 ≤ gStep b r := hlt
    have hle' : (#(commonNeighborsLeft G U) : ℝ) + 1 ≤ (gStep b r : ℝ) := by exact_mod_cast hle
    linarith
  exact (hasBiclique_iff_exists_commonNeighborsLeft_card_ge G r (gStep b r)).mpr
    ⟨U, hU, hcard_ge⟩

/-! ### 3. Non-Terminal Step $s = g_b(r) \ge 57$ -/

private lemma avg_scaledDegreeVar_ge {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj] {b : ℝ} {r : ℕ}
    (hb₀ : 0 < b) (hn₁_pos : (0 : ℝ) < (Fintype.card V₁ : ℝ))
    (hn₂_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ))
    (hG : G ≤ completeBipartiteGraph V₁ V₂)
    (hdens : (1 - 2 / (r : ℝ) ^ 2) / b ≤ bipartiteEdgeDensity G) :
    1 - 2 / (r : ℝ) ^ 2 - b * (r : ℝ) / (Fintype.card V₁ : ℝ) ≤
      (∑ y : V₂, scaledDegreeVar G b r y) / (Fintype.card V₂ : ℝ) := by
  have hpoint : ∀ y : V₂,
      b * ((G.degree (Sum.inr y) : ℝ) - (r : ℝ)) / (Fintype.card V₁ : ℝ) ≤
        scaledDegreeVar G b r y := by
    intro y
    rw [scaledDegreeVar_def]
    refine div_le_div_of_nonneg_right ?_ hn₁_pos.le
    refine mul_le_mul_of_nonneg_left ?_ hb₀.le
    exact le_trans (by linarith) (le_posPart _)
  have hsum_deg : ∑ y : V₂, (G.degree (Sum.inr y) : ℝ) = (#G.edgeFinset : ℝ) := by
    exact_mod_cast SimpleGraph.sum_degree_inr_eq_card_edgeFinset hG
  have hlhs_eq :
      (∑ y : V₂, b * ((G.degree (Sum.inr y) : ℝ) - (r : ℝ)) / (Fintype.card V₁ : ℝ)) /
          (Fintype.card V₂ : ℝ) =
        b * bipartiteEdgeDensity G - b * (r : ℝ) / (Fintype.card V₁ : ℝ) := by
    have h1 :
        ∑ y : V₂, b * ((G.degree (Sum.inr y) : ℝ) - (r : ℝ)) / (Fintype.card V₁ : ℝ) =
          b / (Fintype.card V₁ : ℝ) * ∑ y : V₂, ((G.degree (Sum.inr y) : ℝ) - (r : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    have h2 : ∑ y : V₂, ((G.degree (Sum.inr y) : ℝ) - (r : ℝ)) =
        (#G.edgeFinset : ℝ) - (Fintype.card V₂ : ℝ) * (r : ℝ) := by
      rw [Finset.sum_sub_distrib, hsum_deg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1, h2, bipartiteEdgeDensity_def]
    field_simp [hn₁_pos.ne', hn₂_pos.ne']
  have hbp : 1 - 2 / (r : ℝ) ^ 2 ≤ b * bipartiteEdgeDensity G := by
    have hmul := mul_le_mul_of_nonneg_left hdens hb₀.le
    rwa [mul_div_cancel₀ _ hb₀.ne'] at hmul
  have hsum_le :
      (∑ y : V₂, b * ((G.degree (Sum.inr y) : ℝ) - (r : ℝ)) / (Fintype.card V₁ : ℝ)) /
          (Fintype.card V₂ : ℝ) ≤
        (∑ y : V₂, scaledDegreeVar G b r y) / (Fintype.card V₂ : ℝ) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ hpoint y) hn₂_pos.le
  linarith

private lemma low_tail_bound {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj] {b β : ℝ} {r : ℕ}
    (hb : 2 ≤ b) (hr : 16 ≤ r) (hs : 57 ≤ gStep b r) (hβ : 56 ≤ β)
    (hr_le : r ≤ Fintype.card V₁)
    (hn₁_pos : (0 : ℝ) < (Fintype.card V₁ : ℝ))
    (hn₂ : (Fintype.card V₂ : ℝ) = β * b ^ r)
    (hG : G ≤ completeBipartiteGraph V₁ V₂)
    (hdens : (1 - 2 / (r : ℝ) ^ 2) / b ≤ bipartiteEdgeDensity G)
    (hfree : ¬ HasBiclique G r (gStep b r)) :
    (∑ y : V₂, posPart (1 - scaledDegreeVar G b r y)) / (Fintype.card V₂ : ℝ) ≤
      2 * lossLog (gStep b r) / (r : ℝ) + 2 / (r : ℝ) ^ 2 +
        b * (r : ℝ) / (Fintype.card V₁ : ℝ) := by
  set s := gStep b r with hs_def
  have hb₀ : 0 < b := by linarith
  have hβ₀ : 0 < β := by linarith
  have hr₁ : 1 ≤ r := by omega
  have hn₂_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) := by rw [hn₂]; positivity
  have hV₂_ne : Nonempty V₂ := Fintype.card_pos_iff.mp (by exact_mod_cast hn₂_pos)
  have h2s_lt_r : 2 * (s : ℝ) < (r : ℝ) :=
    (separation_lt_of_gStep_ge_57 hb hr hs_def.symm hs).1
  have hmom0 := avg_scaledDegreeVar_pow_le hG hr₁ hr_le hfree hb₀ hβ₀ hn₂
  have hmom : (∑ y : V₂, (scaledDegreeVar G b r y) ^ r) / (Fintype.card V₂ : ℝ) ≤
      ((s : ℝ) - 1) / 56 := by
    have hsub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    rw [hsub] at hmom0
    have hnonneg : 0 ≤ (s : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
      linarith
    exact hmom0.trans (div_le_div_of_nonneg_left hnonneg (by norm_num) hβ)
  have htail := avg_posPart_one_sub_le (scaledDegreeVar G b r) hr₁
    (fun y ↦ scaledDegreeVar_nonneg G hb₀.le r y) hmom
  have hrpow := rpow_one_add_div_le_one_add_two_lossLog hr hs h2s_lt_r
  have hmean := avg_scaledDegreeVar_ge hb₀ hn₁_pos hn₂_pos hG hdens
  linarith

/-- Non-terminal recursive step of Lemma 4.1 (`\eqref{eq:low-tail}`–`\eqref{eq:one-loss}`):
when $s = g_b(r) \ge 57$ and $G$ contains no oriented $K_{r,s}$, there exist a spine
$U \subseteq V_1$ of size $r - g_b(s)$, a subset $W \subseteq V_2$ of good common neighbors of $U$,
and a step loss $\lambda_s \in [0, J(s))$ such that the class-exchanged residual graph
$G' = \mathrm{swap}(G[(V_1 \setminus U) \dot\cup W])$ is $K_{s, g_b(s)}$-free with density at least
$(1 - 2 / s^2) / b$ and normalized sizes $\alpha', \beta'$ satisfying
$\min\{\alpha', \beta'\} \ge \min\{\alpha, \beta\} (1 - \lambda_s)$. -/
theorem recursive_density_step {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj] {b α β : ℝ} {r : ℕ}
    (hb : 2 ≤ b) (hr : 16 ≤ r) (hs : 57 ≤ gStep b r)
    (hα : 56 ≤ α) (hβ : 56 ≤ β)
    (hn₁ : (Fintype.card V₁ : ℝ) = α * b ^ gStep b r)
    (hn₂ : (Fintype.card V₂ : ℝ) = β * b ^ r)
    (hG : G ≤ completeBipartiteGraph V₁ V₂)
    (hdens : (1 - 2 / (r : ℝ) ^ 2) / b ≤ bipartiteEdgeDensity G)
    (hfree : ¬ HasBiclique G r (gStep b r)) :
    ∃ (U : Finset V₁) (W : Finset V₂) (lam_s : ℝ),
      0 ≤ lam_s ∧ lam_s < lossBoundJ (gStep b r) ∧
      let s := gStep b r
      let k := gStep b s
      let G' := swapBipartite (inducedBipartite G (Finset.univ \ U) W)
      let α' := (#W : ℝ) / b ^ k
      let β' := (#(Finset.univ \ U) : ℝ) / b ^ s
      G' ≤ completeBipartiteGraph ↥W ↥(Finset.univ \ U) ∧
      (1 - 2 / (s : ℝ) ^ 2) / b ≤ bipartiteEdgeDensity G' ∧
      (Fintype.card ↥W : ℝ) = α' * b ^ k ∧
      (Fintype.card ↥(Finset.univ \ U) : ℝ) = β' * b ^ s ∧
      min α β * (1 - lam_s) ≤ min α' β' ∧
      ¬ HasBiclique G' s k := by
  classical
  set s := gStep b r with hs_def
  set k := gStep b s with hk_def
  have hb₀ : 0 < b := by linarith
  have hr₁ : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hn₁_ge : 56 * b * (r : ℝ) ^ 3 ≤ (Fintype.card V₁ : ℝ) :=
    n1_ge_56_mul_b_mul_cube hb hr₁ hα hn₁.ge
  have hn₁_pos : (0 : ℝ) < (Fintype.card V₁ : ℝ) := by
    have : 0 < 56 * b * (r : ℝ) ^ 3 := by positivity
    linarith
  have hn₂_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) := by rw [hn₂]; positivity
  have hr_le : r ≤ Fintype.card V₁ := le_card_of_ge_56_mul_b_mul_cube hb hr hn₁_ge
  have hsep := separation_lt_of_gStep_ge_57 hb hr hs_def.symm hs
  have h2s_lt_r : 2 * (s : ℝ) < (r : ℝ) := hsep.1
  have hk_lt_s : k < s := hsep.2.1
  have hs_lt_r : s < r := gStep_lt_self_of_ge_16 hb hr
  have hk_le_r : k ≤ r := by omega
  have hlow := low_tail_bound hb hr hs hβ hr_le hn₁_pos hn₂ hG hdens hfree
  let bad : Finset V₂ := Finset.univ.filter fun y : V₂ ↦
    (G.degree (Sum.inr y) : ℝ) / (Fintype.card V₁ : ℝ) < (1 - 1 / (s : ℝ) ^ 2) / b
  let good : Finset V₂ := Finset.univ \ bad
  set θ : ℝ := (#bad : ℝ) / (Fintype.card V₂ : ℝ) with hθ_def
  set lam_s : ℝ := θ + 4 / (r : ℝ) with hlam_def
  have hθ₀ : 0 ≤ θ := by positivity
  have hlam₀ : 0 ≤ lam_s := by positivity
  have hbad_posPart : ∀ y ∈ bad, 1 / (s : ℝ) ^ 2 ≤ posPart (1 - scaledDegreeVar G b r y) := by
    intro y hy
    have hdeg_lt : (G.degree (Sum.inr y) : ℝ) / (Fintype.card V₁ : ℝ) <
        (1 - 1 / (s : ℝ) ^ 2) / b := (Finset.mem_filter.mp hy).2
    have hX_le : scaledDegreeVar G b r y ≤
        b * ((G.degree (Sum.inr y) : ℝ) / (Fintype.card V₁ : ℝ)) := by
      rw [scaledDegreeVar_def, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hb₀.le
      refine div_le_div_of_nonneg_right ?_ hn₁_pos.le
      rw [posPart_def]
      exact max_le (by linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr₁]) (Nat.cast_nonneg _)
    have hX_lt : scaledDegreeVar G b r y < 1 - 1 / (s : ℝ) ^ 2 := by
      have hmul := mul_lt_mul_of_pos_left hdeg_lt hb₀
      rw [mul_div_cancel₀ _ hb₀.ne'] at hmul
      exact lt_of_le_of_lt hX_le hmul
    exact le_trans (by linarith) (le_posPart _)
  have hθ_s2 : θ * (1 / (s : ℝ) ^ 2) ≤
      (∑ y : V₂, posPart (1 - scaledDegreeVar G b r y)) / (Fintype.card V₂ : ℝ) := by
    have hsum_bad : (#bad : ℝ) * (1 / (s : ℝ) ^ 2) ≤
        ∑ y : V₂, posPart (1 - scaledDegreeVar G b r y) := by
      calc
        (#bad : ℝ) * (1 / (s : ℝ) ^ 2) = ∑ _y ∈ bad, (1 / (s : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ bad, posPart (1 - scaledDegreeVar G b r y) :=
          Finset.sum_le_sum hbad_posPart
        _ ≤ ∑ y : V₂, posPart (1 - scaledDegreeVar G b r y) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
            fun y _ _ ↦ posPart_nonneg _
    have hdiv := div_le_div_of_nonneg_right hsum_bad hn₂_pos.le
    simpa [hθ_def, mul_div_right_comm] using hdiv
  have hθ_bound : θ ≤ 2 * (s : ℝ) ^ 2 * lossLog s / (r : ℝ) +
      2 * (s : ℝ) ^ 2 / (r : ℝ) ^ 2 + b * (s : ℝ) ^ 2 * (r : ℝ) / (Fintype.card V₁ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (hθ_s2.trans hlow) (sq_nonneg (s : ℝ))
    have hlhs : (s : ℝ) ^ 2 * (θ * (1 / (s : ℝ) ^ 2)) = θ := by
      field_simp [hs_pos.ne']
    have hrhs : (s : ℝ) ^ 2 * (2 * lossLog s / (r : ℝ) + 2 / (r : ℝ) ^ 2 +
        b * (r : ℝ) / (Fintype.card V₁ : ℝ)) =
        2 * (s : ℝ) ^ 2 * lossLog s / (r : ℝ) + 2 * (s : ℝ) ^ 2 / (r : ℝ) ^ 2 +
          b * (s : ℝ) ^ 2 * (r : ℝ) / (Fintype.card V₁ : ℝ) := by ring
    linarith
  have hlam_lt_J : lam_s < lossBoundJ s :=
    (lambda_lt_lossBoundJ hb hr hs_def.symm hs hn₁_ge hθ_bound).2
  have hlam_lt_one : lam_s < 1 := lt_trans hlam_lt_J (lossBoundJ_lt_one hs)
  have hθ_lt_one : θ < 1 := by
    have : 0 < 4 / (r : ℝ) := by positivity
    linarith
  have hcard_good_real : (#good : ℝ) = (1 - θ) * (Fintype.card V₂ : ℝ) := by
    have hcard_eq : #good = Fintype.card V₂ - #bad := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad), Finset.card_univ]
    have hbad_le : #bad ≤ Fintype.card V₂ := Finset.card_le_univ bad
    rw [hcard_eq, Nat.cast_sub hbad_le, hθ_def]
    field_simp [hn₂_pos.ne']
  have hgood_ne : good.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hzero : (#good : ℝ) = 0 := by simp [hemp]
    have hpos : 0 < (1 - θ) * (Fintype.card V₂ : ℝ) := mul_pos (by linarith) hn₂_pos
    linarith
  have hbad_deg : ∀ y : V₂, y ∉ good →
      (G.degree (Sum.inr y) : ℝ) ≤ (1 - 2 / (r : ℝ) ^ 2) / b * (Fintype.card V₁ : ℝ) := by
    intro y hy
    have hy_bad : y ∈ bad := by
      by_contra hnb
      exact hy (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnb⟩)
    have hlt : (G.degree (Sum.inr y) : ℝ) / (Fintype.card V₁ : ℝ) <
        (1 - 1 / (s : ℝ) ^ 2) / b := (Finset.mem_filter.mp hy_bad).2
    have hinv_le : 2 / (r : ℝ) ^ 2 ≤ 1 / (s : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hr_pos) (sq_pos_of_pos hs_pos)]
      have h1 : (2 * (s : ℝ)) ^ 2 < (r : ℝ) ^ 2 :=
        pow_lt_pow_left₀ h2s_lt_r (by positivity) (by decide)
      have hsq : 4 * (s : ℝ) ^ 2 < (r : ℝ) ^ 2 := by linarith
      linarith [sq_nonneg (s : ℝ)]
    have hfrac_le : (1 - 1 / (s : ℝ) ^ 2) / b ≤ (1 - 2 / (r : ℝ) ^ 2) / b :=
      div_le_div_of_nonneg_right (by linarith) hb₀.le
    exact (div_le_iff₀ hn₁_pos).mp (hlt.le.trans hfrac_le)
  have hdens_good :
      (1 - 2 / (r : ℝ) ^ 2) / b ≤ bipartiteEdgeDensity (inducedBipartite G Finset.univ good) :=
    bipartiteEdgeDensity_le_inducedBipartite_filter_right hG hdens hgood_ne hbad_deg
  let Ggood := inducedBipartite G Finset.univ good
  have hGgood : Ggood ≤ completeBipartiteGraph ↥(Finset.univ : Finset V₁) ↥good :=
    inducedBipartite_le_completeBipartiteGraph hG Finset.univ good
  have hrk_pos : 1 ≤ r - k := by omega
  have hrk_le_univ : r - k ≤ Fintype.card ↥(Finset.univ : Finset V₁) := by
    simpa [Fintype.card_coe] using (Nat.sub_le r k).trans hr_le
  obtain ⟨U', hU'card, hU'avg⟩ := exists_card_commonNeighborsLeft_ge hGgood hrk_pos hrk_le_univ
  let U : Finset V₁ := U'.map ⟨Subtype.val, Subtype.val_injective⟩
  let W : Finset V₂ := (commonNeighborsLeft Ggood U').map ⟨Subtype.val, Subtype.val_injective⟩
  have hU_card : #U = r - k := by simp [U, hU'card]
  have hW_card : #W = #(commonNeighborsLeft Ggood U') := by simp [W]
  have hW_sub_good : W ⊆ good := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨y', _, rfl⟩
    exact y'.2
  have hUW : ∀ u ∈ U, ∀ y ∈ W, G.Adj (Sum.inl u) (Sum.inr y) := by
    intro u hu y hy
    rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    exact (inducedBipartite_adj_inl_inr ..).mp ((mem_commonNeighborsLeft.mp hy') u' hu')
  have hspine := spine_factor_ge (k := k) hb hr hn₁_ge hdens_good
  have hcard_univ_eq : (Fintype.card ↥(Finset.univ : Finset V₁) : ℝ) = (Fintype.card V₁ : ℝ) := by
    simp
  have hcard_good_eq : (Fintype.card ↥good : ℝ) = (1 - θ) * (Fintype.card V₂ : ℝ) := by
    rw [Fintype.card_coe, hcard_good_real]
  have hW_ge : (1 - θ) * (Fintype.card V₂ : ℝ) *
      (b ^ (-((r - k : ℕ) : ℝ)) * (1 - 3 / (r : ℝ))) ≤ (#W : ℝ) := by
    rw [hW_card]
    rw [hcard_good_eq, hcard_univ_eq] at hU'avg
    have hmul := mul_le_mul_of_nonneg_left hspine
      (mul_nonneg (by linarith : 0 ≤ 1 - θ) hn₂_pos.le)
    exact hmul.trans hU'avg
  set α' : ℝ := (#W : ℝ) / b ^ k
  set β' : ℝ := (#(Finset.univ \ U) : ℝ) / b ^ s
  have hbk_pos : 0 < b ^ k := pow_pos hb₀ k
  have hbs_pos : 0 < b ^ s := pow_pos hb₀ s
  have hα'_ge : β * (1 - θ) * (1 - 3 / (r : ℝ)) ≤ α' := by
    have hpow_eq : b ^ r * b ^ (-((r - k : ℕ) : ℝ)) = b ^ k := by
      rw [Real.rpow_neg hb₀.le, Real.rpow_natCast]
      have hr_split : b ^ r = b ^ (r - k) * b ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk_le_r]
      rw [hr_split]
      have hne : b ^ (r - k) ≠ 0 := (pow_pos hb₀ (r - k)).ne'
      field_simp [hne]
    have hW_ge' : β * (1 - θ) * (1 - 3 / (r : ℝ)) * b ^ k ≤ (#W : ℝ) := by
      have hrew : (1 - θ) * (Fintype.card V₂ : ℝ) *
          (b ^ (-((r - k : ℕ) : ℝ)) * (1 - 3 / (r : ℝ))) =
          β * (1 - θ) * (1 - 3 / (r : ℝ)) * b ^ k := by
        rw [hn₂]
        calc
          (1 - θ) * (β * b ^ r) * (b ^ (-((r - k : ℕ) : ℝ)) * (1 - 3 / (r : ℝ)))
            = β * (1 - θ) * (1 - 3 / (r : ℝ)) * (b ^ r * b ^ (-((r - k : ℕ) : ℝ))) := by ring
          _ = β * (1 - θ) * (1 - 3 / (r : ℝ)) * b ^ k := by rw [hpow_eq]
      linarith
    exact (le_div_iff₀ hbk_pos).mpr hW_ge'
  have hcard_sdiff_real : (#(Finset.univ \ U) : ℝ) =
      (Fintype.card V₁ : ℝ) - ((r - k : ℕ) : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hU_card,
      Nat.cast_sub ((Nat.sub_le r k).trans hr_le)]
  have hβ'_ge : α * (1 - ((r - k : ℕ) : ℝ) / (Fintype.card V₁ : ℝ)) ≤ β' := by
    have hrew : β' = α * (1 - ((r - k : ℕ) : ℝ) / (Fintype.card V₁ : ℝ)) := by
      dsimp [β']
      rw [hcard_sdiff_real]
      have : (Fintype.card V₁ : ℝ) - ((r - k : ℕ) : ℝ) =
          (Fintype.card V₁ : ℝ) * (1 - ((r - k : ℕ) : ℝ) / (Fintype.card V₁ : ℝ)) := by
        field_simp [hn₁_pos.ne']
      rw [this, hn₁]
      field_simp [hbs_pos.ne']
    exact hrew.ge
  have hmin_ge : min α β * (1 - lam_s) ≤ min α' β' :=
    one_step_loss_ge_of_sub hb hr hθ₀ hθ_lt_one.le (by linarith) (by linarith)
      hn₁_ge hα'_ge hβ'_ge
  let H := inducedBipartite G (Finset.univ \ U) W
  let G' := swapBipartite H
  have hH_bip : H ≤ completeBipartiteGraph ↥(Finset.univ \ U) ↥W :=
    inducedBipartite_le_completeBipartiteGraph hG (Finset.univ \ U) W
  have hG'_bip : G' ≤ completeBipartiteGraph ↥W ↥(Finset.univ \ U) :=
    swapBipartite_le_completeBipartiteGraph hH_bip
  have hW_pos : (0 : ℝ) < (#W : ℝ) := by
    have h13 : 0 < 1 - 3 / (r : ℝ) := by
      have : 3 / (r : ℝ) ≤ 3 / 16 := by
        gcongr
        exact_mod_cast hr
      linarith
    have hprod_pos : 0 < β * (1 - θ) * (1 - 3 / (r : ℝ)) :=
      mul_pos (mul_pos (by linarith : (0 : ℝ) < β) (by linarith : 0 < 1 - θ)) h13
    have hα'_pos : 0 < α' := lt_of_lt_of_le hprod_pos hα'_ge
    have : (#W : ℝ) = α' * b ^ k := (div_mul_cancel₀ _ hbk_pos.ne').symm
    rw [this]
    exact mul_pos hα'_pos hbk_pos
  have hU_sdiff_pos : (0 : ℝ) < (#(Finset.univ \ U) : ℝ) := by
    rw [hcard_sdiff_real]
    have hrk_real : ((r - k : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r k
    have hr1_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr₁
    have hr_le_cube : (r : ℝ) ≤ (r : ℝ) ^ 3 := le_self_pow₀ hr1_real (by decide)
    have hmul_le : (2 : ℝ) * (r : ℝ) ^ 3 ≤ 56 * b * (r : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 56 * b) (pow_nonneg hr_pos.le 3)
    linarith
  have hdens_G' : (1 - 2 / (s : ℝ) ^ 2) / b ≤ bipartiteEdgeDensity G' := by
    rw [bipartiteEdgeDensity_swapBipartite, bipartiteEdgeDensity_def, Fintype.card_coe,
      Fintype.card_coe, le_div_iff₀ (mul_pos hU_sdiff_pos hW_pos)]
    have hedges_H : (#H.edgeFinset : ℝ) = ∑ y : ↥W, (H.degree (Sum.inr y) : ℝ) := by
      exact_mod_cast (SimpleGraph.sum_degree_inr_eq_card_edgeFinset hH_bip).symm
    rw [hedges_H]
    have hdeg_each : ∀ y : ↥W,
        (1 - 2 / (s : ℝ) ^ 2) / b * (#(Finset.univ \ U) : ℝ) ≤ (H.degree (Sum.inr y) : ℝ) := by
      intro y
      have hy_good : y.1 ∈ good := hW_sub_good y.2
      have hy_not_bad : y.1 ∉ bad := (Finset.mem_sdiff.mp hy_good).2
      have hdeg_ge : (1 - 1 / (s : ℝ) ^ 2) * (Fintype.card V₁ : ℝ) / b ≤
          (G.degree (Sum.inr y.1) : ℝ) := by
        have hnot_lt : ¬ (G.degree (Sum.inr y.1) : ℝ) / (Fintype.card V₁ : ℝ) <
            (1 - 1 / (s : ℝ) ^ 2) / b := by
          intro hlt
          exact hy_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        push Not at hnot_lt
        have h1 := (le_div_iff₀ hn₁_pos).mp hnot_lt
        linarith [show (1 - 1 / (s : ℝ) ^ 2) / b * (Fintype.card V₁ : ℝ) =
          (1 - 1 / (s : ℝ) ^ 2) * (Fintype.card V₁ : ℝ) / b by ring]
      have hinh := inherited_degree_ge hb hr (by omega : 1 ≤ s) hs_lt_r.le (Nat.sub_le r k)
        hn₁_ge hdeg_ge
      have hsub_deg : (G.degree (Sum.inr y.1) : ℝ) - ((r - k : ℕ) : ℝ) ≤
          (H.degree (Sum.inr y) : ℝ) := by
        have hnat := degree_le_inducedBipartite_sdiff_add_card hG U W y
        rw [hU_card] at hnat
        have hreal : (G.degree (Sum.inr y.1) : ℝ) ≤
            (H.degree (Sum.inr y) : ℝ) + ((r - k : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      rw [hcard_sdiff_real]
      exact hinh.trans hsub_deg
    calc
      (1 - 2 / (s : ℝ) ^ 2) / b * ((#(Finset.univ \ U) : ℝ) * (#W : ℝ))
        = (#W : ℝ) * ((1 - 2 / (s : ℝ) ^ 2) / b * (#(Finset.univ \ U) : ℝ)) := by ring
      _ = ∑ _y : ↥W, ((1 - 2 / (s : ℝ) ^ 2) / b * (#(Finset.univ \ U) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ∑ y : ↥W, (H.degree (Sum.inr y) : ℝ) :=
        Finset.sum_le_sum fun y _ ↦ hdeg_each y
  have hfree' : ¬ HasBiclique G' s k := by
    intro hbic
    have hbicH : HasBiclique H k s := (hasBiclique_swapBipartite_iff H k s).mp hbic
    have hbicG : HasBiclique G (k + (r - k)) s :=
      hbicH.adjoin_spine_left Finset.sdiff_disjoint hU_card hUW
    rw [Nat.add_sub_of_le hk_le_r] at hbicG
    exact hfree hbicG
  refine ⟨U, W, lam_s, hlam₀, hlam_lt_J, hG'_bip, hdens_G', ?_, ?_, hmin_ge, hfree'⟩
  · rw [Fintype.card_coe]
    exact (div_mul_cancel₀ _ hbk_pos.ne').symm
  · rw [Fintype.card_coe]
    exact (div_mul_cancel₀ _ hbs_pos.ne').symm

/-! ### 4. Descending Strong Induction and Lemma 4.1 -/

private theorem recursive_density_bound_aux.{u} {b : ℝ} (hb : 2 ≤ b) (r : ℕ) :
    ∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
      {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
      {α β : ℝ} (S : Finset ℕ) (lam : ℕ → ℝ),
      16 ≤ r →
      (∀ x ∈ S, 57 ≤ x) →
      (∀ x ∈ S, gStep b r < x) →
      (∀ x ∈ S, 0 ≤ lam x ∧ lam x ≤ lossBoundJ x) →
      62 * ∏ x ∈ S, (1 - lam x) ≤ min α β →
      (Fintype.card V₁ : ℝ) = α * b ^ gStep b r →
      (Fintype.card V₂ : ℝ) = β * b ^ r →
      G ≤ completeBipartiteGraph V₁ V₂ →
      (1 - 2 / (r : ℝ) ^ 2) / b ≤ bipartiteEdgeDensity G →
      HasBiclique G r (gStep b r) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro V₁ V₂ _ _ G _ α β S lam hr hS57 hSgt hlam hmin hn₁ hn₂ hG hdens
    have hprod_gt : (56 : ℝ) < 62 * ∏ x ∈ S, (1 - lam x) :=
      sixty_two_mul_prod_gt_56 S hS57 lam (fun x hx ↦ (hlam x hx).1) (fun x hx ↦ (hlam x hx).2)
    have hα : 56 ≤ α := le_trans (le_trans hprod_gt.le hmin) (min_le_left α β)
    have hβ : 56 ≤ β := le_trans (le_trans hprod_gt.le hmin) (min_le_right α β)
    by_cases hs : gStep b r ≤ 56
    · exact recursive_density_terminal hb hr hs hα hβ hn₁ hn₂ hG hdens
    · push Not at hs
      have hs57 : 57 ≤ gStep b r := hs
      by_contra hfree
      classical
      obtain ⟨U, W, lam_s, hlam_s0, hlam_sJ, hG', hdens', hcardW, hcardU, hmin', hfree'⟩ :=
        recursive_density_step hb hr hs57 hα hβ hn₁ hn₂ hG hdens hfree
      set s := gStep b r with hs_def
      set k := gStep b s with hk_def
      have hs_lt_r : s < r := gStep_lt_self_of_ge_16 hb hr
      have hs16 : 16 ≤ s := by omega
      have hk_lt_s : k < s := gStep_lt_self_of_ge_16 hb hs16
      have hs_notMem : s ∉ S := fun hmem ↦ lt_irrefl s (hSgt s hmem)
      let S' : Finset ℕ := insert s S
      let lam' : ℕ → ℝ := Function.update lam s lam_s
      have hS'57 : ∀ x ∈ S', 57 ≤ x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hs57
        · exact hS57 x hxS
      have hS'gt : ∀ x ∈ S', k < x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hk_lt_s
        · exact lt_trans hk_lt_s (hSgt x hxS)
      have hlam' : ∀ x ∈ S', 0 ≤ lam' x ∧ lam' x ≤ lossBoundJ x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · simpa [lam'] using ⟨hlam_s0, hlam_sJ.le⟩
        · have hne : x ≠ s := (hSgt x hxS).ne'
          simpa [lam', Function.update_of_ne hne] using hlam x hxS
      have hprod_eq : ∏ x ∈ S', (1 - lam' x) = (1 - lam_s) * ∏ x ∈ S, (1 - lam x) := by
        rw [Finset.prod_insert hs_notMem]
        congr 1
        · simp [lam']
        · refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hne : x ≠ s := (hSgt x hx).ne'
          simp [lam', Function.update_of_ne hne]
      have h1lam_nonneg : 0 ≤ 1 - lam_s := by
        linarith [lt_trans hlam_sJ (lossBoundJ_lt_one hs57)]
      have hmin_step : 62 * ∏ x ∈ S', (1 - lam' x) ≤
          min ((#W : ℝ) / b ^ k) ((#(Finset.univ \ U) : ℝ) / b ^ s) := by
        rw [hprod_eq]
        calc
          62 * ((1 - lam_s) * ∏ x ∈ S, (1 - lam x))
            = (62 * ∏ x ∈ S, (1 - lam x)) * (1 - lam_s) := by ring
          _ ≤ min α β * (1 - lam_s) := mul_le_mul_of_nonneg_right hmin h1lam_nonneg
          _ ≤ min ((#W : ℝ) / b ^ k) ((#(Finset.univ \ U) : ℝ) / b ^ s) := hmin'
      exact hfree' (ih s hs_lt_r S' lam' hs16 hS'57 hS'gt hlam' hmin_step hcardW hcardU
        hG' hdens')

/-- Lemma 4.1 (, recursive density statement): for real $b \ge 2$, integer
$r \ge 16$, $s = g_b(r)$, and a bipartite graph $G$ on $V_1 \dot\cup V_2$ with class sizes
$n_1 = \alpha b^s$, $n_2 = \beta b^r$ ($\alpha, \beta \ge 62$) and bipartite edge density at least
$(1 - 2 / r^2) / b$, $G$ contains an oriented $K_{r, s}$ with $r$ vertices in $V_1$ and $s$
vertices in $V_2$. -/
theorem recursive_density_bound.{u, v} {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj] {b α β : ℝ} {r : ℕ}
    (hb : 2 ≤ b) (hr : 16 ≤ r) (hα : 62 ≤ α) (hβ : 62 ≤ β)
    (hn₁ : (Fintype.card V₁ : ℝ) = α * b ^ gStep b r)
    (hn₂ : (Fintype.card V₂ : ℝ) = β * b ^ r)
    (hG : G ≤ completeBipartiteGraph V₁ V₂)
    (hdens : (1 - 2 / (r : ℝ) ^ 2) / b ≤ bipartiteEdgeDensity G) :
    HasBiclique G r (gStep b r) := by
  let e : (ULift.{v} V₁ ⊕ ULift.{u} V₂) ≃ (V₁ ⊕ V₂) := Equiv.sumCongr Equiv.ulift Equiv.ulift
  have hG' : G.comap e ≤ completeBipartiteGraph (ULift.{v} V₁) (ULift.{u} V₂) := by
    rintro (x₁ | y₁) (x₂ | y₂) hadj
    · have := hG hadj; simp [completeBipartiteGraph_adj, e] at this
    · simp [completeBipartiteGraph_adj]
    · simp [completeBipartiteGraph_adj]
    · have := hG hadj; simp [completeBipartiteGraph_adj, e] at this
  have hcard_edges : #(G.comap e).edgeFinset = #G.edgeFinset :=
    SimpleGraph.Iso.card_edgeFinset_eq (G := G.comap e) (G' := G)
      { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hdens' : (1 - 2 / (r : ℝ) ^ 2) / b ≤ bipartiteEdgeDensity (G.comap e) := by
    have heq : bipartiteEdgeDensity (G.comap e) = bipartiteEdgeDensity G := by
      simp only [bipartiteEdgeDensity_def, hcard_edges, Fintype.card_ulift]
    rwa [heq]
  have hn₁' : (Fintype.card (ULift.{v} V₁) : ℝ) = α * b ^ gStep b r := by
    simpa [Fintype.card_ulift] using hn₁
  have hn₂' : (Fintype.card (ULift.{u} V₂) : ℝ) = β * b ^ r := by
    simpa [Fintype.card_ulift] using hn₂
  have hbic' : HasBiclique (G.comap e) r (gStep b r) :=
    recursive_density_bound_aux hb r ∅ (fun _ ↦ 0) hr
      (by simp) (by simp) (by simp) (by simpa using le_min hα hβ) hn₁' hn₂' hG' hdens'
  rw [hasBiclique_iff] at hbic' ⊢
  rcases hbic' with ⟨A, B, hA, hB, hAB⟩
  refine ⟨A.map Equiv.ulift.toEmbedding, B.map Equiv.ulift.toEmbedding,
    by simp [hA], by simp [hB], ?_⟩
  intro a ha b' hb'
  rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
  rcases Finset.mem_map.mp hb' with ⟨b'', hb'', rfl⟩
  exact hAB a' ha' b'' hb''

/-- Inequality-form variant of Lemma 4.1: if
$n_1 \ge 62 b^{g_b(r)}$ and $n_2 \ge 62 b^r$ with bipartite edge density at least
$(1 - 2 / r^2) / b$, then $G$ contains an oriented $K_{r, g_b(r)}$. -/
theorem recursive_density_bound_of_ge.{u, v} {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj] {b : ℝ} {r : ℕ}
    (hb : 2 ≤ b) (hr : 16 ≤ r)
    (hn₁ : 62 * b ^ gStep b r ≤ (Fintype.card V₁ : ℝ))
    (hn₂ : 62 * b ^ r ≤ (Fintype.card V₂ : ℝ))
    (hG : G ≤ completeBipartiteGraph V₁ V₂)
    (hdens : (1 - 2 / (r : ℝ) ^ 2) / b ≤ bipartiteEdgeDensity G) :
    HasBiclique G r (gStep b r) := by
  have hb₀ : 0 < b := by linarith
  have hbs : 0 < b ^ gStep b r := pow_pos hb₀ _
  have hbr : 0 < b ^ r := pow_pos hb₀ _
  exact recursive_density_bound hb hr
    (α := (Fintype.card V₁ : ℝ) / b ^ gStep b r)
    (β := (Fintype.card V₂ : ℝ) / b ^ r)
    ((le_div_iff₀ hbs).mpr hn₁)
    ((le_div_iff₀ hbr).mpr hn₂)
    (div_mul_cancel₀ _ hbs.ne').symm
    (div_mul_cancel₀ _ hbr.ne').symm
    hG hdens

end Papers.arxiv_2609_40288
