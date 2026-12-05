module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11992.Defs

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2606_11992.HittingTimeWindow
import Papers.arxiv_2606_11992.Inequalities
import Papers.arxiv_2606_11992.LongestPath
import Papers.arxiv_2606_11992.RandomModels
import Papers.arxiv_2606_11992.SampledExpander
import Papers.arxiv_2606_11992.SmallPropertiesWindow
import Papers.arxiv_2606_11992.SparseExpander
import Papers.arxiv_2606_11992.TwoFactors
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Tail

/-!
# Sparse Expanders, Spanning Two-Factors, and Almost Two-Factors in `G_{τ_2}`

This module formalizes Lemmas 3.5, 3.9, and 3.4 and Claim 3.10 of arXiv:2606.11992v1 (*On the
hitting time of Hamiltonicity in bipartite Dirac graphs*, Yiting Wang):

1. **Connected sparse expander in `G_{τ_2}`** (Lemma 3.5):
   `sparse_expander_exists` combines the sampled `4`-expander outside `SMALL(G_{τ_2})` with the
   small-vertex neighborhood union and component-merging edges to produce a connected spanning
   `(n/10, 2)`-expander `R ≤ G_{τ_2}` with `e(R) ≤ 3 ξ n log n`.
2. **Dense pairs in `G_{τ_2}`** (Claim 3.10):
   `many_edges_between_large_sets_uniform` and `many_edges_between_large_sets` prove that with
   high probability every pair of subsets `S ⊆ A`, `T ⊆ B` with `|S| ≥ n/10`, `|T| ≥ n/10`, and
   `|S| + |T| > n` spans at least `2 n` edges in `G_{τ_2}`.
3. **Spanning 2-factor in `G_{τ_2}`** (Lemma 3.9):
   `exists_twoFactor_of_expander_of_dense` and `two_factor_exists` verify the Hall-type
   2-factor criterion on `G_{τ_2}` via `(n/10, 2)`-expansion for small subsets and Claim 3.10
   for large subsets.
4. **Connected sparse expander with positive almost 2-factor potential** (Lemma 3.4):
   `sparse_expander_almost_twoFactor_exists` takes the union `R = R₁ ⊔ R₂` of the sparse expander
   `R₁` and the spanning 2-factor `R₂` in `G_{τ_2}`, yielding `0 < L(R)` and
   `e(R) ≤ 4 ξ n log n`.

## Main declarations

* `Papers.«arxiv-2606.11992».sparse_expander_exists`: Lemma 3.5.
* `Papers.«arxiv-2606.11992».many_edges_between_large_sets_uniform`,
  `Papers.«arxiv-2606.11992».many_edges_between_large_sets`: Claim 3.10.
* `Papers.«arxiv-2606.11992».exists_twoFactor_of_expander_of_dense`,
  `Papers.«arxiv-2606.11992».two_factor_exists`: Lemma 3.9.
* `Papers.«arxiv-2606.11992».sparse_expander_almost_twoFactor_exists`: Lemma 3.4.

## Source correspondence

* `arxiv__1_.tex` (Section 3.3, lines 488–495 and 586–622).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

/-- Discrete measurable space on permutations of `edgeFin G`. -/
local instance instMeasurableSpacePermEdgeFinTwoFactor {V : Type*} [Fintype V]
    (G : SimpleGraph V) : MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤

/-! ### 1. Probability Helpers and Lemma 3.5 (`sparse_expander_exists`) -/

section SparseExpanderSection

private lemma whp_eventually_mono {W : ℕ → Type*} [∀ n, Fintype (W n)]
    (G : ∀ n, SimpleGraph (W n)) {E₁ E₂ : ∀ n, Set (Equiv.Perm (edgeFin (G n)))}
    (h1 : Whp (fun n ↦ edgeOrderMeasure (G n)) E₁) (hsub : ∀ᶠ n in atTop, E₁ n ⊆ E₂ n) :
    Whp (fun n ↦ edgeOrderMeasure (G n)) E₂ := by
  have _ := fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n)
  rw [whp_def] at h1 ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [hsub] with _ hn using measureReal_mono hn (measure_ne_top _ _)

private lemma whp_inter_edgeOrder {W : ℕ → Type*} [∀ n, Fintype (W n)]
    (G : ∀ n, SimpleGraph (W n)) {E₁ E₂ : ∀ n, Set (Equiv.Perm (edgeFin (G n)))}
    (h1 : Whp (fun n ↦ edgeOrderMeasure (G n)) E₁)
    (h2 : Whp (fun n ↦ edgeOrderMeasure (G n)) E₂) :
    Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ E₁ n ∩ E₂ n) := by
  have _ := fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n)
  rw [whp_def] at h1 h2 ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n ↦ (edgeOrderMeasure (G n)).real (E₁ n) + (edgeOrderMeasure (G n)).real (E₂ n) - 1)
    (by have h := (h1.add h2).sub_const (1 : ℝ); norm_num at h; exact h) tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  have hadd := measureReal_inter_add_sdiff (μ := edgeOrderMeasure (G n)) (s := E₁ n) (t := E₂ n)
    (Set.toFinite _).measurableSet
  have hdiff : (edgeOrderMeasure (G n)).real (E₁ n \ E₂ n) ≤
      (edgeOrderMeasure (G n)).real (E₂ n)ᶜ :=
    measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
  have hcompl := measureReal_add_measureReal_compl (μ := edgeOrderMeasure (G n)) (s := E₂ n)
    (Set.toFinite _).measurableSet
  rw [probReal_univ] at hcompl
  linarith only [hadd, hdiff, hcompl]

/-- **Lemma 3.5**: For every `ε > 0`, there exists
`ξ₀ > 0` such that for all `ξ ∈ (0, ξ₀)`, with high probability `G_{τ_2}` contains a connected
spanning `(n/10, 2)`-expander `R` with `e(R) ≤ 3 ξ n log n`. -/
theorem sparse_expander_exists {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    ∃ ξ₀ > 0, ∀ ξ ∈ Set.Ioo (0 : ℝ) ξ₀,
      Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
        ∃ R : SimpleGraph (V n),
          R ≤ processGraph (G n) σ (tauTwo (G n) σ) ∧ R.Connected ∧
          IsBipartiteExpander R (A n) (B n) (1 / 10) n ∧
          (edgeCount R : ℝ) ≤ 3 * ξ * (n : ℝ) * Real.log (n : ℝ)}) := by
  obtain ⟨ξ₁, hξ₁, hsampled⟩ := exists_sampled_four_expander G A B hε0 hbal hdirac
  refine sparse_expander_exists_of_sampled G A B hε0 hbal hdirac hξ₁ fun ξ hξ ↦ ?_
  refine whp_eventually_mono G (hsampled ξ hξ) (Eventually.of_forall fun n σ hσ ↦ ?_)
  obtain ⟨G₁, hG₁H, _, hec, hfour⟩ := hσ
  rw [isFourExpanderOutsideSmall_def] at hfour
  exact ⟨G₁, hG₁H, hec, hfour.1, hfour.2⟩

end SparseExpanderSection

/-! ### 2. Claim 3.10: Edges Between Large Subsets in `G_{τ_2}` -/

section ManyEdgesSection

private lemma edgeBetween_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S T : Finset V) : edgeBetween G S T = edgeBetween G T S := by
  ext e
  simp only [mem_edgeBetween_iff]
  refine ⟨fun ⟨he, u, hu, v, hv, hsym⟩ ↦ ⟨he, v, hv, u, hu, hsym.trans Sym2.eq_swap⟩,
    fun ⟨he, v, hv, u, hu, hsym⟩ ↦ ⟨he, u, hu, v, hv, hsym.trans Sym2.eq_swap⟩⟩

private lemma edgeBetween_card_ge_of_dirac_of_half {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B S T : Finset V} {n : ℕ} {ε : ℝ}
    (hbal : IsBalancedBipartite G A B n) (hdirac : HasBipartiteDiracMargin G n ε)
    (hSA : S ⊆ A) (hTB : T ⊆ B) (hT_half : (n : ℝ) / 2 ≤ (#T : ℝ)) :
    (#S : ℝ) * (ε * (n : ℝ)) ≤ (#(edgeBetween G S T) : ℝ) := by
  classical
  have hdisjAB : Disjoint A B := Finset.disjoint_coe.mp hbal.1.disjoint
  let φ : V → Finset (Sym2 V) := fun u ↦ (G.neighborFinset u ∩ T).image fun w ↦ s(u, w)
  have hsub : S.biUnion φ ⊆ edgeBetween G S T := fun e he ↦ by
    obtain ⟨u, huS, heφ⟩ := mem_biUnion.mp he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp heφ
    obtain ⟨hwN, hwT⟩ := mem_inter.mp hw
    exact mem_edgeBetween_iff.mpr ⟨(mem_neighborFinset G u w).mp hwN, u, huS, w, hwT, rfl⟩
  have hdisj_φ : (S : Set V).PairwiseDisjoint φ := fun u₁ hu₁ u₂ hu₂ hne ↦
    Finset.disjoint_left.mpr fun _ he1 he2 ↦ by
      obtain ⟨w₁, hw₁, rfl⟩ := mem_image.mp he1
      obtain ⟨_, _, hsym⟩ := mem_image.mp he2
      have hw₁B : w₁ ∈ B := hTB (mem_inter.mp hw₁).2
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact Finset.disjoint_left.mp hdisjAB (hSA hu₂) hw₁B
  have hφ_lb : ∀ u ∈ S, ε * (n : ℝ) ≤ (#(φ u) : ℝ) := fun u huS ↦ by
    have hinj : Set.InjOn (fun w ↦ s(u, w)) ↑(G.neighborFinset u ∩ T) := fun _ _ _ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hcov_u : G.neighborFinset u ⊆ (G.neighborFinset u ∩ T) ∪ (B \ T) := fun w hw ↦
      if hwT : w ∈ T then mem_union_left _ (mem_inter.mpr ⟨hw, hwT⟩)
      else mem_union_right _ (mem_sdiff.mpr
        ⟨hbal.mem_right_of_adj_left (hSA huS) ((mem_neighborFinset G u w).mp hw), hwT⟩)
    have hdeg_le : deg G u ≤ #(φ u) + #(B \ T) := by
      rw [deg_eq_degree, ← card_neighborFinset_eq_degree, card_image_of_injOn hinj]
      exact (card_le_card hcov_u).trans (card_union_le _ _)
    have hBT : #(B \ T) = n - #T := by rw [card_sdiff_of_subset hTB, hbal.2.2.2]
    have hTn : #T ≤ n := hbal.2.2.2 ▸ card_le_card hTB
    have hdeg_ge : (1 / 2 + ε) * (n : ℝ) ≤ (deg G u : ℝ) :=
      (hasBipartiteDiracMargin_def G n ε ▸ hdirac) u
    have hdeg_r : (deg G u : ℝ) ≤ (#(φ u) : ℝ) + ((n : ℝ) - (#T : ℝ)) := by
      rw [hBT] at hdeg_le
      have hcast : ((#(φ u) + (n - #T) : ℕ) : ℝ) = (#(φ u) : ℝ) + ((n : ℝ) - (#T : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_sub hTn]
      exact (Nat.cast_le.mpr hdeg_le).trans_eq hcast
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hdeg_ge, hdeg_r, hT_half, hn_nn]
  have hsum_le : (#S : ℝ) * (ε * (n : ℝ)) ≤ ∑ u ∈ S, (#(φ u) : ℝ) := by
    have hconst : ∑ _u ∈ S, ε * (n : ℝ) = (#S : ℝ) * (ε * (n : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]
    exact hconst.symm.trans_le (sum_le_sum hφ_lb)
  have hbiU_eq : ∑ u ∈ S, (#(φ u) : ℝ) = (#(S.biUnion φ) : ℝ) := by
    rw [← Nat.cast_sum, card_biUnion hdisj_φ]
  exact hsum_le.trans ((hbiU_eq.le).trans (Nat.cast_le.mpr (card_le_card hsub)))

private lemma edgeBetween_card_ge_of_dirac {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B S T : Finset V} {n : ℕ} {ε : ℝ}
    (hbal : IsBalancedBipartite G A B n) (hdirac : HasBipartiteDiracMargin G n ε) (hε0 : 0 < ε)
    (hSA : S ⊆ A) (hTB : T ⊆ B)
    (hS_ge : (1 / 10) * (n : ℝ) ≤ (#S : ℝ)) (hT_ge : (1 / 10) * (n : ℝ) ≤ (#T : ℝ))
    (hST : n < #S + #T) :
    (1 / 10) * ε * (n : ℝ) ^ 2 ≤ (#(edgeBetween G S T) : ℝ) := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hST_r : (n : ℝ) < (#S : ℝ) + (#T : ℝ) := by exact_mod_cast hST
  by_cases hT_half : (n : ℝ) / 2 ≤ (#T : ℝ)
  · have h1 := edgeBetween_card_ge_of_dirac_of_half hbal hdirac hSA hTB hT_half
    have h2 : ((1 / 10) * (n : ℝ)) * (ε * (n : ℝ)) ≤ (#S : ℝ) * (ε * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hS_ge (mul_nonneg hε0.le hn_nn)
    have heq : ((1 / 10) * (n : ℝ)) * (ε * (n : ℝ)) = (1 / 10) * ε * (n : ℝ) ^ 2 := by ring
    linarith only [h1, h2, heq]
  · push Not at hT_half
    have hS_half : (n : ℝ) / 2 ≤ (#S : ℝ) := by linarith only [hST_r, hT_half]
    have h1 := edgeBetween_card_ge_of_dirac_of_half hbal.symm hdirac hTB hSA hS_half
    rw [edgeBetween_comm G T S] at h1
    have h2 : ((1 / 10) * (n : ℝ)) * (ε * (n : ℝ)) ≤ (#T : ℝ) * (ε * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hT_ge (mul_nonneg hε0.le hn_nn)
    have heq : ((1 / 10) * (n : ℝ)) * (ε * (n : ℝ)) = (1 / 10) * ε * (n : ℝ) ^ 2 := by ring
    linarith only [h1, h2, heq]

private lemma subgraphBinomial_real_card_inter_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : unitInterval) {F : Finset (Sym2 V)} (hFG : F ⊆ edgeFin G) (t : ℕ) :
    (subgraphBinomial G p).real {H : SimpleGraph V | #(edgeFin H ∩ F) ≤ t} =
      (Bin(#F, p)).real (Set.Iic t) := by
  classical
  have : Countable V := inferInstance
  have hFG_set : (F : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he ↦ mem_edgeFin_iff.mp (hFG he)
  rw [subgraphBinomial_def, measureReal_def,
    Measure.map_apply measurable_fromEdgeSet (Set.toFinite _).measurableSet, ← measureReal_def]
  let Ps := F.powerset.filter fun J ↦ #J ≤ t
  let Ev : Finset (Sym2 V) → Set (Set (Sym2 V)) := fun J ↦
    {E | (J : Set (Sym2 V)) ⊆ E ∧ Disjoint ((F \ J : Finset (Sym2 V)) : Set _) E}
  have hEv : ∀ {J}, J ⊆ F → ∀ E, E ∈ Ev J ↔ F.filter (· ∈ E) = J := fun {J} hJF E ↦
    ⟨fun ⟨hJE, hd⟩ ↦ Finset.ext fun e ↦ ⟨fun h ↦ by_contra fun hn ↦ Set.disjoint_left.mp hd
      (mem_sdiff.mpr ⟨(mem_filter.mp h).1, hn⟩) (mem_filter.mp h).2,
      fun h ↦ mem_filter.mpr ⟨hJF h, hJE h⟩⟩,
     fun h ↦ h ▸ ⟨fun _ he ↦ (mem_filter.mp he).2, Set.disjoint_left.mpr fun _ he hE ↦
      (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1, hE⟩)⟩⟩
  have hpre : fromEdgeSet ⁻¹' {H : SimpleGraph V | #(edgeFin H ∩ F) ≤ t} = ⋃ J ∈ Ps, Ev J := by
    ext E
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Ps,
      mem_filter, mem_powerset]
    rw [show edgeFin (fromEdgeSet E) ∩ F = F.filter (· ∈ E) from Finset.ext fun e ↦ by
      simp only [mem_inter, mem_edgeFin_iff, edgeSet_fromEdgeSet, Set.mem_sdiff, mem_filter]
      exact ⟨fun ⟨⟨hE, _⟩, hF⟩ ↦ ⟨hF, hE⟩,
        fun ⟨hF, hE⟩ ↦ ⟨⟨hE, G.not_isDiag_of_mem_edgeSet (hFG_set hF)⟩, hF⟩⟩]
    exact ⟨fun hle ↦ ⟨F.filter (· ∈ E), ⟨filter_subset _ _, hle⟩,
        (hEv (filter_subset _ _) E).mpr rfl⟩,
      fun ⟨J, ⟨hJF, hJt⟩, hE⟩ ↦ (hEv hJF E).mp hE ▸ hJt⟩
  have hdisj : (Ps : Set (Finset (Sym2 V))).PairwiseDisjoint Ev := fun J₁ h₁ J₂ h₂ hne ↦
    Set.disjoint_left.mpr fun E e1 e2 ↦ hne <| ((hEv (mem_powerset.mp (mem_filter.mp h₁).1)
      E).mp e1).symm.trans ((hEv (mem_powerset.mp (mem_filter.mp h₂).1) E).mp e2)
  have _ : IsProbabilityMeasure (setBer(G.edgeSet, p)) := inferInstance
  rw [hpre, measureReal_biUnion_finset hdisj (fun J _ ↦
      (measurableSet_subset_finset J).inter (measurableSet_disjoint_finset (F \ J))),
    binomial_real_Iic_eq_sum #F t p, Nat.range_succ_eq_Iic,
    sum_congr rfl (g := fun J ↦ (p : ℝ) ^ #J * (1 - (p : ℝ)) ^ (#F - #J)) fun J hJ ↦ by
      have hJF := mem_powerset.mp (mem_filter.mp hJ).1
      rw [setBernoulli_real_subset_inter_disjoint_finset p (fun _ he ↦ hFG_set (hJF he))
        (fun _ he ↦ hFG_set (sdiff_subset he)) disjoint_sdiff, card_sdiff_of_subset hJF],
    ← sum_fiberwise_of_maps_to (s := Ps) (t := Iic t) (g := card)
      (fun _ hJ ↦ mem_Iic.mpr (mem_filter.mp hJ).2)]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [show Ps.filter (fun J ↦ #J = k) = F.powersetCard k from Finset.ext fun J ↦ by
      simp only [mem_filter, Ps, mem_powerset, mem_powersetCard]
      exact ⟨fun ⟨⟨hJF, _⟩, hJk⟩ ↦ ⟨hJF, hJk⟩, fun ⟨hJF, hJk⟩ ↦ ⟨⟨hJF, hJk ▸ mem_Iic.mp hk⟩, hJk⟩⟩,
    sum_congr rfl (g := fun _ ↦ (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#F - k))
      fun _ hJ ↦ by rw [(mem_powersetCard.mp hJ).2], sum_const, card_powersetCard, nsmul_eq_mul]
  ring

private def DenseLargePairs {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V) (n : ℕ) (H : SimpleGraph V) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ B,
    (1 / 10) * (n : ℝ) ≤ (#S : ℝ) → (1 / 10) * (n : ℝ) ≤ (#T : ℝ) →
    n < #S + #T → 2 * n ≤ #(edgeBetween H S T)

private lemma denseLargePairs_mono {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Finset V} {n : ℕ} : Monotone (DenseLargePairs A B n) := by
  intro H₁ H₂ h12 h1 S hSA T hTB hS hT hST
  refine (h1 S hSA T hTB hS hT hST).trans (card_le_card fun e he ↦ ?_)
  rw [mem_edgeBetween_iff] at he ⊢
  exact ⟨edgeSet_mono h12 he.1, he.2⟩

private lemma subgraphBinomial_whp_denseLargePairs {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    let mMinus : ℕ → ℕ := fun n ↦
      Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
    let pMinus : ℕ → unitInterval := fun n ↦
      ⟨min ((mMinus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
        Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
    Whp (fun n ↦ subgraphBinomial (G n) (pMinus n))
      (fun n ↦ {H : SimpleGraph (V n) | DenseLargePairs (A n) (B n) n H}) := by
  intro mMinus pMinus
  obtain ⟨hG_pos, hmMinus_le, _⟩ :=
    eventually_edgeBounds_and_window_thresholds G A B hε0 hbal hdirac
  have hp_eq : ∀ᶠ n in atTop, (pMinus n : ℝ) = (mMinus n : ℝ) / (edgeCount (G n) : ℝ) := by
    filter_upwards [hG_pos, hmMinus_le] with n hpos hmle
    exact min_eq_left ((div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr hmle))
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      max 2 (max (160 / (3 * ε)) ((Real.log 4 + 1) / ((3 / 320) * ε))) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (nhds 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have h1_sub : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(n : ℝ))) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_zero
  rw [whp_def]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1_sub tendsto_const_nhds ?_ ?_
  · filter_upwards [hbal, hdirac, hG_pos, hp_eq, hlog_ev, eventually_ge_atTop 8] with
      n hbn hdn hpos hpeq hlog_big hn8
    classical
    have _ := isProbabilityMeasure_subgraphBinomial (G n) (pMinus n)
    have hcompl := measureReal_add_measureReal_compl
      (μ := subgraphBinomial (G n) (pMinus n))
      (s := {H : SimpleGraph (V n) | DenseLargePairs (A n) (B n) n H})
      (Set.toFinite _).measurableSet
    rw [probReal_univ] at hcompl
    suffices hbad : (subgraphBinomial (G n) (pMinus n)).real
        {H : SimpleGraph (V n) | DenseLargePairs (A n) (B n) n H}ᶜ ≤ Real.exp (-(n : ℝ)) by
      linarith only [hcompl, hbad]
    have hlog2 : (2 : ℝ) ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog_big
    have hlog_eps : 160 / (3 * ε) ≤ Real.log (n : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlog_big
    have hlog_four : (Real.log 4 + 1) / ((3 / 320) * ε) ≤ Real.log (n : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlog_big
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn8r : (8 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn8
    have he := (balanced_bipartite_deg_le_and_edges hbn hdn).2.1
    obtain ⟨M, hM⟩ : ∃ M : ℕ, edgeCount (G n) = M := ⟨_, rfl⟩
    obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, mMinus n = m₁ := ⟨_, rfl⟩
    have hlb : (1 / 2) * (n : ℝ) ^ 2 ≤ (M : ℝ) := by rw [← hM]; nlinarith only [he, hε0]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by nlinarith only [hlb, hn8r]
    have hp_lb : (3 / 4) * (Real.log (n : ℝ) / (n : ℝ)) ≤ (pMinus n : ℝ) := by
      have hinv : 1 / (M : ℝ) ≤ (1 / 4) * (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [div_le_iff₀ hM_pos]
        have heq : (1 / 4) * (Real.log (n : ℝ) / (n : ℝ)) * ((1 / 2) * (n : ℝ) ^ 2) =
            (1 / 8) * ((n : ℝ) * Real.log (n : ℝ)) := by field_simp [hn_pos.ne']; ring
        have hnn : 0 ≤ (1 / 4) * (Real.log (n : ℝ) / (n : ℝ)) := by positivity
        nlinarith only [hlb, heq, hnn, hlog2, hn8r]
      have hm1_lb : (Real.log (n : ℝ) / (n : ℝ)) * (M : ℝ) - 1 ≤ (m₁ : ℝ) := by
        have hfl := (Nat.sub_one_lt_floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))).le
        have hm1_eq : Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) = m₁ := hm₁
        rwa [hm1_eq, hM] at hfl
      have hd1 : (Real.log (n : ℝ) / (n : ℝ)) - 1 / (M : ℝ) ≤ (m₁ : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos, sub_mul, one_div_mul_cancel hM_pos.ne']
        exact hm1_lb
      rw [hpeq, hm₁, hM]
      linarith only [hd1, hinv]
    obtain ⟨Pairs, hPairs⟩ : ∃ Pairs : Finset (Finset (V n) × Finset (V n)),
        (((A n).powerset ×ˢ (B n).powerset).filter fun P ↦
          (1 / 10) * (n : ℝ) ≤ (#P.1 : ℝ) ∧ (1 / 10) * (n : ℝ) ≤ (#P.2 : ℝ) ∧
          n < #P.1 + #P.2) = Pairs := ⟨_, rfl⟩
    have hcov : {H : SimpleGraph (V n) | DenseLargePairs (A n) (B n) n H}ᶜ ⊆
        ⋃ P ∈ Pairs, {H : SimpleGraph (V n) |
          (#(edgeFin H ∩ edgeBetween (G n) P.1 P.2) : ℝ) < 2 * (n : ℝ)} := by
      intro H hbadH
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, DenseLargePairs] at hbadH
      push Not at hbadH
      obtain ⟨S, hSA, T, hTB, hS_ge, hT_ge, hST, hlt⟩ := hbadH
      refine Set.mem_iUnion₂.mpr ⟨(S, T), hPairs ▸ mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_powerset.mpr hSA, mem_powerset.mpr hTB⟩, hS_ge, hT_ge, hST⟩, ?_⟩
      have hcard_le : #(edgeFin H ∩ edgeBetween (G n) S T) ≤ #(edgeBetween H S T) := by
        refine card_le_card fun e he ↦ ?_
        rw [mem_edgeBetween_iff]
        exact ⟨mem_edgeFin_iff.mp (mem_inter.mp he).1,
          (mem_edgeBetween_iff.mp (mem_inter.mp he).2).2⟩
      exact_mod_cast hcard_le.trans_lt hlt
    refine (measureReal_mono hcov (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (sum_le_sum (g := fun _ ↦
        Real.exp (-(3 / 320) * ε * (n : ℝ) * Real.log (n : ℝ))) fun P hP ↦ ?_).trans ?_
    · obtain ⟨hprod, hS_ge, hT_ge, hST⟩ := mem_filter.mp (hPairs.symm ▸ hP)
      have hSA := mem_powerset.mp (mem_product.mp hprod).1
      have hTB := mem_powerset.mp (mem_product.mp hprod).2
      obtain ⟨F, hF⟩ : ∃ F : Finset (Sym2 (V n)), edgeBetween (G n) P.1 P.2 = F := ⟨_, rfl⟩
      rw [hF]
      have hFG : F ⊆ edgeFin (G n) := by rw [← hF, edgeBetween_def]; exact filter_subset _ _
      have hF_lb : (1 / 10) * ε * (n : ℝ) ^ 2 ≤ (#F : ℝ) := by
        rw [← hF]
        exact edgeBetween_card_ge_of_dirac hbn hdn hε0 hSA hTB hS_ge hT_ge hST
      let μF : ℝ := (#F : ℝ) * (pMinus n : ℝ)
      have hμ_lb : (3 / 40) * ε * (n : ℝ) * Real.log (n : ℝ) ≤ μF := by
        have hmul := mul_le_mul hF_lb hp_lb (by positivity) (by positivity)
        have hsim : ((1 / 10) * ε * (n : ℝ) ^ 2) * ((3 / 4) * (Real.log (n : ℝ) / (n : ℝ))) =
            (3 / 40) * ε * (n : ℝ) * Real.log (n : ℝ) := by
          field_simp [hn_pos.ne']
          ring
        exact hsim ▸ hmul
      have h4n_le : 4 * (n : ℝ) ≤ μF := by
        have h160 : 160 ≤ Real.log (n : ℝ) * (3 * ε) :=
          (div_le_iff₀ (by positivity)).mp hlog_eps
        have h4 : 4 ≤ (3 / 40) * ε * Real.log (n : ℝ) := by linarith only [h160]
        have h4n := mul_le_mul_of_nonneg_right h4 hn_pos.le
        have heq : (3 / 40) * ε * Real.log (n : ℝ) * (n : ℝ) =
            (3 / 40) * ε * (n : ℝ) * Real.log (n : ℝ) := by ring
        linarith only [h4n, heq, hμ_lb]
      let t : ℕ := Nat.floor ((1 - 1 / 2) * μF)
      have hsub_t : {H : SimpleGraph (V n) | (#(edgeFin H ∩ F) : ℝ) < 2 * (n : ℝ)} ⊆
          {H : SimpleGraph (V n) | #(edgeFin H ∩ F) ≤ t} := fun H hH ↦
        Nat.le_floor (by linarith only [Set.mem_ofPred_eq.mp hH, h4n_le])
      refine (measureReal_mono hsub_t (measure_ne_top _ _)).trans ?_
      rw [subgraphBinomial_real_card_inter_le (G n) (pMinus n) hFG t,
        show (Set.Iic t : Set ℕ) = {k : ℕ | (k : ℝ) ≤ (1 - 1 / 2) * μF} from
          Set.ext fun _ ↦ Nat.le_floor_iff (by positivity)]
      exact (binomial_chernoff_lower #F (pMinus n) (by norm_num)).trans
        (Real.exp_le_exp.mpr (by linarith only [hμ_lb]))
    · rw [sum_const, nsmul_eq_mul]
      have hcard_le : (#Pairs : ℝ) ≤ (4 : ℝ) ^ n := by
        have hc : #Pairs ≤ #((A n).powerset ×ˢ (B n).powerset) :=
          hPairs ▸ card_filter_le _ _
        rw [card_product, card_powerset, card_powerset, hbn.2.2.1, hbn.2.2.2, ← mul_pow] at hc
        exact_mod_cast hc
      have h4_eq : (4 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 4) := by
        calc
          (4 : ℝ) ^ n = (Real.exp (Real.log 4)) ^ n := by rw [Real.exp_log (by norm_num)]
          _ = Real.exp ((n : ℝ) * Real.log 4) := (Real.exp_nat_mul _ _).symm
      calc
        (#Pairs : ℝ) * Real.exp (-(3 / 320) * ε * (n : ℝ) * Real.log (n : ℝ))
            ≤ (4 : ℝ) ^ n * Real.exp (-(3 / 320) * ε * (n : ℝ) * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_le (Real.exp_nonneg _)
        _ = Real.exp ((n : ℝ) * Real.log 4 + -(3 / 320) * ε * (n : ℝ) * Real.log (n : ℝ)) := by
              rw [h4_eq, ← Real.exp_add]
        _ ≤ Real.exp (-(n : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have h1 : Real.log 4 + 1 ≤ Real.log (n : ℝ) * ((3 / 320) * ε) :=
                (div_le_iff₀ (by positivity : (0 : ℝ) < (3 / 320) * ε)).mp hlog_four
              have h2 : (n : ℝ) * (Real.log 4 + 1) ≤
                  (n : ℝ) * (Real.log (n : ℝ) * ((3 / 320) * ε)) :=
                mul_le_mul_of_nonneg_left h1 hn_pos.le
              linarith only [h2]
  · filter_upwards with n
    have _ := isProbabilityMeasure_subgraphBinomial (G n) (pMinus n)
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

/-- **Claim 3.10 (uniform version)**: For a balanced bipartite graph
sequence `G_n` with `δ(G_n) ≥ (1/2 + ε) n` (`ε > 0`), with high probability every pair of subsets
`S ⊆ A_n`, `T ⊆ B_n` with `|S| ≥ n / 10`, `|T| ≥ n / 10`, and `|S| + |T| > n` satisfies
`e_{G_{τ_2}}(S, T) ≥ 2 n`. -/
theorem many_edges_between_large_sets_uniform {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
      ∀ S ⊆ A n, ∀ T ⊆ B n,
        (1 / 10) * (n : ℝ) ≤ (#S : ℝ) → (1 / 10) * (n : ℝ) ≤ (#T : ℝ) →
        n < #S + #T →
        2 * n ≤ #(edgeBetween (processGraph (G n) σ (tauTwo (G n) σ)) S T)}) := by
  let mMinus : ℕ → ℕ := fun n ↦
    Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
  let pMinus : ℕ → unitInterval := fun n ↦
    ⟨min ((mMinus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
      Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
  obtain ⟨hG_pos, hmMinus_le, _⟩ :=
    eventually_edgeBounds_and_window_thresholds G A B hε0 hbal hdirac
  have hp_eq : ∀ᶠ n in atTop, (pMinus n : ℝ) = (mMinus n : ℝ) / (edgeCount (G n) : ℝ) := by
    filter_upwards [hG_pos, hmMinus_le] with n hpos hmle
    exact min_eq_left ((div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr hmle))
  exact whp_processGraph_tauTwo_of_monotone G pMinus mMinus
    (fun n ↦ DenseLargePairs (A n) (B n) n)
    (fun _ ↦ denseLargePairs_mono)
    hG_pos hmMinus_le hp_eq
    (whp_eventually_mono G (hitting_time_window_nat G A B hε0 hbal hdirac)
      (Eventually.of_forall fun _ _ h ↦ h.1))
    (subgraphBinomial_whp_denseLargePairs G A B hε0 hbal hdirac)

/-- **Claim 3.10**: For a balanced bipartite graph sequence `G_n` with
`δ(G_n) ≥ (1/2 + ε) n` (`ε > 0`) and subsets `S_n ⊆ A_n`, `T_n ⊆ B_n` with `|S_n| ≥ n / 10`,
`|T_n| ≥ n / 10`, and `|S_n| + |T_n| > n`, with high probability `e_{G_{τ_2}}(S_n, T_n) ≥ 2 n`. -/
theorem many_edges_between_large_sets {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, SimpleGraph (V n)) (A B S T : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε)
    (hSA : ∀ᶠ n in atTop, S n ⊆ A n) (hTB : ∀ᶠ n in atTop, T n ⊆ B n)
    (hS_ge : ∀ᶠ n : ℕ in atTop, (1 / 10) * (n : ℝ) ≤ (#(S n) : ℝ))
    (hT_ge : ∀ᶠ n : ℕ in atTop, (1 / 10) * (n : ℝ) ≤ (#(T n) : ℝ))
    (hST : ∀ᶠ n in atTop, n < #(S n) + #(T n)) :
    Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
      2 * n ≤ #(edgeBetween (processGraph (G n) σ (tauTwo (G n) σ)) (S n) (T n))}) := by
  refine whp_eventually_mono G (many_edges_between_large_sets_uniform G A B hε0 hbal hdirac) ?_
  filter_upwards [hSA, hTB, hS_ge, hT_ge, hST] with n hSAn hTBn hSgen hTgen hSTn σ hunif
  exact hunif (S n) hSAn (T n) hTBn hSgen hTgen hSTn

end ManyEdgesSection

/-! ### 3. Lemma 3.9: Existence of a Spanning 2-Factor in `G_{τ_2}` -/

section TwoFactorExistenceSection

private lemma isBalancedBipartite_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) (hHG : H ≤ G) : IsBalancedBipartite H A B n := by
  rw [isBalancedBipartite_def] at hbal ⊢
  exact ⟨⟨hbal.1.disjoint, fun _ _ hadj ↦ hbal.1.mem_of_adj (hHG hadj)⟩, hbal.2⟩

private lemma extNeighbors_mono_graph {V : Type*} [Fintype V] [DecidableEq V]
    {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) (S : Finset V) :
    extNeighbors H₁ S ⊆ extNeighbors H₂ S := fun _ hv ↦ by
  rw [mem_extNeighbors_iff] at hv ⊢
  exact ⟨hv.1, hv.2.choose, hv.2.choose_spec.1, h hv.2.choose_spec.2⟩

private lemma isBipartiteExpander_mono {V : Type*} [Fintype V] [DecidableEq V]
    {H₁ H₂ : SimpleGraph V} {A B : Finset V} {α : ℝ} {n : ℕ}
    (h : H₁ ≤ H₂) (hexp : IsBipartiteExpander H₁ A B α n) : IsBipartiteExpander H₂ A B α n := by
  rw [isBipartiteExpander_def] at hexp ⊢
  exact ⟨fun X hXA hX ↦ (hexp.1 X hXA hX).trans (card_le_card (extNeighbors_mono_graph h X)),
    fun Y hYB hY ↦ (hexp.2 Y hYB hY).trans (card_le_card (extNeighbors_mono_graph h Y))⟩

/-- Deterministic Hall-type criterion for Lemma 3.9: any balanced bipartite `(n / 10, 2)`-expander
`H` with parts `(A, B)` of size `n` in which every pair `S ⊆ A`, `T ⊆ B` with `|S| ≥ n / 10`,
`|T| ≥ n / 10`, and `|S| + |T| > n` spans at least `2 n` edges contains a spanning 2-factor. -/
theorem exists_twoFactor_of_expander_of_dense {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite H A B n)
    (hexp : IsBipartiteExpander H A B (1 / 10) n)
    (hdense : ∀ S ⊆ A, ∀ T ⊆ B,
      (1 / 10) * (n : ℝ) ≤ (#S : ℝ) → (1 / 10) * (n : ℝ) ≤ (#T : ℝ) →
      n < #S + #T → 2 * n ≤ #(edgeBetween H S T)) :
    ∃ F ≤ H, IsTwoFactor F := by
  classical
  rw [exists_twoFactor_iff_hall_left_real hbal]
  intro S hSA
  by_contra hlt
  push Not at hlt
  let Tb := multiNeighborsTo H B S
  let Ts := singleNeighborsTo H B S
  let T' := B \ Tb
  have hlt' : (#Tb : ℝ) + (#Ts : ℝ) / 2 < (#S : ℝ) := hlt
  have hTbB : Tb ⊆ B := fun b hb ↦ (mem_multiNeighborsTo_iff.mp hb).1
  have hTsB : Ts ⊆ B := fun b hb ↦ (mem_singleNeighborsTo_iff.mp hb).1
  have hdisj_b : Disjoint Tb Ts := Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
    have h2 := (mem_multiNeighborsTo_iff.mp hb1).2
    have h1 := (mem_singleNeighborsTo_iff.mp hb2).2
    omega
  have h2 : 2 * (#Tb : ℝ) + (#Ts : ℝ) < 2 * (#S : ℝ) := by linarith only [hlt']
  have hnat : 2 * #Tb + #Ts < 2 * #S := by exact_mod_cast h2
  let r : ℕ := #S - #Tb
  have hr_pos : 1 ≤ r := by omega
  have hTs_lt_2r : #Ts < 2 * r := by omega
  have hT'_card : #T' = n - #Tb := by rw [card_sdiff_of_subset hTbB, hbal.2.2.2]
  have hTb_le_n : #Tb ≤ n := hbal.2.2.2 ▸ card_le_card hTbB
  have hS_le_n : #S ≤ n := hbal.2.2.1 ▸ card_le_card hSA
  have hr_le_T' : r ≤ #T' := by omega
  have hr_le_n : r ≤ n := by omega
  have hST'_gt : n < #S + #T' := by omega
  have heb_le_Ts : #(edgeBetween H S T') ≤ #Ts := by
    let ψ : V → Finset (Sym2 V) := fun b ↦ (S.filter fun u ↦ H.Adj u b).image fun u ↦ s(u, b)
    have hsub : edgeBetween H S T' ⊆ T'.biUnion ψ := fun e he ↦ by
      obtain ⟨heH, u, huS, b, hbT', rfl⟩ := mem_edgeBetween_iff.mp he
      exact mem_biUnion.mpr ⟨b, hbT', mem_image.mpr ⟨u, mem_filter.mpr ⟨huS, heH⟩, rfl⟩⟩
    have hψ_le : ∀ b ∈ T', #(ψ b) ≤ if b ∈ Ts then 1 else 0 := fun b hbT' ↦ by
      split_ifs with hbTs
      · exact card_image_le.trans (mem_singleNeighborsTo_iff.mp hbTs).2.le
      · have hbB : b ∈ B := sdiff_subset hbT'
        have hnot2 : ¬ (2 ≤ #(S.filter fun u ↦ H.Adj u b)) := fun h2 ↦
          (mem_sdiff.mp hbT').2 (mem_multiNeighborsTo_iff.mpr ⟨hbB, h2⟩)
        have hnot1 : ¬ (#(S.filter fun u ↦ H.Adj u b) = 1) := fun h1 ↦
          hbTs (mem_singleNeighborsTo_iff.mpr ⟨hbB, h1⟩)
        have h0 : #(S.filter fun u ↦ H.Adj u b) = 0 := by omega
        exact card_image_le.trans (by omega)
    calc
      #(edgeBetween H S T') ≤ #(T'.biUnion ψ) := card_le_card hsub
      _ ≤ ∑ b ∈ T', #(ψ b) := card_biUnion_le
      _ ≤ ∑ b ∈ T', (if b ∈ Ts then 1 else 0) := sum_le_sum hψ_le
      _ = #(T'.filter (· ∈ Ts)) := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ ≤ #Ts := card_le_card fun _ hb ↦ (mem_filter.mp hb).2
  by_cases hS_small : (#S : ℝ) ≤ (1 / 10) * (n : ℝ)
  · have hexpS : 2 * #S ≤ #(extNeighbors H S) :=
      (isBipartiteExpander_def H A B (1 / 10) n ▸ hexp).1 S hSA hS_small
    have hsubN : extNeighbors H S ⊆ Tb ∪ Ts := fun w hw ↦ by
      obtain ⟨_, u, huS, hadj⟩ := mem_extNeighbors_iff.mp hw
      have hwB : w ∈ B := hbal.mem_right_of_adj_left (hSA huS) hadj
      have hpos : 1 ≤ #(S.filter fun x ↦ H.Adj x w) :=
        card_pos.mpr ⟨u, mem_filter.mpr ⟨huS, hadj⟩⟩
      by_cases h2 : 2 ≤ #(S.filter fun x ↦ H.Adj x w)
      · exact mem_union_left _ (mem_multiNeighborsTo_iff.mpr ⟨hwB, h2⟩)
      · exact mem_union_right _ (mem_singleNeighborsTo_iff.mpr ⟨hwB, by omega⟩)
    have hN_le : #(extNeighbors H S) ≤ #Tb + #Ts :=
      (card_le_card hsubN).trans_eq (card_union_of_disjoint hdisj_b)
    omega
  · push Not at hS_small
    by_cases hT'_small : (#T' : ℝ) ≤ (1 / 10) * (n : ℝ)
    · have hexpT' : 2 * #T' ≤ #(extNeighbors H T') :=
        (isBipartiteExpander_def H A B (1 / 10) n ▸ hexp).2 T' sdiff_subset hT'_small
      have hNT'_sub : extNeighbors H T' ⊆ A := fun a ha ↦ by
        obtain ⟨_, b, hbT', hadj⟩ := mem_extNeighbors_iff.mp ha
        exact hbal.mem_left_of_adj_right (sdiff_subset hbT') hadj.symm
      have hsplit : #(extNeighbors H T' ∩ S) + #(extNeighbors H T' \ S) = #(extNeighbors H T') :=
        card_inter_add_card_sdiff (extNeighbors H T') S
      have hsdiff_le : #(extNeighbors H T' \ S) ≤ n - #S := by
        have hsubA : extNeighbors H T' \ S ⊆ A \ S := sdiff_subset_sdiff hNT'_sub Subset.rfl
        exact (card_le_card hsubA).trans_eq (by rw [card_sdiff_of_subset hSA, hbal.2.2.1])
      have h2r_le_inter : 2 * r ≤ #(extNeighbors H T' ∩ S) := by omega
      have hdisjAB : Disjoint A B := Finset.disjoint_coe.mp hbal.1.disjoint
      let f : V → Sym2 V := fun a ↦
        if h : ∃ b ∈ T', H.Adj a b then s(a, Classical.choose h) else s(a, a)
      have hf_maps : (extNeighbors H T' ∩ S).image f ⊆ edgeBetween H S T' := fun e he ↦ by
        obtain ⟨a, ha, rfl⟩ := mem_image.mp he
        obtain ⟨haN, haS⟩ := mem_inter.mp ha
        obtain ⟨_, b, hbT', hadj⟩ := mem_extNeighbors_iff.mp haN
        have hex : ∃ b' ∈ T', H.Adj a b' := ⟨b, hbT', hadj.symm⟩
        dsimp only [f]
        split_ifs
        exact mem_edgeBetween_iff.mpr
          ⟨(Classical.choose_spec hex).2, a, haS, Classical.choose hex,
            (Classical.choose_spec hex).1, rfl⟩
      have hf_inj : Set.InjOn f ↑(extNeighbors H T' ∩ S) := fun a₁ ha₁ a₂ ha₂ heq ↦ by
        obtain ⟨ha₁N, ha₁S⟩ := mem_inter.mp (mem_coe.mp ha₁)
        obtain ⟨ha₂N, ha₂S⟩ := mem_inter.mp (mem_coe.mp ha₂)
        obtain ⟨_, b₁, hb₁T', hadj₁⟩ := mem_extNeighbors_iff.mp ha₁N
        obtain ⟨_, b₂, hb₂T', hadj₂⟩ := mem_extNeighbors_iff.mp ha₂N
        have hex₁ : ∃ b ∈ T', H.Adj a₁ b := ⟨b₁, hb₁T', hadj₁.symm⟩
        have hex₂ : ∃ b ∈ T', H.Adj a₂ b := ⟨b₂, hb₂T', hadj₂.symm⟩
        dsimp only [f] at heq
        split_ifs at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · exfalso
          exact Finset.disjoint_left.mp hdisjAB (hSA ha₁S)
            (sdiff_subset (Classical.choose_spec hex₂).1)
      have hinter_le_eb : #(extNeighbors H T' ∩ S) ≤ #(edgeBetween H S T') := by
        rw [← card_image_of_injOn hf_inj]
        exact card_le_card hf_maps
      omega
    · push Not at hT'_small
      have h2n : 2 * n ≤ #(edgeBetween H S T') :=
        hdense S hSA T' sdiff_subset hS_small.le hT'_small.le hST'_gt
      omega

/-- **Lemma 3.9**: For a balanced bipartite graph sequence `G_n`
with `δ(G_n) ≥ (1/2 + ε) n` (`ε > 0`), with high probability `G_{τ_2}` contains a spanning
2-factor. -/
theorem two_factor_exists {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
      ∃ F ≤ processGraph (G n) σ (tauTwo (G n) σ), IsTwoFactor F}) := by
  obtain ⟨ξ₀, hξ₀, hexp_all⟩ := sparse_expander_exists G A B hε0 hbal hdirac
  have hexp_whp := hexp_all (ξ₀ / 2) ⟨half_pos hξ₀, half_lt_self hξ₀⟩
  have hdense_whp := many_edges_between_large_sets_uniform G A B hε0 hbal hdirac
  refine whp_eventually_mono G (whp_inter_edgeOrder G hexp_whp hdense_whp) ?_
  filter_upwards [hbal] with n hbn σ ⟨⟨R, hRH, _, hexpR, _⟩, hdenseH⟩
  have hbalH : IsBalancedBipartite (processGraph (G n) σ (tauTwo (G n) σ)) (A n) (B n) n :=
    isBalancedBipartite_mono hbn (processGraph_le (G n) σ (tauTwo (G n) σ))
  exact exists_twoFactor_of_expander_of_dense hbalH (isBipartiteExpander_mono hRH hexpR) hdenseH

end TwoFactorExistenceSection

/-! ### 4. Lemma 3.4: Connected Sparse Expander with Positive Almost 2-Factor Potential -/

section SparseExpanderAlmostTwoFactorSection

private lemma edgeCount_sup_le {V : Type*} [Fintype V] (H₁ H₂ : SimpleGraph V) :
    edgeCount (H₁ ⊔ H₂) ≤ edgeCount H₁ + edgeCount H₂ := by
  classical
  rw [edgeCount_def, edgeCount_def, edgeCount_def]
  refine (card_le_card fun e he ↦ ?_).trans (card_union_le _ _)
  induction e using Sym2.ind with | _ u v =>
  rw [mem_union, mem_edgeFin_iff, mem_edgeFin_iff]
  rwa [mem_edgeFin_iff, mem_edgeSet, SimpleGraph.sup_adj] at he

private lemma edgeCount_eq_two_mul_of_isTwoFactor {V : Type*} [Fintype V]
    {F : SimpleGraph V} (hF : IsTwoFactor F) :
    2 * edgeCount F = 2 * Fintype.card V := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges F
  have hdeg : ∑ v : V, F.degree v = ∑ _v : V, 2 :=
    Finset.sum_congr rfl fun v _ ↦ by rw [← deg_eq_degree]; exact hF v
  rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    ← edgeFin_eq_edgeFinset, ← edgeCount_def] at hsum
  exact hsum.symm

private lemma pos_almostTwoFactorPotential_of_isTwoFactor {V : Type*} [Fintype V]
    [Nonempty V] {F : SimpleGraph V} (hF : IsTwoFactor F) :
    0 < almostTwoFactorPotential F := by
  classical
  rw [almostTwoFactorPotential_def]
  split_ifs
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let C₀ := F.connectedComponentMk v₀
  have hdeg2 : F.degree v₀ = 2 := by rw [← deg_eq_degree]; exact hF v₀
  have hpos : 0 < #(F.neighborFinset v₀) := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2]
    omega
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
  have hadj : F.Adj v₀ w₀ := (SimpleGraph.mem_neighborFinset F v₀ w₀).mp hw₀
  have he₀ : s(v₀, w₀) ∈ (edgeFin F).filter fun e ↦
      ∀ v ∈ e, F.connectedComponentMk v = C₀ := by
    refine Finset.mem_filter.mpr ⟨mem_edgeFin_iff.mpr hadj, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · rfl
    · exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm
  have hcomp_pos : 0 < componentEdgeCount F C₀ := by
    rw [componentEdgeCount_def]
    exact Finset.card_pos.mpr ⟨s(v₀, w₀), he₀⟩
  exact hcomp_pos.trans_le (Finset.le_sup (Finset.mem_univ C₀))

/-- **Lemma 3.4**: For every `ε > 0`,
there exists `ξ₀ > 0` such that for all `ξ ∈ (0, ξ₀)`, with high probability `G_{τ_2}` contains
a connected spanning `(n/10, 2)`-expander `R` with `0 < L(R)` and `e(R) ≤ 4 ξ n log n`. -/
theorem sparse_expander_almost_twoFactor_exists {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    ∃ ξ₀ > 0, ∀ ξ ∈ Set.Ioo (0 : ℝ) ξ₀,
      Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
        ∃ R : SimpleGraph (V n),
          R ≤ processGraph (G n) σ (tauTwo (G n) σ) ∧ R.Connected ∧
          IsBipartiteExpander R (A n) (B n) (1 / 10) n ∧
          0 < maxAlmostTwoFactorPotential R ∧
          (edgeCount R : ℝ) ≤ 4 * ξ * (n : ℝ) * Real.log (n : ℝ)}) := by
  obtain ⟨ξ₀, hξ₀, hexp_all⟩ := sparse_expander_exists G A B hε0 hbal hdirac
  have htwo := two_factor_exists G A B hε0 hbal hdirac
  refine ⟨ξ₀, hξ₀, fun ξ hξ ↦ ?_⟩
  have hlog_ev : ∀ᶠ n : ℕ in atTop, 2 / ξ ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 / ξ)
  refine whp_eventually_mono G (whp_inter_edgeOrder G (hexp_all ξ hξ) htwo) ?_
  filter_upwards [hbal, hlog_ev] with n hbn hlog σ
    ⟨⟨R₁, hR₁H, hconn₁, hexp₁, hec₁⟩, ⟨R₂, hR₂H, htwo₂⟩⟩
  let R := R₁ ⊔ R₂
  have _ : Nonempty (V n) := hconn₁.nonempty
  have hconnR : R.Connected := ⟨fun u v ↦ (hconn₁ u v).mono le_sup_left⟩
  have hpot_pos : 0 < maxAlmostTwoFactorPotential R :=
    (pos_almostTwoFactorPotential_of_isTwoFactor htwo₂).trans_le
      (almostTwoFactorPotential_le_max le_sup_right htwo₂.isAlmostTwoFactor)
  have hec_R₂ : edgeCount R₂ = 2 * n := by
    have h1 := edgeCount_eq_two_mul_of_isTwoFactor htwo₂
    have h2 := hbn.card_eq
    omega
  have hec_le : (edgeCount R : ℝ) ≤ (edgeCount R₁ : ℝ) + 2 * (n : ℝ) := by
    have hnat : edgeCount R ≤ edgeCount R₁ + 2 * n :=
      (edgeCount_sup_le R₁ R₂).trans_eq (by rw [hec_R₂])
    exact_mod_cast hnat
  have h2_le : 2 ≤ ξ * Real.log (n : ℝ) :=
    (mul_div_cancel₀ 2 hξ.1.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlog hξ.1.le)
  have h2n_le : 2 * (n : ℝ) ≤ ξ * (n : ℝ) * Real.log (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h2_le (Nat.cast_nonneg n)
    have heq : ξ * Real.log (n : ℝ) * (n : ℝ) = ξ * (n : ℝ) * Real.log (n : ℝ) := by ring
    linarith only [hmul, heq]
  exact ⟨R, sup_le hR₁H hR₂H, hconnR, isBipartiteExpander_mono le_sup_left hexp₁, hpot_pos,
    by linarith only [hec_le, hec₁, h2n_le]⟩

end SparseExpanderAlmostTwoFactorSection

end Papers.arxiv_2606_11992
