module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Munoz George, Humberto
   Muñoz-George, Kevin Muñoz George, "Probabilities of random monomial ideals associated to
   large graphs", arXiv:2601.06739, https://arxiv.org/abs/2601.06739. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2601_06739.Basic

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Empty-Graph Moments, Threshold Function, and Cycle Threshold in Erdős–Rényi Graphs

This module formalizes the second-moment calculations, Chebyshev lower bound, and asymptotic
thresholds for the edgeless induced subgraph count $Y_{E_t}(n, p)$ and for cycle containment in
the Erdős–Rényi random graph $G(n, p)$ (`ProbabilityTheory.erdosRenyiMeasure (Fin n) p`):

1. **Moments of $Y_{E_t}(n, p)$**:
   `expectation_inducedSubgraphCount_graphEt` and `variance_inducedSubgraphCount_graphEt`,
   computing $\mathbb{E}[Y_{E_t}(n, p)] = \binom{n}{t}(1 - p)^{\binom{t}{2}}$ and bounding
   $\mathrm{Var}(Y_{E_t}(n, p))$ by grouping intersecting $t$-subsets according to $|S \cap W|$.
2. **Chebyshev lower bound and threshold for $E_t$**:
   `prob_zero_lt_inducedSubgraphCount_graphEt_ge`,
   `tendsto_prob_inducedSubgraphCount_graphEt_zero`, and
   `tendsto_prob_inducedSubgraphCount_graphEt_one`, showing that $n^{-2/(t-1)}$ is a threshold
   function for $q = 1 - p$ with respect to containing an induced copy of $E_t$.
3. **Cycle threshold below $p = o(1/n)$**:
   `tendsto_erdosRenyiMeasure_not_isAcyclic` and `tendsto_erdosRenyiMeasure_isAcyclic`, showing
   by a first-moment union bound over cycle embeddings that $G(n, p)$ is asymptotically almost
   surely acyclic when $p = o(1/n)$.

## Main declarations

- `Papers.arxiv_2601_06739.expectation_inducedSubgraphCount_graphEt`
- `Papers.arxiv_2601_06739.variance_inducedSubgraphCount_graphEt`
- `Papers.arxiv_2601_06739.prob_zero_lt_inducedSubgraphCount_graphEt_ge`
- `Papers.arxiv_2601_06739.tendsto_prob_inducedSubgraphCount_graphEt_zero`
- `Papers.arxiv_2601_06739.tendsto_prob_inducedSubgraphCount_graphEt_one`
- `Papers.arxiv_2601_06739.tendsto_erdosRenyiMeasure_not_isAcyclic`
- `Papers.arxiv_2601_06739.tendsto_erdosRenyiMeasure_isAcyclic`

## Source correspondence

- `\label{Proposition: Moments of Ct}`: `expectation_inducedSubgraphCount_graphEt`,
  `variance_inducedSubgraphCount_graphEt`.
- `\label{Corollary: Lower bound of Ct}`: `prob_zero_lt_inducedSubgraphCount_graphEt_ge`.
- Section 4 threshold corollary for $E_t$: `tendsto_prob_inducedSubgraphCount_graphEt_zero`,
  `tendsto_prob_inducedSubgraphCount_graphEt_one`.
- `\label{Proposition: having a cycle}`: `tendsto_erdosRenyiMeasure_not_isAcyclic`,
  `tendsto_erdosRenyiMeasure_isAcyclic`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped Topology

namespace Papers.arxiv_2601_06739

/-! ### 1. Combinatorial and Probability Helpers for `graphEt` -/

section EmptySubgraphMoments

private lemma nonempty_induce_iso_graphEt_iff {n t : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    Nonempty (G.induce (S : Set (Fin n)) ≃g graphEt t) ↔
      S.card = t ∧ Gᶜ.IsClique (S : Set (Fin n)) := by
  classical
  constructor
  · rintro ⟨e⟩
    refine ⟨?_, fun u hu v hv huv ↦ ?_⟩
    · simpa using Fintype.card_congr e.toEquiv
    · rw [SimpleGraph.compl_adj]
      refine ⟨huv, fun hadj ↦ ?_⟩
      have hadj' : (G.induce (S : Set (Fin n))).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
      exact (graphEt_adj t _ _).mp (e.map_adj_iff.mpr hadj')
  · rintro ⟨hScard, hclique⟩
    have hcard : Fintype.card S = Fintype.card (Fin t) := by simp [hScard]
    refine ⟨⟨Fintype.equivOfCardEq hcard, fun {u v} ↦ ?_⟩⟩
    rw [graphEt_adj]
    exact ⟨False.elim, fun hadj ↦ (hclique u.2 v.2 (G.ne_of_adj hadj)).2 hadj⟩

private lemma erdosRenyiMeasure_real_compl_isClique (n : ℕ) (p : unitInterval)
    (S : Finset (Fin n)) :
    (ProbabilityTheory.erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) | Gᶜ.IsClique (S : Set (Fin n))} =
      (1 - (p : ℝ)) ^ S.card.choose 2 := by
  have hm_compl : Measurable (Compl.compl : SimpleGraph (Fin n) → SimpleGraph (Fin n)) :=
    fun s _ ↦ (Set.toFinite _).measurableSet
  have hm_set : MeasurableSet {G : SimpleGraph (Fin n) | G.IsClique (S : Set (Fin n))} :=
    (Set.toFinite _).measurableSet
  have hpre : {G : SimpleGraph (Fin n) | Gᶜ.IsClique (S : Set (Fin n))} =
      Compl.compl ⁻¹' {G : SimpleGraph (Fin n) | G.IsClique (S : Set (Fin n))} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply hm_compl hm_set,
    ProbabilityTheory.erdosRenyiMeasure_map_compl, ← measureReal_def,
    ProbabilityTheory.erdosRenyiMeasure_real_isClique, unitInterval.coe_symm_eq]

private lemma erdosRenyiMeasure_real_inter_compl_isClique (n : ℕ) (p : unitInterval)
    (S W : Finset (Fin n)) :
    (ProbabilityTheory.erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) |
          Gᶜ.IsClique (S : Set (Fin n)) ∧ Gᶜ.IsClique (W : Set (Fin n))} =
      (1 - (p : ℝ)) ^ (S.card.choose 2 + W.card.choose 2 - (S ∩ W).card.choose 2) := by
  have hm_compl : Measurable (Compl.compl : SimpleGraph (Fin n) → SimpleGraph (Fin n)) :=
    fun s _ ↦ (Set.toFinite _).measurableSet
  have hm_set : MeasurableSet
      {G : SimpleGraph (Fin n) | G.IsClique (S : Set (Fin n)) ∧ G.IsClique (W : Set (Fin n))} :=
    (Set.toFinite _).measurableSet
  have hpre : {G : SimpleGraph (Fin n) |
        Gᶜ.IsClique (S : Set (Fin n)) ∧ Gᶜ.IsClique (W : Set (Fin n))} =
      Compl.compl ⁻¹' {G : SimpleGraph (Fin n) |
        G.IsClique (S : Set (Fin n)) ∧ G.IsClique (W : Set (Fin n))} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply hm_compl hm_set,
    ProbabilityTheory.erdosRenyiMeasure_map_compl, ← measureReal_def,
    ProbabilityTheory.erdosRenyiMeasure_real_inter_isClique, unitInterval.coe_symm_eq]

private lemma coe_inducedSubgraphCount_graphEt_eq_sum (t n : ℕ) (G : SimpleGraph (Fin n)) :
    (inducedSubgraphCount (graphEt t) G : ℝ) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        ({G' : SimpleGraph (Fin n) | Nonempty (G'.induce (S : Set (Fin n)) ≃g graphEt t)} :
          Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℝ) G := by
  rw [coe_inducedSubgraphCount_eq_sum]
  have hsub : (Finset.univ : Finset (Fin n)).powersetCard t =
      Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = t) := by
    ext S
    simp
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs with hcard
  · rfl
  · have hnot : ¬ Nonempty (G.induce (S : Set (Fin n)) ≃g graphEt t) :=
      fun h ↦ hcard ((nonempty_induce_iso_graphEt_iff G S).mp h).1
    simp [hnot]

private lemma card_filter_inter_card_eq (n k : ℕ) {S : Finset (Fin n)} (hS : S.card = k)
    {j : ℕ} (hj : j ≤ k) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun T ↦ (S ∩ T).card = j)).card =
      k.choose j * (n - k).choose (k - j) := by
  have hinter_eq : ∀ {A B : Finset (Fin n)}, A ⊆ S → B ⊆ Finset.univ \ S →
      S ∩ (A ∪ B) = A ∧ (A ∪ B) \ S = B := fun hAS hBS ↦ ⟨by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hxS, hx⟩ ↦ hx.elim id fun hxB ↦ False.elim ((Finset.mem_sdiff.mp (hBS hxB)).2 hxS),
      fun hxA ↦ ⟨hAS hxA, Or.inl hxA⟩⟩, by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim (fun hxA ↦ False.elim (hxS (hAS hxA))) id,
      fun hxB ↦ ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBS hxB)).2⟩⟩⟩
  have hbij : (((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun T ↦ (S ∩ T).card = j)).card =
      ((S.powersetCard j) ×ˢ ((Finset.univ \ S).powersetCard (k - j))).card := by
    refine (Finset.card_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_).symm
    · rintro ⟨A, B⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
      rcases Finset.mem_powersetCard.mp hA with ⟨hAS, hAc⟩
      rcases Finset.mem_powersetCard.mp hB with ⟨hBS, hBc⟩
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
        (Finset.mem_sdiff.mp (hBS hxB)).2 (hAS hxA)
      rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_union_of_disjoint hdisj,
        hAc, hBc, (hinter_eq hAS hBS).1]
      exact ⟨⟨Finset.subset_univ _, by omega⟩, hAc⟩
    · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
      have h₁ := hinter_eq (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).1
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).2).1
      have h₂ := hinter_eq (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).1
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).2).1
      exact Prod.ext (by rw [← h₁.1, ← h₂.1, heq]) (by rw [← h₁.2, ← h₂.2, heq])
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTK, hST⟩
      refine ⟨(S ∩ T, T \ S), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.inter_subset_left, hST⟩, Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ T) le_rfl, ?_⟩⟩, ?_⟩
      · dsimp only
        have hp := Finset.card_sdiff_add_card_inter T S
        rw [Finset.inter_comm T S, hST, (Finset.mem_powersetCard.mp hTK).2] at hp
        omega
      · ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]

private lemma choose_mul_choose_mul_choose_le_pow {n t j : ℕ} (hjt : j ≤ t) :
    n.choose t * t.choose j * (n - t).choose (t - j) ≤ n ^ (2 * t - j) := by
  rw [Nat.choose_mul hjt]
  calc
    n.choose j * (n - j).choose (t - j) * (n - t).choose (t - j)
      ≤ n ^ j * (n - j) ^ (t - j) * (n - t) ^ (t - j) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_pow n j) (Nat.choose_le_pow _ _))
            (Nat.choose_le_pow _ _)
    _ ≤ n ^ j * n ^ (t - j) * n ^ (t - j) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le n j) _))
            (Nat.pow_le_pow_left (Nat.sub_le n t) _)
    _ = n ^ (j + (t - j) + (t - j)) := by rw [← pow_add, ← pow_add]
    _ = n ^ (2 * t - j) := by congr 1; omega

/-- Expected number of induced copies of the edgeless graph $E_t$ (`graphEt t`) in
`erdosRenyiMeasure (Fin n) p`. -/
theorem expectation_inducedSubgraphCount_graphEt (t n : ℕ) (p : unitInterval) :
    ∫ G, (inducedSubgraphCount (graphEt t) G : ℝ) ∂(ProbabilityTheory.erdosRenyiMeasure (Fin n) p) =
      (n.choose t : ℝ) * (1 - (p : ℝ)) ^ (t.choose 2) := by
  have hfun : (fun G : SimpleGraph (Fin n) ↦ (inducedSubgraphCount (graphEt t) G : ℝ)) =
      fun G ↦ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        ({G' : SimpleGraph (Fin n) | Nonempty (G'.induce (S : Set (Fin n)) ≃g graphEt t)} :
          Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℝ) G :=
    funext (coe_inducedSubgraphCount_graphEt_eq_sum t n)
  rw [hfun, ProbabilityTheory.integral_sum_indicator_one _ _ _
    fun _ _ ↦ (Set.toFinite _).measurableSet]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
      (ProbabilityTheory.erdosRenyiMeasure (Fin n) p).real
        {G' : SimpleGraph (Fin n) | Nonempty (G'.induce (S : Set (Fin n)) ≃g graphEt t)} =
        (1 - (p : ℝ)) ^ (t.choose 2) := fun S hS ↦ by
    have hScard : S.card = t := (Finset.mem_powersetCard.mp hS).2
    have hset : {G' : SimpleGraph (Fin n) | Nonempty (G'.induce (S : Set (Fin n)) ≃g graphEt t)} =
        {G' : SimpleGraph (Fin n) | G'ᶜ.IsClique (S : Set (Fin n))} := by
      ext G'
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, nonempty_induce_iso_graphEt_iff,
        and_iff_right hScard]
    rw [hset, erdosRenyiMeasure_real_compl_isClique, hScard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  simp [Finset.card_powersetCard]

/-- Second-moment upper bound on the variance of the induced $E_t$-count in
`erdosRenyiMeasure (Fin n) p` for $1 < t \le n$ and $p < 1$. -/
theorem variance_inducedSubgraphCount_graphEt (t : ℕ) (ht : 1 < t) (n : ℕ) (hn : t ≤ n)
    (p : unitInterval) (hp1 : (p : ℝ) < 1) :
    ProbabilityTheory.variance
        (fun G : SimpleGraph (Fin n) ↦ (inducedSubgraphCount (graphEt t) G : ℝ))
        (ProbabilityTheory.erdosRenyiMeasure (Fin n) p) ≤
      (n : ℝ) ^ (2 * t) * (1 - (p : ℝ)) ^ (2 * t.choose 2) *
        ∑ j ∈ Finset.Icc 2 t, ((n : ℝ) ^ j * (1 - (p : ℝ)) ^ (j.choose 2))⁻¹ := by
  let μ := ProbabilityTheory.erdosRenyiMeasure (Fin n) p
  let K : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard t
  let A : Finset (Fin n) → Set (SimpleGraph (Fin n)) :=
    fun S ↦ {G | Nonempty (G.induce (S : Set (Fin n)) ≃g graphEt t)}
  let X : SimpleGraph (Fin n) → ℝ :=
    fun G ↦ ∑ S ∈ K, (A S).indicator (1 : SimpleGraph (Fin n) → ℝ) G
  have hX_eq : (fun G : SimpleGraph (Fin n) ↦ (inducedSubgraphCount (graphEt t) G : ℝ)) = X :=
    funext (coe_inducedSubgraphCount_graphEt_eq_sum t n)
  have hA_meas : ∀ S ∈ K, MeasurableSet (A S) := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hX_Lp : MemLp X 2 μ := memLp_finsetSum K fun S hS ↦
    (memLp_const (μ := μ) (p := 2) (1 : ℝ)).indicator (hA_meas S hS).nullMeasurableSet
  have hvar_eq : ProbabilityTheory.variance X μ =
      ∑ S ∈ K, ∑ W ∈ K, (μ.real (A S ∩ A W) - μ.real (A S) * μ.real (A W)) := by
    rw [variance_eq_sub hX_Lp]
    change (∫ G, X G ^ 2 ∂μ) - (∫ G, X G ∂μ) ^ 2 = _
    rw [ProbabilityTheory.integral_sq_sum_indicator_one μ K A hA_meas,
      ProbabilityTheory.integral_sum_indicator_one μ K A hA_meas, sq, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  let f : ℕ → ℝ := fun j ↦ if j ≤ 1 then 0 else (1 - (p : ℝ)) ^ (2 * t.choose 2 - j.choose 2)
  have hpair_le : ∀ S ∈ K, ∀ W ∈ K,
      μ.real (A S ∩ A W) - μ.real (A S) * μ.real (A W) ≤ f (S ∩ W).card := by
    intro S hS W hW
    have hScard : S.card = t := (Finset.mem_powersetCard.mp hS).2
    have hWcard : W.card = t := (Finset.mem_powersetCard.mp hW).2
    have hAS : A S = {G : SimpleGraph (Fin n) | Gᶜ.IsClique (S : Set (Fin n))} := by
      ext G
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, nonempty_induce_iso_graphEt_iff,
        and_iff_right hScard]
    have hAW : A W = {G : SimpleGraph (Fin n) | Gᶜ.IsClique (W : Set (Fin n))} := by
      ext G
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, nonempty_induce_iso_graphEt_iff,
        and_iff_right hWcard]
    have hprobS : μ.real (A S) = (1 - (p : ℝ)) ^ t.choose 2 := by
      rw [hAS, erdosRenyiMeasure_real_compl_isClique, hScard]
    have hprobW : μ.real (A W) = (1 - (p : ℝ)) ^ t.choose 2 := by
      rw [hAW, erdosRenyiMeasure_real_compl_isClique, hWcard]
    have hprobSW : μ.real (A S ∩ A W) =
        (1 - (p : ℝ)) ^ (2 * t.choose 2 - (S ∩ W).card.choose 2) := by
      have hinter : A S ∩ A W = {G : SimpleGraph (Fin n) |
          Gᶜ.IsClique (S : Set (Fin n)) ∧ Gᶜ.IsClique (W : Set (Fin n))} := by
        rw [hAS, hAW]
        rfl
      rw [hinter, erdosRenyiMeasure_real_inter_compl_isClique, hScard, hWcard, two_mul]
    dsimp only [f]
    split_ifs with hj1
    · have hj0 : (S ∩ W).card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hprobSW, hprobS, hprobW, hj0, Nat.sub_zero, two_mul, pow_add, sub_self]
    · rw [hprobSW]
      exact sub_le_self _ (mul_nonneg measureReal_nonneg measureReal_nonneg)
  have hsum_inner : ∀ S ∈ K,
      (∑ W ∈ K, f (S ∩ W).card) =
        ∑ j ∈ Finset.range (t + 1), (t.choose j * (n - t).choose (t - j) : ℝ) * f j := by
    intro S hS
    have hScard : S.card = t := (Finset.mem_powersetCard.mp hS).2
    have hmaps : ∀ W ∈ K, (S ∩ W).card ∈ Finset.range (t + 1) := fun W _ ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_card Finset.inter_subset_left).trans_eq hScard))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hconst : ∑ W ∈ Finset.filter (fun W ↦ (S ∩ W).card = j) K, f (S ∩ W).card =
        ∑ _ ∈ Finset.filter (fun W ↦ (S ∩ W).card = j) K, f j :=
      Finset.sum_congr rfl fun W hW ↦ by rw [(Finset.mem_filter.mp hW).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, card_filter_inter_card_eq n t hScard hj_le]
    push_cast
    rfl
  let g : ℕ → ℝ := fun j ↦ (n.choose t * t.choose j * (n - t).choose (t - j) : ℝ) * f j
  have hsum_range : (∑ S ∈ K, ∑ W ∈ K, f (S ∩ W).card) = ∑ j ∈ Finset.range (t + 1), g j := by
    have h1 : (∑ S ∈ K, ∑ W ∈ K, f (S ∩ W).card) =
        ∑ _ ∈ K, ∑ j ∈ Finset.range (t + 1),
          (t.choose j * (n - t).choose (t - j) : ℝ) * f j :=
      Finset.sum_congr rfl hsum_inner
    rw [h1, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [K, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, g]
    ring
  have hrange_Icc : ∑ j ∈ Finset.range (t + 1), g j = ∑ j ∈ Finset.Icc 2 t, g j := by
    have hfilt : Finset.Icc 2 t = (Finset.range (t + 1)).filter (fun j ↦ 2 ≤ j) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj2
    · rfl
    · have hj1 : j ≤ 1 := by omega
      simp [g, f, hj1]
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hterm_le : ∀ j ∈ Finset.Icc 2 t,
      g j ≤ (n : ℝ) ^ (2 * t) * (1 - (p : ℝ)) ^ (2 * t.choose 2) *
        ((n : ℝ) ^ j * (1 - (p : ℝ)) ^ (j.choose 2))⁻¹ := by
    intro j hj
    have hjt : j ≤ t := (Finset.mem_Icc.mp hj).2
    have hnot1 : ¬ (j ≤ 1) := by
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      omega
    have hf_eq : f j = (1 - (p : ℝ)) ^ (2 * t.choose 2 - j.choose 2) :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (hnot1 h)
    have hcoeff :
        (n.choose t * t.choose j * (n - t).choose (t - j) : ℝ) ≤ (n : ℝ) ^ (2 * t - j) := by
      exact_mod_cast choose_mul_choose_mul_choose_le_pow hjt
    have hpow_nonneg : 0 ≤ (1 - (p : ℝ)) ^ (2 * t.choose 2 - j.choose 2) :=
      pow_nonneg hq_pos.le _
    have hden_ne : (n : ℝ) ^ j * (1 - (p : ℝ)) ^ (j.choose 2) ≠ 0 := by positivity
    have hj2t : j ≤ 2 * t := by omega
    have hch_le : j.choose 2 ≤ 2 * t.choose 2 :=
      (Nat.choose_le_choose 2 hjt).trans (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)
    calc
      g j = (n.choose t * t.choose j * (n - t).choose (t - j) : ℝ) *
          (1 - (p : ℝ)) ^ (2 * t.choose 2 - j.choose 2) := by rw [← hf_eq]
      _ ≤ (n : ℝ) ^ (2 * t - j) * (1 - (p : ℝ)) ^ (2 * t.choose 2 - j.choose 2) :=
          mul_le_mul_of_nonneg_right hcoeff hpow_nonneg
      _ = (n : ℝ) ^ (2 * t) * (1 - (p : ℝ)) ^ (2 * t.choose 2) *
          ((n : ℝ) ^ j * (1 - (p : ℝ)) ^ (j.choose 2))⁻¹ := by
          field_simp [hden_ne]
          calc
            (n : ℝ) ^ (2 * t - j) * (1 - (p : ℝ)) ^ (2 * t.choose 2 - j.choose 2) *
                (n : ℝ) ^ j * (1 - (p : ℝ)) ^ (j.choose 2)
              = ((n : ℝ) ^ (2 * t - j) * (n : ℝ) ^ j) *
                  ((1 - (p : ℝ)) ^ (2 * t.choose 2 - j.choose 2) *
                    (1 - (p : ℝ)) ^ (j.choose 2)) := by ring
            _ = (n : ℝ) ^ (2 * t) * (1 - (p : ℝ)) ^ (2 * t.choose 2) := by
                  rw [← pow_add, ← pow_add, Nat.sub_add_cancel hj2t, Nat.sub_add_cancel hch_le]
  rw [hX_eq, hvar_eq]
  calc
    ∑ S ∈ K, ∑ W ∈ K, (μ.real (A S ∩ A W) - μ.real (A S) * μ.real (A W))
      ≤ ∑ S ∈ K, ∑ W ∈ K, f (S ∩ W).card :=
          Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun W hW ↦ hpair_le S hS W hW
    _ = ∑ j ∈ Finset.Icc 2 t, g j := hsum_range.trans hrange_Icc
    _ ≤ ∑ j ∈ Finset.Icc 2 t, (n : ℝ) ^ (2 * t) * (1 - (p : ℝ)) ^ (2 * t.choose 2) *
          ((n : ℝ) ^ j * (1 - (p : ℝ)) ^ (j.choose 2))⁻¹ :=
          Finset.sum_le_sum hterm_le
    _ = (n : ℝ) ^ (2 * t) * (1 - (p : ℝ)) ^ (2 * t.choose 2) *
          ∑ j ∈ Finset.Icc 2 t, ((n : ℝ) ^ j * (1 - (p : ℝ)) ^ (j.choose 2))⁻¹ := by
          rw [← Finset.mul_sum]

end EmptySubgraphMoments

/-! ### 2. Chebyshev Lower Bound and Threshold Function for `graphEt` -/

section EmptySubgraphThreshold

/-- Second-moment lower bound on the probability that `erdosRenyiMeasure (Fin n) p` contains an
induced copy of `graphEt t`. -/
theorem prob_zero_lt_inducedSubgraphCount_graphEt_ge (t : ℕ) (ht : 1 < t) (n : ℕ) (hn : t ≤ n)
    (p : unitInterval) (hp1 : (p : ℝ) < 1) :
    1 - ((n : ℝ) ^ (2 * t) / (n.choose t : ℝ) ^ 2) *
        ∑ j ∈ Finset.Icc 2 t, ((n : ℝ) ^ j * (1 - (p : ℝ)) ^ (j.choose 2))⁻¹ ≤
      (ProbabilityTheory.erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount (graphEt t) G} := by
  let μ := ProbabilityTheory.erdosRenyiMeasure (Fin n) p
  let Z : SimpleGraph (Fin n) → ℝ := fun G ↦ (inducedSubgraphCount (graphEt t) G : ℝ)
  let K : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard t
  let A : Finset (Fin n) → Set (SimpleGraph (Fin n)) :=
    fun S ↦ {G | Nonempty (G.induce (S : Set (Fin n)) ≃g graphEt t)}
  have hZ_eq : Z = fun G ↦ ∑ S ∈ K, (A S).indicator (1 : SimpleGraph (Fin n) → ℝ) G :=
    funext (coe_inducedSubgraphCount_graphEt_eq_sum t n)
  have hZ_Lp : MemLp Z 2 μ := by
    rw [hZ_eq]
    exact memLp_finsetSum K fun S _ ↦
      (memLp_const (μ := μ) (p := 2) (1 : ℝ)).indicator
        (Set.toFinite _).measurableSet.nullMeasurableSet
  have hZ_nn : 0 ≤ᵐ[μ] Z := Eventually.of_forall fun G ↦ Nat.cast_nonneg _
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hch_pos : (0 : ℝ) < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hint : ∫ G, Z G ∂μ = (n.choose t : ℝ) * (1 - (p : ℝ)) ^ (t.choose 2) :=
    expectation_inducedSubgraphCount_graphEt t n p
  have hint_pos : 0 < ∫ G, Z G ∂μ := by
    rw [hint]
    positivity
  have hcheb := ProbabilityTheory.measureReal_eq_zero_le_variance_div_sq hZ_Lp hZ_nn hint_pos
  have hcompl : {G : SimpleGraph (Fin n) | Z G = 0} =
      {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount (graphEt t) G}ᶜ := by
    ext G
    simp [Z, Nat.pos_iff_ne_zero]
  have hprob0 : μ.real {G : SimpleGraph (Fin n) | Z G = 0} =
      1 - μ.real {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount (graphEt t) G} := by
    rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have hvar := variance_inducedSubgraphCount_graphEt t ht n hn p hp1
  have hden_pos : 0 < (∫ G, Z G ∂μ) ^ 2 := sq_pos_of_pos hint_pos
  have hratio_le : ProbabilityTheory.variance Z μ / (∫ G, Z G ∂μ) ^ 2 ≤
      ((n : ℝ) ^ (2 * t) / (n.choose t : ℝ) ^ 2) *
        ∑ j ∈ Finset.Icc 2 t, ((n : ℝ) ^ j * (1 - (p : ℝ)) ^ (j.choose 2))⁻¹ := by
    refine (div_le_div_of_nonneg_right hvar hden_pos.le).trans_eq ?_
    rw [hint, mul_pow, ← pow_mul, mul_comm (t.choose 2) 2]
    have hq2ne : (1 - (p : ℝ)) ^ (2 * t.choose 2) ≠ 0 := by positivity
    have hch2ne : (n.choose t : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hq2ne, hch2ne]
  linarith

private lemma choose_two_cast_real (k : ℕ) :
    ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  cases k with
  | zero => norm_num
  | succ m =>
    have h2 : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, mul_comm]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 1)).two_dvd
    have h2r : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast h2
    push_cast at h2r ⊢
    linarith

private lemma rpow_two_div_sub_one_pow_choose_two {n k : ℕ} (hn : 1 ≤ n) (hk : 1 < k) (q : ℝ) :
    ((n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) - 1)) * q) ^ (k.choose 2) =
      (n : ℝ) ^ k * q ^ (k.choose 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_ne : (k : ℝ) - 1 ≠ 0 := by
    have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    linarith
  have hexp : ((2 : ℝ) / ((k : ℝ) - 1)) * ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) := by
    rw [choose_two_cast_real]
    field_simp [hk_ne]
  rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) (k.choose 2), ← Real.rpow_mul hn_pos.le, hexp,
    Real.rpow_natCast]

/-- Subcritical threshold for $E_t$: if $1 - p(n) = o(n^{-2/(t-1)})$, then the probability that
$G(n, p(n))$ contains an induced copy of $E_t$ converges to $0$. -/
theorem tendsto_prob_inducedSubgraphCount_graphEt_zero (t : ℕ) (ht : 1 < t) (p : ℕ → unitInterval)
    (hp : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1)))) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount (graphEt t) G})
      Filter.atTop (nhds 0) := by
  have hu : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1)) * (1 - (p n : ℝ)))
      atTop (nhds 0) := by
    refine hp.tendsto_div_nhds_zero.congr fun n ↦ ?_
    rw [one_div, div_inv_eq_mul, mul_comm]
  have hch_pos : t.choose 2 ≠ 0 := by
    have h1 : 1 ≤ t.choose 2 := by
      have hle := Nat.choose_le_choose 2 ht
      simpa using hle
    omega
  have hpow_lim : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1)) * (1 - (p n : ℝ))) ^ (t.choose 2))
      atTop (nhds 0) := by
    simpa [zero_pow hch_pos] using hu.pow (t.choose 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hpow_lim
  filter_upwards [eventually_ge_atTop 1] with n hn
  let μ := ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)
  let A : Set (SimpleGraph (Fin n)) := {G | 0 < inducedSubgraphCount (graphEt t) G}
  have hmarkov : μ.real A ≤ (n.choose t : ℝ) * (1 - (p n : ℝ)) ^ (t.choose 2) := by
    rw [← expectation_inducedSubgraphCount_graphEt t n (p n), ← integral_indicator_one
      (Set.toFinite A).measurableSet]
    refine integral_mono Integrable.of_finite (integrable_inducedSubgraphCount (graphEt t) n (p n))
      fun G ↦ ?_
    by_cases hG : G ∈ A
    · have h1 : (1 : ℝ) ≤ (inducedSubgraphCount (graphEt t) G : ℝ) := by
        exact_mod_cast (Set.mem_ofPred_eq.mp hG)
      simpa [A, hG] using h1
    · simp [A, hG]
  have hchoose : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow n t
  have hq_nn : 0 ≤ (1 - (p n : ℝ)) ^ (t.choose 2) := pow_nonneg (sub_nonneg.mpr (p n).2.2) _
  calc
    μ.real A ≤ (n.choose t : ℝ) * (1 - (p n : ℝ)) ^ (t.choose 2) := hmarkov
    _ ≤ (n : ℝ) ^ t * (1 - (p n : ℝ)) ^ (t.choose 2) :=
        mul_le_mul_of_nonneg_right hchoose hq_nn
    _ = ((n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1)) * (1 - (p n : ℝ))) ^ (t.choose 2) :=
        (rpow_two_div_sub_one_pow_choose_two hn ht _).symm

private lemma pow_two_mul_div_choose_sq_le (t n : ℕ) (hn : 2 * t ≤ n) :
    (n : ℝ) ^ (2 * t) / (n.choose t : ℝ) ^ 2 ≤ ((2 : ℝ) ^ t * (t.factorial : ℝ)) ^ 2 := by
  have hle_nat : n ≤ 2 * (n - t + 1) := by omega
  have hpow_df : (n - t + 1) ^ t ≤ n.descFactorial t := by
    have hsub : n + 1 - t = n - t + 1 := by omega
    simpa [hsub] using Nat.pow_sub_le_descFactorial n t
  have hpow_nat : n ^ t ≤ 2 ^ t * (t.factorial * n.choose t) :=
    calc
      n ^ t ≤ (2 * (n - t + 1)) ^ t := Nat.pow_le_pow_left hle_nat t
      _ = 2 ^ t * (n - t + 1) ^ t := mul_pow 2 (n - t + 1) t
      _ ≤ 2 ^ t * n.descFactorial t := Nat.mul_le_mul_left _ hpow_df
      _ = 2 ^ t * (t.factorial * n.choose t) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hpow_real : (n : ℝ) ^ t ≤ ((2 : ℝ) ^ t * (t.factorial : ℝ)) * (n.choose t : ℝ) := by
    have hcast : ((n ^ t : ℕ) : ℝ) ≤ ((2 ^ t * (t.factorial * n.choose t) : ℕ) : ℝ) := by
      exact_mod_cast hpow_nat
    push_cast at hcast
    linarith
  have hch_pos : (0 : ℝ) < (n.choose t : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : t ≤ n)
  rw [div_le_iff₀ (sq_pos_of_pos hch_pos)]
  calc
    (n : ℝ) ^ (2 * t) = ((n : ℝ) ^ t) ^ 2 := by rw [← pow_mul, mul_comm t 2]
    _ ≤ (((2 : ℝ) ^ t * (t.factorial : ℝ)) * (n.choose t : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hpow_real 2
    _ = ((2 : ℝ) ^ t * (t.factorial : ℝ)) ^ 2 * (n.choose t : ℝ) ^ 2 := by ring

/-- Supercritical threshold for $E_t$: if $n^{-2/(t-1)} = o(1 - p(n))$, then the probability that
$G(n, p(n))$ contains an induced copy of $E_t$ converges to $1$. -/
theorem tendsto_prob_inducedSubgraphCount_graphEt_one (t : ℕ) (ht : 1 < t) (p : ℕ → unitInterval)
    (hp : (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ 1 - (p n : ℝ))) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount (graphEt t) G})
      Filter.atTop (nhds 1) := by
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1)) * (1 - (p n : ℝ))
  have hu : Tendsto u atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    let M : ℝ := max b 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
    filter_upwards [eventually_ge_atTop 1, hp.bound (div_pos one_pos hM_pos)] with n hn hbnd
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpow_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1)) := Real.rpow_pos_of_pos hn_pos _
    have hq_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hq_nn] at hbnd
    have hleM : M ≤ u n := by
      dsimp only [u]
      rw [one_div, inv_le_iff_one_le_mul₀ hpow_pos] at hbnd
      calc
        M = M * 1 := (mul_one M).symm
        _ ≤ M * (1 / M * (1 - (p n : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hbnd hM_pos.le
        _ = (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1)) * (1 - (p n : ℝ)) := by
            field_simp [hM_pos.ne']
    exact (le_max_left b 1).trans hleM
  let C : ℝ := ((2 : ℝ) ^ t * (t.factorial : ℝ)) ^ 2 * ((Finset.Icc 2 t).card : ℝ)
  have herr_lim : Tendsto (fun n ↦ C * (u n)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub herr_lim) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop (max 1 (2 * t)),
    hu.eventually (eventually_ge_atTop (1 : ℝ))] with n hn hu1
  have hn1 : 1 ≤ n := (le_max_left 1 (2 * t)).trans hn
  have hn2t : 2 * t ≤ n := (le_max_right 1 (2 * t)).trans hn
  have hnt : t ≤ n := by omega
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hpow_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hq_pos : 0 < 1 - (p n : ℝ) := by
    by_contra hle
    have hq0 : 1 - (p n : ℝ) ≤ 0 := le_of_not_gt hle
    have hu0 : u n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpow_pos.le hq0
    linarith
  have hp1 : (p n : ℝ) < 1 := sub_pos.mp hq_pos
  have hcheb := prob_zero_lt_inducedSubgraphCount_graphEt_ge t ht n hnt (p n) hp1
  have hterm_inv : ∀ j ∈ Finset.Icc 2 t,
      ((n : ℝ) ^ j * (1 - (p n : ℝ)) ^ (j.choose 2))⁻¹ ≤ (u n)⁻¹ := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjt : j ≤ t := (Finset.mem_Icc.mp hj).2
    have hj1 : 1 < j := by omega
    have hj_sub_pos : (0 : ℝ) < (j : ℝ) - 1 := by
      have hjR : (1 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      linarith
    have hjt_sub : (j : ℝ) - 1 ≤ (t : ℝ) - 1 := by
      have hjtR : (j : ℝ) ≤ (t : ℝ) := by exact_mod_cast hjt
      linarith
    have hexp_le : (2 : ℝ) / ((t : ℝ) - 1) ≤ (2 : ℝ) / ((j : ℝ) - 1) :=
      div_le_div_of_nonneg_left (by positivity) hj_sub_pos hjt_sub
    have hrpow_le : (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1)) ≤
        (n : ℝ) ^ ((2 : ℝ) / ((j : ℝ) - 1)) :=
      Real.rpow_le_rpow_of_exponent_le hn1R hexp_le
    have hu_le_base : u n ≤ (n : ℝ) ^ ((2 : ℝ) / ((j : ℝ) - 1)) * (1 - (p n : ℝ)) :=
      mul_le_mul_of_nonneg_right hrpow_le hq_pos.le
    have hch_pos : 1 ≤ j.choose 2 := by
      have hle := Nat.choose_le_choose 2 hj2
      simpa using hle
    have hu_le_term : u n ≤ (n : ℝ) ^ j * (1 - (p n : ℝ)) ^ (j.choose 2) := by
      calc
        u n = (u n) ^ 1 := (pow_one (u n)).symm
        _ ≤ (u n) ^ (j.choose 2) := pow_le_pow_right₀ hu1 hch_pos
        _ ≤ ((n : ℝ) ^ ((2 : ℝ) / ((j : ℝ) - 1)) * (1 - (p n : ℝ))) ^ (j.choose 2) :=
            pow_le_pow_left₀ (by positivity) hu_le_base (j.choose 2)
        _ = (n : ℝ) ^ j * (1 - (p n : ℝ)) ^ (j.choose 2) :=
            rpow_two_div_sub_one_pow_choose_two hn1 hj1 _
    exact inv_anti₀ (by positivity) hu_le_term
  have hsum_le : ∑ j ∈ Finset.Icc 2 t, ((n : ℝ) ^ j * (1 - (p n : ℝ)) ^ (j.choose 2))⁻¹ ≤
      ((Finset.Icc 2 t).card : ℝ) * (u n)⁻¹ := by
    calc
      ∑ j ∈ Finset.Icc 2 t, ((n : ℝ) ^ j * (1 - (p n : ℝ)) ^ (j.choose 2))⁻¹
        ≤ ∑ _ ∈ Finset.Icc 2 t, (u n)⁻¹ := Finset.sum_le_sum hterm_inv
      _ = ((Finset.Icc 2 t).card : ℝ) * (u n)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hfront := pow_two_mul_div_choose_sq_le t n hn2t
  have hprod_le : ((n : ℝ) ^ (2 * t) / (n.choose t : ℝ) ^ 2) *
        ∑ j ∈ Finset.Icc 2 t, ((n : ℝ) ^ j * (1 - (p n : ℝ)) ^ (j.choose 2))⁻¹ ≤
      C * (u n)⁻¹ := by
    calc
      ((n : ℝ) ^ (2 * t) / (n.choose t : ℝ) ^ 2) *
          ∑ j ∈ Finset.Icc 2 t, ((n : ℝ) ^ j * (1 - (p n : ℝ)) ^ (j.choose 2))⁻¹
        ≤ ((2 : ℝ) ^ t * (t.factorial : ℝ)) ^ 2 * (((Finset.Icc 2 t).card : ℝ) * (u n)⁻¹) :=
            mul_le_mul hfront hsum_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = C * (u n)⁻¹ := by dsimp only [C]; ring
  linarith

end EmptySubgraphThreshold

/-! ### 3. Cycle Threshold in `erdosRenyiMeasure` -/

section CycleThreshold

private def cycleNextVertex (k : ℕ) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩

private lemma cycleGraph_adj_cycleNextVertex {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (SimpleGraph.cycleGraph k).Adj i (cycleNextVertex k i) := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  dsimp only [cycleNextVertex]
  by_cases hi : i.val + 1 < k
  · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hi
    have hle : i ≤ (⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩ : Fin k) :=
      Fin.le_def.mpr (by dsimp only; rw [hmod]; omega)
    rw [Fin.sub_val_of_le hle]
    dsimp only
    rw [hmod]
    omega
  · have hik : i.val + 1 = k := by omega
    have hmod : (i.val + 1) % k = 0 := by rw [hik, Nat.mod_self]
    have hlt : (⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩ : Fin k) < i :=
      Fin.lt_def.mpr (by dsimp only; rw [hmod]; omega)
    rw [Fin.coe_sub_iff_lt.mpr hlt]
    dsimp only
    rw [hmod]
    omega

private lemma cycleNextVertex_ne {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    i ≠ cycleNextVertex k i := by
  intro heq
  have hval : i.val = (i.val + 1) % k := Fin.ext_iff.mp heq
  by_cases hi : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hi] at hval
    omega
  · have hik : i.val + 1 = k := by omega
    rw [hik, Nat.mod_self] at hval
    omega

private lemma cycleNextVertex_pair_injective {n k : ℕ} (hk : 3 ≤ k) (f : Fin k ↪ Fin n) :
    Function.Injective (fun i : Fin k ↦
      (⟨s(f i, f (cycleNextVertex k i)),
        Sym2.mk_isDiag_iff.not.mpr (f.injective.ne (cycleNextVertex_ne hk i))⟩ :
        {e : Sym2 (Fin n) // ¬ e.IsDiag})) := by
  intro i j hij
  have hsym : s(f i, f (cycleNextVertex k i)) = s(f j, f (cycleNextVertex k j)) :=
    congrArg Subtype.val hij
  rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact f.injective h1
  · have hij1 : i = cycleNextVertex k j := f.injective h1
    have hij2 : cycleNextVertex k i = j := f.injective h2
    have hiv : i.val = (j.val + 1) % k := Fin.ext_iff.mp hij1
    have hjv : j.val = (i.val + 1) % k := Fin.ext_iff.mp hij2.symm
    ext
    by_cases hi : i.val + 1 < k <;> by_cases hj : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hj] at hiv
      rw [Nat.mod_eq_of_lt hi] at hjv
      omega
    · have hjk : j.val + 1 = k := by omega
      rw [hjk, Nat.mod_self] at hiv
      rw [Nat.mod_eq_of_lt hi] at hjv
      omega
    · have hik : i.val + 1 = k := by omega
      rw [hik, Nat.mod_self] at hjv
      rw [Nat.mod_eq_of_lt hj] at hiv
      omega
    · have hik : i.val + 1 = k := by omega
      have hjk : j.val + 1 = k := by omega
      rw [hjk, Nat.mod_self] at hiv
      rw [hik, Nat.mod_self] at hjv
      omega

private lemma bernoulliHomMeasure_real_forall_mem_true {ι : Type*}
    (p : unitInterval) (E : Finset ι) :
    (ProbabilityTheory.bernoulliHomMeasure ι p).real {ω : ι → Bool | ∀ e ∈ E, ω e = true} =
      (p : ℝ) ^ E.card := by
  let S : Set ι := (E : Set ι)
  have hm_dom : Measurable (S.domRestrict : (ι → Bool) → (S → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  have hm_sing : MeasurableSet ({fun _ : S ↦ true} : Set (S → Bool)) := by
    rw [ProbabilityTheory.measurableSpace_pi_bool_eq_top]
    trivial
  have hpre : {ω : ι → Bool | ∀ e ∈ E, ω e = true} =
      S.domRestrict ⁻¹' ({fun _ : S ↦ true} : Set (S → Bool)) := by
    ext ω
    simp [S, Set.domRestrict, funext_iff]
  rw [hpre, ProbabilityTheory.bernoulliHomMeasure_def, measureReal_def,
    ← Measure.map_apply hm_dom hm_sing,
    ProbabilityTheory.map_domRestrict_bernoulliProdMeasure, ← measureReal_def,
    ProbabilityTheory.bernoulliProdMeasure_real_singleton]
  simp [S, Finset.prod_const]

private lemma erdosRenyiMeasure_real_cycleEmbedding {n k : ℕ} (hk : 3 ≤ k)
    (p : unitInterval) (f : Fin k ↪ Fin n) :
    (ProbabilityTheory.erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) | ∀ i : Fin k, G.Adj (f i) (f (cycleNextVertex k i))} =
      (p : ℝ) ^ k := by
  classical
  let edgeOf : Fin k → {e : Sym2 (Fin n) // ¬ e.IsDiag} := fun i ↦
    ⟨s(f i, f (cycleNextVertex k i)),
      Sym2.mk_isDiag_iff.not.mpr (f.injective.ne (cycleNextVertex_ne hk i))⟩
  let E : Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} := Finset.univ.image edgeOf
  have hcardE : E.card = k := by
    rw [Finset.card_image_of_injective _ (cycleNextVertex_pair_injective hk f),
      Finset.card_univ, Fintype.card_fin]
  have hpre : SimpleGraph.edgeBoolEquiv (Fin n) ⁻¹'
        {G : SimpleGraph (Fin n) | ∀ i : Fin k, G.Adj (f i) (f (cycleNextVertex k i))} =
      {ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool | ∀ e ∈ E, ω e = true} := by
    ext ω
    dsimp only [E, edgeOf]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro h i
      exact (SimpleGraph.edgeBoolEquiv_adj (Fin n) ω (f i) (f (cycleNextVertex k i))).mp (h i) |>.2
    · intro h i
      exact (SimpleGraph.edgeBoolEquiv_adj (Fin n) ω (f i) (f (cycleNextVertex k i))).mpr
        ⟨f.injective.ne (cycleNextVertex_ne hk i), h i⟩
  rw [ProbabilityTheory.erdosRenyiMeasure_real_apply, hpre,
    bernoulliHomMeasure_real_forall_mem_true, hcardE]

private lemma not_isAcyclic_subset_iUnion_cycleEmbedding (n : ℕ) :
    {G : SimpleGraph (Fin n) | ¬ G.IsAcyclic} ⊆
      ⋃ k ∈ Finset.Icc 3 n, ⋃ f ∈ (Finset.univ : Finset (Fin k ↪ Fin n)),
        {G : SimpleGraph (Fin n) | ∀ i : Fin k, G.Adj (f i) (f (cycleNextVertex k i))} := by
  intro G hG
  obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hG
  let k := c.length
  have hk3 : 3 ≤ k := hc.three_le_length
  obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < k)).mpr ⟨v, c, hc, rfl⟩
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk3, hkn⟩)
    (Set.mem_biUnion (Finset.mem_univ ⟨f, f.injective⟩) fun i ↦ ?_)
  exact f.toHom.map_rel (cycleGraph_adj_cycleNextVertex hk3 i)

private lemma erdosRenyiMeasure_real_not_isAcyclic_le (n : ℕ) (p : unitInterval) :
    (ProbabilityTheory.erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) | ¬ G.IsAcyclic} ≤
      ∑ k ∈ Finset.Icc 3 n, ((n : ℝ) * (p : ℝ)) ^ k := by
  classical
  let μ := ProbabilityTheory.erdosRenyiMeasure (Fin n) p
  let cycleSet : ∀ k : ℕ, (Fin k ↪ Fin n) → Set (SimpleGraph (Fin n)) :=
    fun k f ↦ {G | ∀ i : Fin k, G.Adj (f i) (f (cycleNextVertex k i))}
  calc
    μ.real {G : SimpleGraph (Fin n) | ¬ G.IsAcyclic}
      ≤ μ.real (⋃ k ∈ Finset.Icc 3 n,
          ⋃ f ∈ (Finset.univ : Finset (Fin k ↪ Fin n)), cycleSet k f) :=
          measureReal_mono (not_isAcyclic_subset_iUnion_cycleEmbedding n) (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.Icc 3 n,
          μ.real (⋃ f ∈ (Finset.univ : Finset (Fin k ↪ Fin n)), cycleSet k f) :=
          measureReal_biUnion_finset_le (Finset.Icc 3 n) _
    _ ≤ ∑ k ∈ Finset.Icc 3 n,
          ∑ f ∈ (Finset.univ : Finset (Fin k ↪ Fin n)), μ.real (cycleSet k f) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact measureReal_biUnion_finset_le (Finset.univ : Finset (Fin k ↪ Fin n)) _
    _ = ∑ k ∈ Finset.Icc 3 n, ((Fintype.card (Fin k ↪ Fin n) : ℕ) : ℝ) * (p : ℝ) ^ k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
          have hterm : ∀ f ∈ (Finset.univ : Finset (Fin k ↪ Fin n)),
              μ.real (cycleSet k f) = (p : ℝ) ^ k :=
            fun f _ ↦ erdosRenyiMeasure_real_cycleEmbedding hk3 p f
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Icc 3 n, ((n : ℝ) * (p : ℝ)) ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hcard_le : Fintype.card (Fin k ↪ Fin n) ≤ n ^ k := by
            rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
            exact Nat.descFactorial_le_pow n k
          have hcard_real : ((Fintype.card (Fin k ↪ Fin n) : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by
            exact_mod_cast hcard_le
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hcard_real (pow_nonneg (p : unitInterval).2.1 k)

private lemma geom_half_sum_le_two (m : ℕ) :
    ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ i) ≤ 2 := by
  have heq : ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ i) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]

private lemma sum_Icc_three_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ Finset.Icc 3 n, r ^ k ≤ 2 * r ^ 3 := by
  by_cases hn3 : n < 3
  · have hemp : Finset.Icc 3 n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hn3' : 3 ≤ n := by omega
    have hshift : ∑ k ∈ Finset.Icc 3 n, r ^ k = ∑ i ∈ Finset.range (n - 2), r ^ (i + 3) :=
      Finset.sum_nbij' (· - 3) (· + 3)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun i hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega) (fun i _ ↦ by omega)
        (fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1])
    rw [hshift]
    calc
      ∑ i ∈ Finset.range (n - 2), r ^ (i + 3)
        = r ^ 3 * ∑ i ∈ Finset.range (n - 2), r ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [pow_add]
            ring
      _ ≤ r ^ 3 * ∑ i ∈ Finset.range (n - 2), (1 / 2 : ℝ) ^ i :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hr0 hr i)
              (pow_nonneg hr0 3)
      _ ≤ r ^ 3 * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le_two (n - 2)) (pow_nonneg hr0 3)
      _ = 2 * r ^ 3 := by ring

/-- Subcritical cycle threshold: if $p(n) = o(1/n)$, then the probability that $G(n, p(n))$
contains a cycle converges to $0$. -/
theorem tendsto_erdosRenyiMeasure_not_isAcyclic (p : ℕ → unitInterval)
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n)) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | ¬ G.IsAcyclic})
      Filter.atTop (nhds 0) := by
  have hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop (nhds 0) := by
    refine hp.tendsto_div_nhds_zero.congr fun n ↦ ?_
    rw [one_div, div_inv_eq_mul, mul_comm]
  have hcub : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) * (p n : ℝ)) ^ 3) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (hnp.pow 3)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcub
  filter_upwards [hnp.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn_half
  have hnn : 0 ≤ (n : ℝ) * (p n : ℝ) := mul_nonneg (Nat.cast_nonneg n) (p n).2.1
  exact (erdosRenyiMeasure_real_not_isAcyclic_le n (p n)).trans
    (sum_Icc_three_pow_le hnn hn_half n)

/-- If $p(n) = o(1/n)$, then $G(n, p(n))$ is asymptotically almost surely acyclic. -/
theorem tendsto_erdosRenyiMeasure_isAcyclic (p : ℕ → unitInterval)
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n)) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | G.IsAcyclic})
      Filter.atTop (nhds 1) := by
  have hcompl_eq : ∀ n : ℕ,
      (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) | G.IsAcyclic} =
        1 - (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) | ¬ G.IsAcyclic} := fun n ↦ by
    have hprob := probReal_compl_eq_one_sub
      (μ := ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n))
      (s := {G : SimpleGraph (Fin n) | G.IsAcyclic}) (Set.toFinite _).measurableSet
    change (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | ¬ G.IsAcyclic} = _ at hprob
    linarith
  simp_rw [hcompl_eq]
  simpa using tendsto_const_nhds.sub (tendsto_erdosRenyiMeasure_not_isAcyclic p hp)

end CycleThreshold

end Papers.arxiv_2601_06739

end
