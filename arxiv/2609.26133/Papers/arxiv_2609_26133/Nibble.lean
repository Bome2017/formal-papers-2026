module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "A rate for the average
   vacancy of uniformly random matchings in linear hypergraphs", arXiv:2609.26133,
   https://arxiv.org/abs/2609.26133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26133.Defs
public import Papers.arxiv_2609_26133.Trimming

import PaperLib.Combinatorics.Hypergraph.AlonKimSpencer
import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2609_26133.Shearer

/-!
# Sampling-to-Counting Transfer and the Quantitative Nibble Comparison

This module formalizes the sampling-to-counting transfer and Section 4
(`\label{sec:nibble}`,
and the expected matching size corollary) of `main.tex`
(`arXiv:2609.26133`):

1. **Sampling-to-counting transfer**:
   converting a lower bound on the probability that an edge-sampled subhypergraph contains a large
   matching into an explicit lower bound on the count and log-count of matchings of `H`.
2. **Lovász Local Lemma degree-concentration bound**:
   under `sampleMeasure H pU` on a `d`-regular `k`-uniform hypergraph (`k ≥ 3`, `d ≥ 1`) with
   `pU = a / d`, two-sided Chernoff bounds on `sampledDegree H v` and the symmetric Lovász Local
   Lemma yield an exponential lower bound `exp (-2 |V| / ((k - 1) d + 1))` on the event that every
   vertex has sampled degree in `[(1 - ε) a, (1 + ε) a]`.
3. **Quantitative nibble comparison**:
   combining the Lovász Local Lemma concentration event, the near-regular Alon--Kim--Spencer
   near-perfect-matching bound (`alonKimSpencer_nearRegular_nearPerfectMatching`), the
   sampling-to-counting transfer, and Shearer's entropy upper bound gives the order-uniform
   asymptotic bound `U_k(d) ≤ (max 3 (k - 1) + o_d(1)) * (log log d / log d)` for `k ≥ 3`,
   together with the corresponding `avgVacancy`, expected matching size, and `Tendsto` corollaries.
4. **Joint non-vacuity witnesses**:
   instantiating both the quantitative nibble bounds and the Lovász Local Lemma concentration
   bound on the canonical regular linear hypergraph family `affineLineHypergraph`.

## Main declarations

- **Sampling-to-counting transfer**:
  `Papers.arxiv_2609_26133.card_filter_ge_of_subset_bernoulliHomMeasure`,
  `Papers.arxiv_2609_26133.card_matchings_ge_of_sampleMeasure_prob`,
  `Papers.arxiv_2609_26133.log_matchingCount_ge_of_sampleMeasure_prob`.
- **Lovász Local Lemma degree concentration**:
  `Papers.arxiv_2609_26133.exp_neg_two_mul_le_one_sub_pow`,
  `Papers.arxiv_2609_26133.prob_forall_sampledDegree_mem_Icc_ge_exp`.
- **Quantitative nibble comparison**:
  `Papers.arxiv_2609_26133.nibbleRho`, `Papers.arxiv_2609_26133.nibbleRho_def`,
  `Papers.arxiv_2609_26133.nibble_avgVacancy_eventually_le_of_nearRegular`,
  `Papers.arxiv_2609_26133.supRegularAvgVacancy_eventually_le_nibble`,
  `Papers.arxiv_2609_26133.supRegularAvgVacancy_le_nibble`,
  `Papers.arxiv_2609_26133.avgVacancy_le_nibble`,
  `Papers.arxiv_2609_26133.expected_card_matching_ge_nibble`,
  `Papers.arxiv_2609_26133.tendsto_supRegularAvgVacancy_nibble`.
- **Joint non-vacuity witnesses**:
  `Papers.arxiv_2609_26133.exists_affineLineHypergraph_nibble_witness`,
  `Papers.arxiv_2609_26133.exists_affineLineHypergraph_lll_concentration_witness`.

## Source correspondence

- `main.tex`:
  - `\label{lem:transfer}`:
    `Papers.arxiv_2609_26133.card_filter_ge_of_subset_bernoulliHomMeasure`,
    `Papers.arxiv_2609_26133.card_matchings_ge_of_sampleMeasure_prob`,
    `Papers.arxiv_2609_26133.log_matchingCount_ge_of_sampleMeasure_prob`.
  - `\label{eq:LLL-probability}`:
    `Papers.arxiv_2609_26133.exp_neg_two_mul_le_one_sub_pow`,
    `Papers.arxiv_2609_26133.prob_forall_sampledDegree_mem_Icc_ge_exp`.
  - `\label{sec:nibble}`, `\label{thm:nibble}`:
    `Papers.arxiv_2609_26133.nibbleRho`, `Papers.arxiv_2609_26133.nibbleRho_def`,
    `Papers.arxiv_2609_26133.nibble_avgVacancy_eventually_le_of_nearRegular`,
    `Papers.arxiv_2609_26133.supRegularAvgVacancy_eventually_le_nibble`,
    `Papers.arxiv_2609_26133.supRegularAvgVacancy_le_nibble`,
    `Papers.arxiv_2609_26133.avgVacancy_le_nibble`,
    `Papers.arxiv_2609_26133.tendsto_supRegularAvgVacancy_nibble`.
  - Expected matching size corollary (`sec:intro` / `subsec:results`):
    `Papers.arxiv_2609_26133.expected_card_matching_ge_nibble`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_26133

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.UniformHypergraph
open TauCeti (UniformHypergraph)
open scoped BigOperators ENNReal Topology unitInterval

/-! ### 1. Sampling-to-Counting Transfer -/

section SamplingTransfer

/-- **Sampling-to-counting transfer**: if `Ω` is a finite type,
`p ∈ (0, 1)`, `ℱ` is a finite family of subsets of `Ω`, and `sampleFinset Finset.univ ω`
contains a member `F ∈ ℱ` of cardinality `#F ≥ s` with probability at least `c` under
`bernoulliHomMeasure Ω p`, then `#{F ∈ ℱ | s ≤ #F} ≥ c * p ^ (-s)`. -/
theorem card_filter_ge_of_subset_bernoulliHomMeasure {Ω : Type*} [Fintype Ω]
    {p : unitInterval} {ℱ : Finset (Finset Ω)} {s c : ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hc : c ≤ (bernoulliHomMeasure Ω p).real
      {ω : Ω → Bool | ∃ F ∈ ℱ, s ≤ (#F : ℝ) ∧ F ⊆ sampleFinset Finset.univ ω}) :
    c * (p : ℝ) ^ (-s) ≤ (#(ℱ.filter fun F ↦ s ≤ (#F : ℝ)) : ℝ) :=
  card_filter_ge_of_prob_exists_subset_bernoulliHomMeasure hp0 hp1
    (fun F _ ↦ Finset.subset_univ F) hc

end SamplingTransfer

section MatchingTransfer

variable {k : ℕ} {V : Type*}

/-- **Matching sampling-to-counting transfer**: if under
`sampleMeasure H p` (`0 < p < 1`) the sampled edges contain a matching `M ∈ matchingsFinset H` of
cardinality at least `s` with probability at least `c`, then `H` has at least `c * p ^ (-s)`
matchings of cardinality at least `s`. -/
theorem card_matchings_ge_of_sampleMeasure_prob (H : UniformHypergraph k V) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {s c : ℝ}
    (hc : c ≤ (sampleMeasure H p).real
      {ω | ∃ M ∈ matchingsFinset H, s ≤ (#M : ℝ) ∧ M ⊆ sampledEdges H ω}) :
    c * (p : ℝ) ^ (-s) ≤ (#((matchingsFinset H).filter fun M ↦ s ≤ (#M : ℝ)) : ℝ) := by
  classical
  let emb : ↥H.edges ↪ Finset V := ⟨Subtype.val, Subtype.val_injective⟩
  let lift : Finset ↥H.edges → Finset (Finset V) := fun M' ↦ M'.map emb
  let drop : Finset (Finset V) → Finset ↥H.edges :=
    fun M ↦ H.edges.attach.filter fun e ↦ e.1 ∈ M
  have hlift_drop : ∀ M ∈ matchingsFinset H, lift (drop M) = M := by
    intro M hM
    have hME : M ⊆ H.edges := (mem_matchingsFinset_iff.mp hM).1
    ext e
    simp only [lift, drop, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨f, hf, hfe⟩ ↦ hfe ▸ hf, fun he ↦ ⟨⟨e, hME he⟩, he, rfl⟩⟩
  have hcard_drop : ∀ M ∈ matchingsFinset H, #(drop M) = #M := by
    intro M hM
    rw [← Finset.card_map emb]
    exact congrArg Finset.card (hlift_drop M hM)
  have hdrop_inj : Set.InjOn drop (matchingsFinset H : Set (Finset (Finset V))) := by
    intro M₁ hM₁ M₂ hM₂ hEq
    rw [← hlift_drop M₁ (Finset.mem_coe.mp hM₁), ← hlift_drop M₂ (Finset.mem_coe.mp hM₂), hEq]
  have hsub_iff : ∀ (ω : ↥H.edges → Bool) (M : Finset (Finset V)), M ∈ matchingsFinset H →
      (drop M ⊆ sampleFinset Finset.univ ω ↔ M ⊆ sampledEdges H ω) := by
    intro ω M hM
    have hME : M ⊆ H.edges := (mem_matchingsFinset_iff.mp hM).1
    simp only [Finset.subset_iff, drop, Finset.mem_filter, Finset.mem_attach, true_and,
      ProbabilityTheory.mem_sampleFinset, Finset.mem_univ, mem_sampledEdges_iff]
    constructor
    · intro h e heM
      exact ⟨hME heM, @h ⟨e, hME heM⟩ heM⟩
    · rintro h ⟨e, _⟩ heM
      obtain ⟨_, hω⟩ := h heM
      exact hω
  let ℱ : Finset (Finset ↥H.edges) := (matchingsFinset H).image drop
  have hevent_eq :
      {ω : ↥H.edges → Bool |
        ∃ M ∈ matchingsFinset H, s ≤ (#M : ℝ) ∧ M ⊆ sampledEdges H ω} =
        {ω : ↥H.edges → Bool |
          ∃ F ∈ ℱ, s ≤ (#F : ℝ) ∧ F ⊆ sampleFinset Finset.univ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ℱ, Finset.mem_image]
    constructor
    · rintro ⟨M, hM, hsM, hsub⟩
      refine ⟨drop M, ⟨M, hM, rfl⟩, ?_, (hsub_iff ω M hM).mpr hsub⟩
      rwa [hcard_drop M hM]
    · rintro ⟨F, ⟨M, hM, rfl⟩, hsF, hsub⟩
      refine ⟨M, hM, ?_, (hsub_iff ω M hM).mp hsub⟩
      rwa [← hcard_drop M hM]
  have hcard_filt :
      #(ℱ.filter fun F ↦ s ≤ (#F : ℝ)) =
        #((matchingsFinset H).filter fun M ↦ s ≤ (#M : ℝ)) := by
    have himg : ℱ.filter (fun F ↦ s ≤ (#F : ℝ)) =
        ((matchingsFinset H).filter fun M ↦ s ≤ (#M : ℝ)).image drop := by
      ext F
      simp only [Finset.mem_filter, ℱ, Finset.mem_image]
      constructor
      · rintro ⟨⟨M, hM, rfl⟩, hsF⟩
        exact ⟨M, ⟨hM, by rwa [← hcard_drop M hM]⟩, rfl⟩
      · rintro ⟨M, ⟨hM, hsM⟩, rfl⟩
        exact ⟨⟨M, hM, rfl⟩, by rwa [hcard_drop M hM]⟩
    rw [himg]
    exact Finset.card_image_of_injOn
      (hdrop_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  have hc' : c ≤ (bernoulliHomMeasure (↥H.edges) p).real
      {ω : ↥H.edges → Bool | ∃ F ∈ ℱ, s ≤ (#F : ℝ) ∧ F ⊆ sampleFinset Finset.univ ω} := by
    rw [← sampleMeasure_def, ← hevent_eq]
    exact hc
  have htr := card_filter_ge_of_subset_bernoulliHomMeasure hp0 hp1 hc'
  rwa [hcard_filt] at htr

/-- **Logarithmic matching count transfer**: if `0 < c`, `0 < p < 1`, and
`sampleMeasure H p` produces a matching of cardinality at least `s` with probability at least `c`,
then `Real.log c - s * Real.log (p : ℝ) ≤ Real.log (matchingCount H : ℝ)`. -/
theorem log_matchingCount_ge_of_sampleMeasure_prob (H : UniformHypergraph k V) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {s c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ (sampleMeasure H p).real
      {ω | ∃ M ∈ matchingsFinset H, s ≤ (#M : ℝ) ∧ M ⊆ sampledEdges H ω}) :
    Real.log c - s * Real.log (p : ℝ) ≤ Real.log (matchingCount H : ℝ) := by
  have hcard := card_matchings_ge_of_sampleMeasure_prob H hp0 hp1 hc
  have hle_count : (#((matchingsFinset H).filter fun M ↦ s ≤ (#M : ℝ)) : ℝ) ≤
      (matchingCount H : ℝ) := by
    rw [matchingCount_def]
    exact_mod_cast Finset.card_filter_le _ _
  have hpos_lhs : 0 < c * (p : ℝ) ^ (-s) := mul_pos hc0 (Real.rpow_pos_of_pos hp0 (-s))
  have hlog := Real.log_le_log hpos_lhs (hcard.trans hle_count)
  rw [Real.log_mul hc0.ne' (Real.rpow_pos_of_pos hp0 (-s)).ne', Real.log_rpow hp0 (-s)] at hlog
  linarith

end MatchingTransfer

/-! ### 2. Lovász Local Lemma Degree-Concentration Bound -/

section LLLDegreeConcentration

/-- Elementary exponential lower bound: for `0 ≤ x ≤ 1 / 2` and
`n : ℕ`, `Real.exp (-2 * n * x) ≤ (1 - x) ^ n`. -/
theorem exp_neg_two_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (n : ℕ) :
    Real.exp (-2 * (n : ℝ) * x) ≤ (1 - x) ^ n := by
  have h1x_pos : 0 < 1 - x := by linarith
  have hinv_le : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
    have hid : (1 - x)⁻¹ = 1 + x / (1 - x) := by
      field_simp [h1x_pos.ne']
      ring
    have hfrac : x / (1 - x) ≤ 2 * x := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - x := by linarith
      calc x / (1 - x) ≤ x / (1 / 2) := div_le_div_of_nonneg_left hx0 (by norm_num) hhalf
        _ = 2 * x := by ring
    have hexp : 1 + x / (1 - x) ≤ Real.exp (2 * x) := by
      linarith [Real.add_one_le_exp (2 * x)]
    exact hid ▸ hexp
  have hstep : Real.exp (-2 * x) ≤ 1 - x := by
    rw [show (-2 * x : ℝ) = -(2 * x) by ring, Real.exp_neg]
    exact (inv_le_of_inv_le₀ h1x_pos hinv_le).trans_eq rfl
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep n
  rwa [← Real.exp_nat_mul, show (n : ℝ) * (-2 * x) = -2 * (n : ℝ) * x by ring] at hpow

private lemma measurable_blockSigma_sampledDegree {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (v : V) :
    Measurable[TauCeti.Probability.blockSigma (fun e (ω : ↥H.edges → Bool) ↦ ω e)
      {e : ↥H.edges | v ∈ e.1}] (fun ω ↦ sampledDegree H v ω) := by
  let Ξ : ↥H.edges → (↥H.edges → Bool) → Bool := fun e ω ↦ ω e
  let S : Set ↥H.edges := {e : ↥H.edges | v ∈ e.1}
  let F : Finset ↥H.edges := H.edges.attach.filter fun e ↦ v ∈ e.1
  have hsum_eq : (fun ω : ↥H.edges → Bool ↦ sampledDegree H v ω) =
      fun ω ↦ ∑ e ∈ F, if ω e then (1 : ℕ) else 0 := by
    ext ω
    rw [sampledDegree_def]
    have hmap : H.incEdges v ∩ sampledEdges H ω =
        (ProbabilityTheory.sampleFinset F ω).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext e
      simp only [Finset.mem_inter, mem_incEdges_iff, mem_sampledEdges_iff, Finset.mem_map,
        ProbabilityTheory.mem_sampleFinset, F, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨he, hve⟩, ⟨_, hω⟩⟩ ↦ ⟨⟨e, he⟩, ⟨hve, hω⟩, rfl⟩,
        fun ⟨⟨f, hf⟩, ⟨hvf, hω⟩, hfe⟩ ↦ hfe ▸ ⟨⟨hf, hvf⟩, ⟨hf, hω⟩⟩⟩
    rw [hmap, Finset.card_map, ProbabilityTheory.card_sampleFinset_eq_sum]
  rw [hsum_eq]
  have hterm : ∀ e ∈ F, Measurable[TauCeti.Probability.blockSigma Ξ S]
      (fun ω : ↥H.edges → Bool ↦ if ω e then (1 : ℕ) else 0) := by
    intro e he
    have heS : e ∈ S := (Finset.mem_filter.mp he).2
    have hmeas_e : Measurable[TauCeti.Probability.blockSigma Ξ S] (Ξ e) :=
      TauCeti.Probability.measurable_blockSigma_of_mem heS
    exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℕ) else 0)).comp hmeas_e
  let m : MeasurableSpace (↥H.edges → Bool) := TauCeti.Probability.blockSigma Ξ S
  have hsum_meas : ∀ G : Finset ↥H.edges,
      (∀ e ∈ G, Measurable[m] (fun ω : ↥H.edges → Bool ↦ if ω e then (1 : ℕ) else 0)) →
      Measurable[m] (fun ω : ↥H.edges → Bool ↦ ∑ e ∈ G, if ω e then (1 : ℕ) else 0) := by
    intro G; induction G using Finset.induction_on with
    | empty =>
      intro _; simpa only [Finset.sum_empty] using
        (@measurable_const ℕ (↥H.edges → Bool) inferInstance m 0)
    | insert a s ha ih =>
      intro hG; simp_rw [Finset.sum_insert ha]
      exact (measurable_of_countable (fun p : ℕ × ℕ ↦ p.1 + p.2)).comp
        ((hG a (Finset.mem_insert_self a s)).prodMk
          (ih fun e he ↦ hG e (Finset.mem_insert_of_mem he)))
  exact hsum_meas F hterm

private lemma outNeighborFinsetIn_card_le_of_regular {k d : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (hreg : ∀ v : V, H.degree v = d) (u : V) :
    ((⟨fun x y : V ↦ ¬ Disjoint {e : ↥H.edges | x ∈ e.1} {e : ↥H.edges | y ∈ e.1}⟩ :
      Digraph V).outNeighborFinsetIn Finset.univ u).card ≤ (k - 1) * d := by
  classical
  let D : Digraph V := ⟨fun x y ↦ ¬ Disjoint {e : ↥H.edges | x ∈ e.1} {e : ↥H.edges | y ∈ e.1}⟩
  have hsub : D.outNeighborFinsetIn Finset.univ u ⊆ (H.incEdges u).biUnion fun e ↦ e.erase u := by
    intro v hv
    rw [Digraph.mem_outNeighborFinsetIn] at hv
    obtain ⟨_, hvu, hadj⟩ := hv
    obtain ⟨e, hue, hve⟩ := Set.not_disjoint_iff.mp hadj
    exact Finset.mem_biUnion.mpr ⟨e.1, mem_incEdges_iff.mpr ⟨e.2, hue⟩,
      Finset.mem_erase.mpr ⟨hvu, hve⟩⟩
  calc (D.outNeighborFinsetIn Finset.univ u).card
      ≤ ((H.incEdges u).biUnion fun e ↦ e.erase u).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ H.incEdges u, (e.erase u).card := Finset.card_biUnion_le
    _ = ∑ _e ∈ H.incEdges u, (k - 1) := Finset.sum_congr rfl fun e he ↦ by
        obtain ⟨heE, hue⟩ := mem_incEdges_iff.mp he
        rw [Finset.card_erase_of_mem hue, H.edge_card e heE]
    _ = (k - 1) * d := by
        rw [Finset.sum_const, ← degree_def, hreg u, smul_eq_mul, mul_comm]

private lemma lll_poly_criterion_nibble {k d : ℕ} (hk : 3 ≤ k) (hd : 1 ≤ d) :
    let d' : ℕ := (k - 1) * d
    2 * ((k : ℝ) * (d : ℝ)) ^ (-4 : ℤ) * ((d' : ℝ) + 1) *
      (((d' : ℝ) + 1) / (d' : ℝ)) ^ d' ≤ 1 := by
  intro d'
  have hd'_ge1 : 1 ≤ d' := Nat.mul_pos (by omega) hd
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'_ge1
  have hkd_ge3 : (3 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hkd_pos : (0 : ℝ) < (k : ℝ) * (d : ℝ) := by linarith
  have hpow_le_exp : (((d' : ℝ) + 1) / (d' : ℝ)) ^ d' ≤ Real.exp 1 := by
    rw [show ((d' : ℝ) + 1) / (d' : ℝ) = 1 + (d' : ℝ)⁻¹ by field_simp [hd'_pos.ne']]
    exact Real.one_add_inv_pow_le_exp
  have hexp_lt3 : Real.exp 1 < 3 :=
    Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)
  have hd'1_le : (d' : ℝ) + 1 ≤ (k : ℝ) * (d : ℝ) := by
    have hnat : (k - 1) * d + 1 ≤ k * d := by
      have : (k - 1) * d + d = k * d := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      omega
    exact_mod_cast hnat
  have hstep1 : 2 * ((k : ℝ) * (d : ℝ)) ^ (-4 : ℤ) * ((d' : ℝ) + 1) *
      (((d' : ℝ) + 1) / (d' : ℝ)) ^ d' ≤
      2 * ((k : ℝ) * (d : ℝ)) ^ (-4 : ℤ) * ((k : ℝ) * (d : ℝ)) * 3 := by
    gcongr
    exact hpow_le_exp.trans hexp_lt3.le
  have hstep2 : 2 * ((k : ℝ) * (d : ℝ)) ^ (-4 : ℤ) * ((k : ℝ) * (d : ℝ)) * 3 =
      6 / ((k : ℝ) * (d : ℝ)) ^ 3 := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    field_simp [hkd_pos.ne']
    ring
  have hstep3 : 6 / ((k : ℝ) * (d : ℝ)) ^ 3 ≤ 1 := by
    rw [div_le_one (pow_pos hkd_pos 3)]
    have hcube : (27 : ℝ) ≤ ((k : ℝ) * (d : ℝ)) ^ 3 := by
      calc (27 : ℝ) = 3 ^ 3 := by norm_num
        _ ≤ ((k : ℝ) * (d : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hkd_ge3 3
    linarith
  exact hstep1.trans (hstep2.symm ▸ hstep3)

/-- **Lovász Local Lemma degree-concentration bound**: on a nonempty
`d`-regular `k`-uniform hypergraph `H` (`k ≥ 3`, `d ≥ 1`), when `0 < a < d`, `(pU : ℝ) = a / d`,
and `ε = sqrt (12 log (k d) / a) ≤ 1`, all sampled degrees lie simultaneously in
`[(1 - ε) a, (1 + ε) a]` with probability at least `exp (-2 |V| / ((k - 1) d + 1))`. -/
theorem prob_forall_sampledDegree_mem_Icc_ge_exp {k d : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (hk : 3 ≤ k) (hd : 1 ≤ d) (hne : H.edges.Nonempty) (hreg : ∀ v : V, H.degree v = d)
    {a : ℕ} (ha0 : 0 < a) (had : a < d) {pU : unitInterval} (hpU : (pU : ℝ) = (a : ℝ) / (d : ℝ))
    (hε1 : Real.sqrt (12 * Real.log ((k : ℝ) * (d : ℝ)) / (a : ℝ)) ≤ 1) :
    let ε : ℝ := Real.sqrt (12 * Real.log ((k : ℝ) * (d : ℝ)) / (a : ℝ))
    Real.exp (-2 * (Fintype.card V : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1)) ≤
      (sampleMeasure H pU).real
        {ω | ∀ v : V, (1 - ε) * (a : ℝ) ≤ (sampledDegree H v ω : ℝ) ∧
          (sampledDegree H v ω : ℝ) ≤ (1 + ε) * (a : ℝ)} := by
  classical
  intro ε
  let P : Measure (↥H.edges → Bool) := sampleMeasure H pU
  let Ξ : ↥H.edges → (↥H.edges → Bool) → Bool := fun e ω ↦ ω e
  let S : V → Set ↥H.edges := fun v ↦ {e : ↥H.edges | v ∈ e.1}
  let A : V → Set (↥H.edges → Bool) := fun v ↦
    {ω | (sampledDegree H v ω : ℝ) < (1 - ε) * (a : ℝ) ∨
      (1 + ε) * (a : ℝ) < (sampledDegree H v ω : ℝ)}
  let D : Digraph V := ⟨fun u v ↦ ¬ Disjoint (S u) (S v)⟩
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
  have hd_pos : (0 : ℝ) < (d : ℝ) := ha_pos.trans (by exact_mod_cast had)
  have hkd_ge3 : (3 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by
    have hE_pos : 0 < k * #H.edges := Nat.mul_pos (by omega) (Finset.card_pos.mpr hne)
    rw [regular_mul_card_edges_eq hreg] at hE_pos
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.pos_of_mul_pos_left hE_pos)
    nlinarith
  have hkd_pos : (0 : ℝ) < (k : ℝ) * (d : ℝ) := by linarith
  have hlog_pos : 0 < Real.log ((k : ℝ) * (d : ℝ)) := Real.log_pos (by linarith)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hε_sq : (a : ℝ) * ε ^ 2 = 12 * Real.log ((k : ℝ) * (d : ℝ)) := by
    have hnn : 0 ≤ 12 * Real.log ((k : ℝ) * (d : ℝ)) / (a : ℝ) := by positivity
    dsimp only [ε]
    rw [Real.sq_sqrt hnn]
    field_simp [ha_pos.ne']
  have hΞ_meas : ∀ e : ↥H.edges, Measurable (Ξ e) := fun e ↦ measurable_pi_apply e
  have hΞ_indep : iIndepFun Ξ P := by
    dsimp only [P, Ξ]
    rw [sampleMeasure_def, ProbabilityTheory.bernoulliHomMeasure_def]
    exact ProbabilityTheory.iIndepFun_eval_bernoulliProdMeasure _
  have hA_supp : ∀ v : V, MeasurableSet[TauCeti.Probability.blockSigma Ξ (S v)] (A v) := by
    intro v
    let Bset : Set ℕ := {m : ℕ | (m : ℝ) < (1 - ε) * (a : ℝ) ∨ (1 + ε) * (a : ℝ) < (m : ℝ)}
    have hpre : A v = (fun ω ↦ sampledDegree H v ω) ⁻¹' Bset := rfl
    rw [hpre]
    exact MeasurableSet.preimage MeasurableSet.of_discrete (measurable_blockSigma_sampledDegree H v)
  have hD : IsEventDependencyDigraph D A P :=
    ProbabilityTheory.isEventDependencyDigraph_of_blockSigma hΞ_meas hΞ_indep S hA_supp
      fun _ _ _ hnd ↦ hnd
  have hp_bound : ∀ v ∈ (Finset.univ : Finset V),
      P.real (A v) ≤ 2 * ((k : ℝ) * (d : ℝ)) ^ (-4 : ℤ) := by
    intro v _
    have hlaw : HasLaw (fun ω ↦ sampledDegree H v ω) Bin(d, pU) P := by
      simpa only [hreg v] using hasLaw_sampledDegree H v pU
    have hmean1 : (pU : ℝ) * (d : ℝ) = (a : ℝ) := by
      rw [hpU]; field_simp [hd_pos.ne']
    have hmean2 : (d : ℝ) * (pU : ℝ) = (a : ℝ) := by
      rw [mul_comm, hmean1]
    have hlower : P.real {ω | (sampledDegree H v ω : ℝ) < (1 - ε) * (a : ℝ)} ≤
        Real.exp (-((a : ℝ) * ε ^ 2 / 2)) := by
      have h :=
        ProbabilityTheory.measureReal_lt_one_sub_mul_le_exp_of_hasLaw_binomial hlaw hε_pos.le
      rw [hmean1] at h
      refine h.trans_eq ?_
      congr 1; ring
    have hupper : P.real {ω | (1 + ε) * (a : ℝ) < (sampledDegree H v ω : ℝ)} ≤
        Real.exp (-((a : ℝ) * ε ^ 2 / 3)) := by
      have h := chernoff_upper_gt hlaw hε_pos hε1
      rw [hmean2] at h
      exact h.trans_eq (by congr 1; ring)
    have hexp_eq : Real.exp (-((a : ℝ) * ε ^ 2 / 3)) = ((k : ℝ) * (d : ℝ)) ^ (-4 : ℤ) := by
      have harg : -((a : ℝ) * ε ^ 2 / 3) = ((-4 : ℤ) : ℝ) * Real.log ((k : ℝ) * (d : ℝ)) := by
        rw [hε_sq]; push_cast; ring
      rw [harg, mul_comm, ← Real.rpow_def_of_pos hkd_pos, Real.rpow_intCast]
    have hlower' : P.real {ω | (sampledDegree H v ω : ℝ) < (1 - ε) * (a : ℝ)} ≤
        ((k : ℝ) * (d : ℝ)) ^ (-4 : ℤ) := by
      refine hlower.trans (le_trans (Real.exp_le_exp.mpr ?_) hexp_eq.le)
      have hnn : 0 ≤ (a : ℝ) * ε ^ 2 := by positivity
      linarith
    have hAv_eq : A v = {ω | (sampledDegree H v ω : ℝ) < (1 - ε) * (a : ℝ)} ∪
        {ω | (1 + ε) * (a : ℝ) < (sampledDegree H v ω : ℝ)} := rfl
    rw [hAv_eq]
    calc P.real ({ω | (sampledDegree H v ω : ℝ) < (1 - ε) * (a : ℝ)} ∪
          {ω | (1 + ε) * (a : ℝ) < (sampledDegree H v ω : ℝ)})
        ≤ P.real {ω | (sampledDegree H v ω : ℝ) < (1 - ε) * (a : ℝ)} +
            P.real {ω | (1 + ε) * (a : ℝ) < (sampledDegree H v ω : ℝ)} :=
          measureReal_union_le _ _
      _ ≤ ((k : ℝ) * (d : ℝ)) ^ (-4 : ℤ) + ((k : ℝ) * (d : ℝ)) ^ (-4 : ℤ) :=
          add_le_add hlower' (hupper.trans_eq hexp_eq)
      _ = 2 * ((k : ℝ) * (d : ℝ)) ^ (-4 : ℤ) := by ring
  let d' : ℕ := (k - 1) * d
  have hd'_ge1 : 1 ≤ d' := Nat.mul_pos (by omega) hd
  have hdeg : ∀ v ∈ (Finset.univ : Finset V), (D.outNeighborFinsetIn Finset.univ v).card ≤ d' :=
    fun v _ ↦ outNeighborFinsetIn_card_le_of_regular H hreg v
  have hlll := ProbabilityTheory.symmetric_lovasz_local_lemma_poly_le hD hd'_ge1 hp_bound hdeg
    (lll_poly_criterion_nibble hk hd)
  have hx0 : 0 ≤ 1 / ((d' : ℝ) + 1) := by positivity
  have hx1 : 1 / ((d' : ℝ) + 1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (d' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hd'_ge1
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hexp_le := exp_neg_two_mul_le_one_sub_pow hx0 hx1 (Fintype.card V)
  rw [Finset.card_univ] at hlll
  have hcast_d' : (d' : ℝ) + 1 = ((k : ℝ) - 1) * (d : ℝ) + 1 := by
    dsimp only [d']
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have harg_eq : -2 * (Fintype.card V : ℝ) * (1 / ((d' : ℝ) + 1)) =
      -2 * (Fintype.card V : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) := by
    rw [← hcast_d']; ring
  have hinter_eq : (⋂ v ∈ (Finset.univ : Finset V), (A v)ᶜ) =
      {ω | ∀ v : V, (1 - ε) * (a : ℝ) ≤ (sampledDegree H v ω : ℝ) ∧
        (sampledDegree H v ω : ℝ) ≤ (1 + ε) * (a : ℝ)} := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_univ, Set.mem_compl_iff, Set.mem_ofPred_eq,
      forall_true_left, A, not_or, not_lt]
  rw [← harg_eq, ← hinter_eq]
  exact hexp_le.trans hlll

end LLLDegreeConcentration

/-! ### 3. Quantitative Nibble Comparison -/

section NibbleTheorem

/-- The leading nibble coefficient `ρ_k = max 3 (k - 1)` in `\label{thm:nibble}`. -/
noncomputable def nibbleRho (k : ℕ) : ℝ := max 3 ((k : ℝ) - 1)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.nibbleRho`. -/
lemma nibbleRho_def (k : ℕ) : nibbleRho k = max 3 ((k : ℝ) - 1) := rfl

private lemma nibble_parameters_exist {k : ℕ} (hk : 3 ≤ k) {θ₀ ζ : ℝ}
    (hθ₀_pos : 0 < θ₀) (hζ : 0 < ζ) :
    ∃ t s θ : ℝ,
      3 < t ∧ t ≤ nibbleRho k + ζ / 2 ∧ t < nibbleRho k + ζ ∧ 0 < s ∧ 1 + s < t / ((k : ℝ) - 1) ∧
      1 + 2 * (1 + s) < t ∧ 0 < θ ∧ θ < θ₀ ∧ 1 < (1 + s) * (1 - θ) := by
  let t : ℝ := nibbleRho k + ζ / 2
  have hrho3 : 3 ≤ nibbleRho k := le_max_left 3 ((k : ℝ) - 1)
  have hrhok : (k : ℝ) - 1 ≤ nibbleRho k := le_max_right 3 ((k : ℝ) - 1)
  have ht3 : 3 < t := by dsimp only [t]; linarith
  have ht_half : t ≤ nibbleRho k + ζ / 2 := le_rfl
  have htζ : t < nibbleRho k + ζ := by dsimp only [t]; linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have htk : 1 < t / ((k : ℝ) - 1) := by
    rw [one_lt_div hk1_pos]; dsimp only [t]; linarith
  have ht2 : 1 < (t - 1) / 2 := by linarith
  let b : ℝ := min (t / ((k : ℝ) - 1)) ((t - 1) / 2)
  have hb1 : 1 < b := lt_min htk ht2
  let s : ℝ := (b - 1) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have h1s_lt_b : 1 + s < b := by dsimp only [s]; linarith
  have h1s_k : 1 + s < t / ((k : ℝ) - 1) := h1s_lt_b.trans_le (min_le_left _ _)
  have h1s_t : 1 + 2 * (1 + s) < t := by
    have hlt : 1 + s < (t - 1) / 2 := h1s_lt_b.trans_le (min_le_right _ _)
    linarith
  let θ : ℝ := min (θ₀ / 2) (s / (2 * (1 + s)))
  have hθ_pos : 0 < θ := lt_min (half_pos hθ₀_pos) (div_pos hs_pos (by positivity))
  have hθ_lt : θ < θ₀ := (min_le_left _ _).trans_lt (half_lt_self hθ₀_pos)
  have hprod : 1 < (1 + s) * (1 - θ) := by
    have h1s_pos : 0 < 1 + s := by linarith
    have hθ_le : θ ≤ s / (2 * (1 + s)) := min_le_right _ _
    have hmul : (1 + s) * θ ≤ s / 2 := by
      calc (1 + s) * θ
          ≤ (1 + s) * (s / (2 * (1 + s))) := mul_le_mul_of_nonneg_left hθ_le h1s_pos.le
        _ = s / 2 := by field_simp [h1s_pos.ne']
    nlinarith
  exact ⟨t, s, θ, ht3, ht_half, htζ, hs_pos, h1s_k, h1s_t, hθ_pos, hθ_lt, hprod⟩

private lemma tendsto_log_natCast_atTop : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_rpow_div_rpow_natCast {r s : ℝ} (hs : 0 < s) :
    Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ)) ^ r / Real.log (d : ℝ) ^ s) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero).comp tendsto_log_natCast_atTop

private lemma eventually_log_rpow_lt_self (r : ℝ) :
    ∀ᶠ d : ℕ in atTop, Real.log (d : ℝ) ^ r < (d : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop r one_pos).tendsto_div_nhds_zero
  simp only [Real.rpow_one] at h
  filter_upwards [eventually_ge_atTop 1,
    (h.comp tendsto_natCast_atTop_atTop).eventually_lt_const zero_lt_one] with d hd hlt
  exact (div_lt_one (by exact_mod_cast hd)).mp hlt

private lemma eventually_nibble_regime {k : ℕ} (hk : 3 ≤ k) {A t s θ a₀ ζ : ℝ}
    (hA : 1 ≤ A) (hs : 0 < s) (h1s_k : 1 + s < t / ((k : ℝ) - 1))
    (h1s_t : 1 + 2 * (1 + s) < t) (hprod : 1 < (1 + s) * (1 - θ)) (hζ : 0 < ζ) :
    ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      let L : ℝ := Real.log (d : ℝ)
      let a : ℕ := Nat.floor (L ^ t)
      let B : ℝ := L ^ (1 + s)
      let ε : ℝ := Real.sqrt (12 * Real.log ((k : ℝ) * (d : ℝ)) / (a : ℝ))
      let ν : ℝ := B ^ (-1 + θ) * (Real.log (a : ℝ)) ^ A
      1 < L ∧ 1 ≤ Real.log L ∧ a₀ ≤ (a : ℝ) ∧ 10 ≤ a ∧ a < d ∧
        1 ≤ B ∧ B ≤ (a : ℝ) ^ (((k : ℝ) - 1)⁻¹) ∧ B * ε ≤ 1 ∧
        0 ≤ ν ∧ ν < 1 ∧
        Real.log 2 + ν * L + 2 * (k : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) ≤
          (ζ / 2) * Real.log L := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let Lfn : ℕ → ℝ := fun d ↦ Real.log (d : ℝ)
  have hL_ev2 : ∀ᶠ d : ℕ in atTop, 2 ≤ Lfn d := tendsto_log_natCast_atTop.eventually_ge_atTop 2
  have hLL_ev1 : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (Lfn d) :=
    (Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop).eventually_ge_atTop 1
  have hLt_ev : ∀ᶠ d : ℕ in atTop, max 10 a₀ + 1 ≤ Lfn d ^ t :=
    ((tendsto_rpow_atTop (by linarith : 0 < t)).comp
      tendsto_log_natCast_atTop).eventually_ge_atTop (max 10 a₀ + 1)
  have hLt_lt_d : ∀ᶠ d : ℕ in atTop, Lfn d ^ t < (d : ℝ) := eventually_log_rpow_lt_self t
  have hlogk_le_L : ∀ᶠ d : ℕ in atTop, Real.log (k : ℝ) ≤ Lfn d :=
    tendsto_log_natCast_atTop.eventually_ge_atTop (Real.log (k : ℝ))
  let γ₁ : ℝ := t / ((k : ℝ) - 1) - (1 + s)
  have hγ₁ : 0 < γ₁ := sub_pos.mpr h1s_k
  have hγ₁_ev : ∀ᶠ d : ℕ in atTop, (2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) ≤ Lfn d ^ γ₁ :=
    ((tendsto_rpow_atTop hγ₁).comp tendsto_log_natCast_atTop).eventually_ge_atTop
      ((2 : ℝ) ^ (((k : ℝ) - 1)⁻¹))
  let γ₂ : ℝ := t - (1 + 2 * (1 + s))
  have hγ₂ : 0 < γ₂ := sub_pos.mpr h1s_t
  have hγ₂_ev : ∀ᶠ d : ℕ in atTop, 48 ≤ Lfn d ^ γ₂ :=
    ((tendsto_rpow_atTop hγ₂).comp tendsto_log_natCast_atTop).eventually_ge_atTop 48
  let δexp : ℝ := (1 + s) * (1 - θ) - 1
  have hδexp : 0 < δexp := sub_pos.mpr hprod
  have hνL_tendsto :
      Tendsto (fun d : ℕ ↦ t ^ A * (Real.log (Lfn d) ^ A / Lfn d ^ δexp)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_log_rpow_div_rpow_natCast (r := A) hδexp)
  have hνL_ev : ∀ᶠ d : ℕ in atTop,
      t ^ A * (Real.log (Lfn d) ^ A / Lfn d ^ δexp) < min (1 / 2) (ζ / 6) :=
    hνL_tendsto.eventually_lt_const (lt_min (by norm_num) (by linarith))
  have hconst_ev : ∀ᶠ d : ℕ in atTop,
      Real.log 2 + 2 * (k : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) ≤ (ζ / 3) * Real.log (Lfn d) := by
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop).eventually_ge_atTop
      ((Real.log 2 + 2 * (k : ℝ)) / (ζ / 3)), eventually_ge_atTop 1] with d hLL hd1
    have hden_ge1 : (1 : ℝ) ≤ ((k : ℝ) - 1) * (d : ℝ) + 1 := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    have hfrac : 2 * (k : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) ≤ 2 * (k : ℝ) :=
      div_le_self (by positivity) hden_ge1
    have hmul : Real.log 2 + 2 * (k : ℝ) ≤ (ζ / 3) * Real.log (Lfn d) := by
      have := mul_le_mul_of_nonneg_left hLL (by linarith : 0 ≤ ζ / 3)
      rwa [mul_div_cancel₀ _ (by linarith : (ζ / 3 : ℝ) ≠ 0)] at this
    linarith
  have hall_ev := (eventually_ge_atTop 3).and (hL_ev2.and (hLL_ev1.and (hLt_ev.and
    (hLt_lt_d.and (hlogk_le_L.and (hγ₁_ev.and (hγ₂_ev.and (hνL_ev.and hconst_ev))))))))
  obtain ⟨d₀, hd₀⟩ := hall_ev.exists_forall_of_atTop
  refine ⟨max 3 d₀, le_max_left 3 d₀, fun d hd ↦ ?_⟩
  obtain ⟨hd3, hL2, hLL1, hLt_ge, hLt_d, hlogk, hγ₁_le, hγ₂_le, hνL_lt, hconst_le⟩ :=
    hd₀ d ((le_max_right 3 d₀).trans hd)
  dsimp only [Lfn] at hL2 hLL1 hLt_ge hLt_d hlogk hγ₁_le hγ₂_le hνL_lt hconst_le
  set L : ℝ := Real.log (d : ℝ)
  set a : ℕ := Nat.floor (L ^ t)
  set B : ℝ := L ^ (1 + s)
  set ε : ℝ := Real.sqrt (12 * Real.log ((k : ℝ) * (d : ℝ)) / (a : ℝ))
  set ν : ℝ := B ^ (-1 + θ) * (Real.log (a : ℝ)) ^ A
  have hL_pos : 0 < L := by linarith
  have hLt_nn : 0 ≤ L ^ t := Real.rpow_nonneg hL_pos.le t
  have ha_gt : L ^ t - 1 < (a : ℝ) := by
    dsimp only [a]; linarith [Nat.lt_floor_add_one (L ^ t)]
  have ha_le_Lt : (a : ℝ) ≤ L ^ t := Nat.floor_le hLt_nn
  have ha_ge_max : max 10 a₀ ≤ (a : ℝ) := by linarith
  have ha₀_le : a₀ ≤ (a : ℝ) := (le_max_right 10 a₀).trans ha_ge_max
  have ha10 : 10 ≤ a := by
    have : (10 : ℝ) ≤ (a : ℝ) := (le_max_left 10 a₀).trans ha_ge_max
    exact_mod_cast this
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have ha_lt_d : a < d := by
    have : (a : ℝ) < (d : ℝ) := ha_le_Lt.trans_lt hLt_d
    exact_mod_cast this
  have ha_ge_half : (1 / 2 : ℝ) * L ^ t ≤ (a : ℝ) := by
    have h10 : (10 : ℝ) ≤ max 10 a₀ := le_max_left 10 a₀
    linarith
  have hB1 : 1 ≤ B := Real.one_le_rpow (by linarith) (by linarith)
  have hBa : B ≤ (a : ℝ) ^ (((k : ℝ) - 1)⁻¹) := by
    have hhalf_pow : (1 / 2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * (2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have hpow_le : ((1 / 2 : ℝ) * L ^ t) ^ (((k : ℝ) - 1)⁻¹) ≤ (a : ℝ) ^ (((k : ℝ) - 1)⁻¹) :=
      Real.rpow_le_rpow (by positivity) ha_ge_half (inv_pos.mpr hk1_pos).le
    have hdecomp : ((1 / 2 : ℝ) * L ^ t) ^ (((k : ℝ) - 1)⁻¹) =
        ((1 / 2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * L ^ γ₁) * B := by
      rw [Real.mul_rpow (by norm_num) hLt_nn, ← Real.rpow_mul hL_pos.le]
      dsimp only [B]
      rw [mul_assoc, ← Real.rpow_add hL_pos, show γ₁ + (1 + s) = t * ((k : ℝ) - 1)⁻¹ by
        dsimp only [γ₁]; ring]
    have hcoef : 1 ≤ (1 / 2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * L ^ γ₁ := by
      calc (1 : ℝ)
          = (1 / 2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * (2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) := hhalf_pow.symm
        _ ≤ (1 / 2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * L ^ γ₁ :=
          mul_le_mul_of_nonneg_left hγ₁_le (Real.rpow_nonneg (by norm_num) _)
    calc B = 1 * B := (one_mul B).symm
      _ ≤ ((1 / 2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * L ^ γ₁) * B :=
          mul_le_mul_of_nonneg_right hcoef (by linarith)
      _ = ((1 / 2 : ℝ) * L ^ t) ^ (((k : ℝ) - 1)⁻¹) := hdecomp.symm
      _ ≤ (a : ℝ) ^ (((k : ℝ) - 1)⁻¹) := hpow_le
  have hBε : B * ε ≤ 1 := by
    have hkd_log : Real.log ((k : ℝ) * (d : ℝ)) ≤ 2 * L := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      rw [Real.log_mul hk_pos.ne' hd_pos.ne']
      linarith
    have hkd_log_nn : 0 ≤ Real.log ((k : ℝ) * (d : ℝ)) :=
      Real.log_nonneg (by
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        nlinarith)
    have hsq_le : (B * ε) ^ 2 ≤ 1 := by
      have harg_nn : 0 ≤ 12 * Real.log ((k : ℝ) * (d : ℝ)) / (a : ℝ) :=
        div_nonneg (mul_nonneg (by norm_num) hkd_log_nn) ha_pos.le
      rw [mul_pow, show ε ^ 2 = 12 * Real.log ((k : ℝ) * (d : ℝ)) / (a : ℝ) from
        Real.sq_sqrt harg_nn]
      have h1 : B ^ 2 * (12 * Real.log ((k : ℝ) * (d : ℝ)) / (a : ℝ)) ≤
          L ^ (2 * (1 + s)) * (24 * L / ((1 / 2 : ℝ) * L ^ t)) := by
        have hBsq : B ^ 2 = L ^ (2 * (1 + s)) := by
          dsimp only [B]
          rw [← Real.rpow_natCast (L ^ (1 + s)) 2, ← Real.rpow_mul hL_pos.le]
          congr 1; ring
        rw [hBsq]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hL_pos.le _)
        exact div_le_div₀ (by positivity) (by linarith) (by positivity) ha_ge_half
      have h2 : L ^ (2 * (1 + s)) * (24 * L / ((1 / 2 : ℝ) * L ^ t)) = 48 * (L ^ γ₂)⁻¹ := by
        have hpow_eq : L ^ (2 * (1 + s)) * L / L ^ t = (L ^ γ₂)⁻¹ := by
          rw [← Real.rpow_neg hL_pos.le]
          nth_rw 2 [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos, ← Real.rpow_sub hL_pos]
          congr 1; dsimp only [γ₂]; ring
        calc L ^ (2 * (1 + s)) * (24 * L / ((1 / 2 : ℝ) * L ^ t))
            = 48 * (L ^ (2 * (1 + s)) * L / L ^ t) := by ring
          _ = 48 * (L ^ γ₂)⁻¹ := by rw [hpow_eq]
      have h3 : 48 * (L ^ γ₂)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hL_pos γ₂)]
        exact hγ₂_le
      exact h1.trans (h2.symm ▸ h3)
    have hBε_nn : 0 ≤ B * ε := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    nlinarith
  have ha1_real : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
  have hlog_a_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg ha1_real
  have hν_nn : 0 ≤ ν :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hlog_a_nn _)
  have hνL_bound : ν * L ≤ t ^ A * (Real.log L ^ A / L ^ δexp) := by
    have hlog_a_le : Real.log (a : ℝ) ≤ t * Real.log L := by
      calc Real.log (a : ℝ) ≤ Real.log (L ^ t) := Real.log_le_log ha_pos ha_le_Lt
        _ = t * Real.log L := Real.log_rpow hL_pos t
    have hlog_pow : Real.log (a : ℝ) ^ A ≤ t ^ A * Real.log L ^ A := by
      calc Real.log (a : ℝ) ^ A ≤ (t * Real.log L) ^ A :=
            Real.rpow_le_rpow hlog_a_nn hlog_a_le (by linarith)
        _ = t ^ A * Real.log L ^ A := Real.mul_rpow (by linarith) (by linarith)
    have hB_eq : B ^ (-1 + θ) * L = (L ^ δexp)⁻¹ := by
      dsimp only [B]
      rw [← Real.rpow_mul hL_pos.le, ← Real.rpow_neg hL_pos.le]
      nth_rw 2 [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos]
      congr 1; dsimp only [δexp]; ring
    calc ν * L = (B ^ (-1 + θ) * L) * Real.log (a : ℝ) ^ A := by dsimp only [ν]; ring
      _ = (L ^ δexp)⁻¹ * Real.log (a : ℝ) ^ A := by rw [hB_eq]
      _ ≤ (L ^ δexp)⁻¹ * (t ^ A * Real.log L ^ A) :=
          mul_le_mul_of_nonneg_left hlog_pow (inv_nonneg.mpr (Real.rpow_nonneg hL_pos.le _))
      _ = t ^ A * (Real.log L ^ A / L ^ δexp) := by ring
  have hνL_small : ν * L < min (1 / 2) (ζ / 6) := hνL_bound.trans_lt hνL_lt
  have hν_lt1 : ν < 1 := by
    have : ν * 1 ≤ ν * L := mul_le_mul_of_nonneg_left (by linarith) hν_nn
    linarith [hνL_small.trans_le (min_le_left _ _)]
  have hfinal : Real.log 2 + ν * L + 2 * (k : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) ≤
      (ζ / 2) * Real.log L := by
    have hνζ : ν * L ≤ (ζ / 6) * Real.log L := by
      calc ν * L ≤ ζ / 6 := (hνL_small.trans_le (min_le_right _ _)).le
        _ = (ζ / 6) * 1 := (mul_one _).symm
        _ ≤ (ζ / 6) * Real.log L := mul_le_mul_of_nonneg_left hLL1 (by linarith)
    linarith
  exact ⟨by linarith, hLL1, ha₀_le, ha10, ha_lt_d, hB1, hBa, hBε, hν_nn, hν_lt1, hfinal⟩

private lemma nibble_avgVacancy_le_of_good_params {k d n : ℕ} (hk : 3 ≤ k) (hd : 1 ≤ d)
    (H : UniformHypergraph k (Fin n)) (hne : H.edges.Nonempty) (hlin : H.IsLinear)
    (hreg : ∀ v : Fin n, H.degree v = d)
    {A θ a₀ t sig ζ : ℝ}
    (haksθ : ∀ (a ε B : ℝ), a₀ ≤ a → 0 ≤ ε → 1 ≤ B → B ≤ a ^ (((k : ℝ) - 1)⁻¹) → B * ε ≤ 1 →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H' : UniformHypergraph k V),
        H'.IsLinear →
        (∀ v : V, (1 - ε) * a ≤ (H'.degree v : ℝ) ∧ (H'.degree v : ℝ) ≤ (1 + ε) * a) →
        ∃ M : Finset (Finset V),
          M ⊆ H'.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
            ((Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
              (Fintype.card V : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
            (#(Finset.univ \ M.biUnion id) : ℝ) ≤
              (Fintype.card V : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
            (1 - B ^ (-1 + θ) * (Real.log a) ^ A) * (Fintype.card V : ℝ) / (k : ℝ) ≤ (#M : ℝ))
    (ht_le : t ≤ nibbleRho k + ζ / 2)
    (hL1 : 1 < Real.log (d : ℝ))
    (ha₀ : a₀ ≤ (Nat.floor (Real.log (d : ℝ) ^ t) : ℝ))
    (ha10 : 10 ≤ Nat.floor (Real.log (d : ℝ) ^ t))
    (had : Nat.floor (Real.log (d : ℝ) ^ t) < d)
    (hB1 : 1 ≤ Real.log (d : ℝ) ^ (1 + sig))
    (hBa : Real.log (d : ℝ) ^ (1 + sig) ≤
      (Nat.floor (Real.log (d : ℝ) ^ t) : ℝ) ^ (((k : ℝ) - 1)⁻¹))
    (hBε : Real.log (d : ℝ) ^ (1 + sig) *
      Real.sqrt (12 * Real.log ((k : ℝ) * (d : ℝ)) / (Nat.floor (Real.log (d : ℝ) ^ t) : ℝ)) ≤ 1)
    (hν0 : 0 ≤ (Real.log (d : ℝ) ^ (1 + sig)) ^ (-1 + θ) *
      (Real.log (Nat.floor (Real.log (d : ℝ) ^ t) : ℝ)) ^ A)
    (hfinal : Real.log 2 +
      ((Real.log (d : ℝ) ^ (1 + sig)) ^ (-1 + θ) *
        (Real.log (Nat.floor (Real.log (d : ℝ) ^ t) : ℝ)) ^ A) * Real.log (d : ℝ) +
      2 * (k : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) ≤ (ζ / 2) * Real.log (Real.log (d : ℝ))) :
    avgVacancy H ≤ (nibbleRho k + ζ) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
  set L : ℝ := Real.log (d : ℝ)
  set a : ℕ := Nat.floor (L ^ t)
  set B : ℝ := L ^ (1 + sig)
  set ε : ℝ := Real.sqrt (12 * Real.log ((k : ℝ) * (d : ℝ)) / (a : ℝ))
  set ν : ℝ := B ^ (-1 + θ) * (Real.log (a : ℝ)) ^ A
  have ha0 : 0 < a := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
  have hp_gt0 : 0 < (a : ℝ) / (d : ℝ) := div_pos ha_pos hd_pos
  have hp_lt1 : (a : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast had)
  let pU : unitInterval := ⟨(a : ℝ) / (d : ℝ), hp_gt0.le, hp_lt1.le⟩
  have hpU : (pU : ℝ) = (a : ℝ) / (d : ℝ) := rfl
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hε1 : ε ≤ 1 := by
    calc ε = 1 * ε := (one_mul ε).symm
      _ ≤ B * ε := mul_le_mul_of_nonneg_right hB1 hε0
      _ ≤ 1 := hBε
  have hn_pos : 1 ≤ n := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
    exact Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ v))
  have hne_fin : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  have hlll :=
    prob_forall_sampledDegree_mem_Icc_ge_exp H hk hd hne hreg ha0 had hpU hε1
  dsimp only at hlll
  rw [Fintype.card_fin] at hlll
  let goodEvent : Set (↥H.edges → Bool) :=
    {ω | ∀ v : Fin n, (1 - ε) * (a : ℝ) ≤ (sampledDegree H v ω : ℝ) ∧
      (sampledDegree H v ω : ℝ) ≤ (1 + ε) * (a : ℝ)}
  let s : ℝ := (1 - ν) * (n : ℝ) / (k : ℝ)
  have hsub : goodEvent ⊆
      {ω | ∃ M ∈ matchingsFinset H, s ≤ (#M : ℝ) ∧ M ⊆ sampledEdges H ω} := by
    intro ω hω
    let G : UniformHypergraph k (Fin n) :=
      { edges := sampledEdges H ω
        edge_card := fun e he ↦ H.edge_card e (sampledEdges_subset_edges H ω he) }
    have hG_lin : G.IsLinear := hlin.subset (sampledEdges_subset_edges H ω)
    have hG_deg : ∀ v : Fin n,
        (1 - ε) * (a : ℝ) ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ (1 + ε) * (a : ℝ) := by
      intro v
      have hinc_eq : G.incEdges v = H.incEdges v ∩ sampledEdges H ω := by
        ext e
        simp only [mem_incEdges_iff, Finset.mem_inter, G]
        exact ⟨fun ⟨heS, hve⟩ ↦ ⟨⟨sampledEdges_subset_edges H ω heS, hve⟩, heS⟩,
          fun ⟨⟨_, hve⟩, heS⟩ ↦ ⟨heS, hve⟩⟩
      have hdeg_eq : G.degree v = sampledDegree H v ω := by
        rw [degree_def, sampledDegree_def, hinc_eq]
      rw [hdeg_eq]
      exact hω v
    obtain ⟨M, hMG, hMdisj, _, _, hMcard⟩ := haksθ (a : ℝ) ε B ha₀ hε0 hB1 hBa hBε G hG_lin hG_deg
    rw [Fintype.card_fin] at hMcard
    exact ⟨M, mem_matchingsFinset_iff.mpr ⟨hMG.trans (sampledEdges_subset_edges H ω), hMdisj⟩,
      hMcard, hMG⟩
  let c : ℝ := Real.exp (-2 * (n : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1))
  have hc0 : 0 < c := Real.exp_pos _
  have hc_prob : c ≤ (sampleMeasure H pU).real
      {ω | ∃ M ∈ matchingsFinset H, s ≤ (#M : ℝ) ∧ M ⊆ sampledEdges H ω} :=
    hlll.trans (measureReal_mono hsub (measure_ne_top _ _))
  have hlog_lower := log_matchingCount_ge_of_sampleMeasure_prob H hp_gt0 hp_lt1 hc0 hc_prob
  have hlog_c : Real.log c = -2 * (n : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) := Real.log_exp _
  have hlog_p : Real.log (pU : ℝ) = Real.log (a : ℝ) - L := by
    rw [hpU, Real.log_div ha_pos.ne' hd_pos.ne']
  have hshearer := log_matchingCount_le_shearer H (D := d) (by omega) hd fun v ↦ (hreg v).le
  rw [Fintype.card_fin] at hshearer
  have hcomb : -2 * (n : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) +
      ((1 - ν) * (n : ℝ) / (k : ℝ)) * (L - Real.log (a : ℝ)) ≤
      ((n : ℝ) / (k : ℝ)) * (Real.binEntropy (avgVacancy H) + (1 - avgVacancy H) * L) := by
    have hlhs : -2 * (n : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) +
        ((1 - ν) * (n : ℝ) / (k : ℝ)) * (L - Real.log (a : ℝ)) =
        Real.log c - s * Real.log (pU : ℝ) := by
      rw [hlog_c, hlog_p]
      dsimp only [s]
      ring
    exact hlhs.symm ▸ hlog_lower.trans hshearer
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hmul_kn := mul_le_mul_of_nonneg_left hcomb (div_pos hk_pos hn_pos_real).le
  have hlhs_simp : ((k : ℝ) / (n : ℝ)) *
      (-2 * (n : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) +
        ((1 - ν) * (n : ℝ) / (k : ℝ)) * (L - Real.log (a : ℝ))) =
      -2 * (k : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) + (1 - ν) * (L - Real.log (a : ℝ)) := by
    field_simp [hk_pos.ne', hn_pos_real.ne']
  have hrhs_simp : ((k : ℝ) / (n : ℝ)) *
      (((n : ℝ) / (k : ℝ)) * (Real.binEntropy (avgVacancy H) + (1 - avgVacancy H) * L)) =
      Real.binEntropy (avgVacancy H) + (1 - avgVacancy H) * L := by
    field_simp [hk_pos.ne', hn_pos_real.ne']
  rw [hlhs_simp, hrhs_simp] at hmul_kn
  have hbin : Real.binEntropy (avgVacancy H) ≤ Real.log 2 := Real.binEntropy_le_log_two
  have ha_le_Lt : (a : ℝ) ≤ L ^ t := Nat.floor_le (Real.rpow_nonneg (by linarith) t)
  have hlog_a_nn : 0 ≤ Real.log (a : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
  have h1ν_log_a : (1 - ν) * Real.log (a : ℝ) ≤ Real.log (a : ℝ) := by
    have : 0 ≤ ν * Real.log (a : ℝ) := mul_nonneg hν0 hlog_a_nn
    linarith
  have hlog_a_le : Real.log (a : ℝ) ≤ t * Real.log L := by
    calc Real.log (a : ℝ) ≤ Real.log (L ^ t) := Real.log_le_log ha_pos ha_le_Lt
      _ = t * Real.log L := Real.log_rpow (by linarith) t
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hqL_le : avgVacancy H * L ≤ (nibbleRho k + ζ) * Real.log L := by
    have hstep1 : avgVacancy H * L ≤
        Real.log 2 + ν * L + (1 - ν) * Real.log (a : ℝ) +
          2 * (k : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) := by
      have hexp1 : (1 - ν) * (L - Real.log (a : ℝ)) =
          L - ν * L - (1 - ν) * Real.log (a : ℝ) := by
        ring
      have hexp2 : (1 - avgVacancy H) * L = L - avgVacancy H * L := by ring
      have hneg_div : -2 * (k : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) =
          -(2 * (k : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1)) := by ring
      linarith
    have hstep2 : Real.log 2 + ν * L + (1 - ν) * Real.log (a : ℝ) +
        2 * (k : ℝ) / (((k : ℝ) - 1) * (d : ℝ) + 1) ≤
        t * Real.log L + (ζ / 2) * Real.log L := by
      linarith
    have hstep3 : t * Real.log L + (ζ / 2) * Real.log L ≤ (nibbleRho k + ζ) * Real.log L := by
      have hcoef : t + ζ / 2 ≤ nibbleRho k + ζ := by linarith
      nlinarith
    exact hstep1.trans (hstep2.trans hstep3)
  calc avgVacancy H = (avgVacancy H * L) / L := by
        field_simp [(by linarith : (0 : ℝ) < L).ne']
    _ ≤ ((nibbleRho k + ζ) * Real.log L) / L :=
        div_le_div_of_nonneg_right hqL_le (by linarith)
    _ = (nibbleRho k + ζ) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by ring

/-- Intermediate form of `\label{thm:nibble}` under standard Lean axioms: given `(A, θ₀, haks)`
matching the conclusion of `alonKimSpencer_nearRegular_nearPerfectMatching.{0} k hk`, for any
`ζ > 0` there exists a threshold `d₀ ≥ 3` (depending only on `k, A, θ₀, haks, ζ`) such that every
`d`-regular linear `k`-uniform hypergraph `H` on `Fin n` with `H.edges.Nonempty` and `d ≥ d₀`
satisfies `avgVacancy H ≤ (nibbleRho k + ζ) * (Real.log (Real.log d) / Real.log d)`. -/
theorem nibble_avgVacancy_eventually_le_of_nearRegular (k : ℕ) (hk : 3 ≤ k)
    (A : ℝ) (hA : 1 ≤ A) (θ₀ : ℝ) (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < 1)
    (haks : ∀ θ : ℝ, 0 < θ → θ < θ₀ →
      ∃ a₀ : ℝ, 10 ≤ a₀ ∧
        ∀ (a ε B : ℝ), a₀ ≤ a → 0 ≤ ε → 1 ≤ B →
          B ≤ a ^ (((k : ℝ) - 1)⁻¹) → B * ε ≤ 1 →
          ∀ {V : Type} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
            H.IsLinear →
            (∀ v : V,
              (1 - ε) * a ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε) * a) →
            ∃ M : Finset (Finset V),
              M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
                ((Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
                  (Fintype.card V : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                (#(Finset.univ \ M.biUnion id) : ℝ) ≤
                  (Fintype.card V : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                (1 - B ^ (-1 + θ) * (Real.log a) ^ A) * (Fintype.card V : ℝ) / (k : ℝ) ≤
                  (#M : ℝ))
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ {n : ℕ} (H : UniformHypergraph k (Fin n)),
        H.edges.Nonempty → H.IsLinear → (∀ v : Fin n, H.degree v = d) →
          avgVacancy H ≤ (nibbleRho k + ζ) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
  have hθ₀_mem : θ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ₀_pos, hθ₀_lt⟩
  obtain ⟨t, sig, θ, _, ht_le, _, hsig, h1s_k, h1s_t, hθ_pos, hθ_lt, hprod⟩ :=
    nibble_parameters_exist hk hθ₀_mem.1 hζ
  obtain ⟨a₀, _, haksθ⟩ := haks θ hθ_pos hθ_lt
  obtain ⟨d₀, hd₀_ge3, hd₀⟩ :=
    eventually_nibble_regime hk hA hsig h1s_k h1s_t hprod hζ (a₀ := a₀)
  refine ⟨d₀, hd₀_ge3, fun d hd {n} H hne hlin hreg ↦ ?_⟩
  obtain ⟨hL1, _, ha₀, ha10, had, hB1, hBa, hBε, hν0, _, hfinal⟩ := hd₀ d hd
  exact nibble_avgVacancy_le_of_good_params hk (by omega : 1 ≤ d) H hne hlin hreg
    haksθ ht_le hL1 ha₀ ha10 had hB1 hBa hBε hν0 hfinal

/-- **Quantitative nibble comparison, `\varepsilon`-threshold form**: for
every `k ≥ 3` and `ζ > 0`, there exists `d₀ ≥ 3` such that for all `d ≥ d₀`,
`supRegularAvgVacancy k d ≤ (nibbleRho k + ζ) * (Real.log (Real.log d) / Real.log d)`. -/
theorem supRegularAvgVacancy_eventually_le_nibble (k : ℕ) (hk : 3 ≤ k)
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      supRegularAvgVacancy k d ≤
        (nibbleRho k + ζ) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
  obtain ⟨A, hA, θ₀, hθ₀_pos, hθ₀_lt, haks⟩ :=
    alonKimSpencer_nearRegular_nearPerfectMatching.{0} k hk
  obtain ⟨d₀, hd₀_ge3, hd₀⟩ :=
    nibble_avgVacancy_eventually_le_of_nearRegular k hk A hA θ₀ hθ₀_pos hθ₀_lt haks hζ
  refine ⟨d₀, hd₀_ge3, fun d hd ↦ ?_⟩
  have hne : {q : ℝ | ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
      H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v : Fin n, H.degree v = d) ∧ q = avgVacancy H}.Nonempty :=
    regularAvgVacancy_set_nonempty (by omega) (by omega)
  rw [supRegularAvgVacancy_def]
  refine csSup_le hne ?_
  rintro _ ⟨n, H, hHne, hlin, hreg, rfl⟩
  exact hd₀ d hd H hHne hlin hreg

private lemma log_log_div_log_pos {d : ℕ} (hd : 3 ≤ d) :
    0 < Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) := by
  have hexp_lt3 : Real.exp 1 < 3 :=
    Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hL1 : 1 < Real.log (d : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (hexp_lt3.trans_le hd3)
  exact div_pos (Real.log_pos hL1) (by linarith)

/-- **Quantitative nibble comparison**: for every `k ≥ 3`, there exists
`err : ℕ → ℝ` with `Tendsto err atTop (𝓝 0)` such that for all `d ≥ 3`,
`supRegularAvgVacancy k d ≤ (nibbleRho k + err d) * (Real.log (Real.log d) / Real.log d)`. -/
theorem supRegularAvgVacancy_le_nibble (k : ℕ) (hk : 3 ≤ k) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ d : ℕ, 3 ≤ d →
        supRegularAvgVacancy k d ≤
          (nibbleRho k + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
  let err : ℕ → ℝ := fun d ↦
    max 0 (supRegularAvgVacancy k d / (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) -
      nibbleRho k)
  refine ⟨err, ?_, fun d hd ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨d₀, hd₀_ge3, hd₀⟩ :=
      supRegularAvgVacancy_eventually_le_nibble k hk (ε / 2) (half_pos hε)
    refine ⟨d₀, fun d hd ↦ ?_⟩
    have hr_pos : 0 < Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) :=
      log_log_div_log_pos (hd₀_ge3.trans hd)
    have hsup_le := hd₀ d hd
    have hdiv_le : supRegularAvgVacancy k d / (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) -
        nibbleRho k ≤ ε / 2 := by
      have h1 := (div_le_iff₀ hr_pos).mpr hsup_le
      linarith
    have herr_nn : 0 ≤ err d := le_max_left _ _
    have herr_le : err d ≤ ε / 2 := max_le (by linarith) hdiv_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn]
    linarith
  · have hr_pos : 0 < Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) := log_log_div_log_pos hd
    have hge : supRegularAvgVacancy k d / (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ≤
        nibbleRho k + err d := by
      have hmax : supRegularAvgVacancy k d / (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) -
          nibbleRho k ≤ err d := le_max_right _ _
      linarith
    exact (div_le_iff₀ hr_pos).mp hge

/-- **Uniform regular average-vacancy bound**: for every `k ≥ 3`, there
exists `err : ℕ → ℝ` (depending only on `k`) with `Tendsto err atTop (𝓝 0)` such that every
nonempty `d`-regular linear `k`-uniform hypergraph `H` (`d ≥ 3`) on any finite vertex type `V`
satisfies `avgVacancy H ≤ (nibbleRho k + err d) * (Real.log (Real.log d) / Real.log d)`. -/
theorem avgVacancy_le_nibble.{u} (k : ℕ) (hk : 3 ≤ k) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ d : ℕ, 3 ≤ d →
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
          H.edges.Nonempty → H.IsLinear → (∀ v : V, H.degree v = d) →
            avgVacancy H ≤
              (nibbleRho k + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
  obtain ⟨err, herr_tendsto, herr_sup⟩ := supRegularAvgVacancy_le_nibble k hk
  refine ⟨err, herr_tendsto, fun d hd {V} _ _ H hne hlin hreg ↦ ?_⟩
  exact (avgVacancy_le_supRegularAvgVacancy hne hlin hreg).trans (herr_sup d hd)

/-- **Expected matching size corollary of `\label{thm:nibble}`**: for every `k ≥ 3`, there exists
`err : ℕ → ℝ` (depending only on `k`) with `Tendsto err atTop (𝓝 0)` such that every nonempty
`d`-regular linear `k`-uniform hypergraph `H` (`d ≥ 3`) on any finite vertex type `V` satisfies
`(1 - (nibbleRho k + err d) * (Real.log (Real.log d) / Real.log d)) * (|V| / k) ≤ E|M|`. -/
theorem expected_card_matching_ge_nibble.{u} (k : ℕ) (hk : 3 ≤ k) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ d : ℕ, 3 ≤ d →
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
          H.edges.Nonempty → H.IsLinear → (∀ v : V, H.degree v = d) →
            (1 - (nibbleRho k + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ))) *
              ((Fintype.card V : ℝ) / (k : ℝ)) ≤
                ∫ M, (#M : ℝ) ∂matchingUniformMeasure H := by
  obtain ⟨err, herr_tendsto, herr_vac⟩ := avgVacancy_le_nibble.{u} k hk
  refine ⟨err, herr_tendsto, fun d hd {V} _ _ H hHne hlin hreg ↦ ?_⟩
  have hvac := herr_vac d hd H hHne hlin hreg
  obtain ⟨e, he⟩ := hHne
  obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
  have hneV : Nonempty V := ⟨v⟩
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [expected_card_matching_eq H (by omega) hV, mul_comm]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hvac 1) (by positivity)

/-- **Qualitative convergence from `\label{thm:nibble}`**: for every `k ≥ 3`,
`supRegularAvgVacancy k d → 0` as `d → ∞`. -/
theorem tendsto_supRegularAvgVacancy_nibble (k : ℕ) (hk : 3 ≤ k) :
    Tendsto (supRegularAvgVacancy k) atTop (𝓝 0) := by
  obtain ⟨d₀, _, hd₀⟩ := supRegularAvgVacancy_eventually_le_nibble k hk 1 zero_lt_one
  have hzero : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hrate :
      Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_rpow_div_rpow_natCast (r := 1) one_pos
  have hupper : Tendsto (fun d : ℕ ↦
      (nibbleRho k + 1) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hrate
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hupper ?_ ?_
  · exact Eventually.of_forall fun d ↦ supRegularAvgVacancy_nonneg k d
  · filter_upwards [eventually_ge_atTop d₀] with d hd
    exact hd₀ d hd

end NibbleTheorem

/-! ### 4. Joint Non-Vacuity Witnesses on `affineLineHypergraph` -/

section Witnesses

/-- **Joint non-vacuity witness for `\label{thm:nibble}` and its expected-matching corollary**: for
every `k ≥ 3`, there exists `err : ℕ → ℝ` tending to `0` such that for every `d ≥ 3`, a prime
`q ≥ max k d` yields a `d`-regular linear `k`-uniform `affineLineHypergraph` satisfying all
hypotheses and conclusions of `avgVacancy_le_nibble` and `expected_card_matching_ge_nibble`
simultaneously. -/
theorem exists_affineLineHypergraph_nibble_witness (k : ℕ) (hk : 3 ≤ k) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ d : ℕ, 3 ≤ d →
        ∃ (m : ℕ) (hq : Nat.Prime (m + 1)) (hkq : k ≤ m + 1) (hd : 1 ≤ d) (hdq : d ≤ m + 1),
          let H := affineLineHypergraph k d (m + 1) hq (by omega) hkq hd hdq
          H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v, H.degree v = d) ∧
            avgVacancy H ≤
              (nibbleRho k + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ∧
            (1 - (nibbleRho k + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ))) *
              ((Fintype.card (Fin k × ZMod (m + 1)) : ℝ) / (k : ℝ)) ≤
                ∫ M, (#M : ℝ) ∂matchingUniformMeasure H := by
  obtain ⟨err, herr_tendsto, herr_exp⟩ := expected_card_matching_ge_nibble.{0} k hk
  refine ⟨err, herr_tendsto, fun d hd3 ↦ ?_⟩
  obtain ⟨q, hmax, hq_prime⟩ := Nat.exists_infinite_primes (max k d)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_prime.ne_zero
  have hkq : k ≤ m + 1 := (le_max_left k d).trans hmax
  have hd : 1 ≤ d := by omega
  have hdq : d ≤ m + 1 := (le_max_right k d).trans hmax
  let H := affineLineHypergraph k d (m + 1) hq_prime (by omega) hkq hd hdq
  have hne : H.edges.Nonempty := by
    rw [← Finset.card_pos, card_edges_affineLineHypergraph]
    exact Nat.mul_pos hd hq_prime.pos
  have hlin : H.IsLinear := isLinear_affineLineHypergraph k d (m + 1) hq_prime (by omega) hkq hd hdq
  have hdeg : ∀ v, H.degree v = d :=
    degree_affineLineHypergraph k d (m + 1) hq_prime (by omega) hkq hd hdq
  have hexp_ge := herr_exp d hd3 H hne hlin hdeg
  have hneV : Nonempty (Fin k × ZMod (m + 1)) := ⟨(⟨0, by omega⟩, 0)⟩
  have hV_pos : 1 ≤ Fintype.card (Fin k × ZMod (m + 1)) := Fintype.card_pos
  have hcard_div_pos : (0 : ℝ) < (Fintype.card (Fin k × ZMod (m + 1)) : ℝ) / (k : ℝ) := by
    positivity
  have hvac_le : avgVacancy H ≤
      (nibbleRho k + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
    have hexp_eq := expected_card_matching_eq H (by omega) hV_pos
    rw [hexp_eq, mul_comm ((Fintype.card (Fin k × ZMod (m + 1)) : ℝ) / (k : ℝ))] at hexp_ge
    have hsub := le_of_mul_le_mul_right hexp_ge hcard_div_pos
    linarith
  exact ⟨m, hq_prime, hkq, hd, hdq, hne, hlin, hdeg, hvac_le, hexp_ge⟩

/-- **Joint non-vacuity witness for `\label{eq:LLL-probability}`**: for every `k ≥ 3`, for all
sufficiently large `d`, `affineLineHypergraph` satisfies every hypothesis and conclusion of
`prob_forall_sampledDegree_mem_Icc_ge_exp` with `a = ⌊(log d) ^ 4⌋`. -/
theorem exists_affineLineHypergraph_lll_concentration_witness (k : ℕ) (hk : 3 ≤ k) :
    ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (m : ℕ) (hq : Nat.Prime (m + 1)) (hkq : k ≤ m + 1) (hd : 1 ≤ d) (hdq : d ≤ m + 1)
        (a : ℕ) (pU : unitInterval),
        let H := affineLineHypergraph k d (m + 1) hq (by omega) hkq hd hdq
        let ε : ℝ := Real.sqrt (12 * Real.log ((k : ℝ) * (d : ℝ)) / (a : ℝ))
        0 < a ∧ a < d ∧ (pU : ℝ) = (a : ℝ) / (d : ℝ) ∧ ε ≤ 1 ∧
          H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v, H.degree v = d) ∧
          Real.exp (-2 * (Fintype.card (Fin k × ZMod (m + 1)) : ℝ) /
            (((k : ℝ) - 1) * (d : ℝ) + 1)) ≤
            (sampleMeasure H pU).real
              {ω | ∀ v, (1 - ε) * (a : ℝ) ≤ (sampledDegree H v ω : ℝ) ∧
                (sampledDegree H v ω : ℝ) ≤ (1 + ε) * (a : ℝ)} := by
  have hL_ev : ∀ᶠ d : ℕ in atTop, max 4 (Real.log (k : ℝ)) ≤ Real.log (d : ℝ) :=
    tendsto_log_natCast_atTop.eventually_ge_atTop (max 4 (Real.log (k : ℝ)))
  obtain ⟨d₀, hd₀⟩ := (eventually_ge_atTop 3 |>.and
    (hL_ev.and (eventually_log_rpow_lt_self 4))).exists_forall_of_atTop
  refine ⟨max 3 d₀, le_max_left 3 d₀, fun d hd ↦ ?_⟩
  obtain ⟨hd3, hL_max, h4_lt_d⟩ := hd₀ d ((le_max_right 3 d₀).trans hd)
  have hL4 : 4 ≤ Real.log (d : ℝ) := (le_max_left 4 _).trans hL_max
  have hlogk : Real.log (k : ℝ) ≤ Real.log (d : ℝ) := (le_max_right 4 _).trans hL_max
  have hL_pos : 0 < Real.log (d : ℝ) := by linarith
  have hpow4 : (256 : ℝ) ≤ Real.log (d : ℝ) ^ 4 := by
    calc (256 : ℝ) = 4 ^ 4 := by norm_num
      _ ≤ Real.log (d : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hL4 4
  let a : ℕ := Nat.floor (Real.log (d : ℝ) ^ (4 : ℕ))
  have ha_gt : Real.log (d : ℝ) ^ 4 - 1 < (a : ℝ) := by
    dsimp only [a]; linarith [Nat.lt_floor_add_one (Real.log (d : ℝ) ^ 4)]
  have ha_le : (a : ℝ) ≤ Real.log (d : ℝ) ^ 4 := Nat.floor_le (pow_nonneg hL_pos.le 4)
  have ha_ge_half : (1 / 2 : ℝ) * Real.log (d : ℝ) ^ 4 ≤ (a : ℝ) := by linarith
  have ha0 : 0 < a := by
    have : (1 : ℝ) ≤ (a : ℝ) := by linarith
    exact_mod_cast this
  have had : a < d := by
    have h4_cast : Real.log (d : ℝ) ^ (4 : ℕ) = Real.log (d : ℝ) ^ (4 : ℝ) := by norm_cast
    have : (a : ℝ) < (d : ℝ) := ha_le.trans_lt (h4_cast ▸ h4_lt_d)
    exact_mod_cast this
  have hd1 : 1 ≤ d := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hp0 : 0 ≤ (a : ℝ) / (d : ℝ) := (div_pos ha_pos hd_pos).le
  have hp1 : (a : ℝ) / (d : ℝ) ≤ 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast had) |>.le
  let pU : unitInterval := ⟨(a : ℝ) / (d : ℝ), hp0, hp1⟩
  have hpU_coe : (pU : ℝ) = (a : ℝ) / (d : ℝ) := rfl
  have hε_le : Real.sqrt (12 * Real.log ((k : ℝ) * (d : ℝ)) / (a : ℝ)) ≤ 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkd : Real.log ((k : ℝ) * (d : ℝ)) ≤ 2 * Real.log (d : ℝ) := by
      rw [Real.log_mul hk_pos.ne' hd_pos.ne']
      linarith
    have hLcube : 48 ≤ Real.log (d : ℝ) ^ 3 := by
      calc (48 : ℝ) ≤ 4 ^ 3 := by norm_num
        _ ≤ Real.log (d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hL4 3
    have hbound1 : 12 * Real.log ((k : ℝ) * (d : ℝ)) / (a : ℝ) ≤ 1 := by
      calc 12 * Real.log ((k : ℝ) * (d : ℝ)) / (a : ℝ)
          ≤ 12 * (2 * Real.log (d : ℝ)) / ((1 / 2 : ℝ) * Real.log (d : ℝ) ^ 4) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) ha_ge_half
        _ = 48 / Real.log (d : ℝ) ^ 3 := by field_simp [hL_pos.ne']; ring
        _ ≤ 1 := (div_le_one (pow_pos hL_pos 3)).mpr hLcube
    linarith [hbound1, show (1 : ℝ) ^ 2 = 1 by norm_num]
  obtain ⟨q, hmax, hq_prime⟩ := Nat.exists_infinite_primes (max k d)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_prime.ne_zero
  have hkq : k ≤ m + 1 := (le_max_left k d).trans hmax
  have hdq : d ≤ m + 1 := (le_max_right k d).trans hmax
  let H := affineLineHypergraph k d (m + 1) hq_prime (by omega) hkq hd1 hdq
  have hne : H.edges.Nonempty := by
    rw [← Finset.card_pos, card_edges_affineLineHypergraph]
    exact Nat.mul_pos hd1 hq_prime.pos
  have hlin : H.IsLinear :=
    isLinear_affineLineHypergraph k d (m + 1) hq_prime (by omega) hkq hd1 hdq
  have hdeg : ∀ v, H.degree v = d :=
    degree_affineLineHypergraph k d (m + 1) hq_prime (by omega) hkq hd1 hdq
  have hneV : Nonempty (Fin k × ZMod (m + 1)) := ⟨(⟨0, by omega⟩, 0)⟩
  have hlll :=
    prob_forall_sampledDegree_mem_Icc_ge_exp H hk hd1 hne hdeg ha0 had hpU_coe hε_le
  exact ⟨m, hq_prime, hkq, hd1, hdq, a, pU, ha0, had, hpU_coe, hε_le, hne, hlin, hdeg, hlll⟩

end Witnesses

end Papers.arxiv_2609_26133
