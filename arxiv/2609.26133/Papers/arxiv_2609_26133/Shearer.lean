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

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Papers.arxiv_2609_26133.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Shearer's Inequality and the Entropy Upper Bound on Hypergraph Matchings

This module formalizes Section 3 of
`main.tex`: the random-variable multiset form of Shearer's
inequality, the edge-indicator representation of a uniformly random matching of a finite
`k`-uniform hypergraph, the vertex-star entropy bound, and the resulting binary-entropy upper
bound on `Real.log (matchingCount H : ℝ)`.

## Main declarations

- **Shearer's lemma**:
  `Papers.arxiv_2609_26133.shannonEntropyRVReal_mul_le_sum_subsetEntropyRVReal`.
- **Edge-indicator representation and vertex-star application**:
  `Papers.arxiv_2609_26133.matchingEdgeIndicator`, `matchingEdgeIndicator_def`,
  `matchingEdgeIndicator_apply`, `matchingEdgeIndicator_apply_eq_decide`,
  `measurable_matchingEdgeIndicator`, `injOn_matchingEdgeIndicator`,
  `shannonEntropyReal_map_matchingEdgeIndicator`, `edgeStarFinset`, `edgeStarFinset_def`,
  `mem_edgeStarFinset_iff`, `card_edgeStarFinset`, `card_filter_mem_edgeStarFinset`,
  `mul_log_matchingCount_le_sum_star_entropy`.
- **Per-star bound and entropy upper bound on matchings**:
  `Papers.arxiv_2609_26133.vacancyProb_eq_one_of_degree_eq_zero`,
  `subsetEntropyReal_edgeStarFinset_le`, `log_matchingCount_le_shearer`,
  `log_matchingCount_le_shearer_of_maxDegree_le`, `log_matchingCount_le_shearer_maxDegree`.
- **Concrete witnesses**:
  `Papers.arxiv_2609_26133.log_matchingCount_fanoHypergraph_le`,
  `Papers.arxiv_2609_26133.log_matchingCount_affineLineHypergraph_le`.

## Source correspondence

- `main.tex`, Section 3:
  - `\label{lem:shearer}`:
    `Papers.arxiv_2609_26133.shannonEntropyRVReal_mul_le_sum_subsetEntropyRVReal`.
  - `\label{eq:shearer-applied}`:
    `Papers.arxiv_2609_26133.matchingEdgeIndicator`,
    `Papers.arxiv_2609_26133.edgeStarFinset`,
    `Papers.arxiv_2609_26133.shannonEntropyReal_map_matchingEdgeIndicator`,
    `Papers.arxiv_2609_26133.card_filter_mem_edgeStarFinset`,
    `Papers.arxiv_2609_26133.mul_log_matchingCount_le_sum_star_entropy`.
  - `\label{thm:shearer}`:
    `Papers.arxiv_2609_26133.subsetEntropyReal_edgeStarFinset_le`,
    `Papers.arxiv_2609_26133.log_matchingCount_le_shearer`,
    `Papers.arxiv_2609_26133.log_matchingCount_le_shearer_of_maxDegree_le`,
    `Papers.arxiv_2609_26133.log_matchingCount_le_shearer_maxDegree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_26133

open Finset MeasureTheory InformationTheory TauCeti.UniformHypergraph
open TauCeti (UniformHypergraph)
open scoped BigOperators ENNReal

/-! ### 1. Shearer's Lemma -/

/-- **Shearer's lemma**: for measurable random variables
`U : ∀ i : I, Ω → X i` into finite measurable singleton spaces on a probability space `(Ω, P)`,
if every coordinate `i : I` lies in at least `t : ℕ` members of the finite indexed family
`(S a)_{a ∈ s}`, then `(t : ℝ) * H(U) ≤ ∑ a ∈ s, H((U_i)_{i ∈ S a})`. -/
theorem shannonEntropyRVReal_mul_le_sum_subsetEntropyRVReal
    {Ω I α : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)]
    (U : ∀ i : I, Ω → X i) (hU : ∀ i, Measurable (U i))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Finset α) (S : α → Finset I) {t : ℕ}
    (hcov : ∀ i : I, t ≤ (s.filter fun a ↦ i ∈ S a).card) :
    (t : ℝ) * shannonEntropyRVReal (fun ω i ↦ U i ω) P ≤
      ∑ a ∈ s, subsetEntropyRVReal U P (S a) := by
  rw [← subsetEntropyRVReal_univ fun i ↦ (hU i).aemeasurable]
  exact (isPolymatroidRank_subsetEntropyRVReal
    fun i ↦ (hU i).aemeasurable).natCast_mul_univ_le_sum s S hcov

/-! ### 2. Edge-Indicator Representation and Star Entropy Sum -/

section EdgeIndicator

variable {k : ℕ} {V : Type*}

/-- The `{0, 1}` edge-indicator encoding `M ↦ (e ↦ decide (e.1 ∈ M))` on `↥H.edges`. -/
noncomputable def matchingEdgeIndicator (H : UniformHypergraph k V) :
    Finset (Finset V) → (↥H.edges → Bool) := by
  classical exact fun M e ↦ decide (e.1 ∈ M)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.matchingEdgeIndicator`. -/
lemma matchingEdgeIndicator_def (H : UniformHypergraph k V) :
    matchingEdgeIndicator H = by classical exact fun M e ↦ decide (e.1 ∈ M) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_26133.matchingEdgeIndicator`. -/
@[simp, grind =] theorem matchingEdgeIndicator_apply (H : UniformHypergraph k V)
    (M : Finset (Finset V)) (e : ↥H.edges) :
    matchingEdgeIndicator H M e = by classical exact decide (e.1 ∈ M) := rfl

/-- When `[DecidableEq V]` is available, `matchingEdgeIndicator H M e` agrees with
`decide (e.1 ∈ M)` using the ambient decidable membership instance. -/
theorem matchingEdgeIndicator_apply_eq_decide [DecidableEq V] (H : UniformHypergraph k V)
    (M : Finset (Finset V)) (e : ↥H.edges) :
    matchingEdgeIndicator H M e = decide (e.1 ∈ M) := by
  rw [matchingEdgeIndicator_apply]; by_cases h : e.1 ∈ M <;> simp [h]

/-- `matchingEdgeIndicator H` is measurable for the `Finset` measurable space on
`Finset (Finset V)`. -/
@[fun_prop] theorem measurable_matchingEdgeIndicator (H : UniformHypergraph k V) :
    Measurable (matchingEdgeIndicator H) := by
  classical
  rw [matchingEdgeIndicator_def]
  refine measurable_pi_iff.mpr fun e ↦ ?_
  have hite : (fun M : Finset (Finset V) ↦ decide (e.1 ∈ M)) =
      fun M ↦ if e.1 ∈ M then true else false := funext fun M ↦ by
    by_cases h : e.1 ∈ M <;> simp [h]
  rw [hite]
  exact Measurable.ite (measurableSet_mem_finset e.1) measurable_const measurable_const

/-- `matchingEdgeIndicator H` is injective on `matchingsFinset H`. -/
theorem injOn_matchingEdgeIndicator (H : UniformHypergraph k V) :
    Set.InjOn (matchingEdgeIndicator H) (matchingsFinset H : Set (Finset (Finset V))) := by
  intro M₁ hM₁ M₂ hM₂ hEq
  have hM₁E : M₁ ⊆ H.edges := (mem_matchingsFinset_iff.mp (Finset.mem_coe.mp hM₁)).1
  have hM₂E : M₂ ⊆ H.edges := (mem_matchingsFinset_iff.mp (Finset.mem_coe.mp hM₂)).1
  ext e
  constructor
  · intro he₁
    have h1 := congr_fun hEq ⟨e, hM₁E he₁⟩
    simpa [matchingEdgeIndicator_apply, he₁] using h1
  · intro he₂
    have h2 := congr_fun hEq ⟨e, hM₂E he₂⟩
    simpa [matchingEdgeIndicator_apply, he₂] using h2

private lemma matchingUniformPMF_eq_map_uniformFintype (H : UniformHypergraph k V) :
    let _ : Nonempty ↥(matchingsFinset H) := (matchingsFinset_nonempty H).coe_sort
    matchingUniformPMF H = (PMF.uniformFintype ↥(matchingsFinset H)).map Subtype.val := by
  classical
  let _ : Nonempty ↥(matchingsFinset H) := (matchingsFinset_nonempty H).coe_sort
  let u : PMF ↥(matchingsFinset H) := PMF.uniformFintype ↥(matchingsFinset H)
  ext M
  rw [PMF.map_apply]
  by_cases hM : M ∈ matchingsFinset H
  · rw [matchingUniformPMF_apply_of_mem hM, tsum_eq_single ⟨M, hM⟩]
    · simp [matchingCount_def]
    · intro M' hne
      have hval : M'.1 ≠ M := fun h ↦ hne (Subtype.ext h)
      simp [hval.symm]
  · rw [matchingUniformPMF_apply_of_notMem hM, eq_comm, tsum_eq_zero_iff]
    intro M'
    have hval : M'.1 ≠ M := fun h ↦ hM (h ▸ M'.2)
    simp [hval.symm]

/-- The pushforward of `matchingUniformMeasure H` along `matchingEdgeIndicator H` has Shannon
entropy equal to `Real.log (matchingCount H : ℝ)`. -/
theorem shannonEntropyReal_map_matchingEdgeIndicator (H : UniformHypergraph k V)
    [DecidableEq ↥H.edges] :
    shannonEntropyReal ((matchingUniformMeasure H).map (matchingEdgeIndicator H)) =
      Real.log (matchingCount H : ℝ) := by
  let hne : Nonempty ↥(matchingsFinset H) := (matchingsFinset_nonempty H).coe_sort
  let u : PMF ↥(matchingsFinset H) := PMF.uniformFintype ↥(matchingsFinset H)
  let f : ↥(matchingsFinset H) → (↥H.edges → Bool) := matchingEdgeIndicator H ∘ Subtype.val
  have hf_inj : Function.Injective f := fun M₁ M₂ hEq ↦
    Subtype.ext (injOn_matchingEdgeIndicator H (Finset.mem_coe.mpr M₁.2)
      (Finset.mem_coe.mpr M₂.2) hEq)
  have hmap :
      (matchingUniformMeasure H).map (matchingEdgeIndicator H) = (u.map f).toMeasure := by
    rw [matchingUniformMeasure_def,
      PMF.toMeasure_map (matchingEdgeIndicator H) (matchingUniformPMF H)
        (measurable_matchingEdgeIndicator H),
      matchingUniformPMF_eq_map_uniformFintype H, PMF.map_comp]
  rw [hmap, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective u hf_inj,
    (pmfShannonEntropyReal_eq_log_card_iff u).mpr rfl, Fintype.card_coe, ← matchingCount_def]

/-- The vertex star `edgeStarFinset H v` of all hyperedges in `↥H.edges` incident to `v`. -/
noncomputable def edgeStarFinset (H : UniformHypergraph k V) (v : V) : Finset ↥H.edges := by
  classical exact H.edges.attach.filter fun e ↦ v ∈ e.1

/-- Definitional unfolding of `Papers.arxiv_2609_26133.edgeStarFinset`. -/
lemma edgeStarFinset_def (H : UniformHypergraph k V) (v : V) :
    edgeStarFinset H v = by classical exact H.edges.attach.filter fun e ↦ v ∈ e.1 := rfl

/-- Membership characterization for `Papers.arxiv_2609_26133.edgeStarFinset`. -/
@[simp, grind =] theorem mem_edgeStarFinset_iff {H : UniformHypergraph k V} {v : V}
    {e : ↥H.edges} : e ∈ edgeStarFinset H v ↔ v ∈ e.1 := by
  classical simp [edgeStarFinset_def]

/-- When `[DecidableEq V]` is available, `#(edgeStarFinset H v) = H.degree v`. -/
theorem card_edgeStarFinset [DecidableEq V] (H : UniformHypergraph k V) (v : V) :
    #(edgeStarFinset H v) = H.degree v := by
  rw [degree_def]
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro e he; exact mem_incEdges_iff.mpr ⟨e.2, mem_edgeStarFinset_iff.mp he⟩
  · intro e₁ _ e₂ _ hEq; exact Subtype.ext hEq
  · intro e he
    obtain ⟨heE, hve⟩ := mem_incEdges_iff.mp he
    exact ⟨⟨e, heE⟩, mem_edgeStarFinset_iff.mpr hve, rfl⟩

/-- Every edge `e : ↥H.edges` of a `k`-uniform hypergraph belongs to exactly `k` vertex stars. -/
theorem card_filter_mem_edgeStarFinset [Fintype V] (H : UniformHypergraph k V)
    [DecidableEq ↥H.edges] (e : ↥H.edges) :
    (Finset.univ.filter fun v : V ↦ e ∈ edgeStarFinset H v).card = k := by
  classical
  have hfilt : (Finset.univ.filter fun v : V ↦ e ∈ edgeStarFinset H v) = e.1 := by
    ext v; simp
  rw [hfilt, H.edge_card e.1 e.2]

/-- Shearer's inequality applied to the vertex stars:
`k * log Z(H) ≤ ∑ v : V, H(X_{∂(v)})`. -/
theorem mul_log_matchingCount_le_sum_star_entropy [Fintype V] (H : UniformHypergraph k V) :
    (k : ℝ) * Real.log (matchingCount H : ℝ) ≤
      ∑ v : V, subsetEntropyReal ((matchingUniformMeasure H).map (matchingEdgeIndicator H))
        (edgeStarFinset H v) := by
  classical
  let U : ∀ _ : ↥H.edges, Finset (Finset V) → Bool := fun e M ↦ matchingEdgeIndicator H M e
  have hU : ∀ e : ↥H.edges, Measurable (U e) := fun e ↦
    (measurable_pi_apply e).comp (measurable_matchingEdgeIndicator H)
  have hcov : ∀ e : ↥H.edges, k ≤ (Finset.univ.filter fun v : V ↦ e ∈ edgeStarFinset H v).card :=
    fun e ↦ (card_filter_mem_edgeStarFinset H e).ge
  have hsh := shannonEntropyRVReal_mul_le_sum_subsetEntropyRVReal U hU
    (matchingUniformMeasure H) Finset.univ (edgeStarFinset H) hcov
  have hRV : shannonEntropyRVReal (fun M e ↦ U e M) (matchingUniformMeasure H) =
      Real.log (matchingCount H : ℝ) := by
    rw [shannonEntropyRVReal_def]
    exact shannonEntropyReal_map_matchingEdgeIndicator H
  have hsub : ∀ v : V, subsetEntropyRVReal U (matchingUniformMeasure H) (edgeStarFinset H v) =
      subsetEntropyReal ((matchingUniformMeasure H).map (matchingEdgeIndicator H))
        (edgeStarFinset H v) := fun v ↦ subsetEntropyRVReal_eq_subsetEntropyReal_map hU _ _
  rw [hRV] at hsh
  simpa [hsub] using hsh

end EdgeIndicator

/-! ### 3. Per-Star Bound and Binary-Entropy Upper Bound -/

section ShearerTheorem

variable {k : ℕ} {V : Type*}

private lemma pmfShannonEntropyReal_le_log_of_support_subset {X : Type*} [Fintype X]
    (p : PMF X) (s : Finset X) (hsub : p.support ⊆ (s : Set X)) :
    pmfShannonEntropyReal p ≤ Real.log (s.card : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hne : Nonempty {x : X // x ∈ s} := ⟨⟨x₀, hsub hx₀⟩⟩
  let q : PMF {x : X // x ∈ s} := PMF.ofFintype (fun z ↦ p z.1) (by
    rw [← p.tsum_coe, tsum_fintype, Finset.sum_coe_sort s p]
    exact Finset.sum_subset (Finset.subset_univ s) fun x _ hxs ↦
      (p.apply_eq_zero_iff x).2 fun hxp ↦ hxs (hsub hxp))
  have hent_eq : pmfShannonEntropyReal p = pmfShannonEntropyReal q := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
      show (∑ z : {x : X // x ∈ s}, Real.negMulLog (q z).toReal) =
        ∑ x ∈ s, Real.negMulLog (p x).toReal from
        Finset.sum_coe_sort s fun x ↦ Real.negMulLog (p x).toReal]
    exact (Finset.sum_subset (Finset.subset_univ s) fun x _ hxs ↦ by
      simp [(p.apply_eq_zero_iff x).2 fun hxp ↦ hxs (hsub hxp)]).symm
  rw [hent_eq]; simpa [Fintype.card_coe] using pmfShannonEntropyReal_le_log_card q

/-- An isolated vertex (`H.degree v = 0`) has vacancy probability `1`. -/
theorem vacancyProb_eq_one_of_degree_eq_zero [DecidableEq V] {H : UniformHypergraph k V} {v : V}
    (hdeg : H.degree v = 0) : vacancyProb H v = 1 := by
  have hfilt : (matchingsFinset H).filter (fun M ↦ ∀ e ∈ M, v ∉ e) = matchingsFinset H := by
    ext M; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hM e heM hve
    have hME : M ⊆ H.edges := (mem_matchingsFinset_iff.mp hM).1
    have hpos : 0 < H.degree v := by
      rw [degree_def]; exact Finset.card_pos.mpr ⟨e, mem_incEdges_iff.mpr ⟨hME heM, hve⟩⟩
    omega
  rw [vacancyProb_eq_card_div, hfilt, ← matchingCount_def]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.succ_le_iff.mp (one_le_matchingCount H)).ne')

private lemma map_restrict_edgeStarFinset_all_false_toReal
    (H : UniformHypergraph k V) (v : V) :
    let S : Finset ↥H.edges := edgeStarFinset H v
    let p : PMF (↥S → Bool) :=
      (matchingUniformPMF H).map (S.restrict ∘ matchingEdgeIndicator H)
    (p (fun _ ↦ false)).toReal = vacancyProb H v := by
  classical
  let S : Finset ↥H.edges := edgeStarFinset H v
  let proj : Finset (Finset V) → (↥S → Bool) := S.restrict ∘ matchingEdgeIndicator H
  let p : PMF (↥S → Bool) := (matchingUniformPMF H).map proj
  let z₀ : ↥S → Bool := fun _ ↦ false
  have hp_z0 : p z₀ =
      (#((matchingsFinset H).filter fun M ↦ ∀ e ∈ M, v ∉ e) : ℝ≥0∞) /
        (matchingCount H : ℝ≥0∞) := by
    rw [PMF.map_apply, tsum_eq_sum (s := matchingsFinset H) fun M hM ↦ by
      simp [matchingUniformPMF_apply_of_notMem hM]]
    have hiff : ∀ M ∈ matchingsFinset H, (z₀ = proj M ↔ ∀ e ∈ M, v ∉ e) := fun M hM ↦ by
      have hME : M ⊆ H.edges := (mem_matchingsFinset_iff.mp hM).1
      constructor
      · intro h e heM hve
        have h1 := congr_fun h ⟨⟨e, hME heM⟩, mem_edgeStarFinset_iff.mpr hve⟩
        simp [z₀, proj, Finset.restrict, matchingEdgeIndicator_apply, heM] at h1
      · intro h; funext ⟨e, heS⟩
        have hve : v ∈ e.1 := mem_edgeStarFinset_iff.mp heS
        have heM : e.1 ∉ M := fun heM ↦ h e.1 heM hve
        simp [z₀, proj, Finset.restrict, matchingEdgeIndicator_apply, heM]
    trans ∑ M ∈ matchingsFinset H, if ∀ e ∈ M, v ∉ e then (matchingCount H : ℝ≥0∞)⁻¹ else 0
    · refine Finset.sum_congr rfl fun M hM ↦ ?_
      by_cases hq : ∀ e ∈ M, v ∉ e
      · rw [ite_eq_left ((hiff M hM).mpr hq), ite_eq_left hq,
          matchingUniformPMF_apply_of_mem hM]
      · rw [ite_eq_right fun h ↦ hq ((hiff M hM).mp h), ite_eq_right hq]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
        Finset.filter_congr_decidable]
  dsimp only
  change (p z₀).toReal = vacancyProb H v
  rw [hp_z0, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    vacancyProb_eq_card_div, Finset.filter_congr_decidable]

/-- Per-star entropy upper bound: for any vertex `v : V` with `H.degree v ≤ D` (`1 ≤ D`),
`H(X_{∂(v)}) ≤ binEntropy (q_H(v)) + (1 - q_H(v)) * log D`. -/
theorem subsetEntropyReal_edgeStarFinset_le [DecidableEq V] (H : UniformHypergraph k V) (v : V)
    {D : ℕ} (hD : 1 ≤ D) (hdeg : H.degree v ≤ D) :
    subsetEntropyReal ((matchingUniformMeasure H).map (matchingEdgeIndicator H))
        (edgeStarFinset H v) ≤
      Real.binEntropy (vacancyProb H v) + (1 - vacancyProb H v) * Real.log (D : ℝ) := by
  classical
  let S : Finset ↥H.edges := edgeStarFinset H v
  by_cases hdeg0 : H.degree v = 0
  · have hS_empty : edgeStarFinset H v = ∅ :=
      Finset.card_eq_zero.mp ((card_edgeStarFinset H v).trans hdeg0)
    rw [hS_empty, subsetEntropyReal_empty]
    exact add_nonneg (Real.binEntropy_nonneg (vacancyProb_nonneg H v) (vacancyProb_le_one H v))
      (mul_nonneg (sub_nonneg.mpr (vacancyProb_le_one H v))
        (Real.log_nonneg (by exact_mod_cast hD)))
  · have hdeg_pos : 0 < H.degree v := Nat.pos_of_ne_zero hdeg0
    let μ : Measure (↥H.edges → Bool) := (matchingUniformMeasure H).map (matchingEdgeIndicator H)
    let proj : Finset (Finset V) → (↥S → Bool) := S.restrict ∘ matchingEdgeIndicator H
    let p : PMF (↥S → Bool) := (matchingUniformPMF H).map proj
    have hμ_map : μ.map S.restrict = p.toMeasure := by
      dsimp only [μ]
      rw [matchingUniformMeasure_def,
        PMF.toMeasure_map _ _ (measurable_matchingEdgeIndicator H),
        PMF.toMeasure_map S.restrict _ (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1),
        PMF.map_comp]
    have hsub_ent : subsetEntropyReal μ S = pmfShannonEntropyReal p := by
      rw [subsetEntropyReal_eq_shannonEntropyReal, hμ_map, shannonEntropyReal_toMeasure]
    let z₀ : ↥S → Bool := fun _ ↦ false
    have hp_z0_real : (p z₀).toReal = vacancyProb H v :=
      map_restrict_edgeStarFinset_all_false_toReal H v
    let isNonZero : (↥S → Bool) → Bool := fun z ↦ decide (z ≠ z₀)
    have hmap_false : p.map isNonZero false = p z₀ := by
      rw [PMF.map_apply, tsum_eq_single z₀]
      · simp [isNonZero]
      · intro z hz; simp [isNonZero, hz]
    have hmap_true_real : ((p.map isNonZero) true).toReal = 1 - vacancyProb H v := by
      have hsum : ((p.map isNonZero) true).toReal + ((p.map isNonZero) false).toReal = 1 := by
        simpa [Fintype.sum_bool] using (p.map isNonZero).sum_toReal_eq_one
      rw [hmap_false, hp_z0_real] at hsum; linarith
    have hbin : pmfShannonEntropyReal (p.map isNonZero) = Real.binEntropy (vacancyProb H v) := by
      have h := congrArg ENNReal.toReal (pmfShannonEntropy_bool (p.map isNonZero))
      have hnn := Real.binEntropy_nonneg ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top ((p.map isNonZero).coe_le_one true))
      rw [toReal_pmfShannonEntropy, ENNReal.toReal_ofReal hnn, hmap_true_real,
        Real.binEntropy_one_sub] at h
      exact h
    have hfalse : (if hb : p.map isNonZero false ≠ 0 then
        (p.map isNonZero false).toReal * pmfShannonEntropyReal (p.fiberCond isNonZero false hb)
        else 0) = 0 := by
      split_ifs with hb
      · have hpure : p.fiberCond isNonZero false hb = PMF.pure z₀ := by
          have hsupp : (p.fiberCond isNonZero false hb).support = {z₀} := by
            ext z
            rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
              Set.mem_singleton_iff]
            exact ⟨fun ⟨hz, _⟩ ↦ by simpa [isNonZero] using hz,
              fun hz ↦ hz ▸ ⟨by simp [isNonZero], (p.mem_support_iff z₀).2 (hmap_false ▸ hb)⟩⟩
          have h1 := ((p.fiberCond isNonZero false hb).apply_eq_one_iff z₀).2 hsupp
          ext z; by_cases hz : z = z₀
          · subst hz; simp [h1]
          · have hz_not : z ∉ (p.fiberCond isNonZero false hb).support := by simp [hsupp, hz]
            simp [((p.fiberCond isNonZero false hb).apply_eq_zero_iff z).2 hz_not, PMF.pure_apply,
              hz]
        rw [hpure, pmfShannonEntropyReal_pure, mul_zero]
      · rfl
    let stdBasis : ↥S → (↥S → Bool) := fun e e' ↦ decide (e' = e)
    have hstd_inj : Function.Injective stdBasis := fun e₁ e₂ hEq ↦ by
      have h := congr_fun hEq e₁
      simpa [stdBasis] using h.symm
    let basisSet : Finset (↥S → Bool) := Finset.univ.image stdBasis
    have hbasis_card : basisSet.card = H.degree v := by
      rw [Finset.card_image_of_injective _ hstd_inj, Finset.card_univ, Fintype.card_coe,
        card_edgeStarFinset H v]
    have htrue : (if hb : p.map isNonZero true ≠ 0 then
        (p.map isNonZero true).toReal * pmfShannonEntropyReal (p.fiberCond isNonZero true hb)
        else 0) ≤ (1 - vacancyProb H v) * Real.log (D : ℝ) := by
      split_ifs with hb
      · rw [hmap_true_real]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (vacancyProb_le_one H v))
        have hsub_basis :
            (p.fiberCond isNonZero true hb).support ⊆ (basisSet : Set (↥S → Bool)) := by
          intro z hz
          rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
            at hz
          obtain ⟨hz_nz, hz_p⟩ := hz
          have hz_ne : z ≠ z₀ := by simpa [isNonZero] using hz_nz
          obtain ⟨M, hMp, hMz⟩ := (PMF.mem_support_map_iff proj (matchingUniformPMF H) z).mp hz_p
          have hMM : M ∈ matchingsFinset H := by rwa [support_matchingUniformPMF] at hMp
          have hdisj := (mem_matchingsFinset_iff.mp hMM).2
          have hex : ∃ e : ↥S, z e = true := by
            by_contra hno
            apply hz_ne; funext e
            cases hze : z e
            · rfl
            · exact False.elim (hno ⟨e, hze⟩)
          obtain ⟨e₀, he₀⟩ := hex
          have he₀M : e₀.1.1 ∈ M := by
            have h1 := congr_fun hMz e₀
            rw [he₀] at h1
            simpa [proj, Finset.restrict, matchingEdgeIndicator_apply] using h1
          have hz_eq : z = stdBasis e₀ := by
            funext e
            by_cases he : e = e₀
            · subst he; simp [stdBasis, he₀]
            · simp only [stdBasis, decide_eq_false he]
              by_contra htrue_e
              have he_true : z e = true := Bool.eq_true_of_not_eq_false htrue_e
              have heM : e.1.1 ∈ M := by
                have h1 := congr_fun hMz e
                rw [he_true] at h1
                simpa [proj, Finset.restrict, matchingEdgeIndicator_apply] using h1
              have hne_val : e.1.1 ≠ e₀.1.1 := fun hval ↦
                he (Subtype.ext (Subtype.ext hval))
              have hdisj_e := hdisj heM he₀M hne_val
              exact Finset.disjoint_left.mp hdisj_e
                (mem_edgeStarFinset_iff.mp e.2) (mem_edgeStarFinset_iff.mp e₀.2)
          rw [Finset.mem_coe, hz_eq]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ e₀)
        have hle_deg := pmfShannonEntropyReal_le_log_of_support_subset _ basisSet hsub_basis
        rw [hbasis_card] at hle_deg
        exact hle_deg.trans (Real.log_le_log (by exact_mod_cast hdeg_pos) (by exact_mod_cast hdeg))
      · push Not at hb
        have h1sub0 : 1 - vacancyProb H v = 0 := by rw [← hmap_true_real, hb]; simp
        simp [h1sub0]
    rw [show edgeStarFinset H v = S from rfl, hsub_ent, pmfShannonEntropyReal_grouping p isNonZero,
      Fintype.sum_bool, hbin, hfalse, add_zero]
    linarith

/-- **Entropy upper bound on the number of matchings**: for every
`k`-uniform hypergraph (`1 ≤ k`) on a nonempty finite vertex set `V` with all vertex degrees at
most `D ≥ 1`,
`log Z(H) ≤ (|V| / k) * (binEntropy (qbar(H)) + (1 - qbar(H)) * log D)`. -/
theorem log_matchingCount_le_shearer [Fintype V] [Nonempty V] [DecidableEq V]
    (H : UniformHypergraph k V) {D : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D)
    (hdeg : ∀ v : V, H.degree v ≤ D) :
    Real.log (matchingCount H : ℝ) ≤
      ((Fintype.card V : ℝ) / (k : ℝ)) *
        (Real.binEntropy (avgVacancy H) + (1 - avgVacancy H) * Real.log (D : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
  have hstar_sum : (k : ℝ) * Real.log (matchingCount H : ℝ) ≤
      (∑ v : V, Real.binEntropy (vacancyProb H v)) +
        ∑ v : V, (1 - vacancyProb H v) * Real.log (D : ℝ) := by
    calc (k : ℝ) * Real.log (matchingCount H : ℝ)
        ≤ ∑ v : V, subsetEntropyReal ((matchingUniformMeasure H).map (matchingEdgeIndicator H))
            (edgeStarFinset H v) := mul_log_matchingCount_le_sum_star_entropy H
      _ ≤ ∑ v : V, (Real.binEntropy (vacancyProb H v) +
            (1 - vacancyProb H v) * Real.log (D : ℝ)) :=
          Finset.sum_le_sum fun v _ ↦ subsetEntropyReal_edgeStarFinset_le H v hD (hdeg v)
      _ = (∑ v : V, Real.binEntropy (vacancyProb H v)) +
            ∑ v : V, (1 - vacancyProb H v) * Real.log (D : ℝ) := Finset.sum_add_distrib
  have hjensen := Real.strictConcave_binEntropy.concaveOn.le_map_sum
    (t := Finset.univ) (w := fun _ : V ↦ (Fintype.card V : ℝ)⁻¹) (p := vacancyProb H)
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_ne])
    (fun v _ ↦ ⟨vacancyProb_nonneg H v, vacancyProb_le_one H v⟩)
  simp only [smul_eq_mul] at hjensen
  have havg_eq : (∑ v : V, (Fintype.card V : ℝ)⁻¹ * vacancyProb H v) = avgVacancy H := by
    rw [← Finset.mul_sum, avgVacancy_def, inv_mul_eq_div]
  rw [havg_eq, ← Finset.mul_sum] at hjensen
  have hbin_sum : ∑ v : V, Real.binEntropy (vacancyProb H v) ≤
      (Fintype.card V : ℝ) * Real.binEntropy (avgVacancy H) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul] at hmul
  have hsum_q : ∑ v : V, vacancyProb H v = (Fintype.card V : ℝ) * avgVacancy H := by
    rw [avgVacancy_def, mul_div_cancel₀ _ hn_ne]
  have hlin_sum : ∑ v : V, (1 - vacancyProb H v) * Real.log (D : ℝ) =
      (Fintype.card V : ℝ) * ((1 - avgVacancy H) * Real.log (D : ℝ)) := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, hsum_q]
    ring
  have hmul_le : (k : ℝ) * Real.log (matchingCount H : ℝ) ≤
      (Fintype.card V : ℝ) *
        (Real.binEntropy (avgVacancy H) + (1 - avgVacancy H) * Real.log (D : ℝ)) := by
    linarith [hstar_sum, hbin_sum, hlin_sum]
  rw [← le_div_iff₀' hk_pos] at hmul_le
  simpa only [mul_div_assoc, div_mul_eq_mul_div] using hmul_le

/-- Maximum-degree formulation of `\label{thm:shearer}`: if `H.maxDegree ≤ D` (`1 ≤ k, 1 ≤ D`),
then `log Z(H) ≤ (|V| / k) * (binEntropy (qbar(H)) + (1 - qbar(H)) * log D)`. -/
theorem log_matchingCount_le_shearer_of_maxDegree_le [Fintype V] [Nonempty V] [DecidableEq V]
    (H : UniformHypergraph k V) {D : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D)
    (hmax : H.maxDegree ≤ D) :
    Real.log (matchingCount H : ℝ) ≤
      ((Fintype.card V : ℝ) / (k : ℝ)) *
        (Real.binEntropy (avgVacancy H) + (1 - avgVacancy H) * Real.log (D : ℝ)) :=
  log_matchingCount_le_shearer H hk hD fun v ↦ (H.degree_le_maxDegree v).trans hmax

/-- Direct `H.maxDegree` specialization of `\label{thm:shearer}` for nonempty hypergraphs
(`H.edges.Nonempty`, `1 ≤ k`). -/
theorem log_matchingCount_le_shearer_maxDegree [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph k V} (hne : H.edges.Nonempty) (hk : 1 ≤ k) :
    Real.log (matchingCount H : ℝ) ≤
      ((Fintype.card V : ℝ) / (k : ℝ)) *
        (Real.binEntropy (avgVacancy H) + (1 - avgVacancy H) * Real.log (H.maxDegree : ℝ)) :=
  log_matchingCount_le_shearer_of_maxDegree_le H hk (one_le_maxDegree hne hk) le_rfl

end ShearerTheorem

/-! ### 4. Concrete Instantiations and Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on `fanoHypergraph` (`k = 3`, `D = 3`, `|V| = 7`, `Z = 8`, `qbar = 5/8`):
`log 8 ≤ (7 / 3) * (binEntropy (5 / 8) + (1 - 5 / 8) * log 3)`. -/
theorem log_matchingCount_fanoHypergraph_le :
    Real.log 8 ≤
      (7 / 3 : ℝ) * (Real.binEntropy (5 / 8) + (1 - 5 / 8 : ℝ) * Real.log 3) := by
  have h := log_matchingCount_le_shearer fanoHypergraph (D := 3) (by decide) (by decide)
    fun v ↦ (degree_fanoHypergraph v).le
  simpa [matchingCount_fanoHypergraph, avgVacancy_fanoHypergraph] using h

/-- Non-vacuity witness on the infinite family `affineLineHypergraph`: for any prime `q` and
`2 ≤ k ≤ q`, `1 ≤ d ≤ q`, Shearer's upper bound specializes to
`log Z(H) ≤ q * (binEntropy (qbar(H)) + (1 - qbar(H)) * log d)`. -/
theorem log_matchingCount_affineLineHypergraph_le (k d q : ℕ) [NeZero q]
    (hq_prime : Nat.Prime q) (hk : 2 ≤ k) (hkq : k ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q) :
    Real.log (matchingCount (affineLineHypergraph k d q hq_prime hk hkq hd hdq) : ℝ) ≤
      (q : ℝ) *
        (Real.binEntropy (avgVacancy (affineLineHypergraph k d q hq_prime hk hkq hd hdq)) +
          (1 - avgVacancy (affineLineHypergraph k d q hq_prime hk hkq hd hdq)) *
            Real.log (d : ℝ)) := by
  let H := affineLineHypergraph k d q hq_prime hk hkq hd hdq
  have hne : Nonempty (Fin k × ZMod q) := ⟨(⟨0, by omega⟩, 0)⟩
  have h := log_matchingCount_le_shearer H (D := d) (by omega) hd
    fun v ↦ (degree_affineLineHypergraph k d q hq_prime hk hkq hd hdq v).le
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hcard : (Fintype.card (Fin k × ZMod q) : ℝ) / (k : ℝ) = (q : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card q, Nat.cast_mul,
      mul_div_cancel_left₀ _ hk_ne]
  rwa [hcard] at h

end Witnesses

end Papers.arxiv_2609_26133
