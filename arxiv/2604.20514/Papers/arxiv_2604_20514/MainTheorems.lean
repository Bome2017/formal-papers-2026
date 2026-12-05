module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klippel, "Macroscopic loops in the
   random loop model on sparse random graphs", arXiv:2604.20514,
   https://arxiv.org/abs/2604.20514. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20514.LoopModel
public import Papers.arxiv_2604_20514.LoopMeasure
public import Papers.arxiv_2604_20514.SparseGraphs
public import Papers.arxiv_2604_20514.AbstractBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Concrete Macroscopic-Loop Corollaries and Non-Vacuity Witnesses

Specializes `AbstractBounds` to the three sparse random graph ensembles in Andreas Klippel
(`arXiv:2604.20514`) and establishes joint non-vacuity on concrete graphs and ensembles:
1. Random `d`-regular graphs (`d ≥ 3`) with `d > 2 c_{θ,u}`,
2. Sparse Erdős–Rényi graphs `G(n, λ / n)` with `λ > 2 c_{θ,u}`,
3. Simple bounded-degree configuration models with `1 ≤ d_i^{(n)} ≤ Δ`,
   `n⁻¹ ∑_i d_i^{(n)} → ρ`, and `ρ > 2 c_{θ,u}`.

## Main declarations

- `Papers.arxiv_2604_20514.assumptions_configurationModel`,
  `Papers.arxiv_2604_20514.assumptions_configurationModel_of_even`:
  `SparseRandomGraphAssumptions` for the simple bounded-degree configuration model.
- `Papers.arxiv_2604_20514.assumptions_rrg`:
  `SparseRandomGraphAssumptions` for random `d`-regular graphs (`d ≥ 3`).
- `Papers.arxiv_2604_20514.assumptions_erdosRenyi`:
  `SparseRandomGraphAssumptions` for sparse Erdős–Rényi graphs `G(n, λ / n)`.
- `Papers.arxiv_2604_20514.examples_averaged_rrg`,
  `Papers.arxiv_2604_20514.examples_averaged_erdosRenyi`,
  `Papers.arxiv_2604_20514.examples_averaged_configurationModel`,
  `Papers.arxiv_2604_20514.examples_averaged_configurationModel_of_even`:
  averaged macroscopic-loop bounds (`cor:examples-averaged`).
- `Papers.arxiv_2604_20514.examples_pointwise_rrg`,
  `Papers.arxiv_2604_20514.examples_pointwise_erdosRenyi`,
  `Papers.arxiv_2604_20514.examples_pointwise_configurationModel`,
  `Papers.arxiv_2604_20514.examples_pointwise_configurationModel_of_even`:
  pointwise macroscopic-loop bounds (`cor:examples-pointwise`).
- `Papers.arxiv_2604_20514.nonvacuity_completeSix_bounds`,
  `Papers.arxiv_2604_20514.nonvacuity_erdosRenyi_assumptions`,
  `Papers.arxiv_2604_20514.nonvacuity_rrg_assumptions`:
  joint non-vacuity witnesses for the deterministic bounds and `SparseRandomGraphAssumptions`.

## Source correspondence

- `main.tex`: Section 2.3 (`cor:examples-averaged` at `703–741`,
  `cor:examples-pointwise` at `750–790`) and Section 5.3 (`1957–2015`) and Section 5.5
  (`2179–2229`).
-/

open Filter Function MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped Topology

namespace Papers.arxiv_2604_20514

public section

/-! ### 1. Ensemble verification of `SparseRandomGraphAssumptions` -/

private lemma ncard_edgeSet_eq_card_edgeFinset' {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset G.edgeFinset, G.coe_edgeFinset]

private lemma eventually_isProbabilityMeasure_uniformPrescribedDegree
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ∀ n, Fin n → ℕ}
    (hd_lo : ∀ n i, 1 ≤ d n i) (hd_hi : ∀ n i, d n i ≤ Δ) :
    ∀ᶠ n : ℕ in atTop ⊓ Filter.principal {n : ℕ | Even (∑ i, d n i)},
      IsProbabilityMeasure (uniformPrescribedDegreeMeasure (d n)) := by
  obtain ⟨eta, _, hsp⟩ := tendsto_uniformPrescribedDegreeMeasure_real_eventSparsity
    hΔ hd_lo hd_hi (one_pos : (0 : ℝ) < 1)
  have hpos : ∀ᶠ n : ℕ in atTop ⊓ Filter.principal {n : ℕ | Even (∑ i, d n i)},
      0 < (uniformPrescribedDegreeMeasure (d n)).real (eventSparsity n eta 1) :=
    hsp.eventually (lt_mem_nhds one_pos)
  refine hpos.mono fun n hn ↦ ?_
  have hne : (prescribedDegreeSet (d n)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [uniformPrescribedDegreeMeasure_def, hempty, uniformOn_empty_meas] at hn
    simp at hn
  exact isProbabilityMeasure_uniformPrescribedDegreeMeasure hne

/-- `SparseRandomGraphAssumptions` for the simple bounded-degree configuration model with limiting
edge density `ρ / 2` along `atTop ⊓ Filter.principal {n | Even (∑ i, d n i)}`. -/
theorem assumptions_configurationModel
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ∀ n, Fin n → ℕ}
    (hd_lo : ∀ n i, 1 ≤ d n i) (hd_hi : ∀ n i, d n i ≤ Δ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hd_lim : Tendsto (fun n : ℕ ↦ (∑ i : Fin n, (d n i : ℝ)) / n)
      (atTop ⊓ Filter.principal {n : ℕ | Even (∑ i, d n i)}) (𝓝 ρ)) :
    SparseRandomGraphAssumptions (fun n ↦ uniformPrescribedDegreeMeasure (d n)) (ρ / 2)
      (atTop ⊓ Filter.principal {n : ℕ | Even (∑ i, d n i)}) where
  isProb := eventually_isProbabilityMeasure_uniformPrescribedDegree hΔ hd_lo hd_hi
  alpha_pos := div_pos hρ two_pos
  sparsity _ heps := tendsto_uniformPrescribedDegreeMeasure_real_eventSparsity hΔ hd_lo hd_hi heps
  edgeDensity δ hδ := by
    let l : Filter ℕ := atTop ⊓ Filter.principal {n : ℕ | Even (∑ i, d n i)}
    have hdiv : Tendsto (fun n : ℕ ↦ ((∑ i : Fin n, (d n i : ℝ)) / n) / 2) l (𝓝 (ρ / 2)) :=
      hd_lim.div_const 2
    have hev_close : ∀ᶠ n : ℕ in l,
        |((∑ i : Fin n, (d n i : ℝ)) / n) / 2 - ρ / 2| < δ :=
      hdiv.eventually (Metric.ball_mem_nhds (ρ / 2) hδ)
    have hzero : ∀ᶠ n : ℕ in l,
        (uniformPrescribedDegreeMeasure (d n)).real
          {G : SimpleGraph (Fin n) | δ ≤ |(G.edgeSet.ncard : ℝ) / n - ρ / 2|} = 0 := by
      filter_upwards [hev_close] with n hclose
      rw [uniformPrescribedDegreeMeasure_def, measureReal_def]
      have hdisj : prescribedDegreeSet (d n) ∩
          {G : SimpleGraph (Fin n) | δ ≤ |(G.edgeSet.ncard : ℝ) / n - ρ / 2|} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro G ⟨hG_deg, hG_bad⟩
        classical
        have hdeg : ∀ v : Fin n, G.degree v = d n v :=
          (mem_prescribedDegreeSet_iff_degree).1 hG_deg
        have hsum : 2 * G.edgeFinset.card = ∑ v : Fin n, d n v := by
          rw [← G.sum_degrees_eq_twice_card_edges]
          exact Finset.sum_congr rfl fun v _ ↦ hdeg v
        have hsumR : 2 * (G.edgeSet.ncard : ℝ) = ∑ v : Fin n, (d n v : ℝ) := by
          rw [ncard_edgeSet_eq_card_edgeFinset']
          exact_mod_cast hsum
        have hdens_eq : (G.edgeSet.ncard : ℝ) / n =
            ((∑ i : Fin n, (d n i : ℝ)) / n) / 2 := by
          rw [← hsumR]; ring
        simp only [Set.mem_ofPred_eq] at hG_bad
        rw [hdens_eq] at hG_bad
        linarith
      have h0 : ProbabilityTheory.uniformOn (prescribedDegreeSet (d n))
          {G : SimpleGraph (Fin n) | δ ≤ |(G.edgeSet.ncard : ℝ) / n - ρ / 2|} = 0 :=
        (uniformOn_eq_zero_iff (Set.toFinite _)).2 hdisj
      rw [h0, ENNReal.toReal_zero]
    exact tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)

/-- `atTop` specialization of `assumptions_configurationModel` when every degree sequence has even
total degree. -/
theorem assumptions_configurationModel_of_even
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ∀ n, Fin n → ℕ}
    (hd_lo : ∀ n i, 1 ≤ d n i) (hd_hi : ∀ n i, d n i ≤ Δ)
    (hd_even : ∀ n, Even (∑ i, d n i)) {ρ : ℝ}
    (hd_lim : Tendsto (fun n : ℕ ↦ (∑ i : Fin n, (d n i : ℝ)) / n) atTop (𝓝 ρ)) :
    SparseRandomGraphAssumptions (fun n ↦ uniformPrescribedDegreeMeasure (d n)) (ρ / 2) atTop := by
  have hset : {n : ℕ | Even (∑ i, d n i)} = Set.univ := Set.eq_univ_of_forall hd_even
  have hge1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (∑ i : Fin n, (d n i : ℝ)) / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : (n : ℝ) ≤ ∑ i : Fin n, (d n i : ℝ) := by
      have hnat : n ≤ ∑ i : Fin n, d n i :=
        calc n = ∑ _i : Fin n, 1 := by simp
          _ ≤ ∑ i : Fin n, d n i := Finset.sum_le_sum fun i _ ↦ hd_lo n i
      exact_mod_cast hnat
    exact (one_le_div hn_pos).2 hsum
  have hρ1 : 1 ≤ ρ := le_of_tendsto_of_tendsto tendsto_const_nhds hd_lim hge1
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ1
  have hcm := assumptions_configurationModel hΔ hd_lo hd_hi hρ_pos
    (hd_lim.mono_left inf_le_left)
  simpa [hset] using hcm

/-- `SparseRandomGraphAssumptions` for random `d`-regular graphs (`d ≥ 3`) with limiting edge
density `d / 2` along `atTop ⊓ Filter.principal {n | Even (n * d)}`. -/
theorem assumptions_rrg (d : ℕ) (hd : 3 ≤ d) :
    SparseRandomGraphAssumptions
      (fun n ↦ uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ d))
      ((d : ℝ) / 2)
      (atTop ⊓ Filter.principal {n : ℕ | Even (n * d)}) := by
  have hset : {n : ℕ | Even (∑ _i : Fin n, d)} = {n : ℕ | Even (n * d)} := by
    ext n; simp [Finset.sum_const, smul_eq_mul]
  have hd_lim : Tendsto (fun n : ℕ ↦ (∑ _i : Fin n, (d : ℝ)) / n)
      (atTop ⊓ Filter.principal {n : ℕ | Even (∑ _i : Fin n, d)}) (𝓝 (d : ℝ)) := by
    refine Tendsto.mono_left ?_ inf_le_left
    have hev : ∀ᶠ n : ℕ in atTop, (∑ _i : Fin n, (d : ℝ)) / n = d := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp [Finset.sum_const, nsmul_eq_mul, hn_ne]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hcm := assumptions_configurationModel (Δ := d) (by omega)
    (d := fun n _ ↦ d) (fun _ _ ↦ by omega) (fun _ _ ↦ le_rfl)
    (by exact_mod_cast (by omega : 0 < d)) hd_lim
  simpa [hset] using hcm

/-- `SparseRandomGraphAssumptions` for sparse Erdős–Rényi graphs `G(n, λ / n)` (`λ > 0`) with
limiting edge density `λ / 2`. -/
theorem assumptions_erdosRenyi {lam : ℝ} (hlam : 0 < lam) :
    SparseRandomGraphAssumptions
      (fun n ↦ G(Fin n, erEdgeProb lam n)) (lam / 2) atTop where
  isProb := Eventually.of_forall fun _ ↦ inferInstance
  alpha_pos := div_pos hlam two_pos
  sparsity _ heps := tendsto_binomialRandom_real_eventSparsity hlam heps
  edgeDensity δ hδ := by
    have hdens := tendstoInMeasure_binomialRandom_edgeDensity hlam.le δ hδ
    refine hdens.congr fun n ↦ ?_
    congr 1
    ext G
    simp only [Set.mem_ofPred_eq]
    classical
    have heq : G.edgeSet.ncard = G.edgeFinset.card := ncard_edgeSet_eq_card_edgeFinset' G
    have hsub : (by classical exact G.edgeFinset.card) = G.edgeFinset.card := by convert rfl
    rw [heq, hsub]

/-! ### 2. Concrete averaged macroscopic-loop bounds (`cor:examples-averaged`) -/

/-- **Examples (i): random `d`-regular graphs, averaged macroscopic-loop bound**
(`cor:examples-averaged` (i), `main.tex:708–715, 1961–1977`). -/
theorem examples_averaged_rrg
    (d : ℕ) (hd : 3 ≤ d) {u θ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hθ : 0 < θ)
    (hd_gt : 2 * cCoeff θ u < d) :
    ∃ η > 0, ∃ s > 0, ∃ c > 0, ∀ a : ℝ, 0 ≤ a →
      Tendsto (fun n : ℕ ↦
        (ProbabilityTheory.uniformOn
          {G : SimpleGraph (Fin n) | ∀ v, (G.neighborSet v).ncard = d}).real
          {G : SimpleGraph (Fin n) |
            c ≤ (1 / s) * ∫ t in a..a + s, weightedLoopProb G θ t u (macroLoopEvent G η)})
        (atTop ⊓ Filter.principal {n : ℕ | Even (n * d)}) (𝓝 1) := by
  have hα : cCoeff θ u < (d : ℝ) / 2 := by linarith
  obtain ⟨η, hη, s, hs, c, hc, hT⟩ :=
    tendsto_averaged_macroLoopProb_of_assumptions (assumptions_rrg d hd) hu0 hu1 hθ hα
  refine ⟨η, hη, s, hs, c, hc, fun a ha ↦ (hT a ha).congr fun n ↦ ?_⟩
  rw [uniformPrescribedDegreeMeasure_def, prescribedDegreeSet_def]

/-- **Examples (ii): sparse Erdős–Rényi graphs, averaged macroscopic-loop bound**
(`cor:examples-averaged` (ii), `main.tex:717–724, 1979–1991`). -/
theorem examples_averaged_erdosRenyi
    {lam u θ : ℝ} (hlam : 0 < lam) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hθ : 0 < θ)
    (hlam_gt : 2 * cCoeff θ u < lam) :
    ∃ η > 0, ∃ s > 0, ∃ c > 0, ∀ a : ℝ, 0 ≤ a →
      Tendsto (fun n : ℕ ↦
        (G(Fin n, erEdgeProb lam n)).real
          {G : SimpleGraph (Fin n) |
            c ≤ (1 / s) * ∫ t in a..a + s, weightedLoopProb G θ t u (macroLoopEvent G η)})
        atTop (𝓝 1) :=
  tendsto_averaged_macroLoopProb_of_assumptions (assumptions_erdosRenyi hlam) hu0 hu1 hθ
    (by linarith)

/-- **Examples (iii): simple bounded-degree configuration model, averaged macroscopic-loop bound**
(`cor:examples-averaged` (iii), `main.tex:726–739, 1993–2014`). -/
theorem examples_averaged_configurationModel
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ∀ n, Fin n → ℕ}
    (hd_lo : ∀ n i, 1 ≤ d n i) (hd_hi : ∀ n i, d n i ≤ Δ)
    {ρ u θ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hθ : 0 < θ)
    (hd_lim : Tendsto (fun n : ℕ ↦ (∑ i : Fin n, (d n i : ℝ)) / n)
      (atTop ⊓ Filter.principal {n : ℕ | Even (∑ i, d n i)}) (𝓝 ρ))
    (hρ_gt : 2 * cCoeff θ u < ρ) :
    ∃ η > 0, ∃ s > 0, ∃ c > 0, ∀ a : ℝ, 0 ≤ a →
      Tendsto (fun n : ℕ ↦
        (uniformPrescribedDegreeMeasure (d n)).real
          {G : SimpleGraph (Fin n) |
            c ≤ (1 / s) * ∫ t in a..a + s, weightedLoopProb G θ t u (macroLoopEvent G η)})
        (atTop ⊓ Filter.principal {n : ℕ | Even (∑ i, d n i)}) (𝓝 1) := by
  have hρ_pos : 0 < ρ := by linarith [one_lt_cCoeff hθ u]
  exact tendsto_averaged_macroLoopProb_of_assumptions
    (assumptions_configurationModel hΔ hd_lo hd_hi hρ_pos hd_lim) hu0 hu1 hθ (by linarith)

/-- `atTop` specialization of `examples_averaged_configurationModel` when every degree sequence has
even total degree. -/
theorem examples_averaged_configurationModel_of_even
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ∀ n, Fin n → ℕ}
    (hd_lo : ∀ n i, 1 ≤ d n i) (hd_hi : ∀ n i, d n i ≤ Δ)
    (hd_even : ∀ n, Even (∑ i, d n i))
    {ρ u θ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hθ : 0 < θ)
    (hd_lim : Tendsto (fun n : ℕ ↦ (∑ i : Fin n, (d n i : ℝ)) / n) atTop (𝓝 ρ))
    (hρ_gt : 2 * cCoeff θ u < ρ) :
    ∃ η > 0, ∃ s > 0, ∃ c > 0, ∀ a : ℝ, 0 ≤ a →
      Tendsto (fun n : ℕ ↦
        (uniformPrescribedDegreeMeasure (d n)).real
          {G : SimpleGraph (Fin n) |
            c ≤ (1 / s) * ∫ t in a..a + s, weightedLoopProb G θ t u (macroLoopEvent G η)})
        atTop (𝓝 1) :=
  tendsto_averaged_macroLoopProb_of_assumptions
    (assumptions_configurationModel_of_even hΔ hd_lo hd_hi hd_even hd_lim) hu0 hu1 hθ (by linarith)

/-! ### 3. Concrete pointwise macroscopic-loop bounds (`cor:examples-pointwise`) -/

/-- **Examples (i): random `d`-regular graphs, pointwise macroscopic-loop bound**
(`cor:examples-pointwise` (i), `main.tex:757–765, 2183–2198`). -/
theorem examples_pointwise_rrg
    (d : ℕ) (hd : 3 ≤ d) {u : ℝ} {θ : ℕ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hθ : 1 < θ)
    (hd_gt : 2 * cCoeff (θ : ℝ) u < d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∃ c > 0, ∀ t : ℝ, pointwiseTime (θ : ℝ) u d + δ ≤ t →
      Tendsto (fun n : ℕ ↦
        (ProbabilityTheory.uniformOn
          {G : SimpleGraph (Fin n) | ∀ v, (G.neighborSet v).ncard = d}).real
          {G : SimpleGraph (Fin n) |
            c ≤ weightedLoopProb G (θ : ℝ) t u (macroLoopEvent G η)})
        (atTop ⊓ Filter.principal {n : ℕ | Even (n * d)}) (𝓝 1) := by
  have hα : cCoeff (θ : ℝ) u < (d : ℝ) / 2 := by linarith
  obtain ⟨η, hη, c, hc, hT⟩ :=
    tendsto_pointwise_macroLoopProb_of_assumptions (assumptions_rrg d hd) hu0 hu1 hθ hα hδ
  refine ⟨η, hη, c, hc, fun t ht ↦ ?_⟩
  rw [pointwiseTime_def] at ht
  exact (hT t ht).congr fun n ↦ by
    rw [uniformPrescribedDegreeMeasure_def, prescribedDegreeSet_def]

/-- **Examples (ii): sparse Erdős–Rényi graphs, pointwise macroscopic-loop bound**
(`cor:examples-pointwise` (ii), `main.tex:766–772, 2200–2213`). -/
theorem examples_pointwise_erdosRenyi
    {lam u : ℝ} {θ : ℕ} (hlam : 0 < lam) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hθ : 1 < θ)
    (hlam_gt : 2 * cCoeff (θ : ℝ) u < lam) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∃ c > 0, ∀ t : ℝ, pointwiseTime (θ : ℝ) u lam + δ ≤ t →
      Tendsto (fun n : ℕ ↦
        (G(Fin n, erEdgeProb lam n)).real
          {G : SimpleGraph (Fin n) |
            c ≤ weightedLoopProb G (θ : ℝ) t u (macroLoopEvent G η)})
        atTop (𝓝 1) := by
  obtain ⟨η, hη, c, hc, hT⟩ := tendsto_pointwise_macroLoopProb_of_assumptions
    (assumptions_erdosRenyi hlam) hu0 hu1 hθ (by linarith) hδ
  refine ⟨η, hη, c, hc, fun t ht ↦ ?_⟩
  rw [pointwiseTime_def] at ht
  exact hT t ht

/-- **Examples (iii): simple bounded-degree configuration model, pointwise macroscopic-loop bound**
(`cor:examples-pointwise` (iii), `main.tex:774–789, 2215–2229`). -/
theorem examples_pointwise_configurationModel
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ∀ n, Fin n → ℕ}
    (hd_lo : ∀ n i, 1 ≤ d n i) (hd_hi : ∀ n i, d n i ≤ Δ)
    {ρ u : ℝ} {θ : ℕ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hθ : 1 < θ)
    (hd_lim : Tendsto (fun n : ℕ ↦ (∑ i : Fin n, (d n i : ℝ)) / n)
      (atTop ⊓ Filter.principal {n : ℕ | Even (∑ i, d n i)}) (𝓝 ρ))
    (hρ_gt : 2 * cCoeff (θ : ℝ) u < ρ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∃ c > 0, ∀ t : ℝ, pointwiseTime (θ : ℝ) u ρ + δ ≤ t →
      Tendsto (fun n : ℕ ↦
        (uniformPrescribedDegreeMeasure (d n)).real
          {G : SimpleGraph (Fin n) |
            c ≤ weightedLoopProb G (θ : ℝ) t u (macroLoopEvent G η)})
        (atTop ⊓ Filter.principal {n : ℕ | Even (∑ i, d n i)}) (𝓝 1) := by
  have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast (by omega : 0 < θ)
  have hρ_pos : 0 < ρ := by linarith [one_lt_cCoeff hθR u]
  obtain ⟨η, hη, c, hc, hT⟩ := tendsto_pointwise_macroLoopProb_of_assumptions
    (assumptions_configurationModel hΔ hd_lo hd_hi hρ_pos hd_lim) hu0 hu1 hθ (by linarith) hδ
  refine ⟨η, hη, c, hc, fun t ht ↦ ?_⟩
  rw [pointwiseTime_def] at ht
  exact hT t ht

/-- `atTop` specialization of `examples_pointwise_configurationModel` when every degree sequence
has even total degree. -/
theorem examples_pointwise_configurationModel_of_even
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ∀ n, Fin n → ℕ}
    (hd_lo : ∀ n i, 1 ≤ d n i) (hd_hi : ∀ n i, d n i ≤ Δ)
    (hd_even : ∀ n, Even (∑ i, d n i))
    {ρ u : ℝ} {θ : ℕ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hθ : 1 < θ)
    (hd_lim : Tendsto (fun n : ℕ ↦ (∑ i : Fin n, (d n i : ℝ)) / n) atTop (𝓝 ρ))
    (hρ_gt : 2 * cCoeff (θ : ℝ) u < ρ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∃ c > 0, ∀ t : ℝ, pointwiseTime (θ : ℝ) u ρ + δ ≤ t →
      Tendsto (fun n : ℕ ↦
        (uniformPrescribedDegreeMeasure (d n)).real
          {G : SimpleGraph (Fin n) |
            c ≤ weightedLoopProb G (θ : ℝ) t u (macroLoopEvent G η)})
        atTop (𝓝 1) := by
  obtain ⟨η, hη, c, hc, hT⟩ := tendsto_pointwise_macroLoopProb_of_assumptions
    (assumptions_configurationModel_of_even hΔ hd_lo hd_hi hd_even hd_lim)
    hu0 hu1 hθ (by linarith) hδ
  refine ⟨η, hη, c, hc, fun t ht ↦ ?_⟩
  rw [pointwiseTime_def] at ht
  exact hT t ht

/-! ### 4. Joint non-vacuity witnesses -/

/-- Joint non-vacuity of `averaged_macroLoopProb_ge` and `pointwise_macroLoopProb_ge` on the
complete graph `K_6` with `θ = 2`, `u = 1 / 2`, `η = 1 / 2`, `ε = 1 / 10`, and
`m_- = m_+ = 5 / 2`. -/
theorem nonvacuity_completeSix_bounds :
    let G : SimpleGraph (Fin 6) := ⊤
    smallSetSparsity G (1 / 2) (1 / 10) ∧
      ((G.edgeFinset.card : ℝ) / Fintype.card (Fin 6) = 5 / 2) ∧
      0 < (5 / 2 - cCoeff (2 : ℝ) (1 / 2) * (1 + 1 / 10) - capC (2 : ℝ) / 10) /
          ((1 + (2 : ℝ)) * (5 / 2) - cCoeff (2 : ℝ) (1 / 2) * (1 + 1 / 10)) ∧
      ((5 / 2 - cCoeff (2 : ℝ) (1 / 2) * (1 + 1 / 10) - capC (2 : ℝ) / 10) /
          ((1 + (2 : ℝ)) * (5 / 2) - cCoeff (2 : ℝ) (1 / 2) * (1 + 1 / 10)) ≤
        (1 / 10) * ∫ t in (0 : ℝ)..(0 + 10),
          weightedLoopProb G (2 : ℝ) t (1 / 2) (macroLoopEvent G (1 / 2))) ∧
      0 < (5 / 2 - cCoeff (2 : ℝ) (1 / 2) * (1 + 1 / 10) -
          (2 : ℝ) * Real.log 2 / (((2 : ℝ) - 1) * 10)) /
          ((1 + (2 : ℝ)) * (5 / 2) - cCoeff (2 : ℝ) (1 / 2) * (1 + 1 / 10)) ∧
      ((5 / 2 - cCoeff (2 : ℝ) (1 / 2) * (1 + 1 / 10) -
          (2 : ℝ) * Real.log 2 / (((2 : ℝ) - 1) * 10)) /
          ((1 + (2 : ℝ)) * (5 / 2) - cCoeff (2 : ℝ) (1 / 2) * (1 + 1 / 10)) ≤
        weightedLoopProb G (2 : ℝ) 10 (1 / 2) (macroLoopEvent G (1 / 2))) := by
  let G : SimpleGraph (Fin 6) := ⊤
  have hsp : smallSetSparsity G (1 / 2) (1 / 10) := by
    rw [smallSetSparsity_iff]
    intro S hS
    rw [Fintype.card_fin] at hS
    have hcard_le : S.card ≤ 3 := by
      have : (S.card : ℝ) ≤ 3 := by linarith
      exact_mod_cast this
    have hed_le : inducedEdgeCount G S ≤ S.card.choose 2 := by
      rw [inducedEdgeCount_def, ← Finset.card_powersetCard]
      refine Finset.card_le_card_of_injOn (fun e : Sym2 (Fin 6) ↦ e.toFinset) ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset] at he
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := G.ne_of_adj ((G.mem_edgeSet).1 he.1)
          refine ⟨fun w hw ↦ ?_, ?_⟩
          · rw [Sym2.mem_toFinset] at hw
            exact he.2 w hw
          · exact Sym2.card_toFinset_of_not_isDiag (s(u, v)) (by simp [huv])
      · intro e₁ _ e₂ _ h
        dsimp only at h
        exact Sym2.ext fun x ↦ by rw [← Sym2.mem_toFinset, h, Sym2.mem_toFinset]
    have hchoose : S.card.choose 2 ≤ S.card := by
      interval_cases S.card <;> decide
    have h1 : (inducedEdgeCount G S : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast hed_le.trans hchoose
    have h2 : (S.card : ℝ) ≤ (1 + 1 / 10) * S.card := by
      nlinarith [show (0 : ℝ) ≤ S.card by exact_mod_cast Nat.zero_le S.card]
    exact h1.trans h2
  have hE : G.edgeFinset.card = 15 := by
    decide
  have hdens : (G.edgeFinset.card : ℝ) / Fintype.card (Fin 6) = 5 / 2 := by
    rw [hE, Fintype.card_fin]
    norm_num
  have hc : cCoeff (2 : ℝ) (1 / 2) = 2 := by
    rw [cCoeff_def]; norm_num
  have hlog_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcapC : capC (2 : ℝ) = 2 * Real.log 2 := by
    rw [capC_ne_one (by norm_num), abs_of_pos hlog_pos]
    norm_num
  have havg_pos : 0 < (5 / 2 - cCoeff (2 : ℝ) (1 / 2) * (1 + 1 / 10) - capC (2 : ℝ) / 10) /
      ((1 + (2 : ℝ)) * (5 / 2) - cCoeff (2 : ℝ) (1 / 2) * (1 + 1 / 10)) := by
    rw [hc, hcapC]
    exact div_pos (by linarith) (by norm_num)
  have havg := averaged_macroLoopProb_ge G (u := 1 / 2) (θ := 2) (η := 1 / 2) (ε := 1 / 10)
    (m_minus := 5 / 2) (m_plus := 5 / 2) (a := 0) (s := 10)
    (by norm_num) (by norm_num) (by norm_num) hsp (by norm_num) hdens.symm.le hdens.le
    (by rw [hc]; norm_num) le_rfl (by norm_num)
  have hpt_pos : 0 < (5 / 2 - cCoeff (2 : ℝ) (1 / 2) * (1 + 1 / 10) -
      (2 : ℝ) * Real.log 2 / (((2 : ℝ) - 1) * 10)) /
      ((1 + (2 : ℝ)) * (5 / 2) - cCoeff (2 : ℝ) (1 / 2) * (1 + 1 / 10)) := by
    rw [hc]
    exact div_pos (by linarith) (by norm_num)
  have ht10 : (2 : ℝ) * Real.log 2 / (((2 : ℝ) - 1) * (5 / 2 - cCoeff (2 : ℝ) (1 / 2) *
      (1 + 1 / 10))) < 10 := by
    rw [hc]
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  have hpt := pointwise_macroLoopProb_ge G (u := 1 / 2) (η := 1 / 2) (ε := 1 / 10)
    (m_minus := 5 / 2) (m_plus := 5 / 2) (t := 10) (θ := 2)
    (by norm_num) (by norm_num) (by norm_num) hsp (by norm_num) hdens.symm.le hdens.le
    (by norm_num [cCoeff_def]) ht10
  exact ⟨hsp, hdens, havg_pos, havg, hpt_pos, hpt⟩

/-- Joint non-vacuity of `SparseRandomGraphAssumptions` and the threshold `c_{θ,u} < α` for
sparse Erdős–Rényi graphs `G(n, 5 / n)` with `θ = 2`, `u = 1 / 2`. -/
theorem nonvacuity_erdosRenyi_assumptions :
    SparseRandomGraphAssumptions (fun n ↦ G(Fin n, erEdgeProb 5 n)) (5 / 2) atTop ∧
      cCoeff (2 : ℝ) (1 / 2) < 5 / 2 := by
  refine ⟨assumptions_erdosRenyi (by norm_num), ?_⟩
  rw [cCoeff_def]; norm_num

/-- Joint non-vacuity of `SparseRandomGraphAssumptions` and the threshold `c_{θ,u} < α` for
random `5`-regular graphs with `θ = 2`, `u = 1 / 2`. -/
theorem nonvacuity_rrg_assumptions :
    SparseRandomGraphAssumptions
        (fun n ↦ uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ 5))
        ((5 : ℝ) / 2)
        (atTop ⊓ Filter.principal {n : ℕ | Even (n * 5)}) ∧
      cCoeff (2 : ℝ) (1 / 2) < (5 : ℝ) / 2 := by
  refine ⟨assumptions_rrg 5 (by norm_num), ?_⟩
  rw [cCoeff_def]; norm_num

end

end Papers.arxiv_2604_20514
