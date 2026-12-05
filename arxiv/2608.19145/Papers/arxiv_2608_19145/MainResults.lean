module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Patryk Morawski, Yuval
   Wigderson, "The critical probability for percolation on finite graphs", arXiv:2608.19145,
   https://arxiv.org/abs/2608.19145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19145.SubcriticalLambda
public import Papers.arxiv_2608_19145.LargeSpectralRadius
public import Papers.arxiv_2608_19145.AvgDegree
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal
public import PaperLib.Combinatorics.TopologicalIndex.Randic
public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Probability.Percolation.LongCycleConjecture

import PaperLib.Probability.Percolation.BernoulliProduct
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Percolation Phase Transition Results (`arXiv:2608.19145`)

This module combines the subcritical, large-spectral-radius, and average-degree results of
Christoph–Morawski–Wigderson (`arXiv:2608.19145`, `alternative.tex`) under standard Lean axioms to
prove the bundled main theorems and structural/extremal companions:

1. `main_lambda_supercritical` and `main_lambda` (`thm:main lambda`): bond percolation phase
   transition around `1 / λ(G)` for all finite simple graphs.
2. `regular_graphs_supercritical` and `regular_graphs` (`thm:regular graphs`): bond percolation
   phase transition around `1 / d` for finite `d`-regular graphs.
3. `isRegularOfDegree_adjSpectralRadius_eq` and `adjSpectralRadius_eq_averageDegree_iff_isRegular`
   (`alternative.tex` Section 1.1): `λ(G) = d` for `d`-regular graphs and the spectral equality
   characterization `λ(G) = d(G) ↔ G.IsRegular`.
4. `krivelevichSamotij_implies_avg_degree_ge_d0` (`conj:long cycle`): reduction of the
   Krivelevich–Samotij long-cycle conjecture to a component-order statement for `d(G) ≥ d₀`.
5. Concrete sharpness and non-vacuity witnesses (`alternative.tex` Sections 1.1, 2.1, 5):
   `completeBipartiteGraph_spectral_ratio`, `star_deletion_sharpness`,
   `completeGraph_large_lambda_witness`, and `completeBipartiteGraph_cube_spectral_eval`.
-/

public section

namespace Papers.arxiv_2608_19145

open MeasureTheory ProbabilityTheory unitInterval
open scoped Matrix

/-! ### 1. Supercritical and Bundled Main Theorem around `1 / λ(G)` (`thm:main lambda`) -/

section MainLambda

private lemma exp_neg_div_eight_le {K δ : ℝ} (hδ : 0 < δ) (hK : 8 * Real.log δ⁻¹ ≤ K) :
    Real.exp (-K / 8) ≤ δ := by
  have hlog : -K / 8 ≤ Real.log δ := by
    rw [← neg_neg (Real.log δ), ← Real.log_inv]
    linarith
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hδ)

private lemma exp_neg_mul_le {c K δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hK : c⁻¹ * Real.log δ⁻¹ ≤ K) :
    Real.exp (-c * K) ≤ δ := by
  have hmul : Real.log δ⁻¹ ≤ c * K := by
    have h1 := mul_le_mul_of_nonneg_left hK hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h1
  have hlog : -c * K ≤ Real.log δ := by
    rw [← neg_neg (Real.log δ), ← Real.log_inv]
    linarith
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hδ)

private lemma exists_adj_of_mem_edgeSet {V : Type*} {G : SimpleGraph V} {v : V}
    {e : G.edgeSet} (hv : v ∈ (e : Sym2 V)) :
    ∃ u : V, G.Adj v u ∧ (e : Sym2 V) = s(v, u) := by
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ a b =>
    change G.Adj a b at he
    change v ∈ s(a, b) at hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨b, he, rfl⟩
    · exact ⟨a, he.symm, Sym2.eq_swap⟩

private lemma star_chernoff_supercritical {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ K γ : ℝ} {p : unitInterval}
    (hε : 0 < ε) (hK_ge2 : 2 ≤ K) (hK_lt : K ^ 3 < G.adjSpectralRadius)
    (hlt_star : G.adjSpectralRadius < K * Real.sqrt (G.maxDegree : ℝ))
    (hγ_le : γ ≤ (K ^ 3)⁻¹) (hp : (1 + ε) / G.adjSpectralRadius ≤ (p : ℝ))
    (hexp8 : Real.exp (-K / 8) ≤ δ) :
    1 - δ ≤ (G.bondMeasure p).real
      {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
        γ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)} := by
  classical
  have hK_pos : 0 < K := by linarith
  have hlam_pos : 0 < G.adjSpectralRadius := lt_trans (pow_pos hK_pos 3) hK_lt
  obtain ⟨v, hv_deg⟩ := G.exists_maximal_degree_vertex
  let s : Finset G.edgeSet := Finset.univ.filter fun e ↦ v ∈ (e : Sym2 V)
  let nbr : G.edgeSet → V := fun e ↦
    if hv : v ∈ (e : Sym2 V) then (exists_adj_of_mem_edgeSet hv).choose else v
  have hnbr_spec : ∀ {e : G.edgeSet}, e ∈ s → G.Adj v (nbr e) ∧ (e : Sym2 V) = s(v, nbr e) := by
    intro e he
    have hv : v ∈ (e : Sym2 V) := (Finset.mem_filter.mp he).2
    simpa only [nbr, dite_eq_left hv] using (exists_adj_of_mem_edgeSet hv).choose_spec
  have hnbr_inj : Set.InjOn nbr (s : Set G.edgeSet) := by
    intro e₁ he₁ e₂ he₂ heq
    have h1 := (hnbr_spec he₁).2
    have h2 := (hnbr_spec he₂).2
    exact Subtype.ext (h1.trans (heq ▸ h2.symm))
  have hs_card : s.card = G.maxDegree := by
    rw [hv_deg, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun e _ ↦ nbr e) ?_ (fun _ he₁ _ he₂ h ↦ hnbr_inj he₁ he₂ h) ?_
    · intro e he
      exact (G.mem_neighborFinset v _).mpr (hnbr_spec he).1
    · intro u hu
      have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      let e : G.edgeSet := ⟨s(v, u), G.mem_edgeSet.mpr hadj⟩
      have he_mem : e ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v u⟩
      refine ⟨e, he_mem, ?_⟩
      have hspec := hnbr_spec he_mem
      have hsym : s(v, nbr e) = s(v, u) := hspec.2.symm
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨hvu, _⟩
      · exact h
      · exact False.elim (G.ne_of_adj hadj hvu)
  let g : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else 0
  let X : G.edgeSet → (G.edgeSet → Bool) → ℝ := fun e ω ↦ g (ω e)
  have h_indep : iIndepFun X (G.bondMeasure p) := by
    rw [G.bondMeasure_def, bernoulliHomMeasure_def]
    exact (iIndepFun_eval_bernoulliProdMeasure (fun _ : G.edgeSet ↦ p)).comp (fun _ ↦ g)
      (fun _ ↦ measurable_of_finite g)
  have hX_meas : ∀ e ∈ s, AEMeasurable (X e) (G.bondMeasure p) := fun e _ ↦
    ((measurable_of_countable g).comp (measurable_pi_apply e)).aemeasurable
  have h01 : ∀ e ∈ s, ∀ᵐ ω ∂(G.bondMeasure p), X e ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro e _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [X, g]
    split_ifs <;> norm_num
  have hE_X : ∀ e : G.edgeSet, (G.bondMeasure p)[X e] = (p : ℝ) := by
    intro e
    have hX_ind : X e = {ω : G.edgeSet → Bool | ω e = true}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hω : ω e = true <;> simp [X, g, hω]
    have hm_e : MeasurableSet {ω : G.edgeSet → Bool | ω e = true} := by
      change MeasurableSet ((fun ω : G.edgeSet → Bool ↦ ω e) ⁻¹' {true})
      exact measurable_pi_apply e (measurableSet_singleton true)
    rw [hX_ind, integral_indicator_const (1 : ℝ) hm_e, smul_eq_mul, mul_one,
      G.bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
  let μ_sum : ℝ := ∑ e ∈ s, (G.bondMeasure p)[X e]
  have hμ_eq : μ_sum = (p : ℝ) * (G.maxDegree : ℝ) := by
    dsimp only [μ_sum]
    simp only [hE_X, Finset.sum_const, nsmul_eq_mul, hs_card]
    ring
  have hlam2_lt : G.adjSpectralRadius ^ 2 < K ^ 2 * (G.maxDegree : ℝ) := by
    have hsq := pow_lt_pow_left₀ hlt_star hlam_pos.le (by norm_num : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  have hlam_div_le : G.adjSpectralRadius / K ^ 2 ≤ μ_sum := by
    have h1 : G.adjSpectralRadius ^ 2 / K ^ 2 ≤ (G.maxDegree : ℝ) :=
      (div_le_iff₀ (sq_pos_of_pos hK_pos)).mpr (by linarith)
    have h2 : 1 / G.adjSpectralRadius ≤ (p : ℝ) :=
      (div_le_div_of_nonneg_right (by linarith) hlam_pos.le).trans hp
    have hmul := mul_le_mul h2 h1 (by positivity) p.2.1
    rw [hμ_eq]
    have hid : (1 / G.adjSpectralRadius) * (G.adjSpectralRadius ^ 2 / K ^ 2) =
        G.adjSpectralRadius / K ^ 2 := by
      have hlam_ne : G.adjSpectralRadius ≠ 0 := hlam_pos.ne'
      field_simp
    linarith
  have hK_le_μ : K ≤ μ_sum := by
    have h1 : K < G.adjSpectralRadius / K ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hK_pos)]
      nlinarith [hK_lt]
    linarith
  have hγ_le_half : γ * G.adjSpectralRadius ≤ (1 - 1 / 2) * μ_sum := by
    have h1 : γ * G.adjSpectralRadius ≤ (K ^ 3)⁻¹ * G.adjSpectralRadius :=
      mul_le_mul_of_nonneg_right hγ_le hlam_pos.le
    have h2 : (K ^ 3)⁻¹ * G.adjSpectralRadius = K⁻¹ * (G.adjSpectralRadius / K ^ 2) := by
      have hK_ne : K ≠ 0 := hK_pos.ne'
      field_simp
    have h3 : K⁻¹ ≤ (1 / 2 : ℝ) := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hK_ge2
      simpa using h
    have h4 : K⁻¹ * (G.adjSpectralRadius / K ^ 2) ≤ (1 / 2 : ℝ) * (G.adjSpectralRadius / K ^ 2) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  let E : Set (G.edgeSet → Bool) :=
    {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
      γ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)}
  have hsub_compl : Eᶜ ⊆ {ω | ∑ e ∈ s, X e ω ≤ (1 - 1 / 2) * μ_sum} := by
    intro ω hω
    change ω ∉ E at hω
    let C := (G.bondOpenGraph ω).connectedComponentMk v
    have hC_lt : (C.supp.ncard : ℝ) < γ * G.adjSpectralRadius := by
      by_contra hge
      push Not at hge
      exact hω ⟨C, hge⟩
    let sOpen : Finset G.edgeSet := s.filter fun e ↦ ω e = true
    have hsum_eq : ∑ e ∈ s, X e ω = (sOpen.card : ℝ) := by
      have hfun : (fun e : G.edgeSet ↦ X e ω) = fun e ↦ if ω e = true then (1 : ℝ) else 0 := by
        ext e
        simp [X, g]
      rw [hfun, Finset.sum_boole]
    have himg_sub : ((sOpen.image nbr : Finset V) : Set V) ⊆ C.supp := by
      intro u hu
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨e, he, rfl⟩
      obtain ⟨he_s, he_open⟩ := Finset.mem_filter.mp he
      have hspec := hnbr_spec he_s
      have hsub_edge : (⟨s(v, nbr e), G.mem_edgeSet.mpr hspec.1⟩ : G.edgeSet) = e :=
        Subtype.ext hspec.2.symm
      have hadj_open : (G.bondOpenGraph ω).Adj v (nbr e) :=
        (G.bondOpenGraph_adj ω v (nbr e)).mpr ⟨hspec.1, by rwa [hsub_edge]⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact hadj_open.reachable.symm
    have hcard_le : sOpen.card ≤ C.supp.ncard := by
      have hinj_open : Set.InjOn nbr (sOpen : Set G.edgeSet) :=
        hnbr_inj.mono (Finset.filter_subset _ _)
      have himg_card : (sOpen.image nbr).card = sOpen.card :=
        Finset.card_image_of_injOn hinj_open
      have hnc := Set.ncard_le_ncard himg_sub (Set.toFinite C.supp)
      rw [Set.ncard_coe_finset, himg_card] at hnc
      exact hnc
    have hcard_real : (sOpen.card : ℝ) ≤ (C.supp.ncard : ℝ) := by exact_mod_cast hcard_le
    exact (hsum_eq.trans_le hcard_real).trans (hC_lt.le.trans hγ_le_half)
  have hchernoff := h_indep.measureReal_sum_le_one_sub_mul_le_exp hX_meas h01
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hexp_le : Real.exp (-μ_sum * (1 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (-K / 8) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hE_meas : MeasurableSet E := by
    have : Finite G.edgeSet := inferInstance
    rw [measurableSpace_pi_bool_eq_top]
    exact MeasurableSpace.measurableSet_top
  have hcompl : (G.bondMeasure p).real Eᶜ = 1 - (G.bondMeasure p).real E := by
    rw [measureReal_compl hE_meas]
    simp
  have hprob_le : 1 - (G.bondMeasure p).real E ≤ δ :=
    hcompl ▸ ((measureReal_mono hsub_compl).trans hchernoff).trans (hexp_le.trans hexp8)
  linarith

/-- **Theorem (`thm:main lambda`, Part I — Supercritical phase)**:
For every `ε, δ > 0`, there exists `γ > 0` such that on every nonempty finite graph `G` with
`(1 + ε) / λ(G) ≤ p`, the percolated graph `G_p` contains a connected component of order at
least `γ λ(G)` with probability at least `1 - δ`. -/
theorem main_lambda_supercritical.{u} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {p : unitInterval},
      (1 + ε) / G.adjSpectralRadius ≤ (p : ℝ) →
      1 - δ ≤ (G.bondMeasure p).real
        {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
          γ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)} := by
  obtain ⟨γ', c, hγ', hc, hsup⟩ := main_large_lambda_supercritical.{u} hε
  let K : ℝ := max 2 (max (8 * Real.log δ⁻¹) (c⁻¹ * Real.log δ⁻¹))
  have hK_ge2 : 2 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have hexp8 : Real.exp (-K / 8) ≤ δ :=
    exp_neg_div_eight_le hδ ((le_max_left _ _).trans (le_max_right _ _))
  have hexpc : Real.exp (-c * K) ≤ δ :=
    exp_neg_mul_le hc hδ ((le_max_right _ _).trans (le_max_right _ _))
  let γ : ℝ := min γ' (K ^ 3)⁻¹
  have hγ_pos : 0 < γ := lt_min hγ' (inv_pos.mpr (pow_pos hK_pos 3))
  refine ⟨γ, hγ_pos, fun {V} _ _ G _ {p} hp ↦ ?_⟩
  by_cases hlam_small : G.adjSpectralRadius ≤ K ^ 3
  · have hγ_le_one : γ * G.adjSpectralRadius ≤ 1 := by
      have h1 : γ * G.adjSpectralRadius ≤ (K ^ 3)⁻¹ * G.adjSpectralRadius :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) G.adjSpectralRadius_nonneg
      have h2 : (K ^ 3)⁻¹ * G.adjSpectralRadius ≤ (K ^ 3)⁻¹ * K ^ 3 :=
        mul_le_mul_of_nonneg_left hlam_small (inv_nonneg.mpr (pow_nonneg hK_pos.le 3))
      have h3 : (K ^ 3)⁻¹ * K ^ 3 = 1 := inv_mul_cancel₀ (pow_pos hK_pos 3).ne'
      linarith
    have huniv :
        {ω : G.edgeSet → Bool | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
          γ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨v⟩ := ‹Nonempty V›
      let C := (G.bondOpenGraph ω).connectedComponentMk v
      have hv_mem : v ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mpr rfl
      have hnc_pos : 1 ≤ C.supp.ncard := (Set.ncard_pos (Set.toFinite C.supp)).mpr ⟨v, hv_mem⟩
      have hnc_real : (1 : ℝ) ≤ (C.supp.ncard : ℝ) := by exact_mod_cast hnc_pos
      exact ⟨C, hγ_le_one.trans hnc_real⟩
    rw [huniv]
    have hprob1 : (G.bondMeasure p).real Set.univ = 1 := by simp
    linarith
  · have hK_lt : K ^ 3 < G.adjSpectralRadius := lt_of_not_ge hlam_small
    by_cases hKsqrt : K * Real.sqrt (G.maxDegree : ℝ) ≤ G.adjSpectralRadius
    · have hprob := hsup G hK_pos hKsqrt hp
      have hsub :
          {ω : G.edgeSet → Bool | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            γ' * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)} ⊆
          {ω : G.edgeSet → Bool | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            γ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)} := by
        rintro ω ⟨C, hC⟩
        have hmul : γ * G.adjSpectralRadius ≤ γ' * G.adjSpectralRadius :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) G.adjSpectralRadius_nonneg
        exact ⟨C, hmul.trans hC⟩
      have hmono := measureReal_mono (μ := G.bondMeasure p) hsub
      linarith
    · exact star_chernoff_supercritical G hε hK_ge2 hK_lt (lt_of_not_ge hKsqrt)
        (min_le_right _ _) hp hexp8

/-- **Theorem (`thm:main lambda`)**: Bundled supercritical and subcritical bond percolation phase
transition around `1 / λ(G)` for arbitrary finite simple graphs. -/
theorem main_lambda.{u} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ γ L : ℝ, 0 < γ ∧ 0 < L ∧
      (∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {p : unitInterval}, (1 + ε) / G.adjSpectralRadius ≤ (p : ℝ) →
        1 - δ ≤ (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            γ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)}) ∧
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {p : unitInterval}, (p : ℝ) ≤ (1 - ε) / G.adjSpectralRadius →
        (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            L * Real.sqrt (Fintype.card V : ℝ) ≤ (C.supp.ncard : ℝ)} ≤ δ) := by
  obtain ⟨γ, hγ, hsup⟩ := main_lambda_supercritical.{u} hε hδ
  obtain ⟨L, hL, hsub⟩ := main_lambda_subcritical.{u} hε hδ
  exact ⟨γ, L, hγ, hL, hsup, hsub⟩

end MainLambda

/-! ### 2. Percolation Phase Transition for Regular Graphs (`thm:regular graphs`) -/

section RegularGraphs

/-- **Theorem (`thm:regular graphs`, Part I — Supercritical phase)**:
For every `ε > 0`, there exists `γ > 0` such that for every `δ > 0`, there exists `N` such that
on every finite `d`-regular graph `G` with `|V| ≥ N` and `(1 + ε) / d ≤ p`, `G_p` contains a
connected component of order at least `γ d` with probability at least `1 - δ`. -/
theorem regular_graphs_supercritical.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {δ : ℝ}, 0 < δ → ∃ N : ℕ,
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        G.IsRegularOfDegree d → ∀ {p : unitInterval},
        N ≤ Fintype.card V → (1 + ε) / (d : ℝ) ≤ (p : ℝ) →
        1 - δ ≤ (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            γ * (d : ℝ) ≤ (C.supp.ncard : ℝ)} := by
  obtain ⟨γ, hγ, havg⟩ := main_avg_degree.{u} hε
  refine ⟨γ, hγ, fun {δ} hδ ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := havg hδ
  refine ⟨max 1 N₀, fun {V} _ G _ {d} hreg {p} hN hp ↦ ?_⟩
  have hV_pos : 0 < Fintype.card V := lt_of_lt_of_le (by norm_num) ((le_max_left 1 N₀).trans hN)
  have : Nonempty V := Fintype.card_pos_iff.mp hV_pos
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have huniv :
        {ω : G.edgeSet → Bool | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
          γ * ((0 : ℕ) : ℝ) ≤ (C.supp.ncard : ℝ)} = Set.univ := by
      ext ω
      simp only [Nat.cast_zero, mul_zero, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨(G.bondOpenGraph ω).connectedComponentMk v, Nat.cast_nonneg _⟩
    rw [huniv]
    have hprob1 : (G.bondMeasure p).real Set.univ = 1 := by simp
    linarith
  · have hd_avg : G.averageDegree = (d : ℝ) := hreg.averageDegree_eq
    have hd_real_pos : 0 < G.averageDegree := by
      rw [hd_avg]
      exact Nat.cast_pos.mpr hd_pos
    have hp_avg : (1 + ε) / G.averageDegree ≤ (p : ℝ) := by rwa [hd_avg]
    have hres := hN₀ G ((le_max_right 1 N₀).trans hN) hd_real_pos hp_avg
    simpa only [hd_avg] using hres

/-- **Theorem (`thm:regular graphs`)**: Bundled supercritical and subcritical bond percolation
phase transition around `1 / d` for finite `d`-regular graphs. -/
theorem regular_graphs.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ γ L : ℝ, 0 < γ ∧ 0 < L ∧
      (∀ {δ : ℝ}, 0 < δ → ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
        [DecidableRel G.Adj] {d : ℕ}, G.IsRegularOfDegree d → ∀ {p : unitInterval},
        N ≤ Fintype.card V → (1 + ε) / (d : ℝ) ≤ (p : ℝ) →
        1 - δ ≤ (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            γ * (d : ℝ) ≤ (C.supp.ncard : ℝ)}) ∧
      (∀ {δ : ℝ}, 0 < δ → ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
        [DecidableRel G.Adj] {d : ℕ}, G.IsRegularOfDegree d → ∀ {p : unitInterval},
        N ≤ Fintype.card V → (p : ℝ) ≤ (1 - ε) / (d : ℝ) →
        (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            L * Real.log (Fintype.card V : ℝ) ≤ (C.supp.ncard : ℝ)} ≤ δ) := by
  obtain ⟨γ, hγ, hsup⟩ := regular_graphs_supercritical.{u} hε
  obtain ⟨L, hL, hsub⟩ := regular_graphs_subcritical.{u} hε
  exact ⟨γ, L, hγ, hL, hsup, hsub⟩

end RegularGraphs

/-! ### 3. Regularity Spectral Identity and Long-Cycle Conjecture Link -/

section SpectralRegularityAndConjecture

/-- Every `d`-regular finite simple graph on a nonempty vertex type has adjacency spectral radius
equal to `d` (`d(G) = d ≤ λ(G) ≤ Δ(G) = d`). -/
theorem isRegularOfDegree_adjSpectralRadius_eq {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjSpectralRadius = (d : ℝ) := by
  have hd_le : (d : ℝ) ≤ G.adjSpectralRadius := by
    rw [← hreg.averageDegree_eq, G.averageDegree_eq_sum_degrees_div]
    exact G.avgDegree_le_adjSpectralRadius
  have hmax_le : G.maxDegree ≤ d :=
    G.maxDegree_le_of_forall_degree_le _ fun v ↦ (hreg.degree_eq v).le
  have hle_d : G.adjSpectralRadius ≤ (d : ℝ) :=
    G.adjSpectralRadius_le_maxDegree.trans (Nat.cast_le.mpr hmax_le)
  exact le_antisymm hle_d hd_le

/-- A nonempty finite simple graph satisfies `λ(G) = d(G)` if and only if `G` is regular
(`alternative.tex` Section 1.1). -/
theorem adjSpectralRadius_eq_averageDegree_iff_isRegular {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius = G.averageDegree ↔ G.IsRegular := by
  constructor
  · intro heq
    let v : V → ℝ := fun _ ↦ (1 : ℝ)
    have hvv : v ⬝ᵥ v = (Fintype.card V : ℝ) := by simp [v, dotProduct]
    have hvAv : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = G.averageDegree * (Fintype.card V : ℝ) := by
      have h1 : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = ∑ i : V, (G.degree i : ℝ) := by
        simp [v, dotProduct]
      rw [h1, G.averageDegree_mul_card_eq_sum_degrees]
    have hmax : (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue = G.averageDegree := by
      rw [← G.adjSpectralRadius_eq_maxEigenvalue, heq]
    have hdot : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) =
        (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (v ⬝ᵥ v) := by
      rw [hvAv, hvv, hmax]
    have heig := (G.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hdot
    have hdeg_eq : ∀ i : V, (G.degree i : ℝ) = G.averageDegree := by
      intro i
      have hrow := congrFun heig i
      simpa [v, SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hmax] using hrow
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨G.degree v₀, fun i ↦ ?_⟩
    exact Nat.cast_injective (R := ℝ) ((hdeg_eq i).trans (hdeg_eq v₀).symm)
  · rintro ⟨d, hreg⟩
    rw [isRegularOfDegree_adjSpectralRadius_eq hreg, hreg.averageDegree_eq]

/-- Assuming the Krivelevich–Samotij long-cycle conjecture (`conj:long cycle`), supercritical
percolation on large finite graphs with `d₀ ≤ d(G)` yields a connected component of order at least
`γ d(G)` with probability `1 - o(1)` as `|V| → ∞`. -/
theorem krivelevichSamotij_implies_avg_degree_ge_d0.{u}
    (hconj : SimpleGraph.KrivelevichSamotijLongCycleConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ γ : ℝ, 0 < d₀ ∧ 0 < γ ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : unitInterval),
        N ≤ Fintype.card V → d₀ ≤ G.averageDegree → (1 + ε) / G.averageDegree ≤ (p : ℝ) →
        1 - δ ≤ (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            γ * G.averageDegree ≤ (C.supp.ncard : ℝ)} :=
  hconj.eventually_exists_component_card_ge.{u} hε

end SpectralRegularityAndConjecture

/-! ### 4. Concrete Extremal, Sharpness, and Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- The complete bipartite graph `K_{s, t}` with `0 < s ≤ t` satisfies `λ(K_{s, t}) = √(s t) =
√s √Δ(K_{s, t})`, showing that the threshold `K √Δ(G) ≤ λ(G)` in `thm:main large lambda` captures
the exact `K_{s, t}` extremal family (`alternative.tex` Section 1.1). -/
theorem completeBipartiteGraph_spectral_ratio (s t : ℕ) (hs : 0 < s) (ht : s ≤ t)
    [DecidableRel (completeBipartiteGraph (Fin s) (Fin t)).Adj] :
    (completeBipartiteGraph (Fin s) (Fin t)).adjSpectralRadius =
      Real.sqrt (s : ℝ) * Real.sqrt ((completeBipartiteGraph (Fin s) (Fin t)).maxDegree : ℝ) ∧
    (completeBipartiteGraph (Fin s) (Fin t)).adjSpectralRadius =
      Real.sqrt ((s : ℝ) * (t : ℝ)) := by
  have ht0 : 0 < t := lt_of_lt_of_le hs ht
  have hmax : (completeBipartiteGraph (Fin s) (Fin t)).maxDegree = t := by
    rw [SimpleGraph.maxDegree_completeBipartiteGraph hs ht0, max_eq_right ht]
  have hspec :
      (completeBipartiteGraph (Fin s) (Fin t)).adjSpectralRadius =
        Real.sqrt ((s : ℝ) * (t : ℝ)) :=
    SimpleGraph.adjSpectralRadius_completeBipartiteGraph_fin s t
  refine ⟨?_, hspec⟩
  rw [hspec, hmax, Real.sqrt_mul (Nat.cast_nonneg s)]

/-- Deleting the center vertex of the star `K_{1, n}` (`n > 0`) drops its spectral radius from
`√n` to `0` (`Δ(K_{1, n}) = n`), showing that the `K √Δ(G) ≤ λ(G)` assumption in
`lemma:spectral_radius_stability` cannot be omitted (`alternative.tex` Sections 1.3 and 2.1). -/
theorem star_deletion_sharpness (n : ℕ) (hn : 0 < n)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin n)).adjSpectralRadius = Real.sqrt (n : ℝ) ∧
    (completeBipartiteGraph (Fin 1) (Fin n)).maxDegree = n ∧
    ((completeBipartiteGraph (Fin 1) (Fin n)).induce
      (({Sum.inl 0} : Finset (Fin 1 ⊕ Fin n))ᶜ : Set (Fin 1 ⊕ Fin n))).adjSpectralRadius = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.adjSpectralRadius_completeBipartiteGraph_fin, Nat.cast_one, one_mul]
  · rw [SimpleGraph.maxDegree_completeBipartiteGraph Nat.one_pos hn, max_eq_right hn]
  · rw [SimpleGraph.adjSpectralRadius_def]
    have hmat :
        ((completeBipartiteGraph (Fin 1) (Fin n)).induce
          (({Sum.inl 0} : Finset (Fin 1 ⊕ Fin n))ᶜ : Set (Fin 1 ⊕ Fin n))).adjMatrix ℝ = 0 := by
      ext u v
      simp only [SimpleGraph.adjMatrix_apply, Matrix.zero_apply]
      split_ifs with hadj
      · exfalso
        change (completeBipartiteGraph (Fin 1) (Fin n)).Adj u.1 v.1 at hadj
        have hu : ∃ b : Fin n, u.1 = Sum.inr b := by
          rcases u with ⟨a | b, hmem⟩
          · exact False.elim (hmem (by simp [Fin.eq_zero a]))
          · exact ⟨b, rfl⟩
        have hv : ∃ b' : Fin n, v.1 = Sum.inr b' := by
          rcases v with ⟨a | b', hmem⟩
          · exact False.elim (hmem (by simp [Fin.eq_zero a]))
          · exact ⟨b', rfl⟩
        rcases hu with ⟨b, hub⟩
        rcases hv with ⟨b', hvb⟩
        rw [hub, hvb] at hadj
        simp at hadj
      · rfl
    rw [hmat, Matrix.realSpectralRadius_zero]

/-- Non-vacuity witness on complete graphs `K_n` (`n ≥ 2`): `K_n` is `(n - 1)`-regular with
`d(K_n) = λ(K_n) = n - 1` and satisfies `√(n - 1) √Δ(K_n) ≤ λ(K_n)`. -/
theorem completeGraph_large_lambda_witness (n : ℕ) (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) ∧
    (⊤ : SimpleGraph (Fin n)).averageDegree = (n - 1 : ℕ) ∧
    (⊤ : SimpleGraph (Fin n)).adjSpectralRadius = (n - 1 : ℕ) ∧
    Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt ((⊤ : SimpleGraph (Fin n)).maxDegree : ℝ) ≤
      (⊤ : SimpleGraph (Fin n)).adjSpectralRadius := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin n))
  have havg : (⊤ : SimpleGraph (Fin n)).averageDegree = ((n - 1 : ℕ) : ℝ) :=
    hreg.averageDegree_eq
  have hspec : (⊤ : SimpleGraph (Fin n)).adjSpectralRadius = ((n - 1 : ℕ) : ℝ) :=
    isRegularOfDegree_adjSpectralRadius_eq hreg
  have hmax : (⊤ : SimpleGraph (Fin n)).maxDegree ≤ n - 1 :=
    (⊤ : SimpleGraph (Fin n)).maxDegree_le_of_forall_degree_le _ fun v ↦ (hreg.degree_eq v).le
  refine ⟨hreg, havg, hspec, ?_⟩
  rw [hspec]
  have hsqrt_le : Real.sqrt ((⊤ : SimpleGraph (Fin n)).maxDegree : ℝ) ≤
      Real.sqrt ((n - 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hmax)
  have hmul := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg ((n - 1 : ℕ) : ℝ))
  rwa [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hmul

/-- Concrete spectral and maximum-degree evaluation for `K_{s, s^3}` (`1 ≤ s`):
`Δ(K_{s, s^3}) = s^3` and `λ(K_{s, s^3}) = s^2` (`alternative.tex` Section 5). -/
theorem completeBipartiteGraph_cube_spectral_eval (s : ℕ) (hs : 1 ≤ s)
    [DecidableRel (completeBipartiteGraph (Fin s) (Fin (s ^ 3))).Adj] :
    (completeBipartiteGraph (Fin s) (Fin (s ^ 3))).maxDegree = s ^ 3 ∧
    (completeBipartiteGraph (Fin s) (Fin (s ^ 3))).adjSpectralRadius = (s : ℝ) ^ 2 := by
  have hs0 : 0 < s := hs
  have hs3 : 0 < s ^ 3 := pow_pos hs0 3
  have hs_le : s ≤ s ^ 3 := by
    calc
      s = s * 1 := (mul_one s).symm
      _ ≤ s * s ^ 2 := Nat.mul_le_mul_left s (by nlinarith)
      _ = s ^ 3 := by ring
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.maxDegree_completeBipartiteGraph hs0 hs3, max_eq_right hs_le]
  · rw [SimpleGraph.adjSpectralRadius_completeBipartiteGraph_fin]
    have hid : (s : ℝ) * ((s ^ 3 : ℕ) : ℝ) = ((s : ℝ) ^ 2) ^ 2 := by
      push_cast
      ring
    rw [hid, Real.sqrt_sq (by positivity)]

end ConcreteWitnesses

end Papers.arxiv_2608_19145
