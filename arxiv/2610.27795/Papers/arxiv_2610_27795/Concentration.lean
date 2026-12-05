module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeaki Yokota, "Metrization of the Fell
   Topology and the Wijsman Topology for the Box Metric on Closed Downward Families",
   arXiv:2610.27795v1, https://arxiv.org/abs/2610.27795. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27795.FiniteMetric
public import PaperLib.MeasureTheory.OptimalTransport.Concentration.PyramidConcentration

import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Concentration Comparison, Gluing Bound, and No Uniform Converse (`arXiv:2610.27795v1`)

This module formalizes the concentration equivalence (Corollary 4.12) and Section 5
of Yokota (`arXiv:2610.27795v1`) on `MMClass`, `FullProbMMSpace`, and
`Pyramid` under standard Lean axioms:

- `cor_associated_concentration`: equivalence between `mmDFin (X n) X₀ → 0` and convergence in
  observable distance `(X n).obsDist X₀ → 0` for a sequence `X n` and fixed target `X₀`.
- `prop_forward_finite_oriented`, `mmDFin_le_obsDist`, `prop_forward_finite`: quantitative
  comparison `|X.orientedBoxDist T - Y.orientedBoxDist T| ≤ #T * X.obsDist Y` for every finite
  mm-space `T`, obtained by gluing an observable-distance coupling with a near-optimal finite
  realization coupling over `X`, together with the global domination `mmDFin X Y ≤ X.obsDist Y`.
- `rem_no_uniform_converse`, `rem_no_uniform_converse_Icc`: refutation of any uniform modulus `ω`
  satisfying `X.obsDist Y ≤ ω (mmDFin X Y)` for all pairs `(X, Y)`, witnessed by the sphere
  sequence `S^{n+1}(√(n+1))`.
- `exists_nondegenerate_concentration_gap`: non-vacuity witness showing
  `0 < mmDFin X Y ≤ X.obsDist Y` between the one-point space and the uniform two-point space.

## Source correspondence

- Compiled source: `pyramid-hyperspace-topology_en.tex` (`arXiv:2610.27795v1`):
  - Corollary 4.12: `cor_associated_concentration`.
  - Proposition 5.1, Equation (5.1):
    `prop_forward_finite_oriented`, `mmDFin_le_obsDist`, `prop_forward_finite`.
  - Remark 5.2: `rem_no_uniform_converse`, `rem_no_uniform_converse_Icc`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_27795

open Filter Metric MeasureTheory MetricMeasure Set Topology
open scoped ENNReal NNReal Topology

/-! ### Concentration Equivalence for Associated Pyramids -/

/-- For a sequence of mm-classes `X n` and a fixed target `X₀ : MMClass`, convergence in `mmDFin`
is equivalent to convergence in Gromov's observable distance `obsDist`. -/
theorem cor_associated_concentration {X : ℕ → MMClass} {X₀ : MMClass} :
    Tendsto (fun n ↦ mmDFin (X n) X₀) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (X n).obsDist X₀) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n ↦ mmDFin (X n) X₀) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ Pyramid.associated (X n)) atTop (𝓝 (Pyramid.associated X₀)) := by
    have hdist :
        Tendsto (fun n ↦ @dist Pyramid pyramidDFinMetricSpace.toDist
          (Pyramid.associated (X n)) (Pyramid.associated X₀)) atTop (𝓝 0) ↔
        Tendsto (fun n ↦ Pyramid.associated (X n)) atTop
          (@nhds Pyramid pyramidDFinMetricSpace.toUniformSpace.toTopologicalSpace
            (Pyramid.associated X₀)) :=
      (@tendsto_iff_dist_tendsto_zero Pyramid ℕ pyramidDFinMetricSpace.toPseudoMetricSpace
        (fun n ↦ Pyramid.associated (X n)) atTop (Pyramid.associated X₀)).symm
    have htop : pyramidDFinMetricSpace.toUniformSpace.toTopologicalSpace =
        Pyramid.instTopologicalSpace := pyramidDFinMetricSpace_top_eq_weakTop
    rw [htop] at hdist
    simpa only [mmDFin_def, pyramidDFinMetricSpace_dist] using hdist
  exact h₁.trans Pyramid.tendsto_associated_iff_tendsto_obsDist

/-! ### Quantitative Gluing Comparison with Observable Distance -/

private lemma orientedBoxDist_eq_zero_of_subsingleton (A C : FullProbMMSpace)
    (hC : Subsingleton C.carrier) : MetricMeasure.orientedBoxDist A C = 0 := by
  have h0 : orientedBoxEDist A C = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    refine (orientedBoxEDist_le_of_isClosed (prodCoupling A C) isClosed_univ).trans ?_
    have hdist : orientedSetDistortion (Set.univ : Set (A.carrier × C.carrier)) = 0 := by
      rw [orientedSetDistortion_def, ENNReal.iSup_eq_zero]
      intro p
      rw [ENNReal.iSup_eq_zero]
      intro q
      rw [ENNReal.ofReal_eq_zero, sub_nonpos, Subsingleton.elim p.1.2 q.1.2, dist_self]
      exact dist_nonneg
    have hmass : (prodCoupling A C : Measure (A.carrier × C.carrier)) Set.univ = 1 := measure_univ
    simp [hdist, hmass]
  rw [MetricMeasure.orientedBoxDist_def, h0, ENNReal.toReal_zero]

private lemma orientedBoxDist_le_add_mul_of_lt (A B C : FullProbMMSpace)
    (hC_fin : Finite C.carrier) (hm2 : 2 ≤ C.supportCard)
    {ε h : ℝ} (hA_lt : MetricMeasure.orientedBoxDist A C < ε) (hε1 : ε < 1)
    (hB_lt : A.obsDist B < h) :
    MetricMeasure.orientedBoxDist B C ≤ ε + (C.supportCard : ℝ) * h := by
  have hε0 : 0 < ε := (MetricMeasure.orientedBoxDist_nonneg A C).trans_lt hA_lt
  have hh0 : 0 < h := (FullProbMMSpace.obsDist_nonneg A B).trans_lt hB_lt
  have hbox_lt : orientedBoxEDist A C < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal (orientedBoxEDist_ne_top A C),
      ← MetricMeasure.orientedBoxDist_def]
    exact (ENNReal.ofReal_lt_ofReal_iff hε0).mpr hA_lt
  obtain ⟨πAC, S, u, hS_cl, hS_mass, hu_lip, _, hS_ctrl⟩ :=
    exists_finite_realization_maps hC_fin hε0 hε1 hbox_lt
  obtain ⟨πAB, hAB_fwd, _⟩ := FullProbMMSpace.exists_isCoupling_forall_kyFanEDist_lt hB_lt
  let m : ℕ := C.supportCard
  have hm_eq : m = Nat.card C.carrier := FullProbMMSpace.supportCard_def C
  let u' : Fin m → A.carrier → ℝ := fun i ↦ u (Fin.cast hm_eq i)
  have hu'_lip : ∀ i : Fin m, LipschitzWith 1 (u' i) := fun i ↦ hu_lip (Fin.cast hm_eq i)
  choose v hv_lip hv_kf using fun i : Fin m ↦ hAB_fwd (u' i) (hu'_lip i)
  have hS_compl : (πAC : Measure (A.carrier × C.carrier)) Sᶜ ≤ ENNReal.ofReal ε := by
    rw [prob_compl_eq_one_sub hS_cl.measurableSet]
    by_contra hnot
    push Not at hnot
    have hsum : (πAC : Measure (A.carrier × C.carrier)) S + ENNReal.ofReal ε ≤ 1 := by
      have hle1 : (πAC : Measure (A.carrier × C.carrier)) S ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      calc
        (πAC : Measure (A.carrier × C.carrier)) S + ENNReal.ofReal ε
            = ENNReal.ofReal ε + (πAC : Measure (A.carrier × C.carrier)) S := add_comm _ _
        _ ≤ (1 - (πAC : Measure (A.carrier × C.carrier)) S) +
              (πAC : Measure (A.carrier × C.carrier)) S := add_le_add hnot.le le_rfl
        _ = 1 := tsub_add_cancel_of_le hle1
    have hsub : (πAC : Measure (A.carrier × C.carrier)) S ≤ 1 - ENNReal.ofReal ε :=
      ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hsum
    exact hS_mass.not_ge hsub
  have hv_bad (i : Fin m) :
      (πAB : Measure (A.carrier × B.carrier))
        {p : A.carrier × B.carrier | h < |u' i p.1 - v i p.2|} ≤ ENNReal.ofReal h := by
    have hkf_le :
        kyFanEDist (πAB : Measure (A.carrier × B.carrier))
          (u' i ∘ Prod.fst) (v i ∘ Prod.snd) ≤ ENNReal.ofReal h := (hv_kf i).le
    rw [kyFanEDist_le_iff] at hkf_le
    refine (measure_mono fun p hp ↦ ?_).trans hkf_le
    change ENNReal.ofReal h < edist (u' i p.1) (v i p.2)
    rw [edist_dist, Real.dist_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (hh0.trans hp)).mpr hp
  have hfst_eq :
      (πAB : Measure (A.carrier × B.carrier)).fst =
        (πAC : Measure (A.carrier × C.carrier)).fst :=
    πAB.property.fst_eq.trans πAC.property.fst_eq.symm
  obtain ⟨γ, hγAB, hγAC⟩ :=
    MeasureTheory.Measure.exists_glue_of_fst_eq
      (πAB : Measure (A.carrier × B.carrier))
      (ρ := (πAC : Measure (A.carrier × C.carrier))) hfst_eq
  have hγ_prob : IsProbabilityMeasure γ := ⟨by
    have h := congrArg (fun μ : Measure (A.carrier × B.carrier) ↦ μ Set.univ) hγAB
    rw [Measure.map_apply (measurable_id.prodMap measurable_fst) .univ, Set.preimage_univ] at h
    exact h.trans measure_univ⟩
  let πBC_meas : Measure (B.carrier × C.carrier) := γ.snd
  have hπBC_fst : πBC_meas.fst = B.space.reference := by
    have hcomp :
        (Prod.fst : B.carrier × C.carrier → B.carrier) ∘ Prod.snd =
          Prod.snd ∘ Prod.map (id : A.carrier → A.carrier)
            (Prod.fst : B.carrier × C.carrier → B.carrier) := rfl
    change γ.snd.fst = B.space.reference
    rw [Measure.fst, Measure.snd,
      Measure.map_map measurable_fst measurable_snd, hcomp,
      ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst),
      hγAB, ← Measure.snd, πAB.property.snd_eq]
    rfl
  have hπBC_snd : πBC_meas.snd = C.space.reference := by
    have hcomp :
        (Prod.snd : B.carrier × C.carrier → C.carrier) ∘ Prod.snd =
          Prod.snd ∘ Prod.map (id : A.carrier → A.carrier)
            (Prod.snd : B.carrier × C.carrier → C.carrier) := rfl
    change γ.snd.snd = C.space.reference
    rw [Measure.snd, Measure.snd,
      Measure.map_map measurable_snd measurable_snd, hcomp,
      ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd),
      hγAC, ← Measure.snd, πAC.property.snd_eq]
    rfl
  let πBC : TauCeti.Coupling B.probMeasure C.probMeasure :=
    ⟨⟨πBC_meas, inferInstance⟩, ⟨hπBC_fst, hπBC_snd⟩⟩
  let E : Set (A.carrier × B.carrier × C.carrier) :=
    {w | (w.1, w.2.2) ∈ S ∧ ∀ i : Fin m, |u' i w.1 - v i w.2.1| ≤ h}
  have hEc_eq :
      Eᶜ =
        (Prod.map id Prod.snd ⁻¹' Sᶜ) ∪
          ⋃ i : Fin m,
            (Prod.map id Prod.fst ⁻¹' {p : A.carrier × B.carrier | h < |u' i p.1 - v i p.2|}) := by
    ext w
    by_cases hmem : (w.1, w.2.2) ∈ S <;> simp [E, hmem, Prod.map]
  have hγEc : γ Eᶜ ≤ ENNReal.ofReal (ε + (m : ℝ) * h) := by
    rw [hEc_eq]
    have h1 : γ (Prod.map id Prod.snd ⁻¹' Sᶜ) ≤ ENNReal.ofReal ε := by
      rw [← Measure.map_apply (measurable_id.prodMap measurable_snd) hS_cl.measurableSet.compl,
        hγAC]
      exact hS_compl
    have h2 (i : Fin m) :
        γ (Prod.map id Prod.fst ⁻¹' {p : A.carrier × B.carrier | h < |u' i p.1 - v i p.2|}) ≤
          ENNReal.ofReal h := by
      have hopen : IsOpen {p : A.carrier × B.carrier | h < |u' i p.1 - v i p.2|} :=
        isOpen_lt continuous_const
          (((hu'_lip i).continuous.comp continuous_fst).sub
            ((hv_lip i).continuous.comp continuous_snd)).abs
      rw [← Measure.map_apply (measurable_id.prodMap measurable_fst) hopen.measurableSet, hγAB]
      exact hv_bad i
    have hsum_le :
        γ (⋃ i : Fin m,
            Prod.map id Prod.fst ⁻¹' {p : A.carrier × B.carrier | h < |u' i p.1 - v i p.2|}) ≤
          ENNReal.ofReal ((m : ℝ) * h) := by
      refine (measure_iUnion_le _).trans ?_
      calc
        ∑' i : Fin m,
            γ (Prod.map id Prod.fst ⁻¹' {p : A.carrier × B.carrier | h < |u' i p.1 - v i p.2|})
            = ∑ i : Fin m,
                γ (Prod.map id Prod.fst ⁻¹'
                  {p : A.carrier × B.carrier | h < |u' i p.1 - v i p.2|}) := tsum_fintype _
        _ ≤ ∑ _i : Fin m, ENNReal.ofReal h := Finset.sum_le_sum fun i _ ↦ h2 i
        _ = (m : ℝ≥0∞) * ENNReal.ofReal h := by simp
        _ = ENNReal.ofReal (m : ℝ) * ENNReal.ofReal h := by rw [ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal ((m : ℝ) * h) :=
            (ENNReal.ofReal_mul (Nat.cast_nonneg m)).symm
    calc
      γ ((Prod.map id Prod.snd ⁻¹' Sᶜ) ∪
            ⋃ i : Fin m,
              Prod.map id Prod.fst ⁻¹' {p : A.carrier × B.carrier | h < |u' i p.1 - v i p.2|})
          ≤ γ (Prod.map id Prod.snd ⁻¹' Sᶜ) +
              γ (⋃ i : Fin m,
                Prod.map id Prod.fst ⁻¹'
                  {p : A.carrier × B.carrier | h < |u' i p.1 - v i p.2|}) :=
            measure_union_le _ _
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ((m : ℝ) * h) := add_le_add h1 hsum_le
      _ = ENNReal.ofReal (ε + (m : ℝ) * h) :=
          (ENNReal.ofReal_add hε0.le (by positivity)).symm
  let R : Set (B.carrier × C.carrier) := Prod.snd '' E
  let G : Set (B.carrier × C.carrier) := closure R
  have hG_cl : IsClosed G := isClosed_closure
  have hmass_G :
      1 - (πBC : Measure (B.carrier × C.carrier)) G ≤ ENNReal.ofReal (ε + (m : ℝ) * h) := by
    rw [← prob_compl_eq_one_sub hG_cl.measurableSet]
    change γ.snd Gᶜ ≤ ENNReal.ofReal (ε + (m : ℝ) * h)
    rw [Measure.snd, Measure.map_apply measurable_snd hG_cl.measurableSet.compl]
    have hsub : Prod.snd ⁻¹' Gᶜ ⊆ Eᶜ := fun w hw hE ↦
      hw (subset_closure ⟨w, hE, rfl⟩)
    exact (measure_mono hsub).trans hγEc
  have hR_bound : ∀ q₁ ∈ R, ∀ q₂ ∈ R, dist q₁.2 q₂.2 - dist q₁.1 q₂.1 ≤ ε + 2 * h := by
    rintro _ ⟨⟨x₁, y₁, t₁⟩, hE₁, rfl⟩ _ ⟨⟨x₂, y₂, t₂⟩, hE₂, rfl⟩
    have hsup : ⨆ i : Fin (Nat.card C.carrier), |u i x₁ - u i x₂| ≤ dist y₁ y₂ + 2 * h := by
      have : Nonempty (Fin (Nat.card C.carrier)) := ⟨⟨0, by omega⟩⟩
      refine ciSup_le fun j ↦ ?_
      let i : Fin m := Fin.cast hm_eq.symm j
      have hu_eq : ∀ x, u j x = u' i x := fun x ↦ by simp [u', i]
      rw [hu_eq x₁, hu_eq x₂]
      have h1 : |u' i x₁ - v i y₁| ≤ h := hE₁.2 i
      have h2 : |u' i x₂ - v i y₂| ≤ h := hE₂.2 i
      have hv_dist : |v i y₁ - v i y₂| ≤ dist y₁ y₂ := by
        simpa [Real.dist_eq] using (hv_lip i).dist_le_mul y₁ y₂
      have htri :
          |u' i x₁ - u' i x₂| ≤
            |u' i x₁ - v i y₁| + |v i y₁ - v i y₂| + |v i y₂ - u' i x₂| := by
        calc
          |u' i x₁ - u' i x₂|
              = |(u' i x₁ - v i y₁) + ((v i y₁ - v i y₂) + (v i y₂ - u' i x₂))| := by ring_nf
          _ ≤ |u' i x₁ - v i y₁| + |(v i y₁ - v i y₂) + (v i y₂ - u' i x₂)| := abs_add_le _ _
          _ ≤ |u' i x₁ - v i y₁| + (|v i y₁ - v i y₂| + |v i y₂ - u' i x₂|) :=
              add_le_add le_rfl (abs_add_le _ _)
          _ = |u' i x₁ - v i y₁| + |v i y₁ - v i y₂| + |v i y₂ - u' i x₂| := by ring
      rw [abs_sub_comm (v i y₂) (u' i x₂)] at htri
      linarith
    have hctrl := hS_ctrl (x₁, t₁) hE₁.1 (x₂, t₂) hE₂.1
    dsimp only at hctrl ⊢
    linarith
  have hG_bound : ∀ q₁ ∈ G, ∀ q₂ ∈ G, dist q₁.2 q₂.2 - dist q₁.1 q₂.1 ≤ ε + 2 * h := by
    let F : (B.carrier × C.carrier) × (B.carrier × C.carrier) → ℝ :=
      fun p ↦ dist p.1.2 p.2.2 - dist p.1.1 p.2.1
    have hF_cont : Continuous F :=
      (continuous_dist.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))).sub
      (continuous_dist.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd)))
    have hclosed : IsClosed {p | F p ≤ ε + 2 * h} := isClosed_Iic.preimage hF_cont
    have hsub : R ×ˢ R ⊆ {p | F p ≤ ε + 2 * h} := by
      rintro ⟨q₁, q₂⟩ ⟨hq₁, hq₂⟩
      exact hR_bound q₁ hq₁ q₂ hq₂
    have hcl_sub : G ×ˢ G ⊆ {p | F p ≤ ε + 2 * h} := by
      rw [← closure_prod_eq]
      exact closure_minimal hsub hclosed
    intro q₁ hq₁ q₂ hq₂
    exact hcl_sub (Set.mk_mem_prod hq₁ hq₂)
  have hdis_G : orientedSetDistortion G ≤ ENNReal.ofReal (ε + (m : ℝ) * h) := by
    rw [orientedSetDistortion_def]
    refine iSup_le fun p ↦ iSup_le fun q ↦ ENNReal.ofReal_le_ofReal ?_
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have h2m : 2 * h ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hm_real hh0.le
    linarith [hG_bound p.1 p.2 q.1 q.2]
  have hed : orientedBoxEDist B C ≤ ENNReal.ofReal (ε + (m : ℝ) * h) :=
    (orientedBoxEDist_le_of_isClosed πBC hG_cl).trans (max_le hdis_G hmass_G)
  rw [MetricMeasure.orientedBoxDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma orientedBoxDist_sub_le_of_isFinite (A B : FullProbMMSpace) {C : FullProbMMSpace}
    (hC : C.IsFinite) :
    MetricMeasure.orientedBoxDist B C - MetricMeasure.orientedBoxDist A C ≤
      (C.supportCard : ℝ) * A.obsDist B := by
  have hC_fin : Finite C.carrier := (FullProbMMSpace.isFinite_def C).mp hC
  by_cases hA1 : MetricMeasure.orientedBoxDist A C = 1
  · have hB1 : MetricMeasure.orientedBoxDist B C ≤ 1 := MetricMeasure.orientedBoxDist_le_one B C
    have hrhs : 0 ≤ (C.supportCard : ℝ) * A.obsDist B :=
      mul_nonneg (Nat.cast_nonneg _) (FullProbMMSpace.obsDist_nonneg A B)
    linarith
  have hA_lt1 : MetricMeasure.orientedBoxDist A C < 1 :=
    (MetricMeasure.orientedBoxDist_le_one A C).lt_of_ne hA1
  have hm_pos : 1 ≤ C.supportCard := by
    rw [FullProbMMSpace.supportCard_def]
    exact Nat.card_pos
  by_cases hm1 : C.supportCard = 1
  · have hsub : Subsingleton C.carrier := by
      have : Fintype C.carrier := Fintype.ofFinite C.carrier
      rw [FullProbMMSpace.supportCard_def, Nat.card_eq_fintype_card] at hm1
      exact Fintype.card_le_one_iff_subsingleton.mp hm1.le
    rw [orientedBoxDist_eq_zero_of_subsingleton A C hsub,
      orientedBoxDist_eq_zero_of_subsingleton B C hsub, sub_self]
    exact mul_nonneg (Nat.cast_nonneg _) (FullProbMMSpace.obsDist_nonneg A B)
  have hm2 : 2 ≤ C.supportCard := by omega
  by_contra hlt
  push Not at hlt
  let η : ℝ :=
    MetricMeasure.orientedBoxDist B C -
      (MetricMeasure.orientedBoxDist A C + (C.supportCard : ℝ) * A.obsDist B)
  have hη : 0 < η := by dsimp [η]; linarith
  let ε : ℝ :=
    MetricMeasure.orientedBoxDist A C + min (η / 2) ((1 - MetricMeasure.orientedBoxDist A C) / 2)
  have hA_eps : MetricMeasure.orientedBoxDist A C < ε := by
    dsimp [ε]
    have hmin : 0 < min (η / 2) ((1 - MetricMeasure.orientedBoxDist A C) / 2) :=
      lt_min (by linarith) (by linarith)
    linarith
  have hε1 : ε < 1 := by
    dsimp [ε]
    have hmin :
        min (η / 2) ((1 - MetricMeasure.orientedBoxDist A C) / 2) ≤
          (1 - MetricMeasure.orientedBoxDist A C) / 2 := min_le_right _ _
    linarith
  have hε_ub : ε ≤ MetricMeasure.orientedBoxDist A C + η / 2 := by
    dsimp [ε]
    linarith [min_le_left (η / 2) ((1 - MetricMeasure.orientedBoxDist A C) / 2)]
  have hm_real_pos : (0 : ℝ) < C.supportCard := by exact_mod_cast (by omega : 0 < C.supportCard)
  let h : ℝ := A.obsDist B + η / (4 * C.supportCard)
  have hB_h : A.obsDist B < h := by
    dsimp [h]
    have : 0 < η / (4 * (C.supportCard : ℝ)) := by positivity
    linarith
  have hbd := orientedBoxDist_le_add_mul_of_lt A B C hC_fin hm2 hA_eps hε1 hB_h
  have hmh : (C.supportCard : ℝ) * h = (C.supportCard : ℝ) * A.obsDist B + η / 4 := by
    dsimp [h]
    field_simp [hm_real_pos.ne']
  linarith

/-- Quantitative finite-test comparison with observable distance: for every finite mm-class `T`,
`|X.orientedBoxDist T - Y.orientedBoxDist T| ≤ (T.supportCard : ℝ) * X.obsDist Y`. -/
theorem prop_forward_finite_oriented (X Y : MMClass) {T : MMClass} (hT : T.IsFinite) :
    |X.orientedBoxDist T - Y.orientedBoxDist T| ≤ (T.supportCard : ℝ) * X.obsDist Y := by
  induction X using MMClass.ind with | _ A =>
  induction Y using MMClass.ind with | _ B =>
  induction T using MMClass.ind with | _ C =>
  rw [MMClass.isFinite_mk] at hT
  simp only [MMClass.orientedBoxDist_mk, MMClass.supportCard_mk, MMClass.obsDist_mk]
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [FullProbMMSpace.obsDist_comm A B]
    exact orientedBoxDist_sub_le_of_isFinite B A hT
  · exact orientedBoxDist_sub_le_of_isFinite A B hT

/-- Domination of `mmDFin` by Gromov's observable distance: `mmDFin X Y ≤ X.obsDist Y` for all
mm-classes `X, Y : MMClass`. -/
theorem mmDFin_le_obsDist (X Y : MMClass) : mmDFin X Y ≤ X.obsDist Y := by
  rw [mmDFin_def]
  refine dFin_le fun T hT ↦ ?_
  rw [Pyramid.coe_toDownwardFamily, Pyramid.coe_toDownwardFamily,
    ← prop_finite_coordinate X hT, ← prop_finite_coordinate Y hT]
  have hw_pos : 0 < (T.supportCard : ℝ) + T.diam :=
    zero_lt_one.trans_le (MMClass.one_le_supportCard_add_diam_of_isFinite hT)
  have hw_ge : (T.supportCard : ℝ) ≤ (T.supportCard : ℝ) + T.diam :=
    le_add_of_nonneg_right (MMClass.diam_nonneg T)
  have hle :
      |X.orientedBoxDist T - Y.orientedBoxDist T| ≤
        ((T.supportCard : ℝ) + T.diam) * X.obsDist Y :=
    (prop_forward_finite_oriented X Y hT).trans
      (mul_le_mul_of_nonneg_right hw_ge (MMClass.obsDist_nonneg X Y))
  exact (div_le_iff₀' hw_pos).mpr hle

/-- Combined quantitative comparison theorem: finite-test oriented Box differences are bounded by
`#T * obsDist`, and consequently `mmDFin X Y ≤ X.obsDist Y`. -/
theorem prop_forward_finite (X Y : MMClass) :
    (∀ T : MMClass, T.IsFinite →
      |X.orientedBoxDist T - Y.orientedBoxDist T| ≤ (T.supportCard : ℝ) * X.obsDist Y) ∧
      mmDFin X Y ≤ X.obsDist Y :=
  ⟨fun _ hT ↦ prop_forward_finite_oriented X Y hT, mmDFin_le_obsDist X Y⟩

/-! ### Refutation of a Uniform Converse Bound -/

/-- No modulus `ω : ℝ → ℝ` tending to `0` from the right satisfies
`X.obsDist Y ≤ ω (mmDFin X Y)` uniformly over all pairs `X, Y : MMClass`. -/
theorem rem_no_uniform_converse :
    ∀ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) →
      ¬ ∀ X Y : MMClass, X.obsDist Y ≤ ω (mmDFin X Y) := by
  intro ω hω hle
  apply not_exists_cauchy_subseq_obsEDist_sphereMM
  refine ⟨fun n ↦ n + 1, fun n ↦ Nat.succ_pos n, fun _ _ h ↦ Nat.succ_lt_succ h, fun ε hε ↦ ?_⟩
  let δ : ℝ := if ε = ∞ then 1 else ε.toReal / 2
  have hδ0 : 0 < δ := by
    by_cases htop : ε = ∞
    · simp [δ, htop]
    · simp only [δ, htop, ↓reduceIte]
      exact half_pos (ENNReal.toReal_pos hε.ne' htop)
  have hδε : ENNReal.ofReal δ < ε := by
    by_cases htop : ε = ∞
    · simp [δ, htop]
    · simp only [δ, htop, ↓reduceIte]
      have hhalf : ε.toReal / 2 < ε.toReal := half_lt_self (ENNReal.toReal_pos hε.ne' htop)
      simpa only [ENNReal.ofReal_toReal htop] using
        (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' htop)).mpr hhalf
  obtain ⟨η, hη0, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hω δ hδ0
  have htend :
      Tendsto (fun n ↦ Pyramid.associated (MMClass.mk (sphereMM (n + 1) (Nat.succ_pos n))))
        atTop (𝓝 gaussianPyramid) := tendsto_associated_sphereMM
  have htend_dist :
      Tendsto (fun n ↦ dFin (Pyramid.associated (MMClass.mk (sphereMM (n + 1)
        (Nat.succ_pos n)))).toDownwardFamily gaussianPyramid.toDownwardFamily) atTop (𝓝 0) := by
    have htop : pyramidDFinMetricSpace.toUniformSpace.toTopologicalSpace =
        Pyramid.instTopologicalSpace := pyramidDFinMetricSpace_top_eq_weakTop
    have hdist_lim :
        @Tendsto ℕ Pyramid
          (fun n ↦ Pyramid.associated (MMClass.mk (sphereMM (n + 1) (Nat.succ_pos n))))
          atTop (@nhds Pyramid pyramidDFinMetricSpace.toUniformSpace.toTopologicalSpace
            gaussianPyramid) := by
      rwa [htop]
    have h0 := (@tendsto_iff_dist_tendsto_zero Pyramid ℕ pyramidDFinMetricSpace.toPseudoMetricSpace
      (fun n ↦ Pyramid.associated (MMClass.mk (sphereMM (n + 1) (Nat.succ_pos n))))
      atTop gaussianPyramid).mp hdist_lim
    simpa only [pyramidDFinMetricSpace_dist] using h0
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp ((Metric.tendsto_nhds.mp htend_dist) (η / 2) (half_pos hη0))
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  let X : ℕ → MMClass := fun k ↦ MMClass.mk (sphereMM (k + 1) (Nat.succ_pos k))
  have hi' : dFin (Pyramid.associated (X i)).toDownwardFamily gaussianPyramid.toDownwardFamily <
      η / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (dFin_nonneg _ _)] using hN i hi
  have hj' : dFin (Pyramid.associated (X j)).toDownwardFamily gaussianPyramid.toDownwardFamily <
      η / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (dFin_nonneg _ _)] using hN j hj
  have hd_lt : mmDFin (X i) (X j) < η := by
    rw [mmDFin_def]
    calc
      dFin (Pyramid.associated (X i)).toDownwardFamily (Pyramid.associated (X j)).toDownwardFamily
          ≤ dFin (Pyramid.associated (X i)).toDownwardFamily gaussianPyramid.toDownwardFamily +
              dFin gaussianPyramid.toDownwardFamily (Pyramid.associated (X j)).toDownwardFamily :=
            dFin_triangle _ _ _
      _ = dFin (Pyramid.associated (X i)).toDownwardFamily gaussianPyramid.toDownwardFamily +
            dFin (Pyramid.associated (X j)).toDownwardFamily gaussianPyramid.toDownwardFamily := by
            rw [dFin_comm gaussianPyramid.toDownwardFamily _]
      _ < η / 2 + η / 2 := add_lt_add hi' hj'
      _ = η := add_halves η
  have hobs_real : (X i).obsDist (X j) < δ := by
    by_cases hEq : X i = X j
    · rw [hEq, MMClass.obsDist_self]
      exact hδ0
    · have hpos : 0 < mmDFin (X i) (X j) :=
        (mmDFin_nonneg (X i) (X j)).lt_of_ne' (mt mmDFin_eq_zero_iff.mp hEq)
      have hω_lt : |ω (mmDFin (X i) (X j)) - 0| < δ :=
        hη hpos (by simpa [Real.dist_eq, abs_of_pos hpos] using hd_lt)
      rw [sub_zero] at hω_lt
      exact (hle (X i) (X j)).trans_lt ((le_abs_self _).trans_lt hω_lt)
  have hed :
      MeasureTheory.obsEDist (sphereMM (i + 1) (Nat.succ_pos i)).space.reference
          (sphereMM (j + 1) (Nat.succ_pos j)).space.reference =
        ENNReal.ofReal ((X i).obsDist (X j)) := by
    rw [← FullProbMMSpace.obsEDist_def, ← MMClass.obsEDist_mk, MMClass.obsDist_eq_toReal_obsEDist,
      ENNReal.ofReal_toReal (MMClass.obsEDist_ne_top _ _)]
  rw [hed]
  exact (ENNReal.ofReal_le_ofReal hobs_real.le).trans_lt hδε

/-- Domain-restricted `[0, 1] → [0, ∞)` form of `rem_no_uniform_converse`. -/
theorem rem_no_uniform_converse_Icc :
    ¬ ∃ ω : Set.Icc (0 : ℝ) 1 → ℝ,
      (∀ t, 0 ≤ ω t) ∧
      Tendsto (fun t : ℝ ↦ if h : t ∈ Set.Icc (0 : ℝ) 1 then ω ⟨t, h⟩ else 0) (𝓝[>] 0) (𝓝 0) ∧
      ∀ X Y : MMClass, X.obsDist Y ≤ ω ⟨mmDFin X Y, mmDFin_nonneg X Y, mmDFin_le_one X Y⟩ := by
  rintro ⟨ω, _, hω_tend, hω_le⟩
  refine rem_no_uniform_converse
    (fun t : ℝ ↦ if h : t ∈ Set.Icc (0 : ℝ) 1 then ω ⟨t, h⟩ else 0) hω_tend fun X Y ↦ ?_
  have hmem : mmDFin X Y ∈ Set.Icc (0 : ℝ) 1 := ⟨mmDFin_nonneg X Y, mmDFin_le_one X Y⟩
  split_ifs
  exact hω_le X Y

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness showing `0 < mmDFin X Y ≤ X.obsDist Y` between the one-point mm-class
and the uniform two-point space on `{0, 1}`. -/
theorem exists_nondegenerate_concentration_gap :
    ∃ X Y : MMClass, 0 < mmDFin X Y ∧ mmDFin X Y ≤ X.obsDist Y := by
  let δ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac (0 : ℝ), inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨MeasureTheory.twoPointUniformMeasure, inferInstance⟩
  let X : MMClass := MMClass.point
  let Y : MMClass := MMClass.ofProbMeasure ν
  refine ⟨X, Y, (mmDFin_nonneg X Y).lt_of_ne' fun h0 ↦ ?_, mmDFin_le_obsDist X Y⟩
  have hXY : X = Y := mmDFin_eq_zero_iff.mp h0
  have hle : Y ≤ X := hXY.symm.le
  change MMClass.ofProbMeasure ν ≤ MMClass.point at hle
  rw [MMClass.point_def, MMClass.ofProbMeasure_def δ₀, MMClass.ofProbMeasure_def ν,
    MMClass.mk_le_mk_iff] at hle
  obtain ⟨f, _, hf_mp⟩ := hle
  have hsupp0 : (0 : ℝ) ∈ (ν : Measure ℝ).support := by
    by_contra hna
    rw [Measure.notMem_support_iff, Filter.eventually_smallSets] at hna
    obtain ⟨s, hs, h0s⟩ := hna
    obtain ⟨O, hOs, hO_open, h0O⟩ := _root_.mem_nhds_iff.mp hs
    have hνO : (ν : Measure ℝ) O = 0 := h0s O hOs
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ * Measure.dirac (0 : ℝ) O := by
      rw [Measure.dirac_apply' _ hO_open.measurableSet, Set.indicator_of_mem h0O,
        Pi.one_apply, mul_one]
      norm_num
    have hleO : (2 : ℝ≥0∞)⁻¹ * Measure.dirac (0 : ℝ) O ≤ (ν : Measure ℝ) O := by
      change (2 : ℝ≥0∞)⁻¹ * Measure.dirac (0 : ℝ) O ≤ twoPointUniformMeasure O
      exact le_self_add
    rw [hνO] at hleO
    exact (hpos.trans_le hleO).false
  have hsupp1 : (1 : ℝ) ∈ (ν : Measure ℝ).support := by
    by_contra hna
    rw [Measure.notMem_support_iff, Filter.eventually_smallSets] at hna
    obtain ⟨s, hs, h1s⟩ := hna
    obtain ⟨O, hOs, hO_open, h1O⟩ := _root_.mem_nhds_iff.mp hs
    have hνO : (ν : Measure ℝ) O = 0 := h1s O hOs
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ * Measure.dirac (1 : ℝ) O := by
      rw [Measure.dirac_apply' _ hO_open.measurableSet, Set.indicator_of_mem h1O,
        Pi.one_apply, mul_one]
      norm_num
    have hleO : (2 : ℝ≥0∞)⁻¹ * Measure.dirac (1 : ℝ) O ≤ (ν : Measure ℝ) O := by
      change (2 : ℝ≥0∞)⁻¹ * Measure.dirac (1 : ℝ) O ≤ twoPointUniformMeasure O
      exact le_add_self
    rw [hνO] at hleO
    exact (hpos.trans_le hleO).false
  have hrange := FullProbMMSpace.range_ofProbMeasureInclusion ν
  have hy₀_mem : (0 : ℝ) ∈ Set.range (FullProbMMSpace.ofProbMeasureInclusion ν) :=
    hrange ▸ hsupp0
  have hy₁_mem : (1 : ℝ) ∈ Set.range (FullProbMMSpace.ofProbMeasureInclusion ν) :=
    hrange ▸ hsupp1
  obtain ⟨y₀, hy₀⟩ := hy₀_mem
  obtain ⟨y₁, hy₁⟩ := hy₁_mem
  have hpos0 : 0 < (FullProbMMSpace.ofProbMeasure ν).space.reference (Metric.ball y₀ (1 / 2)) :=
    FullProbMMSpace.measure_pos_of_isOpen _ Metric.isOpen_ball
      (Metric.nonempty_ball.mpr (by norm_num))
  have hpos1 : 0 < (FullProbMMSpace.ofProbMeasure ν).space.reference (Metric.ball y₁ (1 / 2)) :=
    FullProbMMSpace.measure_pos_of_isOpen _ Metric.isOpen_ball
      (Metric.nonempty_ball.mpr (by norm_num))
  have hpre0_pos :
      0 < (FullProbMMSpace.ofProbMeasure δ₀).space.reference (f ⁻¹' Metric.ball y₀ (1 / 2)) := by
    rwa [← hf_mp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet] at hpos0
  have hpre1_pos :
      0 < (FullProbMMSpace.ofProbMeasure δ₀).space.reference (f ⁻¹' Metric.ball y₁ (1 / 2)) := by
    rwa [← hf_mp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet] at hpos1
  obtain ⟨x₀, hx₀⟩ : (f ⁻¹' Metric.ball y₀ (1 / 2)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      rw [h, measure_empty] at hpre0_pos
      exact lt_irrefl 0 hpre0_pos
  obtain ⟨x₁, hx₁⟩ : (f ⁻¹' Metric.ball y₁ (1 / 2)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      rw [h, measure_empty] at hpre1_pos
      exact lt_irrefl 0 hpre1_pos
  have hsub_pt : (δ₀ : Measure ℝ).support ⊆ ({(0 : ℝ)} : Set ℝ) := by
    refine Measure.support_subset_of_isClosed isClosed_singleton ?_
    rw [mem_ae_iff]
    simp [δ₀, Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl]
  have hx₀_mem : FullProbMMSpace.ofProbMeasureInclusion δ₀ x₀ ∈ (δ₀ : Measure ℝ).support :=
    FullProbMMSpace.range_ofProbMeasureInclusion δ₀ ▸ Set.mem_range_self x₀
  have hx₁_mem : FullProbMMSpace.ofProbMeasureInclusion δ₀ x₁ ∈ (δ₀ : Measure ℝ).support :=
    FullProbMMSpace.range_ofProbMeasureInclusion δ₀ ▸ Set.mem_range_self x₁
  have hx₀_eq : FullProbMMSpace.ofProbMeasureInclusion δ₀ x₀ = 0 := by
    simpa using hsub_pt hx₀_mem
  have hx₁_eq : FullProbMMSpace.ofProbMeasureInclusion δ₀ x₁ = 0 := by
    simpa using hsub_pt hx₁_mem
  have hx_eq : x₀ = x₁ :=
    (FullProbMMSpace.ofProbMeasureInclusion_isometry δ₀).injective (hx₀_eq.trans hx₁_eq.symm)
  rw [Set.mem_preimage, hx_eq] at hx₀
  have hdy : dist y₀ y₁ < 1 := by
    have htri := dist_triangle y₀ (f x₁) y₁
    rw [dist_comm y₀ (f x₁)] at htri
    linarith [Metric.mem_ball.mp hx₀, Metric.mem_ball.mp hx₁]
  rw [← (FullProbMMSpace.ofProbMeasureInclusion_isometry ν).dist_eq y₀ y₁, hy₀, hy₁,
    Real.dist_eq, zero_sub, abs_neg, abs_one] at hdy
  linarith

end Papers.arxiv_2610_27795

end
