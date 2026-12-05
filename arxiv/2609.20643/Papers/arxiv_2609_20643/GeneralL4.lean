module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.LocalL2General

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# General Ball $L^4$ Extension Estimate

This module formalizes Theorem `thm:direct-general-ball` of Section 3.2
(`30_direct_general_RGM-EN.tex:275-309`) of `arXiv:2609.20643`:

- `ConvexPlanarCurve.RotatedGraphChart.direct_general_ball_chart`: single-chart local $L^4$ ball
  estimate combining terminal cap decomposition (`exists_terminal_partition`), sumset
  biorthogonality (`biortho_general`), local $L^2$ neighbor control (`local_L2_general`),
  transverse bilinear Plancherel (`bilinear_identity`), and the general energy–sum equivalence
  (`energy_sum_general`).
- `ConvexPlanarCurve.direct_general_ball` (Theorem `thm:direct-general-ball`): global local $L^4$
  ball bound $\int_{B(x_0, R)} |E_\Gamma f(x)|^4 \, dx \le C \, \mathcal{E}_{R, \Gamma}(f)$ via a
  finite rotated graph chart cover of $\Gamma$.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace FourierTransform Pointwise
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Fubini Swap and Finite-Sum $L^4$ Helpers -/

private lemma lintegral_capIcc_norm_div_swap (Γ : ConvexPlanarCurve) {I J : Set ℝ}
    (hIm : MeasurableSet I) (hJm : MeasurableSet J)
    (hI : I ⊆ Set.Icc 0 Γ.length) (hJ : J ⊆ Set.Icc 0 Γ.length)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : AEStronglyMeasurable f Γ.surfaceMeasure) :
    (∫⁻ u in I, ∫⁻ v in J,
      ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 / ‖Γ.normal u - Γ.normal v‖)) =
    ∫⁻ v in J, ∫⁻ u in I,
      ENNReal.ofReal (‖f (Γ.pos v)‖ ^ 2 * ‖f (Γ.pos u)‖ ^ 2 / ‖Γ.normal v - Γ.normal u‖) := by
  have hf_comp : AEStronglyMeasurable (fun t ↦ f (Γ.pos t))
      (volume.restrict (Set.Icc 0 Γ.length)) := by
    have hf' : AEStronglyMeasurable f
        (Measure.map Γ.pos (volume.restrict (Set.Icc 0 Γ.length))) := by
      rwa [← Γ.arcLengthMeasure_def, ← Γ.surfaceMeasure_def]
    have hae : AEMeasurable Γ.pos (volume.restrict (Set.Icc 0 Γ.length)) := by
      simpa [Γ.arcLengthMeasure_def] using Γ.aemeasurable_pos
    exact hf'.comp_aemeasurable hae
  let fm : ℝ → ℂ := hf_comp.mk (fun t ↦ f (Γ.pos t))
  have hfm_meas : Measurable fm := hf_comp.stronglyMeasurable_mk.measurable
  have hfm_ae : (fun t ↦ f (Γ.pos t)) =ᵐ[volume.restrict (Set.Icc 0 Γ.length)] fm :=
    hf_comp.ae_eq_mk
  have hfm_I : (fun t ↦ f (Γ.pos t)) =ᵐ[volume.restrict I] fm :=
    ae_restrict_of_ae_restrict_of_subset hI hfm_ae
  have hfm_J : (fun t ↦ f (Γ.pos t)) =ᵐ[volume.restrict J] fm :=
    ae_restrict_of_ae_restrict_of_subset hJ hfm_ae
  let nm : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Γ.normal (min Γ.length (max 0 t))
  have hnm_cont : Continuous nm :=
    (Γ.continuousOn_normal.mono Γ.Icc_subset_paramDomain).comp_continuous
      (continuous_const.min (continuous_const.max continuous_id))
      fun _ ↦ ⟨le_min Γ.length_pos.le (le_max_left _ _), min_le_left _ _⟩
  let K0 : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖fm p.1‖ ^ 2 * ‖fm p.2‖ ^ 2 / ‖nm p.1 - nm p.2‖)
  have hK0_meas : Measurable K0 :=
    Measurable.ennreal_ofReal ((((hfm_meas.comp measurable_fst).norm.pow_const 2).mul
      ((hfm_meas.comp measurable_snd).norm.pow_const 2)).div
      (((hnm_cont.measurable.comp measurable_fst).sub
        (hnm_cont.measurable.comp measurable_snd)).norm))
  have hL : (∫⁻ u in I, ∫⁻ v in J,
      ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 / ‖Γ.normal u - Γ.normal v‖)) =
      ∫⁻ u in I, ∫⁻ v in J, K0 (u, v) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfm_I, ae_restrict_mem hIm] with u hfu hu
    have hu0 := hI hu
    refine lintegral_congr_ae ?_
    filter_upwards [hfm_J, ae_restrict_mem hJm] with v hfv hv
    have hv0 := hJ hv
    dsimp only [K0, nm]
    rw [hfu, hfv, max_eq_right hu0.1, min_eq_right hu0.2, max_eq_right hv0.1, min_eq_right hv0.2]
  have hR : (∫⁻ v in J, ∫⁻ u in I,
      ENNReal.ofReal (‖f (Γ.pos v)‖ ^ 2 * ‖f (Γ.pos u)‖ ^ 2 / ‖Γ.normal v - Γ.normal u‖)) =
      ∫⁻ v in J, ∫⁻ u in I, K0 (u, v) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfm_J, ae_restrict_mem hJm] with v hfv hv
    have hv0 := hJ hv
    refine lintegral_congr_ae ?_
    filter_upwards [hfm_I, ae_restrict_mem hIm] with u hfu hu
    have hu0 := hI hu
    dsimp only [K0, nm]
    rw [hfu, hfv, max_eq_right hu0.1, min_eq_right hu0.2, max_eq_right hv0.1, min_eq_right hv0.2,
      mul_comm (‖fm v‖ ^ 2), norm_sub_rev]
  rw [hL, hR, lintegral_lintegral_swap hK0_meas.aemeasurable]

private lemma sq_sum_fin_le {N : ℕ} (a : Fin N → ℝ) :
    (∑ i : Fin N, a i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, a i ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · set S := ∑ i : Fin N, a i
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hnn : 0 ≤ ∑ i : Fin N, ((N : ℝ) * a i - S) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : (∑ i : Fin N, ((N : ℝ) * a i - S) ^ 2) =
        (N : ℝ) * ((N : ℝ) * (∑ i : Fin N, a i ^ 2) - S ^ 2) := by
      have h1 : ∀ i : Fin N, ((N : ℝ) * a i - S) ^ 2 =
          (N : ℝ) ^ 2 * a i ^ 2 - (2 * (N : ℝ) * S) * a i + S ^ 2 := fun i ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [S]
      ring
    rw [hexp] at hnn
    have hsub := nonneg_of_mul_nonneg_right hnn hN_pos
    linarith

private lemma norm_sum_fin_pow_four_le {N : ℕ} (z : Fin N → ℂ) :
    ‖∑ i : Fin N, z i‖ ^ 4 ≤ (N : ℝ) ^ 3 * ∑ i : Fin N, ‖z i‖ ^ 4 := by
  have h1 := sq_sum_fin_le (fun i : Fin N ↦ ‖z i‖)
  have h2 := sq_sum_fin_le (fun i : Fin N ↦ ‖z i‖ ^ 2)
  calc ‖∑ i : Fin N, z i‖ ^ 4
      ≤ (∑ i : Fin N, ‖z i‖) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 4
    _ = ((∑ i : Fin N, ‖z i‖) ^ 2) ^ 2 := by ring
    _ ≤ ((N : ℝ) * ∑ i : Fin N, ‖z i‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (N : ℝ) ^ 2 * (∑ i : Fin N, ‖z i‖ ^ 2) ^ 2 := by ring
    _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) * ∑ i : Fin N, (‖z i‖ ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (N : ℝ) ^ 3 * ∑ i : Fin N, ‖z i‖ ^ 4 := by
        simp_rw [← pow_mul]
        ring

/-! ### 2. Single-Chart and Global Local $L^4$ Ball Estimates (`thm:direct-general-ball`) -/

namespace ConvexPlanarCurve

namespace RotatedGraphChart

/-- Single-chart local $L^4$ ball estimate (`thm:direct-general-ball`, working-chart step). -/
theorem direct_general_ball_chart {Γ : ConvexPlanarCurve} (ch : Γ.RotatedGraphChart)
    {D a₀ b₀ : ℝ} (hD : Γ.IsLocallyDoubling D) (hab : a₀ < b₀)
    (hchart_sub : Set.Icc a₀ b₀ ⊆ Set.Icc ch.a ch.b)
    (hab_Icc : Set.Icc a₀ b₀ ⊆ Set.Icc 0 Γ.length) :
    ∃ C_ch > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
      {f : EuclideanSpace ℝ (Fin 2) → ℂ},
      AEStronglyMeasurable f Γ.surfaceMeasure →
      (∀ ξ, ξ ∉ Γ.pos '' Set.Icc a₀ b₀ → f ξ = 0) →
      ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) ≤
        ENNReal.ofReal C_ch * Γ.generalEnergy R f := by
  have hsub_dom : Set.Icc a₀ b₀ ⊆ Γ.paramDomain := hchart_sub.trans ch.sub_domain
  have hang_ab : Γ.angle b₀ - Γ.angle a₀ ≤ Real.pi / 4 := by
    have hmono := Γ.strictMonoOn_angle.monotoneOn
    have h1 := hmono (ch.sub_domain ⟨le_rfl, ch.hab.le⟩) (hsub_dom ⟨le_rfl, hab.le⟩)
      (hchart_sub ⟨le_rfl, hab.le⟩).1
    have h2 := hmono (hsub_dom ⟨hab.le, le_rfl⟩) (ch.sub_domain ⟨ch.hab.le, le_rfl⟩)
      (hchart_sub ⟨hab.le, le_rfl⟩).2
    linarith [ch.angle_range]
  obtain ⟨P, adm, c_cap, C_cap, _, hc_cap_pos, hC_cap_pos, _, hcap_bounds⟩ :=
    Γ.exists_terminal_partition hD hab hsub_dom hang_ab
  obtain ⟨η₀, η₂, δ₀, c₀, M_ψ, A₀, C_η₂, hη₀_cd, hη₀_cs, hη₂_cd, hη₂_cs,
    hδ₀_pos, hc₀_pos, hM_ψ_pos, hA₀_ge1, hC_η₂_nn, hsupp₀, hsupp₂, hη₂_bdd, hψ_spec⟩ :=
    exists_ballSchwartzCutoff
  obtain ⟨C_bio, hC_bio_pos, _, hbio_l4⟩ := ch.biortho_general hD adm hchart_sub hA₀_ge1
  obtain ⟨C_L2, hC_L2_pos, hL2⟩ := Γ.local_L2_general hη₂_cd hη₂_cs hδ₀_pos
    (mul_pos two_pos (lt_of_lt_of_le zero_lt_one hA₀_ge1)) hC_η₂_nn hsupp₂ hη₂_bdd
  obtain ⟨c_es, hc_es_pos, _, _, hes⟩ := Γ.energy_sum_general hD adm hab_Icc
  obtain ⟨C_η₀_raw, hC_η₀_raw⟩ := hη₀_cd.continuous.bounded_above_of_compact_support hη₀_cs
  set C_η₀ := max 0 C_η₀_raw
  have hη₀_bdd : ∀ u, ‖η₀ u‖ ≤ C_η₀ := fun u ↦ (hC_η₀_raw u).trans (le_max_right _ _)
  obtain ⟨C_nb_term, hC_nb_term_def⟩ : ∃ x : ℝ, x =
      2 * ((2 * adm.n_nb + 1 : ℕ) : ℝ) * C_L2 * (C_cap ^ 2 / c_cap) * adm.C_adj ^ adm.n_nb :=
    ⟨_, rfl⟩
  have hCad_pos : 0 < adm.C_adj := lt_of_lt_of_le zero_lt_one adm.one_le_adj
  have hC_nb_term_pos : 0 < C_nb_term := hC_nb_term_def ▸ by positivity
  obtain ⟨C_far_term, hC_far_term_def⟩ : ∃ x : ℝ, x = M_ψ ^ 4 * (Real.pi / 2) := ⟨_, rfl⟩
  have hC_far_term_pos : 0 < C_far_term := hC_far_term_def ▸ by positivity
  obtain ⟨C_ch, hC_ch_def⟩ : ∃ x : ℝ, x =
      (c₀⁻¹ ^ 4 * C_bio * max C_nb_term C_far_term) * c_es⁻¹ := ⟨_, rfl⟩
  have hC_ch_pos : 0 < C_ch := hC_ch_def ▸ by positivity
  refine ⟨C_ch, hC_ch_pos, fun {R} hR x₀ {f} hf hf_supp ↦ ?_⟩
  rcases eq_or_lt_of_le (le_top : Γ.generalEnergy R f ≤ ⊤) with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_ch_pos).ne']
    exact le_top
  · have hRpos : 0 < R := by linarith
    obtain ⟨hf_l2, hf_int⟩ := Γ.memLp_and_integrable_of_generalEnergy_lt_top hRpos hf hfin
    have hf_comp : AEStronglyMeasurable (fun t ↦ f (Γ.pos t)) Γ.arcLengthMeasure := by
      have hf' : AEStronglyMeasurable f (Measure.map Γ.pos Γ.arcLengthMeasure) := by
        rwa [← ConvexPlanarCurve.surfaceMeasure_def]
      exact hf'.comp_aemeasurable Γ.aemeasurable_pos
    set n := (P R).n
    set s := δ₀ / R
    have hs_pos : 0 < s := div_pos hδ₀_pos hRpos
    let U : Set ℝ := Set.Ioo 0 Γ.length
    have hU_fund : U ⊆ Γ.fundDomain := fun t ht ↦ by
      rw [ConvexPlanarCurve.fundDomain_def]; split_ifs
      · exact ⟨ht.1.le, ht.2⟩
      · exact ⟨ht.1.le, ht.2.le⟩
    have hpos_inj_U : Set.InjOn Γ.pos U := Γ.injOn_pos_fundDomain.mono hU_fund
    have hpos_cont_U : ContinuousOn Γ.pos U :=
      Γ.continuousOn_pos.mono (Set.Ioo_subset_Icc_self.trans Γ.Icc_subset_paramDomain)
    let S_cap : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun j ↦ Γ.pos '' ((P R).cap j ∩ U)
    have hS_meas : ∀ j, MeasurableSet (S_cap j) := fun j ↦
      (((P R).measurableSet_cap j).inter measurableSet_Ioo).image_of_continuousOn_injOn
        (hpos_cont_U.mono Set.inter_subset_right) (hpos_inj_U.mono Set.inter_subset_right)
    have hS_disj : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
        i ≠ j → Disjoint (S_cap i) (S_cap j) := by
      intro i hi j hj hij
      rw [Set.disjoint_left]
      rintro _ ⟨u, ⟨hu_c, hu_U⟩, rfl⟩ ⟨v, ⟨hv_c, hv_U⟩, heq⟩
      have huv := hpos_inj_U hu_U hv_U heq.symm
      subst huv
      exact Set.disjoint_left.mp
        ((P R).pairwiseDisjoint_cap (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij)
        hu_c hv_c
    let f_cap : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun j ↦ Set.indicator (S_cap j) f
    have hf_cap_int : ∀ j, Integrable (f_cap j) Γ.surfaceMeasure :=
      fun j ↦ hf_int.indicator (hS_meas j)
    have hf_cap_l2 : ∀ j, MemLp (f_cap j) 2 Γ.surfaceMeasure :=
      fun j ↦ hf_l2.indicator (hS_meas j).nullMeasurableSet
    have hf_cap_supp : ∀ j < n, ∀ ξ, ξ ∉ Γ.pos '' (P R).capIcc j → f_cap j ξ = 0 := by
      intro j _ ξ hnot
      have hnotS : ξ ∉ S_cap j := by
        rintro ⟨t, ⟨htc, _⟩, rfl⟩
        exact hnot ⟨t, (P R).cap_subset_capIcc j htc, rfl⟩
      exact Set.indicator_of_notMem hnotS f
    have hext_sum : ∀ x, Γ.extensionOp f x = ∑ j ∈ Finset.range n, Γ.extensionOp (f_cap j) x := by
      intro x
      rw [Γ.extensionOp_def]
      have hae_sum : f =ᵐ[Γ.surfaceMeasure] fun ξ ↦ ∑ j ∈ Finset.range n, f_cap j ξ := by
        have hU_ae : ∀ᵐ t ∂Γ.arcLengthMeasure, t ∈ U := by
          rw [ConvexPlanarCurve.arcLengthMeasure_def,
            Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
          exact ae_restrict_mem measurableSet_Ioo
        let E_bad : Set (EuclideanSpace ℝ (Fin 2)) := (Γ.pos '' U)ᶜ
        have hbad_meas : MeasurableSet E_bad :=
          (measurableSet_Ioo.image_of_continuousOn_injOn hpos_cont_U hpos_inj_U).compl
        have hbad_zero : Γ.surfaceMeasure E_bad = 0 := by
          rw [ConvexPlanarCurve.surfaceMeasure_def,
            Measure.map_apply_of_aemeasurable Γ.aemeasurable_pos hbad_meas]
          refine measure_mono_null_ae ?_ (ae_iff.mp hU_ae)
          filter_upwards with t ht htU
          exact ht ⟨t, htU, rfl⟩
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun ξ hne ↦ ?_) hbad_zero
        by_contra h_in
        rw [Set.notMem_compl_iff] at h_in
        rcases h_in with ⟨t, htU, rfl⟩
        apply hne
        by_cases ht_ab : t ∈ Set.Icc a₀ b₀
        · have ht_u := ht_ab
          rw [← (P R).biUnion_cap, Set.mem_iUnion₂] at ht_u
          obtain ⟨j₀, hj₀, htj₀⟩ := ht_u
          have hmem₀ : Γ.pos t ∈ S_cap j₀ := ⟨t, ⟨htj₀, htU⟩, rfl⟩
          have hsum_eq : ∑ j ∈ Finset.range n, f_cap j (Γ.pos t) = f (Γ.pos t) := by
            rw [Finset.sum_eq_single j₀]
            · simp [f_cap, Set.indicator_of_mem hmem₀]
            · intro j hj hjne
              have hnotj : Γ.pos t ∉ S_cap j :=
                Set.disjoint_left.mp (hS_disj j₀ hj₀ j hj hjne.symm) hmem₀
              simp [f_cap, Set.indicator_of_notMem hnotj]
            · intro hnot; exact (hnot hj₀).elim
          exact hsum_eq.symm
        · have hnot_ab : Γ.pos t ∉ Γ.pos '' Set.Icc a₀ b₀ := by
            rwa [Γ.pos_mem_image_iff_of_mem_Ioo hab_Icc htU]
          have h0_f := hf_supp (Γ.pos t) hnot_ab
          have hsum0 : ∑ j ∈ Finset.range n, f_cap j (Γ.pos t) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              by_cases hm : Γ.pos t ∈ S_cap j
              · simp [f_cap, Set.indicator_of_mem hm, h0_f]
              · simp [f_cap, Set.indicator_of_notMem hm]
          rw [h0_f, hsum0]
      have hint_congr : (fun ξ ↦
          Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f ξ) =ᵐ[Γ.surfaceMeasure]
          fun ξ ↦ ∑ j ∈ Finset.range n,
            Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f_cap j ξ := by
        filter_upwards [hae_sum] with ξ hξ
        rw [hξ, Finset.mul_sum]
      rw [integral_congr_ae hint_congr,
        integral_finset_sum_ball _ fun j _ ↦ Γ.integrable_extensionOp_integrand (hf_cap_int j) x]
      exact Finset.sum_congr rfl fun j _ ↦ (Γ.extensionOp_def (f_cap j) x).symm
    let ψ_R := rescaledHatCutoff η₀ x₀ s
    let H : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun j x ↦ ψ_R x * Γ.extensionOp (f_cap j) x
    have hψ_ball := (hψ_spec x₀ hRpos).1
    have hψ_ub := (hψ_spec x₀ hRpos).2.1
    have hψ_sq := (hψ_spec x₀ hRpos).2.2
    have hH_props : ∀ j < n, Continuous (H j) ∧ Integrable (H j) volume ∧
        Integrable (𝓕 (H j)) volume ∧ MemLp (𝓕 (H j)) 2 volume ∧
        Function.support (𝓕 (H j)) ⊆ (Γ.pos '' (P R).capIcc j) + Metric.ball 0 (A₀ * R⁻¹) := by
      intro j hj
      obtain ⟨h1, h2, _, h4, h5, h6, h7⟩ :=
        fourier_rescaledHatCutoff_mul_extensionOp Γ hη₀_cd hη₀_cs
          (div_pos (lt_of_lt_of_le zero_lt_one hA₀_ge1) hδ₀_pos) (le_max_left _ _)
          hsupp₀ hη₀_bdd x₀ hs_pos (hf_cap_int j)
      have hrad : (A₀ / δ₀) * s = A₀ * R⁻¹ := by dsimp [s]; field_simp [hδ₀_pos.ne', hRpos.ne']
      rw [h6]
      exact ⟨h1, h2, h4, h5, hrad ▸ h7 _ (fun ξ _ hnot ↦ hf_cap_supp j hj ξ hnot)⟩
    have hbio_ineq := hbio_l4 hR
      (fun j hj ↦ (hH_props j hj).1) (fun j hj ↦ (hH_props j hj).2.1)
      (fun j hj ↦ (hH_props j hj).2.2.1) (fun j hj ↦ (hH_props j hj).2.2.2.1)
      (fun j hj ↦ (hH_props j hj).2.2.2.2)
    have hball_le_H : ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) ≤
        ENNReal.ofReal (c₀⁻¹ ^ 4) *
          ∫⁻ x, ENNReal.ofReal (‖∑ j ∈ Finset.range n, H j x‖ ^ 4) := by
      calc ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4)
          ≤ ∫⁻ x in Metric.ball x₀ R,
              ENNReal.ofReal (c₀⁻¹ ^ 4 * ‖∑ j ∈ Finset.range n, H j x‖ ^ 4) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
            refine ENNReal.ofReal_le_ofReal ?_
            have hsum_H : ∑ j ∈ Finset.range n, H j x = ψ_R x * Γ.extensionOp f x := by
              dsimp [H]; rw [← Finset.mul_sum, ← hext_sum x]
            rw [hsum_H, norm_mul, mul_pow, ← mul_assoc]
            have hc_le : 1 ≤ c₀⁻¹ * ‖ψ_R x‖ :=
              calc (1 : ℝ) = c₀⁻¹ * c₀ := (inv_mul_cancel₀ hc₀_pos.ne').symm
                _ ≤ c₀⁻¹ * ‖ψ_R x‖ :=
                  mul_le_mul_of_nonneg_left (hψ_ball x hx) (inv_nonneg.mpr hc₀_pos.le)
            have hc4 : 1 ≤ c₀⁻¹ ^ 4 * ‖ψ_R x‖ ^ 4 := by
              rw [← mul_pow]; exact one_le_pow₀ hc_le
            exact le_mul_of_one_le_left (pow_nonneg (norm_nonneg _) 4) hc4
        _ ≤ ∫⁻ x, ENNReal.ofReal (c₀⁻¹ ^ 4 * ‖∑ j ∈ Finset.range n, H j x‖ ^ 4) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (c₀⁻¹ ^ 4) *
              ∫⁻ x, ENNReal.ofReal (‖∑ j ∈ Finset.range n, H j x‖ ^ 4) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_congr fun x ↦ ENNReal.ofReal_mul (by positivity)
    set S_far := (Finset.range n ×ˢ Finset.range n).filter
      fun p ↦ adm.n_nb < Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))
    set S_nb := (Finset.range n ×ˢ Finset.range n).filter
      fun p ↦ ¬ adm.n_nb < Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))
    let m : ℕ → ℝ≥0∞ := fun j ↦
      ∫⁻ ξ, ENNReal.ofReal (‖Set.indicator (Γ.pos '' (P R).capIcc j) f ξ‖ ^ 2) ∂Γ.surfaceMeasure
    have hm_cap_eq : ∀ j < n, ∫⁻ ξ, ENNReal.ofReal (‖f_cap j ξ‖ ^ 2) ∂Γ.surfaceMeasure = m j := by
      intro j hj
      have hcap_sub : (P R).capIcc j ⊆ Set.Icc 0 Γ.length :=
        ((P R).capIcc_subset_Icc hj).trans hab_Icc
      rw [show m j = ∫⁻ t in (P R).capIcc j, ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2) from
        Γ.lintegral_indicator_cap_sq_eq ((P R).measurableSet_capIcc j) hcap_sub hf]
      have hae_Ioo : ∀ᵐ t ∂Γ.arcLengthMeasure, t ∈ U := by
        rw [ConvexPlanarCurve.arcLengthMeasure_def, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        exact ae_restrict_mem measurableSet_Ioo
      have hae_eq : (fun t ↦ ENNReal.ofReal (‖f_cap j (Γ.pos t)‖ ^ 2)) =ᵐ[Γ.arcLengthMeasure]
          ((P R).cap j).indicator (fun t ↦ ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2)) := by
        filter_upwards [hae_Ioo] with t htU
        by_cases htc : t ∈ (P R).cap j
        · have hm : Γ.pos t ∈ S_cap j := ⟨t, ⟨htc, htU⟩, rfl⟩
          simp [f_cap, Set.indicator_of_mem hm, Set.indicator_of_mem htc]
        · have hnm : Γ.pos t ∉ S_cap j := by
            rintro ⟨u, ⟨huc, huU⟩, hut⟩
            exact htc (hpos_inj_U huU htU hut ▸ huc)
          simp [f_cap, Set.indicator_of_notMem hnm, Set.indicator_of_notMem htc]
      have hm_ind : AEMeasurable
          (((P R).cap j).indicator (fun t ↦ ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2)))
          Γ.arcLengthMeasure :=
        ((hf_comp.norm.pow 2).aemeasurable.ennreal_ofReal).indicator
          ((P R).measurableSet_cap j)
      rw [Γ.lintegral_surfaceMeasure_eq (hm_ind.congr hae_eq.symm),
        ← ConvexPlanarCurve.arcLengthMeasure_def, lintegral_congr_ae hae_eq,
        lintegral_indicator ((P R).measurableSet_cap j),
        ConvexPlanarCurve.arcLengthMeasure_def,
        Measure.restrict_restrict ((P R).measurableSet_cap j),
        Set.inter_eq_left.mpr (((P R).cap_subset_capIcc j).trans hcap_sub),
        Measure.restrict_congr_set ((P R).cap_ae_eq_capIcc j)]
    have hnb_sum : ∑ p ∈ S_nb, ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2) ≤
        ENNReal.ofReal C_nb_term *
          ∑ i ∈ Finset.range n, m i ^ 2 / ENNReal.ofReal ((P R).rho Γ R i) := by
      have hpair_nb : ∀ p ∈ S_nb,
          ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2) ≤
            ENNReal.ofReal (C_L2 * (C_cap ^ 2 / c_cap) * adm.C_adj ^ adm.n_nb) *
              (m p.1 ^ 2 / ENNReal.ofReal ((P R).rho Γ R p.1) +
                m p.2 ^ 2 / ENNReal.ofReal ((P R).rho Γ R p.2)) := by
        intro p hp
        obtain ⟨hp_prod, hnb⟩ := Finset.mem_filter.mp hp
        rw [not_lt] at hnb
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp_prod
        replace hi := Finset.mem_range.mp hi
        replace hj := Finset.mem_range.mp hj
        have hcap_j_sub : (P R).capIcc p.2 ⊆ Set.Icc 0 Γ.length :=
          ((P R).capIcc_subset_Icc hj).trans hab_Icc
        set M2_j := ∫ ξ, ‖f_cap p.2 ξ‖ ^ 2 ∂Γ.surfaceMeasure
        have hM2_j_nn : 0 ≤ M2_j := integral_nonneg fun _ ↦ sq_nonneg _
        have hsup_j : ∀ x, ‖Γ.extensionOp (f_cap p.2) x‖ ^ 2 ≤ (P R).capLen p.2 * M2_j := by
          intro x
          have hf_j_p : IntegrableOn (fun t ↦ f_cap p.2 (Γ.pos t)) ((P R).capIcc p.2) volume := by
            have hg' : Integrable (f_cap p.2) (Measure.map Γ.pos Γ.arcLengthMeasure) := by
              have h := hf_cap_int p.2
              rwa [Γ.surfaceMeasure_def] at h
            have h1 := (integrable_map_measure hg'.aestronglyMeasurable Γ.aemeasurable_pos).mp hg'
            rw [ConvexPlanarCurve.arcLengthMeasure_def] at h1
            exact Integrable.mono_measure h1 (Measure.restrict_mono hcap_j_sub le_rfl)
          have hf_j_p2 : IntegrableOn (fun t ↦ ‖f_cap p.2 (Γ.pos t)‖ ^ 2)
              ((P R).capIcc p.2) volume := by
            have hg2 : Integrable (fun ξ ↦ ‖f_cap p.2 ξ‖ ^ 2)
                (Measure.map Γ.pos Γ.arcLengthMeasure) := by
              have h := (hf_cap_l2 p.2).integrable_norm_pow (by norm_num)
              rwa [Γ.surfaceMeasure_def] at h
            have h1 := (integrable_map_measure hg2.aestronglyMeasurable Γ.aemeasurable_pos).mp hg2
            rw [ConvexPlanarCurve.arcLengthMeasure_def] at h1
            exact Integrable.mono_measure h1 (Measure.restrict_mono hcap_j_sub le_rfl)
          have hext_p := Γ.extensionOp_eq_integral_of_support ((P R).measurableSet_capIcc p.2)
            hcap_j_sub (hf_cap_int p.2).aestronglyMeasurable (hf_cap_supp p.2 hj) x
          have h1 : ‖Γ.extensionOp (f_cap p.2) x‖ ≤
              ∫ t in (P R).capIcc p.2, (1 : ℝ) * ‖f_cap p.2 (Γ.pos t)‖ := by
            rw [hext_p]
            refine (norm_integral_le_integral_norm _).trans_eq ?_
            refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
          have hcs := sq_setIntegral_mul_le (I := (P R).capIcc p.2)
            (w := fun _ ↦ (1 : ℝ)) (h := fun t ↦ ‖f_cap p.2 (Γ.pos t)‖)
            (fun _ ↦ zero_le_one)
            (integrableOn_const (hs := by
              rw [OrderedCapPartition.capIcc_def]; exact measure_Icc_lt_top.ne))
            (hf_j_p.norm.const_mul 1)
            (hf_j_p2.const_mul 1)
          have hlen_eq : ∫ _t in (P R).capIcc p.2, (1 : ℝ) = (P R).capLen p.2 := by
            rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
              OrderedCapPartition.capIcc_def, Real.volume_Icc, ← OrderedCapPartition.capLen_def,
              ENNReal.toReal_ofReal ((P R).capLen_pos hj).le]
          have hM2_eq : ∫ t in (P R).capIcc p.2, (1 : ℝ) * ‖f_cap p.2 (Γ.pos t)‖ ^ 2 = M2_j := by
            simp_rw [one_mul]
            have hof := ofReal_integral_eq_lintegral_ofReal hf_j_p2
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            have hof2 := ofReal_integral_eq_lintegral_ofReal
              ((hf_cap_l2 p.2).integrable_norm_pow (by norm_num))
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            have heq_l : ∫⁻ t in (P R).capIcc p.2, ENNReal.ofReal (‖f_cap p.2 (Γ.pos t)‖ ^ 2) =
                ∫⁻ ξ, ENNReal.ofReal (‖f_cap p.2 ξ‖ ^ 2) ∂Γ.surfaceMeasure := by
              have h := Γ.lintegral_indicator_cap_sq_eq ((P R).measurableSet_capIcc p.2)
                hcap_j_sub (hf_cap_int p.2).aestronglyMeasurable
              have hind : Set.indicator (Γ.pos '' (P R).capIcc p.2) (f_cap p.2) = f_cap p.2 := by
                ext ξ
                by_cases hξ : ξ ∈ Γ.pos '' (P R).capIcc p.2
                · simp [Set.indicator_of_mem hξ]
                · simp [Set.indicator_of_notMem hξ, hf_cap_supp p.2 hj ξ hξ]
              rw [hind] at h; exact h.symm
            rw [heq_l, ← hof2] at hof
            exact ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
              hM2_j_nn |>.mp hof
          rw [hlen_eq, hM2_eq] at hcs
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
        have hlt_i := (P R).knot_strictMono p.1 hi
        have hang_i : Γ.angle ((P R).knot (p.1 + 1)) - Γ.angle ((P R).knot p.1) ≤ Real.pi / 2 := by
          have hmono := Γ.strictMonoOn_angle.monotoneOn
          have hk0_m : (P R).knot p.1 ∈ (P R).capIcc p.1 := by
            rw [OrderedCapPartition.capIcc_def]; exact ⟨le_rfl, hlt_i.le⟩
          have hk1_m : (P R).knot (p.1 + 1) ∈ (P R).capIcc p.1 := by
            rw [OrderedCapPartition.capIcc_def]; exact ⟨hlt_i.le, le_rfl⟩
          have hk0 := hmono (hsub_dom ⟨le_rfl, hab.le⟩)
            (hsub_dom ((P R).capIcc_subset_Icc hi hk0_m))
            ((P R).capIcc_subset_Icc hi hk0_m).1
          have hk1 := hmono
            (hsub_dom ((P R).capIcc_subset_Icc hi hk1_m))
            (hsub_dom ⟨hab.le, le_rfl⟩)
            ((P R).capIcc_subset_Icc hi hk1_m).2
          linarith [hang_ab, Real.pi_pos]
        have hl2_i := hL2
          (by rw [← OrderedCapPartition.capIcc_def]
              exact ((P R).capIcc_subset_Icc hi).trans hab_Icc)
          hang_i x₀ hRpos (hf_cap_int p.1) (hf_cap_l2 p.1)
          (by rw [← OrderedCapPartition.capIcc_def]; exact hf_cap_supp p.1 hi)
        have hpt_H : ∀ x, ‖H p.1 x * H p.2 x‖ ^ 2 ≤
            ((P R).capLen p.2 * M2_j) *
              (‖rescaledHatCutoff η₂ x₀ s x‖ ^ 2 * ‖Γ.extensionOp (f_cap p.1) x‖ ^ 2) := by
          intro x
          have h1 : ‖H p.1 x * H p.2 x‖ ^ 2 =
              ‖Γ.extensionOp (f_cap p.2) x‖ ^ 2 *
                (‖rescaledHatCutoff η₂ x₀ s x‖ ^ 2 * ‖Γ.extensionOp (f_cap p.1) x‖ ^ 2) := by
            dsimp [H]
            have h4 : ‖ψ_R x‖ ^ 4 = ‖rescaledHatCutoff η₂ x₀ s x‖ ^ 2 := by
              rw [← hψ_sq x, norm_pow]; ring
            calc ‖(ψ_R x * Γ.extensionOp (f_cap p.1) x) *
                    (ψ_R x * Γ.extensionOp (f_cap p.2) x)‖ ^ 2
                = ‖Γ.extensionOp (f_cap p.2) x‖ ^ 2 *
                    (‖ψ_R x‖ ^ 4 * ‖Γ.extensionOp (f_cap p.1) x‖ ^ 2) := by
                  simp only [norm_mul]; ring
              _ = ‖Γ.extensionOp (f_cap p.2) x‖ ^ 2 *
                    (‖rescaledHatCutoff η₂ x₀ s x‖ ^ 2 * ‖Γ.extensionOp (f_cap p.1) x‖ ^ 2) := by
                  rw [h4]
          rw [h1]
          exact mul_le_mul_of_nonneg_right (hsup_j x) (by positivity)
        have hM2_enn : ENNReal.ofReal M2_j = m p.2 := by
          rw [ofReal_integral_eq_lintegral_ofReal
            ((hf_cap_l2 p.2).integrable_norm_pow (by norm_num))
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hm_cap_eq p.2 hj]
        set rmax := max ((P R).rho Γ R p.1) ((P R).rho Γ R p.2)
        have hρ1_pos : 0 < (P R).rho Γ R p.1 := by
          rw [OrderedCapPartition.rho_def]
          exact Γ.terminalCutoff_pos hRpos (Γ.pos_mem_carrier_of_paramDomain
            (hsub_dom ((P R).capIcc_subset_Icc hi
              (by rw [OrderedCapPartition.capIcc_def]; exact (P R).rep_mem p.1 hi))))
        have hρ2_pos : 0 < (P R).rho Γ R p.2 := by
          rw [OrderedCapPartition.rho_def]
          exact Γ.terminalCutoff_pos hRpos (Γ.pos_mem_carrier_of_paramDomain
            (hsub_dom ((P R).capIcc_subset_Icc hj
              (by rw [OrderedCapPartition.capIcc_def]; exact (P R).rep_mem p.2 hj))))
        have hrmax_pos : 0 < rmax := lt_of_lt_of_le hρ1_pos (le_max_left _ _)
        have hRL_le : R * (P R).capLen p.2 ≤
            ((C_cap ^ 2 / c_cap) * adm.C_adj ^ adm.n_nb) / rmax := by
          have hb2 := hcap_bounds hR p.2 hj
          have hb1 := hcap_bounds hR p.1 hi
          rw [le_div_iff₀ hrmax_pos]
          have h1 : R * (P R).capLen p.2 * (P R).rho Γ R p.2 ≤ C_cap := by
            have hm := mul_le_mul_of_nonneg_right hb2.2.1.2 hρ2_pos.le
            rwa [mul_assoc C_cap, inv_mul_cancel₀ hρ2_pos.ne', mul_one] at hm
          rcases max_cases ((P R).rho Γ R p.1) ((P R).rho Γ R p.2) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
          · rw [show rmax = max ((P R).rho Γ R p.1) ((P R).rho Γ R p.2) from rfl, hm_eq]
            have hCad_pos : 0 < adm.C_adj := lt_of_lt_of_le zero_lt_one adm.one_le_adj
            have hLen_pos : 0 < (P R).capLen p.2 := (P R).capLen_pos hj
            have hcomp := (adm.comparable_of_natAbs_le hR hj hi (M := adm.n_nb) (by omega)).2
            have hρ1_le : (P R).rho Γ R p.1 ≤
                ((C_cap / c_cap) * adm.C_adj ^ adm.n_nb) * (P R).rho Γ R p.2 := by
              have ha1 := hb1.1.1
              have ha2 := hb2.1.2
              have hstep : c_cap * (P R).rho Γ R p.1 ≤
                  adm.C_adj ^ adm.n_nb * (C_cap * (P R).rho Γ R p.2) :=
                ha1.trans (hcomp.trans (mul_le_mul_of_nonneg_left ha2 (by positivity)))
              exact ((le_div_iff₀' hc_cap_pos).mpr hstep).trans_eq (by ring)
            calc R * (P R).capLen p.2 * (P R).rho Γ R p.1
                ≤ R * (P R).capLen p.2 *
                    (((C_cap / c_cap) * adm.C_adj ^ adm.n_nb) * (P R).rho Γ R p.2) :=
                  mul_le_mul_of_nonneg_left hρ1_le (by positivity)
              _ = ((C_cap / c_cap) * adm.C_adj ^ adm.n_nb) *
                    (R * (P R).capLen p.2 * (P R).rho Γ R p.2) := by ring
              _ ≤ ((C_cap / c_cap) * adm.C_adj ^ adm.n_nb) * C_cap :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = (C_cap ^ 2 / c_cap) * adm.C_adj ^ adm.n_nb := by ring
          · rw [show rmax = max ((P R).rho Γ R p.1) ((P R).rho Γ R p.2) from rfl, hm_eq]
            have hc1 : 1 ≤ (C_cap / c_cap) * adm.C_adj ^ adm.n_nb := by
              have hcc : 1 ≤ C_cap / c_cap :=
                (one_le_div hc_cap_pos).mpr ((le_of_mul_le_mul_right
                  (hb2.1.1.trans hb2.1.2) hρ2_pos))
              exact one_le_mul_of_one_le_of_one_le hcc (one_le_pow₀ adm.one_le_adj)
            calc R * (P R).capLen p.2 * (P R).rho Γ R p.2 ≤ C_cap := h1
              _ = C_cap * 1 := (mul_one _).symm
              _ ≤ C_cap * ((C_cap / c_cap) * adm.C_adj ^ adm.n_nb) :=
                  mul_le_mul_of_nonneg_left hc1 hC_cap_pos.le
              _ = (C_cap ^ 2 / c_cap) * adm.C_adj ^ adm.n_nb := by ring
        calc ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2)
            ≤ ∫⁻ x, ENNReal.ofReal (((P R).capLen p.2 * M2_j) *
                (‖rescaledHatCutoff η₂ x₀ s x‖ ^ 2 * ‖Γ.extensionOp (f_cap p.1) x‖ ^ 2)) :=
              lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpt_H x)
          _ = ENNReal.ofReal ((P R).capLen p.2 * M2_j) *
                ∫⁻ x, ENNReal.ofReal
                  (‖rescaledHatCutoff η₂ x₀ s x‖ ^ 2 * ‖Γ.extensionOp (f_cap p.1) x‖ ^ 2) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun _ ↦
                ENNReal.ofReal_mul (mul_nonneg ((P R).capLen_pos hj).le hM2_j_nn)
          _ ≤ ENNReal.ofReal ((P R).capLen p.2 * M2_j) *
                (ENNReal.ofReal (C_L2 * R) * m p.1) := by
              rw [← hm_cap_eq p.1 hi]
              exact mul_le_mul_of_nonneg_left hl2_i zero_le
          _ = ENNReal.ofReal (C_L2 * (R * (P R).capLen p.2)) * (m p.1 * m p.2) := by
              rw [ENNReal.ofReal_mul ((P R).capLen_pos hj).le, hM2_enn,
                show ENNReal.ofReal (C_L2 * (R * (P R).capLen p.2)) =
                  ENNReal.ofReal ((P R).capLen p.2) * ENNReal.ofReal (C_L2 * R) by
                  rw [← ENNReal.ofReal_mul ((P R).capLen_pos hj).le]; congr 1; ring]
              ring
          _ ≤ ENNReal.ofReal (C_L2 * (((C_cap ^ 2 / c_cap) * adm.C_adj ^ adm.n_nb) / rmax)) *
                (m p.1 * m p.2) :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left hRL_le hC_L2_pos.le)) zero_le
          _ = ENNReal.ofReal (C_L2 * (C_cap ^ 2 / c_cap) * adm.C_adj ^ adm.n_nb) *
                ((m p.1 * m p.2) / ENNReal.ofReal rmax) := by
              rw [show C_L2 * (((C_cap ^ 2 / c_cap) * adm.C_adj ^ adm.n_nb) / rmax) =
                (C_L2 * (C_cap ^ 2 / c_cap) * adm.C_adj ^ adm.n_nb) * rmax⁻¹ by ring,
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hrmax_pos,
                mul_assoc, mul_comm (ENNReal.ofReal rmax)⁻¹, ← div_eq_mul_inv]
          _ ≤ ENNReal.ofReal (C_L2 * (C_cap ^ 2 / c_cap) * adm.C_adj ^ adm.n_nb) *
                (m p.1 ^ 2 / ENNReal.ofReal ((P R).rho Γ R p.1) +
                  m p.2 ^ 2 / ENNReal.ofReal ((P R).rho Γ R p.2)) := by
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              have h1 : m p.1 * m p.2 ≤ m p.1 ^ 2 + m p.2 ^ 2 := by
                rcases le_total (m p.1) (m p.2) with hle | hle
                · calc m p.1 * m p.2 ≤ m p.2 * m p.2 := mul_le_mul_of_nonneg_right hle zero_le
                    _ = m p.2 ^ 2 := (sq _).symm
                    _ ≤ m p.1 ^ 2 + m p.2 ^ 2 := le_add_self
                · calc m p.1 * m p.2 ≤ m p.1 * m p.1 := mul_le_mul_of_nonneg_left hle zero_le
                    _ = m p.1 ^ 2 := (sq _).symm
                    _ ≤ m p.1 ^ 2 + m p.2 ^ 2 := le_self_add
              calc (m p.1 * m p.2) / ENNReal.ofReal rmax
                  ≤ (m p.1 ^ 2 + m p.2 ^ 2) / ENNReal.ofReal rmax :=
                    ENNReal.div_le_div_right h1 _
                _ = m p.1 ^ 2 / ENNReal.ofReal rmax + m p.2 ^ 2 / ENNReal.ofReal rmax := by
                    rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
                _ ≤ m p.1 ^ 2 / ENNReal.ofReal ((P R).rho Γ R p.1) +
                      m p.2 ^ 2 / ENNReal.ofReal ((P R).rho Γ R p.2) :=
                    add_le_add
                      (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
                      (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
      let term : ℕ → ℝ≥0∞ := fun i ↦ m i ^ 2 / ENNReal.ofReal ((P R).rho Γ R i)
      have hsum_fst : ∑ p ∈ S_nb, term p.1 ≤
          ((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) * ∑ i ∈ Finset.range n, term i := by
        have hsub : S_nb ⊆ (Finset.range n).biUnion
            (fun i ↦ ((Finset.range n).filter
              (fun j : ℕ ↦ ¬ adm.n_nb < Int.natAbs ((i : ℤ) - (j : ℤ)))).map
              ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
          intro p hp
          obtain ⟨hp_prod, hnb⟩ := Finset.mem_filter.mp hp
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp_prod
          rw [Finset.mem_biUnion]
          exact ⟨p.1, hi, Finset.mem_map.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hj, hnb⟩, rfl⟩⟩
        calc ∑ p ∈ S_nb, term p.1
            ≤ ∑ p ∈ (Finset.range n).biUnion
                (fun i ↦ ((Finset.range n).filter
                  (fun j : ℕ ↦ ¬ adm.n_nb < Int.natAbs ((i : ℤ) - (j : ℤ)))).map
                  ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩), term p.1 :=
              Finset.sum_le_sum_of_subset hsub
          _ = ∑ i ∈ Finset.range n,
                ∑ j ∈ (Finset.range n).filter
                  (fun j : ℕ ↦ ¬ adm.n_nb < Int.natAbs ((i : ℤ) - (j : ℤ))), term i := by
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_map]; rfl
              · intro i _ i' _ hii'
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro p hp1 hp2
                rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
                rcases Finset.mem_map.mp hp2 with ⟨_, _, heq⟩
                exact hii' (Prod.mk.inj heq).1.symm
          _ ≤ ∑ i ∈ Finset.range n, ((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) * term i := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : ((Finset.range n).filter
                  (fun j : ℕ ↦ ¬ adm.n_nb < Int.natAbs ((i : ℤ) - (j : ℤ)))).card ≤
                  2 * adm.n_nb + 1 := by
                refine (Finset.card_le_card fun j hj ↦ ?_).trans (adm.card_neighbors_le R i)
                obtain ⟨hj_r, hle⟩ := Finset.mem_filter.mp hj
                exact Finset.mem_filter.mpr ⟨hj_r, not_lt.mp hle⟩
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le
          _ = ((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) * ∑ i ∈ Finset.range n, term i := by
              rw [← Finset.mul_sum]
      have hsum_snd : ∑ p ∈ S_nb, term p.2 ≤
          ((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) * ∑ i ∈ Finset.range n, term i := by
        let swapEmb : ℕ × ℕ ↪ ℕ × ℕ := ⟨Prod.swap, Prod.swap_injective⟩
        have hswap_eq : S_nb.map swapEmb = S_nb := by
          ext p
          simp only [Finset.mem_map, swapEmb, Function.Embedding.coeFn_mk, S_nb, Finset.mem_filter,
            Finset.mem_product]
          constructor
          · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hnb⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨⟨hb, ha⟩, by omega⟩
          · rintro ⟨⟨ha, hb⟩, hnb⟩
            exact ⟨(p.2, p.1), ⟨⟨hb, ha⟩, by omega⟩, rfl⟩
        have heq_s : ∑ p ∈ S_nb, term p.2 = ∑ p ∈ S_nb, term p.1 := by
          conv_rhs => rw [← hswap_eq, Finset.sum_map]
          rfl
        rw [heq_s]; exact hsum_fst
      calc ∑ p ∈ S_nb, ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2)
          ≤ ∑ p ∈ S_nb, ENNReal.ofReal (C_L2 * (C_cap ^ 2 / c_cap) * adm.C_adj ^ adm.n_nb) *
              (term p.1 + term p.2) := Finset.sum_le_sum hpair_nb
        _ = ENNReal.ofReal (C_L2 * (C_cap ^ 2 / c_cap) * adm.C_adj ^ adm.n_nb) *
              ((∑ p ∈ S_nb, term p.1) + ∑ p ∈ S_nb, term p.2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ ENNReal.ofReal (C_L2 * (C_cap ^ 2 / c_cap) * adm.C_adj ^ adm.n_nb) *
              (((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) * ∑ i ∈ Finset.range n, term i +
                ((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) * ∑ i ∈ Finset.range n, term i) :=
            mul_le_mul_of_nonneg_left (add_le_add hsum_fst hsum_snd) zero_le
        _ = ENNReal.ofReal C_nb_term * ∑ i ∈ Finset.range n, term i := by
            have hnat : ((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) =
                ENNReal.ofReal ((2 * adm.n_nb + 1 : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
            rw [← two_mul, hnat, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), hC_nb_term_def]
            congr 2; ring
    have hfar_sum : ∑ p ∈ S_far, ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2) ≤
        ENNReal.ofReal C_far_term *
          ∑ p ∈ S_far, ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2,
            ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 /
              ‖Γ.normal u - Γ.normal v‖) := by
      have hord_bil : ∀ {a b : ℕ}, a < n → b < n → a + 1 < b →
          ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp (f_cap a) x * Γ.extensionOp (f_cap b) x‖ ^ 2) ≤
            ENNReal.ofReal (Real.pi / 2) *
              ∫⁻ u in (P R).capIcc a, ∫⁻ v in (P R).capIcc b,
                ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 /
                  ‖Γ.normal u - Γ.normal v‖) := by
        intro a b ha hb hab2
        have hab_idx : a < b := by omega
        have hS_inj := Γ.sumMap_injOn_of_strictMono_angle hsub_dom (by linarith [Real.pi_pos])
          ((P R).capIcc_subset_Icc ha) ((P R).capIcc_subset_Icc hb)
          (fun u hu v hv ↦ (P R).ordered_of_lt hab_idx hb hu hv)
        have hbil := bilinear_identity Γ ((P R).measurableSet_capIcc a)
          ((P R).measurableSet_capIcc b)
          (((P R).capIcc_subset_Icc ha).trans hab_Icc)
          (((P R).capIcc_subset_Icc hb).trans hab_Icc)
          hS_inj (hf_cap_int a) (hf_cap_int b) (hf_cap_supp a ha) (hf_cap_supp b hb)
        rw [hbil, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem ((P R).measurableSet_capIcc a)] with u hu
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem ((P R).measurableSet_capIcc b)] with v hv
        have hlt_uv : u < v := by
          have hu_k := hu; have hv_k := hv
          rw [OrderedCapPartition.capIcc_def] at hu_k hv_k
          exact lt_of_le_of_lt hu_k.2
            (lt_of_lt_of_le ((P R).knot_strictMono_on hab2 hb.le) hv_k.1)
        have hu_dom := hsub_dom ((P R).capIcc_subset_Icc ha hu)
        have hv_dom := hsub_dom ((P R).capIcc_subset_Icc hb hv)
        have hang_pos : 0 < Γ.angle v - Γ.angle u :=
          sub_pos.mpr (Γ.strictMonoOn_angle hu_dom hv_dom hlt_uv)
        have hang_le : Γ.angle v - Γ.angle u ≤ Real.pi / 2 := by
          have h1 := Γ.strictMonoOn_angle.monotoneOn (hsub_dom ⟨le_rfl, hab.le⟩) hu_dom
            ((P R).capIcc_subset_Icc ha hu).1
          have h2 := Γ.strictMonoOn_angle.monotoneOn hv_dom (hsub_dom ⟨hab.le, le_rfl⟩)
            ((P R).capIcc_subset_Icc hb hv).2
          linarith [hang_ab, Real.pi_pos]
        have hdet_ge : (2 / Real.pi) * ‖Γ.normal u - Γ.normal v‖ ≤
            |det2 (Γ.normal u) (Γ.normal v)| := by
          rw [Γ.normal_def, Γ.normal_def, det2_normalVec]
          have hsin_ge : (2 / Real.pi) * (Γ.angle v - Γ.angle u) ≤
              Real.sin (Γ.angle v - Γ.angle u) :=
            Real.mul_le_sin hang_pos.le hang_le
          have hbd := norm_normalVec_sub_bounds (θ₁ := Γ.angle u) (θ₂ := Γ.angle v)
            (by rw [abs_sub_comm, abs_of_pos hang_pos]; linarith [Real.pi_pos])
          rw [abs_sub_comm, abs_of_pos hang_pos] at hbd
          rw [abs_of_pos (lt_of_lt_of_le (by positivity) hsin_ge)]
          exact (mul_le_mul_of_nonneg_left hbd.2 (by positivity)).trans hsin_ge
        have hnorm_pos : 0 < ‖Γ.normal u - Γ.normal v‖ := by
          rw [Γ.normal_def, Γ.normal_def]
          have hbd := norm_normalVec_sub_bounds (θ₁ := Γ.angle u) (θ₂ := Γ.angle v)
            (by rw [abs_sub_comm, abs_of_pos hang_pos]; linarith [Real.pi_pos])
          rw [abs_sub_comm, abs_of_pos hang_pos] at hbd
          exact lt_of_lt_of_le (by positivity) hbd.1
        have hdet_pos : 0 < |det2 (Γ.normal u) (Γ.normal v)| :=
          lt_of_lt_of_le (by positivity) hdet_ge
        rw [← ENNReal.ofReal_div_of_pos hdet_pos, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfa_le : ‖f_cap a (Γ.pos u)‖ ^ 2 ≤ ‖f (Γ.pos u)‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) 2
        have hfb_le : ‖f_cap b (Γ.pos v)‖ ^ 2 ≤ ‖f (Γ.pos v)‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) 2
        calc ‖f_cap a (Γ.pos u)‖ ^ 2 * ‖f_cap b (Γ.pos v)‖ ^ 2 /
                |det2 (Γ.normal u) (Γ.normal v)|
            ≤ ‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 /
                ((2 / Real.pi) * ‖Γ.normal u - Γ.normal v‖) :=
              (div_le_div_of_nonneg_right (mul_le_mul hfa_le hfb_le (sq_nonneg _) (sq_nonneg _))
                hdet_pos.le).trans
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hdet_ge)
          _ = Real.pi / 2 * (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 /
                ‖Γ.normal u - Γ.normal v‖) := by
              field_simp [hnorm_pos.ne']
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp_prod, hfar⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp_prod
      replace hi := Finset.mem_range.mp hi
      replace hj := Finset.mem_range.mp hj
      have hH_le : ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2) ≤
          ENNReal.ofReal (M_ψ ^ 4) *
            ∫⁻ x, ENNReal.ofReal
              (‖Γ.extensionOp (f_cap p.1) x * Γ.extensionOp (f_cap p.2) x‖ ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [H]
        have h1 : ‖(ψ_R x * Γ.extensionOp (f_cap p.1) x) *
            (ψ_R x * Γ.extensionOp (f_cap p.2) x)‖ ^ 2 =
            ‖ψ_R x‖ ^ 4 * ‖Γ.extensionOp (f_cap p.1) x * Γ.extensionOp (f_cap p.2) x‖ ^ 2 := by
          simp only [norm_mul]; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hψ_ub x) 4)
          (sq_nonneg _)
      have hadm3 := adm.three_le_nb
      rcases lt_or_gt_of_ne (show p.1 ≠ p.2 by omega) with hlt | hgt
      · calc ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2)
            ≤ ENNReal.ofReal (M_ψ ^ 4) *
                (ENNReal.ofReal (Real.pi / 2) *
                  ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2,
                    ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 /
                      ‖Γ.normal u - Γ.normal v‖)) :=
              hH_le.trans (mul_le_mul_of_nonneg_left (hord_bil hi hj (by omega)) zero_le)
          _ = ENNReal.ofReal C_far_term *
                ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2,
                  ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 /
                    ‖Γ.normal u - Γ.normal v‖) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← hC_far_term_def]
      · have hcomm_ext : (∫⁻ x, ENNReal.ofReal
              (‖Γ.extensionOp (f_cap p.1) x * Γ.extensionOp (f_cap p.2) x‖ ^ 2)) =
            ∫⁻ x, ENNReal.ofReal
              (‖Γ.extensionOp (f_cap p.2) x * Γ.extensionOp (f_cap p.1) x‖ ^ 2) :=
          lintegral_congr fun x ↦ by rw [mul_comm]
        have hswap_int := lintegral_capIcc_norm_div_swap Γ
          ((P R).measurableSet_capIcc p.2) ((P R).measurableSet_capIcc p.1)
          (((P R).capIcc_subset_Icc hj).trans hab_Icc)
          (((P R).capIcc_subset_Icc hi).trans hab_Icc) hf
        calc ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2)
            ≤ ENNReal.ofReal (M_ψ ^ 4) *
                (ENNReal.ofReal (Real.pi / 2) *
                  ∫⁻ u in (P R).capIcc p.2, ∫⁻ v in (P R).capIcc p.1,
                    ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 /
                      ‖Γ.normal u - Γ.normal v‖)) := by
              rw [hcomm_ext] at hH_le
              exact hH_le.trans (mul_le_mul_of_nonneg_left (hord_bil hj hi (by omega)) zero_le)
          _ = ENNReal.ofReal C_far_term *
                ∫⁻ v in (P R).capIcc p.1, ∫⁻ u in (P R).capIcc p.2,
                  ENNReal.ofReal (‖f (Γ.pos v)‖ ^ 2 * ‖f (Γ.pos u)‖ ^ 2 /
                    ‖Γ.normal v - Γ.normal u‖) := by
              rw [hswap_int, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← hC_far_term_def]
    set diagSum : ℝ≥0∞ := ∑ i ∈ Finset.range n, m i ^ 2 / ENNReal.ofReal ((P R).rho Γ R i)
    set offSum : ℝ≥0∞ := ∑ p ∈ S_far, ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2,
      ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 / ‖Γ.normal u - Γ.normal v‖)
    have hsum_split : (∑ p ∈ Finset.range n ×ˢ Finset.range n,
        ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2)) =
        (∑ p ∈ S_nb, ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2)) +
          ∑ p ∈ S_far, ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n ×ˢ Finset.range n)
        (fun p ↦ adm.n_nb < Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))), add_comm]
    have htot_H : (∑ p ∈ Finset.range n ×ˢ Finset.range n,
        ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2)) ≤
        ENNReal.ofReal (max C_nb_term C_far_term) * (diagSum + offSum) := by
      rw [hsum_split, mul_add]
      refine add_le_add ?_ ?_
      · exact hnb_sum.trans (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)
      · exact hfar_sum.trans (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le)
    have hX_le : diagSum + offSum ≤ ENNReal.ofReal c_es⁻¹ * Γ.generalEnergy R f := by
      calc diagSum + offSum
          = 1 * (diagSum + offSum) := (one_mul _).symm
        _ = ENNReal.ofReal (c_es⁻¹ * c_es) * (diagSum + offSum) := by
            rw [inv_mul_cancel₀ hc_es_pos.ne', ENNReal.ofReal_one]
        _ = ENNReal.ofReal c_es⁻¹ * (ENNReal.ofReal c_es * (diagSum + offSum)) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc_es_pos.le), mul_assoc]
        _ ≤ ENNReal.ofReal c_es⁻¹ * Γ.generalEnergy R f :=
            mul_le_mul_of_nonneg_left (hes hR hf hf_supp).1 zero_le
    calc ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4)
        ≤ ENNReal.ofReal (c₀⁻¹ ^ 4) *
            (ENNReal.ofReal C_bio *
              (ENNReal.ofReal (max C_nb_term C_far_term) * (diagSum + offSum))) :=
          hball_le_H.trans (mul_le_mul_of_nonneg_left
            (hbio_ineq.trans (mul_le_mul_of_nonneg_left htot_H zero_le)) zero_le)
      _ ≤ ENNReal.ofReal (c₀⁻¹ ^ 4) *
            (ENNReal.ofReal C_bio *
              (ENNReal.ofReal (max C_nb_term C_far_term) *
                (ENNReal.ofReal c_es⁻¹ * Γ.generalEnergy R f))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hX_le zero_le) zero_le) zero_le
      _ = ENNReal.ofReal C_ch * Γ.generalEnergy R f := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← hC_ch_def]

end RotatedGraphChart

/-- Theorem `thm:direct-general-ball`: for any compact convex $C^2$ planar curve $\Gamma$ with
locally doubling turning measure, there exists $C > 0$ depending only on $\Gamma$ and its doubling
constant such that for every $R \ge 1$, every center $x_0 \in \mathbb{R}^2$, and every
$\sigma$-a.e. strongly measurable density $f : \mathbb{R}^2 \to \mathbb{C}$,
$\int_{B(x_0, R)} |E_\Gamma f(x)|^4 \, dx \le C \, \mathcal{E}_{R, \Gamma}(f)$. -/
theorem direct_general_ball (Γ : ConvexPlanarCurve) {D : ℝ} (hD : Γ.IsLocallyDoubling D) :
    ∃ C > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
      {f : EuclideanSpace ℝ (Fin 2) → ℂ},
      AEStronglyMeasurable f Γ.surfaceMeasure →
      ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) ≤
        ENNReal.ofReal C * Γ.generalEnergy R f := by
  obtain ⟨N, a, b, ch, hN_pos, hab_i, _, hdisj_i, hcov_i, hchart_i, _⟩ :=
    Γ.exists_finite_chart_cover
  have hex_i : ∀ i : Fin N, ∃ C_ch > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
      {g : EuclideanSpace ℝ (Fin 2) → ℂ},
      AEStronglyMeasurable g Γ.surfaceMeasure →
      (∀ ξ, ξ ∉ Γ.pos '' Set.Icc (a i) (b i) → g ξ = 0) →
      ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp g x‖ ^ 4) ≤
        ENNReal.ofReal C_ch * Γ.generalEnergy R g := fun i ↦
    (ch i).direct_general_ball_chart hD (hab_i i).2.1 (hchart_i i)
      (Set.Icc_subset_Icc (hab_i i).1 (hab_i i).2.2)
  choose C_i hCi_pos hCi_bd using hex_i
  set C_sum := ∑ i : Fin N, C_i i
  have hC_sum_pos : 0 < C_sum := by
    let i₀ : Fin N := ⟨0, hN_pos⟩
    exact lt_of_lt_of_le (hCi_pos i₀)
      (Finset.single_le_sum (fun i _ ↦ (hCi_pos i).le) (Finset.mem_univ i₀))
  set C := (N : ℝ) ^ 3 * C_sum
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {R} hR x₀ {f} hf ↦ ?_⟩
  rcases eq_or_lt_of_le (le_top : Γ.generalEnergy R f ≤ ⊤) with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  · have hRpos : 0 < R := by linarith
    obtain ⟨_, hf_int⟩ := Γ.memLp_and_integrable_of_generalEnergy_lt_top hRpos hf hfin
    let U : Set ℝ := Set.Ioo 0 Γ.length
    have hU_fund : U ⊆ Γ.fundDomain := fun t ht ↦ by
      rw [ConvexPlanarCurve.fundDomain_def]; split_ifs
      · exact ⟨ht.1.le, ht.2⟩
      · exact ⟨ht.1.le, ht.2.le⟩
    have hpos_inj_U : Set.InjOn Γ.pos U := Γ.injOn_pos_fundDomain.mono hU_fund
    have hpos_cont_U : ContinuousOn Γ.pos U :=
      Γ.continuousOn_pos.mono (Set.Ioo_subset_Icc_self.trans Γ.Icc_subset_paramDomain)
    let V : Fin N → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ Γ.pos '' (Set.Ico (a i) (b i) ∩ U)
    have hV_meas : ∀ i, MeasurableSet (V i) := fun i ↦
      (measurableSet_Ico.inter measurableSet_Ioo).image_of_continuousOn_injOn
        (hpos_cont_U.mono Set.inter_subset_right) (hpos_inj_U.mono Set.inter_subset_right)
    have hV_disj : ∀ i j : Fin N, i ≠ j → Disjoint (V i) (V j) := by
      intro i j hij
      rw [Set.disjoint_left]
      rintro _ ⟨u, ⟨hu_c, hu_U⟩, rfl⟩ ⟨v, ⟨hv_c, hv_U⟩, heq⟩
      have huv := hpos_inj_U hu_U hv_U heq.symm
      subst huv
      exact Set.disjoint_left.mp (hdisj_i i j hij) hu_c hv_c
    let g : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ := fun i ↦ Set.indicator (V i) f
    have hg_aesm : ∀ i, AEStronglyMeasurable (g i) Γ.surfaceMeasure :=
      fun i ↦ hf.indicator (hV_meas i)
    have hg_int : ∀ i, Integrable (g i) Γ.surfaceMeasure :=
      fun i ↦ hf_int.indicator (hV_meas i)
    have hg_supp : ∀ i, ∀ ξ, ξ ∉ Γ.pos '' Set.Icc (a i) (b i) → g i ξ = 0 := by
      intro i ξ hnot
      have hnotV : ξ ∉ V i := by
        rintro ⟨t, ⟨htc, _⟩, rfl⟩
        exact hnot ⟨t, Set.Ico_subset_Icc_self htc, rfl⟩
      exact Set.indicator_of_notMem hnotV f
    have hg_energy_le : ∀ i, Γ.generalEnergy R (g i) ≤ Γ.generalEnergy R f := by
      intro i
      rw [Γ.generalEnergy_eq_param_lintegral (hg_aesm i), Γ.generalEnergy_eq_param_lintegral hf]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ ?_)
      · exact mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) 2)
          (sq_nonneg _) (sq_nonneg _)
      · have hct_pos := Γ.terminalCutoff_pos hRpos
          (by rw [ConvexPlanarCurve.carrier_def]; exact ⟨t, ht, rfl⟩)
        have hm_ge := le_max_left (Γ.terminalCutoff R (Γ.pos t)) (Γ.terminalCutoff R (Γ.pos s))
        linarith [norm_nonneg (Γ.normal t - Γ.normal s), hm_ge, hct_pos]
    have hext_sum : ∀ x, Γ.extensionOp f x = ∑ i : Fin N, Γ.extensionOp (g i) x := by
      intro x
      rw [Γ.extensionOp_def]
      have hae_sum : f =ᵐ[Γ.surfaceMeasure] fun ξ ↦ ∑ i : Fin N, g i ξ := by
        have hU_ae : ∀ᵐ t ∂Γ.arcLengthMeasure, t ∈ U := by
          rw [ConvexPlanarCurve.arcLengthMeasure_def,
            Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
          exact ae_restrict_mem measurableSet_Ioo
        let E_bad : Set (EuclideanSpace ℝ (Fin 2)) := (Γ.pos '' U)ᶜ
        have hbad_meas : MeasurableSet E_bad :=
          (measurableSet_Ioo.image_of_continuousOn_injOn hpos_cont_U hpos_inj_U).compl
        have hbad_zero : Γ.surfaceMeasure E_bad = 0 := by
          rw [ConvexPlanarCurve.surfaceMeasure_def,
            Measure.map_apply_of_aemeasurable Γ.aemeasurable_pos hbad_meas]
          refine measure_mono_null_ae ?_ (ae_iff.mp hU_ae)
          filter_upwards with t ht htU
          exact ht ⟨t, htU, rfl⟩
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun ξ hne ↦ ?_) hbad_zero
        by_contra h_in
        rw [Set.notMem_compl_iff] at h_in
        rcases h_in with ⟨t, htU, rfl⟩
        apply hne
        have ht_cov : t ∈ ⋃ i : Fin N, Set.Ico (a i) (b i) := by
          rw [← hcov_i]; exact ⟨htU.1.le, htU.2⟩
        obtain ⟨i₀, hti₀⟩ := Set.mem_iUnion.mp ht_cov
        have hmem₀ : Γ.pos t ∈ V i₀ := ⟨t, ⟨hti₀, htU⟩, rfl⟩
        have hsum_eq : ∑ i : Fin N, g i (Γ.pos t) = f (Γ.pos t) := by
          rw [Finset.sum_eq_single i₀]
          · simp [g, Set.indicator_of_mem hmem₀]
          · intro i _ hine
            have hnoti : Γ.pos t ∉ V i :=
              Set.disjoint_left.mp (hV_disj i₀ i hine.symm) hmem₀
            simp [g, Set.indicator_of_notMem hnoti]
          · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
        exact hsum_eq.symm
      have hint_congr : (fun ξ ↦
          Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f ξ) =ᵐ[Γ.surfaceMeasure]
          fun ξ ↦ ∑ i : Fin N,
            Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * g i ξ := by
        filter_upwards [hae_sum] with ξ hξ
        rw [hξ, Finset.mul_sum]
      rw [integral_congr_ae hint_congr,
        integral_finset_sum_ball _ fun i _ ↦ Γ.integrable_extensionOp_integrand (hg_int i) x]
      exact Finset.sum_congr rfl fun i _ ↦ (Γ.extensionOp_def (g i) x).symm
    calc ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4)
        ≤ ∫⁻ x in Metric.ball x₀ R,
            ENNReal.ofReal ((N : ℝ) ^ 3 * ∑ i : Fin N, ‖Γ.extensionOp (g i) x‖ ^ 4) := by
          refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
          rw [hext_sum x]
          exact norm_sum_fin_pow_four_le (fun i ↦ Γ.extensionOp (g i) x)
      _ = ENNReal.ofReal ((N : ℝ) ^ 3) *
            ∑ i : Fin N, ∫⁻ x in Metric.ball x₀ R,
              ENNReal.ofReal (‖Γ.extensionOp (g i) x‖ ^ 4) := by
          have hcongr : (fun x ↦ ENNReal.ofReal
              ((N : ℝ) ^ 3 * ∑ i : Fin N, ‖Γ.extensionOp (g i) x‖ ^ 4)) =
              fun x ↦ ENNReal.ofReal ((N : ℝ) ^ 3) *
                ∑ i : Fin N, ENNReal.ofReal (‖Γ.extensionOp (g i) x‖ ^ 4) := by
            ext x
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4]
          rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finset_sum_ball (f := fun i x ↦ ENNReal.ofReal (‖Γ.extensionOp (g i) x‖ ^ 4))
              Finset.univ fun i _ ↦
              ((Γ.continuous_extensionOp (hg_int i)).norm.pow 4).measurable.ennreal_ofReal
                |>.aemeasurable]
      _ ≤ ENNReal.ofReal ((N : ℝ) ^ 3) *
            ∑ i : Fin N, ENNReal.ofReal (C_i i) * Γ.generalEnergy R f := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le
          exact (hCi_bd i hR x₀ (hg_aesm i) (hg_supp i)).trans
            (mul_le_mul_of_nonneg_left (hg_energy_le i) zero_le)
      _ = ENNReal.ofReal C * Γ.generalEnergy R f := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hCi_pos i).le,
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end ConvexPlanarCurve

end Papers.arxiv_2609_20643
