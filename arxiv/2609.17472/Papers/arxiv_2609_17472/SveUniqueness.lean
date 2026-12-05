module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_17472.ExistenceRegularity
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.MeasureTheory.Function.EssSup
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.StochasticInterval

/-!
# Unconditional Uniqueness up to Indistinguishability for Continuous SVEs

This module formalizes unconditional uniqueness up to `P`-indistinguishability for continuous
stochastic Volterra processes (`IsContinuousSVE`) via stopping-time localization
`τ_K = hittingAfter (‖X‖ + ‖X'‖) [K + 1, ∞) 0` and the Volterra small-slab vanishing theorem
`volterra_slab_eq_zero`:
1. `localVolterra_ite_le_sub_eq`: localized Itô difference identity equating
   `localVolterraStochIntegral hW K₂ Φ₁ s ω - localVolterraStochIntegral hW K₂ Φ₂ s ω` with
   `volterraStochIntegralOn hW K₂ Δ 0 s ω` on `{ω | s ≤ τ ω}` for uniformly bounded cutoffs
   `Δ u ω = if u ≤ τ ω then Φ₁ u ω - Φ₂ u ω else 0`.
2. `IsContinuousSVE.indistinguishable`: any two `IsContinuousSVE` processes sharing initial value
   `X₀`, global Lipschitz coefficients `b, σ`, and kernels `K₁, K₂` satisfying
   `HasNonConvKernelDiagBounds` are `P`-indistinguishable, without requiring extra `essSup` bounds.

## Main declarations

* `Papers.«arxiv-2609.17472».localVolterra_ite_le_sub_eq`
* `Papers.«arxiv-2609.17472».IsContinuousSVE.indistinguishable`

## Source correspondence

Formalizes material from Noé Corneille, Kristin Kirchner, and Pietro Pezzoli Frigerio,
*Convergence in Hölder norms for Markovian approximations of stochastic Volterra equations*
(`arXiv:2609.17472v1`), Subsection 3.1:

* `\label{prop:X_ct_holder_Lp}` (uniqueness up to indistinguishability for continuous SVEs) —
  `IsContinuousSVE.indistinguishable`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17472

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius Topology

private abbrev MatL2U (m d : ℕ) := PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)

private def matToL2U {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) : MatL2U m d :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ M i j

private lemma continuous_matToL2U {m d : ℕ} : Continuous (@matToL2U m d) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)))

private lemma continuous_l2ToMatU {m d : ℕ} :
    Continuous (fun X : MatL2U m d ↦ Matrix.of fun i j ↦ X i j) :=
  continuous_matrix fun i j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

private lemma eLpNorm_matToL2U_comp {m d : ℕ} {α : Type*} {mα : MeasurableSpace α}
    (f : α → Matrix (Fin m) (Fin d) ℝ) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun a ↦ matToL2U (f a)) p μ = eLpNorm f p μ := by
  have hiff : AEStronglyMeasurable (fun a ↦ matToL2U (f a)) μ ↔ AEStronglyMeasurable f μ :=
    ⟨continuous_l2ToMatU.comp_aestronglyMeasurable,
      continuous_matToL2U.comp_aestronglyMeasurable⟩
  classical simp only [eLpNorm, hiff, eLpNormEssSup, eLpNorm']; rfl

/-- On `[0, u]` with `0 < u`, if `(u : WithTop ℝ≥0) ≤ hittingAfter f (Set.Ici c) 0 ω` and `f · ω`
is continuous, then `f u ω ≤ c`. -/
private lemma le_hittingAfter_Ici_hr {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {c : ℝ} {u : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun s ↦ f s ω)) (hu : 0 < u)
    (hle : (u : WithTop ℝ≥0) ≤ hittingAfter f (Set.Ici c) 0 ω) : f u ω ≤ c := by
  let seq (n : ℕ) : ℝ≥0 := ((n + 1 : ℝ≥0) / (n + 2 : ℝ≥0)) * u
  have hlt (n : ℕ) : seq n < u := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right (show (n + 1 : ℝ≥0) / (n + 2 : ℝ≥0) < 1 by
      rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_self (n + 1)) hu
  have htend : Tendsto seq atTop (𝓝 u) := by
    rw [← NNReal.tendsto_coe]
    have h1 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * (u : ℝ)) atTop
        (𝓝 ((1 - 0) * (u : ℝ))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const (u : ℝ)
    simpa only [sub_zero, one_mul] using h1.congr fun n ↦ by
      simp only [seq, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
        NNReal.coe_one, NNReal.coe_ofNat]; field_simp; ring
  exact le_of_tendsto (hc.continuousAt.tendsto.comp htend) (.of_forall fun n ↦
    le_of_lt (not_le.mp (notMem_of_lt_hittingAfter ((WithTop.coe_lt_coe.mpr (hlt n)).trans_le hle)
      zero_le)))

private lemma locallyBrownianIntegrable_pv_slice {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {K₂ : ℝ → ℝ → ℝ}
    (hK₂m : Measurable (Function.uncurry K₂)) {s : ℝ} (_hs : 0 ≤ s)
    (hK₂s : MemLp (K₂ s) 2 (volume.restrict (Set.Ioo 0 s)))
    {Φ₀ : ℝ≥0 → Ω → ℝ} (hΦ₀_ad : Adapted ℱ Φ₀) (hΦ₀_ct : ∀ ω, Continuous (fun t ↦ Φ₀ t ω)) :
    let Φ : ℝ≥0 → Ω → ℝ := fun u ω ↦
      if (u : ℝ) ∈ Set.Ioc 0 s then K₂ s (u : ℝ) * Φ₀ u ω else 0
    LocallyBrownianIntegrable ℱ P (predictableVersion ℱ P Φ) := by
  intro Φ
  have hΦ₀_sp : IsStronglyPredictable ℱ Φ₀ :=
    hΦ₀_ad.stronglyAdapted.isStronglyPredictable_of_continuous hΦ₀_ct
  have hΦ_prog : IsStronglyProgressive ℱ Φ := fun T' ↦ by
    let _ : MeasurableSpace (Set.Iic T' × Ω) := MeasurableSpace.prod inferInstance (ℱ T')
    have hcoe : Measurable fun p : Set.Iic T' × Ω ↦ (p.1.1 : ℝ) :=
      NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
    exact StronglyMeasurable.ite (hcoe measurableSet_Ioc)
      (((hK₂m.of_uncurry_left.comp hcoe).stronglyMeasurable).mul
        (hΦ₀_sp.isStronglyProgressive T'))
      stronglyMeasurable_const
  have hpv_sp := isStronglyPredictable_predictableVersion ℱ P Φ
  refine locallyBrownianIntegrable_iff_nat.2 ⟨hpv_sp, fun S ↦ ?_⟩
  have hΦ_ae_S : ∀ᵐ ω ∂P,
      (fun u ↦ predictableVersion ℱ P Φ u ω) =ᵐ[timeMeasure (S : ℝ≥0)] fun u ↦ Φ u ω := by
    have hp := predictableVersion_ae_prod (P := P) hΦ_prog (S : ℝ≥0)
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := P) (ν := timeMeasure (S : ℝ≥0))
        ).quasiMeasurePreserving.ae_eq_comp hp)
  have hcomap_eq : ((volume.restrict (Set.Ioc (0 : ℝ) (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) =
      timeMeasure (S : ℝ≥0) := by
    change ((volume.restrict (Set.Ioc (0 : ℝ) ((S : ℝ≥0) : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) = _
    rw [NNReal.comap_volume_restrict_Ioc (S : ℝ≥0), timeMeasure_def]
  rw [hcomap_eq]
  have hpm : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun u ↦ predictableVersion ℱ P Φ u ω)
      (timeMeasure (S : ℝ≥0)) :=
    ((hpv_sp.mono ℱ.predictable_le_prod).aestronglyMeasurable.comp_measurePreserving
      Measure.measurePreserving_swap).prodMk_left
  filter_upwards [hΦ_ae_S, hpm] with ω hω_ae hω_m
  have hmem_Φ : MemLp (fun u ↦ Φ u ω) 2 (timeMeasure (S : ℝ≥0)) := by
    obtain ⟨Mω, hMω⟩ := (isCompact_Icc.image_of_continuousOn
      ((hΦ₀_ct ω).continuousOn.norm (s := Set.Icc (0 : ℝ≥0) (max (S : ℝ≥0) s.toNNReal)))).bddAbove
    have hΦm_u : AEStronglyMeasurable (fun u ↦ Φ u ω) (timeMeasure (S : ℝ≥0)) :=
      hω_m.congr hω_ae
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hΦm_u,
      ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hsub : timeMeasure (S : ℝ≥0) ≤ timeMeasure (max (S : ℝ≥0) s.toNNReal) := by
      rw [timeMeasure_def, timeMeasure_def]
      exact Measure.restrict_mono_set _ (Set.Ioc_subset_Ioc_right (le_max_left _ _))
    have hbd : ∀ᵐ u ∂timeMeasure (max (S : ℝ≥0) s.toNNReal),
        ‖Φ u ω‖ₑ ^ (2 : ℝ) ≤ (Set.Ioc 0 s).indicator (fun r : ℝ ↦
          ENNReal.ofReal ((max Mω 0) ^ 2 * |K₂ s r| ^ 2)) (u : ℝ) := by
      filter_upwards [by rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc] with u hu
      dsimp only [Φ]; split_ifs with hus
      · rw [Set.indicator_of_mem hus, eNorm_mul,
          ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, Real.eNorm_eq_ofReal_abs,
          Real.eNorm_eq_ofReal_abs]
        have hMu : |Φ₀ u ω| ≤ max Mω 0 := by
          have hmem : u ∈ Set.Icc (0 : ℝ≥0) (max (S : ℝ≥0) s.toNNReal) := ⟨zero_le, hu.2⟩
          exact (hMω ⟨u, hmem, rfl⟩).trans (le_max_left _ _)
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_two, Real.rpow_two,
          mul_comm (|K₂ s (u : ℝ)| ^ 2)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hMu 2) (sq_nonneg _))
      · rw [Set.indicator_of_notMem hus]; simp
    have hlt_int : ∫⁻ u : ℝ≥0, (Set.Ioc 0 s).indicator (fun r : ℝ ↦
        ENNReal.ofReal ((max Mω 0) ^ 2 * |K₂ s r| ^ 2)) (u : ℝ)
        ∂timeMeasure (max (S : ℝ≥0) s.toNNReal) < ⊤ := by
      let me := NNReal.isClosedEmbedding_coe.measurableEmbedding
      have hmp : MeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure (max (S : ℝ≥0) s.toNNReal))
          (volume.restrict (Set.Ioc 0 ((max (S : ℝ≥0) s.toNNReal : ℝ≥0) : ℝ))) :=
        ⟨NNReal.continuous_coe.measurable, by
          rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc (max (S : ℝ≥0) s.toNNReal),
            me.map_comap, Measure.restrict_restrict me.measurableSet_range]
          exact congrArg _ (Set.inter_eq_right.2 fun u hu ↦
            ⟨u.toNNReal, Real.coe_toNNReal u hu.1.le⟩)⟩
      rw [← me.lintegral_map, hmp.map_eq]
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt ?_
      rw [lintegral_indicator measurableSet_Ioc]
      have hcongr : volume.restrict (Set.Ioc 0 s) = volume.restrict (Set.Ioo 0 s) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      rw [hcongr]
      have hint : IntegrableOn (fun r ↦ (max Mω 0) ^ 2 * |K₂ s r| ^ 2) (Set.Ioo 0 s) volume :=
        by simp_rw [sq_abs]; exact hK₂s.integrable_sq.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact ENNReal.ofReal_lt_top
    exact (((lintegral_mono' hsub le_rfl).trans (lintegral_mono_ae hbd)).trans_lt hlt_int).ne
  exact hmem_Φ.ae_eq hω_ae.symm

/-- Localized Volterra stochastic integral difference identity up to a stopping time `τ`: on the
event `s ≤ τ ω`, `localVolterraStochIntegral hW K₂ Φ₁ s ω - localVolterraStochIntegral hW K₂ Φ₂ s ω`
agrees almost surely with `volterraStochIntegralOn hW K₂ Δ 0 s ω` for the uniformly bounded cutoff
`Δ u ω = if (u : WithTop ℝ≥0) ≤ τ ω then Φ₁ u ω - Φ₂ u ω else 0`. -/
theorem localVolterra_ite_le_sub_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {K₂ : ℝ → ℝ → ℝ} (hK₂m : Measurable (Function.uncurry K₂)) {s : ℝ≥0}
    (hK₂s : MemLp (K₂ (s : ℝ)) 2 (volume.restrict (Set.Ioo 0 (s : ℝ))))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {Φ₁ Φ₂ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ}
    (hΦ₁_sp : IsStronglyPredictable ℱ Φ₁) (hΦ₁_ct : ∀ ω, Continuous (fun t ↦ Φ₁ t ω))
    (hΦ₂_sp : IsStronglyPredictable ℱ Φ₂) (hΦ₂_ct : ∀ ω, Continuous (fun t ↦ Φ₂ t ω))
    {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ (u : ℝ≥0) (ω : Ω), 0 < u → (u : WithTop ℝ≥0) ≤ τ ω → ‖Φ₁ u ω - Φ₂ u ω‖ ≤ M) :
    let Δ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ :=
      fun u ω ↦ if (u : WithTop ℝ≥0) ≤ τ ω then Φ₁ u ω - Φ₂ u ω else 0
    IsStronglyPredictable ℱ Δ ∧
      (∀ (u : ℝ≥0) (ω : Ω), 0 < u → ‖Δ u ω‖ ≤ M) ∧
      ∀ᵐ ω ∂P, (s : WithTop ℝ≥0) ≤ τ ω →
        localVolterraStochIntegral hW K₂ Φ₁ s ω - localVolterraStochIntegral hW K₂ Φ₂ s ω =
          volterraStochIntegralOn hW K₂ Δ 0 (s : ℝ) ω := by
  intro Δ
  have hΔ_sp : IsStronglyPredictable ℱ Δ :=
    MeasureTheory.IsStronglyPredictable.ite_le (hΦ₁_sp.sub hΦ₂_sp) hτ
  have hΔ_bd (u : ℝ≥0) (ω : Ω) (hu0 : 0 < u) : ‖Δ u ω‖ ≤ M := by
    dsimp only [Δ]; split_ifs with hle
    · exact hbd u ω hu0 hle
    · rw [norm_zero]; exact hM
  refine ⟨hΔ_sp, hΔ_bd, ?_⟩
  have hc_ij (i : Fin m) (j : Fin d) : ∀ᵐ ω ∂P, (s : WithTop ℝ≥0) ≤ τ ω →
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
        (predictableVersion ℱ P fun u ω' ↦
          if (u : ℝ) ∈ Set.Ioc 0 (s : ℝ) then K₂ (s : ℝ) (u : ℝ) * Φ₁ u ω' i j else 0) s ω -
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
        (predictableVersion ℱ P fun u ω' ↦
          if (u : ℝ) ∈ Set.Ioc 0 (s : ℝ) then K₂ (s : ℝ) (u : ℝ) * Φ₂ u ω' i j else 0) s ω =
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (predictableVersion ℱ P fun u ω' ↦
            if (u : ℝ) ∈ Set.Ioc 0 (s : ℝ) then K₂ (s : ℝ) (u : ℝ) * Δ u ω' i j else 0)
          s ω := by
    let B := hW.coord_isFilteredPreBrownianReal j
    let cont_ij : Matrix (Fin m) (Fin d) ℝ → ℝ := fun A ↦ A i j
    have hcont_ij : Continuous cont_ij := (continuous_apply j).comp (continuous_apply i)
    let H1 : ℝ≥0 → Ω → ℝ := fun u ω' ↦
      if (u : ℝ) ∈ Set.Ioc 0 (s : ℝ) then K₂ (s : ℝ) (u : ℝ) * Φ₁ u ω' i j else 0
    let H2 : ℝ≥0 → Ω → ℝ := fun u ω' ↦
      if (u : ℝ) ∈ Set.Ioc 0 (s : ℝ) then K₂ (s : ℝ) (u : ℝ) * Φ₂ u ω' i j else 0
    let GΔ : ℝ≥0 → Ω → ℝ := fun u ω' ↦
      if (u : ℝ) ∈ Set.Ioc 0 (s : ℝ) then K₂ (s : ℝ) (u : ℝ) * Δ u ω' i j else 0
    have hL1 := locallyBrownianIntegrable_pv_slice hK₂m s.coe_nonneg hK₂s
      (fun u ↦ (hcont_ij.comp_stronglyMeasurable (hΦ₁_sp.stronglyAdapted u)).measurable)
      (fun ω ↦ hcont_ij.comp (hΦ₁_ct ω)) (P := P)
    have hL2 := locallyBrownianIntegrable_pv_slice hK₂m s.coe_nonneg hK₂s
      (fun u ↦ (hcont_ij.comp_stronglyMeasurable (hΦ₂_sp.stronglyAdapted u)).measurable)
      (fun ω ↦ hcont_ij.comp (hΦ₂_ct ω)) (P := P)
    have hG_prog : IsStronglyProgressive ℱ GΔ := fun T' ↦ by
      let _ : MeasurableSpace (Set.Iic T' × Ω) := MeasurableSpace.prod inferInstance (ℱ T')
      have hcoe : Measurable fun p : Set.Iic T' × Ω ↦ (p.1.1 : ℝ) :=
        NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
      exact StronglyMeasurable.ite (hcoe measurableSet_Ioc)
        (((hK₂m.of_uncurry_left.comp hcoe).stronglyMeasurable).mul
          (hcont_ij.comp_stronglyMeasurable (hΔ_sp.isStronglyProgressive T')))
        stronglyMeasurable_const
    have hG_bi : BrownianIntegrable ℱ P (predictableVersion ℱ P GΔ) := by
      have hpred := isStronglyPredictable_predictableVersion ℱ P GΔ
      refine ⟨hpred, fun T' ↦ ?_⟩
      rw [memLp_iff, NNReal.comap_volume_restrict_Ioc T', ← timeMeasure_def]
      have hm_le : eLpNorm (Function.uncurry (predictableVersion ℱ P GΔ)) 2
          ((timeMeasure T').prod P) ≤
          eLpNorm (Function.uncurry GΔ) 2 ((timeMeasure T').prod P) :=
        eLpNorm_mono_ae (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
          ((predictableVersion_ae_prod hG_prog T').mono fun p hp ↦ by rw [hp])
      have hGm : AEStronglyMeasurable (Function.uncurry GΔ) ((timeMeasure T').prod P) :=
        (((hG_prog T').mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T'))).comp_measurable
          (((measurable_fst.min measurable_const).subtype_mk
            (h := fun _ ↦ min_le_right _ _)).prodMk measurable_snd)
          ).aestronglyMeasurable.congr <|
          (Measure.quasiMeasurePreserving_fst.ae (by
            rw [timeMeasure_def]
            exact (ae_restrict_mem measurableSet_Ioc).mono fun _ u ↦ u.2)).mono fun _ hp ↦
            by simp [Function.uncurry, min_eq_left hp]
      refine hm_le.trans_lt ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hGm,
        ENNReal.toReal_ofNat]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      rw [lintegral_prod _ (hGm.eNorm.pow_const 2)]
      have hpt_u (u : ℝ≥0) : ∫⁻ ω, ‖GΔ u ω‖ₑ ^ (2 : ℝ) ∂P ≤ (Set.Ioc 0 (s : ℝ)).indicator
          (fun r : ℝ ↦ ENNReal.ofReal (M ^ 2 * |K₂ (s : ℝ) r| ^ 2)) (u : ℝ) := by
        by_cases hu : (u : ℝ) ∈ Set.Ioc 0 (s : ℝ)
        · rw [Set.indicator_of_mem hu]
          refine (lintegral_mono fun ω ↦ ?_).trans_eq
            (by rw [lintegral_const, measure_univ (μ := P), mul_one])
          dsimp only [GΔ]; rw [ite_eq_left_iff.2 fun h ↦ (h hu).elim, eNorm_mul,
            ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
            ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
            Real.rpow_two, Real.rpow_two,
            ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm (|K₂ (s : ℝ) (u : ℝ)| ^ 2)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _)
              ((Matrix.norm_apply_le_frobenius_norm _ i j).trans
                (hΔ_bd u ω (NNReal.coe_pos.1 hu.1))) 2) (sq_nonneg _))
        · rw [Set.indicator_of_notMem hu]
          have h0 : ∀ ω, GΔ u ω = 0 := fun ω ↦ ite_eq_right hu
          simp [h0]
      have hsub : timeMeasure T' ≤ timeMeasure (max T' s) := by
        rw [timeMeasure_def, timeMeasure_def]
        exact Measure.restrict_mono_set _ (Set.Ioc_subset_Ioc_right (le_max_left _ _))
      refine ((lintegral_mono fun u ↦ hpt_u u).trans (lintegral_mono' hsub le_rfl)).trans_lt
        ?_ |>.ne
      let me := NNReal.isClosedEmbedding_coe.measurableEmbedding
      have hmp : MeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure (max T' s))
          (volume.restrict (Set.Ioc 0 ((max T' s : ℝ≥0) : ℝ))) :=
        ⟨NNReal.continuous_coe.measurable, by
          rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc (max T' s),
            me.map_comap, Measure.restrict_restrict me.measurableSet_range]
          exact congrArg _ (Set.inter_eq_right.2 fun u hu ↦
            ⟨u.toNNReal, Real.coe_toNNReal u hu.1.le⟩)⟩
      rw [← me.lintegral_map, hmp.map_eq]
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt ?_
      rw [lintegral_indicator measurableSet_Ioc]
      have hcongr : volume.restrict (Set.Ioc 0 (s : ℝ)) =
          volume.restrict (Set.Ioo 0 (s : ℝ)) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      rw [hcongr]
      have hint : IntegrableOn (fun r ↦ M ^ 2 * |K₂ (s : ℝ) r| ^ 2)
          (Set.Ioo 0 (s : ℝ)) volume := by
        simp_rw [sq_abs]; exact hK₂s.integrable_sq.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact ENNReal.ofReal_lt_top
    have hsp_H1 : IsStronglyProgressive ℱ H1 := fun T' ↦ by
      let _ : MeasurableSpace (Set.Iic T' × Ω) := MeasurableSpace.prod inferInstance (ℱ T')
      have hcoe : Measurable fun p : Set.Iic T' × Ω ↦ (p.1.1 : ℝ) :=
        NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
      exact StronglyMeasurable.ite (hcoe measurableSet_Ioc)
        (((hK₂m.of_uncurry_left.comp hcoe).stronglyMeasurable).mul
          (hcont_ij.comp_stronglyMeasurable (hΦ₁_sp.isStronglyProgressive T')))
        stronglyMeasurable_const
    have hsp_H2 : IsStronglyProgressive ℱ H2 := fun T' ↦ by
      let _ : MeasurableSpace (Set.Iic T' × Ω) := MeasurableSpace.prod inferInstance (ℱ T')
      have hcoe : Measurable fun p : Set.Iic T' × Ω ↦ (p.1.1 : ℝ) :=
        NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
      exact StronglyMeasurable.ite (hcoe measurableSet_Ioc)
        (((hK₂m.of_uncurry_left.comp hcoe).stronglyMeasurable).mul
          (hcont_ij.comp_stronglyMeasurable (hΦ₂_sp.isStronglyProgressive T')))
        stronglyMeasurable_const
    have hae_sub : ∀ T' : ℝ≥0, ∀ᵐ ω ∂P, ∀ᵐ u : ℝ≥0 ∂nnvolume.restrict (Set.Ioc 0 T'),
        (if (u : WithTop ℝ≥0) ≤ τ ω then
          (predictableVersion ℱ P H1 u ω - predictableVersion ℱ P H2 u ω) else 0) =
          (if (u : WithTop ℝ≥0) ≤ τ ω then predictableVersion ℱ P GΔ u ω else 0) := by
      intro T'
      have heq1 := predictableVersion_ae_prod (P := P) hsp_H1 T'
      have heq2 := predictableVersion_ae_prod (P := P) hsp_H2 T'
      have heqG := predictableVersion_ae_prod (P := P) hG_prog T'
      rw [timeMeasure_def, ← nnvolume_def] at heq1 heq2 heqG
      have hp1 := Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := P) (ν := nnvolume.restrict (Set.Ioc 0 T'))
          ).quasiMeasurePreserving.ae_eq_comp heq1)
      have hp2 := Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := P) (ν := nnvolume.restrict (Set.Ioc 0 T'))
          ).quasiMeasurePreserving.ae_eq_comp heq2)
      have hpG := Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := P) (ν := nnvolume.restrict (Set.Ioc 0 T'))
          ).quasiMeasurePreserving.ae_eq_comp heqG)
      filter_upwards [hp1, hp2, hpG] with ω h1 h2 hG
      filter_upwards [h1, h2, hG] with u hu1 hu2 huG
      split_ifs with hle
      · dsimp only [Function.comp_apply, Prod.swap, Function.uncurry] at hu1 hu2 huG
        rw [hu1, hu2, huG]
        dsimp only [H1, H2, GΔ, Δ]
        by_cases hus : (u : ℝ) ∈ Set.Ioc 0 (s : ℝ)
        · rw [ite_eq_left hus, ite_eq_left hus, ite_eq_left hus, ite_eq_left hle,
            Matrix.sub_apply, mul_sub]
        · rw [ite_eq_right hus, ite_eq_right hus, ite_eq_right hus, sub_zero]
      · rfl
    let pv1 := predictableVersion ℱ P H1
    let pv2 := predictableVersion ℱ P H2
    let pvD := pv1 - pv2
    have hL1' : LocallyBrownianIntegrable ℱ P pv1 := hL1
    have hL2' : LocallyBrownianIntegrable ℱ P pv2 := hL2
    have hpvD_loc : LocallyBrownianIntegrable ℱ P pvD := hL1'.sub hL2'
    have hdiff_sub := (B.localItoIntegral_sub_indist (hWc j) hL1' hL2').ae_eq_eval s
    have h1 := (B.stoppedProcess_localItoIntegral_indist (hWc j) hpvD_loc hτ).ae_eq_eval s
    have h3 := (B.localItoIntegral_congr_indist (hWc j) (hpvD_loc.ite_le hτ)
      (MeasureTheory.IsStronglyPredictable.ite_le hG_bi.isStronglyPredictable hτ)
      hae_sub).ae_eq_eval s
    have h4 :=
      (B.localItoIntegral_eq_itoIntegral_indist (hWc j) (hG_bi.ite_le hτ)).ae_eq_eval s
    have h5 := (B.stoppedProcess_itoIntegral_indist (hWc j) hG_bi hτ).ae_eq_eval s
    filter_upwards [hdiff_sub, h1, h3, h4, h5] with ω hd e1 e3 e4 e5 hsτ
    have hsp1 : stoppedProcess (B.localItoIntegral pvD) τ s ω = B.localItoIntegral pvD s ω :=
      stoppedProcess_eq_of_le hsτ
    have hsp2 : stoppedProcess (B.itoIntegral (predictableVersion ℱ P GΔ)) τ s ω =
        B.itoIntegral (predictableVersion ℱ P GΔ) s ω :=
      stoppedProcess_eq_of_le hsτ
    have hchain : B.localItoIntegral pvD s ω = B.itoIntegral (predictableVersion ℱ P GΔ) s ω :=
      hsp1.symm.trans (e1.trans (e3.trans (e4.trans (e5.symm.trans hsp2))))
    change B.localItoIntegral pv1 s ω - B.localItoIntegral pv2 s ω =
      B.itoIntegral (predictableVersion ℱ P GΔ) s ω
    dsimp only [Pi.sub_apply] at hd
    exact hd.symm.trans hchain
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hc_ij i j] with ω hω hsτ
  ext i
  rw [PiLp.sub_apply, localVolterraStochIntegral_apply,
    localVolterraStochIntegral_apply, volterraStochIntegralOn_apply,
    ite_eq_left ⟨(le_refl (0 : ℝ)), s.coe_nonneg⟩, Real.toNNReal_coe, progMultiIto_apply,
    multiLocalItoIntegral_apply, multiLocalItoIntegral_apply, indepMultiIto_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun (u : ℝ≥0) ω' ↦
      (if (u : ℝ) ∈ Set.Ioc 0 (s : ℝ) then K₂ (s : ℝ) (u : ℝ) • Δ u ω' else 0) i j) =
      (fun (u : ℝ≥0) ω' ↦
        if (u : ℝ) ∈ Set.Ioc 0 (s : ℝ) then K₂ (s : ℝ) (u : ℝ) * Δ u ω' i j else 0) := by
    ext u ω'; split_ifs <;> simp [Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  exact hω i j hsτ

private lemma integrableOn_drift_continuous {Ω : Type*} {m d : ℕ} {ω : Ω}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ : ℝ → ℝ → ℝ} (hK₁m : Measurable (Function.uncurry K₁))
    {s : ℝ≥0} (hK₁s : MemLp (K₁ (s : ℝ)) 1 (volume.restrict (Set.Ioo 0 (s : ℝ))))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hXc : Continuous (fun r ↦ X r ω)) :
    IntegrableOn (fun u : ℝ ↦ K₁ (s : ℝ) u • b (X u.toNNReal ω)) (Set.Ioo 0 (s : ℝ)) volume := by
  obtain ⟨Mω, hMω⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := (s : ℝ))).exists_bound_of_continuousOn
      (hXc.comp continuous_real_toNNReal).continuousOn
  refine ((memLp_one_iff_integrable.1 hK₁s).norm.mul_const (‖b 0‖ + L * Mω)).mono'
    ((hK₁m.of_uncurry_left.aestronglyMeasurable.restrict).smul
      ((hLip.continuous_drift.comp (hXc.comp continuous_real_toNNReal)
        ).aestronglyMeasurable.restrict))
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
  have hMx : ‖X u.toNNReal ω‖ ≤ Mω := hMω u ⟨hu.1.le, hu.2.le⟩
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hLip.norm_drift_le _).trans (by
    gcongr; exact hLip.pos.le)) (abs_nonneg _)

/-- Every pair of continuous stochastic Volterra processes (`IsContinuousSVE`) sharing initial
value `X₀`, global Lipschitz coefficients `b, σ`, and kernels `K₁, K₂` satisfying
`HasNonConvKernelDiagBounds` are indistinguishable, with no extra global `essSup` hypothesis. -/
theorem IsContinuousSVE.indistinguishable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {X₀ : Ω → EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hdiag : HasNonConvKernelDiagBounds K₁ K₂ η α)
    {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hX : IsContinuousSVE hW X₀ b σ K₁ K₂ X)
    (hX' : IsContinuousSVE hW X₀ b σ K₁ K₂ X') :
    X ≡ᵐ[P] X' := by
  classical
  have := hW.isProbabilityMeasure
  rcases isContinuousSVE_iff.mp hX with ⟨_, _, _, _, _, hX_ad, hXc, hX_eq⟩
  rcases isContinuousSVE_iff.mp hX' with ⟨_, _, _, _, _, hX'_ad, hX'c, hX'_eq⟩
  have hX_sp := hX.isStronglyPredictable
  have hX'_sp := hX'.isStronglyPredictable
  have hσX_sp : IsStronglyPredictable ℱ (fun u ω ↦ σ (X u ω)) :=
    hLip.continuous_diffusion.comp_stronglyMeasurable hX_sp
  have hσX'_sp : IsStronglyPredictable ℱ (fun u ω ↦ σ (X' u ω)) :=
    hLip.continuous_diffusion.comp_stronglyMeasurable hX'_sp
  have hnorm_sum_ad : Adapted ℱ (fun r ω ↦ ‖X r ω‖ + ‖X' r ω‖) := fun r ↦
    (continuous_norm.measurable.comp (hX_ad r)).add (continuous_norm.measurable.comp (hX'_ad r))
  have hnorm_sum_ct (ω : Ω) : Continuous (fun r ↦ ‖X r ω‖ + ‖X' r ω‖) :=
    (hXc ω).norm.add (hX'c ω).norm
  have hK_all (K : ℕ) (T : ℝ) (hT : 0 < T) (t : ℝ≥0) (ht : (t : ℝ) ≤ T) :
      ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤
        hittingAfter (fun r ω' ↦ ‖X r ω'‖ + ‖X' r ω'‖) (Set.Ici ((K : ℝ) + 1)) 0 ω →
        X t ω = X' t ω := by
    rcases hdiag.2.2 T hT with ⟨hη, hα, hslice⟩
    let τ := hittingAfter (fun r ω' ↦ ‖X r ω'‖ + ‖X' r ω'‖) (Set.Ici ((K : ℝ) + 1)) 0
    have hτ : IsStoppingTime ℱ τ :=
      hnorm_sum_ad.isStoppingTime_hittingAfter_of_isClosed hnorm_sum_ct isClosed_Ici 0
    let WK (u : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
      if (u : WithTop ℝ≥0) ≤ τ ω then X u ω - X' u ω else 0
    have hWK_sp : IsStronglyPredictable ℱ WK :=
      MeasureTheory.IsStronglyPredictable.ite_le (hX_sp.sub hX'_sp) hτ
    have hWK_bd' (u : ℝ≥0) (ω : Ω) (hu0 : 0 < u) : ‖WK u ω‖ ≤ (K : ℝ) + 1 := by
      dsimp only [WK]; split_ifs with hle
      · exact (norm_sub_le _ _).trans (le_hittingAfter_Ici_hr (hnorm_sum_ct ω) hu0 hle)
      · rw [norm_zero]; positivity
    let g (r : ℝ) : ℝ :=
      (eLpNorm (WK r.toNNReal) (ENNReal.ofReal 2) P).toReal
    have hWK0 : WK 0 =ᵐ[P] 0 := by
      filter_upwards [hX_eq 0, hX'_eq 0,
        localVolterraStochIntegral_zero_ae_eq hW hWc K₂ (fun u ω' ↦ σ (X u ω')),
        localVolterraStochIntegral_zero_ae_eq hW hWc K₂ (fun u ω' ↦ σ (X' u ω'))]
        with ω h1 h2 hs1 hs2
      dsimp only [Pi.zero_apply] at hs1 hs2
      have hx0 : X 0 ω = X' 0 ω := by
        rw [h1, h2, sveDriftIntegral_zero, sveDriftIntegral_zero, hs1, hs2]
      dsimp only [WK, Pi.zero_apply]; split_ifs <;> simp [hx0]
    have hg_0 : g 0 = 0 := by
      simp only [g, Real.toNNReal_zero, eLpNorm_congr_ae hWK0, eLpNorm_zero, ENNReal.toReal_zero]
    have hg_bd (r : ℝ) (hr : r ∈ Set.Icc 0 T) : g r ≤ (K : ℝ) + 1 := by
      rcases hr.1.eq_or_lt with rfl | hr0
      · rw [hg_0]; positivity
      have he : eLpNorm (WK r.toNNReal) (ENNReal.ofReal 2) P ≤ ENNReal.ofReal ((K : ℝ) + 1) :=
        (eLpNorm_le_of_ae_bound
          (aestronglyMeasurable_eval_of_isStronglyProgressive hWK_sp.isStronglyProgressive _)
          (.of_forall fun ω ↦ hWK_bd' r.toNNReal ω (Real.toNNReal_pos.2 hr0))).trans (by simp)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hg_ineq (r : ℝ) (hr : r ∈ Set.Icc 0 T) : g r ≤
        L * (∫ u in Set.Ioo 0 r, |K₁ r u| * g u) +
        (L * Real.sqrt (sveBdgConst 2)) *
          Real.sqrt (∫ u in Set.Ioo 0 r, |K₂ r u| ^ 2 * g u ^ 2) := by
      rcases hr.1.eq_or_lt with rfl | hr0
      · simp [hg_0]
      let s : ℝ≥0 := r.toNNReal
      have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hr.1
      have hsT : (s : ℝ) ≤ T := hs_coe ▸ hr.2
      have hK₁t : MemLp (K₁ (s : ℝ)) 1 (volume.restrict (Set.Ioo 0 (s : ℝ))) :=
        (hslice 0 s le_rfl s.coe_nonneg hsT).1.1
      have hK₂t : MemLp (K₂ (s : ℝ)) 2 (volume.restrict (Set.Ioo 0 (s : ℝ))) :=
        (hslice 0 s le_rfl s.coe_nonneg hsT).2.1
      let Db (u : ℝ≥0) (ω : Ω) := if (u : WithTop ℝ≥0) ≤ τ ω then b (X u ω) - b (X' u ω) else 0
      have hDb_sp : IsStronglyPredictable ℱ Db :=
        MeasureTheory.IsStronglyPredictable.ite_le
          ((hLip.continuous_drift.comp_stronglyMeasurable hX_sp).sub
            (hLip.continuous_drift.comp_stronglyMeasurable hX'_sp)) hτ
      have hDb_le (u : ℝ≥0) (ω : Ω) : ‖Db u ω‖ ≤ L * ‖WK u ω‖ := by
        dsimp only [Db, WK]; split_ifs with hle
        · exact (hasLipschitzSVECoeffs_iff.mp hLip).2.1 (X u ω) (X' u ω)
        · simp only [norm_zero, mul_zero, le_refl]
      have hDb_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Db u) (ENNReal.ofReal 2) P)
          (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
        refine (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun u _ ↦
          ?_)).trans_lt (ENNReal.ofReal_lt_top (r := L * ((K : ℝ) + 1)))
        by_cases hu0 : 0 < u
        · exact (eLpNorm_le_of_ae_bound
            (aestronglyMeasurable_eval_of_isStronglyProgressive hDb_sp.isStronglyProgressive u)
            (.of_forall fun ω ↦ (hDb_le u ω).trans
              (mul_le_mul_of_nonneg_left (hWK_bd' u ω hu0) hLip.pos.le))).trans
            (by rw [measure_univ (μ := P), ENNReal.one_rpow, one_mul])
        · obtain rfl : u = 0 := not_lt.1 hu0 |> le_zero_iff.1
          have hDb0 : Db 0 =ᵐ[P] 0 := hWK0.mono fun ω hω ↦ by
            dsimp only [WK, Db, Pi.zero_apply] at hω ⊢
            split_ifs with h0
            · have : X 0 ω = X' 0 ω := sub_eq_zero.1 (by simpa [h0] using hω)
              simp [this]
            · rfl
          rw [eLpNorm_congr_ae hDb0, eLpNorm_zero]; exact zero_le
      have hloc_res := localVolterra_ite_le_sub_eq hW hWc hdiag.2.1.1 hK₂t hτ
        hσX_sp (fun ω ↦ hLip.continuous_diffusion.comp (hXc ω))
        hσX'_sp (fun ω ↦ hLip.continuous_diffusion.comp (hX'c ω))
        (mul_nonneg hLip.pos.le (by positivity : 0 ≤ (K : ℝ) + 1))
        fun u ω hu0 hle ↦ ((hasLipschitzSVECoeffs_iff.mp hLip).2.2 (X u ω) (X' u ω)).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
            (le_hittingAfter_Ici_hr (hnorm_sum_ct ω) hu0 hle)) hLip.pos.le)
      let Δσ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ :=
        fun u ω ↦ if (u : WithTop ℝ≥0) ≤ τ ω then σ (X u ω) - σ (X' u ω) else 0
      rcases hloc_res with ⟨hΔσ_sp, hΔσ_bd, hloc_diff⟩
      have hΔσ_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Δσ u) (ENNReal.ofReal 2) P)
          (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
        refine (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun u _ ↦
          ?_)).trans_lt (ENNReal.ofReal_lt_top (r := L * ((K : ℝ) + 1)))
        by_cases hu0 : 0 < u
        · rw [← eLpNorm_matToL2U_comp]
          exact ((eLpNorm_le_of_ae_bound
            (continuous_matToL2U.comp_aestronglyMeasurable
              (aestronglyMeasurable_eval_of_isStronglyProgressive hΔσ_sp.isStronglyProgressive u))
            (.of_forall fun ω ↦ (hΔσ_bd u ω hu0 : _))
            ).trans_eq (by rw [measure_univ (μ := P), ENNReal.one_rpow, one_mul]))
        · obtain rfl : u = 0 := not_lt.1 hu0 |> le_zero_iff.1
          have h0 : Δσ 0 =ᵐ[P] 0 := hWK0.mono fun ω hω ↦ by
            dsimp only [WK, Δσ, Pi.zero_apply] at hω ⊢
            split_ifs with h0
            · have : X 0 ω = X' 0 ω := sub_eq_zero.1 (by simpa [h0] using hω)
              rw [this, sub_self]
            · rfl
          rw [← eLpNorm_matToL2U_comp, eLpNorm_congr_ae (h0.mono fun ω h ↦ by
            simpa only [Pi.zero_apply] using congrArg matToL2U h)]
          rw [show (fun _ : Ω ↦ matToL2U (0 : Matrix (Fin m) (Fin d) ℝ)) = 0 from by
            ext ω i j; simp [matToL2U], eLpNorm_zero]
          exact zero_le
      rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := Db)
        le_rfl s.coe_nonneg hsT one_le_two hdiag.1.1.of_uncurry_left hK₁t
        hDb_sp.isStronglyProgressive hDb_ess with ⟨_, hDb_mem, hDb_bd⟩
      rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl s.coe_nonneg hsT le_rfl
        hdiag.2.1.1.of_uncurry_left hK₂t hΔσ_sp.isStronglyProgressive hΔσ_ess
        with ⟨_, hΔσ_mem, hΔσ_bd_sl⟩
      let U (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
        (∫ u in Set.Ioo 0 (s : ℝ), K₁ (s : ℝ) u • Db u.toNNReal ω) +
          volterraStochIntegralOn hW K₂ Δσ 0 (s : ℝ) ω
      have hWK_norm_le : ∀ᵐ ω ∂P, ‖WK s ω‖ ≤ ‖U ω‖ := by
        filter_upwards [hX_eq s, hX'_eq s, hloc_diff] with ω hx hx' hloc
        by_cases hle : (s : WithTop ℝ≥0) ≤ τ ω
        · have hsub : WK s ω =
              (sveDriftIntegral K₁ b X s ω - sveDriftIntegral K₁ b X' s ω) +
              (localVolterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) s ω -
                localVolterraStochIntegral hW K₂ (fun u ω' ↦ σ (X' u ω')) s ω) := by
            dsimp only [WK]; rw [ite_eq_left hle, hx, hx']; abel_nf
          have hdrift_eq : sveDriftIntegral K₁ b X s ω - sveDriftIntegral K₁ b X' s ω =
              ∫ u in Set.Ioo 0 (s : ℝ), K₁ (s : ℝ) u • Db u.toNNReal ω := by
            rw [sveDriftIntegral_apply, sveDriftIntegral_apply,
              ← integral_sub (integrableOn_drift_continuous hLip hdiag.1.1 hK₁t (hXc ω))
                (integrableOn_drift_continuous hLip hdiag.1.1 hK₁t (hX'c ω))]
            refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
            have hut : (u.toNNReal : WithTop ℝ≥0) ≤ τ ω :=
              (WithTop.coe_le_coe.2 ((Real.toNNReal_le_toNNReal hu.2.le).trans_eq
                (Real.toNNReal_coe))).trans hle
            dsimp only [Db]; rw [ite_eq_left hut, smul_sub]
          have heq : WK s ω = U ω := by dsimp only [U]; rw [hsub, hloc hle, hdrift_eq]
          rw [heq]
        · dsimp only [WK]; rw [ite_eq_right hle, norm_zero]; exact norm_nonneg _
      have hU_mem : MemLp U (ENNReal.ofReal 2) P := hDb_mem.add hΔσ_mem
      have hWK_le_U : (eLpNorm (WK s) (ENNReal.ofReal 2) P).toReal ≤
          (eLpNorm U (ENNReal.ofReal 2) P).toReal :=
        ENNReal.toReal_mono hU_mem.eLpNorm_ne_top (eLpNorm_mono_ae
          (aestronglyMeasurable_eval_of_isStronglyProgressive hWK_sp.isStronglyProgressive s)
          hWK_norm_le)
      have hU_tri : (eLpNorm U (ENNReal.ofReal 2) P).toReal ≤
          (eLpNorm (fun ω ↦ ∫ u in Set.Ioo 0 (s : ℝ), K₁ (s : ℝ) u • Db u.toNNReal ω)
            (ENNReal.ofReal 2) P).toReal +
          (eLpNorm (volterraStochIntegralOn hW K₂ Δσ 0 (s : ℝ))
            (ENNReal.ofReal 2) P).toReal := by
        rw [← ENNReal.toReal_add hDb_mem.eLpNorm_ne_top hΔσ_mem.eLpNorm_ne_top]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hDb_mem.eLpNorm_ne_top,
          hΔσ_mem.eLpNorm_ne_top⟩) (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2))
      have hWKu_mem (u : ℝ≥0) : MemLp (WK u) (ENNReal.ofReal 2) P := by
        by_cases hu0 : 0 < u
        · exact memLp_iff.2 (((eLpNorm_le_of_ae_bound
            (aestronglyMeasurable_eval_of_isStronglyProgressive hWK_sp.isStronglyProgressive u)
            (.of_forall fun ω ↦ hWK_bd' u ω hu0)).trans_eq (by
              rw [measure_univ (μ := P), ENNReal.one_rpow, one_mul])).trans_lt
            ENNReal.ofReal_lt_top)
        · obtain rfl : u = 0 := not_lt.1 hu0 |> le_zero_iff.1
          exact memLp_iff.2 (by rw [eLpNorm_congr_ae hWK0]; simp)
      have hDb_lp_le (u : ℝ≥0) : (eLpNorm (Db u) (ENNReal.ofReal 2) P).toReal ≤
          L * (eLpNorm (WK u) (ENNReal.ofReal 2) P).toReal := by
        have he : eLpNorm (Db u) (ENNReal.ofReal 2) P ≤
            ENNReal.ofReal L * eLpNorm (WK u) (ENNReal.ofReal 2) P :=
          (eLpNorm_mono_ae_real (g := L • fun ω ↦ ‖WK u ω‖)
            (aestronglyMeasurable_eval_of_isStronglyProgressive hDb_sp.isStronglyProgressive u)
            (.of_forall fun ω ↦ hDb_le u ω)).trans
            ((eLpNorm_const_smul_le' (c := L)).trans_eq (by
              rw [Real.eNorm_eq_ofReal hLip.pos.le]
              exact congrArg _ (eLpNorm_norm _
                (aestronglyMeasurable_eval_of_isStronglyProgressive
                  hWK_sp.isStronglyProgressive u))))
        have hm := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hWKu_mem u).eLpNorm_ne_top) he
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLip.pos.le] at hm
      have hΔσ_lp_le (u : ℝ≥0) : (eLpNorm (Δσ u) (ENNReal.ofReal 2) P).toReal ≤
          L * (eLpNorm (WK u) (ENNReal.ofReal 2) P).toReal := by
        have hΔσ_le_wk (ω : Ω) : ‖Δσ u ω‖ ≤ L * ‖WK u ω‖ := by
          dsimp only [Δσ, WK]; split_ifs with hle
          · exact (hasLipschitzSVECoeffs_iff.mp hLip).2.2 (X u ω) (X' u ω)
          · simp only [norm_zero, mul_zero, le_refl]
        have he : eLpNorm (Δσ u) (ENNReal.ofReal 2) P ≤
            ENNReal.ofReal L * eLpNorm (WK u) (ENNReal.ofReal 2) P := by
          rw [← eLpNorm_matToL2U_comp]
          exact (eLpNorm_mono_ae_real (g := L • fun ω ↦ ‖WK u ω‖)
            (continuous_matToL2U.comp_aestronglyMeasurable
              (aestronglyMeasurable_eval_of_isStronglyProgressive hΔσ_sp.isStronglyProgressive u))
            (.of_forall fun ω ↦ hΔσ_le_wk ω)).trans
            ((eLpNorm_const_smul_le' (c := L)).trans_eq (by
              rw [Real.eNorm_eq_ofReal hLip.pos.le]
              exact congrArg _ (eLpNorm_norm _
                (aestronglyMeasurable_eval_of_isStronglyProgressive
                  hWK_sp.isStronglyProgressive u))))
        have hm := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hWKu_mem u).eLpNorm_ne_top) he
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLip.pos.le] at hm
      have hgm : Measurable g := ((measurable_eLpNorm_of_isStronglyProgressive
        hWK_sp.isStronglyProgressive _).comp measurable_real_toNNReal).ennreal_toReal
      have hg_int1 : IntegrableOn (fun u ↦ |K₁ (s : ℝ) u| * g u) (Set.Ioo 0 (s : ℝ)) volume :=
        ((memLp_one_iff_integrable.1 hK₁t).norm.mul_const ((K : ℝ) + 1)).mono'
          ((memLp_one_iff_integrable.1 hK₁t).norm.aestronglyMeasurable.mul
            hgm.aestronglyMeasurable.restrict)
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
            exact mul_le_mul_of_nonneg_left (hg_bd u ⟨hu.1.le, hu.2.le.trans hsT⟩) (abs_nonneg _))
      have hg_int2 : IntegrableOn (fun u ↦ |K₂ (s : ℝ) u| ^ 2 * g u ^ 2)
          (Set.Ioo 0 (s : ℝ)) volume := by
        have hK2s : IntegrableOn (fun u ↦ |K₂ (s : ℝ) u| ^ 2) (Set.Ioo 0 (s : ℝ)) volume := by
          simp_rw [sq_abs]; exact hK₂t.integrable_sq
        exact (hK2s.mul_const (((K : ℝ) + 1) ^ 2)).mono'
          (hK2s.aestronglyMeasurable.mul (hgm.pow_const 2).aestronglyMeasurable.restrict)
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ ENNReal.toReal_nonneg (hg_bd u ⟨hu.1.le, hu.2.le.trans hsT⟩) 2)
              (sq_nonneg _))
      have hI1 : (eLpNorm (fun ω ↦ ∫ u in Set.Ioo 0 (s : ℝ), K₁ (s : ℝ) u • Db u.toNNReal ω)
          (ENNReal.ofReal 2) P).toReal ≤ L * ∫ u in Set.Ioo 0 (s : ℝ), |K₁ (s : ℝ) u| * g u := by
        refine hDb_bd.trans ?_
        rw [← integral_const_mul]
        refine setIntegral_mono_on ?_ (hg_int1.const_mul L) measurableSet_Ioo fun u _ ↦
          (mul_le_mul_of_nonneg_left (hDb_lp_le u.toNNReal) (abs_nonneg _)).trans_eq (by ring)
        exact (hg_int1.const_mul L).mono'
          ((memLp_one_iff_integrable.1 hK₁t).norm.aestronglyMeasurable.mul
            (((measurable_eLpNorm_of_isStronglyProgressive hDb_sp.isStronglyProgressive _).comp
              measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable.restrict))
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact (mul_le_mul_of_nonneg_left (hDb_lp_le u.toNNReal) (abs_nonneg _)).trans_eq
              (by ring))
      have hI2 : (eLpNorm (volterraStochIntegralOn hW K₂ Δσ 0 (s : ℝ))
          (ENNReal.ofReal 2) P).toReal ≤
          (L * Real.sqrt (sveBdgConst 2)) *
            Real.sqrt (∫ u in Set.Ioo 0 (s : ℝ), |K₂ (s : ℝ) u| ^ 2 * g u ^ 2) := by
        refine hΔσ_bd_sl.trans ?_
        rw [mul_comm L (Real.sqrt (sveBdgConst 2)), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [← Real.sqrt_sq hLip.pos.le, ← Real.sqrt_mul (sq_nonneg L)]
        refine Real.sqrt_le_sqrt ?_
        rw [← integral_const_mul]
        have hmΔ := measurable_eLpNorm_matrix_of_isStronglyProgressive (P := P)
          hΔσ_sp.isStronglyProgressive (ENNReal.ofReal 2)
        have hK2s : IntegrableOn (fun u ↦ |K₂ (s : ℝ) u| ^ 2) (Set.Ioo 0 (s : ℝ)) volume := by
          simp_rw [sq_abs]; exact hK₂t.integrable_sq
        refine setIntegral_mono_on ?_ (hg_int2.const_mul (L ^ 2)) measurableSet_Ioo fun u _ ↦ ?_
        · exact (hg_int2.const_mul (L ^ 2)).mono'
            (hK2s.aestronglyMeasurable.mul
              (((hmΔ.comp measurable_real_toNNReal).ennreal_toReal.pow_const 2
                ).aestronglyMeasurable.restrict))
            ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
              rw [Real.norm_of_nonneg (by positivity)]
              exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg
                (hΔσ_lp_le u.toNNReal) 2) (sq_nonneg _)).trans_eq (by ring))
        · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg
            (hΔσ_lp_le u.toNNReal) 2) (sq_nonneg _)).trans_eq (by ring)
      calc g r = (eLpNorm (WK s) (ENNReal.ofReal 2) P).toReal := by dsimp [g, s]
        _ ≤ (eLpNorm U (ENNReal.ofReal 2) P).toReal := hWK_le_U
        _ ≤ L * (∫ u in Set.Ioo 0 r, |K₁ r u| * g u) +
              (L * Real.sqrt (sveBdgConst 2)) *
                Real.sqrt (∫ u in Set.Ioo 0 r, |K₂ r u| ^ 2 * g u ^ 2) := by
          rw [← hs_coe]; linarith [hU_tri, hI1, hI2]
    have hg_zero := volterra_slab_eq_zero hT hη hα hLip.pos.le
      (mul_nonneg hLip.pos.le (Real.sqrt_nonneg _)) hdiag.1.1 hdiag.2.1.1 hslice
      (B₀ := (K : ℝ) + 1) (by positivity) (fun _ ↦ ENNReal.toReal_nonneg) hg_bd hg_ineq
    have hgt0 : g (t : ℝ) = 0 := hg_zero (t : ℝ) ⟨t.coe_nonneg, ht⟩
    have hWK_t_mem : MemLp (WK t) (ENNReal.ofReal 2) P := by
      by_cases ht0 : 0 < t
      · exact memLp_iff.2 (((eLpNorm_le_of_ae_bound
          (aestronglyMeasurable_eval_of_isStronglyProgressive hWK_sp.isStronglyProgressive t)
          (.of_forall fun ω ↦ hWK_bd' t ω ht0)).trans_eq (by
            rw [measure_univ (μ := P), ENNReal.one_rpow, one_mul])).trans_lt
          ENNReal.ofReal_lt_top)
      · obtain rfl : t = 0 := not_lt.1 ht0 |> le_zero_iff.1
        exact memLp_iff.2 (by rw [eLpNorm_congr_ae hWK0]; simp)
    have he_t0 : eLpNorm (WK t) (ENNReal.ofReal 2) P = 0 := by
      dsimp only [g] at hgt0; rw [Real.toNNReal_coe] at hgt0
      exact (ENNReal.toReal_eq_zero_iff _).1 hgt0 |>.resolve_right hWK_t_mem.eLpNorm_ne_top
    have hae_t0 : WK t =ᵐ[P] 0 :=
      (eLpNorm_eq_zero_iff (by norm_num : (ENNReal.ofReal 2) ≠ 0)).1 he_t0
    filter_upwards [hae_t0] with ω hω hle
    dsimp only [WK, Pi.zero_apply] at hω; rw [ite_eq_left hle] at hω
    exact sub_eq_zero.1 hω
  rw [indist_iff_forall_ae_eq (.of_forall hXc) (.of_forall hX'c)]
  intro t
  let T : ℝ := (t : ℝ) + 1
  have hT : 0 < T := by positivity
  have htT : (t : ℝ) ≤ T := by dsimp [T]; linarith
  filter_upwards [ae_all_iff.mpr fun K : ℕ ↦ hK_all K T hT t htT] with ω hω
  obtain ⟨K, hK⟩ := (Continuous.eventually_lt_hittingAfter_compl
    (X := fun r ω' ↦ ‖X r ω'‖ + ‖X' r ω'‖) (ω := ω) (hnorm_sum_ct ω)
    (U := fun K : ℕ ↦ Set.Iio ((K : ℝ) + 1)) (fun _ ↦ isOpen_Iio)
    (fun _ _ hmn _ hx ↦ lt_of_lt_of_le hx (by gcongr)) (fun r ↦ by
      obtain ⟨K, hK⟩ := exists_nat_gt (‖X r ω‖ + ‖X' r ω‖)
      exact ⟨K, by change ‖X r ω‖ + ‖X' r ω‖ < (K : ℝ) + 1; linarith⟩) t).exists
  exact hω K (by simpa only [Set.compl_Iio] using hK.le)

end Papers.arxiv_2609_17472

end
