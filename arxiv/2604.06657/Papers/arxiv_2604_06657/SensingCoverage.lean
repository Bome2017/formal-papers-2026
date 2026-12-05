module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanxi Zhang, Mingwu Yao, Qinghai Yang, Muyu
   Mei, "Network-Wide PAoI Guarantee in CF-mMIMO Networks with S&C Coexistence: A Unified
   Framework for Spatial Partitioning Toward xURLLC", arXiv:2604.06657 (v1),
   https://arxiv.org/abs/2604.06657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06657.SensingModel
public import Papers.arxiv_2604_06657.SensingShotNoise
public import Papers.arxiv_2604_06657.FbcService
public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import PaperLib.Probability.StochasticGeometry.PlanarShotNoise
public import Mathlib.Basic.Real.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sensing Coverage Analysis and Sensory Arrival MGF Synthesis

Builds on `SensingModel`, `SensingShotNoise`, and `FbcService` to formalize for `arXiv:2604.06657v1`
(under standard Lean axioms):

- `singleApDetection_prob_mul`, `singleApDetection_prob`: conditional single-AP detection
  probability `ℙ_sg(r)` (`Eq. (9)`, Appendix B, `bare_jrnl.tex:872`, `1470–1509`).
- `networkSensingCoverage_eq_voidProb`: `Theorem 1` (`Eq. (8)`,
  `bare_jrnl.tex:865–869`, `1448–1469`) via marked Poisson thinning and void probability.
- `exists_sensingCoverage_model`, `networkSensingCoverageProb_tableDefault_mem_Ioo`,
  `networkSensingCoverageProb_tendsto_zero_of_beta_one`: joint coexistence probability space
  witness, Table I unit-interval check, and `β → 1⁻` limit (`Sec. VII-B`, `bare_jrnl.tex:1132`).
- `sensoryArrivalMgf`, `sensoryArrivalMgf_def`, `sensoryArrivalMgf_apply`,
  `sensoryArrivalMgf_eq_mgf`, `sensoryArrivalMgf_tableDefault_neg_eq`: sensory packet
  inter-arrival MGF (`Eq. (10)`, `Sec. IV-B`, `bare_jrnl.tex:880–891`).
-/

namespace Papers.arxiv_2604_06657

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Conditional single-AP detection probability `ℙ_sg(r)` (`Eq. (9)`, App. B) -/

private lemma measureReal_exp_lt_mul_add_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {h₀ I : Ω → ℝ}
    (hh₀ : HasLaw h₀ (expMeasure 1) μ) (hI_meas : AEMeasurable I μ) (hI_nn : 0 ≤ᵐ[μ] I)
    (hind : IndepFun h₀ I μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    μ.real {ω | a * (I ω + b) < h₀ ω} =
      Real.exp (-(a * b)) * ∫ ω, Real.exp (-(a * I ω)) ∂μ := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ := hh₀.isProbabilityMeasure
  let h₀' := hh₀.aemeasurable.mk h₀
  let I' := hI_meas.mk I
  have hh₀' : Measurable h₀' := hh₀.aemeasurable.measurable_mk
  have hI' : Measurable I' := hI_meas.measurable_mk
  have hh₀_ae : h₀ =ᵐ[μ] h₀' := hh₀.aemeasurable.ae_eq_mk
  have hI_ae : I =ᵐ[μ] I' := hI_meas.ae_eq_mk
  let μI : Measure ℝ := μ.map I'
  have : IsProbabilityMeasure μI :=
    (Measure.isProbabilityMeasure_map_iff hI'.aemeasurable).mpr inferInstance
  have hpair : HasLaw (fun ω ↦ (h₀' ω, I' ω)) ((expMeasure 1).prod μI) μ :=
    (hind.congr hh₀_ae hI_ae).hasLaw_prod (hh₀.congr hh₀_ae.symm)
      (hasLaw_map hI'.aemeasurable)
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | a * (p.2 + b) = p.1}
  have hE : MeasurableSet E := measurableSet_eq_fun
    (measurable_const.mul (measurable_snd.add measurable_const)) measurable_fst
  have hE_null : ((expMeasure 1).prod μI) E = 0 := by
    rw [Measure.prod_apply_symm hE]
    have hsec (y : ℝ) : (expMeasure 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' E) = 0 := by
      rw [show (fun x : ℝ ↦ (x, y)) ⁻¹' E = {a * (y + b)} by ext x; simp [E, eq_comm],
        measure_singleton]
    simp_rw [hsec]; simp
  have heq_null : μ {ω | a * (I' ω + b) = h₀' ω} = 0 := by
    rw [show {ω | a * (I' ω + b) = h₀' ω} = (fun ω ↦ (h₀' ω, I' ω)) ⁻¹' E from rfl,
      ← Measure.map_apply (hh₀'.prodMk hI') hE, hpair.map_eq, hE_null]
  have hset_ae : ({ω : Ω | a * (I ω + b) < h₀ ω} : Set Ω) =ᵐ[μ]
      {ω : Ω | a * (I ω + b) ≤ h₀ ω} := by
    have hsub1 : {ω : Ω | a * (I' ω + b) < h₀' ω} \
        {ω : Ω | a * (I' ω + b) ≤ h₀' ω} = ∅ := by
      ext ω; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and, not_not]; exact le_of_lt
    have hdiff_ae : ({ω : Ω | a * (I' ω + b) < h₀' ω} : Set Ω) =ᵐ[μ]
        {ω : Ω | a * (I' ω + b) ≤ h₀' ω} := by
      rw [ae_eq_set]
      refine ⟨by rw [hsub1, measure_empty],
        measure_mono_null (fun ω ⟨hle, hnlt⟩ ↦ le_antisymm hle (not_lt.mp hnlt)) heq_null⟩
    have hae1 : ({ω : Ω | a * (I ω + b) < h₀ ω} : Set Ω) =ᵐ[μ]
        {ω : Ω | a * (I' ω + b) < h₀' ω} := by
      filter_upwards [hh₀_ae, hI_ae] with ω h1 h2; simp [h1, h2]
    have hae2 : ({ω : Ω | a * (I' ω + b) ≤ h₀' ω} : Set Ω) =ᵐ[μ]
        {ω : Ω | a * (I ω + b) ≤ h₀ ω} := by
      filter_upwards [hh₀_ae, hI_ae] with ω h1 h2; simp [h1, h2]
    exact hae1.trans (hdiff_ae.trans hae2)
  rw [measureReal_congr hset_ae]
  exact measureReal_exp_ge_mul_add_of_indepFun hh₀ hI_meas hI_nn hind ha hb

/-- Single-AP conditional detection probability `ℙ_sg(r)` (`Eq. (9)`) in multiplicative SINR
threshold form, valid for all `0 ≤ N_s`. -/
theorem singleApDetection_prob_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {σ : Ω → ℝ}
    {P ς_t ς_r : ℝ} {N : ℕ} {lamW σ_bar δ N_s Θ lamS α : ℝ}
    (hP : 0 < P) (hςt : 0 < ς_t) (hςr : 0 < ς_r) (hN : 1 ≤ N) (hlamW : 0 < lamW)
    (hσb : 0 < σ_bar) (hδ : 0 < δ) (hNs : 0 ≤ N_s) (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi)
    (hlamS : 0 ≤ lamS) (hα : 2 < α)
    (hM : IsPoissonRandomMeasure μ M
      ((ENNReal.ofReal lamS • (volume.restrict (sensingSector Θ))).prod (expMeasure 1)))
    (hσ : HasLaw σ (expMeasure (σ_bar⁻¹)) μ)
    (hind : IndepFun σ M μ) {r : ℝ} (hr : 0 < r) :
    μ.real {ω | δ * (sectorInterference M P α ω + N_s) <
        echoPower P ς_t ς_r N lamW (σ ω) r α} =
      singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α r := by
  let _ := hM.isProbabilityMeasure
  let h₀ : Ω → ℝ := fun ω ↦ σ_bar⁻¹ * σ ω
  have hh₀ : HasLaw h₀ (expMeasure 1) μ := by
    have hmap : HasLaw (fun x : ℝ ↦ σ_bar⁻¹ * x)
        ((expMeasure (σ_bar⁻¹)).map (σ_bar⁻¹ * ·)) (expMeasure (σ_bar⁻¹)) :=
      hasLaw_map (measurable_const_mul σ_bar⁻¹).aemeasurable
    rw [expMeasure_map_const_mul (inv_pos.mpr hσb), div_self (inv_pos.mpr hσb).ne'] at hmap
    exact hmap.comp hσ
  let I : Ω → ℝ := sectorInterference M P α
  have hI_meas : Measurable I := measurable_sectorInterference hM.measurable P α
  have hI_nn : 0 ≤ᵐ[μ] I := ae_of_all _ fun ω ↦ by
    rw [show I ω = (sectorInterferenceENNReal M P α ω).toReal from sectorInterference_apply ..]
    exact ENNReal.toReal_nonneg
  let I_map : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ := fun ν ↦
    (ENNReal.ofReal P *
      ∫⁻ p, ENNReal.ofReal (max p.2 0 * boundedPathLoss α ‖p.1‖) ∂ν).toReal
  have hk : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ENNReal.ofReal (max p.2 0 * boundedPathLoss α ‖p.1‖)) :=
    ENNReal.measurable_ofReal.comp ((measurable_snd.max measurable_const).mul
      ((measurable_boundedPathLoss α).comp (continuous_norm.comp continuous_fst).measurable))
  have hI_map_meas : Measurable I_map :=
    (measurable_const.mul (Measure.measurable_lintegral hk)).ennreal_toReal
  have hI_eq : I = I_map ∘ M := by
    ext ω; simp only [I, I_map, Function.comp_apply, sectorInterference_apply,
      sectorInterferenceENNReal_apply, ennrealShotNoise_def]
  have hind_hI : IndepFun h₀ I μ := by
    rw [hI_eq]; exact hind.comp (measurable_const_mul σ_bar⁻¹) hI_map_meas
  let a : ℝ := etaSensing P ς_t ς_r N lamW δ * r ^ (2 * α) / σ_bar
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (etaSensing_pos hP hςt hςr hN hlamW hδ).le
    (Real.rpow_nonneg hr.le _)) hσb.le
  have hevent : {ω | δ * (I ω + N_s) < echoPower P ς_t ς_r N lamW (σ ω) r α} =
      {ω | a * (I ω + N_s) < h₀ ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, echoPower_apply, h₀, a, etaSensing_apply]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hden1 : 0 < (4 * Real.pi) ^ 3 * r ^ (2 * α) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hr _)
    have hden2 : 0 < P * ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2 :=
      mul_pos (mul_pos (mul_pos (mul_pos hP hςt) hςr) (sq_pos_of_pos hN0))
        (sq_pos_of_pos hlamW)
    rw [lt_div_iff₀ hden1, mul_comm (P * ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2) (σ ω),
      ← div_lt_iff₀ hden2]
    have hcoeff : δ * (4 * Real.pi) ^ 3 / (P * ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2) *
        r ^ (2 * α) / σ_bar * (I ω + N_s) =
        σ_bar⁻¹ * (δ * (I ω + N_s) * ((4 * Real.pi) ^ 3 * r ^ (2 * α)) /
          (P * ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2)) := by
      field_simp [hσb.ne', hden2.ne']
    rw [hcoeff, mul_lt_mul_iff_right₀ (inv_pos.mpr hσb)]
  rw [hevent, measureReal_exp_lt_mul_add_of_indepFun hh₀ hI_meas.aemeasurable hI_nn hind_hI
    ha hNs, integral_exp_neg_sectorInterference hP hΘ0 hΘpi hlamS hα hM ha, ← Real.exp_add,
    singleApDetectionProb_apply]
  congr 1
  have hap : a * P = rhoSensing ς_t ς_r N lamW σ_bar δ α r :=
    etaSensing_mul_rpow_div_mul_P hP.ne'
  have hab : a * N_s = rhoSensing ς_t ς_r N lamW σ_bar δ α r * N_s / P := by
    rw [← hap]; field_simp [hP.ne']
  rw [hab, hap]; ring

/-- Single-AP conditional detection probability `ℙ_sg(r)` (`Eq. (9)`) in SINR ratio form when
`0 < N_s`. -/
theorem singleApDetection_prob
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {σ : Ω → ℝ}
    {P ς_t ς_r : ℝ} {N : ℕ} {lamW σ_bar δ N_s Θ lamS α : ℝ}
    (hP : 0 < P) (hςt : 0 < ς_t) (hςr : 0 < ς_r) (hN : 1 ≤ N) (hlamW : 0 < lamW)
    (hσb : 0 < σ_bar) (hδ : 0 < δ) (hNs : 0 < N_s) (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi)
    (hlamS : 0 ≤ lamS) (hα : 2 < α)
    (hM : IsPoissonRandomMeasure μ M
      ((ENNReal.ofReal lamS • (volume.restrict (sensingSector Θ))).prod (expMeasure 1)))
    (hσ : HasLaw σ (expMeasure (σ_bar⁻¹)) μ)
    (hind : IndepFun σ M μ) {r : ℝ} (hr : 0 < r) :
    μ.real {ω | δ < echoPower P ς_t ς_r N lamW (σ ω) r α /
        (sectorInterference M P α ω + N_s)} =
      singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α r := by
  have heq : {ω | δ < echoPower P ς_t ς_r N lamW (σ ω) r α /
        (sectorInterference M P α ω + N_s)} =
      {ω | δ * (sectorInterference M P α ω + N_s) <
        echoPower P ς_t ς_r N lamW (σ ω) r α} := by
    ext ω
    have hnonneg : 0 ≤ sectorInterference M P α ω := by
      rw [sectorInterference_apply]; exact ENNReal.toReal_nonneg
    exact lt_div_iff₀ (add_pos_of_nonneg_of_pos hnonneg hNs)
  rw [heq]
  exact singleApDetection_prob_mul hP hςt hςr hN hlamW hσb hδ hNs.le hΘ0 hΘpi hlamS hα
    hM hσ hind hr

/-! ### Theorem 1 (`Eq. (8)`, App. B) via marked thinning & void prob -/

/-- Network sensing coverage probability `ℙ_cv^s` (`Theorem 1`, `Eq. (8)`)
via location-dependent marked Poisson thinning and void probability. -/
theorem networkSensingCoverage_eq_voidProb
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {P ς_t ς_r : ℝ} {N : ℕ} {lamW σ_bar δ N_s R Θ lamS α : ℝ}
    (hP : 0 < P) (hςt : 0 < ς_t) (hςr : 0 < ς_r) (hN : 1 ≤ N) (hlamW : 0 < lamW)
    (hσb : 0 < σ_bar) (hδ : 0 ≤ δ) (hNs : 0 ≤ N_s) (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi)
    (hlamS : 0 ≤ lamS) (hα : 2 < α)
    (hΦ : IsPoissonRandomMeasure μ Φ
      ((ENNReal.ofReal lamS • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1)))) :
    let Nacc : Ω → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun ω ↦ ((Φ ω).restrict
        {q | q.2 ≤ uncondDetectionProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α q.1}).map
          Prod.fst
    1 - (μ.voidProb Nacc Set.univ).toReal =
      networkSensingCoverageProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α := by
  intro Nacc
  have hNacc := (hΦ.thinning_of_prod_restrict_Icc
    (measurable_uncondDetectionProb (R := R) hςt hςr hN hlamW hσb hδ hα)
    (uncondDetectionProb_nonneg (R := R) hΘ0)
    (uncondDetectionProb_le_one (R := R) hP hςt hςr hN hlamW hσb hδ hNs hΘ0 hΘpi hlamS hα)).2.1
  rw [hNacc.voidProb_eq MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_smul_measure]
  let J : ℝ := ∫ r in Set.Ioo (0 : ℝ) R,
    r * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α r
  let f_rad : ℝ → ℝ := fun r ↦
    (Θ / Real.pi) * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α r *
      (if r ≤ R then 1 else 0)
  have huncond_eq : uncondDetectionProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ f_rad ‖x‖ := by
    ext x; rw [uncondDetectionProb_apply]
  have heq_rad : Set.EqOn (fun r : ℝ ↦ r * f_rad r)
      ((Set.Ioc 0 R).indicator
        (fun r : ℝ ↦ (Θ / Real.pi) *
          (r * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α r)))
      (Set.Ioi 0) := by
    intro r (hr : 0 < r); dsimp only [f_rad]
    split_ifs with hrR
    · rw [mul_one, Set.indicator_of_mem (show r ∈ Set.Ioc 0 R from ⟨hr, hrR⟩)]; ring
    · rw [mul_zero, mul_zero,
        Set.indicator_of_notMem (show r ∉ Set.Ioc 0 R from fun h ↦ hrR h.2)]
  have hinter : Set.Ioc (0 : ℝ) R ∩ Set.Ioi 0 = Set.Ioc 0 R := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩
  have hint_rad : IntegrableOn (fun r : ℝ ↦ r * f_rad r) (Set.Ioi 0) := by
    rw [integrableOn_congr_fun heq_rad measurableSet_Ioi,
      integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet, hinter]
    exact IntegrableOn.congr_set_ae
      ((integrableOn_Ioo_radial_singleAp hςt hςr hN hlamW hσb hδ hα).const_mul (Θ / Real.pi))
      Ioo_ae_eq_Ioc.symm
  have hint_plane : Integrable
      (uncondDetectionProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α) volume := by
    rw [huncond_eq]
    exact integrable_comp_norm_euclideanTwo.mpr (by simpa [smul_eq_mul] using hint_rad)
  have hlint :
      ∫⁻ x, ENNReal.ofReal
          (uncondDetectionProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α x) ∂volume =
        ENNReal.ofReal
          (∫ x, uncondDetectionProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α x ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hint_plane
      (ae_of_all _ (uncondDetectionProb_nonneg hΘ0))).symm
  have hint_val :
      ∫ x : EuclideanSpace ℝ (Fin 2),
          uncondDetectionProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α x = 2 * Θ * J := by
    rw [huncond_eq, integral_comp_norm_euclideanTwo f_rad, smul_eq_mul]
    have hrad_val : (∫ r in Set.Ioi (0 : ℝ), r * f_rad r) = (Θ / Real.pi) * J := by
      rw [setIntegral_congr_fun measurableSet_Ioi heq_rad,
        setIntegral_indicator measurableSet_Ioc, Set.inter_comm, hinter,
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm, integral_const_mul]
    simp only [smul_eq_mul]; rw [hrad_val]; field_simp [Real.pi_pos.ne']
  have hrhs_nn : 0 ≤ 2 * Θ * lamS * J :=
    mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hΘ0) hlamS)
      (setIntegral_nonneg measurableSet_Ioo fun r hr ↦
        mul_nonneg hr.1.le (singleApDetectionProb_pos ..).le)
  rw [hlint, hint_val, smul_eq_mul, ← ENNReal.ofReal_mul hlamS,
    show lamS * (2 * Θ * J) = 2 * Θ * lamS * J by ring,
    ENNReal.ofReal_eq_coe_nnreal hrhs_nn, ENNReal.expNeg_coe]
  change 1 - (ENNReal.ofReal (Real.exp (-(2 * Θ * lamS * J)))).toReal = _
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, networkSensingCoverageProb_apply]
  congr 2; ring

/-! ### Joint model existence, Table I witness, and `β → 1⁻` limit (Sec. VII-B item 2) -/

/-- Joint realization of the sector PPP interference measure `M`, Swerling-I target RCS `σ`
independent of `M`, and the marked thinning PPP `N` on a single probability space. -/
theorem exists_sensingCoverage_model
    {σ_bar Θ lamS : ℝ} (hσb : 0 < σ_bar) (_hΘ0 : 0 ≤ Θ) (hlamS : 0 ≤ lamS) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
      (σ : Ω → ℝ)
      (N : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)),
      IsProbabilityMeasure P ∧
      IsPoissonRandomMeasure P M
        ((ENNReal.ofReal lamS • (volume.restrict (sensingSector Θ))).prod (expMeasure 1)) ∧
      HasLaw σ (expMeasure (σ_bar⁻¹)) P ∧
      IndepFun σ M P ∧
      IsPoissonRandomMeasure P N
        ((ENNReal.ofReal lamS • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (expMeasure (σ_bar⁻¹)) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hσb)
  let _ : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let rlam : ℝ≥0 := ⟨lamS, hlamS⟩
  let Λ_sec : Measure (EuclideanSpace ℝ (Fin 2)) := rlam • (volume.restrict (sensingSector Θ))
  let Λ_full : Measure (EuclideanSpace ℝ (Fin 2)) :=
    rlam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨Ω₁, _, P₁, M₁, _, hM₁⟩ := exists_isPoissonRandomMeasure_prod Λ_sec (expMeasure 1)
  let Ω₂ : Type := ℝ
  let P₂ : Measure Ω₂ := expMeasure (σ_bar⁻¹)
  obtain ⟨Ω₃, _, P₃, N₃, _, hN₃⟩ :=
    exists_isPoissonRandomMeasure_prod Λ_full ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
  let P : Measure (Ω₁ × (Ω₂ × Ω₃)) := P₁.prod (P₂.prod P₃)
  let M : Ω₁ × (Ω₂ × Ω₃) → Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := M₁ ∘ Prod.fst
  let σ : Ω₁ × (Ω₂ × Ω₃) → ℝ := fun ω ↦ ω.2.1
  let N : Ω₁ × (Ω₂ × Ω₃) → Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := N₃ ∘ (Prod.snd ∘ Prod.snd)
  refine ⟨Ω₁ × (Ω₂ × Ω₃), inferInstance, P, M, σ, N, inferInstance, ?_, ?_, ?_, ?_⟩
  · have hlaw : IdentDistrib M₁ M P₁ P :=
      ⟨hM₁.measurable.aemeasurable, (hM₁.measurable.comp measurable_fst).aemeasurable, by
        rw [← Measure.map_map hM₁.measurable measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul]⟩
    have hres := hM₁.of_identDistrib (hM₁.measurable.comp measurable_fst) hlaw
    rwa [ENNReal.ofReal_eq_coe_nnreal hlamS, Measure.coe_nnreal_smul]
  · refine ⟨(measurable_fst.comp measurable_snd).aemeasurable, ?_⟩
    change P.map (Prod.fst ∘ Prod.snd) = expMeasure (σ_bar⁻¹)
    rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  · exact (ProbabilityTheory.indepFun_prod hM₁.measurable measurable_fst).symm
  · have hN_meas : Measurable N := hN₃.measurable.comp (measurable_snd.comp measurable_snd)
    have hlaw : IdentDistrib N₃ N P₃ P :=
      ⟨hN₃.measurable.aemeasurable, hN_meas.aemeasurable, by
        rw [← Measure.map_map hN₃.measurable (measurable_snd.comp measurable_snd),
          ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]⟩
    have hres := hN₃.of_identDistrib hN_meas hlaw
    rwa [ENNReal.ofReal_eq_coe_nnreal hlamS, Measure.coe_nnreal_smul]

/-- Non-vacuity check on the Table I baseline numerical tuple: `0 < ℙ_cv^s < 1`. -/
theorem networkSensingCoverageProb_tableDefault_mem_Ioo :
    0 < networkSensingCoverageProb 1 100 100 10 (1 / 100) 100 (1 / 10) (1 / 10 ^ 13)
        500 Real.pi (7 / 10 ^ 5) (21 / 10) ∧
      networkSensingCoverageProb 1 100 100 10 (1 / 100) 100 (1 / 10) (1 / 10 ^ 13)
        500 Real.pi (7 / 10 ^ 5) (21 / 10) < 1 := by
  let J : ℝ := ∫ r in Set.Ioo (0 : ℝ) 500,
    r * singleApDetectionProb 1 100 100 10 (1 / 100) 100 (1 / 10) (1 / 10 ^ 13)
      Real.pi (7 / 10 ^ 5) (21 / 10) r
  have hint_pos : 0 < J := by
    dsimp only [J]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 500)]
    have hcont : ContinuousOn (fun r : ℝ ↦ r * singleApDetectionProb 1 100 100 10 (1 / 100)
        100 (1 / 10) (1 / 10 ^ 13) Real.pi (7 / 10 ^ 5) (21 / 10) (max r 0)) (Set.Icc 0 500) :=
      (continuous_id.mul (continuous_singleApDetectionProb_max (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).continuousOn
    have hpos_val : 0 < ∫ r in (0 : ℝ)..500, r * singleApDetectionProb 1 100 100 10 (1 / 100)
        100 (1 / 10) (1 / 10 ^ 13) Real.pi (7 / 10 ^ 5) (21 / 10) (max r 0) :=
      intervalIntegral.integral_pos (by norm_num) hcont
        (fun r hr ↦ mul_nonneg hr.1.le (singleApDetectionProb_pos ..).le)
        ⟨1, ⟨by norm_num, by norm_num⟩, mul_pos one_pos (singleApDetectionProb_pos ..)⟩
    refine hpos_val.trans_eq (intervalIntegral.integral_congr fun r hr ↦ ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 500)] at hr; rw [max_eq_left hr.1]
  have hprod_pos : 0 < 2 * Real.pi * (7 / 10 ^ 5 : ℝ) * J :=
    mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) (by norm_num)) hint_pos
  rw [networkSensingCoverageProb_apply]
  change 0 < 1 - Real.exp (-2 * Real.pi * (7 / 10 ^ 5 : ℝ) * J) ∧
    1 - Real.exp (-2 * Real.pi * (7 / 10 ^ 5 : ℝ) * J) < 1
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), sub_lt_self _ (Real.exp_pos _)⟩

/-- Sensing-vanishing limit as the partitioning factor `β → 1⁻` (so `λ_s = (1 - β) * λ → 0⁺`,
Section VII-B item 2). -/
theorem networkSensingCoverageProb_tendsto_zero_of_beta_one
    {P ς_t ς_r : ℝ} {N : ℕ} {lamW σ_bar δ N_s R Θ α : ℝ}
    (hP : 0 < P) (hςt : 0 < ς_t) (hςr : 0 < ς_r) (hN : 1 ≤ N) (hlamW : 0 < lamW)
    (hσb : 0 < σ_bar) (hδ : 0 ≤ δ) (hNs : 0 ≤ N_s) (hR : 0 ≤ R) (hΘ0 : 0 ≤ Θ)
    (hα : 2 < α) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun β : Set.Icc (0 : ℝ) 1 ↦
        networkSensingCoverageProb P ς_t ς_r N lamW σ_bar δ N_s R Θ ((1 - β.1) * lam) α)
      (nhds ⟨1, zero_le_one, le_rfl⟩) (nhds 0) := by
  let J : Set.Icc (0 : ℝ) 1 → ℝ := fun β ↦
    ∫ r in Set.Ioo (0 : ℝ) R,
      r * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ ((1 - β.1) * lam) α r
  have hJ_bound (β : Set.Icc (0 : ℝ) 1) : 0 ≤ J β ∧ J β ≤ (1 / 2 : ℝ) * R ^ 2 := by
    have hlamS : 0 ≤ (1 - β.1) * lam := mul_nonneg (sub_nonneg.mpr β.2.2) hlam
    refine ⟨setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg hr.1.le (singleApDetectionProb_pos ..).le, ?_⟩
    have hle := setIntegral_mono_on
      (integrableOn_Ioo_radial_singleAp (R := R) hςt hςr hN hlamW hσb hδ hα)
      ((continuous_id.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
      measurableSet_Ioo fun r hr ↦ mul_le_of_le_one_right hr.1.le
        (singleApDetectionProb_le_one hP hςt hςr hN hlamW hσb hδ hNs hΘ0 hlamS hα hr.1.le)
    have hid_val : ∫ r in Set.Ioo (0 : ℝ) R, r = (1 / 2 : ℝ) * R ^ 2 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR, integral_id]
      ring
    exact hle.trans_eq hid_val
  have hlam_tend : Tendsto (fun β : Set.Icc (0 : ℝ) 1 ↦ (1 - β.1) * lam)
      (nhds ⟨1, zero_le_one, le_rfl⟩) (nhds 0) := by
    have hsub : Tendsto (fun β : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ) - β.1)
        (nhds ⟨1, zero_le_one, le_rfl⟩) (nhds ((1 : ℝ) - 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub continuous_subtype_val.continuousAt.tendsto
    simpa using hsub.mul_const lam
  have hexp_arg_tend : Tendsto (fun β : Set.Icc (0 : ℝ) 1 ↦
      -2 * Θ * ((1 - β.1) * lam) * J β) (nhds ⟨1, zero_le_one, le_rfl⟩) (nhds 0) := by
    have hlow : Tendsto (fun β : Set.Icc (0 : ℝ) 1 ↦
        -(2 * Θ * ((1 / 2 : ℝ) * R ^ 2)) * ((1 - β.1) * lam))
        (nhds ⟨1, zero_le_one, le_rfl⟩) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := -(2 * Θ * ((1 / 2 : ℝ) * R ^ 2)))).mul hlam_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun β ↦ ?_) (fun β ↦ ?_)
    · have hmul : 2 * Θ * ((1 - β.1) * lam) * J β ≤
          2 * Θ * ((1 - β.1) * lam) * ((1 / 2 : ℝ) * R ^ 2) :=
        mul_le_mul_of_nonneg_left (hJ_bound β).2
          (mul_nonneg (mul_nonneg two_pos.le hΘ0) (mul_nonneg (sub_nonneg.mpr β.2.2) hlam))
      linarith
    · have hnn : 0 ≤ 2 * Θ * ((1 - β.1) * lam) * J β :=
        mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hΘ0)
          (mul_nonneg (sub_nonneg.mpr β.2.2) hlam)) (hJ_bound β).1
      linarith
  have heq_fun : (fun β : Set.Icc (0 : ℝ) 1 ↦
      networkSensingCoverageProb P ς_t ς_r N lamW σ_bar δ N_s R Θ ((1 - β.1) * lam) α) =
      fun β : Set.Icc (0 : ℝ) 1 ↦ 1 - Real.exp (-2 * Θ * ((1 - β.1) * lam) * J β) := by
    ext β; simp [networkSensingCoverageProb_apply, J]
  rw [heq_fun]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg_tend)

/-! ### Section IV-B Synthesis: Sensory Packet Inter-Arrival Time MGF (`Eq. (10)`) -/

/-- Sensory packet inter-arrival time MGF `M_{T^A}(θ)` expressed directly in terms of the network
sensing coverage probability `ℙ_cv^s` (`Eq. (10)`). -/
def sensoryArrivalMgf (P ς_t ς_r : ℝ) (N : ℕ)
    (lamW σ_bar δ N_s R Θ lamS α T_s θ : ℝ) : ℝ :=
  ((Real.exp (-(θ * T_s)) - 1) *
    (networkSensingCoverageProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α)⁻¹ + 1)⁻¹

/-- Definitional equation for `sensoryArrivalMgf`. -/
theorem sensoryArrivalMgf_def :
    sensoryArrivalMgf = fun (P ς_t ς_r : ℝ) (N : ℕ)
        (lamW σ_bar δ N_s R Θ lamS α T_s θ : ℝ) ↦
      ((Real.exp (-(θ * T_s)) - 1) *
        (networkSensingCoverageProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α)⁻¹ + 1)⁻¹ := by
  rfl

/-- Pointwise evaluation of `sensoryArrivalMgf`. -/
@[simp]
theorem sensoryArrivalMgf_apply (P ς_t ς_r : ℝ) (N : ℕ)
    (lamW σ_bar δ N_s R Θ lamS α T_s θ : ℝ) :
    sensoryArrivalMgf P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α T_s θ =
      ((Real.exp (-(θ * T_s)) - 1) *
        (networkSensingCoverageProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α)⁻¹ + 1)⁻¹ := by
  rfl

/-- For a geometrically distributed scan count `ι ~ Geom(ℙ_cv^s)` with scan interval `T_s`,
whenever `(1 - ℙ_cv^s) * exp(θ * T_s) < 1`, the inter-arrival MGF equals `sensoryArrivalMgf`. -/
theorem sensoryArrivalMgf_eq_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Ω → ℕ}
    {P ς_t ς_r : ℝ} {N : ℕ} {lamW σ_bar δ N_s R Θ lamS α : ℝ}
    (hp0 : 0 < networkSensingCoverageProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α)
    (hp1 : networkSensingCoverageProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α ≤ 1)
    (hι : HasLaw ι (shiftedGeometricMeasure
      ⟨networkSensingCoverageProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α, hp0.le, hp1⟩) μ)
    {T_s θ : ℝ}
    (hconv : (1 - networkSensingCoverageProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α) *
      Real.exp (θ * T_s) < 1) :
    mgf (fun ω ↦ (ι ω : ℝ) * T_s) μ θ =
      sensoryArrivalMgf P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α T_s θ := by
  rw [sensoryArrivalMgf_apply]
  exact shiftedGeometric_mgf_eq_inv (p :=
    ⟨networkSensingCoverageProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α, hp0.le, hp1⟩)
    hp0 hι hconv

/-- Non-vacuity check on the Table I baseline configuration at `θ < 0`: `sensoryArrivalMgf`
agrees with the geometric MGF on `shiftedGeometricMeasure`. -/
theorem sensoryArrivalMgf_tableDefault_neg_eq {T_s θ : ℝ} (hT : 0 < T_s) (hθ : θ < 0) :
    let p : unitInterval :=
      ⟨networkSensingCoverageProb 1 100 100 10 (1 / 100) 100 (1 / 10) (1 / 10 ^ 13)
        500 Real.pi (7 / 10 ^ 5) (21 / 10),
        networkSensingCoverageProb_tableDefault_mem_Ioo.1.le,
        networkSensingCoverageProb_tableDefault_mem_Ioo.2.le⟩
    mgf (fun n : ℕ ↦ (n : ℝ) * T_s) (shiftedGeometricMeasure p) θ =
      sensoryArrivalMgf 1 100 100 10 (1 / 100) 100 (1 / 10) (1 / 10 ^ 13)
        500 Real.pi (7 / 10 ^ 5) (21 / 10) T_s θ := by
  intro p
  have hmem := networkSensingCoverageProb_tableDefault_mem_Ioo
  set q := networkSensingCoverageProb 1 100 100 10 (1 / 100) 100 (1 / 10) (1 / 10 ^ 13)
    500 Real.pi (7 / 10 ^ 5) (21 / 10)
  have hconv : (1 - q) * Real.exp (θ * T_s) < 1 := by
    have hexp : Real.exp (θ * T_s) < 1 := by
      rw [Real.exp_lt_one_iff]; exact mul_neg_of_neg_of_pos hθ hT
    calc (1 - q) * Real.exp (θ * T_s) ≤ (1 - q) * 1 :=
        mul_le_mul_of_nonneg_left hexp.le (sub_nonneg.mpr hmem.2.le)
      _ < 1 := by linarith [hmem.1]
  exact sensoryArrivalMgf_eq_mgf hmem.1 hmem.2.le ⟨aemeasurable_id, Measure.map_id⟩ hconv

end

end

end Papers.arxiv_2604_06657
