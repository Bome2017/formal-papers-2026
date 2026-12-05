module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harris K. Armeniakos, Petros S. Bithas,
   Athanasios G. Kanatas, Harpreet S. Dhillon, "Joint Communication and Sensing in Aerial
   Corridors: A Novel Stochastic Geometry Framework", arXiv:2610.01359 (v1),
   https://arxiv.org/abs/2610.01359. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2610_01359.InterferenceLaplace

import PaperLib.Probability.Distributions.GammaLaplaceTail
import PaperLib.Probability.Distributions.RayleighFading.Erlang
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Conditional and Joint JCAS Coverage Probabilities

Formalizes Proposition 1 (Eq. 6), Proposition 2 (Eq. 8), Theorem 1 (Eqs. 9–10), the marginal
coverage Remark (`main_v2.tex:299`), and a Section IV non-vacuity witness (`main_v2.tex:304`),
verified under standard Lean axioms.

## Source correspondence
* Sec. III Prop. 1 (`main_v2.tex:248-255`, Eq. 6): `condSensingCoverageIntegrand`,
  `condSensingCoverageFormula`, `prob_sensingSIRGiven_gt_eq`, `prob_sensingSIRGiven_ge_eq`,
  `prob_sensingSIRGiven_gt_eq_ge`.
* Sec. III Prop. 2 (`main_v2.tex:271-275`, Eq. 8): `condCommCoverageFormula`,
  `prob_commSIRGiven_gt_eq`, `prob_commSIRGiven_ge_eq`, `prob_commSIRGiven_gt_eq_ge`.
* Sec. III Thm. 1 & Remark (`main_v2.tex:280-299`, Eqs. 9-10): `jcasCoverageProb_eq_expectation`,
  `jcasCoverageProb_eq_ge`, `jcasCoverageProb_eq_integral`, `jcasCoverageProb_eq_integral_raw`,
  `marginal_commCoverageProb_eq`, `marginal_sensingCoverageProb_eq`.
* Sec. IV (`main_v2.tex:304`): `exists_jcas_network_witness`.

## Formalization Notes
* `main_v2.tex:271` prose misprints `\mathcal{P}_s(\theta_s|\mathbf{p}_0)` for
  `\mathcal{P}_c(\theta_c|\mathbf{p}_0)` in Eq. (8).
* Definition 1 (`main_v2.tex:215`) uses strict `>` thresholds while Eq. (10) (`main_v2.tex:290`)
  uses `≥`; both agree almost surely (`jcasCoverageProb_eq_ge`, `prob_sensingSIRGiven_gt_eq_ge`).
-/

public section

namespace Papers.arxiv_2610_01359

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Conditional Coverage Probability Formulas (Eqs. 6 & 8) -/

/-- Integrand of conditional sensing coverage `P_s(θ_s | p_0)` in Eq. (6) (`main_v2.tex:251`). -/
def condSensingCoverageIntegrand (L R α θ3dB φ3dB gMaxDB sla σBar : ℝ) (N m : ℕ)
    (θs θ₀ φ₀ r₀ σ₀ : ℝ) : ℝ :=
  let s₀ := (m : ℝ) * θs / (σ₀ * gMaxLinear gMaxDB ^ 2 * pathLoss α r₀ ^ 2)
  (∑ k ∈ Finset.range m, ((-((m : ℝ) * θs)) ^ k /
    ((σ₀ * gMaxLinear gMaxDB ^ 2 * pathLoss α r₀ ^ 2) ^ k * (k.factorial : ℝ))) *
    iteratedDeriv k (condLaplaceSensingFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θ₀ φ₀) s₀) *
    rcsPDF σBar σ₀

theorem condSensingCoverageIntegrand_def (L R α θ3dB φ3dB gMaxDB sla σBar : ℝ) (N m : ℕ)
    (θs θ₀ φ₀ r₀ σ₀ : ℝ) :
    condSensingCoverageIntegrand L R α θ3dB φ3dB gMaxDB sla σBar N m θs θ₀ φ₀ r₀ σ₀ =
      let s₀ := (m : ℝ) * θs / (σ₀ * gMaxLinear gMaxDB ^ 2 * pathLoss α r₀ ^ 2)
      (∑ k ∈ Finset.range m, ((-((m : ℝ) * θs)) ^ k /
        ((σ₀ * gMaxLinear gMaxDB ^ 2 * pathLoss α r₀ ^ 2) ^ k * (k.factorial : ℝ))) *
        iteratedDeriv k (condLaplaceSensingFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θ₀ φ₀)
          s₀) * rcsPDF σBar σ₀ := by simp only [condSensingCoverageIntegrand]

/-- Conditional sensing coverage probability `P_s(θ_s | p_0)` in Eq. (6) (`main_v2.tex:251`). -/
def condSensingCoverageFormula (L R α θ3dB φ3dB gMaxDB sla σBar : ℝ) (N m : ℕ)
    (θs θ₀ φ₀ r₀ : ℝ) : ℝ :=
  ∫ σ₀ in Set.Ioi (0 : ℝ),
    condSensingCoverageIntegrand L R α θ3dB φ3dB gMaxDB sla σBar N m θs θ₀ φ₀ r₀ σ₀

theorem condSensingCoverageFormula_def (L R α θ3dB φ3dB gMaxDB sla σBar : ℝ) (N m : ℕ)
    (θs θ₀ φ₀ r₀ : ℝ) :
    condSensingCoverageFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θs θ₀ φ₀ r₀ =
      ∫ σ₀ in Set.Ioi (0 : ℝ), condSensingCoverageIntegrand L R α θ3dB φ3dB gMaxDB sla σBar
        N m θs θ₀ φ₀ r₀ σ₀ := by simp only [condSensingCoverageFormula]

/-- Conditional communication coverage probability `P_c(θ_c | p_0)` in Eq. (8)
(`main_v2.tex:273`). Note: `main_v2.tex:271` misprints `\mathcal{P}_s(\theta_s|\mathbf{p}_0)`
for `\mathcal{P}_c(\theta_c|\mathbf{p}_0)`. -/
def condCommCoverageFormula (L R α θ3dB φ3dB gMaxDB sla : ℝ) (N m : ℕ)
    (θc θ₀ φ₀ r₀ : ℝ) : ℝ :=
  let s₀ := (m : ℝ) * θc / (gMaxLinear gMaxDB * pathLoss α r₀)
  ∑ k ∈ Finset.range m, ((-((m : ℝ) * θc)) ^ k /
    ((gMaxLinear gMaxDB * pathLoss α r₀) ^ k * (k.factorial : ℝ))) *
    iteratedDeriv k (condLaplaceCommFormula L R α θ3dB φ3dB gMaxDB sla N m θ₀ φ₀) s₀

theorem condCommCoverageFormula_def (L R α θ3dB φ3dB gMaxDB sla : ℝ) (N m : ℕ)
    (θc θ₀ φ₀ r₀ : ℝ) :
    condCommCoverageFormula L R α θ3dB φ3dB gMaxDB sla N m θc θ₀ φ₀ r₀ =
      let s₀ := (m : ℝ) * θc / (gMaxLinear gMaxDB * pathLoss α r₀)
      ∑ k ∈ Finset.range m, ((-((m : ℝ) * θc)) ^ k /
        ((gMaxLinear gMaxDB * pathLoss α r₀) ^ k * (k.factorial : ℝ))) *
        iteratedDeriv k (condLaplaceCommFormula L R α θ3dB φ3dB gMaxDB sla N m θ₀ φ₀) s₀ := by
  simp only [condCommCoverageFormula]

/-! ### 2. Private Measurability, Positivity, Fubini, and Conditional Helpers -/

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private def sirCmp (strict : Bool) (a b : ℝ) : Prop := if strict then a < b else a ≤ b

private lemma measurableSet_sirCmp {α : Type*} [MeasurableSpace α] (strict : Bool) {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | sirCmp strict (f x) (g x)} := by
  cases strict <;> [exact measurableSet_le hf hg; exact measurableSet_lt hf hg]

private lemma measurable_gain_pair_cov (θ3dB φ3dB gMaxDB sla : ℝ) :
    Measurable fun p : E3 × E3 ↦
      antennaGain3GPP (sphPolar p.1) (sphPolar p.2) (sphAzimuth p.1) (sphAzimuth p.2)
        θ3dB φ3dB gMaxDB sla :=
  (measurable_antennaGain3GPP _ _ _ _).comp ((measurable_sphPolar.comp measurable_fst).prodMk
    ((measurable_sphPolar.comp measurable_snd).prodMk ((measurable_sphAzimuth.comp
      measurable_fst).prodMk (measurable_sphAzimuth.comp measurable_snd))))

private def commInterfMap (α θ3dB φ3dB gMaxDB sla : ℝ) (N : ℕ)
    (q : E3 × (Fin (N - 1) → E3 × ℝ)) : ℝ :=
  ∑ i : Fin (N - 1), antennaGain3GPP (sphPolar (q.2 i).1) (sphPolar q.1) (sphAzimuth (q.2 i).1)
    (sphAzimuth q.1) θ3dB φ3dB gMaxDB sla * (q.2 i).2 * pathLoss α ‖(q.2 i).1‖

private lemma measurable_commInterfMap (α θ3dB φ3dB gMaxDB sla : ℝ) (N : ℕ) :
    Measurable (commInterfMap α θ3dB φ3dB gMaxDB sla N) :=
  Finset.measurable_sum _ fun i _ ↦
    let hz : Measurable fun q : E3 × (Fin (N - 1) → E3 × ℝ) ↦ q.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    (((measurable_gain_pair_cov _ _ _ _).comp ((measurable_fst.comp hz).prodMk
      measurable_fst)).mul (measurable_snd.comp hz)).mul
      ((measurable_pathLoss α).comp (measurable_norm.comp (measurable_fst.comp hz)))

private def sensingClutterMap (α θ3dB φ3dB gMaxDB sla : ℝ) (N : ℕ)
    (q : E3 × (Fin (N - 1) → E3 × ℝ × ℝ)) : ℝ :=
  ∑ i : Fin (N - 1), antennaGain3GPP (sphPolar (q.2 i).1) (sphPolar q.1) (sphAzimuth (q.2 i).1)
    (sphAzimuth q.1) θ3dB φ3dB gMaxDB sla ^ 2 * (q.2 i).2.1 * (q.2 i).2.2 *
    pathLoss α ‖(q.2 i).1‖ ^ 2

private lemma measurable_sensingClutterMap (α θ3dB φ3dB gMaxDB sla : ℝ) (N : ℕ) :
    Measurable (sensingClutterMap α θ3dB φ3dB gMaxDB sla N) :=
  Finset.measurable_sum _ fun i _ ↦
    let hz : Measurable fun q : E3 × (Fin (N - 1) → E3 × ℝ × ℝ) ↦ q.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    ((((measurable_gain_pair_cov _ _ _ _).comp ((measurable_fst.comp hz).prodMk
      measurable_fst)).pow_const 2).mul (measurable_fst.comp (measurable_snd.comp hz))).mul
      (measurable_snd.comp (measurable_snd.comp hz)) |>.mul
      (((measurable_pathLoss α).comp (measurable_norm.comp (measurable_fst.comp hz))).pow_const 2)

private lemma ae_pos_commInterferenceGiven {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R : ℝ} {N m : ℕ} (hN : 2 ≤ N) (α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : E3) {wC : Fin (N - 1) → Ω → E3} {hC : Fin (N - 1) → Ω → ℝ}
    (hwC : ∀ i, HasLaw (wC i) (corridorUniformMeasure L R) P)
    (hhC : ∀ i, HasLaw (hC i) (gammaMeasure (m : ℝ) m) P) :
    ∀ᵐ ω ∂P, 0 < commInterferenceGiven α θ3dB φ3dB gMaxDB sla w₀ wC hC ω := by
  let i₀ : Fin (N - 1) := ⟨0, by omega⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ (hhC i).ae_iff measurableSet_Ioi.mem |>.mpr
    (TauCeti.Probability.ae_pos_gammaMeasure m m), (hwC i₀).ae_iff
    (measurableSet_singleton _).compl.mem |>.mpr (ae_ne_zero_corridorUniformMeasure L R)] with
    ω hhω hwω
  rw [commInterferenceGiven_def]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (mul_nonneg (antennaGain3GPP_pos _ _ _ _ _ _ _ _).le
    (hhω i).le) (pathLoss_nonneg α (norm_nonneg _))) ⟨i₀, Finset.mem_univ i₀, mul_pos (mul_pos
    (antennaGain3GPP_pos _ _ _ _ _ _ _ _) (hhω i₀)) (pathLoss_pos α (norm_pos_iff.mpr hwω))⟩

private lemma ae_pos_sensingClutterNormGiven {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R σBar : ℝ} {N m : ℕ} (hN : 2 ≤ N) (α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : E3) {wS : Fin (N - 1) → Ω → E3} {hS σ : Fin (N - 1) → Ω → ℝ}
    (hwS : ∀ i, HasLaw (wS i) (corridorUniformMeasure L R) P)
    (hhS : ∀ i, HasLaw (hS i) (gammaMeasure (m : ℝ) m) P)
    (hσ : ∀ i, HasLaw (σ i) (expMeasure σBar⁻¹) P) :
    ∀ᵐ ω ∂P, 0 < sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω := by
  let i₀ : Fin (N - 1) := ⟨0, by omega⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ (hhS i).ae_iff measurableSet_Ioi.mem |>.mpr
    (TauCeti.Probability.ae_pos_gammaMeasure m m), ae_all_iff.mpr fun i ↦ (hσ i).ae_iff
    measurableSet_Ioi.mem |>.mpr (TauCeti.Probability.ae_pos_expMeasure σBar⁻¹), (hwS i₀).ae_iff
    (measurableSet_singleton _).compl.mem |>.mpr (ae_ne_zero_corridorUniformMeasure L R)] with
    ω hhω hσω hwω
  rw [sensingClutterNormGiven_def]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hhω i).le)
    (hσω i).le) (sq_nonneg _)) ⟨i₀, Finset.mem_univ i₀, mul_pos (mul_pos (mul_pos
    (sq_pos_of_pos (antennaGain3GPP_pos _ _ _ _ _ _ _ _)) (hhω i₀)) (hσω i₀))
    (sq_pos_of_pos (pathLoss_pos α (norm_pos_iff.mpr hwω)))⟩

private lemma sum_deriv_mgf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {I : Ω → ℝ}
    {m : ℕ} {θ D : ℝ} {F : ℝ → ℝ} (hmgf : (fun s ↦ mgf I P (-s)) =ᶠ[𝓝 ((m : ℝ) * θ / D)] F) :
    ∑ k ∈ Finset.range m, ((-(m : ℝ) * (θ / D)) ^ k / (k.factorial : ℝ)) *
        iteratedDeriv k (fun s ↦ mgf I P (-s)) ((m : ℝ) * (θ / D)) =
      ∑ k ∈ Finset.range m, ((-((m : ℝ) * θ)) ^ k / (D ^ k * (k.factorial : ℝ))) *
        iteratedDeriv k F ((m : ℝ) * θ / D) := by
  rw [show (m : ℝ) * (θ / D) = (m : ℝ) * θ / D by ring]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hmgf.iteratedDeriv_eq k]; congr 1
  rw [show -(m : ℝ) * (θ / D) = -((m : ℝ) * θ) / D by ring, div_pow, div_div]

private lemma prod_measureReal_eq_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (α × β)} (hE : MeasurableSet E) :
    (μ.prod ν).real E = ∫ x, ν.real (Prod.mk x ⁻¹' E) ∂μ ∧
      Integrable (fun x ↦ ν.real (Prod.mk x ⁻¹' E)) μ := by
  have hg : Integrable (fun x ↦ ν.real (Prod.mk x ⁻¹' E)) μ := Integrable.of_bound
    (measurable_measure_prodMk_left hE).ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hl : (μ.prod ν) E = ENNReal.ofReal (∫ x, ν.real (Prod.mk x ⁻¹' E) ∂μ) := by
    rw [Measure.prod_apply hE]
    simp_rw [fun x ↦ (ofReal_measureReal (μ := ν) (s := Prod.mk x ⁻¹' E)).symm]
    exact (ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun _ ↦ measureReal_nonneg)).symm
  exact ⟨by rw [measureReal_def, hl, ENNReal.toReal_ofReal
    (integral_nonneg fun _ ↦ measureReal_nonneg)], hg⟩

private lemma map_prodMk_measureReal {Ω α B : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace B] {P : Measure Ω} {Z : Ω → B} (hZ : AEMeasurable Z P) {E : Set (α × B)}
    (hE : MeasurableSet E) (w : α) : (P.map Z).real (Prod.mk w ⁻¹' E) = P.real {ω | (w, Z ω) ∈ E} :=
  map_measureReal_apply_of_aemeasurable hZ (hE.preimage (measurable_const.prodMk measurable_id))

private lemma measureReal_mul_cmp_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H I : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m) {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hind : H ⟂ᵢ[P] I) (hH : HasLaw H (gammaMeasure (m : ℝ) r) P)
    (hI : AEMeasurable I P) (hI0 : 0 ≤ᵐ[P] I) (strict : Bool) :
    P.real {ω | sirCmp strict (c * I ω) (H ω)} = ∑ k ∈ Finset.range m,
      ((-r * c) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s ↦ mgf I P (-s)) (r * c) := by
  cases strict <;> [exact measureReal_mul_le_of_indepFun_gammaMeasure hm hr hc hind hH hI hI0;
    exact measureReal_mul_lt_of_indepFun_gammaMeasure hm hr hc hind hH hI hI0]

/-! ### 3. Proposition 1 & Proposition 2: Conditional Sensing and Communication CP -/

section SensingCP
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R) (hσBar : 0 < σBar) {N m : ℕ} (hm : 1 ≤ m)
  (hN : 2 ≤ N) {pₜ wl : ℝ} (hpₜ : 0 < pₜ) (hwl : 0 < wl) (α θ3dB φ3dB gMaxDB sla : ℝ)
  {θs : ℝ} (hθs : 0 < θs) {w₀ : EuclideanSpace ℝ (Fin 3)} (hw₀ : w₀ ≠ 0) {hS₀ σ₀ : Ω → ℝ}
  {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hS σ : Fin (N - 1) → Ω → ℝ}
  (hhS₀ : HasLaw hS₀ (gammaMeasure (m : ℝ) m) P) (hσ₀ : HasLaw σ₀ (expMeasure σBar⁻¹) P)
  (hwS : ∀ i, HasLaw (wS i) (corridorUniformMeasure L R) P)
  (hhS : ∀ i, HasLaw (hS i) (gammaMeasure (m : ℝ) m) P)
  (hσ : ∀ i, HasLaw (σ i) (expMeasure σBar⁻¹) P)
  (hIndσ₀ : σ₀ ⟂ᵢ[P] (fun ω ↦ (hS₀ ω, fun i ↦ (wS i ω, hS i ω, σ i ω))))
  (hIndhS₀ : hS₀ ⟂ᵢ[P] (fun ω i ↦ (wS i ω, hS i ω, σ i ω)))
  (hInd : iIndepFun (fun i ω ↦ (wS i ω, hS i ω, σ i ω)) P)
  (hIndFad : ∀ i, (fun ω ↦ (wS i ω, σ i ω)) ⟂ᵢ[P] hS i) (hIndRcs : ∀ i, wS i ⟂ᵢ[P] σ i)
include hL hR hσBar hm hN hpₜ hwl α θ3dB φ3dB gMaxDB sla hθs hw₀ hhS₀ hσ₀ hwS hhS hσ
  hIndσ₀ hIndhS₀ hInd hIndFad hIndRcs

private lemma prob_sensingSIRGiven_aux (strict : Bool) :
    P.real {ω | sirCmp strict θs
        (sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω)} =
      condSensingCoverageFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θs
        (sphPolar w₀) (sphAzimuth w₀) ‖w₀‖ := by
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hσBar)
  let I_s := sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla w₀ wS hS σ
  let Φ := fun z ↦ sensingClutterMap α θ3dB φ3dB gMaxDB sla N (w₀, z)
  have hΦ : Measurable Φ :=
    (measurable_sensingClutterMap _ _ _ _ _ _).comp (measurable_const.prodMk measurable_id)
  have hIs_eq : I_s = Φ ∘ (fun ω i ↦ (wS i ω, hS i ω, σ i ω)) :=
    funext fun ω ↦ by dsimp only [I_s, Φ]; rw [sensingClutterNormGiven_def]; rfl
  have hI_ae : AEMeasurable I_s P := hIs_eq ▸ hΦ.comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦
    (hwS i).aemeasurable.prodMk ((hhS i).aemeasurable.prodMk (hσ i).aemeasurable))
  have hInd_σHI : σ₀ ⟂ᵢ[P] (fun ω ↦ (hS₀ ω, I_s ω)) := by
    rw [show (fun ω ↦ (hS₀ ω, I_s ω)) = (fun q : ℝ × _ ↦ (q.1, Φ q.2)) ∘
      fun ω ↦ (hS₀ ω, fun i ↦ (wS i ω, hS i ω, σ i ω)) from by funext ω; simp [hIs_eq]]
    exact hIndσ₀.comp measurable_id (measurable_fst.prodMk (hΦ.comp measurable_snd))
  have hI_pos := ae_pos_sensingClutterNormGiven (σBar := σBar) hN α θ3dB φ3dB gMaxDB sla
    w₀ hwS hhS hσ
  let A : ℝ := gMaxLinear gMaxDB ^ 2 * pathLoss α ‖w₀‖ ^ 2
  have hA_pos : 0 < A := mul_pos (sq_pos_of_pos (gMaxLinear_pos gMaxDB))
    (sq_pos_of_pos (pathLoss_pos α (norm_pos_iff.mpr hw₀)))
  let Eset : Set (ℝ × ℝ × ℝ) :=
    {p | 0 < p.1} ∩ {p | sirCmp strict ((θs / (p.1 * A)) * p.2.2) p.2.1}
  have hEset : MeasurableSet Eset := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_sirCmp strict ((measurable_const.div (measurable_fst.mul measurable_const)).mul
      (measurable_snd.comp measurable_snd)) (measurable_fst.comp measurable_snd))
  have hevent : {ω | sirCmp strict θs
        (sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω)} =ᵐ[P]
      {ω | (σ₀ ω, (hS₀ ω, I_s ω)) ∈ Eset} := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hσ₀, hI_pos] with ω hσω hIω
    rw [show sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω =
      (hS₀ ω * (σ₀ ω * A)) / I_s ω from by
      rw [sensingSIRGiven_eq_div_norm (radarScale_pos hpₜ hwl)]; simp only [A]; ring]
    cases strict <;> simp only [Eset, sirCmp, Set.mem_inter_iff, Set.mem_ofPred_eq, hσω, true_and,
      le_div_iff₀ (show 0 < I_s ω from hIω), lt_div_iff₀ (show 0 < I_s ω from hIω),
      ← div_le_iff₀ (mul_pos hσω hA_pos), ← div_lt_iff₀ (mul_pos hσω hA_pos), div_mul_eq_mul_div]
  let μHI : Measure (ℝ × ℝ) := P.map (fun ω ↦ (hS₀ ω, I_s ω))
  have hHI_ae : AEMeasurable (fun ω ↦ (hS₀ ω, I_s ω)) P := hhS₀.aemeasurable.prodMk hI_ae
  have _ := (Measure.isProbabilityMeasure_map_iff hHI_ae).mpr inferInstance
  rw [measureReal_congr hevent, show P.real {ω | (σ₀ ω, (hS₀ ω, I_s ω)) ∈ Eset} =
      ((expMeasure σBar⁻¹).prod μHI).real Eset from by
      rw [(hInd_σHI.hasLaw_prod hσ₀ (hasLaw_map hHI_ae)).measureReal_eq
        (p := fun q : ℝ × ℝ × ℝ ↦ q ∈ Eset) hEset, Set.ofPred_mem_eq],
    (prod_measureReal_eq_integral (expMeasure σBar⁻¹) μHI hEset).1,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (inv_pos.mpr hσBar),
    condSensingCoverageFormula_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun σVal hσVal ↦ ?_
  have hσVal_pos : 0 < σVal := Set.mem_Ioi.mp hσVal
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [smul_eq_mul, map_prodMk_measureReal hHI_ae hEset σVal,
    show {ω | (σVal, (hS₀ ω, I_s ω)) ∈ Eset} =
      {ω | sirCmp strict ((θs / (σVal * A)) * I_s ω) (hS₀ ω)} from by
      ext ω; cases strict <;> simp [Eset, sirCmp, hσVal_pos],
    measureReal_mul_cmp_gamma hm hm_pos (div_pos hθs (mul_pos hσVal_pos hA_pos))
      (hIs_eq ▸ hIndhS₀.comp measurable_id hΦ) hhS₀ hI_ae (hI_pos.mono fun _ h ↦ h.le) strict,
    mul_comm, condSensingCoverageIntegrand_def,
    show σBar⁻¹ * Real.exp (-(σBar⁻¹ * σVal)) = rcsPDF σBar σVal from by
      rw [rcsPDF_of_nonneg σBar hσVal_pos.le]; congr 2; ring,
    show σVal * gMaxLinear gMaxDB ^ 2 * pathLoss α ‖w₀‖ ^ 2 = σVal * A by simp only [A]; ring]
  congr 1; refine sum_deriv_mgf_eq ?_
  filter_upwards [isOpen_Ioi.eventually_mem (div_pos (mul_pos hm_pos hθs)
    (mul_pos hσVal_pos hA_pos))] with s hs
  exact condLaplace_sensing_given_eq hL hR hσBar hm α θ3dB φ3dB gMaxDB sla w₀
    (Set.mem_Ioi.mp hs).le hInd hIndFad hIndRcs hwS hhS hσ

/-- Proposition 1 (`main_v2.tex:248-255`, Eq. 6): conditional sensing coverage probability
`P(SIR_s > θ_s | w_0)` equals `condSensingCoverageFormula`. -/
theorem prob_sensingSIRGiven_gt_eq :
    P.real {ω | θs < sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω} =
      condSensingCoverageFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θs
        (sphPolar w₀) (sphAzimuth w₀) ‖w₀‖ :=
  prob_sensingSIRGiven_aux hL hR hσBar hm hN hpₜ hwl α θ3dB φ3dB gMaxDB sla hθs hw₀
    hhS₀ hσ₀ hwS hhS hσ hIndσ₀ hIndhS₀ hInd hIndFad hIndRcs true

/-- Non-strict threshold variant of Proposition 1 (`main_v2.tex:251, 290`, Eq. 6). -/
theorem prob_sensingSIRGiven_ge_eq :
    P.real {ω | θs ≤ sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω} =
      condSensingCoverageFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θs
        (sphPolar w₀) (sphAzimuth w₀) ‖w₀‖ :=
  prob_sensingSIRGiven_aux hL hR hσBar hm hN hpₜ hwl α θ3dB φ3dB gMaxDB sla hθs hw₀
    hhS₀ hσ₀ hwS hhS hσ hIndσ₀ hIndhS₀ hInd hIndFad hIndRcs false

/-- Equivalence of strict (`>`) and non-strict (`≥`) conditional sensing coverage probabilities. -/
theorem prob_sensingSIRGiven_gt_eq_ge :
    P.real {ω | θs < sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω} =
      P.real {ω | θs ≤ sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω} :=
  let f := prob_sensingSIRGiven_aux hL hR hσBar hm hN hpₜ hwl α θ3dB φ3dB gMaxDB sla hθs hw₀
    hhS₀ hσ₀ hwS hhS hσ hIndσ₀ hIndhS₀ hInd hIndFad hIndRcs
  (f true).trans (f false).symm

end SensingCP

section CommCP
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {N m : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N)
  (α θ3dB φ3dB gMaxDB sla : ℝ) {θc : ℝ} (hθc : 0 < θc) {w₀ : EuclideanSpace ℝ (Fin 3)}
  (hw₀ : w₀ ≠ 0) {hC₀ : Ω → ℝ} {wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
  {hC : Fin (N - 1) → Ω → ℝ} (hhC₀ : HasLaw hC₀ (gammaMeasure (m : ℝ) m) P)
  (hwC : ∀ i, HasLaw (wC i) (corridorUniformMeasure L R) P)
  (hhC : ∀ i, HasLaw (hC i) (gammaMeasure (m : ℝ) m) P)
  (hIndC₀ : hC₀ ⟂ᵢ[P] (fun ω i ↦ (wC i ω, hC i ω)))
  (hInd : iIndepFun (fun i ω ↦ (wC i ω, hC i ω)) P) (hIndWC : ∀ i, wC i ⟂ᵢ[P] hC i)
include hL hR hm hN α θ3dB φ3dB gMaxDB sla hθc hw₀ hhC₀ hwC hhC hIndC₀ hInd hIndWC

private lemma prob_commSIRGiven_aux (strict : Bool) :
    P.real {ω | sirCmp strict θc (commSIRGiven α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω)} =
      condCommCoverageFormula L R α θ3dB φ3dB gMaxDB sla N m θc
        (sphPolar w₀) (sphAzimuth w₀) ‖w₀‖ := by
  let I_c := commInterferenceGiven α θ3dB φ3dB gMaxDB sla w₀ wC hC
  let Φ := fun z ↦ commInterfMap α θ3dB φ3dB gMaxDB sla N (w₀, z)
  have hΦ : Measurable Φ :=
    (measurable_commInterfMap _ _ _ _ _ _).comp (measurable_const.prodMk measurable_id)
  have hIc_eq : I_c = Φ ∘ (fun ω i ↦ (wC i ω, hC i ω)) :=
    funext fun ω ↦ by dsimp only [I_c, Φ]; rw [commInterferenceGiven_def]; rfl
  have hI_ae : AEMeasurable I_c P := hIc_eq ▸ hΦ.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ (hwC i).aemeasurable.prodMk (hhC i).aemeasurable)
  have hI_pos := ae_pos_commInterferenceGiven hN α θ3dB φ3dB gMaxDB sla w₀ hwC hhC
  let A : ℝ := gMaxLinear gMaxDB * pathLoss α ‖w₀‖
  have hA_pos : 0 < A := mul_pos (gMaxLinear_pos gMaxDB) (pathLoss_pos α (norm_pos_iff.mpr hw₀))
  have hevent : {ω | sirCmp strict θc (commSIRGiven α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω)} =ᵐ[P]
      {ω | sirCmp strict ((θc / A) * I_c ω) (hC₀ ω)} := by
    filter_upwards [hI_pos] with ω hIω
    rw [show commSIRGiven α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω = (A * hC₀ ω) / I_c ω from by
      rw [commSIRGiven_def, commDesiredPowerGiven_def]; simp only [A]; ring]
    cases strict <;> simp only [sirCmp, le_div_iff₀ (show 0 < I_c ω from hIω),
      lt_div_iff₀ (show 0 < I_c ω from hIω), ← div_le_iff₀' hA_pos, ← div_lt_iff₀' hA_pos,
      div_mul_eq_mul_div]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [measureReal_congr hevent, measureReal_mul_cmp_gamma hm hm_pos (div_pos hθc hA_pos)
    (hIc_eq ▸ hIndC₀.comp measurable_id hΦ) hhC₀ hI_ae (hI_pos.mono fun _ h ↦ h.le) strict,
    condCommCoverageFormula_def]
  refine sum_deriv_mgf_eq ?_
  filter_upwards [isOpen_Ioi.eventually_mem (div_pos (mul_pos hm_pos hθc) hA_pos)] with s hs
  exact condLaplace_comm_given_eq hL hR hm α θ3dB φ3dB gMaxDB sla w₀ (Set.mem_Ioi.mp hs).le
    hInd hIndWC hwC hhC

/-- Proposition 2 (`main_v2.tex:271-275`, Eq. 8): conditional communication coverage probability
`P(SIR_c > θ_c | w_0)` equals `condCommCoverageFormula`. -/
theorem prob_commSIRGiven_gt_eq :
    P.real {ω | θc < commSIRGiven α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω} =
      condCommCoverageFormula L R α θ3dB φ3dB gMaxDB sla N m θc
        (sphPolar w₀) (sphAzimuth w₀) ‖w₀‖ :=
  prob_commSIRGiven_aux hL hR hm hN α θ3dB φ3dB gMaxDB sla hθc hw₀ hhC₀ hwC hhC hIndC₀ hInd
    hIndWC true

/-- Non-strict threshold variant of Proposition 2 (`main_v2.tex:273, 290`, Eq. 8). -/
theorem prob_commSIRGiven_ge_eq :
    P.real {ω | θc ≤ commSIRGiven α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω} =
      condCommCoverageFormula L R α θ3dB φ3dB gMaxDB sla N m θc
        (sphPolar w₀) (sphAzimuth w₀) ‖w₀‖ :=
  prob_commSIRGiven_aux hL hR hm hN α θ3dB φ3dB gMaxDB sla hθc hw₀ hhC₀ hwC hhC hIndC₀ hInd
    hIndWC false

/-- Equivalence of strict (`>`) and non-strict (`≥`) conditional communication coverage
probabilities. -/
theorem prob_commSIRGiven_gt_eq_ge :
    P.real {ω | θc < commSIRGiven α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω} =
      P.real {ω | θc ≤ commSIRGiven α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω} :=
  let f := prob_commSIRGiven_aux hL hR hm hN α θ3dB φ3dB gMaxDB sla hθc hw₀ hhC₀ hwC hhC hIndC₀
    hInd hIndWC
  (f true).trans (f false).symm

end CommCP

/-! ### 4. Theorem 1 & Remark: Joint and Marginal JCAS Coverage Probabilities (Eqs. 9–10) -/

private def sirCBlockEval (α θ3dB φ3dB gMaxDB sla : ℝ) (N : ℕ)
    (p : E3 × (ℝ × (Fin (N - 1) → E3 × ℝ))) : ℝ :=
  (gMaxLinear gMaxDB * p.2.1 * pathLoss α ‖p.1‖) /
    commInterfMap α θ3dB φ3dB gMaxDB sla N (p.1, p.2.2)

private lemma sirCBlockEval_given {Ω : Type*} (α θ3dB φ3dB gMaxDB sla : ℝ) {N : ℕ}
    (w : E3) (hC₀ : Ω → ℝ) (wC : Fin (N - 1) → Ω → E3) (hC : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    sirCBlockEval α θ3dB φ3dB gMaxDB sla N (w, hC₀ ω, fun i ↦ (wC i ω, hC i ω)) =
      commSIRGiven α θ3dB φ3dB gMaxDB sla w hC₀ wC hC ω := by
  rw [commSIRGiven_def, commDesiredPowerGiven_def, commInterferenceGiven_def]; rfl

private lemma measurable_sirCBlockEval (α θ3dB φ3dB gMaxDB sla : ℝ) (N : ℕ) :
    Measurable (sirCBlockEval α θ3dB φ3dB gMaxDB sla N) :=
  ((measurable_const.mul (measurable_fst.comp measurable_snd)).mul
    ((measurable_pathLoss α).comp (measurable_norm.comp measurable_fst))).div
    ((measurable_commInterfMap α θ3dB φ3dB gMaxDB sla N).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

private def sirSBlockEval (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ) (N : ℕ)
    (p : E3 × (ℝ × ℝ × (Fin (N - 1) → E3 × ℝ × ℝ))) : ℝ :=
  (radarScale pₜ wl * gMaxLinear gMaxDB ^ 2 * p.2.1 * p.2.2.1 * pathLoss α ‖p.1‖ ^ 2) /
    (radarScale pₜ wl * sensingClutterMap α θ3dB φ3dB gMaxDB sla N (p.1, p.2.2.2))

private lemma sirSBlockEval_given {Ω : Type*} (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ) {N : ℕ}
    (w : E3) (hS₀ σ₀ : Ω → ℝ) (wS : Fin (N - 1) → Ω → E3) (hS σ : Fin (N - 1) → Ω → ℝ)
    (ω : Ω) :
    sirSBlockEval pₜ wl α θ3dB φ3dB gMaxDB sla N
        (w, hS₀ ω, σ₀ ω, fun i ↦ (wS i ω, hS i ω, σ i ω)) =
      sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w hS₀ σ₀ wS hS σ ω := by
  rw [sensingSIRGiven_def, sensingEchoPowerGiven_def, sensingClutterPowerGiven_def,
    sensingClutterNormGiven_def]; rfl

private lemma measurable_sirSBlockEval (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ) (N : ℕ) :
    Measurable (sirSBlockEval pₜ wl α θ3dB φ3dB gMaxDB sla N) :=
  (((measurable_const.mul (measurable_fst.comp measurable_snd)).mul
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).mul
      (((measurable_pathLoss α).comp (measurable_norm.comp measurable_fst)).pow_const 2)).div
    (measurable_const.mul ((measurable_sensingClutterMap α θ3dB φ3dB gMaxDB sla N).comp
      (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

private lemma integral_sph_Icc_congr_cov (rMax : ℝ → ℝ → ℝ) (f g : ℝ → ℝ → ℝ → ℝ)
    (hfg : ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ ∈ Set.Ioc (-Real.pi) Real.pi,
      ∀ r ∈ Set.Ioc 0 (rMax θ φ), f θ φ r = g θ φ r) :
    (∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (rMax θ φ), f θ φ r) =
      ∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (rMax θ φ), g θ φ r := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  refine setIntegral_congr_fun measurableSet_Ioc fun φ hφ ↦ ?_
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ hfg θ hθ φ hφ r hr

private lemma marginal_spherical_core {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    {w₀ : Ω → E3} {Z : Ω → B} (hw₀ : HasLaw w₀ (corridorUniformMeasure L R) P)
    (hZ : AEMeasurable Z P) (hInd : w₀ ⟂ᵢ[P] Z) (eval : E3 → B → ℝ)
    (heval : Measurable fun q : E3 × B ↦ eval q.1 q.2) (θ : ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (hcond : ∀ w ≠ 0, P.real {ω | θ < eval w (Z ω)} = F (sphPolar w) (sphAzimuth w) ‖w‖) :
    P.real {ω | θ < eval (w₀ ω) (Z ω)} =
      ∫ θ₀ in Set.Icc 0 Real.pi, ∫ φ₀ in Set.Icc (-Real.pi) Real.pi,
        ∫ r₀ in Set.Icc 0 (cylinderMaxRadius L R θ₀ φ₀),
          F θ₀ φ₀ r₀ * corridorSphericalPDF L R r₀ θ₀ φ₀ := by
  have _ := isProbabilityMeasure_corridorUniformMeasure hL hR
  let μ₀ := corridorUniformMeasure L R; let μZ := P.map Z
  have _ := (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  let E : Set (E3 × B) := {q | θ < eval q.1 q.2}
  have hE : MeasurableSet E := measurableSet_lt measurable_const heval
  have hmap : P.map (fun ω ↦ (w₀ ω, Z ω)) = μ₀.prod μZ := by
    simpa only [hw₀.map_eq] using hInd.map_prod_eq_prod_map_map hw₀.aemeasurable hZ
  have hprod := prod_measureReal_eq_integral μ₀ μZ hE
  dsimp only [μZ] at hprod; simp_rw [map_prodMk_measureReal hZ hE] at hprod
  rw [show P.real {ω | θ < eval (w₀ ω) (Z ω)} = (μ₀.prod μZ).real E from by
      rw [show {ω | θ < eval (w₀ ω) (Z ω)} = (fun ω ↦ (w₀ ω, Z ω)) ⁻¹' E from rfl, ← hmap,
        map_measureReal_apply_of_aemeasurable (hw₀.aemeasurable.prodMk hZ) hE],
    hprod.1, corridorUniform_integral_eq_spherical hL hR hprod.2]
  refine integral_sph_Icc_congr_cov (cylinderMaxRadius L R) _ _ fun θ₀ hθ₀ φ₀ hφ₀ r₀ hr₀ ↦ ?_
  have hceq := hcond (sphToCart r₀ θ₀ φ₀)
    (by rw [← norm_pos_iff, norm_sphToCart hr₀.1.le]; exact hr₀.1)
  rw [norm_sphToCart hr₀.1.le, sphPolar_sphToCart hr₀.1 ⟨hθ₀.1.le, hθ₀.2.le⟩,
    sphAzimuth_sphToCart hr₀.1 hθ₀ hφ₀] at hceq
  rw [smul_eq_mul, show {ω | (sphToCart r₀ θ₀ φ₀, Z ω) ∈ E} =
    {ω | θ < eval (sphToCart r₀ θ₀ φ₀) (Z ω)} from rfl, hceq, mul_comm]

private lemma aemeasurable_channels {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R σBar : ℝ} {N m : ℕ} {w₀ : Ω → E3} {wS wC : Fin (N - 1) → Ω → E3}
    {hS₀ hC₀ : Ω → ℝ} {hS hC : Fin (N - 1) → Ω → ℝ} {σ₀ : Ω → ℝ} {σ : Fin (N - 1) → Ω → ℝ}
    (hw₀ : HasLaw w₀ (corridorUniformMeasure L R) P) (hhS₀ : HasLaw hS₀ (gammaMeasure (m : ℝ) m) P)
    (hhC₀ : HasLaw hC₀ (gammaMeasure (m : ℝ) m) P) (hσ₀ : HasLaw σ₀ (expMeasure σBar⁻¹) P)
    (hwS : ∀ i, HasLaw (wS i) (corridorUniformMeasure L R) P)
    (hwC : ∀ i, HasLaw (wC i) (corridorUniformMeasure L R) P)
    (hhS : ∀ i, HasLaw (hS i) (gammaMeasure (m : ℝ) m) P)
    (hhC : ∀ i, HasLaw (hC i) (gammaMeasure (m : ℝ) m) P)
    (hσ : ∀ i, HasLaw (σ i) (expMeasure σBar⁻¹) P) :
    ∀ c : JCASChannel N, AEMeasurable (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ c) P :=
  aemeasurable_jcasChannelFamily hw₀.aemeasurable (fun i ↦ (hwS i).aemeasurable)
    (fun i ↦ (hwC i).aemeasurable) hhS₀.aemeasurable hhC₀.aemeasurable
    (fun i ↦ (hhS i).aemeasurable) (fun i ↦ (hhC i).aemeasurable) hσ₀.aemeasurable
    fun i ↦ (hσ i).aemeasurable

private lemma indepFun_trackedRCS_of_jcas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {w₀ : Ω → E3} {wS wC : Fin (N - 1) → Ω → E3}
    {hS₀ hC₀ : Ω → ℝ} {hS hC : Fin (N - 1) → Ω → ℝ} {σ₀ : Ω → ℝ} {σ : Fin (N - 1) → Ω → ℝ}
    (hfam : ∀ c : JCASChannel N, AEMeasurable (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ c) P)
    (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P) :
    σ₀ ⟂ᵢ[P] (fun ω ↦ (hS₀ ω, fun i ↦ (wS i ω, hS i ω, σ i ω))) := by
  have hX : AEMeasurable hS₀ P := hfam .trackedSensingFading
  have hY : AEMeasurable σ₀ P := hfam .trackedRCS
  have hZ : AEMeasurable (fun ω i ↦ (wS i ω, hS i ω, σ i ω)) P := aemeasurable_pi_iff.mpr fun i ↦
    (hfam (.sensingLoc i)).prodMk ((hfam (.sensingFading i)).prodMk (hfam (.sensingRCS i)))
  have hXYZ := indepFun_trackedSensing_sensingInterferers hfam hind
  have h1 : P.map (fun ω ↦ ((σ₀ ω, hS₀ ω), fun i ↦ (wS i ω, hS i ω, σ i ω))) =
      ((P.map σ₀).prod (P.map hS₀)).prod (P.map (fun ω i ↦ (wS i ω, hS i ω, σ i ω))) := by
    rw [(hXYZ.comp measurable_swap measurable_id).map_prod_eq_prod_map_map (hY.prodMk hX) hZ,
      (indepFun_trackedSensingFading_trackedRCS hind).symm.map_prod_eq_prod_map_map hY hX]
  refine (indepFun_iff_map_prod_eq_prod_map_map hY (hX.prodMk hZ)).mpr ?_
  change P.map (MeasurableEquiv.prodAssoc ∘
    fun ω ↦ ((σ₀ ω, hS₀ ω), fun i ↦ (wS i ω, hS i ω, σ i ω))) = _
  rw [← AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
      ((hY.prodMk hX).prodMk hZ), h1, Measure.prodAssoc_prod,
    (hXYZ.comp measurable_fst measurable_id).map_prod_eq_prod_map_map hX hZ]

section JCASExp
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R) {N m : ℕ}
  (pₜ wl α θ3dB φ3dB gMaxDB sla θc θs : ℝ) {w₀ : Ω → EuclideanSpace ℝ (Fin 3)}
  {wS wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hS₀ hC₀ : Ω → ℝ}
  {hS hC : Fin (N - 1) → Ω → ℝ} {σ₀ : Ω → ℝ} {σ : Fin (N - 1) → Ω → ℝ}
  (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P)
  (hw₀ : HasLaw w₀ (corridorUniformMeasure L R) P) (hhS₀ : HasLaw hS₀ (gammaMeasure (m : ℝ) m) P)
  (hhC₀ : HasLaw hC₀ (gammaMeasure (m : ℝ) m) P) (hσ₀ : HasLaw σ₀ (expMeasure σBar⁻¹) P)
  (hwS : ∀ i, HasLaw (wS i) (corridorUniformMeasure L R) P)
  (hwC : ∀ i, HasLaw (wC i) (corridorUniformMeasure L R) P)
  (hhS : ∀ i, HasLaw (hS i) (gammaMeasure (m : ℝ) m) P)
  (hhC : ∀ i, HasLaw (hC i) (gammaMeasure (m : ℝ) m) P)
  (hσ : ∀ i, HasLaw (σ i) (expMeasure σBar⁻¹) P)
include hL hR pₜ wl α θ3dB φ3dB gMaxDB sla θc θs hind hw₀ hhS₀ hhC₀ hσ₀ hwS hwC hhS hhC hσ

private lemma jcasCoverageProb_expectation_aux (strict : Bool) :
    P.real {ω | sirCmp strict θc (commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω) ∧
        sirCmp strict θs (sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω)} =
      ∫ w₀_val,
        P.real {ω | sirCmp strict θc (commSIRGiven α θ3dB φ3dB gMaxDB sla w₀_val hC₀ wC hC ω)} *
        P.real {ω | sirCmp strict θs
          (sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀_val hS₀ σ₀ wS hS σ ω)}
        ∂corridorUniformMeasure L R ∧
      Integrable (fun w₀_val ↦
        P.real {ω | sirCmp strict θc (commSIRGiven α θ3dB φ3dB gMaxDB sla w₀_val hC₀ wC hC ω)} *
        P.real {ω | sirCmp strict θs
          (sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀_val hS₀ σ₀ wS hS σ ω)})
        (corridorUniformMeasure L R) := by
  have _ := isProbabilityMeasure_corridorUniformMeasure hL hR
  have hfam_ae := aemeasurable_channels hw₀ hhS₀ hhC₀ hσ₀ hwS hwC hhS hhC hσ
  let Cblk := fun ω ↦ (hC₀ ω, fun i : Fin (N - 1) ↦ (wC i ω, hC i ω))
  let Sblk := fun ω ↦ (hS₀ ω, σ₀ ω, fun i : Fin (N - 1) ↦ (wS i ω, hS i ω, σ i ω))
  have hC_ae : AEMeasurable Cblk P := hhC₀.aemeasurable.prodMk
    (aemeasurable_pi_iff.mpr fun i ↦ (hwC i).aemeasurable.prodMk (hhC i).aemeasurable)
  have hS_ae : AEMeasurable Sblk P := hhS₀.aemeasurable.prodMk (hσ₀.aemeasurable.prodMk
    (aemeasurable_pi_iff.mpr fun i ↦ (hwS i).aemeasurable.prodMk
      ((hhS i).aemeasurable.prodMk (hσ i).aemeasurable)))
  let μ₀ := corridorUniformMeasure L R; let μC := P.map Cblk; let μS := P.map Sblk
  have _ := (Measure.isProbabilityMeasure_map_iff hC_ae).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hS_ae).mpr inferInstance
  let EC := {q | sirCmp strict θc (sirCBlockEval α θ3dB φ3dB gMaxDB sla N q)}
  let ES := {q | sirCmp strict θs (sirSBlockEval pₜ wl α θ3dB φ3dB gMaxDB sla N q)}
  have hEC : MeasurableSet EC := measurableSet_sirCmp strict measurable_const
    (measurable_sirCBlockEval α θ3dB φ3dB gMaxDB sla N)
  have hES : MeasurableSet ES := measurableSet_sirCmp strict measurable_const
    (measurable_sirSBlockEval pₜ wl α θ3dB φ3dB gMaxDB sla N)
  let E := (Prod.map id Prod.fst ⁻¹' EC) ∩ (Prod.map id Prod.snd ⁻¹' ES)
  have hE : MeasurableSet E := (hEC.preimage (measurable_id.prodMap measurable_fst)).inter
    (hES.preimage (measurable_id.prodMap measurable_snd))
  have hprod := prod_measureReal_eq_integral μ₀ (μC.prod μS) hE
  have hslice (w) : (μC.prod μS).real (Prod.mk w ⁻¹' E) =
      P.real {ω | sirCmp strict θc (commSIRGiven α θ3dB φ3dB gMaxDB sla w hC₀ wC hC ω)} *
      P.real {ω | sirCmp strict θs
        (sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w hS₀ σ₀ wS hS σ ω)} := by
    rw [measureReal_def, show Prod.mk w ⁻¹' E = (Prod.mk w ⁻¹' EC) ×ˢ (Prod.mk w ⁻¹' ES) from rfl,
      Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      map_prodMk_measureReal hC_ae hEC w, map_prodMk_measureReal hS_ae hES w]
    congr 1 <;> [congr 1; congr 1] <;> ext ω <;>
      simp only [EC, ES, Set.mem_ofPred_eq, Cblk, Sblk, sirCBlockEval_given, sirSBlockEval_given]
  simp_rw [hslice] at hprod; refine ⟨?_, hprod.2⟩
  rw [← hprod.1, show {ω | sirCmp strict θc (commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω) ∧
        sirCmp strict θs (sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω)} =
      (fun ω ↦ (w₀ ω, Cblk ω, Sblk ω)) ⁻¹' E by
      ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, E, EC, ES, Set.mem_ofPred_eq,
        Prod.map, id_eq, Cblk, Sblk, commSIR_eq_given, sensingSIR_eq_given,
        sirCBlockEval_given, sirSBlockEval_given],
    ← (by simpa only [hw₀.map_eq] using map_jcasBlocks_eq_prod hfam_ae hind :
      P.map (fun ω ↦ (w₀ ω, Cblk ω, Sblk ω)) = μ₀.prod (μC.prod μS)),
    map_measureReal_apply_of_aemeasurable (hw₀.aemeasurable.prodMk (hC_ae.prodMk hS_ae)) hE]

/-- Theorem 1 (`main_v2.tex:290-295`, Eq. 10): joint JCAS coverage probability equals the
spatial expectation over `w₀` of the product of conditional communication and sensing CP. -/
theorem jcasCoverageProb_eq_expectation :
    jcasCoverageProb P (commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC)
        (sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ) θc θs =
      ∫ w₀_val,
        P.real {ω | θc < commSIRGiven α θ3dB φ3dB gMaxDB sla w₀_val hC₀ wC hC ω} *
        P.real {ω | θs < sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀_val hS₀ σ₀ wS hS σ ω}
        ∂corridorUniformMeasure L R := by
  rw [jcasCoverageProb_def]
  exact (jcasCoverageProb_expectation_aux hL hR pₜ wl α θ3dB φ3dB gMaxDB sla θc θs hind hw₀ hhS₀
    hhC₀ hσ₀ hwS hwC hhS hhC hσ true).1

end JCASExp

section JCASCP
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R) (hσBar : 0 < σBar) {N m : ℕ} (hm : 1 ≤ m)
  (hN : 2 ≤ N) {pₜ wl : ℝ} (hpₜ : 0 < pₜ) (hwl : 0 < wl) (α θ3dB φ3dB gMaxDB sla : ℝ)
  {θc θs : ℝ} (hθc : 0 < θc) (hθs : 0 < θs) {w₀ : Ω → EuclideanSpace ℝ (Fin 3)}
  {wS wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hS₀ hC₀ : Ω → ℝ}
  {hS hC : Fin (N - 1) → Ω → ℝ} {σ₀ : Ω → ℝ} {σ : Fin (N - 1) → Ω → ℝ}
  (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P)
  (hw₀ : HasLaw w₀ (corridorUniformMeasure L R) P) (hhS₀ : HasLaw hS₀ (gammaMeasure (m : ℝ) m) P)
  (hhC₀ : HasLaw hC₀ (gammaMeasure (m : ℝ) m) P) (hσ₀ : HasLaw σ₀ (expMeasure σBar⁻¹) P)
  (hwS : ∀ i, HasLaw (wS i) (corridorUniformMeasure L R) P)
  (hwC : ∀ i, HasLaw (wC i) (corridorUniformMeasure L R) P)
  (hhS : ∀ i, HasLaw (hS i) (gammaMeasure (m : ℝ) m) P)
  (hhC : ∀ i, HasLaw (hC i) (gammaMeasure (m : ℝ) m) P)
  (hσ : ∀ i, HasLaw (σ i) (expMeasure σBar⁻¹) P)
include hL hR hσBar hm hN hpₜ hwl α θ3dB φ3dB gMaxDB sla hθc hθs hind hw₀ hhS₀ hhC₀ hσ₀ hwS hwC
  hhS hhC hσ

private lemma jcasCoverageProb_eq_spherical_aux (rMax : ℝ → ℝ → ℝ)
    (hsph : ∀ f : E3 → ℝ, Integrable f (corridorUniformMeasure L R) →
      ∫ w, f w ∂corridorUniformMeasure L R = ∫ θ in Set.Icc 0 Real.pi,
        ∫ φ in Set.Icc (-Real.pi) Real.pi,
          ∫ r in Set.Icc 0 (rMax θ φ), corridorSphericalPDF L R r θ φ • f (sphToCart r θ φ)) :
    jcasCoverageProb P (commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC)
        (sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ) θc θs =
      ∫ θ₀ in Set.Icc 0 Real.pi, ∫ φ₀ in Set.Icc (-Real.pi) Real.pi,
        ∫ r₀ in Set.Icc 0 (rMax θ₀ φ₀),
          condCommCoverageFormula L R α θ3dB φ3dB gMaxDB sla N m θc θ₀ φ₀ r₀ *
            condSensingCoverageFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θs θ₀ φ₀ r₀ *
            corridorSphericalPDF L R r₀ θ₀ φ₀ := by
  have hae := aemeasurable_channels hw₀ hhS₀ hhC₀ hσ₀ hwS hwC hhS hhC hσ
  have haux := jcasCoverageProb_expectation_aux hL hR pₜ wl α θ3dB φ3dB gMaxDB sla θc θs hind hw₀
    hhS₀ hhC₀ hσ₀ hwS hwC hhS hhC hσ true
  simp only [sirCmp, ↓reduceIte] at haux; rw [jcasCoverageProb_def, haux.1, hsph _ haux.2]
  refine integral_sph_Icc_congr_cov rMax _ _ fun θ₀ hθ₀ φ₀ hφ₀ r₀ hr₀ ↦ ?_
  have hw_ne : sphToCart r₀ θ₀ φ₀ ≠ 0 :=
    by rw [← norm_pos_iff, norm_sphToCart hr₀.1.le]; exact hr₀.1
  have hC_eq := prob_commSIRGiven_gt_eq hL hR hm hN α θ3dB φ3dB gMaxDB sla hθc hw_ne hhC₀ hwC hhC
    (indepFun_trackedComm_commInterferers hae hind) (iIndepFun_commInterferers hae hind)
    (indepFun_commLoc_commFading hind)
  have hS_eq := prob_sensingSIRGiven_gt_eq hL hR hσBar hm hN hpₜ hwl α θ3dB φ3dB gMaxDB sla hθs
    hw_ne hhS₀ hσ₀ hwS hhS hσ (indepFun_trackedRCS_of_jcas hae hind)
    ((indepFun_trackedSensing_sensingInterferers hae hind).comp measurable_fst measurable_id)
    (iIndepFun_sensingInterferers hae hind) (indepFun_sensingLoc_rcs_sensingFading hae hind)
    (indepFun_sensingLoc_sensingRCS hind)
  rw [norm_sphToCart hr₀.1.le, sphPolar_sphToCart hr₀.1 ⟨hθ₀.1.le, hθ₀.2.le⟩,
    sphAzimuth_sphToCart hr₀.1 hθ₀ hφ₀] at hC_eq hS_eq
  rw [smul_eq_mul, show P.real _ = condCommCoverageFormula _ _ _ _ _ _ _ _ _ _ _ _ _ from hC_eq,
    show P.real _ = condSensingCoverageFormula _ _ _ _ _ _ _ _ _ _ _ _ _ _ from hS_eq]; ring

/-- Equivalence of strict (`>`) and non-strict (`≥`) joint JCAS coverage probabilities
(`main_v2.tex:215, 290`). -/
theorem jcasCoverageProb_eq_ge :
    jcasCoverageProb P (commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC)
        (sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ) θc θs =
      P.real {ω | θc ≤ commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω ∧
        θs ≤ sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω} := by
  have hae := aemeasurable_channels hw₀ hhS₀ hhC₀ hσ₀ hwS hwC hhS hhC hσ
  have hgt := (jcasCoverageProb_expectation_aux hL hR pₜ wl α θ3dB φ3dB gMaxDB sla θc θs hind hw₀
    hhS₀ hhC₀ hσ₀ hwS hwC hhS hhC hσ true).1
  have hge := (jcasCoverageProb_expectation_aux hL hR pₜ wl α θ3dB φ3dB gMaxDB sla θc θs hind hw₀
    hhS₀ hhC₀ hσ₀ hwS hwC hhS hhC hσ false).1
  simp only [sirCmp, ↓reduceIte, Bool.false_eq_true] at hgt hge
  rw [jcasCoverageProb_def, hgt, hge]; refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_corridorUniformMeasure L R] with w hw
  let fC := prob_commSIRGiven_aux hL hR hm hN α θ3dB φ3dB gMaxDB sla hθc hw hhC₀ hwC hhC
    (indepFun_trackedComm_commInterferers hae hind) (iIndepFun_commInterferers hae hind)
    (indepFun_commLoc_commFading hind)
  let fS := prob_sensingSIRGiven_aux hL hR hσBar hm hN hpₜ hwl α θ3dB φ3dB gMaxDB sla hθs hw
    hhS₀ hσ₀ hwS hhS hσ (indepFun_trackedRCS_of_jcas hae hind)
    ((indepFun_trackedSensing_sensingInterferers hae hind).comp measurable_fst measurable_id)
    (iIndepFun_sensingInterferers hae hind) (indepFun_sensingLoc_rcs_sensingFading hae hind)
    (indepFun_sensingLoc_sensingRCS hind)
  exact congrArg₂ (· * ·) ((fC true).trans (fC false).symm) ((fS true).trans (fS false).symm)

/-- Theorem 1 (`main_v2.tex:280-284`, Eq. 9): exact three-fold spherical integral formula for the
joint JCAS coverage probability `P_cs(θ_c, θ_s)`. -/
theorem jcasCoverageProb_eq_integral :
    jcasCoverageProb P (commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC)
        (sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ) θc θs =
      ∫ θ₀ in Set.Icc 0 Real.pi, ∫ φ₀ in Set.Icc (-Real.pi) Real.pi,
        ∫ r₀ in Set.Icc 0 (cylinderMaxRadius L R θ₀ φ₀),
          condCommCoverageFormula L R α θ3dB φ3dB gMaxDB sla N m θc θ₀ φ₀ r₀ *
            condSensingCoverageFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θs θ₀ φ₀ r₀ *
            corridorSphericalPDF L R r₀ θ₀ φ₀ :=
  jcasCoverageProb_eq_spherical_aux hL hR hσBar hm hN hpₜ hwl α θ3dB φ3dB gMaxDB sla hθc hθs
    hind hw₀ hhS₀ hhC₀ hσ₀ hwS hwC hhS hhC hσ (cylinderMaxRadius L R)
    fun _ h ↦ corridorUniform_integral_eq_spherical hL hR h

/-- Raw radial-bound variant of Theorem 1 (`main_v2.tex:225, 282`, Eq. 9) using
`cylinderMaxRadiusRaw`. -/
theorem jcasCoverageProb_eq_integral_raw :
    jcasCoverageProb P (commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC)
        (sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ) θc θs =
      ∫ θ₀ in Set.Icc 0 Real.pi, ∫ φ₀ in Set.Icc (-Real.pi) Real.pi,
        ∫ r₀ in Set.Icc 0 (cylinderMaxRadiusRaw L R θ₀ φ₀),
          condCommCoverageFormula L R α θ3dB φ3dB gMaxDB sla N m θc θ₀ φ₀ r₀ *
            condSensingCoverageFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θs θ₀ φ₀ r₀ *
            corridorSphericalPDF L R r₀ θ₀ φ₀ :=
  jcasCoverageProb_eq_spherical_aux hL hR hσBar hm hN hpₜ hwl α θ3dB φ3dB gMaxDB sla hθc hθs
    hind hw₀ hhS₀ hhC₀ hσ₀ hwS hwC hhS hhC hσ (cylinderMaxRadiusRaw L R)
    fun _ h ↦ corridorUniform_integral_eq_spherical_raw hL hR h

end JCASCP

/-- Remark (`main_v2.tex:299`): marginal communication coverage probability obtained by
deconditioning Proposition 2 over `w₀ ~ corridorUniformMeasure L R`. -/
theorem marginal_commCoverageProb_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {N m : ℕ} (hm : 1 ≤ m)
    (hN : 2 ≤ N) (α θ3dB φ3dB gMaxDB sla : ℝ) {θc : ℝ} (hθc : 0 < θc)
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {hC₀ : Ω → ℝ}
    {wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hC : Fin (N - 1) → Ω → ℝ}
    (hw₀ : HasLaw w₀ (corridorUniformMeasure L R) P) (hhC₀ : HasLaw hC₀ (gammaMeasure (m : ℝ) m) P)
    (hwC : ∀ i, HasLaw (wC i) (corridorUniformMeasure L R) P)
    (hhC : ∀ i, HasLaw (hC i) (gammaMeasure (m : ℝ) m) P)
    (hIndW₀ : w₀ ⟂ᵢ[P] (fun ω ↦ (hC₀ ω, fun i ↦ (wC i ω, hC i ω))))
    (hIndC₀ : hC₀ ⟂ᵢ[P] (fun ω i ↦ (wC i ω, hC i ω)))
    (hInd : iIndepFun (fun i ω ↦ (wC i ω, hC i ω)) P) (hIndWC : ∀ i, wC i ⟂ᵢ[P] hC i) :
    P.real {ω | θc < commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω} =
      ∫ θ₀ in Set.Icc 0 Real.pi, ∫ φ₀ in Set.Icc (-Real.pi) Real.pi,
        ∫ r₀ in Set.Icc 0 (cylinderMaxRadius L R θ₀ φ₀),
          condCommCoverageFormula L R α θ3dB φ3dB gMaxDB sla N m θc θ₀ φ₀ r₀ *
            corridorSphericalPDF L R r₀ θ₀ φ₀ := by
  have hZ_ae : AEMeasurable (fun ω ↦ (hC₀ ω, fun i : Fin (N - 1) ↦ (wC i ω, hC i ω))) P :=
    hhC₀.aemeasurable.prodMk
      (aemeasurable_pi_iff.mpr fun i ↦ (hwC i).aemeasurable.prodMk (hhC i).aemeasurable)
  simp_rw [commSIR_eq_given, ← sirCBlockEval_given α θ3dB φ3dB gMaxDB sla]
  refine marginal_spherical_core hL hR hw₀ hZ_ae hIndW₀
    (fun w z ↦ sirCBlockEval α θ3dB φ3dB gMaxDB sla N (w, z))
    (measurable_sirCBlockEval α θ3dB φ3dB gMaxDB sla N) θc
    (condCommCoverageFormula L R α θ3dB φ3dB gMaxDB sla N m θc) fun w hw ↦ ?_
  simp_rw [sirCBlockEval_given]
  exact prob_commSIRGiven_gt_eq hL hR hm hN α θ3dB φ3dB gMaxDB sla hθc hw hhC₀ hwC hhC
    hIndC₀ hInd hIndWC

/-- Remark (`main_v2.tex:299`): marginal sensing coverage probability obtained by deconditioning
Proposition 1 over `w₀ ~ corridorUniformMeasure L R`. -/
theorem marginal_sensingCoverageProb_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R) (hσBar : 0 < σBar)
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N) {pₜ wl : ℝ} (hpₜ : 0 < pₜ) (hwl : 0 < wl)
    (α θ3dB φ3dB gMaxDB sla : ℝ) {θs : ℝ} (hθs : 0 < θs) {w₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    {hS₀ σ₀ : Ω → ℝ} {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hS σ : Fin (N - 1) → Ω → ℝ} (hw₀ : HasLaw w₀ (corridorUniformMeasure L R) P)
    (hhS₀ : HasLaw hS₀ (gammaMeasure (m : ℝ) m) P) (hσ₀ : HasLaw σ₀ (expMeasure σBar⁻¹) P)
    (hwS : ∀ i, HasLaw (wS i) (corridorUniformMeasure L R) P)
    (hhS : ∀ i, HasLaw (hS i) (gammaMeasure (m : ℝ) m) P)
    (hσ : ∀ i, HasLaw (σ i) (expMeasure σBar⁻¹) P)
    (hIndW₀ : w₀ ⟂ᵢ[P] (fun ω ↦ (hS₀ ω, σ₀ ω, fun i ↦ (wS i ω, hS i ω, σ i ω))))
    (hIndσ₀ : σ₀ ⟂ᵢ[P] (fun ω ↦ (hS₀ ω, fun i ↦ (wS i ω, hS i ω, σ i ω))))
    (hIndhS₀ : hS₀ ⟂ᵢ[P] (fun ω i ↦ (wS i ω, hS i ω, σ i ω)))
    (hInd : iIndepFun (fun i ω ↦ (wS i ω, hS i ω, σ i ω)) P)
    (hIndFad : ∀ i, (fun ω ↦ (wS i ω, σ i ω)) ⟂ᵢ[P] hS i) (hIndRcs : ∀ i, wS i ⟂ᵢ[P] σ i) :
    P.real {ω | θs < sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω} =
      ∫ θ₀ in Set.Icc 0 Real.pi, ∫ φ₀ in Set.Icc (-Real.pi) Real.pi,
        ∫ r₀ in Set.Icc 0 (cylinderMaxRadius L R θ₀ φ₀),
          condSensingCoverageFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θs θ₀ φ₀ r₀ *
            corridorSphericalPDF L R r₀ θ₀ φ₀ := by
  have hZ_ae : AEMeasurable
      (fun ω ↦ (hS₀ ω, σ₀ ω, fun i : Fin (N - 1) ↦ (wS i ω, hS i ω, σ i ω))) P :=
    hhS₀.aemeasurable.prodMk (hσ₀.aemeasurable.prodMk (aemeasurable_pi_iff.mpr fun i ↦
      (hwS i).aemeasurable.prodMk ((hhS i).aemeasurable.prodMk (hσ i).aemeasurable)))
  simp_rw [sensingSIR_eq_given, ← sirSBlockEval_given pₜ wl α θ3dB φ3dB gMaxDB sla]
  refine marginal_spherical_core hL hR hw₀ hZ_ae hIndW₀
    (fun w z ↦ sirSBlockEval pₜ wl α θ3dB φ3dB gMaxDB sla N (w, z))
    (measurable_sirSBlockEval pₜ wl α θ3dB φ3dB gMaxDB sla N) θs
    (condSensingCoverageFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θs) fun w hw ↦ ?_
  simp_rw [sirSBlockEval_given]
  exact prob_sensingSIRGiven_gt_eq hL hR hσBar hm hN hpₜ hwl α θ3dB φ3dB gMaxDB sla hθs hw
    hhS₀ hσ₀ hwS hhS hσ hIndσ₀ hIndhS₀ hInd hIndFad hIndRcs

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness (Section IV Parameters) -/

private local instance instFintypeJCASChannelCov (N : ℕ) : Fintype (JCASChannel N) :=
  Fintype.ofEquiv (Fin 4 ⊕ Fin 5 × Fin (N - 1))
    { toFun := fun
        | .inl 0 => .trackedLoc | .inl 1 => .trackedSensingFading | .inl 2 => .trackedCommFading
        | .inl 3 => .trackedRCS | .inr (0, i) => .sensingLoc i | .inr (1, i) => .commLoc i
        | .inr (2, i) => .sensingFading i | .inr (3, i) => .commFading i
        | .inr (4, i) => .sensingRCS i
      invFun := fun
        | .trackedLoc => .inl 0 | .trackedSensingFading => .inl 1 | .trackedCommFading => .inl 2
        | .trackedRCS => .inl 3 | .sensingLoc i => .inr (0, i) | .commLoc i => .inr (1, i)
        | .sensingFading i => .inr (2, i) | .commFading i => .inr (3, i)
        | .sensingRCS i => .inr (4, i)
      left_inv := fun x ↦ by rcases x with a | ⟨a, i⟩ <;> fin_cases a <;> rfl
      right_inv := fun c ↦ by cases c <;> rfl }

private def jcasMeas (L R σBar : ℝ) (m N : ℕ) : (c : JCASChannel N) → Measure (jcasChannelType N c)
  | .trackedLoc | .sensingLoc _ | .commLoc _ => corridorUniformMeasure L R
  | .trackedSensingFading | .trackedCommFading | .sensingFading _ | .commFading _ =>
    gammaMeasure (m : ℝ) m
  | .trackedRCS | .sensingRCS _ => expMeasure σBar⁻¹

private lemma pos_measureReal_pi_jcas {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R) (hσBar : 0 < σBar)
    {m N : ℕ} (hm : 1 ≤ m) (A : ∀ c : JCASChannel N, Set (jcasChannelType N c))
    (hA : ∀ c, A c = Set.univ ∨ 0 < jcasMeas L R σBar m N c (A c)) :
    0 < (jcasProductMeasure L R σBar m N).real (Set.univ.pi A) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have _ : ∀ c : JCASChannel N, IsProbabilityMeasure (jcasMeas L R σBar m N c) := fun c ↦ by
    cases c <;> first | exact isProbabilityMeasure_corridorUniformMeasure hL hR |
      exact isProbabilityMeasure_gammaMeasure hm_pos hm_pos |
      exact isProbabilityMeasure_expMeasure (inv_pos.mpr hσBar)
  have hpi : jcasProductMeasure L R σBar m N = Measure.pi (jcasMeas L R σBar m N) := by
    rw [jcasProductMeasure_def]; exact congrArg Measure.pi (funext fun c ↦ by cases c <;> rfl)
  rw [hpi, measureReal_def, Measure.pi_pi]
  refine ENNReal.toReal_pos (Finset.prod_induction _ (· ≠ 0) (fun _ _ ↦ mul_ne_zero)
    one_ne_zero fun c _ ↦ ((hA c).elim (fun h ↦ by rw [h, measure_univ]; exact one_pos) id).ne')
    (by rw [← Measure.pi_pi]; exact measure_ne_top (Measure.pi (jcasMeas L R σBar m N)) _)

private lemma measure_pos_of_real_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (h : 0 < μ.real s) : 0 < μ s :=
  pos_iff_ne_zero.mpr fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at h; exact lt_irrefl 0 h

private lemma corridor_in_out_pos {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hL2 : 2 ≤ L) (hR1 : 1 ≤ R)
    (hvol : Real.pi * 4 / 3 < corridorVolume L R) :
    0 < corridorUniformMeasure L R {w | 0 < ‖w‖ ∧ ‖w‖ ≤ 1} ∧
      0 < corridorUniformMeasure L R {w | 1 < ‖w‖} := by
  let B : Set E3 := Metric.closedBall 0 1
  have hball_sub : B ⊆ corridorCylinder L R := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hnorm : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_three]; simp [Real.norm_eq_abs]
    have hsq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    rw [mem_corridorCylinder_iff]
    exact ⟨⟨by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)],
      by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]⟩,
      by nlinarith [sq_nonneg (w 0), sq_nonneg (R - 1)]⟩
  have hball_vol : volume B = ENNReal.ofReal (Real.pi * 4 / 3) := by
    simp [B, EuclideanSpace.volume_closedBall_fin_three]
  have hinv := ENNReal.inv_ne_zero.mpr (volume_corridorCylinder_ne_top L R)
  simp_rw [corridorUniformMeasure_def,
    ProbabilityTheory.cond_apply (measurableSet_corridorCylinder L R)]
  refine ⟨ENNReal.mul_pos hinv ?_, ENNReal.mul_pos hinv ?_⟩
  · have hpos : 0 < volume (B \ {0}) := by
      rw [measure_sdiff_null (measure_singleton 0), hball_vol]
      exact ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])
    refine (hpos.trans_le (measure_mono ?_)).ne'
    exact fun w ⟨hw, hw0⟩ ↦
      ⟨hball_sub hw, norm_pos_iff.mpr hw0, by simpa [B, dist_zero_right] using hw⟩
  · have htop : volume B ≠ ⊤ := by rw [hball_vol]; exact ENNReal.ofReal_ne_top
    have hlt : volume B < volume (corridorCylinder L R) := by
      rw [hball_vol, volume_corridorCylinder hL.le hR.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (corridorVolume_pos hL hR)).mpr hvol
    refine ((tsub_pos_of_lt hlt).trans_le ((measure_sdiff hball_sub
      measurableSet_closedBall.nullMeasurableSet htop).symm.trans_le (measure_mono ?_))).ne'
    exact fun w ⟨h1, h2⟩ ↦ ⟨h1, by simpa [B, Metric.mem_closedBall, dist_zero_right] using h2⟩

private lemma gamma2_Ioi_pos (y : ℝ) (hy : 0 ≤ y) : 0 < gammaMeasure (2 : ℝ) 2 (Set.Ioi y) := by
  refine measure_pos_of_real_pos ?_
  rw [show gammaMeasure (2 : ℝ) 2 = gammaMeasure (((1 : ℕ) : ℝ) + 1) 2 by norm_num,
    measureReal_Ioi_gammaMeasure_nat_succ 1 (by norm_num : (0 : ℝ) < 2) y,
    erlangTail_of_nonneg 2 2 hy]
  exact mul_pos (Real.exp_pos _) (by norm_num [Finset.sum_range_succ]; linarith)

private lemma gamma2_Ioc_pos : 0 < gammaMeasure (2 : ℝ) 2 (Set.Ioc 0 1) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have _ := isProbabilityMeasure_gammaMeasure h2 h2; refine measure_pos_of_real_pos ?_
  rw [show Set.Ioc (0 : ℝ) 1 = Set.Iic 1 \ Set.Iic 0 from by ext x; simp,
    measureReal_sdiff (Set.Iic_subset_Iic.mpr zero_le_one) measurableSet_Iic,
    show gammaMeasure (2 : ℝ) 2 = gammaMeasure (((1 : ℕ) : ℝ) + 1) 2 by norm_num,
    measureReal_Iic_gammaMeasure_nat_succ 1 h2 0, measureReal_Iic_gammaMeasure_nat_succ 1 h2 1]
  exact sub_pos.mpr (strictMonoOn_erlangCDF_Ici 1 h2 (by norm_num : (0 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num))

/-- Intended-domain joint non-vacuity witness at the Section IV parameters (`main_v2.tex:304`):
there exists a genuine probability space realizing all Theorem 1 hypotheses jointly, satisfying the
Theorem 1 integral identity with `0 < P_cs < 1`. -/
theorem exists_jcas_network_witness :
    let L : ℝ := 100; let R : ℝ := 5; let α : ℝ := 2.2; let m : ℕ := 2; let N : ℕ := 10
    let θc : ℝ := 0.1; let θs : ℝ := 0.1; let θ3dB : ℝ := Real.pi / 4; let φ3dB : ℝ := Real.pi / 4
    let gMaxDB : ℝ := 8; let sla : ℝ := 30; let σBar : ℝ := 0.7; let pₜ : ℝ := 1; let wl : ℝ := 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (w₀ : Ω → EuclideanSpace ℝ (Fin 3)) (wS wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
      (hS₀ hC₀ : Ω → ℝ) (hS hC : Fin (N - 1) → Ω → ℝ) (σ₀ : Ω → ℝ) (σ : Fin (N - 1) → Ω → ℝ),
      iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P ∧
      HasLaw w₀ (corridorUniformMeasure L R) P ∧ HasLaw hS₀ (gammaMeasure (m : ℝ) m) P ∧
      HasLaw hC₀ (gammaMeasure (m : ℝ) m) P ∧ HasLaw σ₀ (expMeasure σBar⁻¹) P ∧
      (∀ i, HasLaw (wS i) (corridorUniformMeasure L R) P) ∧
      (∀ i, HasLaw (wC i) (corridorUniformMeasure L R) P) ∧
      (∀ i, HasLaw (hS i) (gammaMeasure (m : ℝ) m) P) ∧
      (∀ i, HasLaw (hC i) (gammaMeasure (m : ℝ) m) P) ∧
      (∀ i, HasLaw (σ i) (expMeasure σBar⁻¹) P) ∧
      jcasCoverageProb P (commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC)
          (sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ) θc θs =
        (∫ θ₀ in Set.Icc 0 Real.pi, ∫ φ₀ in Set.Icc (-Real.pi) Real.pi,
          ∫ r₀ in Set.Icc 0 (cylinderMaxRadius L R θ₀ φ₀),
            condCommCoverageFormula L R α θ3dB φ3dB gMaxDB sla N m θc θ₀ φ₀ r₀ *
              condSensingCoverageFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θs θ₀ φ₀ r₀ *
              corridorSphericalPDF L R r₀ θ₀ φ₀) ∧
      0 < jcasCoverageProb P (commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC)
          (sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ) θc θs ∧
      jcasCoverageProb P (commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC)
          (sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ) θc θs < 1 := by
  intro L R α m N θc θs θ3dB φ3dB gMaxDB sla σBar pₜ wl
  have ⟨hL, hR, hσBar, hm, hN, hpₜ, hwl, hθc, hθs⟩ : 0 < L ∧ 0 < R ∧ 0 < σBar ∧ 1 ≤ m ∧ 2 ≤ N ∧
      0 < pₜ ∧ 0 < wl ∧ 0 < θc ∧ 0 < θs := by norm_num [L, R, σBar, m, N, pₜ, wl, θc, θs]
  let Ω : Type := ∀ c : JCASChannel N, jcasChannelType N c
  let P : Measure Ω := jcasProductMeasure L R σBar m N
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_jcasProductMeasure hL hR hσBar hm
  let w₀ : Ω → E3 := fun ω ↦ ω .trackedLoc; let σ₀ : Ω → ℝ := fun ω ↦ ω .trackedRCS
  let hS₀ : Ω → ℝ := fun ω ↦ ω .trackedSensingFading
  let hC₀ : Ω → ℝ := fun ω ↦ ω .trackedCommFading
  let wS : Fin (N - 1) → Ω → E3 := fun i ω ↦ ω (.sensingLoc i)
  let wC : Fin (N - 1) → Ω → E3 := fun i ω ↦ ω (.commLoc i)
  let hS : Fin (N - 1) → Ω → ℝ := fun i ω ↦ ω (.sensingFading i)
  let hC : Fin (N - 1) → Ω → ℝ := fun i ω ↦ ω (.commFading i)
  let σ : Fin (N - 1) → Ω → ℝ := fun i ω ↦ ω (.sensingRCS i)
  have hfam_ind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P := by
    convert iIndepFun_eval_jcasProductMeasure (N := N) hL hR hσBar hm using 1
    funext c ω; cases c <;> rfl
  have ev (c : JCASChannel N) := hasLaw_eval_jcasProductMeasure (N := N) hL hR hσBar hm c
  have hint_eq := jcasCoverageProb_eq_integral hL hR hσBar hm hN hpₜ hwl α θ3dB φ3dB gMaxDB sla
    hθc hθs hfam_ind (ev .trackedLoc) (ev .trackedSensingFading) (ev .trackedCommFading)
    (ev .trackedRCS) (fun i ↦ ev (.sensingLoc i)) (fun i ↦ ev (.commLoc i))
    (fun i ↦ ev (.sensingFading i)) (fun i ↦ ev (.commFading i)) (fun i ↦ ev (.sensingRCS i))
  let S_in : Set E3 := {w | 0 < ‖w‖ ∧ ‖w‖ ≤ 1}; let S_out : Set E3 := {w | 1 < ‖w‖}
  have ⟨hSin_pos, hSout_pos⟩ := corridor_in_out_pos hL hR (by norm_num [L]) (by norm_num [R])
    (by rw [corridorVolume_def]; norm_num [L, R]; linarith [Real.pi_pos])
  have hpl_in : ∀ {w : E3}, w ∈ S_in → 1 ≤ pathLoss α ‖w‖ := fun hw ↦ by
    rw [pathLoss_def]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw.1 hw.2 (by norm_num [α])
  have hpl_out : ∀ {w : E3}, w ∈ S_out → 0 < pathLoss α ‖w‖ ∧ pathLoss α ‖w‖ ≤ 1 := fun {w} hw ↦
    ⟨pathLoss_pos α (by linarith [show 1 < ‖w‖ from hw]),
      by rw [pathLoss_def]; exact Real.rpow_le_one_of_one_le_of_nonpos hw.le (by norm_num [α])⟩
  have hcard : (Finset.univ : Finset (Fin (N - 1))).card = 9 := by simp [N]
  have hm2 : (m : ℝ) = 2 := by norm_num [m]
  have hσ_inv : 0 < σBar⁻¹ := inv_pos.mpr hσBar
  have _ := isProbabilityMeasure_expMeasure hσ_inv
  let A_pos : ∀ c : JCASChannel N, Set (jcasChannelType N c)
    | .trackedLoc => S_in | .sensingLoc _ | .commLoc _ => S_out
    | .trackedSensingFading | .trackedCommFading => Set.Ioi 2
    | .sensingFading _ | .commFading _ | .sensingRCS _ => Set.Ioc 0 1 | .trackedRCS => Set.Ioi 1
  have hP_pos_box : 0 < P.real (Set.univ.pi A_pos) := pos_measureReal_pi_jcas hL hR hσBar hm
    A_pos fun c ↦ Or.inr (by cases c with
      | trackedLoc => exact hSin_pos | sensingLoc _ | commLoc _ => exact hSout_pos
      | trackedSensingFading | trackedCommFading =>
          dsimp only [jcasMeas, A_pos]; rw [hm2]; exact gamma2_Ioi_pos 2 (by norm_num)
      | sensingFading _ | commFading _ =>
          dsimp only [jcasMeas, A_pos]; rw [hm2]; exact gamma2_Ioc_pos
      | trackedRCS =>
          dsimp only [jcasMeas, A_pos]; refine measure_pos_of_real_pos ?_
          rw [TauCeti.Probability.measureReal_Ioi_expMeasure hσ_inv 1,
            ite_eq_left_iff.mpr (by norm_num)]; exact Real.exp_pos _
      | sensingRCS _ =>
          dsimp only [jcasMeas, A_pos]; refine measure_pos_of_real_pos ?_
          rw [show Set.Ioc (0 : ℝ) 1 = Set.Ioi 0 \ Set.Ioi 1 from by ext x; simp,
            measureReal_sdiff (Set.Ioi_subset_Ioi zero_le_one) measurableSet_Ioi,
            TauCeti.Probability.measureReal_Ioi_expMeasure hσ_inv 0,
            TauCeti.Probability.measureReal_Ioi_expMeasure hσ_inv 1,
            ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
            ite_eq_left_iff.mpr fun h ↦ absurd zero_le_one h, mul_zero, neg_zero, Real.exp_zero,
            mul_one]
          exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hpos_sub : Set.univ.pi A_pos ⊆ {ω | θc < commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω ∧
      θs < sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω} := by
    intro ω hω; have hωc := fun c ↦ hω c (Set.mem_univ c)
    set g := gMaxLinear gMaxDB; have hg_pos : 0 < g := gMaxLinear_pos gMaxDB
    have hg_le : ∀ a b c d, antennaGain3GPP a b c d θ3dB φ3dB gMaxDB sla ≤ g :=
      fun _ _ _ _ ↦ antennaGain3GPP_le_gMaxLinear _ _ _ _ _ _ _ (by norm_num [sla])
    have hIc_pos : 0 < commInterference α θ3dB φ3dB gMaxDB sla w₀ wC hC ω := by
      rw [commInterference_def]; exact Finset.sum_pos (fun i _ ↦ mul_pos (mul_pos
        (antennaGain3GPP_pos _ _ _ _ _ _ _ _) (hωc (.commFading i)).1)
        (hpl_out (hωc (.commLoc i))).1) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hIc_le : commInterference α θ3dB φ3dB gMaxDB sla w₀ wC hC ω ≤ 9 * g := by
      rw [commInterference_def]
      refine (Finset.sum_le_card_nsmul _ _ g fun i _ ↦ ?_).trans_eq (by simp [hcard, nsmul_eq_mul])
      have hcF := hωc (.commFading i); have hcL := hpl_out (hωc (.commLoc i))
      exact (mul_le_mul (mul_le_mul (hg_le ..) hcF.2 hcF.1.le hg_pos.le)
        hcL.2 hcL.1.le (by positivity)).trans_eq (by ring)
    have hIs_pos : 0 < sensingClutterNorm α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω := by
      rw [sensingClutterNorm_def]; exact Finset.sum_pos (fun i _ ↦ mul_pos (mul_pos (mul_pos
        (sq_pos_of_pos (antennaGain3GPP_pos _ _ _ _ _ _ _ _)) (hωc (.sensingFading i)).1)
        (hωc (.sensingRCS i)).1) (sq_pos_of_pos (hpl_out (hωc (.sensingLoc i))).1))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hIs_le : sensingClutterNorm α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω ≤ 9 * g ^ 2 := by
      rw [sensingClutterNorm_def]
      refine (Finset.sum_le_card_nsmul _ _ (g ^ 2) fun i _ ↦ ?_).trans_eq
        (by simp [hcard, nsmul_eq_mul])
      have hsF := hωc (.sensingFading i); have hsR := hωc (.sensingRCS i)
      have hsL := hpl_out (hωc (.sensingLoc i))
      exact (mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀
        (antennaGain3GPP_pos _ _ _ _ _ _ _ _).le (hg_le ..) 2) hsF.2 hsF.1.le (sq_nonneg g))
        hsR.2 hsR.1.le (by positivity)) (pow_le_pow_left₀ hsL.1.le hsL.2 2)
        (sq_nonneg _) (by positivity)).trans_eq (by ring)
    refine ⟨?_, ?_⟩
    · rw [commSIR_def, commDesiredPower_def, lt_div_iff₀ hIc_pos, show θc = 1 / 10 by norm_num [θc]]
      have hC0 : 2 < hC₀ ω := hωc .trackedCommFading
      calc (1 / 10 : ℝ) * commInterference α θ3dB φ3dB gMaxDB sla w₀ wC hC ω
          ≤ 1 / 10 * (9 * g) := mul_le_mul_of_nonneg_left hIc_le (by norm_num)
        _ < 2 * g := by linarith
        _ < g * hC₀ ω := by nlinarith
        _ ≤ g * hC₀ ω * pathLoss α ‖w₀ ω‖ :=
            le_mul_of_one_le_right (mul_nonneg hg_pos.le (by linarith)) (hpl_in (hωc .trackedLoc))
    · rw [sensingSIR_eq_div_norm (radarScale_pos hpₜ hwl), lt_div_iff₀ hIs_pos,
        show θs = 1 / 10 by norm_num [θs]]
      have hS0 : 2 < hS₀ ω := hωc .trackedSensingFading; have hRcs : 1 < σ₀ ω := hωc .trackedRCS
      have hprod2 : 2 < hS₀ ω * σ₀ ω := by nlinarith
      calc (1 / 10 : ℝ) * sensingClutterNorm α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω
          ≤ 1 / 10 * (9 * g ^ 2) := mul_le_mul_of_nonneg_left hIs_le (by norm_num)
        _ < 2 * g ^ 2 := by linarith [sq_pos_of_pos hg_pos]
        _ < g ^ 2 * hS₀ ω * σ₀ ω := by nlinarith [sq_pos_of_pos hg_pos]
        _ ≤ g ^ 2 * hS₀ ω * σ₀ ω * pathLoss α ‖w₀ ω‖ ^ 2 :=
            le_mul_of_one_le_right (mul_nonneg (mul_nonneg (sq_nonneg g) (by linarith))
              (by linarith)) (one_le_pow₀ (hpl_in (hωc .trackedLoc)))
  have hP_pos : 0 < jcasCoverageProb P (commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC)
      (sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ) θc θs := by
    rw [jcasCoverageProb_def]; exact lt_of_lt_of_le hP_pos_box (measureReal_mono hpos_sub)
  let c_min : ℝ := (10 : ℝ) ^ ((gMaxDB - sla) / 10)
  have hc_min_pos : 0 < c_min := Real.rpow_pos_of_pos (by norm_num) _
  have hc_min_le : ∀ θ θ' φ φ', c_min ≤ antennaGain3GPP θ θ' φ φ' θ3dB φ3dB gMaxDB sla := by
    intro θ θ' φ φ'; rw [antennaGain3GPP_def]; refine Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (div_le_div_of_nonneg_right ?_ (by norm_num))
    rw [antennaGain3dDB_def]; linarith [min_le_right
      (-(antennaGainVertDB θ θ' θ3dB sla + antennaGainHorizDB φ φ' φ3dB sla)) sla]
  let i0 : Fin (N - 1) := ⟨0, by omega⟩; let thr : ℝ := 10 * gMaxLinear gMaxDB / c_min
  have hthr_nn : 0 ≤ thr := by positivity [gMaxLinear_pos gMaxDB]
  let A_neg : ∀ c : JCASChannel N, Set (jcasChannelType N c)
    | .trackedLoc => S_out | .commLoc i => if i = i0 then S_in else Set.univ
    | .trackedCommFading => Set.Ioc 0 1
    | .commFading i => if i = i0 then Set.Ioi thr else Set.Ioi 0 | _ => Set.univ
  have hS_in_m : MeasurableSet S_in := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)
  have hA_neg_meas : ∀ c, MeasurableSet (A_neg c) := fun c ↦ by
    cases c <;> dsimp only [A_neg] <;> try split_ifs
    all_goals first | exact .univ | exact measurableSet_lt measurable_const measurable_norm |
      exact hS_in_m | exact measurableSet_Ioc | exact measurableSet_Ioi
  have hP_neg_box : 0 < P.real (Set.univ.pi A_neg) := pos_measureReal_pi_jcas hL hR hσBar hm A_neg
    fun c ↦ by
      cases c <;> dsimp only [jcasMeas, A_neg] <;> try split_ifs
      all_goals first | exact Or.inl rfl | exact Or.inr hSout_pos | exact Or.inr hSin_pos |
        (rw [hm2]; exact Or.inr gamma2_Ioc_pos) |
        (rw [hm2]; exact Or.inr (gamma2_Ioi_pos thr hthr_nn)) |
        (rw [hm2]; exact Or.inr (gamma2_Ioi_pos 0 le_rfl))
  have hneg_sub : {ω | θc < commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω ∧
      θs < sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω} ⊆ (Set.univ.pi A_neg)ᶜ := by
    intro ω hω_mem hω_box; have hωc := fun c ↦ hω_box c (Set.mem_univ c)
    have hwC0m : wC i0 ω ∈ S_in := by simpa [A_neg] using hωc (.commLoc i0)
    have hhC0m : thr < hC i0 ω := by simpa [A_neg] using hωc (.commFading i0)
    set g := gMaxLinear gMaxDB; have hg_pos : 0 < g := gMaxLinear_pos gMaxDB
    have hterm0 : 10 * g < antennaGain3GPP (sphPolar (wC i0 ω)) (sphPolar (w₀ ω))
        (sphAzimuth (wC i0 ω)) (sphAzimuth (w₀ ω)) θ3dB φ3dB gMaxDB sla *
        hC i0 ω * pathLoss α ‖wC i0 ω‖ := by
      have h1 : 10 * g < c_min * hC i0 ω := by
        simpa [thr, mul_div_cancel₀ _ hc_min_pos.ne'] using mul_lt_mul_of_pos_left hhC0m hc_min_pos
      have h2 := mul_le_mul_of_nonneg_right (hc_min_le (sphPolar (wC i0 ω)) (sphPolar (w₀ ω))
        (sphAzimuth (wC i0 ω)) (sphAzimuth (w₀ ω))) (hthr_nn.trans hhC0m.le)
      nlinarith [hpl_in hwC0m, mul_pos hc_min_pos (hthr_nn.trans_lt hhC0m)]
    have hf (i : Fin (N - 1)) : 0 ≤ antennaGain3GPP (sphPolar (wC i ω)) (sphPolar (w₀ ω))
        (sphAzimuth (wC i ω)) (sphAzimuth (w₀ ω)) θ3dB φ3dB gMaxDB sla *
        hC i ω * pathLoss α ‖wC i ω‖ := by
      have hi : 0 ≤ hC i ω := by
        have hi' := hωc (.commFading i); dsimp only [A_neg] at hi'; split_ifs at hi'
        · exact hthr_nn.trans (Set.mem_Ioi.mp hi').le
        · exact (Set.mem_Ioi.mp hi').le
      exact mul_nonneg (mul_nonneg (antennaGain3GPP_pos _ _ _ _ _ _ _ _).le hi)
        (pathLoss_nonneg α (norm_nonneg _))
    have hIc_gt : 10 * g < commInterference α θ3dB φ3dB gMaxDB sla w₀ wC hC ω := by
      rw [commInterference_def]
      exact hterm0.trans_le (Finset.single_le_sum (fun i _ ↦ hf i) (Finset.mem_univ i0))
    have hnum_le : g * hC₀ ω * pathLoss α ‖w₀ ω‖ ≤ g :=
      (mul_le_of_le_one_right (mul_nonneg hg_pos.le (hωc .trackedCommFading).1.le)
        (hpl_out (hωc .trackedLoc)).2).trans
        (by nlinarith [(hωc .trackedCommFading).1, (hωc .trackedCommFading).2])
    have hC_le : commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω ≤ θc := by
      rw [commSIR_def, commDesiredPower_def, div_le_iff₀ (lt_trans (by positivity) hIc_gt),
        show θc = 1 / 10 by norm_num [θc]]
      calc gMaxLinear gMaxDB * hC₀ ω * pathLoss α ‖w₀ ω‖ ≤ g := hnum_le
        _ = 1 / 10 * (10 * g) := by ring
        _ ≤ 1 / 10 * commInterference α θ3dB φ3dB gMaxDB sla w₀ wC hC ω :=
            mul_le_mul_of_nonneg_left hIc_gt.le (by norm_num)
    exact not_lt_of_ge hC_le hω_mem.1
  have hP_lt : jcasCoverageProb P (commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC)
      (sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ) θc θs < 1 := by
    rw [jcasCoverageProb_def]
    calc P.real _ ≤ P.real (Set.univ.pi A_neg)ᶜ := measureReal_mono hneg_sub
      _ = 1 - P.real (Set.univ.pi A_neg) := by
          rw [measureReal_compl (μ := P) (MeasurableSet.univ_pi hA_neg_meas), measureReal_def,
            measure_univ, ENNReal.toReal_one]
      _ < 1 := sub_lt_self 1 hP_neg_box
  exact ⟨Ω, inferInstance, P, inferInstance, w₀, wS, wC, hS₀, hC₀, hS, hC, σ₀, σ, hfam_ind,
    ev .trackedLoc, ev .trackedSensingFading, ev .trackedCommFading, ev .trackedRCS,
    fun i ↦ ev (.sensingLoc i), fun i ↦ ev (.commLoc i), fun i ↦ ev (.sensingFading i),
    fun i ↦ ev (.commFading i), fun i ↦ ev (.sensingRCS i), hint_eq, hP_pos, hP_lt⟩

end

end Papers.arxiv_2610_01359

end
