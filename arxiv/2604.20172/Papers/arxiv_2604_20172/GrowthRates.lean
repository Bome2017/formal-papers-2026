module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhada Agrawal, Aaditya Ramdas, "Cover
   meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$
   Regret", arXiv:2604.20172 (v3), https://arxiv.org/abs/2604.20172v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2604_20172.KlInfContinuity
public import Papers.arxiv_2604_20172.OrabonaJunRegret
public import Papers.arxiv_2604_20172.RobbinsRegret

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Worst-Case `O(ln n)` Regret for the Modified Robbins Mixture and Stochastic Growth Rates

Formalizes Remark 1 and Section 5 of `arXiv:2604.20172v3` under
standard Lean axioms:

* Remark 1 (`\label{rem:lognRobbinsregret}`, lines 175–177): global compact-domain lower floor on
  `robbinsPrior`, comparison with `lebesgueMixtureWealth`, universal `O(ln n)` regret upper bound
  `robbinsMixture_regret_le_log_add_one` on every `[0, 1]` path, and combined `min` bounds with
  Theorem 1 (`robbinsMixture_regret_le_min_four_branch_log_add_one` and
  `robbinsMixture_regret_le_min_ville_log_add_one`).
* Section 5 (`\label{sec:growthrate}`, lines 231–289): IID variance decomposition and `Q^ℕ`-almost
  sure SLLN and `klInfEq` limits, optimal `klInfEq(Q, m₀)` and `klInfEq(Q, m₀) / v` growth rates
  for both `uniformMixtureWealth` and `robbinsMixtureWealth`, exact evaluation `(klInfEq δ_1
  m₀).toReal = ln (1 / m₀)`,
  and the `δ_1^ℕ`-almost-sure separation showing linear regret and strictly suboptimal growth
  `≤ ln (2 - m₀) < ln (1 / m₀)` for `ojMixtureWealth`.

## Main declarations

* IID SLLN and empirical `klInfEq` limits: `integrable_id_of_mem_probMeasuresOnIcc`,
  `integrable_sub_const_of_mem_probMeasuresOnIcc`, `integrable_sub_sq_of_mem_probMeasuresOnIcc`,
  `integral_sub_sq_eq_variance_add`, `v_pos_of_integral_ne`, `ae_iid_limits_of_probMeasuresOnIcc`.
* Mixture upper bounds and uniform-mixture growth rates:
  `uniformMixtureWealth_le_optimalWealth`, `regret_uniformMixtureWealth_nonneg`,
  `robbinsMixtureWealth_le_optimalWealth`, `regret_robbinsMixtureWealth_nonneg`,
  `uniformMixture_log_div_intrinsicVariance_ge`, `ae_uniformMixture_growthRates`.
* Remark 1: `robbinsPrior_ge_boundary_floor`,
  `robbinsMixtureWealth_ge_mul_lebesgue`, `robbinsMixture_regret_le_log_add_one`,
  `robbinsMixture_regret_le_min_four_branch_log_add_one`,
  `robbinsMixture_regret_le_min_ville_log_add_one`.
* Section 5 modified Robbins optimal growth and Orabona–Jun separation:
  `dirac_one_mem_probMeasuresOnIcc`, `ae_robbinsMixture_optimal_growthRates`,
  `toReal_klInfEq_dirac_one`, `ae_ojMixture_suboptimal_growth_on_dirac_one`.

## Source correspondence (`Bounded_CR_content_revised.tex`)

* Section 4, Remark 1 (`\label{rem:lognRobbinsregret}`, lines 175–177):
  `robbinsPrior_ge_boundary_floor`, `robbinsMixtureWealth_ge_mul_lebesgue`,
  `robbinsMixture_regret_le_log_add_one`, `robbinsMixture_regret_le_min_four_branch_log_add_one`,
  `robbinsMixture_regret_le_min_ville_log_add_one`.
* Section 5 (`\label{sec:growthrate}`, lines 231–289): `integral_sub_sq_eq_variance_add`,
  `ae_iid_limits_of_probMeasuresOnIcc`, `uniformMixture_log_div_intrinsicVariance_ge`,
  `ae_uniformMixture_growthRates`,
  `ae_robbinsMixture_optimal_growthRates`,
  `toReal_klInfEq_dirac_one`, and `ae_ojMixture_suboptimal_growth_on_dirac_one`.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### Part 1: IID variance decomposition and `Q^ℕ`-almost-sure SLLN limits -/

section IidLimits

private lemma memLp_id_two_of_mem_probMeasuresOnIcc {Q : ProbabilityMeasure ℝ}
    (hQ : Q ∈ probMeasuresOnIcc) : MemLp (fun x : ℝ ↦ x) 2 (Q : Measure ℝ) :=
  MemLp.of_bound aestronglyMeasurable_id 1 <| (mem_probMeasuresOnIcc_iff.mp hQ).mono fun _ hx ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2

/-- Any `[0, 1]`-supported probability measure has integrable identity function. -/
theorem integrable_id_of_mem_probMeasuresOnIcc {Q : ProbabilityMeasure ℝ}
    (hQ : Q ∈ probMeasuresOnIcc) : Integrable (fun x : ℝ ↦ x) (Q : Measure ℝ) :=
  (memLp_id_two_of_mem_probMeasuresOnIcc hQ).integrable one_le_two

/-- Any `[0, 1]`-supported probability measure has integrable centered coordinate `x ↦ x - m₀`. -/
theorem integrable_sub_const_of_mem_probMeasuresOnIcc {Q : ProbabilityMeasure ℝ}
    (hQ : Q ∈ probMeasuresOnIcc) (m₀ : ℝ) : Integrable (fun x : ℝ ↦ x - m₀) (Q : Measure ℝ) :=
  (integrable_id_of_mem_probMeasuresOnIcc hQ).sub (integrable_const m₀)

/-- Any `[0, 1]`-supported probability measure has integrable squared deviation `(x - m₀)^2`. -/
theorem integrable_sub_sq_of_mem_probMeasuresOnIcc {Q : ProbabilityMeasure ℝ}
    (hQ : Q ∈ probMeasuresOnIcc) (m₀ : ℝ) :
    Integrable (fun x : ℝ ↦ (x - m₀) ^ 2) (Q : Measure ℝ) :=
  Integrable.of_bound ((continuous_id.sub continuous_const |>.pow 2).aestronglyMeasurable)
    ((1 + |m₀|) ^ 2) <| (mem_probMeasuresOnIcc_iff.mp hQ).mono fun _ hx ↦ by
      rw [Real.norm_eq_abs, abs_sq]
      exact sq_le_sq' (by linarith [hx.1, le_abs_self m₀]) (by linarith [hx.2, neg_le_abs m₀])

/-- Exact variance decomposition `∫ (x - m₀)^2 dQ = Var(Q) + (m - m₀)^2` for `Q` on `[0, 1]`. -/
theorem integral_sub_sq_eq_variance_add {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ probMeasuresOnIcc)
    (m₀ : ℝ) :
    ∫ x, (x - m₀) ^ 2 ∂(Q : Measure ℝ) =
      ProbabilityTheory.variance (fun x : ℝ ↦ x) (Q : Measure ℝ) +
        (∫ x, x ∂(Q : Measure ℝ) - m₀) ^ 2 := by
  have hid := integrable_id_of_mem_probMeasuresOnIcc hQ
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (Q : Measure ℝ) := by
    simpa using integrable_sub_sq_of_mem_probMeasuresOnIcc hQ 0
  have hvar := ProbabilityTheory.variance_eq_sub (memLp_id_two_of_mem_probMeasuresOnIcc hQ)
  have hsub : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * m₀ * x) (Q : Measure ℝ) :=
    hsq.sub (hid.const_mul _)
  simp only [Pi.pow_apply] at hvar
  rw [show (fun x ↦ (x - m₀) ^ 2) = fun x ↦ x ^ 2 - 2 * m₀ * x + m₀ ^ 2 by ext; ring,
    integral_add hsub (integrable_const _), integral_sub hsq (hid.const_mul _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hvar]; ring

/-- Positivity of `Var(Q) + (m - m₀)^2` whenever `m ≠ m₀`. -/
theorem v_pos_of_integral_ne {Q : ProbabilityMeasure ℝ} {m₀ : ℝ}
    (hne : ∫ x, x ∂(Q : Measure ℝ) ≠ m₀) :
    0 < ProbabilityTheory.variance (fun x : ℝ ↦ x) (Q : Measure ℝ) +
      (∫ x, x ∂(Q : Measure ℝ) - m₀) ^ 2 :=
  add_pos_of_nonneg_of_pos (ProbabilityTheory.variance_nonneg _ _)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

private lemma tendsto_div_of_div_nat {f g : ℕ → ℝ} {L₁ L₂ : ℝ} (hL₂ : L₂ ≠ 0)
    (hf : Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (𝓝 L₁))
    (hg : Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop (𝓝 L₂)) :
    Tendsto (fun n : ℕ ↦ f n / g n) atTop (𝓝 (L₁ / L₂)) :=
  (hf.div hg hL₂).congr' (eventually_atTop.mpr ⟨1, fun _ hn ↦
    div_div_div_cancel_right₀ (Nat.cast_pos.mpr hn).ne' _ _⟩)

/-- Under `Q^ℕ` with `Q ∈ probMeasuresOnIcc`, `m₀ ∈ (0, 1)`, and `m ≠ m₀`, almost every path
lies in `[0, 1]^ℕ` and satisfies all asymptotic SLLN and `klInfEq` limits. -/
theorem ae_iid_limits_of_probMeasuresOnIcc {Q : ProbabilityMeasure ℝ}
    (hQ : Q ∈ probMeasuresOnIcc) {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hne : ∫ x, x ∂(Q : Measure ℝ) ≠ m₀) :
    let m : ℝ := ∫ x, x ∂(Q : Measure ℝ)
    let v : ℝ := ProbabilityTheory.variance (fun x : ℝ ↦ x) (Q : Measure ℝ) + (m - m₀) ^ 2
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ))
    ∀ᵐ ω ∂P, (∀ i : ℕ, ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (fun n : ℕ ↦ partialDrift ω m₀ n / (n : ℝ)) atTop (𝓝 (m - m₀)) ∧
      Tendsto (fun n : ℕ ↦ |partialDrift ω m₀ n| / (n : ℝ)) atTop (𝓝 |m - m₀|) ∧
      Tendsto (fun n : ℕ ↦ intrinsicVariance ω m₀ n / (n : ℝ)) atTop (𝓝 v) ∧
      Tendsto (intrinsicVariance ω m₀) atTop atTop ∧
      Tendsto (fun n ↦ |partialDrift ω m₀ n| / intrinsicVariance ω m₀ n) atTop (𝓝 (|m - m₀| / v)) ∧
      Tendsto (fun n ↦ |partialDrift ω m₀ n| / Real.sqrt (intrinsicVariance ω m₀ n)) atTop atTop ∧
      Tendsto (fun n ↦ Real.log (optimalWealth ω m₀ n) / (n : ℝ))
        atTop (𝓝 (klInfEq (Q : Measure ℝ) m₀).toReal) ∧
      Tendsto (fun n ↦ Real.log (optimalWealth ω m₀ n) / intrinsicVariance ω m₀ n)
        atTop (𝓝 ((klInfEq (Q : Measure ℝ) m₀).toReal / v)) := by
  intro m v P; have hv_pos := v_pos_of_integral_ne hne
  filter_upwards [ae_forall_mem_Icc_of_probMeasuresOnIcc hQ,
    TauCeti.Probability.strong_law_ae_infinitePi _ (integrable_sub_const_of_mem_probMeasuresOnIcc hQ
      m₀),
    TauCeti.Probability.strong_law_ae_infinitePi _ (integrable_sub_sq_of_mem_probMeasuresOnIcc hQ
      m₀), ae_tendsto_toReal_klInfEq_empiricalMeasure_sub_one hQ ⟨hm0, hm1⟩] with
    ω hIcc hS_raw hV_raw hkl
  have hS_lim : Tendsto (fun n : ℕ ↦ partialDrift ω m₀ n / (n : ℝ)) atTop (𝓝 (m - m₀)) := by
    rw [integral_sub (integrable_id_of_mem_probMeasuresOnIcc hQ) (integrable_const m₀),
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hS_raw
    exact hS_raw.congr fun _ ↦ by rw [smul_eq_mul, inv_mul_eq_div, partialDrift_def]
  have hS_abs : Tendsto (fun n : ℕ ↦ |partialDrift ω m₀ n| / (n : ℝ)) atTop (𝓝 |m - m₀|) :=
    hS_lim.abs.congr fun n ↦ by rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hV_div : Tendsto (fun n : ℕ ↦ intrinsicVariance ω m₀ n / (n : ℝ)) atTop (𝓝 v) :=
    ((integral_sub_sq_eq_variance_add hQ m₀) ▸ hV_raw).congr fun _ ↦ by
      rw [smul_eq_mul, inv_mul_eq_div, intrinsicVariance_def]
  have hlog_n : Tendsto (fun n ↦ Real.log (optimalWealth ω m₀ n) / (n : ℝ))
      atTop (𝓝 (klInfEq (Q : Measure ℝ) m₀).toReal) := hkl.congr' <| eventually_atTop.mpr
    ⟨1, fun n hn ↦ by dsimp only; rw [log_optimalWealth_eq_mul_toReal_klInfEq_empiricalMeasure hn
      hm0 hm1 fun i _ ↦ hIcc i, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']⟩
  refine ⟨hIcc, hS_lim, hS_abs, hV_div, (hV_div.pos_mul_atTop hv_pos
    tendsto_natCast_atTop_atTop).congr' (eventually_atTop.mpr ⟨1, fun _ hn ↦ div_mul_cancel₀ _
      (Nat.cast_pos.mpr hn).ne'⟩), tendsto_div_of_div_nat hv_pos.ne' hS_abs hV_div,
    ((hS_abs.div ((Real.continuous_sqrt.tendsto v).comp hV_div) (Real.sqrt_pos.mpr
      hv_pos).ne').pos_mul_atTop (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (Real.sqrt_pos.mpr
      hv_pos)) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        simp only [Pi.div_apply, Function.comp_apply]
        rw [sqrt_div (intrinsicVariance_nonneg ω m₀ n), div_div_div_eq, div_mul_eq_mul_div,
          mul_assoc, mul_self_sqrt hn_pos.le, mul_comm (n : ℝ) _,
          mul_div_mul_right _ _ hn_pos.ne']⟩),
    hlog_n, tendsto_div_of_div_nat hv_pos.ne' hlog_n hV_div⟩

end IidLimits

/-! ### Part 2: Mixture upper bounds and uniform-mixture growth rates (`eq:loggrowthrate`) -/

section UniformGrowthRates

/-- Pathwise upper bound `W_n^{(1)} ≤ W^*_n` on `[0, 1]`. -/
theorem uniformMixtureWealth_le_optimalWealth {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) : uniformMixtureWealth X m₀ n ≤ optimalWealth X m₀ n := by
  have hd : 0 < uniformPriorDensity m₀ := mul_pos hm0 (sub_pos.mpr hm1)
  rw [uniformMixtureWealth_def, mixtureWealth_def, betInterval_def]
  refine (setIntegral_mono_on ((continuous_singleBetWealth X m₀ n).mul
    continuous_const).integrableOn_Icc continuous_const.integrableOn_Icc measurableSet_Icc
    fun _ hlam ↦ mul_le_mul_of_nonneg_right (singleBetWealth_le_optimalWealth
      ((betInterval_def m₀).symm ▸ hlam)) hd.le).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal
    (sub_nonneg.mpr (by linarith [one_div_pos.mpr hm0, one_div_pos.mpr (sub_pos.mpr hm1)])),
    uniformPriorDensity_def]; field_simp [hm0.ne', (sub_pos.mpr hm1).ne']; ring

/-- Unconditional nonnegativity of the uniform mixture regret `R_n^{(1)} ≥ 0`. -/
theorem regret_uniformMixtureWealth_nonneg {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ regret (uniformMixtureWealth X m₀) X m₀ n :=
  sub_nonneg.mpr <| Real.log_le_log (uniformMixtureWealth_pos hm0 hm1 hX)
    (uniformMixtureWealth_le_optimalWealth hm0 hm1)

/-- Pathwise upper bound `W_n ≤ W^*_n` for `robbinsMixtureWealth`. -/
theorem robbinsMixtureWealth_le_optimalWealth {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    robbinsMixtureWealth X m₀ n ≤ optimalWealth X m₀ n := by
  rw [robbinsMixtureWealth_def, mixtureWealth_def]
  refine (setIntegral_mono_on (singleBetWealth_mul_robbinsPrior_integrableOn X hm0 hm1 n)
    ((robbinsPrior_integrableOn_betInterval hm0 hm1).const_mul _) measurableSet_Icc fun _ hlam ↦
      mul_le_mul_of_nonneg_right (singleBetWealth_le_optimalWealth hlam)
        (robbinsPrior_nonneg hm0 hm1 hlam)).trans_eq ?_
  rw [integral_const_mul, robbinsPrior_integral_betInterval hm0 hm1, mul_one]

/-- Unconditional nonnegativity `0 ≤ R_n` for `robbinsMixtureWealth` on `[0, 1]`. -/
theorem regret_robbinsMixtureWealth_nonneg {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ regret (robbinsMixtureWealth X m₀) X m₀ n :=
  sub_nonneg.mpr <| Real.log_le_log (robbinsMixtureWealth_pos hm0 hm1 hX)
    (robbinsMixtureWealth_le_optimalWealth hm0 hm1)

private lemma tendsto_const_add_mul_log_add_one_div_real (C A : ℝ) :
    Tendsto (fun x : ℝ ↦ (C + A * Real.log (1 + x)) / x) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)).congr
      fun _ ↦ by simp only [Function.comp_apply, id_eq, pow_one, one_mul]; ring
  exact (show Tendsto (fun x : ℝ ↦ C / x + A * (Real.log (1 + x) / x)) atTop (𝓝 0) by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add (tendsto_const_nhds.mul hlog)).congr'
    (eventually_atTop.mpr ⟨1, fun x _ ↦ by field_simp [show x ≠ 0 by linarith]⟩)

private lemma tendsto_growthRates_of_regret_squeeze {W X : ℕ → ℝ} {m₀ L v C₀ C₁ : ℝ}
    (hv_pos : 0 < v)
    (hV_div : Tendsto (fun n : ℕ ↦ intrinsicVariance X m₀ n / (n : ℝ)) atTop (𝓝 v))
    (hopt : Tendsto (fun n : ℕ ↦ Real.log (optimalWealth X m₀ n) / (n : ℝ)) atTop (𝓝 L))
    (hR_lo : ∀ n : ℕ, C₀ ≤ regret W X m₀ n)
    (hR_hi : ∀ n : ℕ, regret W X m₀ n ≤ Real.log (1 + (n : ℝ)) + C₁) :
    Tendsto (fun n : ℕ ↦ Real.log (W n) / (n : ℝ)) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ ↦ Real.log (W n) / intrinsicVariance X m₀ n) atTop (𝓝 (L / v)) ∧
      Tendsto (fun n : ℕ ↦ regret W X m₀ n / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ regret W X m₀ n / intrinsicVariance X m₀ n) atTop (𝓝 0) := by
  have hreg_n : Tendsto (fun n : ℕ ↦ regret W X m₀ n / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_div_atTop_nhds_zero_nat C₀)
      (((tendsto_const_add_mul_log_add_one_div_real C₁ 1).comp tendsto_natCast_atTop_atTop).congr
        fun _ ↦ by simp [add_comm C₁])
      (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right (hR_lo n) (Nat.cast_nonneg n))
      (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right (hR_hi n) (Nat.cast_nonneg n))
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (W n) / (n : ℝ)) atTop (𝓝 L) :=
    (by simpa using hopt.sub hreg_n : Tendsto (fun n ↦ Real.log (optimalWealth X m₀ n) / n -
      regret W X m₀ n / n) atTop (𝓝 L)).congr fun _ ↦ by rw [regret_def, sub_div]; ring
  exact ⟨hlog_n, tendsto_div_of_div_nat hv_pos.ne' hlog_n hV_div, hreg_n,
    by simpa using tendsto_div_of_div_nat hv_pos.ne' hreg_n hV_div⟩

/-- Pathwise self-normalized log-wealth lower bound for `uniformMixtureWealth`
(`eq:loggrowthrate`). -/
theorem uniformMixture_log_div_intrinsicVariance_ge {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hV : 0 < intrinsicVariance X m₀ n) :
    ((n : ℝ) / intrinsicVariance X m₀ n) *
        (klInfEq (TauCeti.Probability.empiricalMeasure X (n - 1) : Measure ℝ) m₀).toReal -
        Real.log (1 + (n : ℝ)) / intrinsicVariance X m₀ n ≤
      Real.log (uniformMixtureWealth X m₀ n) / intrinsicVariance X m₀ n := by
  have hreg := uniformMixture_regret_le_log_add_one hm0 hm1 hX (n := n)
  rw [regret_def, log_optimalWealth_eq_mul_toReal_klInfEq_empiricalMeasure hn hm0 hm1 hX] at hreg
  simpa only [sub_div, div_mul_eq_mul_div] using div_le_div_of_nonneg_right (show (n : ℝ) *
    (klInfEq (TauCeti.Probability.empiricalMeasure X (n - 1) : Measure ℝ) m₀).toReal -
    Real.log (1 + (n : ℝ)) ≤ Real.log (uniformMixtureWealth X m₀ n) by linarith) hV.le

/-- Asymptotic growth rates and vanishing regret rates (`eq:loggrowthrate`) for
`uniformMixtureWealth` under `Q^ℕ`. -/
theorem ae_uniformMixture_growthRates {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ probMeasuresOnIcc)
    {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hne : ∫ x, x ∂(Q : Measure ℝ) ≠ m₀) :
    let v : ℝ := ProbabilityTheory.variance (fun x : ℝ ↦ x) (Q : Measure ℝ) +
      (∫ x, x ∂(Q : Measure ℝ) - m₀) ^ 2
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ)),
      Tendsto (fun n : ℕ ↦ Real.log (uniformMixtureWealth ω m₀ n) / (n : ℝ)) atTop
        (𝓝 (klInfEq (Q : Measure ℝ) m₀).toReal) ∧
      Tendsto (fun n : ℕ ↦ Real.log (uniformMixtureWealth ω m₀ n) / intrinsicVariance ω m₀ n) atTop
        (𝓝 ((klInfEq (Q : Measure ℝ) m₀).toReal / v)) ∧
      Tendsto (fun n : ℕ ↦ regret (uniformMixtureWealth ω m₀) ω m₀ n / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ regret (uniformMixtureWealth ω m₀) ω m₀ n / intrinsicVariance ω m₀ n)
        atTop (𝓝 0) ∧
      (((klInfEq (Q : Measure ℝ) m₀).toReal / v : ℝ) : EReal) ≤ Filter.liminf (fun n ↦
        ((Real.log (uniformMixtureWealth ω m₀ n) / intrinsicVariance ω m₀ n : ℝ) : EReal))
        atTop ∧
      (((klInfEq (Q : Measure ℝ) m₀).toReal : ℝ) : EReal) ≤ Filter.liminf (fun n ↦
        ((Real.log (uniformMixtureWealth ω m₀ n) / (n : ℝ) : ℝ) : EReal)) atTop := by
  intro v; filter_upwards [ae_iid_limits_of_probMeasuresOnIcc hQ hm0 hm1 hne] with
    ω ⟨hIcc, _, _, hV_div, _, _, _, hlog_n, _⟩
  obtain ⟨hl_n, hl_V, hr_n, hr_V⟩ := tendsto_growthRates_of_regret_squeeze (C₁ := 0)
    (v_pos_of_integral_ne hne) hV_div hlog_n
    (fun n ↦ regret_uniformMixtureWealth_nonneg hm0 hm1 fun i _ ↦ hIcc i)
    (fun n ↦ by simpa using uniformMixture_regret_le_log_add_one hm0 hm1 fun i _ ↦ hIcc i)
  exact ⟨hl_n, hl_V, hr_n, hr_V, (EReal.tendsto_coe.mpr hl_V).liminf_eq.ge,
    (EReal.tendsto_coe.mpr hl_n).liminf_eq.ge⟩

end UniformGrowthRates

/-! ### Part 3: Remark 1 compact floor and `O(ln n)` regret -/

section RemarkOneLogRegret

private lemma robbinsPrior_ge_boundary_floor_pos {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hpos : 0 < lam) (hhi : lam ≤ 1 / (1 - m₀)) :
    betaLow m₀ * robbinsConstant / (2 * Real.log (6.6 * Real.exp 1) * robbinsConstant ^ 2) ≤
      robbinsPrior m₀ lam := by
  have hrc := robbinsConstant_pos; have h1m : 0 < 1 - m₀ := sub_pos.mpr hm1
  have := one_lt_log_six_point_six_mul_exp
  have hbd := robbinsPrior_mul_abs_boundary hm0 hm1 (Or.inr rfl)
  rw [abs_of_pos (one_div_pos.mpr h1m)] at hbd
  have hval : robbinsPrior m₀ (1 / (1 - m₀)) = (1 - m₀) * robbinsConstant /
      (2 * Real.log (6.6 * Real.exp 1) * robbinsConstant ^ 2) := by
    have hmul := congrArg (· * (1 - m₀)) hbd
    rw [mul_assoc, one_div_mul_cancel h1m.ne', mul_one] at hmul; rw [hmul]; ring
  exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (betaLow_le_one_sub m₀) hrc.le)
    (by positivity)).trans hval.symm.le).trans
    (robbinsPrior_antitoneOn_pos hm1 ⟨hpos, hhi⟩ ⟨one_div_pos.mpr h1m, le_rfl⟩ hhi)

/-- Global compact-domain positive floor on `robbinsPrior` over `betInterval m₀ \ {0}`. -/
theorem robbinsPrior_ge_boundary_floor {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betInterval m₀) (hne : lam ≠ 0) :
    betaLow m₀ * robbinsConstant / (2 * Real.log (6.6 * Real.exp 1) * robbinsConstant ^ 2) ≤
      robbinsPrior m₀ lam := by
  rw [mem_betInterval_iff] at hlam; rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hfl := robbinsPrior_ge_boundary_floor_pos (sub_pos.mpr hm1) (by linarith)
      (neg_pos.mpr hneg) (by rw [sub_sub_cancel]; linarith)
    rwa [show betaLow (1 - m₀) = betaLow m₀ by rw [betaLow_def, betaLow_def, sub_sub_cancel,
      min_comm], ← robbinsPrior_neg_arg, neg_neg] at hfl
  · exact robbinsPrior_ge_boundary_floor_pos hm0 hm1 hpos hlam.2

/-- Comparison between `robbinsMixtureWealth` and `lebesgueMixtureWealth` on `[0, 1]` paths. -/
theorem robbinsMixtureWealth_ge_mul_lebesgue {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    (betaLow m₀ / (2 * Real.log (6.6 * Real.exp 1) * robbinsConstant)) *
        lebesgueMixtureWealth X m₀ n ≤ robbinsMixtureWealth X m₀ n := by
  let c := betaLow m₀ / (2 * Real.log (6.6 * Real.exp 1) * robbinsConstant)
  have hc_eq : c = betaLow m₀ * robbinsConstant / (2 * Real.log (6.6 * Real.exp 1) *
      robbinsConstant ^ 2) := by dsimp only [c]; field_simp [robbinsConstant_pos.ne']
  rw [lebesgueMixtureWealth_def, robbinsMixtureWealth_def, mixtureWealth_def, mixtureWealth_def,
    ← integral_const_mul]
  refine integral_mono_ae
    (((continuous_singleBetWealth X m₀ n).mul_const 1).integrableOn_Icc.const_mul c)
    (singleBetWealth_mul_robbinsPrior_integrableOn X hm0 hm1 n) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ lam : ℝ ∂volume, lam ≠ 0)] with lam hlam hne
  rw [mul_one, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hc_eq ▸ robbinsPrior_ge_boundary_floor hm0 hm1 hlam hne)
    (singleBetWealth_nonneg hm0 hm1 hX hlam)

/-- Universal `O(ln n)` regret upper bound for `robbinsMixtureWealth` on every `[0, 1]` path. -/
theorem robbinsMixture_regret_le_log_add_one {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤ Real.log (1 + (n : ℝ)) +
      Real.log (2 * Real.log (6.6 * Real.exp 1) * robbinsConstant * betaHigh m₀) := by
  have hbl := betaLow_pos hm0 hm1; have hbu := betaHigh_pos hm0 hm1
  have hrc := robbinsConstant_pos; have := one_lt_log_six_point_six_mul_exp
  set K := 2 * log (6.6 * exp 1) * robbinsConstant * betaHigh m₀; have hK : 0 < K := by positivity
  have hopt := optimalWealth_pos (X := X) hm0 hm1 n; have h1n : (0 : ℝ) < 1 + n := by positivity
  have hprod : (betaLow m₀ / (2 * Real.log (6.6 * Real.exp 1) * robbinsConstant)) *
      (1 / (m₀ * (1 - m₀)) * optimalWealth X m₀ n / (1 + (n : ℝ))) =
      optimalWealth X m₀ n / ((1 + (n : ℝ)) * K) := by
    have : 0 < m₀ * (1 - m₀) := mul_pos hm0 (sub_pos.mpr hm1)
    dsimp only [K]; rw [(betaLow_mul_betaHigh m₀).symm]; field_simp [hbl.ne', hbu.ne', hrc.ne']
  have hlog := Real.log_le_log (div_pos hopt (mul_pos h1n hK)) (hprod ▸
    ((mul_le_mul_of_nonneg_left (lebesgueMixtureWealth_ge hm0 hm1 hX) (by positivity)).trans
      (robbinsMixtureWealth_ge_mul_lebesgue hm0 hm1 hX)))
  rw [Real.log_div hopt.ne' (mul_pos h1n hK).ne', Real.log_mul h1n.ne' hK.ne', regret_def] at *
  linarith

/-- Combined Remark 1 (`\label{rem:lognRobbinsregret}`, lines 176–177) bound: in each of the four
drift branches of `robbinsMixture_regret_four_branch`, `regret (robbinsMixtureWealth X m₀) X m₀ n`
is bounded by `min` of the Theorem 1 bound and the universal `O(ln n)` bound. -/
theorem robbinsMixture_regret_le_min_four_branch_log_add_one {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    let L := Real.log (1 + (n : ℝ)) +
      Real.log (2 * Real.log (6.6 * Real.exp 1) * robbinsConstant * betaHigh m₀)
    (|partialDrift X m₀ n| < Real.sqrt (2 * intrinsicVariance X m₀ n) →
        optimalBet X m₀ n ∈ betIntervalInterior m₀ →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤ min
          (2 / betaLow m₀ ^ 2 + 1 + Real.log (8 / robbinsConstant) +
            Real.log (Real.log (14 * Real.exp 1 * betaHigh m₀ /
              betaLow m₀ * Real.sqrt (1 + intrinsicVariance X m₀ n))) +
            2 * Real.log (Real.log (Real.log (14 * Real.exp 1 * betaHigh m₀ /
              betaLow m₀ * Real.sqrt (1 + intrinsicVariance X m₀ n))))) L) ∧
      (|partialDrift X m₀ n| < Real.sqrt (2 * intrinsicVariance X m₀ n) →
        optimalBet X m₀ n ∈ betIntervalBoundary m₀ →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤ min
          (1 / betaLow m₀ ^ 2 -
            Real.log (robbinsConstant / (4 * Real.log (6.6 * Real.exp 1) * robbinsConstant ^ 2)))
          L) ∧
      (0 < intrinsicVariance X m₀ n →
        Real.sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| →
        |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤ min
          (1 + Real.log (4 / robbinsConstant) +
            Real.log (Real.log (14 * Real.exp 1 /
              betaLow m₀ * (1 + Real.sqrt (intrinsicVariance X m₀ n)))) +
            Real.log (20 * |partialDrift X m₀ n| /
              (3 * Real.sqrt ((4 / 3) * |partialDrift X m₀ n| + 2 * intrinsicVariance X m₀ n))) +
            2 * Real.log (Real.log (Real.log (14 * Real.exp 1 /
              betaLow m₀ * (1 + Real.sqrt (intrinsicVariance X m₀ n)))))) L) ∧
      (Real.sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| →
        (betaLow m₀ / 5) * intrinsicVariance X m₀ n < |partialDrift X m₀ n| →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤ min
          ((1 / 2) * Real.log (optimalWealth X m₀ n) + Real.log 4 +
            Real.log (Real.log (6.6 * Real.exp 1)) +
            Real.log (Real.log (Real.log (6.6 * Real.exp 1))) +
            2 * Real.log (2 * betaHigh m₀ + 5 / betaLow m₀)) L) := by
  intro L
  obtain ⟨h1, h2, h3, h4⟩ := robbinsMixture_regret_four_branch hm0 hm1 hX
  have hL : regret (robbinsMixtureWealth X m₀) X m₀ n ≤ L :=
    robbinsMixture_regret_le_log_add_one hm0 hm1 hX
  exact ⟨fun hs hi ↦ le_min (h1 hs hi) hL, fun hs hb ↦ le_min (h2 hs hb) hL,
    fun hv hl hh ↦ le_min (h3 hv hl hh) hL, fun hl hg ↦ le_min (h4 hl hg) hL⟩

/-- Combined Remark 1 (`\label{rem:lognRobbinsregret}`, lines 176–177) conditional `villeEvent`
regret bound: on `villeEvent (robbinsMixtureWealth X m₀) α`, `regret` is bounded by `min` of the
Theorem 1 `O(ln ln V_n)` bound and the universal `O(ln n)` bound. -/
theorem robbinsMixture_regret_le_min_ville_log_add_one {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    ∃ C : ℝ, ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      ∀ (X : ℕ → ℝ) (n : ℕ), 1 ≤ n → (∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) →
        villeEvent (robbinsMixtureWealth X m₀) α →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤ min
          (Real.log (1 / α) + C +
            (4 / 3) * Real.log (Real.log (14 * Real.exp 1 /
              betaLow m₀ * (1 + Real.sqrt (intrinsicVariance X m₀ n)))) +
            (8 / 3) * Real.log (Real.log (Real.log (14 * Real.exp 1 /
              betaLow m₀ * (1 + Real.sqrt (intrinsicVariance X m₀ n))))))
          (Real.log (1 + (n : ℝ)) +
            Real.log (2 * Real.log (6.6 * Real.exp 1) * robbinsConstant * betaHigh m₀)) := by
  obtain ⟨C, hC⟩ := robbinsMixture_regret_ville m₀ ⟨hm0, hm1⟩
  exact ⟨C, fun α hα X n hn hX hv ↦ le_min (hC α hα X n hn hX hv)
    (robbinsMixture_regret_le_log_add_one hm0 hm1 hX)⟩

end RemarkOneLogRegret

/-! ### Part 4: Section 5 modified Robbins optimal growth (`eq:modrobbinsgrowthrate`) and
Orabona–Jun separation on `δ_1` -/

section RobbinsGrowthAndOrabonaJunComparison

/-- The point mass `δ_1` belongs to `probMeasuresOnIcc`. -/
theorem dirac_one_mem_probMeasuresOnIcc :
    (Measure.dirac (1 : ℝ)).toProbabilityMeasure ∈ probMeasuresOnIcc := by
  rw [mem_probMeasuresOnIcc_iff, Measure.coe_toProbabilityMeasure, ae_iff]
  change (Measure.dirac (1 : ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0
  simp [Measure.dirac_apply' _ measurableSet_Icc.compl]

private lemma ae_eq_const_one_of_infinitePi_dirac_one :
    ∀ᵐ ω ∂Measure.infinitePi
      (fun _ : ℕ ↦ ((Measure.dirac (1 : ℝ)).toProbabilityMeasure : Measure ℝ)),
      ω = fun _ : ℕ ↦ (1 : ℝ) := by
  have h1 : ∀ᵐ x ∂((Measure.dirac (1 : ℝ)).toProbabilityMeasure : Measure ℝ), x = 1 := by
    rw [Measure.coe_toProbabilityMeasure, ae_iff,
      show ({x : ℝ | ¬ x = 1} : Set ℝ) = ({(1 : ℝ)}ᶜ) by ext; simp]
    rw [Measure.dirac_apply' (1 : ℝ) (measurableSet_singleton (1 : ℝ)).compl]
    simp
  exact (ae_all_iff.mpr fun i ↦
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ ((Measure.dirac (1 : ℝ)).toProbabilityMeasure : Measure ℝ))
      i).quasiMeasurePreserving.ae h1).mono fun _ h ↦ funext h

/-- Optimal asymptotic growth rates and vanishing regret rates
for `robbinsMixtureWealth` under `Q^ℕ` for every `Q ∈ probMeasuresOnIcc` with mean `≠ m₀`. -/
theorem ae_robbinsMixture_optimal_growthRates {Q : ProbabilityMeasure ℝ}
    (hQ : Q ∈ probMeasuresOnIcc) {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hne : ∫ x, x ∂(Q : Measure ℝ) ≠ m₀) :
    let v : ℝ := ProbabilityTheory.variance (fun x : ℝ ↦ x) (Q : Measure ℝ) +
      (∫ x, x ∂(Q : Measure ℝ) - m₀) ^ 2
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ)),
      Tendsto (fun n ↦ Real.log (robbinsMixtureWealth ω m₀ n) / (n : ℝ)) atTop
        (𝓝 (klInfEq (Q : Measure ℝ) m₀).toReal) ∧
      Tendsto (fun n ↦ Real.log (robbinsMixtureWealth ω m₀ n) / intrinsicVariance ω m₀ n) atTop
        (𝓝 ((klInfEq (Q : Measure ℝ) m₀).toReal / v)) ∧
      Tendsto (fun n ↦ regret (robbinsMixtureWealth ω m₀) ω m₀ n / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ regret (robbinsMixtureWealth ω m₀) ω m₀ n / intrinsicVariance ω m₀ n)
        atTop (𝓝 0) := by
  intro v; filter_upwards [ae_iid_limits_of_probMeasuresOnIcc hQ hm0 hm1 hne] with
    ω ⟨hIcc, _, _, hV_div, _, _, _, hlog_n, _⟩
  exact tendsto_growthRates_of_regret_squeeze (v_pos_of_integral_ne hne) hV_div hlog_n
    (fun n ↦ regret_robbinsMixtureWealth_nonneg hm0 hm1 fun i _ ↦ hIcc i)
    (fun n ↦ robbinsMixture_regret_le_log_add_one hm0 hm1 fun i _ ↦ hIcc i)

/-- Exact evaluation `(klInfEq δ_1 m₀).toReal = ln (1 / m₀)` for `m₀ ∈ (0, 1)`. -/
theorem toReal_klInfEq_dirac_one {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    (klInfEq ((Measure.dirac (1 : ℝ)).toProbabilityMeasure : Measure ℝ) m₀).toReal =
      Real.log (1 / m₀) := by
  let Q : ProbabilityMeasure ℝ := (Measure.dirac (1 : ℝ)).toProbabilityMeasure
  have hne : ∫ x, x ∂(Q : Measure ℝ) ≠ m₀ := by
    dsimp only [Q]; rw [Measure.coe_toProbabilityMeasure, integral_dirac (fun x : ℝ ↦ x) 1]
    exact ne_of_gt hm1
  have hae_comb : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ)),
      ω = (fun _ : ℕ ↦ (1 : ℝ)) ∧
        Tendsto (fun n ↦ Real.log (optimalWealth ω m₀ n) / (n : ℝ)) atTop
          (𝓝 (klInfEq (Q : Measure ℝ) m₀).toReal) := by
    filter_upwards [ae_eq_const_one_of_infinitePi_dirac_one,
      ae_iid_limits_of_probMeasuresOnIcc dirac_one_mem_probMeasuresOnIcc hm0 hm1 hne] with
      ω hω1 ⟨_, _, _, _, _, _, _, hlog_n, _⟩
    exact ⟨hω1, hlog_n⟩
  obtain ⟨ω, hω1, hlog_n⟩ := hae_comb.exists
  rw [hω1] at hlog_n
  have hconst : Tendsto (fun n : ℕ ↦ Real.log (optimalWealth (fun _ ↦ 1) m₀ n) / (n : ℝ))
      atTop (𝓝 (Real.log (1 / m₀))) :=
    tendsto_const_nhds.congr' <| eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only
      rw [optimalWealth_const_one hm0 hm1 n, Real.log_pow,
        mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']⟩
  exact tendsto_nhds_unique hlog_n hconst

/-- Under `Q = δ_1` and `m₀ ∈ (0, 1)` (Section 5 `\label{sec:growthrate}`, line 288 and
Appendix C.2 `\label{rem:linearOJregret}`), `(klInfEq Q m₀).toReal = ln (1 / m₀)`, and
`Q^ℕ`-almost every path `ω` gives `ojMixtureWealth` linear regret
`-(n : ℝ) * ln (m₀ * (2 - m₀)) ≤ regret (ojMixtureWealth ω m₀) ω m₀ n` and strictly suboptimal
asymptotic growth rate `≤ ln (2 - m₀) < ln (1 / m₀) = (klInfEq Q m₀).toReal`, while both
`uniformMixtureWealth` and `robbinsMixtureWealth` attain the optimal growth rate
`(klInfEq Q m₀).toReal = ln (1 / m₀)`. -/
theorem ae_ojMixture_suboptimal_growth_on_dirac_one {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    let Q : ProbabilityMeasure ℝ := (Measure.dirac (1 : ℝ)).toProbabilityMeasure
    Q ∈ probMeasuresOnIcc ∧
      (klInfEq (Q : Measure ℝ) m₀).toReal = Real.log (1 / m₀) ∧
      0 < -Real.log (m₀ * (2 - m₀)) ∧
      Real.log (2 - m₀) < Real.log (1 / m₀) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ)),
        (∀ n : ℕ, -(n : ℝ) * Real.log (m₀ * (2 - m₀)) ≤
          regret (ojMixtureWealth ω m₀) ω m₀ n) ∧
        Filter.limsup (fun n : ℕ ↦ ((Real.log (ojMixtureWealth ω m₀ n) / (n : ℝ) : ℝ) : EReal))
          atTop ≤ ((Real.log (2 - m₀) : ℝ) : EReal) ∧
        Filter.liminf (fun n : ℕ ↦ ((Real.log (ojMixtureWealth ω m₀ n) / (n : ℝ) : ℝ) : EReal))
          atTop ≤ ((Real.log (2 - m₀) : ℝ) : EReal) ∧
        Tendsto (fun n : ℕ ↦ Real.log (uniformMixtureWealth ω m₀ n) / (n : ℝ)) atTop
          (𝓝 (klInfEq (Q : Measure ℝ) m₀).toReal) ∧
        Tendsto (fun n : ℕ ↦ Real.log (robbinsMixtureWealth ω m₀ n) / (n : ℝ)) atTop
          (𝓝 (klInfEq (Q : Measure ℝ) m₀).toReal) := by
  intro Q
  have hQ := dirac_one_mem_probMeasuresOnIcc
  have hne : ∫ x, x ∂(Q : Measure ℝ) ≠ m₀ := by
    dsimp only [Q]; rw [Measure.coe_toProbabilityMeasure, integral_dirac (fun x : ℝ ↦ x) 1]
    exact ne_of_gt hm1
  obtain ⟨_, hreg, hslope, hlt, hlimsup, hliminf⟩ := ojMixture_linear_regret_on_ones hm0 hm1
  refine ⟨hQ, toReal_klInfEq_dirac_one hm0 hm1, hslope, hlt, ?_⟩
  filter_upwards [ae_eq_const_one_of_infinitePi_dirac_one,
    ae_uniformMixture_growthRates hQ hm0 hm1 hne,
    ae_robbinsMixture_optimal_growthRates hQ hm0 hm1 hne] with
    ω hω1 ⟨hu, _⟩ ⟨hr, _⟩
  rw [hω1] at hu hr ⊢
  exact ⟨hreg, hlimsup, hliminf, hu, hr⟩

end RobbinsGrowthAndOrabonaJunComparison

end Papers.arxiv_2604_20172
