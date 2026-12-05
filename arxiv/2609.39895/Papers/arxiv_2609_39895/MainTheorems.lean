module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Exact
   Noise Limits for Bounded Scalar Stabilization Experiments", arXiv:2609.39895 (v1),
   https://arxiv.org/abs/2609.39895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_39895.IndividualDesign
public import «Papers».arxiv_2609_39895.BoundedSpectralDesign
public import «Papers».arxiv_2609_39895.LongHorizon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Common-Certificate Construction, Exact Scalar Noise Limits, and Individual Long-Horizon Limit

Formalizes Section IV-D (`\label{sec:construction}`), Theorem 1 (`\label{thm:main}`), the
threshold comparison remarks (`main.tex` paragraph 17), and Theorem 2
(`\label{thm:individual-limit}`) of Peregudin and Dinh (`arXiv:2609.39895v1`).

## Main declarations

* `Papers.«arxiv-2609.39895».drift_comparison_identity`,
  `Papers.«arxiv-2609.39895».drift_comparison_pos`: pointwise comparison
  `\eqref{eq:drift-comparison}` between the trigonometric kernel at drift `a ≥ 0` and the stable
  reference `r = a / M²`.
* `Papers.«arxiv-2609.39895».common_eventually_achieves`: periodic bounded-input construction
  achieving common-gain and common-quadratic stabilization for all sufficiently large horizons
  at any subcritical noise level `0 ≤ ε < |b| uBar / (1 + max 1 |a|)`.
* `Papers.«arxiv-2609.39895».noiseThreshold_commonGain_tendsto`,
  `Papers.«arxiv-2609.39895».noiseThreshold_commonQuadratic_tendsto`: convergence `\eqref{eq:limit}`
  of `ε_2(T)` and `ε_3(T)` to `commonCeilingFormula a b uBar`.
* `Papers.«arxiv-2609.39895».globalNoiseCeiling_individual_eq`,
  `Papers.«arxiv-2609.39895».globalNoiseCeiling_commonGain_eq`,
  `Papers.«arxiv-2609.39895».globalNoiseCeiling_commonQuadratic_eq`,
  `Papers.«arxiv-2609.39895».not_isSuccessfulInput_of_ge_globalNoiseCeiling_all`,
  `Papers.«arxiv-2609.39895».exists_singleSample_successfulInput_individual_of_lt`,
  `Papers.«arxiv-2609.39895».exact_scalar_noise_limits`: **Theorem 1** (`\label{thm:main}`,
  `\eqref{eq:individual-ceiling}`, `\eqref{eq:common-ceiling}`, `\eqref{eq:limit}`), including
  all-horizon `T ≥ 0` impossibility and `T = 1` achievability for `|a| ≥ 1`.
* `Papers.«arxiv-2609.39895».commonCeilingFormula_eq_individualCeilingFormula_iff`,
  `Papers.«arxiv-2609.39895».individualCeilingFormula_div_commonCeilingFormula_of_one_le_abs`,
  `Papers.«arxiv-2609.39895».globalNoiseCeiling_commonGain_eq_commonQuadratic`,
  `Papers.«arxiv-2609.39895».globalNoiseCeiling_commonGain_le_individual`,
  `Papers.«arxiv-2609.39895».globalNoiseCeiling_commonGain_lt_individual`,
  `Papers.«arxiv-2609.39895».globalNoiseCeiling_commonGain_eq_individual_iff`,
  `Papers.«arxiv-2609.39895».globalNoiseCeiling_individual_div_commonGain_of_one_le_abs`,
  `Papers.«arxiv-2609.39895».globalNoiseCeiling_ratio_unbounded`: ceiling comparison remarks
  (`main.tex` paragraph 17) directly on `globalNoiseCeiling`.
* `Papers.«arxiv-2609.39895».individual_long_horizon_limit`,
  `Papers.«arxiv-2609.39895».individual_long_horizon_limit_lt_globalNoiseCeiling_of_one_lt_abs`:
  **Theorem 2** (`\label{thm:individual-limit}`, `\eqref{eq:individual-limit}`).
* `Papers.«arxiv-2609.39895».exact_scalar_noise_limits_nondegenerate_witness`: non-degenerate
  witness at `(a, b, uBar) = (2, 1, 1)` demonstrating Theorem 1, Theorem 2, single-sample
  achievability at `ε = 2/5`, and eventual impossibility at `ε = 2/5`.

## Source correspondence

* Section IV-D (`\eqref{eq:drift-comparison}`): `drift_comparison_identity`,
  `drift_comparison_pos`, `common_eventually_achieves`, `noiseThreshold_commonGain_tendsto`,
  `noiseThreshold_commonQuadratic_tendsto`.
* Theorem 1 (`\label{thm:main}`, `\eqref{eq:individual-ceiling}`, `\eqref{eq:common-ceiling}`,
  `\eqref{eq:limit}`): `globalNoiseCeiling_individual_eq`, `globalNoiseCeiling_commonGain_eq`,
  `globalNoiseCeiling_commonQuadratic_eq`, `exists_successfulInput_of_lt_globalNoiseCeiling`,
  `exists_singleSample_successfulInput_individual_of_lt`,
  `not_isSuccessfulInput_of_ge_globalNoiseCeiling`,
  `not_isSuccessfulInput_of_ge_globalNoiseCeiling_all`, `exact_scalar_noise_limits`.
* Ceiling comparisons (`main.tex` paragraphs 15, 17, 41):
  `globalNoiseCeiling_commonGain_eq_commonQuadratic`,
  `globalNoiseCeiling_commonGain_le_individual`,
  `globalNoiseCeiling_commonQuadratic_le_individual`,
  `globalNoiseCeiling_commonGain_lt_individual`,
  `globalNoiseCeiling_commonQuadratic_lt_individual`,
  `globalNoiseCeiling_commonGain_eq_individual_iff`,
  `globalNoiseCeiling_commonQuadratic_eq_individual_iff`,
  `globalNoiseCeiling_individual_div_commonGain_of_one_le_abs`,
  `globalNoiseCeiling_individual_div_commonQuadratic_of_one_le_abs`,
  `globalNoiseCeiling_ratio_unbounded`.
* Theorem 2 (`\label{thm:individual-limit}`, `\eqref{eq:individual-limit}`):
  `individual_long_horizon_limit`, `individual_long_horizon_limit_lt_ceiling_of_one_lt_abs`,
  `individual_long_horizon_limit_lt_globalNoiseCeiling_of_one_lt_abs`,
  `exact_scalar_noise_limits_nondegenerate_witness`.
-/

public section

namespace Papers.arxiv_2609_39895

/-! ### Section IV-D: Drift Comparison and Common-Certificate Achievability -/

/-- Pointwise algebraic identity for the drift comparison `\eqref{eq:drift-comparison}`:
`M² D_{a / M²}(ω) - D_a(ω) = (M² - 1)(1 - a² / M²)`. -/
theorem drift_comparison_identity {a M : ℝ} (hM : M ≠ 0) (omega : ℝ) :
    M ^ 2 * trigKernel (a / M ^ 2) omega - trigKernel a omega =
      (M ^ 2 - 1) * (1 - a ^ 2 / M ^ 2) := by
  simp only [trigKernel_def]
  field_simp [hM]
  ring

/-- Positivity in the drift comparison `\eqref{eq:drift-comparison}`: when `0 ≤ a` and
`max 1 a < M`, `M² D_{a / M²}(ω) - D_a(ω) > 0` for all frequencies `ω`. -/
theorem drift_comparison_pos {a M : ℝ} (ha : 0 ≤ a) (hM : max 1 a < M) (omega : ℝ) :
    0 < M ^ 2 * trigKernel (a / M ^ 2) omega - trigKernel a omega := by
  have hM1 : 1 < M := lt_of_le_of_lt (le_max_left 1 a) hM
  have hMa : a < M := lt_of_le_of_lt (le_max_right 1 a) hM
  have hM0 : M ≠ 0 := (lt_trans zero_lt_one hM1).ne'
  rw [drift_comparison_identity hM0 omega]
  have h1 : 0 < M ^ 2 - 1 := by nlinarith
  have h2 : 0 < 1 - a ^ 2 / M ^ 2 := by
    have ha2 : a ^ 2 < M ^ 2 := by nlinarith
    have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM0
    rw [sub_pos, div_lt_one hM2]
    exact ha2
  exact mul_pos h1 h2

private lemma spectral_integrand_mono {M da dr dl : ℝ} (hM : 0 < M)
    (hda : 0 ≤ da) (hdl : 0 ≤ dl) (hcmp : da ≤ M ^ 2 * dr) :
    (M⁻¹ * dl) / (dr + M⁻¹ * dl) ≤ (M * dl) / (da + M * dl) := by
  by_cases hdl0 : dl = 0
  · simp [hdl0]
  · have hdl_pos : 0 < dl := lt_of_le_of_ne hdl (Ne.symm hdl0)
    have hden1 : 0 < da + M * dl := by positivity
    have hden2 : 0 < M ^ 2 * dr + M * dl := by linarith
    have hid : (M⁻¹ * dl) / (dr + M⁻¹ * dl) = (M * dl) / (M ^ 2 * dr + M * dl) := by
      have hdr_pos : 0 < dr + M⁻¹ * dl := by
        have h1 : 0 < M * dl := mul_pos hM hdl_pos
        have h2 : 0 < M ^ 2 * dr + M * dl := hden2
        have h3 : dr + M⁻¹ * dl = (M ^ 2 * dr + M * dl) / M ^ 2 := by
          field_simp [hM.ne']
        rw [h3]
        exact div_pos h2 (sq_pos_of_pos hM)
      field_simp [hM.ne', hden2.ne', hdr_pos.ne']
    rw [hid]
    exact div_le_div_of_nonneg_left (mul_pos hM hdl_pos).le hden1 (by linarith)

private lemma trigKernel_fourierFreq_pos_of_zero_mean {a : ℝ} (ha : 0 ≤ a)
    {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q) (hmean : ∑ k ∈ Finset.range p, q k = 0) :
    ∀ j ∈ Finset.range p, dftCoeff p q j ≠ 0 → 0 < trigKernel a (fourierFreq p j) := by
  rw [isPeriodicSeq_def] at hp
  intro j hj hne
  have hj_lt : j < p := Finset.mem_range.mp hj
  by_cases ha1 : a = 1
  · subst ha1
    by_cases hj0 : j = 0
    · subst hj0
      have hdft0 : dftCoeff p q 0 = 0 := by
        rw [dftCoeff_def]
        have hsum0 : (∑ k ∈ Finset.range p, (q k : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) * (k : ℂ) / (p : ℂ))) =
            0 := by
          simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
          exact_mod_cast hmean
        rw [hsum0, mul_zero]
      exact absurd hdft0 hne
    · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1
      have hfreq_pos : 0 < fourierFreq p j := by
        rw [fourierFreq_def]
        exact div_pos (mul_pos (by positivity) (Nat.cast_pos.mpr hj_pos)) hp_pos
      have hfreq_lt : fourierFreq p j < 2 * Real.pi := by
        rw [fourierFreq_def, div_lt_iff₀ hp_pos]
        have hj_real : (j : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hj_lt
        nlinarith [Real.pi_pos]
      have hcos_ne : Real.cos (fourierFreq p j) ≠ 1 := by
        intro hcos1
        have heq := (Real.cos_eq_one_iff_of_lt_of_lt
          (by linarith [Real.pi_pos]) hfreq_lt).mp hcos1
        linarith
      have hcos_lt : Real.cos (fourierFreq p j) < 1 :=
        lt_of_le_of_ne (Real.cos_le_one _) hcos_ne
      rw [trigKernel_def]
      linarith
  · rw [trigKernel_def]
    have hcos : Real.cos (fourierFreq p j) ≤ 1 := Real.cos_le_one _
    have hsq : 0 < (1 - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ha1))
    nlinarith

private lemma common_eventually_achieves_nonneg {a delta : ℝ} (ha : 0 ≤ a)
    (hdelta0 : 0 ≤ delta) (hdelta : delta < 1 / (1 + max 1 a)) :
    ∃ (p : ℕ) (q : ℕ → ℝ) (T₀ : ℕ), 1 ≤ T₀ ∧
      IsPeriodicSeq p q ∧
      (∀ k : ℕ, q k = 1 ∨ q k = -1) ∧
      ∀ T : ℕ, T₀ ≤ T →
        IsSuccessfulInput .commonGain a 1 1 T q delta ∧
          IsSuccessfulInput .commonQuadratic a 1 1 T q delta := by
  have hmax1 : 1 ≤ max 1 a := le_max_left 1 a
  have h1m_pos : 0 < 1 + max 1 a := by linarith
  have hslack_pos : 0 < 1 - delta * (1 + max 1 a) := by
    have hmul := (lt_div_iff₀ h1m_pos).mp hdelta
    linarith
  let epsM : ℝ := (1 - delta * (1 + max 1 a)) / (2 * (delta + 1))
  have hepsM_pos : 0 < epsM := by positivity
  let M : ℝ := max 1 a + epsM
  have hM_gt : max 1 a < M := by dsimp [M]; linarith
  have hM1 : 1 < M := lt_of_le_of_lt hmax1 hM_gt
  have hMa : a < M := lt_of_le_of_lt (le_max_right 1 a) hM_gt
  have hM_pos : 0 < M := lt_trans zero_lt_one hM1
  have h1M_pos : 0 < 1 + M := by linarith
  have hdelta_lt_M : delta < 1 / (1 + M) := by
    rw [lt_div_iff₀ h1M_pos]
    have h1 : delta * epsM < (1 - delta * (1 + max 1 a)) / 2 := by
      dsimp [epsM]
      have h2 : delta * ((1 - delta * (1 + max 1 a)) / (2 * (delta + 1))) =
          (delta / (delta + 1)) * ((1 - delta * (1 + max 1 a)) / 2) := by
        field_simp
      rw [h2]
      have hfrac : delta / (delta + 1) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      nlinarith
    dsimp [M]
    nlinarith
  let r : ℝ := a / M ^ 2
  have hr0 : 0 ≤ r := div_nonneg ha (sq_nonneg M)
  have hr1 : r < 1 := by
    rw [div_lt_one (sq_pos_of_pos hM_pos)]
    nlinarith
  have hkap_pos : 0 < 1 / (1 + M) - (1 + M) * delta ^ 2 := by
    have h1 : (1 + M) * delta < 1 := by linarith [(lt_div_iff₀ h1M_pos).mp hdelta_lt_M]
    have hsq : ((1 + M) * delta) ^ 2 < 1 := by nlinarith [mul_nonneg h1M_pos.le hdelta0]
    rw [sub_pos, lt_div_iff₀ h1M_pos]
    linarith
  let kappa : ℝ := (1 / (1 + M) - (1 + M) * delta ^ 2) / 2
  have hkappa : 0 < kappa := by positivity
  obtain ⟨p, q, hp, hq, hmean, hdesign⟩ := bounded_spectral_design hr0 hr1 hkappa
  have hpos_freq := trigKernel_fourierFreq_pos_of_zero_mean ha hp hmean
  obtain ⟨C, hC⟩ := periodic_finite_record_bound hM_pos hp hpos_freq
  have htau_mem : M⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨inv_nonneg.mpr hM_pos.le, ?_⟩
    rw [inv_eq_one_div, div_le_one hM_pos]
    exact hM1.le
  have htau_val : M⁻¹ / (1 + M⁻¹) = 1 / (1 + M) := by
    have hden : 1 + M⁻¹ ≠ 0 := by positivity
    field_simp [hM_pos.ne', hden, h1M_pos.ne']
    ring
  have hJ_lb : ∀ T : ℕ, 1 ≤ T → ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      (T : ℝ) * (1 / (1 + M) - kappa) - C ≤ energyFunctional a M lam T q := by
    intro T hT lam hlam
    have hsum_cmp :
        ∑ j ∈ Finset.range p,
          (M⁻¹ * trigKernel lam (fourierFreq p j)) /
            (trigKernel r (fourierFreq p j) + M⁻¹ * trigKernel lam (fourierFreq p j)) *
            Complex.normSq (dftCoeff p q j) ≤
        ∑ j ∈ Finset.range p,
          (M * trigKernel lam (fourierFreq p j)) /
            (trigKernel a (fourierFreq p j) + M * trigKernel lam (fourierFreq p j)) *
            Complex.normSq (dftCoeff p q j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcmp := (drift_comparison_pos ha hM_gt (fourierFreq p j)).le
      have hspec := spectral_integrand_mono (dr := trigKernel r (fourierFreq p j)) hM_pos
        (trigKernel_nonneg a (fourierFreq p j))
        (trigKernel_nonneg lam (fourierFreq p j)) (by dsimp [r]; linarith)
      exact mul_le_mul_of_nonneg_right hspec (Complex.normSq_nonneg _)
    have hdes := hdesign lam hlam M⁻¹ htau_mem
    rw [htau_val] at hdes
    have hC_T := hC T hT lam hlam
    have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    nlinarith
  let T₀ : ℕ := max 1 (Nat.floor (max 0 C / kappa) + 1)
  refine ⟨p, q, T₀, le_max_left _ _, hp, hq, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hqb : isBoundedInput 1 T q := by
    rw [isBoundedInput_def]
    intro k _
    rcases hq k with hk | hk <;> simp [hk]
  have hC_strict : C < kappa * (T : ℝ) := by
    have hfloor : max 0 C / kappa < (T : ℝ) := by
      have hle1 : Nat.floor (max 0 C / kappa) + 1 ≤ T := le_trans (le_max_right _ _) hT
      have hlt2 : max 0 C / kappa < (Nat.floor (max 0 C / kappa) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hle3 : ((Nat.floor (max 0 C / kappa) + 1 : ℕ) : ℝ) ≤ (T : ℝ) :=
        Nat.cast_le.mpr hle1
      push_cast at hle3
      linarith
    have hmul := (div_lt_iff₀ hkappa).mp hfloor
    linarith [le_max_right (0 : ℝ) C]
  have hJ_cert : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      (1 + M) * delta ^ 2 * (T : ℝ) < energyFunctional a M lam T q := by
    intro lam hlam
    have hlb := hJ_lb T hT1 lam hlam
    have hdiff : (1 / (1 + M) - kappa) - (1 + M) * delta ^ 2 = kappa := by
      dsimp [kappa]; ring
    nlinarith
  exact ⟨sufficient_energy_certificate hM_pos hdelta0 hqb hJ_cert,
    sufficient_energy_certificate_commonQuadratic hM_pos hdelta0 hqb hJ_cert⟩

private theorem common_eventually_achieves_norm {a delta : ℝ}
    (hdelta0 : 0 ≤ delta) (hdelta : delta < 1 / (1 + max 1 |a|)) :
    ∃ (p : ℕ) (q : ℕ → ℝ) (T₀ : ℕ), 1 ≤ T₀ ∧
      IsPeriodicSeq p q ∧
      (∀ k : ℕ, q k = 1 ∨ q k = -1) ∧
      ∀ T : ℕ, T₀ ≤ T →
        IsSuccessfulInput .commonGain a 1 1 T q delta ∧
          IsSuccessfulInput .commonQuadratic a 1 1 T q delta := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha] at hdelta
    exact common_eventually_achieves_nonneg ha hdelta0 hdelta
  · push Not at ha
    have hneg_a : 0 ≤ -a := by linarith
    rw [abs_of_neg ha] at hdelta
    obtain ⟨p, q', T₀, hT₀, hp', hq', hsucc'⟩ :=
      common_eventually_achieves_nonneg hneg_a hdelta0 hdelta
    let q : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) * q' k
    refine ⟨2 * p, q, T₀, hT₀, ?_, ?_, fun T hT ↦ ?_⟩
    · have hp1 : 1 ≤ p := (isPeriodicSeq_def p q').mp hp' |>.1
      rw [isPeriodicSeq_def]
      refine ⟨by omega, fun k ↦ ?_⟩
      dsimp [q]
      have hpow : (-1 : ℝ) ^ (k + 2 * p + 1) = (-1 : ℝ) ^ (k + 1) := by
        have hadd : k + 2 * p + 1 = (k + 1) + 2 * p := by ring
        rw [hadd, pow_add, pow_mul]
        norm_num
      have hq_per : q' (k + 2 * p) = q' k := hp'.add_mul 2 k
      rw [hpow, hq_per]
    · intro k
      dsimp [q]
      rcases neg_one_pow_eq_or ℝ (k + 1) with hk | hk <;> rcases hq' k with hq1 | hq1 <;>
        simp [hk, hq1]
    · have hsucc_T := hsucc' T hT
      have hcg : IsSuccessfulInput .commonGain (-(-a)) 1 1 T q delta :=
        (isSuccessfulInput_neg_drift_iff (lvl := .commonGain) (a := -a)
          (q := q')).mp hsucc_T.1
      have hcq : IsSuccessfulInput .commonQuadratic (-(-a)) 1 1 T q delta :=
        (isSuccessfulInput_neg_drift_iff (lvl := .commonQuadratic) (a := -a)
          (q := q')).mp hsucc_T.2
      rw [neg_neg] at hcg hcq
      exact ⟨hcg, hcq⟩

/-- **Common-certificate subcritical achievability (Section IV-D)**: for every `a ∈ ℝ`, `b ≠ 0`,
`uBar > 0`, and `0 ≤ ε < |b| uBar / (1 + max 1 |a|)`, there exist `T₀ ≥ 1` and a fixed bounded
input `u` that achieves both common-gain stabilization (`i = 2`) and a common quadratic Lyapunov
certificate (`i = 3`) for all integer horizons `T ≥ T₀`. -/
theorem common_eventually_achieves {a b uBar eps : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar)
    (heps0 : 0 ≤ eps) (heps : eps < commonCeilingFormula a b uBar) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∃ u : ℕ → ℝ, ∀ T : ℕ, T₀ ≤ T →
      IsSuccessfulInput .commonGain a b uBar T u eps ∧
        IsSuccessfulInput .commonQuadratic a b uBar T u eps := by
  have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
  have hsgn_sq : (b / |b|) * (b / |b|) = 1 := by
    have habs : |b| * |b| = b * b := abs_mul_abs_self b
    field_simp [hb, abs_ne_zero.mpr hb]
    linarith
  have hdelta0 : 0 ≤ eps / (|b| * uBar) := div_nonneg heps0 hbu.le
  have hdelta : eps / (|b| * uBar) < 1 / (1 + max 1 |a|) := by
    rw [commonCeilingFormula_def] at heps
    rw [div_lt_div_iff₀ hbu (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at heps
    linarith
  obtain ⟨_, q, T₀, hT₀, _, _, hsucc⟩ := common_eventually_achieves_norm hdelta0 hdelta
  refine ⟨T₀, hT₀, fun k ↦ (b / |b|) * uBar * q k, fun T hT ↦ ?_⟩
  have hq_eq : (fun k ↦ (b / |b|) * ((b / |b|) * uBar * q k / uBar)) = q := by
    ext k
    have h1 : (b / |b|) * uBar * q k / uBar = (b / |b|) * q k := by
      field_simp [huBar.ne']
    rw [h1, ← mul_assoc, hsgn_sq, one_mul]
  have hcg := hsucc T hT |>.1
  have hcq := hsucc T hT |>.2
  rw [← hq_eq] at hcg hcq
  exact ⟨(isSuccessfulInput_norm_iff hb huBar).mpr hcg,
    (isSuccessfulInput_norm_iff hb huBar).mpr hcq⟩

/-- Every subcritical noise level `0 ≤ ε < ε_2^⋆` is eventually below `ε_2(T)`. -/
theorem commonCeilingFormula_le_liminf_noiseThreshold_commonGain {a b uBar eps : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (heps0 : 0 ≤ eps)
    (heps : eps < commonCeilingFormula a b uBar) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T → eps ≤ noiseThreshold .commonGain a b uBar T := by
  obtain ⟨T₀, hT₀, u, hsucc⟩ := common_eventually_achieves hb huBar heps0 heps
  refine ⟨T₀, hT₀, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := le_trans hT₀ hT
  have hbdd : BddAbove { r : ℝ | ∃ u' : ℕ → ℝ, IsSuccessfulInput .commonGain a b uBar T u' r } :=
    ⟨commonCeilingFormula a b uBar, fun r ⟨u', hr⟩ ↦ by
      by_contra hgt
      push Not at hgt
      exact not_isSuccessfulInput_commonGain_of_ge hb huBar hT1 u' hgt.le hr⟩
  rw [noiseThreshold_def]
  exact le_csSup hbdd ⟨u, (hsucc T hT).1⟩

/-- Every subcritical noise level `0 ≤ ε < ε_3^⋆` is eventually below `ε_3(T)`. -/
theorem commonCeilingFormula_le_liminf_noiseThreshold_commonQuadratic {a b uBar eps : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (heps0 : 0 ≤ eps)
    (heps : eps < commonCeilingFormula a b uBar) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧
      ∀ T : ℕ, T₀ ≤ T → eps ≤ noiseThreshold .commonQuadratic a b uBar T := by
  obtain ⟨T₀, hT₀, u, hsucc⟩ := common_eventually_achieves hb huBar heps0 heps
  refine ⟨T₀, hT₀, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := le_trans hT₀ hT
  have hbdd :
      BddAbove { r : ℝ | ∃ u' : ℕ → ℝ, IsSuccessfulInput .commonQuadratic a b uBar T u' r } :=
    ⟨commonCeilingFormula a b uBar, fun r ⟨u', hr⟩ ↦ by
      by_contra hgt
      push Not at hgt
      exact not_isSuccessfulInput_commonQuadratic_of_ge hb huBar hT1 u' hgt.le hr⟩
  rw [noiseThreshold_def]
  exact le_csSup hbdd ⟨u, (hsucc T hT).2⟩

/-- **Common-gain threshold convergence (`\eqref{eq:limit}`)**:
`lim_{T → ∞} ε_2(T) = |b| uBar / (1 + max 1 |a|)`. -/
theorem noiseThreshold_commonGain_tendsto {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar) :
    Filter.Tendsto (noiseThreshold .commonGain a b uBar) Filter.atTop
      (nhds (commonCeilingFormula a b uBar)) := by
  rw [Metric.tendsto_atTop]
  intro r hr
  set L : ℝ := commonCeilingFormula a b uBar
  have hL_pos : 0 < L := by
    dsimp [L]
    rw [commonCeilingFormula_def]
    positivity
  set lo : ℝ := max 0 (L - r / 2)
  have hlo0 : 0 ≤ lo := le_max_left 0 _
  have hlo_lt : lo < L := max_lt hL_pos (by linarith)
  obtain ⟨T₀, hT₀, hle⟩ := commonCeilingFormula_le_liminf_noiseThreshold_commonGain hb huBar
    hlo0 hlo_lt
  refine ⟨T₀, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := le_trans hT₀ hT
  have hlow : L - r / 2 ≤ noiseThreshold .commonGain a b uBar T :=
    le_trans (le_max_right 0 _) (hle T hT)
  have hup : noiseThreshold .commonGain a b uBar T ≤ L :=
    noiseThreshold_commonGain_le hb huBar hT1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Common-quadratic threshold convergence (`\eqref{eq:limit}`)**:
`lim_{T → ∞} ε_3(T) = |b| uBar / (1 + max 1 |a|)`. -/
theorem noiseThreshold_commonQuadratic_tendsto {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar) :
    Filter.Tendsto (noiseThreshold .commonQuadratic a b uBar) Filter.atTop
      (nhds (commonCeilingFormula a b uBar)) := by
  rw [Metric.tendsto_atTop]
  intro r hr
  set L : ℝ := commonCeilingFormula a b uBar
  have hL_pos : 0 < L := by
    dsimp [L]
    rw [commonCeilingFormula_def]
    positivity
  set lo : ℝ := max 0 (L - r / 2)
  have hlo0 : 0 ≤ lo := le_max_left 0 _
  have hlo_lt : lo < L := max_lt hL_pos (by linarith)
  obtain ⟨T₀, hT₀, hle⟩ := commonCeilingFormula_le_liminf_noiseThreshold_commonQuadratic hb huBar
    hlo0 hlo_lt
  refine ⟨T₀, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := le_trans hT₀ hT
  have hlow : L - r / 2 ≤ noiseThreshold .commonQuadratic a b uBar T :=
    le_trans (le_max_right 0 _) (hle T hT)
  have hup : noiseThreshold .commonQuadratic a b uBar T ≤ L :=
    noiseThreshold_commonQuadratic_le hb huBar hT1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Theorem 1 (`\label{thm:main}`): Exact Scalar Noise Limits -/

private theorem individualCeilingFormula_pos {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar) :
    0 < individualCeilingFormula a b uBar := by
  rw [individualCeilingFormula_def]
  split_ifs <;> positivity

private theorem commonCeilingFormula_pos {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar) :
    0 < commonCeilingFormula a b uBar := by
  rw [commonCeilingFormula_def]
  positivity

/-- Exact global ceiling for individual stabilizability (`\eqref{eq:individual-ceiling}`):
`ε_1^⋆ = individualCeilingFormula a b uBar`. -/
theorem globalNoiseCeiling_individual_eq {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar) :
    globalNoiseCeiling .individual a b uBar = individualCeilingFormula a b uBar := by
  rw [globalNoiseCeiling_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨noiseThreshold .individual a b uBar 1, 1, le_rfl, rfl⟩ ?_ ?_
  · rintro r ⟨T, hT, rfl⟩
    exact noiseThreshold_individual_le hb huBar hT
  · intro w hw
    let w' : ℝ := max 0 w
    have hw'0 : 0 ≤ w' := le_max_left 0 w
    have hw'_lt : w' < individualCeilingFormula a b uBar :=
      max_lt (individualCeilingFormula_pos hb huBar) hw
    let mid : ℝ := (w' + individualCeilingFormula a b uBar) / 2
    have hmid0 : 0 ≤ mid := by
      dsimp [mid]
      linarith [individualCeilingFormula_pos (a := a) hb huBar]
    have hmid_lt : mid < individualCeilingFormula a b uBar := by dsimp [mid]; linarith
    have hw_lt_mid : w < mid := lt_of_le_of_lt (le_max_right 0 w) (by dsimp [mid, w']; linarith)
    obtain ⟨T, hT, u, hsucc⟩ := exists_successfulInput_individual_of_lt hb huBar hmid0 hmid_lt
    have hbdd : BddAbove
        { eps : ℝ | ∃ u' : ℕ → ℝ, IsSuccessfulInput .individual a b uBar T u' eps } :=
      ⟨individualCeilingFormula a b uBar, fun eps ⟨u', hu'⟩ ↦ by
        by_contra hgt
        push Not at hgt
        exact not_isSuccessfulInput_individual_of_ge hb huBar hT u' hgt.le hu'⟩
    refine ⟨noiseThreshold .individual a b uBar T, ⟨T, hT, rfl⟩, ?_⟩
    rw [noiseThreshold_def]
    exact lt_of_lt_of_le hw_lt_mid (le_csSup hbdd ⟨u, hsucc⟩)

/-- Exact global ceiling for common-gain stabilization (`\eqref{eq:common-ceiling}`):
`ε_2^⋆ = commonCeilingFormula a b uBar`. -/
theorem globalNoiseCeiling_commonGain_eq {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar) :
    globalNoiseCeiling .commonGain a b uBar = commonCeilingFormula a b uBar := by
  rw [globalNoiseCeiling_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨noiseThreshold .commonGain a b uBar 1, 1, le_rfl, rfl⟩ ?_ ?_
  · rintro r ⟨T, hT, rfl⟩
    exact noiseThreshold_commonGain_le hb huBar hT
  · intro w hw
    let w' : ℝ := max 0 w
    have hw'0 : 0 ≤ w' := le_max_left 0 w
    have hw'_lt : w' < commonCeilingFormula a b uBar :=
      max_lt (commonCeilingFormula_pos hb huBar) hw
    let mid : ℝ := (w' + commonCeilingFormula a b uBar) / 2
    have hmid0 : 0 ≤ mid := by
      dsimp [mid]
      linarith [commonCeilingFormula_pos (a := a) hb huBar]
    have hmid_lt : mid < commonCeilingFormula a b uBar := by dsimp [mid]; linarith
    have hw_lt_mid : w < mid := lt_of_le_of_lt (le_max_right 0 w) (by dsimp [mid, w']; linarith)
    obtain ⟨T, hT, hle⟩ := commonCeilingFormula_le_liminf_noiseThreshold_commonGain hb huBar
      hmid0 hmid_lt
    exact ⟨noiseThreshold .commonGain a b uBar T, ⟨T, hT, rfl⟩,
      lt_of_lt_of_le hw_lt_mid (hle T le_rfl)⟩

/-- Exact global ceiling for common quadratic certificates (`\eqref{eq:common-ceiling}`):
`ε_3^⋆ = commonCeilingFormula a b uBar`. -/
theorem globalNoiseCeiling_commonQuadratic_eq {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar) :
    globalNoiseCeiling .commonQuadratic a b uBar = commonCeilingFormula a b uBar := by
  rw [globalNoiseCeiling_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨noiseThreshold .commonQuadratic a b uBar 1, 1, le_rfl, rfl⟩ ?_ ?_
  · rintro r ⟨T, hT, rfl⟩
    exact noiseThreshold_commonQuadratic_le hb huBar hT
  · intro w hw
    let w' : ℝ := max 0 w
    have hw'0 : 0 ≤ w' := le_max_left 0 w
    have hw'_lt : w' < commonCeilingFormula a b uBar :=
      max_lt (commonCeilingFormula_pos hb huBar) hw
    let mid : ℝ := (w' + commonCeilingFormula a b uBar) / 2
    have hmid0 : 0 ≤ mid := by
      dsimp [mid]
      linarith [commonCeilingFormula_pos (a := a) hb huBar]
    have hmid_lt : mid < commonCeilingFormula a b uBar := by dsimp [mid]; linarith
    have hw_lt_mid : w < mid := lt_of_le_of_lt (le_max_right 0 w) (by dsimp [mid, w']; linarith)
    obtain ⟨T, hT, hle⟩ := commonCeilingFormula_le_liminf_noiseThreshold_commonQuadratic hb huBar
      hmid0 hmid_lt
    exact ⟨noiseThreshold .commonQuadratic a b uBar T, ⟨T, hT, rfl⟩,
      lt_of_lt_of_le hw_lt_mid (hle T le_rfl)⟩

/-- Every noise level strictly below `ε_i^⋆` admits a finite successful experiment at level `i`. -/
theorem exists_successfulInput_of_lt_globalNoiseCeiling {lvl : CertLevel} {a b uBar eps : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (heps0 : 0 ≤ eps)
    (heps : eps < globalNoiseCeiling lvl a b uBar) :
    ∃ T : ℕ, 1 ≤ T ∧ ∃ u : ℕ → ℝ, IsSuccessfulInput lvl a b uBar T u eps := by
  cases lvl with
  | individual =>
    rw [globalNoiseCeiling_individual_eq hb huBar] at heps
    exact exists_successfulInput_individual_of_lt hb huBar heps0 heps
  | commonGain =>
    rw [globalNoiseCeiling_commonGain_eq hb huBar] at heps
    obtain ⟨T₀, hT₀, u, hsucc⟩ := common_eventually_achieves hb huBar heps0 heps
    exact ⟨T₀, hT₀, u, (hsucc T₀ le_rfl).1⟩
  | commonQuadratic =>
    rw [globalNoiseCeiling_commonQuadratic_eq hb huBar] at heps
    obtain ⟨T₀, hT₀, u, hsucc⟩ := common_eventually_achieves hb huBar heps0 heps
    exact ⟨T₀, hT₀, u, (hsucc T₀ le_rfl).2⟩

/-- At or above `ε_i^⋆`, every bounded input at every finite horizon `T ≥ 1` fails at level `i`. -/
theorem not_isSuccessfulInput_of_ge_globalNoiseCeiling {lvl : CertLevel} {a b uBar eps : ℝ}
    {T : ℕ} (hb : b ≠ 0) (huBar : 0 < uBar) (hT : 1 ≤ T) (u : ℕ → ℝ)
    (heps : globalNoiseCeiling lvl a b uBar ≤ eps) :
    ¬ IsSuccessfulInput lvl a b uBar T u eps := by
  cases lvl with
  | individual =>
    rw [globalNoiseCeiling_individual_eq hb huBar] at heps
    exact not_isSuccessfulInput_individual_of_ge hb huBar hT u heps
  | commonGain =>
    rw [globalNoiseCeiling_commonGain_eq hb huBar] at heps
    exact not_isSuccessfulInput_commonGain_of_ge hb huBar hT u heps
  | commonQuadratic =>
    rw [globalNoiseCeiling_commonQuadratic_eq hb huBar] at heps
    exact not_isSuccessfulInput_commonQuadratic_of_ge hb huBar hT u heps

/-- At or above `ε_i^⋆`, every bounded input at every horizon `T : ℕ` (including `T = 0`)
fails at level `i`. -/
theorem not_isSuccessfulInput_of_ge_globalNoiseCeiling_all {lvl : CertLevel}
    {a b uBar eps : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar) (T : ℕ) (u : ℕ → ℝ)
    (heps : globalNoiseCeiling lvl a b uBar ≤ eps) :
    ¬ IsSuccessfulInput lvl a b uBar T u eps := by
  cases T with
  | zero => exact not_isSuccessfulInput_zero lvl a b uBar u eps
  | succ T =>
    exact not_isSuccessfulInput_of_ge_globalNoiseCeiling hb huBar (Nat.succ_pos T) u heps

/-- For `|a| ≥ 1`, a single sample (`T = 1`) achieves every subcritical individual noise
level `0 ≤ ε < ε_1^⋆`. -/
theorem exists_singleSample_successfulInput_individual_of_lt {a b uBar eps : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (ha : 1 ≤ |a|) (heps0 : 0 ≤ eps)
    (heps : eps < globalNoiseCeiling .individual a b uBar) :
    ∃ u : ℕ → ℝ, IsSuccessfulInput .individual a b uBar 1 u eps := by
  have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
  have hsgn_sq : (b / |b|) * (b / |b|) = 1 := by
    have habs : |b| * |b| = b * b := abs_mul_abs_self b
    field_simp [hb, abs_ne_zero.mpr hb]
    linarith
  rw [globalNoiseCeiling_individual_eq hb huBar, individualCeilingFormula_def] at heps
  split_ifs at heps with hlt
  · linarith
  · have hdelta0 : 0 ≤ eps / (|b| * uBar) := div_nonneg heps0 hbu.le
    have hdelta : eps / (|b| * uBar) < 1 / 2 := by
      rw [div_lt_iff₀ hbu]
      linarith
    refine ⟨fun _ ↦ (b / |b|) * uBar, ?_⟩
    rw [isSuccessfulInput_norm_iff hb huBar]
    have hq_eq : (fun _ : ℕ ↦ (b / |b|) * ((b / |b|) * uBar / uBar)) = fun _ ↦ 1 := by
      ext _
      have h1 : (b / |b|) * uBar / uBar = b / |b| := mul_div_cancel_right₀ _ huBar.ne'
      rw [h1, hsgn_sq]
    rw [hq_eq]
    exact singleSample_achieves_unstable hdelta0 hdelta

/-- **Theorem 1 (Exact scalar noise limits, `\label{thm:main}`)**: exact closed-form global
ceilings `\eqref{eq:individual-ceiling}` and `\eqref{eq:common-ceiling}`, strict achievability below
each ceiling, impossibility at and above each ceiling at all horizons `T ≥ 1`, and convergence
`\eqref{eq:limit}` of the finite-horizon common-certificate thresholds along all integer
horizons. -/
theorem exact_scalar_noise_limits {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar) :
    globalNoiseCeiling .individual a b uBar = individualCeilingFormula a b uBar ∧
    globalNoiseCeiling .commonGain a b uBar = commonCeilingFormula a b uBar ∧
    globalNoiseCeiling .commonQuadratic a b uBar = commonCeilingFormula a b uBar ∧
    (∀ (lvl : CertLevel) (eps : ℝ), 0 ≤ eps → eps < globalNoiseCeiling lvl a b uBar →
      ∃ T : ℕ, 1 ≤ T ∧ ∃ u : ℕ → ℝ, IsSuccessfulInput lvl a b uBar T u eps) ∧
    (∀ (lvl : CertLevel) (eps : ℝ) (T : ℕ), 1 ≤ T → ∀ u : ℕ → ℝ,
      globalNoiseCeiling lvl a b uBar ≤ eps → ¬ IsSuccessfulInput lvl a b uBar T u eps) ∧
    Filter.Tendsto (noiseThreshold .commonGain a b uBar) Filter.atTop
      (nhds (commonCeilingFormula a b uBar)) ∧
    Filter.Tendsto (noiseThreshold .commonQuadratic a b uBar) Filter.atTop
      (nhds (commonCeilingFormula a b uBar)) := by
  refine ⟨globalNoiseCeiling_individual_eq hb huBar,
    globalNoiseCeiling_commonGain_eq hb huBar,
    globalNoiseCeiling_commonQuadratic_eq hb huBar,
    fun _ _ heps0 heps ↦ exists_successfulInput_of_lt_globalNoiseCeiling hb huBar heps0 heps,
    fun _ _ _ hT u heps ↦ not_isSuccessfulInput_of_ge_globalNoiseCeiling hb huBar hT u heps,
    noiseThreshold_commonGain_tendsto hb huBar,
    noiseThreshold_commonQuadratic_tendsto hb huBar⟩

/-! ### Ceiling Comparisons (`main.tex` Paragraph 17) -/

/-- Individual stabilizability always tolerates at least as much noise as common certification. -/
theorem commonCeilingFormula_le_individualCeilingFormula {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) :
    commonCeilingFormula a b uBar ≤ individualCeilingFormula a b uBar := by
  have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
  rw [commonCeilingFormula_def, individualCeilingFormula_def]
  split_ifs with ha
  · have hmax : max 1 |a| = 1 := max_eq_left ha.le
    rw [hmax]
    have ha2 : a ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg a]
    have hsqrt_lt : Real.sqrt ((1 + a ^ 2) / 2) < 1 := by
      calc
        Real.sqrt ((1 + a ^ 2) / 2) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (by positivity) (by linarith)
        _ = 1 := Real.sqrt_one
    refine div_le_div_of_nonneg_left hbu.le (by positivity) (by linarith)
  · push Not at ha
    have hmax : max 1 |a| = |a| := max_eq_right ha
    rw [hmax]
    exact div_le_div_of_nonneg_left hbu.le (by norm_num) (by linarith)

/-- When `a ≠ ±1`, individual stabilizability tolerates strictly more noise than common
certification. -/
theorem commonCeilingFormula_lt_individualCeilingFormula {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (ha1 : a ≠ 1) (han1 : a ≠ -1) :
    commonCeilingFormula a b uBar < individualCeilingFormula a b uBar := by
  have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
  have habs_ne : |a| ≠ 1 := by
    intro h
    rcases abs_eq zero_le_one |>.mp h with hpos | hneg
    · exact ha1 hpos
    · exact han1 hneg
  rw [commonCeilingFormula_def, individualCeilingFormula_def]
  split_ifs with ha
  · rw [max_eq_left ha.le]
    have ha2 : a ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg a]
    have hsqrt_lt : Real.sqrt ((1 + a ^ 2) / 2) < 1 := by
      calc
        Real.sqrt ((1 + a ^ 2) / 2) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (by positivity) (by linarith)
        _ = 1 := Real.sqrt_one
    exact div_lt_div_of_pos_left hbu (by positivity) (by linarith)
  · push Not at ha
    have ha_gt : 1 < |a| := lt_of_le_of_ne ha (Ne.symm habs_ne)
    rw [max_eq_right ha]
    exact div_lt_div_of_pos_left hbu (by norm_num) (by linarith)

/-- The individual and common scalar noise ceilings agree if and only if `a = 1` or `a = -1`. -/
theorem commonCeilingFormula_eq_individualCeilingFormula_iff {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) :
    commonCeilingFormula a b uBar = individualCeilingFormula a b uBar ↔ a = 1 ∨ a = -1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    push Not at hne
    exact absurd heq (ne_of_lt (commonCeilingFormula_lt_individualCeilingFormula
      hb huBar hne.1 hne.2))
  · have habs : |a| = 1 := by
      rcases h with rfl | rfl <;> norm_num
    rw [commonCeilingFormula_def, individualCeilingFormula_def]
    split_ifs with hlt
    · linarith
    · rw [max_eq_right habs.ge, habs]
      norm_num

/-- For `|a| ≥ 1`, the ratio of the individual ceiling to the common ceiling equals `(1 + |a|)/2`,
which grows unboundedly with `|a|`. -/
theorem individualCeilingFormula_div_commonCeilingFormula_of_one_le_abs {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (ha : 1 ≤ |a|) :
    individualCeilingFormula a b uBar / commonCeilingFormula a b uBar = (1 + |a|) / 2 := by
  have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
  rw [individualCeilingFormula_def, commonCeilingFormula_def]
  split_ifs with hlt
  · linarith
  · rw [max_eq_right ha]
    have h1a : 1 + |a| ≠ 0 := by linarith
    field_simp [hbu.ne', h1a]

/-- The common-gain and common-quadratic global noise ceilings always coincide: `ε_2^⋆ = ε_3^⋆`.
-/
theorem globalNoiseCeiling_commonGain_eq_commonQuadratic {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) :
    globalNoiseCeiling .commonGain a b uBar = globalNoiseCeiling .commonQuadratic a b uBar := by
  rw [globalNoiseCeiling_commonGain_eq hb huBar, globalNoiseCeiling_commonQuadratic_eq hb huBar]

/-- Common-gain stabilization never exceeds individual stabilizability in noise ceiling:
`ε_2^⋆ ≤ ε_1^⋆`. -/
theorem globalNoiseCeiling_commonGain_le_individual {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) :
    globalNoiseCeiling .commonGain a b uBar ≤ globalNoiseCeiling .individual a b uBar := by
  rw [globalNoiseCeiling_commonGain_eq hb huBar, globalNoiseCeiling_individual_eq hb huBar]
  exact commonCeilingFormula_le_individualCeilingFormula hb huBar

/-- Common-quadratic stabilization never exceeds individual stabilizability in noise ceiling:
`ε_3^⋆ ≤ ε_1^⋆`. -/
theorem globalNoiseCeiling_commonQuadratic_le_individual {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) :
    globalNoiseCeiling .commonQuadratic a b uBar ≤ globalNoiseCeiling .individual a b uBar := by
  rw [globalNoiseCeiling_commonQuadratic_eq hb huBar, globalNoiseCeiling_individual_eq hb huBar]
  exact commonCeilingFormula_le_individualCeilingFormula hb huBar

/-- When `a ≠ ±1`, individual stabilizability strictly outperforms common-gain certification:
`ε_2^⋆ < ε_1^⋆`. -/
theorem globalNoiseCeiling_commonGain_lt_individual {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (ha1 : a ≠ 1) (han1 : a ≠ -1) :
    globalNoiseCeiling .commonGain a b uBar < globalNoiseCeiling .individual a b uBar := by
  rw [globalNoiseCeiling_commonGain_eq hb huBar, globalNoiseCeiling_individual_eq hb huBar]
  exact commonCeilingFormula_lt_individualCeilingFormula hb huBar ha1 han1

/-- When `a ≠ ±1`, individual stabilizability strictly outperforms common-quadratic certification:
`ε_3^⋆ < ε_1^⋆`. -/
theorem globalNoiseCeiling_commonQuadratic_lt_individual {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (ha1 : a ≠ 1) (han1 : a ≠ -1) :
    globalNoiseCeiling .commonQuadratic a b uBar < globalNoiseCeiling .individual a b uBar := by
  rw [globalNoiseCeiling_commonQuadratic_eq hb huBar, globalNoiseCeiling_individual_eq hb huBar]
  exact commonCeilingFormula_lt_individualCeilingFormula hb huBar ha1 han1

/-- The global common-gain and individual noise ceilings agree if and only if `a = 1` or `a = -1`.
-/
theorem globalNoiseCeiling_commonGain_eq_individual_iff {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) :
    globalNoiseCeiling .commonGain a b uBar = globalNoiseCeiling .individual a b uBar ↔
      a = 1 ∨ a = -1 := by
  rw [globalNoiseCeiling_commonGain_eq hb huBar, globalNoiseCeiling_individual_eq hb huBar]
  exact commonCeilingFormula_eq_individualCeilingFormula_iff hb huBar

/-- The global common-quadratic and individual noise ceilings agree if and only if `a = 1` or
`a = -1`. -/
theorem globalNoiseCeiling_commonQuadratic_eq_individual_iff {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) :
    globalNoiseCeiling .commonQuadratic a b uBar = globalNoiseCeiling .individual a b uBar ↔
      a = 1 ∨ a = -1 := by
  rw [globalNoiseCeiling_commonQuadratic_eq hb huBar, globalNoiseCeiling_individual_eq hb huBar]
  exact commonCeilingFormula_eq_individualCeilingFormula_iff hb huBar

/-- For `|a| ≥ 1`, the ratio `ε_1^⋆ / ε_2^⋆` equals `(1 + |a|) / 2`. -/
theorem globalNoiseCeiling_individual_div_commonGain_of_one_le_abs {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (ha : 1 ≤ |a|) :
    globalNoiseCeiling .individual a b uBar / globalNoiseCeiling .commonGain a b uBar =
      (1 + |a|) / 2 := by
  rw [globalNoiseCeiling_individual_eq hb huBar, globalNoiseCeiling_commonGain_eq hb huBar]
  exact individualCeilingFormula_div_commonCeilingFormula_of_one_le_abs hb huBar ha

/-- For `|a| ≥ 1`, the ratio `ε_1^⋆ / ε_3^⋆` equals `(1 + |a|) / 2`. -/
theorem globalNoiseCeiling_individual_div_commonQuadratic_of_one_le_abs {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (ha : 1 ≤ |a|) :
    globalNoiseCeiling .individual a b uBar / globalNoiseCeiling .commonQuadratic a b uBar =
      (1 + |a|) / 2 := by
  rw [globalNoiseCeiling_individual_eq hb huBar, globalNoiseCeiling_commonQuadratic_eq hb huBar]
  exact individualCeilingFormula_div_commonCeilingFormula_of_one_le_abs hb huBar ha

/-- The ceiling ratio `ε_1^⋆ / ε_2^⋆` is unbounded above as `|a| → ∞`. -/
theorem globalNoiseCeiling_ratio_unbounded {b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar)
    (M : ℝ) :
    ∃ a : ℝ, M < globalNoiseCeiling .individual a b uBar /
      globalNoiseCeiling .commonGain a b uBar := by
  let a : ℝ := max 1 (2 * M + 1)
  have ha1 : 1 ≤ a := le_max_left 1 (2 * M + 1)
  have ha_nonneg : 0 ≤ a := le_trans zero_le_one ha1
  have habs : 1 ≤ |a| := by rwa [abs_of_nonneg ha_nonneg]
  refine ⟨a, ?_⟩
  rw [globalNoiseCeiling_individual_div_commonGain_of_one_le_abs hb huBar habs,
    abs_of_nonneg ha_nonneg]
  have haM : 2 * M + 1 ≤ a := le_max_right 1 (2 * M + 1)
  linarith

/-! ### Theorem 2 (`\label{thm:individual-limit}`): The Individual Long-Horizon Limit -/

/-- **Theorem 2 (The individual long-horizon limit, `\label{thm:individual-limit}`,
`\eqref{eq:individual-limit}`)**: for every `a ∈ ℝ`, `b ≠ 0`, and `uBar > 0`,
`lim_{T → ∞} ε_1(T) = |b| uBar / (1 + √((1 + a²)/2))`. -/
theorem individual_long_horizon_limit {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar) :
    Filter.Tendsto (noiseThreshold .individual a b uBar) Filter.atTop
      (nhds (|b| * uBar / (1 + Real.sqrt ((1 + a ^ 2) / 2)))) := by
  rw [Metric.tendsto_atTop]
  intro r hr
  set L : ℝ := |b| * uBar / (1 + Real.sqrt ((1 + a ^ 2) / 2))
  have hL_pos : 0 < L := by
    dsimp [L]
    have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
    positivity
  set lo : ℝ := max 0 (L - r / 2)
  have hlo0 : 0 ≤ lo := le_max_left 0 _
  have hlo_lt : lo < L := max_lt hL_pos (by linarith)
  have hhi_gt : L < L + r / 2 := by linarith
  obtain ⟨T₁, _, hlow⟩ := individualCeilingFormula_le_liminf_noiseThreshold hb huBar hlo0 hlo_lt
  obtain ⟨T₂, _, hhigh⟩ := noiseThreshold_individual_eventually_le hb huBar hhi_gt
  refine ⟨max T₁ T₂, fun T hT ↦ ?_⟩
  have h1 : L - r / 2 ≤ noiseThreshold .individual a b uBar T :=
    le_trans (le_max_right 0 _) (hlow T (le_trans (le_max_left _ _) hT))
  have h2 : noiseThreshold .individual a b uBar T ≤ L + r / 2 :=
    hhigh T (le_trans (le_max_right _ _) hT)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- For unstable plants `|a| > 1`, the individual long-horizon limit is strictly below the global
individual noise ceiling `ε_1^⋆ = |b| uBar / 2`. -/
theorem individual_long_horizon_limit_lt_ceiling_of_one_lt_abs {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (ha : 1 < |a|) :
    |b| * uBar / (1 + Real.sqrt ((1 + a ^ 2) / 2)) < individualCeilingFormula a b uBar := by
  have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
  rw [individualCeilingFormula_def]
  split_ifs with hlt
  · linarith
  · have ha2 : 1 < a ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have hsqrt_gt : 1 < Real.sqrt ((1 + a ^ 2) / 2) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt ((1 + a ^ 2) / 2) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    exact div_lt_div_of_pos_left hbu (by norm_num) (by linarith)

/-- For unstable plants `|a| > 1`, the individual long-horizon limit is strictly below
`globalNoiseCeiling .individual a b uBar`. -/
theorem individual_long_horizon_limit_lt_globalNoiseCeiling_of_one_lt_abs {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (ha : 1 < |a|) :
    |b| * uBar / (1 + Real.sqrt ((1 + a ^ 2) / 2)) <
      globalNoiseCeiling .individual a b uBar := by
  rw [globalNoiseCeiling_individual_eq hb huBar]
  exact individual_long_horizon_limit_lt_ceiling_of_one_lt_abs hb huBar ha

/-- Non-degenerate concrete witness at `(a, b, uBar) = (2, 1, 1)` exhibiting Theorem 1,
Theorem 2, single-sample achievability below `ε_1^⋆ = 1 / 2` at `ε = 2 / 5`, and eventual
impossibility at `ε = 2 / 5` above the long-horizon individual limit `1 / (1 + √(5 / 2))`. -/
theorem exact_scalar_noise_limits_nondegenerate_witness :
    globalNoiseCeiling .individual 2 1 1 = 1 / 2 ∧
    globalNoiseCeiling .commonGain 2 1 1 = 1 / 3 ∧
    globalNoiseCeiling .commonQuadratic 2 1 1 = 1 / 3 ∧
    globalNoiseCeiling .commonGain 2 1 1 < globalNoiseCeiling .individual 2 1 1 ∧
    (∃ u : ℕ → ℝ, IsSuccessfulInput .individual 2 1 1 1 u (2 / 5)) ∧
    (∃ T₀ : ℕ, 1 ≤ T₀ ∧
      ∀ T : ℕ, T₀ ≤ T → ∀ u : ℕ → ℝ, ¬ IsSuccessfulInput .individual 2 1 1 T u (2 / 5)) ∧
    Filter.Tendsto (noiseThreshold .individual 2 1 1) Filter.atTop
      (nhds (1 / (1 + Real.sqrt (5 / 2)))) ∧
    Filter.Tendsto (noiseThreshold .commonGain 2 1 1) Filter.atTop (nhds (1 / 3)) ∧
    Filter.Tendsto (noiseThreshold .commonQuadratic 2 1 1) Filter.atTop (nhds (1 / 3)) ∧
    1 / (1 + Real.sqrt (5 / 2)) < globalNoiseCeiling .individual 2 1 1 := by
  have hind : globalNoiseCeiling .individual 2 1 1 = 1 / 2 := by
    rw [globalNoiseCeiling_individual_eq one_ne_zero zero_lt_one, individualCeilingFormula_def]
    norm_num
  have hcg : globalNoiseCeiling .commonGain 2 1 1 = 1 / 3 := by
    rw [globalNoiseCeiling_commonGain_eq one_ne_zero zero_lt_one, commonCeilingFormula_def]
    norm_num
  have hcq : globalNoiseCeiling .commonQuadratic 2 1 1 = 1 / 3 := by
    rw [globalNoiseCeiling_commonQuadratic_eq one_ne_zero zero_lt_one, commonCeilingFormula_def]
    norm_num
  have hlt : globalNoiseCeiling .commonGain 2 1 1 < globalNoiseCeiling .individual 2 1 1 := by
    rw [hcg, hind]
    norm_num
  have hsingle : ∃ u : ℕ → ℝ, IsSuccessfulInput .individual 2 1 1 1 u (2 / 5) := by
    refine exists_singleSample_successfulInput_individual_of_lt one_ne_zero zero_lt_one
      (by norm_num) (by norm_num) ?_
    rw [hind]
    norm_num
  have hsqrt_gt : (3 / 2 : ℝ) < Real.sqrt ((1 + (2 : ℝ) ^ 2) / 2) := by
    have hsq : (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) := by
      rw [Real.sqrt_sq (by norm_num)]
    rw [hsq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hevent : ∃ T₀ : ℕ, 1 ≤ T₀ ∧
      ∀ T : ℕ, T₀ ≤ T → ∀ u : ℕ → ℝ, ¬ IsSuccessfulInput .individual 2 1 1 T u (2 / 5) := by
    refine not_isSuccessfulInput_individual_eventually 2 (2 / 5) ?_
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith
  have hlim_eq : |(1 : ℝ)| * 1 / (1 + Real.sqrt ((1 + (2 : ℝ) ^ 2) / 2)) =
      1 / (1 + Real.sqrt (5 / 2)) := by
    have h52 : (1 + (2 : ℝ) ^ 2) / 2 = 5 / 2 := by norm_num
    rw [abs_one, one_mul, h52]
  have htend_ind : Filter.Tendsto (noiseThreshold .individual 2 1 1) Filter.atTop
      (nhds (1 / (1 + Real.sqrt (5 / 2)))) := by
    have h := individual_long_horizon_limit (a := 2) (b := 1) (uBar := 1)
      one_ne_zero zero_lt_one
    rwa [hlim_eq] at h
  have htend_cg : Filter.Tendsto (noiseThreshold .commonGain 2 1 1) Filter.atTop
      (nhds (1 / 3)) := by
    have h := noiseThreshold_commonGain_tendsto (a := 2) (b := 1) (uBar := 1)
      one_ne_zero zero_lt_one
    have hc : commonCeilingFormula 2 1 1 = 1 / 3 := by
      rw [commonCeilingFormula_def]
      norm_num
    rwa [hc] at h
  have htend_cq : Filter.Tendsto (noiseThreshold .commonQuadratic 2 1 1) Filter.atTop
      (nhds (1 / 3)) := by
    have h := noiseThreshold_commonQuadratic_tendsto (a := 2) (b := 1) (uBar := 1)
      one_ne_zero zero_lt_one
    have hc : commonCeilingFormula 2 1 1 = 1 / 3 := by
      rw [commonCeilingFormula_def]
      norm_num
    rwa [hc] at h
  have hlim_lt : 1 / (1 + Real.sqrt (5 / 2)) < globalNoiseCeiling .individual 2 1 1 := by
    have h := individual_long_horizon_limit_lt_globalNoiseCeiling_of_one_lt_abs
      (a := 2) (b := 1) (uBar := 1) one_ne_zero zero_lt_one (by norm_num)
    rwa [hlim_eq] at h
  exact ⟨hind, hcg, hcq, hlt, hsingle, hevent, htend_ind, htend_cg, htend_cq, hlim_lt⟩

end Papers.arxiv_2609_39895
