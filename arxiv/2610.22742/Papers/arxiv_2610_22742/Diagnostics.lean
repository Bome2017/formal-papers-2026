module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naratip Santitissadeekorn,
   "Negative-binomial ensemble filtering for discrete-time Hawkes network reconstruction",
   arXiv:2610.22742 (v1), https://arxiv.org/abs/2610.22742. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2610_22742.Model

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Ensemble Calibration Diagnostics, Offline Climatology, and Randomised PIT

Formalizes the predictive ensemble mixtures, log score, exact Poisson and negative-binomial
ensemble-mixture variance identities, parameter spread-to-skill ratio, change-matrix relative
Frobenius error, offline log-linear seasonal multiplier, anomaly Hawkes rate recursion, Chicago
baseline initialisation with row-sum stability screening, and uniformity of the randomised
probability integral transform under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.22742».mixtureNBMeasure`,
  `Papers.«arxiv-2610.22742».mixturePoissonMeasure`,
  `Papers.«arxiv-2610.22742».mixtureLogScore`: equal-weight ensemble predictive count mixtures and
  mean per-node logarithmic predictive score (`eq:mixture_log_score`).
* `Papers.«arxiv-2610.22742».variance_mixturePoissonMeasure`,
  `Papers.«arxiv-2610.22742».variance_mixtureNBMeasure`,
  `Papers.«arxiv-2610.22742».variance_mixturePoissonMeasure_lt_variance_mixtureNBMeasure`: exact
  finite-ensemble mixture variance identities (`eq:mixture_var`) and strict variance gap.
* `Papers.«arxiv-2610.22742».spreadSkillRatio`, `Papers.«arxiv-2610.22742».changeMatrixError`:
  ensemble spread-to-skill calibration ratio (`eq:spread_skill`) and relative Frobenius error of
  change-point network differences (`eq:change_error`).
* `Papers.«arxiv-2610.22742».climatologySeasonalFactor`,
  `Papers.«arxiv-2610.22742».seasonalMultiplier`,
  `Papers.«arxiv-2610.22742».anomalyHawkesRateStep`: offline harmonic-weekday climatology
  (`eq:climatology`), unit-mean seasonal multiplier (`eq:seasonal_multiplier`), and anomaly Hawkes
  recursion (`eq:anomaly_recursion`).
* `Papers.«arxiv-2610.22742».chicagoInitBaseline`,
  `Papers.«arxiv-2610.22742».screenRowStability`: truncated stationary baseline initialisation
  (`eq:chicago_mu0`) and row-wise shrinkage enforcing the row-sum stability bound
  (`eq:first_order`).
* `Papers.«arxiv-2610.22742».randomisedPIT`, `Papers.«arxiv-2610.22742».discreteNatCDF`,
  `Papers.«arxiv-2610.22742».map_randomisedPIT_eq_uniform`: randomised probability integral
  transform (`nbhawkes.tex:574-576`) and exact `Uniform(0, 1)` pushforward law on calibrated
  discrete count distributions.

## Source correspondence

* `arXiv:2610.22742v1`, Section `sec:experiments`:
  equations `eq:spread_skill`, `eq:mixture_log_score`, `eq:change_error`, and `eq:mixture_var`
  (`nbhawkes.tex:341-375`).
* `arXiv:2610.22742v1`, Section `sec:chicago`:
  equations `eq:climatology`, `eq:seasonal_multiplier`, `eq:anomaly_recursion`, `eq:chicago_mu0`,
  row-sum stability screen (`nbhawkes.tex:563-564`), and randomised PIT (`nbhawkes.tex:574-576`).
-/

public section

namespace Papers.arxiv_2610_22742

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix.Norms.Frobenius

private theorem sum_fin_measure_apply {n : ℕ} (μ : Fin n → Measure ℕ) (E : Set ℕ) :
    (∑ s : Fin n, μ s) E = ∑ s : Fin n, μ s E := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_succ, add_apply]
    rw [ih fun s ↦ μ s.succ]

/-! ### Ensemble predictive mixtures and logarithmic score -/

/-- Equal-weight `N_e`-member negative-binomial predictive mixture measure
`N_e⁻¹ ∑_s NB(r, r / (r + M_f s))` on `ℕ`. -/
noncomputable def mixtureNBMeasure {N_e : ℕ} (r : ℝ) (M_f : Fin N_e → ℝ) : Measure ℕ :=
  ENNReal.ofReal ((N_e : ℝ)⁻¹) • ∑ s : Fin N_e, nbObsMeasure r (M_f s)

theorem mixtureNBMeasure_def {N_e : ℕ} (r : ℝ) (M_f : Fin N_e → ℝ) :
    mixtureNBMeasure r M_f =
      ENNReal.ofReal ((N_e : ℝ)⁻¹) • ∑ s : Fin N_e, nbObsMeasure r (M_f s) := by
  rfl

@[simp]
theorem mixtureNBMeasure_real_singleton {N_e : ℕ} (r : ℝ) (M_f : Fin N_e → ℝ) (y : ℕ) :
    (mixtureNBMeasure r M_f).real {y} =
      (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (nbObsMeasure r (M_f s)).real {y} := by
  simp only [mixtureNBMeasure_def, Measure.real, smul_apply, sum_fin_measure_apply,
    smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N_e))]
  rw [ENNReal.toReal_sum fun s _ ↦ measure_ne_top _ _]

instance instIsProbabilityMeasureMixtureNBMeasure {N_e : ℕ} [NeZero N_e] (r : ℝ)
    (M_f : Fin N_e → ℝ) : IsProbabilityMeasure (mixtureNBMeasure r M_f) where
  measure_univ := by
    have hNe : (N_e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_e)
    simp only [mixtureNBMeasure_def, smul_apply, sum_fin_measure_apply, measure_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N_e)),
      inv_mul_cancel₀ hNe, ENNReal.ofReal_one]

/-- Equal-weight `N_e`-member Poisson predictive mixture measure
`N_e⁻¹ ∑_s Poisson(M_f s)` on `ℕ`. -/
noncomputable def mixturePoissonMeasure {N_e : ℕ} (M_f : Fin N_e → ℝ) : Measure ℕ :=
  ENNReal.ofReal ((N_e : ℝ)⁻¹) • ∑ s : Fin N_e, poissonMeasure (Real.toNNReal (M_f s))

theorem mixturePoissonMeasure_def {N_e : ℕ} (M_f : Fin N_e → ℝ) :
    mixturePoissonMeasure M_f =
      ENNReal.ofReal ((N_e : ℝ)⁻¹) • ∑ s : Fin N_e, poissonMeasure (Real.toNNReal (M_f s)) := by
  rfl

@[simp]
theorem mixturePoissonMeasure_real_singleton {N_e : ℕ} (M_f : Fin N_e → ℝ) (y : ℕ) :
    (mixturePoissonMeasure M_f).real {y} =
      (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (poissonMeasure (Real.toNNReal (M_f s))).real {y} := by
  simp only [mixturePoissonMeasure_def, Measure.real, smul_apply, sum_fin_measure_apply,
    smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N_e))]
  rw [ENNReal.toReal_sum fun s _ ↦ measure_ne_top _ _]

instance instIsProbabilityMeasureMixturePoissonMeasure {N_e : ℕ} [NeZero N_e]
    (M_f : Fin N_e → ℝ) : IsProbabilityMeasure (mixturePoissonMeasure M_f) where
  measure_univ := by
    have hNe : (N_e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_e)
    simp only [mixturePoissonMeasure_def, smul_apply, sum_fin_measure_apply, measure_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N_e)),
      inv_mul_cancel₀ hNe, ENNReal.ofReal_one]

/-- One-step-ahead ensemble-mixture predictive logarithmic score across `m` nodes
(`eq:mixture_log_score`). -/
noncomputable def mixtureLogScore {m N_e : ℕ} (r : ℝ) (M_f : Fin N_e → Fin m → ℝ)
    (Y : Fin m → ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, Real.log ((mixtureNBMeasure r (fun s ↦ M_f s i)).real {Y i})

theorem mixtureLogScore_def {m N_e : ℕ} (r : ℝ) (M_f : Fin N_e → Fin m → ℝ) (Y : Fin m → ℕ) :
    mixtureLogScore r M_f Y =
      (m : ℝ)⁻¹ * ∑ i : Fin m, Real.log ((mixtureNBMeasure r (fun s ↦ M_f s i)).real {Y i}) := by
  rfl

/-- Expansion of `mixtureLogScore` into the average log of the ensemble-averaged NB mass
functions, together with nonpositivity for a nonempty ensemble (`0 < N_e`). -/
theorem mixtureLogScore_eq_and_nonpos {m N_e : ℕ} (hN : 0 < N_e) (r : ℝ)
    (M_f : Fin N_e → Fin m → ℝ) (Y : Fin m → ℕ) :
    mixtureLogScore r M_f Y =
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        Real.log ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (nbObsMeasure r (M_f s i)).real {Y i}) ∧
      mixtureLogScore r M_f Y ≤ 0 := by
  have : NeZero N_e := ⟨hN.ne'⟩
  refine ⟨?_, ?_⟩
  · simp only [mixtureLogScore_def, mixtureNBMeasure_real_singleton]
  · rw [mixtureLogScore_def]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg m)) ?_
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hm : (mixtureNBMeasure r (fun s ↦ M_f s i)) {Y i} ≤
        (mixtureNBMeasure r (fun s ↦ M_f s i)) Set.univ :=
      measure_mono (Set.subset_univ _)
    rw [measure_univ] at hm
    have hle1 : (mixtureNBMeasure r (fun s ↦ M_f s i)).real {Y i} ≤ 1 := by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top hm
    exact Real.log_nonpos ENNReal.toReal_nonneg hle1

/-! ### Exact ensemble-mixture variance identities -/

private theorem memLp_two_sum_fin {n : ℕ} (μ : Fin n → Measure ℕ) {f : ℕ → ℝ}
    (hf : ∀ s : Fin n, MemLp f 2 (μ s)) :
    MemLp f 2 (∑ s : Fin n, μ s) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact memLp_measure_zero
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (hf 0).add_measure (ih (fun s ↦ μ s.succ) (fun s ↦ hf s.succ))

private theorem integrable_sum_fin {n : ℕ} (μ : Fin n → Measure ℕ) {f : ℕ → ℝ}
    (hf : ∀ s : Fin n, Integrable f (μ s)) :
    Integrable f (∑ s : Fin n, μ s) := by
  induction n with
  | zero => simp [integrable_zero_measure]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (hf 0).add_measure (ih (fun s ↦ μ s.succ) (fun s ↦ hf s.succ))

private theorem integral_sum_fin {n : ℕ} (μ : Fin n → Measure ℕ) {f : ℕ → ℝ}
    (hf : ∀ s : Fin n, Integrable f (μ s)) :
    ∫ y, f y ∂(∑ s : Fin n, μ s) = ∑ s : Fin n, ∫ y, f y ∂(μ s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
      integral_add_measure (hf 0) (integrable_sum_fin _ fun s ↦ hf s.succ),
      ih (fun s ↦ μ s.succ) (fun s ↦ hf s.succ)]

private theorem variance_equal_mixture {N_e : ℕ} (hN : 0 < N_e) (μ : Fin N_e → Measure ℕ)
    [∀ s, IsProbabilityMeasure (μ s)]
    (hmem : ∀ s, MemLp (fun y : ℕ ↦ (y : ℝ)) 2 (μ s)) :
    let μ_mix : Measure ℕ := ENNReal.ofReal ((N_e : ℝ)⁻¹) • ∑ s : Fin N_e, μ s
    let m_bar : ℝ := (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, ∫ y : ℕ, (y : ℝ) ∂(μ s)
    variance (fun y : ℕ ↦ (y : ℝ)) μ_mix =
      ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, variance (fun y : ℕ ↦ (y : ℝ)) (μ s)) +
        ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, ((∫ y : ℕ, (y : ℝ) ∂(μ s)) - m_bar) ^ 2) := by
  intro μ_mix m_bar
  have : NeZero N_e := ⟨hN.ne'⟩
  have hNe : (N_e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hc_nonneg : 0 ≤ (N_e : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N_e)
  have hprob : IsProbabilityMeasure μ_mix := by
    refine ⟨?_⟩
    simp only [μ_mix, smul_apply, sum_fin_measure_apply, measure_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc_nonneg, inv_mul_cancel₀ hNe,
      ENNReal.ofReal_one]
  have hsum_mem : MemLp (fun y : ℕ ↦ (y : ℝ)) 2 (∑ s : Fin N_e, μ s) :=
    memLp_two_sum_fin μ hmem
  have hmix_mem : MemLp (fun y : ℕ ↦ (y : ℝ)) 2 μ_mix :=
    hsum_mem.smul_measure ENNReal.ofReal_ne_top
  have hint1 : ∀ s : Fin N_e, Integrable (fun y : ℕ ↦ (y : ℝ)) (μ s) :=
    fun s ↦ (hmem s).integrable one_le_two
  have hint2 : ∀ s : Fin N_e, Integrable (fun y : ℕ ↦ (y : ℝ) ^ 2) (μ s) := by
    intro s
    have hsq := (hmem s).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hmean_mix : ∫ y : ℕ, (y : ℝ) ∂μ_mix = m_bar := by
    simp only [μ_mix, m_bar, integral_smul_measure, ENNReal.toReal_ofReal hc_nonneg, smul_eq_mul]
    rw [integral_sum_fin μ hint1]
  have hsq_mix : ∫ y : ℕ, (y : ℝ) ^ 2 ∂μ_mix =
      (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, ∫ y : ℕ, (y : ℝ) ^ 2 ∂(μ s) := by
    simp only [μ_mix, integral_smul_measure, ENNReal.toReal_ofReal hc_nonneg, smul_eq_mul]
    rw [integral_sum_fin μ hint2]
  have hsq_s : ∀ s : Fin N_e,
      ∫ y : ℕ, (y : ℝ) ^ 2 ∂(μ s) =
        variance (fun y : ℕ ↦ (y : ℝ)) (μ s) + (∫ y : ℕ, (y : ℝ) ∂(μ s)) ^ 2 := by
    intro s
    have hv := variance_eq_sub (hmem s)
    have hsq_eq : ∫ y : ℕ, ((fun y : ℕ ↦ (y : ℝ)) ^ 2) y ∂(μ s) =
        ∫ y : ℕ, (y : ℝ) ^ 2 ∂(μ s) := rfl
    linarith
  have hkoenig :
      (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, ((∫ y : ℕ, (y : ℝ) ∂(μ s)) - m_bar) ^ 2 =
        ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (∫ y : ℕ, (y : ℝ) ∂(μ s)) ^ 2) - m_bar ^ 2 := by
    have hexp :
        ∑ s : Fin N_e, ((∫ y : ℕ, (y : ℝ) ∂(μ s)) - m_bar) ^ 2 =
          (∑ s : Fin N_e, (∫ y : ℕ, (y : ℝ) ∂(μ s)) ^ 2) -
            2 * m_bar * (∑ s : Fin N_e, ∫ y : ℕ, (y : ℝ) ∂(μ s)) +
            (N_e : ℝ) * m_bar ^ 2 := by
      calc
        ∑ s : Fin N_e, ((∫ y : ℕ, (y : ℝ) ∂(μ s)) - m_bar) ^ 2
            = ∑ s : Fin N_e, ((∫ y : ℕ, (y : ℝ) ∂(μ s)) ^ 2 -
                2 * m_bar * (∫ y : ℕ, (y : ℝ) ∂(μ s)) + m_bar ^ 2) := by
              refine Finset.sum_congr rfl fun s _ ↦ by ring
        _ = (∑ s : Fin N_e, (∫ y : ℕ, (y : ℝ) ∂(μ s)) ^ 2) -
              (∑ s : Fin N_e, 2 * m_bar * (∫ y : ℕ, (y : ℝ) ∂(μ s))) +
              ∑ _s : Fin N_e, m_bar ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ s : Fin N_e, (∫ y : ℕ, (y : ℝ) ∂(μ s)) ^ 2) -
              2 * m_bar * (∑ s : Fin N_e, ∫ y : ℕ, (y : ℝ) ∂(μ s)) +
              (N_e : ℝ) * m_bar ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
    rw [hexp]
    have hmb : (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, ∫ y : ℕ, (y : ℝ) ∂(μ s) = m_bar := rfl
    calc
      (N_e : ℝ)⁻¹ *
          ((∑ s : Fin N_e, (∫ y : ℕ, (y : ℝ) ∂(μ s)) ^ 2) -
            2 * m_bar * (∑ s : Fin N_e, ∫ y : ℕ, (y : ℝ) ∂(μ s)) +
            (N_e : ℝ) * m_bar ^ 2)
          = ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (∫ y : ℕ, (y : ℝ) ∂(μ s)) ^ 2) -
              2 * m_bar * ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, ∫ y : ℕ, (y : ℝ) ∂(μ s)) +
              ((N_e : ℝ)⁻¹ * (N_e : ℝ)) * m_bar ^ 2 := by ring
      _ = ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (∫ y : ℕ, (y : ℝ) ∂(μ s)) ^ 2) -
            2 * m_bar * m_bar + 1 * m_bar ^ 2 := by rw [hmb, inv_mul_cancel₀ hNe]
      _ = ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (∫ y : ℕ, (y : ℝ) ∂(μ s)) ^ 2) - m_bar ^ 2 := by ring
  rw [variance_eq_sub hmix_mem]
  have hsq_mix' : ∫ y : ℕ, ((fun y : ℕ ↦ (y : ℝ)) ^ 2) y ∂μ_mix =
      ∫ y : ℕ, (y : ℝ) ^ 2 ∂μ_mix := rfl
  rw [hsq_mix', hsq_mix, hmean_mix]
  simp_rw [hsq_s, Finset.sum_add_distrib]
  linarith

private theorem memLp_two_poissonMeasure (lam : ℝ≥0) :
    MemLp (fun y : ℕ ↦ (y : ℝ)) 2 (poissonMeasure lam) := by
  have hm := TauCeti.Probability.memLp_id_map_cast_poissonMeasure lam 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mp hm

/-- Exact variance of the `N_e`-member Poisson predictive mixture (`eq:mixture_var`):
`\mathrm{Var}(Y) = \bar{M}^f + V^f`. -/
theorem variance_mixturePoissonMeasure {N_e : ℕ} (hN : 0 < N_e) {M_f : Fin N_e → ℝ}
    (hM : ∀ s, 0 ≤ M_f s) :
    let M_bar : ℝ := (N_e : ℝ)⁻¹ * ∑ s, M_f s
    let V_f : ℝ := (N_e : ℝ)⁻¹ * ∑ s, (M_f s - M_bar) ^ 2
    variance (fun y : ℕ ↦ (y : ℝ)) (mixturePoissonMeasure M_f) = M_bar + V_f := by
  intro M_bar V_f
  have htot := variance_equal_mixture hN
    (fun s ↦ poissonMeasure (Real.toNNReal (M_f s)))
    (fun s ↦ memLp_two_poissonMeasure (Real.toNNReal (M_f s)))
  simp only [TauCeti.Probability.integral_natCast_poissonMeasure,
    TauCeti.Probability.variance_natCast_poissonMeasure, Real.coe_toNNReal _ (hM _)] at htot
  exact htot

/-- Exact variance of the `N_e`-member negative-binomial predictive mixture (`eq:mixture_var`):
`\mathrm{Var}(Y) = \bar{M}^f + (\bar{M}^f)^2 / r + (1 + 1 / r) V^f`. -/
theorem variance_mixtureNBMeasure {N_e : ℕ} (hN : 0 < N_e) {r : ℝ} (hr : 0 < r)
    {M_f : Fin N_e → ℝ} (hM : ∀ s, 0 ≤ M_f s) :
    let M_bar : ℝ := (N_e : ℝ)⁻¹ * ∑ s, M_f s
    let V_f : ℝ := (N_e : ℝ)⁻¹ * ∑ s, (M_f s - M_bar) ^ 2
    variance (fun y : ℕ ↦ (y : ℝ)) (mixtureNBMeasure r M_f) =
      M_bar + M_bar ^ 2 / r + (1 + 1 / r) * V_f := by
  intro M_bar V_f
  have hNe : (N_e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have htot := variance_equal_mixture hN
    (fun s ↦ nbObsMeasure r (M_f s))
    (fun s ↦ memLp_two_nbObsMeasure hr (hM s))
  simp only [integral_nbObsMeasure hr (hM _), variance_nbObsMeasure hr (hM _)] at htot
  have hkoenig :
      (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (M_f s) ^ 2 = M_bar ^ 2 + V_f := by
    have hexp :
        ∑ s : Fin N_e, (M_f s - M_bar) ^ 2 =
          (∑ s : Fin N_e, (M_f s) ^ 2) - 2 * M_bar * (∑ s : Fin N_e, M_f s) +
            (N_e : ℝ) * M_bar ^ 2 := by
      calc
        ∑ s : Fin N_e, (M_f s - M_bar) ^ 2
            = ∑ s : Fin N_e, ((M_f s) ^ 2 - 2 * M_bar * M_f s + M_bar ^ 2) := by
              refine Finset.sum_congr rfl fun s _ ↦ by ring
        _ = (∑ s : Fin N_e, (M_f s) ^ 2) - (∑ s : Fin N_e, 2 * M_bar * M_f s) +
              ∑ _s : Fin N_e, M_bar ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ s : Fin N_e, (M_f s) ^ 2) - 2 * M_bar * (∑ s : Fin N_e, M_f s) +
              (N_e : ℝ) * M_bar ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
    have hmb : (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, M_f s = M_bar := rfl
    have hvf : V_f = (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (M_f s - M_bar) ^ 2 := rfl
    have hsub : V_f = ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (M_f s) ^ 2) - M_bar ^ 2 := by
      rw [hvf, hexp]
      calc
        (N_e : ℝ)⁻¹ *
            ((∑ s : Fin N_e, (M_f s) ^ 2) - 2 * M_bar * (∑ s : Fin N_e, M_f s) +
              (N_e : ℝ) * M_bar ^ 2)
            = ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (M_f s) ^ 2) -
                2 * M_bar * ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, M_f s) +
                ((N_e : ℝ)⁻¹ * (N_e : ℝ)) * M_bar ^ 2 := by ring
        _ = ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (M_f s) ^ 2) - 2 * M_bar * M_bar + 1 * M_bar ^ 2 := by
              rw [hmb, inv_mul_cancel₀ hNe]
        _ = ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (M_f s) ^ 2) - M_bar ^ 2 := by ring
    linarith
  have hsum_v :
      (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (M_f s + (M_f s) ^ 2 / r) =
        M_bar + (M_bar ^ 2 + V_f) / r := by
    rw [Finset.sum_add_distrib, mul_add, ← Finset.sum_div, mul_div_assoc', hkoenig]
  rw [mixtureNBMeasure_def, htot, hsum_v]
  have hvf : (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (M_f s - M_bar) ^ 2 = V_f := rfl
  rw [hvf]
  ring

/-- Strict variance excess of the negative-binomial mixture over the Poisson mixture whenever at
least one ensemble member has strictly positive forecast mean (`∃ s, 0 < M_f s`). -/
theorem variance_mixturePoissonMeasure_lt_variance_mixtureNBMeasure {N_e : ℕ} (hN : 0 < N_e)
    {r : ℝ} (hr : 0 < r) {M_f : Fin N_e → ℝ} (hM : ∀ s, 0 ≤ M_f s)
    (hpos : ∃ s, 0 < M_f s) :
    variance (fun y : ℕ ↦ (y : ℝ)) (mixturePoissonMeasure M_f) <
      variance (fun y : ℕ ↦ (y : ℝ)) (mixtureNBMeasure r M_f) := by
  rw [variance_mixturePoissonMeasure hN hM, variance_mixtureNBMeasure hN hr hM]
  set M_bar : ℝ := (N_e : ℝ)⁻¹ * ∑ s, M_f s
  set V_f : ℝ := (N_e : ℝ)⁻¹ * ∑ s, (M_f s - M_bar) ^ 2
  have hsum_pos : 0 < ∑ s : Fin N_e, M_f s :=
    Finset.sum_pos' (fun s _ ↦ hM s) (let ⟨s₀, hs₀⟩ := hpos; ⟨s₀, Finset.mem_univ s₀, hs₀⟩)
  have hMbar_pos : 0 < M_bar :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) hsum_pos
  have hVf_nonneg : 0 ≤ V_f :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_e))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h1 : 0 < M_bar ^ 2 / r := div_pos (sq_pos_of_pos hMbar_pos) hr
  have h2 : 0 ≤ (1 / r) * V_f := mul_nonneg (one_div_nonneg.mpr hr.le) hVf_nonneg
  linarith

/-! ### Calibration spread-to-skill ratio and change-matrix Frobenius error -/

/-- Parameter ensemble spread-to-skill ratio (`eq:spread_skill`) over evaluation times `T` and
active edges `E`. -/
noncomputable def spreadSkillRatio {ι κ : Type*} (N_e : ℕ) (T : Finset ι) (E : Finset κ)
    (ensVar : ι → κ → ℝ) (alphaBar : ι → κ → ℝ) (alphaTrue : κ → ℝ) : ℝ :=
  Real.sqrt (((1 + (N_e : ℝ)⁻¹) * ∑ k ∈ T, ∑ e ∈ E, ensVar k e) /
    ∑ k ∈ T, ∑ e ∈ E, (alphaBar k e - alphaTrue e) ^ 2)

theorem spreadSkillRatio_def {ι κ : Type*} (N_e : ℕ) (T : Finset ι) (E : Finset κ)
    (ensVar : ι → κ → ℝ) (alphaBar : ι → κ → ℝ) (alphaTrue : κ → ℝ) :
    spreadSkillRatio N_e T E ensVar alphaBar alphaTrue =
      Real.sqrt (((1 + (N_e : ℝ)⁻¹) * ∑ k ∈ T, ∑ e ∈ E, ensVar k e) /
        ∑ k ∈ T, ∑ e ∈ E, (alphaBar k e - alphaTrue e) ^ 2) := by
  rfl

theorem spreadSkillRatio_nonneg {ι κ : Type*} (N_e : ℕ) (T : Finset ι) (E : Finset κ)
    (ensVar : ι → κ → ℝ) (alphaBar : ι → κ → ℝ) (alphaTrue : κ → ℝ) :
    0 ≤ spreadSkillRatio N_e T E ensVar alphaBar alphaTrue :=
  Real.sqrt_nonneg _

/-- Perfect spread-skill calibration (`\mathrm{SS} = 1`) when the bias-corrected ensemble spread
matches a strictly positive mean-square estimation error. -/
theorem spreadSkillRatio_eq_one {ι κ : Type*} (N_e : ℕ) (T : Finset ι) (E : Finset κ)
    (ensVar : ι → κ → ℝ) (alphaBar : ι → κ → ℝ) (alphaTrue : κ → ℝ)
    (herr : 0 < ∑ k ∈ T, ∑ e ∈ E, (alphaBar k e - alphaTrue e) ^ 2)
    (hcal : (1 + (N_e : ℝ)⁻¹) * ∑ k ∈ T, ∑ e ∈ E, ensVar k e =
      ∑ k ∈ T, ∑ e ∈ E, (alphaBar k e - alphaTrue e) ^ 2) :
    spreadSkillRatio N_e T E ensVar alphaBar alphaTrue = 1 := by
  rw [spreadSkillRatio_def, hcal, div_self herr.ne', Real.sqrt_one]

/-- Relative Frobenius error `e_{\Delta A}` of the estimated network change
`\widehat{A}_{\mathrm{post}} - \widehat{A}_{\mathrm{pre}}` against a non-zero true change
`A^\dagger_{\mathrm{post}} - A^\dagger_{\mathrm{pre}}` (`eq:change_error`). -/
noncomputable def changeMatrixError {m n : Type*} [Fintype m] [Fintype n]
    (A_pre A_post A_pre_true A_post_true : Matrix m n ℝ) : ℝ :=
  ‖(A_post - A_pre) - (A_post_true - A_pre_true)‖ / ‖A_post_true - A_pre_true‖

theorem changeMatrixError_def {m n : Type*} [Fintype m] [Fintype n]
    (A_pre A_post A_pre_true A_post_true : Matrix m n ℝ) :
    changeMatrixError A_pre A_post A_pre_true A_post_true =
      ‖(A_post - A_pre) - (A_post_true - A_pre_true)‖ / ‖A_post_true - A_pre_true‖ := by
  rfl

theorem changeMatrixError_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A_pre A_post A_pre_true A_post_true : Matrix m n ℝ) :
    0 ≤ changeMatrixError A_pre A_post A_pre_true A_post_true :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Under a non-trivial true change `A_post_true ≠ A_pre_true`, the relative change-matrix error
vanishes if and only if the estimated change equals the true change. -/
theorem changeMatrixError_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (A_pre A_post A_pre_true A_post_true : Matrix m n ℝ) (hdiff : A_post_true ≠ A_pre_true) :
    changeMatrixError A_pre A_post A_pre_true A_post_true = 0 ↔
      A_post - A_pre = A_post_true - A_pre_true := by
  have hden : ‖A_post_true - A_pre_true‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hdiff)
  rw [changeMatrixError_def, div_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact or_iff_left hden

/-! ### Offline log-linear climatology, seasonal multiplier, and anomaly recursion -/

/-- Unnormalised log-linear seasonal factor `g_{k,i}` combining node-specific weekday effects
`d_{i, \mathrm{dow}(k)}` and three pooled annual harmonics
(`eq:climatology`--`eq:seasonal_multiplier`). -/
noncomputable def climatologySeasonalFactor {ι : Type*} {m : ℕ} (dow : ι → Fin 7) (t : ι → ℝ)
    (d : Fin m → Fin 7 → ℝ) (a b : Fin 3 → ℝ) (k : ι) (i : Fin m) : ℝ :=
  Real.exp (d i (dow k) + ∑ h : Fin 3,
    (a h * Real.sin (2 * Real.pi * ((h.val + 1 : ℕ) : ℝ) * t k / 365.2425) +
      b h * Real.cos (2 * Real.pi * ((h.val + 1 : ℕ) : ℝ) * t k / 365.2425)))

theorem climatologySeasonalFactor_def {ι : Type*} {m : ℕ} (dow : ι → Fin 7) (t : ι → ℝ)
    (d : Fin m → Fin 7 → ℝ) (a b : Fin 3 → ℝ) (k : ι) (i : Fin m) :
    climatologySeasonalFactor dow t d a b k i =
      Real.exp (d i (dow k) + ∑ h : Fin 3,
        (a h * Real.sin (2 * Real.pi * ((h.val + 1 : ℕ) : ℝ) * t k / 365.2425) +
          b h * Real.cos (2 * Real.pi * ((h.val + 1 : ℕ) : ℝ) * t k / 365.2425))) := by
  rfl

theorem climatologySeasonalFactor_pos {ι : Type*} {m : ℕ} (dow : ι → Fin 7) (t : ι → ℝ)
    (d : Fin m → Fin 7 → ℝ) (a b : Fin 3 → ℝ) (k : ι) (i : Fin m) :
    0 < climatologySeasonalFactor dow t d a b k i :=
  Real.exp_pos _

/-- Normalised seasonal multiplier `s_{k,i} = g_{k,i} / (|K₀|⁻¹ ∑_{l ∈ K₀} g_{l,i})` calibrated
to unit arithmetic mean over the training window `K₀` (`eq:seasonal_multiplier`). -/
noncomputable def seasonalMultiplier {ι : Type*} {m : ℕ} (K₀ : Finset ι) (dow : ι → Fin 7)
    (t : ι → ℝ) (d : Fin m → Fin 7 → ℝ) (a b : Fin 3 → ℝ) (k : ι) (i : Fin m) : ℝ :=
  climatologySeasonalFactor dow t d a b k i /
    ((K₀.card : ℝ)⁻¹ * ∑ l ∈ K₀, climatologySeasonalFactor dow t d a b l i)

theorem seasonalMultiplier_def {ι : Type*} {m : ℕ} (K₀ : Finset ι) (dow : ι → Fin 7)
    (t : ι → ℝ) (d : Fin m → Fin 7 → ℝ) (a b : Fin 3 → ℝ) (k : ι) (i : Fin m) :
    seasonalMultiplier K₀ dow t d a b k i =
      climatologySeasonalFactor dow t d a b k i /
        ((K₀.card : ℝ)⁻¹ * ∑ l ∈ K₀, climatologySeasonalFactor dow t d a b l i) := by
  rfl

/-- Strict positivity of the seasonal multiplier `s_{k,i} > 0` for any nonempty training window
`K₀`. -/
theorem seasonalMultiplier_pos {ι : Type*} {m : ℕ} {K₀ : Finset ι} (hK₀ : K₀.Nonempty)
    (dow : ι → Fin 7) (t : ι → ℝ) (d : Fin m → Fin 7 → ℝ) (a b : Fin 3 → ℝ)
    (k : ι) (i : Fin m) :
    0 < seasonalMultiplier K₀ dow t d a b k i := by
  rw [seasonalMultiplier_def]
  refine div_pos (climatologySeasonalFactor_pos dow t d a b k i) ?_
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hK₀.card_pos)) ?_
  exact Finset.sum_pos (fun l _ ↦ climatologySeasonalFactor_pos dow t d a b l i) hK₀

/-- Exact unit training-window arithmetic mean `|K₀|⁻¹ ∑_{k ∈ K₀} s_{k,i} = 1` for every node `i`
and nonempty training window `K₀` (`eq:seasonal_multiplier`). -/
theorem mean_seasonalMultiplier_eq_one {ι : Type*} {m : ℕ} {K₀ : Finset ι} (hK₀ : K₀.Nonempty)
    (dow : ι → Fin 7) (t : ι → ℝ) (d : Fin m → Fin 7 → ℝ) (a b : Fin 3 → ℝ) (i : Fin m) :
    (K₀.card : ℝ)⁻¹ * ∑ k ∈ K₀, seasonalMultiplier K₀ dow t d a b k i = 1 := by
  set denom : ℝ := (K₀.card : ℝ)⁻¹ * ∑ l ∈ K₀, climatologySeasonalFactor dow t d a b l i
  have hdenom : denom ≠ 0 :=
    (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hK₀.card_pos))
      (Finset.sum_pos (fun l _ ↦ climatologySeasonalFactor_pos dow t d a b l i) hK₀)).ne'
  simp only [seasonalMultiplier_def]
  rw [← Finset.sum_div, ← mul_div_assoc]
  exact div_self hdenom

/-- One-step discrete-time anomaly Hawkes conditional-rate update with seasonal multiplier
`s_next` (`eq:anomaly_recursion`). -/
def anomalyHawkesRateStep {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (s_next lam : Fin m → ℝ) (Y : Fin m → ℕ) : Fin m → ℝ :=
  fun i ↦ μ i * s_next i + (1 - β i * Δt) * (lam i - μ i * s_next i) +
    ∑ j : Fin m, A i j * (Y j : ℝ)

theorem anomalyHawkesRateStep_def {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (s_next lam : Fin m → ℝ) (Y : Fin m → ℕ) :
    anomalyHawkesRateStep μ β A Δt s_next lam Y =
      fun i ↦ μ i * s_next i + (1 - β i * Δt) * (lam i - μ i * s_next i) +
        ∑ j : Fin m, A i j * (Y j : ℝ) := by
  rfl

@[simp]
theorem anomalyHawkesRateStep_apply {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (s_next lam : Fin m → ℝ) (Y : Fin m → ℕ) (i : Fin m) :
    anomalyHawkesRateStep μ β A Δt s_next lam Y i =
      μ i * s_next i + (1 - β i * Δt) * (lam i - μ i * s_next i) +
        ∑ j : Fin m, A i j * (Y j : ℝ) := by
  rfl

/-- Constant unit seasonal multiplier `s_next = 1` recovers the constant-baseline recursion
`hawkesRateStep` identically. -/
@[simp]
theorem anomalyHawkesRateStep_one {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (lam : Fin m → ℝ) (Y : Fin m → ℕ) :
    anomalyHawkesRateStep μ β A Δt (fun _ ↦ 1) lam Y = hawkesRateStep μ β A Δt lam Y := by
  funext i
  simp [anomalyHawkesRateStep_apply, hawkesRateStep_apply]

/-- Seasonal baseline floor and strict positivity of `anomalyHawkesRateStep` under
`MemHawkesDomain`, `0 ≤ lam`, and `0 < s_next`. -/
theorem anomalyHawkesRateStep_ge {m : ℕ} {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {Δt : ℝ} (hdom : MemHawkesDomain μ β A Δt) {s_next lam : Fin m → ℝ}
    (hs : ∀ i, 0 < s_next i) (hlam : ∀ i, 0 ≤ lam i) (Y : Fin m → ℕ) (i : Fin m) :
    β i * Δt * (μ i * s_next i) ≤ anomalyHawkesRateStep μ β A Δt s_next lam Y i ∧
      0 < β i * Δt * (μ i * s_next i) := by
  refine ⟨?_, mul_pos (hdom.beta_mul_pos i) (mul_pos (hdom.mu_pos i) (hs i))⟩
  rw [anomalyHawkesRateStep_apply]
  have hrew :
      μ i * s_next i + (1 - β i * Δt) * (lam i - μ i * s_next i) =
        β i * Δt * (μ i * s_next i) + (1 - β i * Δt) * lam i := by ring
  rw [hrew]
  have h1 : 0 ≤ (1 - β i * Δt) * lam i := mul_nonneg (hdom.one_sub_beta_mul_nonneg i) (hlam i)
  have h2 : 0 ≤ ∑ j : Fin m, A i j * (Y j : ℝ) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hdom.excitation_nonneg i j) (Nat.cast_nonneg _)
  linarith

/-! ### Chicago baseline initialisation and row-sum stability screen -/

/-- Truncated stationary baseline initialisation `\mu_i^0 = \max\{\bar{m}_i - a_0 \bar{m} / \beta_0,
0.25 \bar{m}_i\}` (`eq:chicago_mu0`). -/
noncomputable def chicagoInitBaseline (m_bar_i m_bar a₀ β₀ : ℝ) : ℝ :=
  max (m_bar_i - a₀ * m_bar / β₀) (0.25 * m_bar_i)

theorem chicagoInitBaseline_def (m_bar_i m_bar a₀ β₀ : ℝ) :
    chicagoInitBaseline m_bar_i m_bar a₀ β₀ =
      max (m_bar_i - a₀ * m_bar / β₀) (0.25 * m_bar_i) := by
  rfl

/-- Strict positivity of `chicagoInitBaseline` whenever the deseasonalised node mean `m_bar_i`
is strictly positive. -/
theorem chicagoInitBaseline_pos {m_bar_i : ℝ} (hm : 0 < m_bar_i) (m_bar a₀ β₀ : ℝ) :
    0 < chicagoInitBaseline m_bar_i m_bar a₀ β₀ :=
  lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- Row-wise multiplicative shrinkage factor capping
`(1 - \beta_i \Delta t) + \Delta t \sum_j A_{ij}` at `\theta_{\max}` (`nbhawkes.tex:563-564`). -/
noncomputable def rowStabilityScale {m : ℕ} (β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt θ_max : ℝ) (i : Fin m) : ℝ :=
  if (1 - β i * Δt) + Δt * ∑ j : Fin m, A i j ≤ θ_max then
    1
  else
    (θ_max - (1 - β i * Δt)) / (Δt * ∑ j : Fin m, A i j)

/-- Row-sum stability screen shrinking each row of `A` so the corresponding row sum of
`G = B + \Delta t A` does not exceed `\theta_{\max}` (`nbhawkes.tex:563-564`). -/
noncomputable def screenRowStability {m : ℕ} (β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt θ_max : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ rowStabilityScale β A Δt θ_max i * A i j

theorem screenRowStability_def {m : ℕ} (β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt θ_max : ℝ) :
    screenRowStability β A Δt θ_max =
      Matrix.of fun i j ↦ rowStabilityScale β A Δt θ_max i * A i j := by
  rfl

@[simp]
theorem screenRowStability_apply {m : ℕ} (β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt θ_max : ℝ) (i j : Fin m) :
    screenRowStability β A Δt θ_max i j = rowStabilityScale β A Δt θ_max i * A i j := by
  rfl

theorem rowStabilityScale_nonneg {m : ℕ} {β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {Δt θ_max : ℝ} (i : Fin m) (hΔt : 0 ≤ Δt) (hA : ∀ j, 0 ≤ A i j)
    (hbase : 1 - β i * Δt ≤ θ_max) :
    0 ≤ rowStabilityScale β A Δt θ_max i := by
  rw [rowStabilityScale]
  split_ifs with h
  · exact zero_le_one
  · refine div_nonneg (sub_nonneg.mpr hbase) ?_
    exact mul_nonneg hΔt (Finset.sum_nonneg fun j _ ↦ hA j)

/-- Row-sum stability screen enforces
`(1 - \beta_i \Delta t) + \Delta t \sum_j A'_{ij} \le \theta_{\max}` and `< 1` (`eq:first_order`)
whenever `1 - \beta_i \Delta t \le \theta_{\max} < 1`. -/
theorem screenRowStability_rowSum_le {m : ℕ} (β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt θ_max : ℝ) (i : Fin m) (hbase : 1 - β i * Δt ≤ θ_max) :
    (1 - β i * Δt) + Δt * ∑ j : Fin m, screenRowStability β A Δt θ_max i j ≤ θ_max := by
  simp only [screenRowStability_apply, ← Finset.mul_sum]
  rw [rowStabilityScale]
  split_ifs with h
  · simpa using h
  · push Not at h
    have hpos : 0 < Δt * ∑ j : Fin m, A i j := by linarith
    have hmul :
        Δt * (((θ_max - (1 - β i * Δt)) / (Δt * ∑ j : Fin m, A i j)) * ∑ j : Fin m, A i j) =
          θ_max - (1 - β i * Δt) := by
      have hrew :
          Δt * (((θ_max - (1 - β i * Δt)) / (Δt * ∑ j : Fin m, A i j)) * ∑ j : Fin m, A i j) =
            ((θ_max - (1 - β i * Δt)) / (Δt * ∑ j : Fin m, A i j)) *
              (Δt * ∑ j : Fin m, A i j) := by ring
      rw [hrew, div_mul_cancel₀ _ hpos.ne']
    linarith

theorem screenRowStability_rowSum_lt_one {m : ℕ} (β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt θ_max : ℝ) (i : Fin m) (hbase : 1 - β i * Δt ≤ θ_max) (hθ : θ_max < 1) :
    (1 - β i * Δt) + Δt * ∑ j : Fin m, screenRowStability β A Δt θ_max i j < 1 :=
  lt_of_le_of_lt (screenRowStability_rowSum_le β A Δt θ_max i hbase) hθ

theorem memHawkesDomain_screenRowStability {m : ℕ} {μ β : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {Δt θ_max : ℝ} (hΔt : 0 ≤ Δt)
    (hdom : MemHawkesDomain μ β A Δt) (hbase : ∀ i, 1 - β i * Δt ≤ θ_max) :
    MemHawkesDomain μ β (screenRowStability β A Δt θ_max) Δt := by
  have hdom' := (memHawkesDomain_iff _ _ _ _).mp hdom
  refine (memHawkesDomain_iff _ _ _ _).mpr ⟨hdom'.1, hdom'.2.1, fun i j ↦ ?_⟩
  rw [screenRowStability_apply]
  exact mul_nonneg (rowStabilityScale_nonneg i hΔt (fun j' ↦ hdom.excitation_nonneg i j') (hbase i))
    (hdom.excitation_nonneg i j)

/-! ### Randomised Probability Integral Transform (PIT) -/

/-- Randomised probability integral transform
`\mathrm{PIT}(y, u) = F(y - 1) + u (F(y) - F(y - 1))` (`nbhawkes.tex:574-576`). -/
def randomisedPIT (F : ℤ → ℝ) (y : ℕ) (u : ℝ) : ℝ :=
  F ((y : ℤ) - 1) + u * (F (y : ℤ) - F ((y : ℤ) - 1))

theorem randomisedPIT_def (F : ℤ → ℝ) (y : ℕ) (u : ℝ) :
    randomisedPIT F y u = F ((y : ℤ) - 1) + u * (F (y : ℤ) - F ((y : ℤ) - 1)) := by
  rfl

/-- Range containment `0 \le \mathrm{PIT}(y, u) \le 1` for any monotone `ℕ`-supported distribution
function `F` (`F (-1) = 0`, `F ≤ 1`) and `u ∈ [0, 1]`. -/
theorem randomisedPIT_mem_Icc {F : ℤ → ℝ} (hmono : Monotone F) (hzero : F (-1) = 0)
    (hle1 : ∀ k : ℤ, F k ≤ 1) (y : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ randomisedPIT F y u ∧ randomisedPIT F y u ≤ 1 := by
  rw [randomisedPIT_def]
  have hy_ge : (-1 : ℤ) ≤ (y : ℤ) - 1 := by omega
  have hy_le : (y : ℤ) - 1 ≤ (y : ℤ) := by omega
  have hF_nonneg : 0 ≤ F ((y : ℤ) - 1) := by
    rw [← hzero]
    exact hmono hy_ge
  have hdiff_nonneg : 0 ≤ F (y : ℤ) - F ((y : ℤ) - 1) :=
    sub_nonneg.mpr (hmono hy_le)
  refine ⟨?_, ?_⟩
  · exact add_nonneg hF_nonneg (mul_nonneg hu.1 hdiff_nonneg)
  · have hmul_le : u * (F (y : ℤ) - F ((y : ℤ) - 1)) ≤ 1 * (F (y : ℤ) - F ((y : ℤ) - 1)) :=
      mul_le_mul_of_nonneg_right hu.2 hdiff_nonneg
    linarith [hle1 (y : ℤ)]

/-- Right-continuous cumulative distribution function `F(k) = P(\{0, \dots, k\})` on `ℤ`
associated with a probability measure `P` on `ℕ`. -/
noncomputable def discreteNatCDF (P : Measure ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k then (P (Set.Iic k.toNat)).toReal else 0

theorem discreteNatCDF_def (P : Measure ℕ) (k : ℤ) :
    discreteNatCDF P k = if 0 ≤ k then (P (Set.Iic k.toNat)).toReal else 0 := by
  rfl

private theorem discreteNatCDF_of_neg (P : Measure ℕ) {k : ℤ} (hk : k < 0) :
    discreteNatCDF P k = 0 := by
  simp [discreteNatCDF_def, not_le.mpr hk]

private theorem discreteNatCDF_natCast (P : Measure ℕ) (n : ℕ) :
    discreteNatCDF P (n : ℤ) = (P (Set.Iic n)).toReal := by
  simp [discreteNatCDF_def]

private theorem discreteNatCDF_sub_prev (P : Measure ℕ) [IsProbabilityMeasure P] (y : ℕ) :
    discreteNatCDF P (y : ℤ) - discreteNatCDF P ((y : ℤ) - 1) = (P {y}).toReal := by
  cases y with
  | zero =>
    have h0 : discreteNatCDF P 0 = (P (Set.Iic 0)).toReal := by
      simpa using discreteNatCDF_natCast P 0
    rw [Nat.cast_zero, zero_sub, h0, discreteNatCDF_of_neg P (by omega), sub_zero]
    congr 2
    ext x
    simp
  | succ n =>
    have hprev : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
    rw [hprev, discreteNatCDF_natCast, discreteNatCDF_natCast]
    have hsplit : Set.Iic (n + 1) = Set.Iic n ∪ {n + 1} := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]
      omega
    have hdisj : Disjoint (Set.Iic n) {n + 1} := by
      rw [Set.disjoint_singleton_right]
      simp
    rw [hsplit, measure_union hdisj (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
    ring

private theorem discreteNatCDF_nonneg (P : Measure ℕ) (k : ℤ) : 0 ≤ discreteNatCDF P k := by
  rw [discreteNatCDF_def]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private theorem discreteNatCDF_le_one (P : Measure ℕ) [IsProbabilityMeasure P] (k : ℤ) :
    discreteNatCDF P k ≤ 1 := by
  rw [discreteNatCDF_def]
  split_ifs
  · have hm : P (Set.Iic k.toNat) ≤ P Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at hm
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hm
  · exact zero_le_one

private theorem discreteNatCDF_mono (P : Measure ℕ) [IsProbabilityMeasure P] :
    Monotone (discreteNatCDF P) := by
  intro j k hjk
  by_cases hj : 0 ≤ j
  · have hk : 0 ≤ k := le_trans hj hjk
    simp only [discreteNatCDF_def, hj, hk, ↓reduceIte]
    exact ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono (Set.Iic_subset_Iic.mpr (Int.toNat_le_toNat hjk)))
  · rw [discreteNatCDF_of_neg P (not_le.mp hj)]
    exact discreteNatCDF_nonneg P k

private theorem tendsto_discreteNatCDF_atTop (P : Measure ℕ) [IsProbabilityMeasure P] :
    Filter.Tendsto (fun n : ℕ ↦ discreteNatCDF P (n : ℤ)) Filter.atTop (nhds 1) := by
  simp_rw [discreteNatCDF_natCast]
  have hunion : (⋃ n : ℕ, Set.Iic n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact ⟨x, le_rfl⟩
  have hlim : Filter.Tendsto (fun n : ℕ ↦ P (Set.Iic n)) Filter.atTop (nhds 1) := by
    rw [← measure_univ (μ := P), ← hunion]
    exact tendsto_measure_iUnion_atTop fun _ _ h ↦ Set.Iic_subset_Iic.mpr h
  have hcont : ContinuousAt ENNReal.toReal 1 :=
    ENNReal.continuousAt_toReal ENNReal.one_ne_top
  exact hcont.tendsto.comp hlim

private theorem volume_preimage_affine_Ioo {a p : ℝ} (hp : 0 < p) (S : Set ℝ) :
    volume (Set.Ioo (0 : ℝ) 1 ∩ (fun u : ℝ ↦ a + u * p) ⁻¹' S) * ENNReal.ofReal p =
      volume (Set.Ioo a (a + p) ∩ S) := by
  have hset :
      Set.Ioo (0 : ℝ) 1 ∩ (fun u : ℝ ↦ a + u * p) ⁻¹' S =
        (fun u : ℝ ↦ u * p) ⁻¹' ((fun x : ℝ ↦ x + a) ⁻¹' (Set.Ioo a (a + p) ∩ S)) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hu0, hu1⟩, huS⟩
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      simpa [add_comm] using huS
    · rintro ⟨⟨ha1, ha2⟩, huS⟩
      have hu0 : 0 < u := by nlinarith
      have hu1 : u < 1 := by nlinarith
      refine ⟨⟨hu0, hu1⟩, ?_⟩
      simpa [add_comm] using huS
  rw [hset, Real.volume_preimage_mul_right hp.ne',
    measure_preimage_add_right volume a (Set.Ioo a (a + p) ∩ S),
    abs_of_pos (inv_pos.mpr hp), ENNReal.ofReal_inv_of_pos hp]
  have hne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hnetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [mul_assoc, mul_comm (volume _), ← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]

/-- Exact calibration theorem for the randomised probability integral transform
(`nbhawkes.tex:574-576`): when `Y ~ P` on `ℕ` has cumulative distribution function
`F = discreteNatCDF P` and `U ~ Uniform(0, 1)` independently, `\mathrm{PIT}(Y, U)` is distributed
as `Uniform(0, 1)`. -/
theorem map_randomisedPIT_eq_uniform (P : Measure ℕ) [IsProbabilityMeasure P] :
    (P.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))).map
        (fun q : ℕ × ℝ ↦ randomisedPIT (discreteNatCDF P) q.1 q.2) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  set U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  set F : ℤ → ℝ := discreteNatCDF P
  set φ : ℕ × ℝ → ℝ := fun q ↦ randomisedPIT F q.1 q.2
  have hU_univ : U Set.univ = 1 := by
    simp [U, Real.volume_Ioo]
  have : IsProbabilityMeasure U := ⟨hU_univ⟩
  have hφ_meas : Measurable φ := by
    have h1 : Measurable (fun y : ℕ ↦ F ((y : ℤ) - 1)) := measurable_of_countable _
    have h2 : Measurable (fun y : ℕ ↦ F (y : ℤ) - F ((y : ℤ) - 1)) := measurable_of_countable _
    exact (h1.comp measurable_fst).add (measurable_snd.mul (h2.comp measurable_fst))
  ext S hS
  rw [Measure.map_apply hφ_meas hS, Measure.prod_apply (hφ_meas hS),
    lintegral_countable' _]
  set a : ℕ → ℝ := fun y ↦ F ((y : ℤ) - 1)
  set b : ℕ → ℝ := fun y ↦ F (y : ℤ)
  have hterm : ∀ y : ℕ,
      U (Prod.mk y ⁻¹' (φ ⁻¹' S)) * P {y} = volume (Set.Ioo (a y) (b y) ∩ S) := by
    intro y
    have hdiff : b y - a y = (P {y}).toReal := discreteNatCDF_sub_prev P y
    by_cases hPy : P {y} = 0
    · have hp0 : b y - a y = 0 := by rw [hdiff, hPy, ENNReal.toReal_zero]
      have hIoo : Set.Ioo (a y) (b y) = ∅ := Set.Ioo_eq_empty (by linarith)
      simp [hPy, hIoo]
    · have hp_pos : 0 < (P {y}).toReal :=
        ENNReal.toReal_pos hPy (measure_ne_top P _)
      have hPy_eq : P {y} = ENNReal.ofReal ((P {y}).toReal) :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      have hU_eq : U (Prod.mk y ⁻¹' (φ ⁻¹' S)) =
          volume (Set.Ioo (0 : ℝ) 1 ∩ (fun u : ℝ ↦ a y + u * (P {y}).toReal) ⁻¹' S) := by
        change (volume.restrict (Set.Ioo (0 : ℝ) 1)) ((Prod.mk y) ⁻¹' (φ ⁻¹' S)) = _
        rw [Measure.restrict_apply ((hφ_meas hS).preimage measurable_prodMk_left)]
        congr 1
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, φ, randomisedPIT_def, a, b, hdiff,
          and_comm]
      rw [hU_eq]
      calc
        volume (Set.Ioo (0 : ℝ) 1 ∩ (fun u : ℝ ↦ a y + u * (P {y}).toReal) ⁻¹' S) * P {y}
            = volume (Set.Ioo (0 : ℝ) 1 ∩ (fun u : ℝ ↦ a y + u * (P {y}).toReal) ⁻¹' S) *
                ENNReal.ofReal ((P {y}).toReal) := by
              conv_lhs => rhs; rw [hPy_eq]
        _ = volume (Set.Ioo (a y) (a y + (P {y}).toReal) ∩ S) :=
              volume_preimage_affine_Ioo hp_pos S
        _ = volume (Set.Ioo (a y) (b y) ∩ S) := by
              congr 3
              linarith
  rw [tsum_congr hterm]
  have hdisj : Pairwise fun y₁ y₂ : ℕ ↦
      Disjoint (Set.Ioo (a y₁) (b y₁) ∩ S) (Set.Ioo (a y₂) (b y₂) ∩ S) := by
    have hdisj_lt : ∀ {y₁ y₂ : ℕ}, y₁ < y₂ →
        Disjoint (Set.Ioo (a y₁) (b y₁) ∩ S) (Set.Ioo (a y₂) (b y₂) ∩ S) := by
      intro y₁ y₂ hlt
      refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left ?_
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hle : (y₁ : ℤ) ≤ (y₂ : ℤ) - 1 := by omega
      have hmon : b y₁ ≤ a y₂ := discreteNatCDF_mono P hle
      linarith [hx1.2, hx2.1]
    intro y₁ y₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdisj_lt hlt
    · exact (hdisj_lt hgt).symm
  rw [← measure_iUnion hdisj fun y ↦ measurableSet_Ioo.inter hS, ← Set.iUnion_inter,
    Measure.restrict_apply hS]
  have hdiff_null : volume (Set.Ioo (0 : ℝ) 1 \ ⋃ y : ℕ, Set.Ioo (a y) (b y)) = 0 := by
    refine measure_mono_null ?_ ((Set.countable_range a).measure_zero volume)
    intro x ⟨hx01, hx_not⟩
    have htend := tendsto_discreteNatCDF_atTop P
    have hev : ∃ N : ℕ, x < b N := by
      have hgt : ∀ᶠ n : ℕ in Filter.atTop, x < b n := by
        have hball : Set.Ioi x ∈ nhds (1 : ℝ) := Ioi_mem_nhds hx01.2
        exact htend.eventually hball
      exact hgt.exists
    classical
    let y : ℕ := Nat.find hev
    have hy_lt : x < b y := Nat.find_spec hev
    have hay_le : a y ≤ x := by
      cases hy_eq : y with
      | zero =>
        have ha0 : a 0 = 0 := discreteNatCDF_of_neg P (by omega)
        linarith [hx01.1]
      | succ k =>
        have hnot : ¬ (x < b k) := by
          have hklt : k < Nat.find hev := by
            change k < y
            rw [hy_eq]
            exact Nat.lt_succ_self k
          exact Nat.find_min hev hklt
        have hak : a (k + 1) = b k := by
          simp only [a, b]
          congr 1
          omega
        linarith
    have heq : a y = x := by
      by_contra hne
      exact hx_not (Set.mem_iUnion.mpr ⟨y, lt_of_le_of_ne hay_le hne, hy_lt⟩)
    exact ⟨y, heq⟩
  have hnull_inter :
      volume ((Set.Ioo (0 : ℝ) 1 \ ⋃ y : ℕ, Set.Ioo (a y) (b y)) ∩ S) = 0 :=
    measure_mono_null Set.inter_subset_left hdiff_null
  have hunion_eq :
      S ∩ Set.Ioo (0 : ℝ) 1 =
        ((⋃ y : ℕ, Set.Ioo (a y) (b y)) ∩ S) ∪
          ((Set.Ioo (0 : ℝ) 1 \ ⋃ y : ℕ, Set.Ioo (a y) (b y)) ∩ S) := by
    ext x
    constructor
    · intro ⟨hxS, hx01⟩
      by_cases hmem : x ∈ ⋃ y : ℕ, Set.Ioo (a y) (b y)
      · exact Or.inl ⟨hmem, hxS⟩
      · exact Or.inr ⟨⟨hx01, hmem⟩, hxS⟩
    · rintro (⟨hmem, hxS⟩ | ⟨⟨hx01, _⟩, hxS⟩)
      · rcases Set.mem_iUnion.mp hmem with ⟨z, hz1, hz2⟩
        have ha0 : 0 ≤ a z := discreteNatCDF_nonneg P _
        have hb1 : b z ≤ 1 := discreteNatCDF_le_one P _
        exact ⟨hxS, lt_of_le_of_lt ha0 hz1, lt_of_lt_of_le hz2 hb1⟩
      · exact ⟨hxS, hx01⟩
  rw [hunion_eq]
  refine le_antisymm (measure_mono Set.subset_union_left) ?_
  calc
    volume (((⋃ y : ℕ, Set.Ioo (a y) (b y)) ∩ S) ∪
        ((Set.Ioo (0 : ℝ) 1 \ ⋃ y : ℕ, Set.Ioo (a y) (b y)) ∩ S))
        ≤ volume ((⋃ y : ℕ, Set.Ioo (a y) (b y)) ∩ S) +
            volume ((Set.Ioo (0 : ℝ) 1 \ ⋃ y : ℕ, Set.Ioo (a y) (b y)) ∩ S) :=
          measure_union_le _ _
    _ = volume ((⋃ y : ℕ, Set.Ioo (a y) (b y)) ∩ S) := by rw [hnull_inter, add_zero]

end Papers.arxiv_2610_22742
