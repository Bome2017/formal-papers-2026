module

/- Source paper attribution (adapted work):
Authors: Alexander Shapiro and Yan Li.
Title: Statistical robustness and time consistency in risk averse optimization.
Source: arXiv:2611.23640 (v1), https://arxiv.org/abs/2611.23640.
Copyright © 2026 Alexander Shapiro and Yan Li.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode); provided without
  warranties per the CC BY 4.0 disclaimer of warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Papers.arxiv_2611_23640.LawInvarianceAndSpectral

import TauCeti.Probability.Quantile.Map

/-!
# Concavity in Probability and Statistical Robustness of Risk Functionals

This module formalizes Sections 2.1–2.2 of Shapiro and Li (`arXiv:2611.23640v1`), developing
concavity with respect to the probability measure, the Bernoulli benchmark curves for
Value-at-Risk and Average Value-at-Risk (together with three source discrepancies in the Bernoulli
computations), and statistical robustness / non-robustness results including Sierpiński's theorem
and non-robustness of law-invariant coherent risk measures on arbitrary nonatomic probability
spaces.

## Main declarations

* `Papers.arxiv_2611_23640.IsConcaveInProb`,
  `Papers.arxiv_2611_23640.isProbabilityMeasure_convexComb`,
  `Papers.arxiv_2611_23640.isConcaveInProb_sInf_expectation`,
  `Papers.arxiv_2611_23640.isConcaveInProb_rvExpectedShortfall`,
  `Papers.arxiv_2611_23640.isConcaveInProb_spectralRiskMeasure`: concavity of risk functionals in
  the probability measure, with proofs for variational expectation infima, Average Value-at-Risk,
  and coherent spectral risk measures.
* `Papers.arxiv_2611_23640.bernoulliMix`, `Papers.arxiv_2611_23640.bernoulliRisk`,
  `Papers.arxiv_2611_23640.concaveOn_bernoulliRisk_Icc`,
  `Papers.arxiv_2611_23640.cdf_bernoulliMix`, `Papers.arxiv_2611_23640.quantile_bernoulliMix`,
  `Papers.arxiv_2611_23640.rvValueAtRisk_bernoulliMix_id`,
  `Papers.arxiv_2611_23640.rvExpectedShortfall_bernoulliMix_id`: Bernoulli mixture benchmark curves.
* `Papers.arxiv_2611_23640.erratum_bernoulliQuantile_at_half`,
  `Papers.arxiv_2611_23640.erratum_bernoulliVaR_at_one_eighth`,
  `Papers.arxiv_2611_23640.erratum_bernoulliVaR_at_seven_eighths`,
  `Papers.arxiv_2611_23640.exists_sup_concaveOn_eq_indicator_Ico`,
  `Papers.arxiv_2611_23640.not_exists_sup_isConcaveInProb_eq_rvValueAtRisk`,
  `Papers.arxiv_2611_23640.erratum_bernoulliAVaR_at_three_quarters`: witnesses for the Bernoulli
  quantile, VaR, and AVaR formulas and the repaired non-representability theorem for VaR (see
  `README.md`).
* `Papers.arxiv_2611_23640.contamMeasure`, `Papers.arxiv_2611_23640.integral_contamMeasure`,
  `Papers.arxiv_2611_23640.rvValueAtRisk_contamMeasure_le`,
  `Papers.arxiv_2611_23640.le_rvValueAtRisk_contamMeasure`,
  `Papers.arxiv_2611_23640.contamMeasure_ineq_of_isConcaveInProb`,
  `Papers.arxiv_2611_23640.iSup_contamMeasure_ineq_of_isConcaveInProb`,
  `Papers.arxiv_2611_23640.not_robust_spectralRiskMeasure`: statistical robustness of Value-at-Risk
  and non-robustness of expectation, concave-in-`P` risk functionals, suprema thereof, and coherent
  spectral risk measures.
* `Papers.arxiv_2611_23640.exists_subset_measure_eq_of_isNonatomic`,
  `Papers.arxiv_2611_23640.exists_partition_measure_eq_of_isNonatomic`,
  `Papers.arxiv_2611_23640.nonRobust_of_coherent_isNonatomic`: Sierpiński's theorem on finite
  nonatomic measures, equal-mass measurable partitions, and non-robustness of law-invariant
  coherent risk measures on any nonatomic probability space.

## Source correspondence

All references are to `Non-convex-Nov16.tex` (`arXiv:2611.23640v1`):

* Section 2.1 (Def. 2.4, Eq. `(2.6)`, lines 570–588):
  `Papers.arxiv_2611_23640.IsConcaveInProb`,
  `Papers.arxiv_2611_23640.isProbabilityMeasure_convexComb`,
  `Papers.arxiv_2611_23640.isConcaveInProb_sInf_expectation`,
  `Papers.arxiv_2611_23640.isConcaveInProb_rvExpectedShortfall`,
  `Papers.arxiv_2611_23640.isConcaveInProb_spectralRiskMeasure`.
* Section 2.1 Bernoulli examples (Eq. `(2.7)`–`(2.9)`, lines 589–625):
  `Papers.arxiv_2611_23640.bernoulliMix`, `Papers.arxiv_2611_23640.bernoulliMix_convexComb`,
  `Papers.arxiv_2611_23640.bernoulliRisk`, `Papers.arxiv_2611_23640.concaveOn_bernoulliRisk_Icc`,
  `Papers.arxiv_2611_23640.cdf_bernoulliMix`, `Papers.arxiv_2611_23640.quantile_bernoulliMix`,
  `Papers.arxiv_2611_23640.rvValueAtRisk_bernoulliMix_id`,
  `Papers.arxiv_2611_23640.rvExpectedShortfall_bernoulliMix_id`,
  `Papers.arxiv_2611_23640.concaveOn_rvExpectedShortfall_bernoulliMix_id`,
  `Papers.arxiv_2611_23640.not_exists_sup_isConcaveInProb_eq_rvValueAtRisk`.
* Section 2.2 (Eq. `(2.10)`, lines 628–652):
  `Papers.arxiv_2611_23640.contamMeasure`, `Papers.arxiv_2611_23640.integral_contamMeasure`,
  `Papers.arxiv_2611_23640.rvValueAtRisk_contamMeasure_le`,
  `Papers.arxiv_2611_23640.le_rvValueAtRisk_contamMeasure`,
  `Papers.arxiv_2611_23640.contamMeasure_ineq_of_isConcaveInProb`,
  `Papers.arxiv_2611_23640.iSup_contamMeasure_ineq_of_isConcaveInProb`,
  `Papers.arxiv_2611_23640.not_robust_spectralRiskMeasure`,
  `Papers.arxiv_2611_23640.exists_subset_measure_eq_of_isNonatomic`,
  `Papers.arxiv_2611_23640.exists_partition_measure_eq_of_isNonatomic`,
  `Papers.arxiv_2611_23640.nonRobust_of_coherent_isNonatomic`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace Papers.arxiv_2611_23640

/-! ### Concavity in probability (Section 2.1, Eq. 2.6) -/

section ConcavityInProb

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A risk functional `(P, f) ↦ R P f` is **concave in probability** on `Z` (Eq. 2.6) if for all
probability measures `P, Q`, all `τ ∈ [0, 1]`, and all `f ∈ Z`,
`τ * R P f + (1 - τ) * R Q f ≤`
`R (ENNReal.ofReal τ • P + ENNReal.ofReal (1 - τ) • Q) f`. -/
@[expose]
def IsConcaveInProb (Z : Submodule ℝ (Ω → ℝ))
    (R : Measure Ω → (Ω → ℝ) → ℝ) : Prop :=
  ∀ (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ Z,
      τ * R P f + (1 - τ) * R Q f ≤
        R (ENNReal.ofReal τ • P + ENNReal.ofReal (1 - τ) • Q) f

/-- Definitional equality for `Papers.arxiv_2611_23640.IsConcaveInProb`. -/
lemma isConcaveInProb_def (Z : Submodule ℝ (Ω → ℝ))
    (R : Measure Ω → (Ω → ℝ) → ℝ) :
    IsConcaveInProb Z R =
      (∀ (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ Z,
          τ * R P f + (1 - τ) * R Q f ≤
            R (ENNReal.ofReal τ • P + ENNReal.ofReal (1 - τ) • Q) f) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.IsConcaveInProb`. -/
@[simp, grind =] lemma isConcaveInProb_iff {Z : Submodule ℝ (Ω → ℝ)}
    {R : Measure Ω → (Ω → ℝ) → ℝ} :
    IsConcaveInProb Z R ↔
      ∀ (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ Z,
          τ * R P f + (1 - τ) * R Q f ≤
            R (ENNReal.ofReal τ • P + ENNReal.ofReal (1 - τ) • Q) f := by rfl

/-- Any convex combination `ENNReal.ofReal τ • P + ENNReal.ofReal (1 - τ) • Q` of two
probability measures with `τ ∈ [0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_convexComb (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal τ • P + ENNReal.ofReal (1 - τ) • Q) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hτ.1 (sub_nonneg.mpr hτ.2), add_sub_cancel, ENNReal.ofReal_one]

/-- An infimum of expectations `P ↦ sInf (Set.range fun θ ↦ ∫ ω, Ψ (f ω) θ ∂P)` over a
nonempty parameter space `Θ` is concave in the probability measure `P`. -/
theorem isConcaveInProb_sInf_expectation {Θ : Type*} [Nonempty Θ]
    (Z : Submodule ℝ (Ω → ℝ)) (Ψ : ℝ → Θ → ℝ)
    (h_int : ∀ (P : Measure Ω) [IsProbabilityMeasure P], ∀ f ∈ Z, ∀ θ : Θ,
      Integrable (fun ω ↦ Ψ (f ω) θ) P)
    (h_bdd : ∀ (P : Measure Ω) [IsProbabilityMeasure P], ∀ f ∈ Z,
      BddBelow (Set.range fun θ : Θ ↦ ∫ ω, Ψ (f ω) θ ∂P)) :
    IsConcaveInProb Z (fun P f ↦ sInf (Set.range fun θ : Θ ↦ ∫ ω, Ψ (f ω) θ ∂P)) := by
  intro P Q _ _ τ hτ f hf
  dsimp only
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨θ, rfl⟩
  dsimp only
  have hP_int := h_int P f hf θ
  have hQ_int := h_int Q f hf θ
  have h_lin :
      ∫ ω, Ψ (f ω) θ ∂(ENNReal.ofReal τ • P + ENNReal.ofReal (1 - τ) • Q) =
        τ * ∫ ω, Ψ (f ω) θ ∂P + (1 - τ) * ∫ ω, Ψ (f ω) θ ∂Q := by
    rw [integral_add_measure (hP_int.smul_measure ENNReal.ofReal_ne_top)
        (hQ_int.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hτ.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hτ.2)]
  rw [h_lin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (csInf_le (h_bdd P f hf) ⟨θ, rfl⟩) hτ.1)
    (mul_le_mul_of_nonneg_left (csInf_le (h_bdd Q f hf) ⟨θ, rfl⟩) (sub_nonneg.mpr hτ.2))

/-- Average Value-at-Risk `rvExpectedShortfall P (1 - α)` is concave in `P` on bounded
measurable random variables for every `α ∈ (0, 1]`. -/
theorem isConcaveInProb_rvExpectedShortfall {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsConcaveInProb (boundedMeasurableRiskSpace Ω)
      (fun P f ↦ rvExpectedShortfall P (1 - α) f) := by
  let Ψ : ℝ → ℝ → ℝ := fun z θ ↦ θ + α⁻¹ * max (z - θ) 0
  have h_int : ∀ (P : Measure Ω) [IsProbabilityMeasure P],
      ∀ f ∈ boundedMeasurableRiskSpace Ω,
        ∀ θ : ℝ, Integrable (fun ω ↦ Ψ (f ω) θ) P := by
    intro P _ f ⟨hf_meas, B, hB⟩ θ
    have hf_int : Integrable f P := .of_bound hf_meas.aestronglyMeasurable B
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hB ω)
    exact (integrable_const θ).add
      (((hf_int.sub (integrable_const θ)).sup (integrable_zero Ω ℝ P)).const_mul α⁻¹)
  have h_bdd : ∀ (P : Measure Ω) [IsProbabilityMeasure P],
      ∀ f ∈ boundedMeasurableRiskSpace Ω,
        BddBelow (Set.range fun θ : ℝ ↦ ∫ ω, Ψ (f ω) θ ∂P) := by
    intro P _ f ⟨hf_meas, B, hB⟩
    refine ⟨-B, ?_⟩
    rintro _ ⟨θ, rfl⟩
    have hint_f : Integrable f P := .of_bound hf_meas.aestronglyMeasurable B
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hB ω)
    have h1_le : 1 ≤ α⁻¹ := (one_le_inv₀ hα.1).mpr hα.2
    have hpt : ∀ ω, f ω ≤ Ψ (f ω) θ := fun ω ↦ by
      have hmax : f ω - θ ≤ α⁻¹ * max (f ω - θ) 0 :=
        (le_max_left _ _).trans (le_mul_of_one_le_left (le_max_right _ _) h1_le)
      dsimp only [Ψ]
      linarith
    have hnegB : ∫ _ : Ω, -B ∂P ≤ ∫ ω, f ω ∂P :=
      integral_mono (integrable_const (-B)) hint_f fun ω ↦ neg_le_of_abs_le (hB ω)
    have hle := integral_mono hint_f (h_int P f ⟨hf_meas, B, hB⟩ θ) hpt
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hnegB
    exact hnegB.trans hle
  have h_conc := isConcaveInProb_sInf_expectation (boundedMeasurableRiskSpace Ω) Ψ h_int h_bdd
  intro P Q _ _ τ hτ f hf
  dsimp only
  have hP_comb : IsProbabilityMeasure (ENNReal.ofReal τ • P + ENNReal.ofReal (1 - τ) • Q) :=
    isProbabilityMeasure_convexComb P Q hτ
  have hfP : Integrable f P := .of_bound hf.1.aestronglyMeasurable hf.2.choose
    (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hf.2.choose_spec ω)
  have hfQ : Integrable f Q := .of_bound hf.1.aestronglyMeasurable hf.2.choose
    (ae_of_all Q fun ω ↦ by simpa [Real.norm_eq_abs] using hf.2.choose_spec ω)
  have hfPQ : Integrable f (ENNReal.ofReal τ • P + ENNReal.ofReal (1 - τ) • Q) :=
    (hfP.smul_measure ENNReal.ofReal_ne_top).add_measure (hfQ.smul_measure ENNReal.ofReal_ne_top)
  have h_eq : ∀ (M : Measure Ω) [IsProbabilityMeasure M], Integrable f M →
      sInf (Set.range fun θ : ℝ ↦ ∫ ω, Ψ (f ω) θ ∂M) =
        rvExpectedShortfall M (1 - α) f := fun M _ hfM ↦ by
    rw [rvExpectedShortfall_eq_sInf hα hfM]
    refine congrArg sInf (Set.ext fun y ↦ exists_congr fun θ ↦ ?_)
    have hmax_int : Integrable (fun ω ↦ max (f ω - θ) 0) M :=
      (hfM.sub (integrable_const θ)).sup (integrable_zero Ω ℝ M)
    dsimp only [Ψ]
    rw [integral_add (integrable_const θ) (hmax_int.const_mul α⁻¹),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  rw [← h_eq P hfP, ← h_eq Q hfQ, ← h_eq _ hfPQ]
  exact h_conc P Q τ hτ f hf

private lemma integrableOn_spectrum_mul_quantile_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Set.Ioo (0 : ℝ) 1)) {f : Ω → ℝ}
    (hf : f ∈ boundedMeasurableRiskSpace Ω) :
    IntegrableOn (fun t ↦ σ t * (P.map f).quantile t) (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨hf_meas, B, hB⟩ := hf
  have hmap_prob : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  have hae : ∀ᵐ x ∂(P.map f), x ∈ Set.Icc (-B) B := by
    change ∀ᵐ x ∂(P.map f), -B ≤ x ∧ x ≤ B
    rw [ae_map_iff hf_meas.aemeasurable measurableSet_Icc]
    exact ae_of_all P fun ω ↦ abs_le.mp (hB ω)
  refine (hσ.norm.const_mul B).mono'
    (hσ.aestronglyMeasurable.mul (Measure.measurable_quantile (P.map f)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
  rw [norm_mul, mul_comm B, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr (ordConnected_Icc.quantile_mem hae ht.1 ht.2)) (abs_nonneg _)

/-- Every coherent spectral risk measure `fun P f ↦ spectralRiskMeasure σ (P.map f)`
(`IsRiskSpectrum σ`) is concave in the probability measure `P` on bounded measurable random
variables. -/
theorem isConcaveInProb_spectralRiskMeasure {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) :
    IsConcaveInProb (boundedMeasurableRiskSpace Ω)
      (fun P f ↦ spectralRiskMeasure σ (P.map f)) := by
  intro P Q _ _ τ hτ f hf
  let Pτ := ENNReal.ofReal τ • P + ENNReal.ofReal (1 - τ) • Q
  have hPτ_prob : IsProbabilityMeasure Pτ := isProbabilityMeasure_convexComb P Q hτ
  have hP_map : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.1.aemeasurable).mpr inferInstance
  have hQ_map : IsProbabilityMeasure (Q.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.1.aemeasurable).mpr inferInstance
  have hPτ_map : IsProbabilityMeasure (Pτ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.1.aemeasurable).mpr inferInstance
  have hfP : Integrable f P := .of_bound hf.1.aestronglyMeasurable hf.2.choose
    (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hf.2.choose_spec ω)
  have hfQ : Integrable f Q := .of_bound hf.1.aestronglyMeasurable hf.2.choose
    (ae_of_all Q fun ω ↦ by simpa [Real.norm_eq_abs] using hf.2.choose_spec ω)
  have hfPτ : Integrable f Pτ :=
    (hfP.smul_measure ENNReal.ofReal_ne_top).add_measure (hfQ.smul_measure ENNReal.ofReal_ne_top)
  have hqP : IntegrableOn (P.map f).quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff _).mpr
      ((integrable_map_measure aestronglyMeasurable_id hf.1.aemeasurable).mpr hfP)
  have hqQ : IntegrableOn (Q.map f).quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff _).mpr
      ((integrable_map_measure aestronglyMeasurable_id hf.1.aemeasurable).mpr hfQ)
  have hqPτ : IntegrableOn (Pτ.map f).quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff _).mpr
      ((integrable_map_measure aestronglyMeasurable_id hf.1.aemeasurable).mpr hfPτ)
  have h_le_N : ∀ N : ℕ,
      let tN : Fin (N + 2) → ℝ := fun k ↦ (k.1 : ℝ) / ((N : ℝ) + 1)
      let σN : Fin (N + 1) → ℝ := fun i ↦ σ ((i.1 : ℝ) / ((N : ℝ) + 1))
      τ * spectralRiskMeasure (stepSpectrum tN σN) (P.map f) +
          (1 - τ) * spectralRiskMeasure (stepSpectrum tN σN) (Q.map f) ≤
        spectralRiskMeasure (stepSpectrum tN σN) (Pτ.map f) := by
    intro N tN σN
    have ht_strict : StrictMono tN := fun i j hij ↦
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)
    have ht0 : tN 0 = 0 := by simp [tN]
    have ht1 : tN (Fin.last (N + 1)) = 1 := by
      simp only [tN, Fin.val_last, Nat.cast_add, Nat.cast_one]
      exact div_self (by positivity)
    have ht_lt : ∀ j : Fin (N + 1), tN j.castSucc < 1 :=
      fun j ↦ ht1 ▸ ht_strict (Fin.castSucc_lt_last j)
    have hσN_nonneg : ∀ i, 0 ≤ σN i := fun i ↦ hσ.nonneg _ ⟨by positivity, ht_lt i⟩
    have hσN_mono : Monotone σN := fun i j hij ↦
      hσ.monotoneOn ⟨by positivity, ht_lt i⟩ ⟨by positivity, ht_lt j⟩
        (ht_strict.monotone (Fin.castSucc_le_castSucc_iff.mpr hij))
    rw [spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall ht_strict ht0 ht1 σN hqP,
      spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall ht_strict ht0 ht1 σN hqQ,
      spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall ht_strict ht0 ht1 σN hqPτ,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hw : 0 ≤ kusuokaWeight tN σN j :=
      kusuokaWeight_nonneg ht_lt hσN_nonneg hσN_mono j
    have hterm :
        τ * (kusuokaWeight tN σN j * expectedShortfall (P.map f) (tN j.castSucc)) +
            (1 - τ) * (kusuokaWeight tN σN j * expectedShortfall (Q.map f) (tN j.castSucc)) =
          kusuokaWeight tN σN j *
            (τ * expectedShortfall (P.map f) (tN j.castSucc) +
              (1 - τ) * expectedShortfall (Q.map f) (tN j.castSucc)) := by ring
    rw [hterm]
    refine mul_le_mul_of_nonneg_left ?_ hw
    rcases (show 0 ≤ tN j.castSucc by positivity).eq_or_lt with h0 | hpos
    · rw [← h0, expectedShortfall_zero, expectedShortfall_zero, expectedShortfall_zero]
      change τ * (∫ x : ℝ, id x ∂(P.map f)) + (1 - τ) * (∫ x : ℝ, id x ∂(Q.map f)) ≤
        ∫ x : ℝ, id x ∂(Pτ.map f)
      rw [integral_map hf.1.aemeasurable aestronglyMeasurable_id,
        integral_map hf.1.aemeasurable aestronglyMeasurable_id,
        integral_map hf.1.aemeasurable aestronglyMeasurable_id]
      simp only [id_eq, Pτ]
      rw [integral_add_measure (hfP.smul_measure ENNReal.ofReal_ne_top)
          (hfQ.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal hτ.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hτ.2)]
    · have hα : 1 - tN j.castSucc ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨sub_pos.mpr (ht_lt j), sub_le_self 1 hpos.le⟩
      have heq : 1 - (1 - tN j.castSucc) = tN j.castSucc := by ring
      have h_es := isConcaveInProb_rvExpectedShortfall hα P Q τ hτ f hf
      dsimp only at h_es
      simp_rw [← rvExpectedShortfall_apply]
      rw [← heq]
      exact h_es
  have hP_q := integrableOn_spectrum_mul_quantile_bdd (P := P) hσ.integrableOn hf
  have hQ_q := integrableOn_spectrum_mul_quantile_bdd (P := Q) hσ.integrableOn hf
  have hPτ_q := integrableOn_spectrum_mul_quantile_bdd (P := Pτ) hσ.integrableOn hf
  dsimp only
  exact le_of_tendsto_of_tendsto'
    (((stepApprox_tendsto_spectralRiskMeasure hσ hP_q).const_mul τ).add
      ((stepApprox_tendsto_spectralRiskMeasure hσ hQ_q).const_mul (1 - τ)))
    (stepApprox_tendsto_spectralRiskMeasure hσ hPτ_q) h_le_N

end ConcavityInProb

/-! ### Bernoulli sample space, VaR/AVaR curves, and source discrepancies (lines 589–625) -/

section BernoulliBenchmark

/-- The Bernoulli mixture measure `B_τ = τ • δ_0 + (1 - τ) • δ_1` on `ℝ` (Eq. 2.7). -/
@[expose]
noncomputable def bernoulliMix (τ : ℝ) : Measure ℝ :=
  ENNReal.ofReal τ • Measure.dirac 0 + ENNReal.ofReal (1 - τ) • Measure.dirac 1

/-- Definitional equality for `Papers.arxiv_2611_23640.bernoulliMix`. -/
lemma bernoulliMix_def (τ : ℝ) :
    bernoulliMix τ =
      ENNReal.ofReal τ • Measure.dirac 0 + ENNReal.ofReal (1 - τ) • Measure.dirac 1 := rfl

@[simp] lemma bernoulliMix_zero : bernoulliMix 0 = Measure.dirac 1 := by
  simp [bernoulliMix_def]

@[simp] lemma bernoulliMix_one : bernoulliMix 1 = Measure.dirac 0 := by
  simp [bernoulliMix_def]

/-- For `τ ∈ [0, 1]`, `bernoulliMix τ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_bernoulliMix {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliMix τ) :=
  isProbabilityMeasure_convexComb (Measure.dirac 0) (Measure.dirac 1) hτ

/-- Affine linearity of `τ ↦ bernoulliMix τ` on `[0, 1]` (lines 594–597). -/
theorem bernoulliMix_convexComb {γ τ₁ τ₂ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliMix (γ * τ₁ + (1 - γ) * τ₂) =
      ENNReal.ofReal γ • bernoulliMix τ₁ +
        ENNReal.ofReal (1 - γ) • bernoulliMix τ₂ := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
  have h1τ₁ : 0 ≤ 1 - τ₁ := sub_nonneg.mpr hτ₁.2
  have h1τ₂ : 0 ≤ 1 - τ₂ := sub_nonneg.mpr hτ₂.2
  have h1_id :
      1 - (γ * τ₁ + (1 - γ) * τ₂) = γ * (1 - τ₁) + (1 - γ) * (1 - τ₂) := by ring
  rw [bernoulliMix_def, bernoulliMix_def, bernoulliMix_def, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul,
    ← ENNReal.ofReal_mul hγ.1, ← ENNReal.ofReal_mul hγ.1,
    ← ENNReal.ofReal_mul h1γ, ← ENNReal.ofReal_mul h1γ,
    add_add_add_comm, ← add_smul, ← add_smul,
    ← ENNReal.ofReal_add (mul_nonneg hγ.1 hτ₁.1) (mul_nonneg h1γ hτ₂.1),
    ← ENNReal.ofReal_add (mul_nonneg hγ.1 h1τ₁) (mul_nonneg h1γ h1τ₂), h1_id]

/-- The Bernoulli risk curve `τ ↦ R (bernoulliMix τ) Z` associated with a risk functional
`R` and random variable `Z` (Eq. 2.7). -/
@[expose]
noncomputable def bernoulliRisk (R : Measure ℝ → (ℝ → ℝ) → ℝ)
    (Z : ℝ → ℝ) (τ : ℝ) : ℝ :=
  R (bernoulliMix τ) Z

/-- Definitional equality for `Papers.arxiv_2611_23640.bernoulliRisk`. -/
lemma bernoulliRisk_def (R : Measure ℝ → (ℝ → ℝ) → ℝ) (Z : ℝ → ℝ) :
    bernoulliRisk R Z = fun τ ↦ R (bernoulliMix τ) Z := rfl

/-- Pointwise evaluation of `Papers.arxiv_2611_23640.bernoulliRisk`. -/
@[simp, grind =] lemma bernoulliRisk_apply (R : Measure ℝ → (ℝ → ℝ) → ℝ)
    (Z : ℝ → ℝ) (τ : ℝ) :
    bernoulliRisk R Z τ = R (bernoulliMix τ) Z := rfl

/-- If `R` is concave in `P` on `Z`, then `τ ↦ bernoulliRisk R f τ` is concave on `[0, 1]` for
every `f ∈ Z` (lines 593–598). -/
theorem concaveOn_bernoulliRisk_Icc {Z : Submodule ℝ (ℝ → ℝ)}
    {R : Measure ℝ → (ℝ → ℝ) → ℝ} (hR : IsConcaveInProb Z R)
    {f : ℝ → ℝ} (hf : f ∈ Z) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (bernoulliRisk R f) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb'
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, sub_nonneg.mp hb⟩
  have hPx : IsProbabilityMeasure (bernoulliMix x) := isProbabilityMeasure_bernoulliMix hx
  have hPy : IsProbabilityMeasure (bernoulliMix y) := isProbabilityMeasure_bernoulliMix hy
  simpa only [bernoulliRisk_apply, smul_eq_mul, bernoulliMix_convexComb ha_mem hx hy] using
    hR (bernoulliMix x) (bernoulliMix y) a ha_mem f hf

/-- Identification of `bernoulliMix τ` with Mathlib's `Ber((1 : ℝ), 0, ⟨1 - τ, ...⟩)`. -/
theorem bernoulliMix_eq_bernoulliMeasure {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliMix τ =
      Ber((1 : ℝ), 0, ⟨1 - τ, sub_nonneg.mpr hτ.2, sub_le_self 1 hτ.1⟩) := by
  let p : unitInterval := ⟨1 - τ, sub_nonneg.mpr hτ.2, sub_le_self 1 hτ.1⟩
  have h1 : (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (1 - τ) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hτ.2)]
    congr 1
  have h0 : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) = ENNReal.ofReal τ := by
    rw [ENNReal.ofReal_eq_coe_nnreal hτ.1]
    congr 1; ext; simp [p, unitInterval.coe_symm_eq]
  ext s _
  rw [bernoulliMix_def, bernoulliMeasure_def, add_apply, add_apply,
    smul_apply, smul_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, add_comm]
  change (ENNReal.ofReal (1 - τ) * Measure.dirac 1 s + ENNReal.ofReal τ * Measure.dirac 0 s) =
    (unitInterval.toNNReal p : ℝ≥0∞) * Measure.dirac 1 s +
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) * Measure.dirac 0 s
  rw [h1, h0]

/-- Exact CDF of `bernoulliMix τ` for `τ ∈ [0, 1]` (lines 600–601). -/
theorem cdf_bernoulliMix {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    cdf (bernoulliMix τ) z = if z < 0 then 0 else if z < 1 then τ else 1 := by
  rw [bernoulliMix_eq_bernoulliMeasure hτ, cdf_eq_real,
    bernoulliMeasure_real_apply _ measurableSet_Iic]
  simp only [Set.mem_Iic, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  split_ifs <;> linarith

/-- Exact left quantile of `bernoulliMix τ` for `τ ∈ [0, 1]` and `u ∈ (0, 1)`. -/
theorem quantile_bernoulliMix {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (bernoulliMix τ).quantile u = if u ≤ τ then 0 else 1 := by
  refine eq_of_forall_lt_iff fun x ↦ ?_
  rw [Measure.lt_quantile_iff _ hu.1 hu.2, cdf_bernoulliMix hτ]
  split_ifs <;> grind

/-- **Repaired Eq. (2.8)**: for `α ∈ (0, 1)` and `τ ∈ [0, 1]`,
`rvValueAtRisk (bernoulliMix τ) (1 - α) id = if τ < 1 - α then 1 else 0`. -/
theorem rvValueAtRisk_bernoulliMix_id {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    rvValueAtRisk (bernoulliMix τ) (1 - α) id = if τ < 1 - α then 1 else 0 := by
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [rvValueAtRisk_eq_quantile, Measure.map_id, quantile_bernoulliMix hτ h1α]
  split_ifs with h1 h2 h2
  · exact absurd h1 h2.not_ge
  · rfl
  · rfl
  · exact absurd (not_lt.mp h2) h1

/-- **Repaired Eq. (2.9)**: for `α ∈ (0, 1)` and `τ ∈ [0, 1]`,
`rvExpectedShortfall (bernoulliMix τ) (1 - α) id = min 1 (α⁻¹ * (1 - τ))`. -/
theorem rvExpectedShortfall_bernoulliMix_id {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    rvExpectedShortfall (bernoulliMix τ) (1 - α) id = min 1 (α⁻¹ * (1 - τ)) := by
  rw [rvExpectedShortfall_eq_integral_rvValueAtRisk (bernoulliMix τ) ⟨hα.1, hα.2.le⟩ id]
  have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) α,
      rvValueAtRisk (bernoulliMix τ) (1 - t) id =
        (Set.Ioo (0 : ℝ) (min α (1 - τ))).indicator (fun _ ↦ (1 : ℝ)) t := by
    intro t ht
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hα.2⟩
    rw [rvValueAtRisk_bernoulliMix_id ht01 hτ]
    by_cases hlt : t < 1 - τ
    · have hmem : t ∈ Set.Ioo (0 : ℝ) (min α (1 - τ)) := ⟨ht.1, lt_min ht.2 hlt⟩
      rw [ite_eq_left (by linarith : τ < 1 - t), Set.indicator_of_mem hmem]
    · have hnot : t ∉ Set.Ioo (0 : ℝ) (min α (1 - τ)) :=
        fun h ↦ hlt (lt_of_lt_of_le h.2 (min_le_right _ _))
      rw [ite_eq_right (fun h ↦ by linarith), Set.indicator_of_notMem hnot]
  have hinter : Set.Ioo (0 : ℝ) α ∩ Set.Ioo (0 : ℝ) (min α (1 - τ)) =
      Set.Ioo (0 : ℝ) (min α (1 - τ)) :=
    Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right (min_le_left _ _))
  have hm0 : 0 ≤ min α (1 - τ) := le_min hα.1.le (sub_nonneg.mpr hτ.2)
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_const, Measure.real,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hm0, smul_eq_mul, mul_one,
    mul_min_of_nonneg _ _ (inv_nonneg.mpr hα.1.le), inv_mul_cancel₀ hα.1.ne']

/-- The Bernoulli AVaR curve `τ ↦ rvExpectedShortfall (bernoulliMix τ) (1 - α) id` is concave
on `[0, 1]` for every `α ∈ (0, 1)`. -/
theorem concaveOn_rvExpectedShortfall_bernoulliMix_id {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun τ ↦ rvExpectedShortfall (bernoulliMix τ) (1 - α) id) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  rw [rvExpectedShortfall_bernoulliMix_id hα hx, rvExpectedShortfall_bernoulliMix_id hα hy,
    rvExpectedShortfall_bernoulliMix_id hα ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      by nlinarith [hx.2, hy.2]⟩]
  have hx0 : min (1 : ℝ) (α⁻¹ * (1 - x)) ≤ 1 := min_le_left _ _
  have hy0 : min (1 : ℝ) (α⁻¹ * (1 - y)) ≤ 1 := min_le_left _ _
  refine le_min (by nlinarith) ?_
  have hx1 : min (1 : ℝ) (α⁻¹ * (1 - x)) ≤ α⁻¹ * (1 - x) := min_le_right _ _
  have hy1 : min (1 : ℝ) (α⁻¹ * (1 - y)) ≤ α⁻¹ * (1 - y) := min_le_right _ _
  have hlin : a * (α⁻¹ * (1 - x)) + b * (α⁻¹ * (1 - y)) =
      α⁻¹ * (1 - (a * x + b * y)) := by
    calc a * (α⁻¹ * (1 - x)) + b * (α⁻¹ * (1 - y))
        = α⁻¹ * ((a + b) - (a * x + b * y)) := by ring
      _ = α⁻¹ * (1 - (a * x + b * y)) := by rw [hab]
  nlinarith

/-- **Erratum 1** (`Non-convex-Nov16.tex`, line 602): `(bernoulliMix (1 / 2)).quantile (1 / 2) = 0`,
disproving the claim `(F^{B_\tau})^{-1}(\beta) = 1` for `\beta \in [\tau, 1]`. -/
theorem erratum_bernoulliQuantile_at_half :
    (bernoulliMix (1 / 2)).quantile (1 / 2) = 0 ∧
      (bernoulliMix (1 / 2)).quantile (1 / 2) ≠ 1 := by
  have h := quantile_bernoulliMix (τ := 1 / 2) ⟨by norm_num, by norm_num⟩
    (u := 1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [le_refl, ↓reduceIte] at h
  exact ⟨h, by norm_num [h]⟩

/-- **Erratum 2 (witness 1)** (`Non-convex-Nov16.tex`, Eq. `(2.8)`, lines 604–611):
at `α = 1 / 4` and `τ = 1 / 8 < α`,
`rvValueAtRisk (bernoulliMix (1 / 8)) (1 - 1 / 4) id = 1 ≠ 0`. -/
theorem erratum_bernoulliVaR_at_one_eighth :
    (1 / 8 : ℝ) < 1 / 4 ∧
      rvValueAtRisk (bernoulliMix (1 / 8)) (1 - (1 / 4 : ℝ)) id = 1 ∧
      rvValueAtRisk (bernoulliMix (1 / 8)) (1 - (1 / 4 : ℝ)) id ≠ 0 := by
  have h := rvValueAtRisk_bernoulliMix_id (α := 1 / 4) ⟨by norm_num, by norm_num⟩
    (τ := 1 / 8) ⟨by norm_num, by norm_num⟩
  rw [ite_eq_left (by norm_num : (1 / 8 : ℝ) < 1 - 1 / 4)] at h
  exact ⟨by norm_num, h, by rw [h]; norm_num⟩

/-- **Erratum 2 (witness 2)** (`Non-convex-Nov16.tex`, Eq. `(2.8)`, lines 604–611):
at `α = 1 / 4` and `τ = 7 / 8 ≥ α`,
`rvValueAtRisk (bernoulliMix (7 / 8)) (1 - 1 / 4) id = 0 ≠ 1`. -/
theorem erratum_bernoulliVaR_at_seven_eighths :
    (1 / 4 : ℝ) ≤ 7 / 8 ∧
      rvValueAtRisk (bernoulliMix (7 / 8)) (1 - (1 / 4 : ℝ)) id = 0 ∧
      rvValueAtRisk (bernoulliMix (7 / 8)) (1 - (1 / 4 : ℝ)) id ≠ 1 := by
  have h := rvValueAtRisk_bernoulliMix_id (α := 1 / 4) ⟨by norm_num, by norm_num⟩
    (τ := 7 / 8) ⟨by norm_num, by norm_num⟩
  rw [ite_eq_right (fun hlt ↦ by norm_num at hlt)] at h
  exact ⟨by norm_num, h, by rw [h]; norm_num⟩

/-- **Erratum 2 (representability claim)** (`Non-convex-Nov16.tex`, line 612): the corrected
Bernoulli VaR curve `Set.indicator (Set.Ico 0 (1 - α)) 1` is representable as a pointwise `sSup`
of concave functions on `[0, 1]`. -/
theorem exists_sup_concaveOn_eq_indicator_Ico {α : ℝ} (_hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ g : ℕ → ℝ → ℝ,
      (∀ n : ℕ, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (g n)) ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        sSup (Set.range fun n : ℕ ↦ g n τ) =
          Set.indicator (Set.Ico (0 : ℝ) (1 - α)) 1 τ := by
  let g : ℕ → ℝ → ℝ := fun n τ ↦
    match n with
    | 0 => 0
    | k + 1 => min 1 (((k : ℝ) + 1) * (1 - α - τ))
  refine ⟨g, fun n ↦ ?_, fun τ hτ ↦ ?_⟩
  · cases n with
    | zero => exact concaveOn_const 0 (convex_Icc 0 1)
    | succ k =>
      refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [g, smul_eq_mul]
      have hx0 : min (1 : ℝ) (((k : ℝ) + 1) * (1 - α - x)) ≤ 1 := min_le_left _ _
      have hy0 : min (1 : ℝ) (((k : ℝ) + 1) * (1 - α - y)) ≤ 1 := min_le_left _ _
      refine le_min (by nlinarith) ?_
      have hx1 : min (1 : ℝ) (((k : ℝ) + 1) * (1 - α - x)) ≤
          ((k : ℝ) + 1) * (1 - α - x) := min_le_right _ _
      have hy1 : min (1 : ℝ) (((k : ℝ) + 1) * (1 - α - y)) ≤
          ((k : ℝ) + 1) * (1 - α - y) := min_le_right _ _
      have hlin : a * (((k : ℝ) + 1) * (1 - α - x)) + b * (((k : ℝ) + 1) * (1 - α - y)) =
          ((k : ℝ) + 1) * (1 - α - (a * x + b * y)) := by
        calc a * (((k : ℝ) + 1) * (1 - α - x)) + b * (((k : ℝ) + 1) * (1 - α - y))
            = ((k : ℝ) + 1) * ((a + b) * (1 - α) - (a * x + b * y)) := by ring
          _ = ((k : ℝ) + 1) * (1 - α - (a * x + b * y)) := by rw [hab, one_mul]
      nlinarith
  · have hbdd : BddAbove (Set.range fun n : ℕ ↦ g n τ) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact zero_le_one
      | succ k => exact min_le_left _ _
    by_cases hlt : τ < 1 - α
    · have hmem : τ ∈ Set.Ico (0 : ℝ) (1 - α) := ⟨hτ.1, hlt⟩
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - α - τ))
      have hk1 : 1 ≤ ((k : ℝ) + 1) * (1 - α - τ) := by
        have hpos : 0 < 1 - α - τ := sub_pos.mpr hlt
        have hlt' : (1 : ℝ) < (k : ℝ) * (1 - α - τ) := (div_lt_iff₀ hpos).mp hk
        nlinarith
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
        (le_csSup hbdd ⟨k + 1, min_eq_left hk1⟩)
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact zero_le_one
      | succ m => exact min_le_left _ _
    · have hnot : τ ∉ Set.Ico (0 : ℝ) (1 - α) := fun h ↦ hlt h.2
      rw [Set.indicator_of_notMem hnot]
      have h_le0 : ∀ n : ℕ, g n τ ≤ 0 := fun n ↦ by
        cases n with
        | zero => exact le_rfl
        | succ m =>
          have hnonpos : 1 - α - τ ≤ 0 := sub_nonpos.mpr (not_lt.mp hlt)
          exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos)
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
        (le_csSup hbdd ⟨0, rfl⟩)
      rintro _ ⟨n, rfl⟩
      exact h_le0 n

/-- **Intended theorem at line 613**: for `α ∈ (0, 1)`, no nonempty family `{R_i}_{i ∈ I}` of
risk measures satisfying `(A1)`–`(A3)` and concavity in `P` on `boundedMeasurableRiskSpace ℝ`
can have `⨆ i, R_i P f = rvValueAtRisk P (1 - α) f` for all `P, f`. -/
theorem not_exists_sup_isConcaveInProb_eq_rvValueAtRisk {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {I : Type*} [Nonempty I] (R : I → Measure ℝ → (ℝ → ℝ) → ℝ)
    (h_rm : ∀ i (P : Measure ℝ) [IsProbabilityMeasure P],
      IsRiskMeasureOn P (boundedMeasurableRiskSpace ℝ) (R i P))
    (h_hom : ∀ i (P : Measure ℝ) [IsProbabilityMeasure P],
      IsPosHomOn (boundedMeasurableRiskSpace ℝ) (R i P))
    (h_conc : ∀ i, IsConcaveInProb (boundedMeasurableRiskSpace ℝ) (R i)) :
    ¬ ∀ (P : Measure ℝ) [IsProbabilityMeasure P], ∀ f ∈ boundedMeasurableRiskSpace ℝ,
      sSup (Set.range fun i ↦ R i P f) = rvValueAtRisk P (1 - α) f := by
  intro hsup
  let f : ℝ → ℝ := fun x ↦ min 1 (max 0 x)
  have hf_meas : Measurable f :=
    measurable_const.min (measurable_const.max measurable_id)
  have hf_bdd : ∀ x : ℝ, |f x| ≤ 1 := fun x ↦
    abs_le.mpr
      ⟨by linarith [le_min (zero_le_one : (0 : ℝ) ≤ 1) (le_max_left 0 x)], min_le_left _ _⟩
  have hf : f ∈ boundedMeasurableRiskSpace ℝ := ⟨hf_meas, 1, hf_bdd⟩
  let τ : ℝ := 1 - α / 2
  have hτ : τ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [τ]
    exact ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hPτ : IsProbabilityMeasure (bernoulliMix τ) := isProbabilityMeasure_bernoulliMix hτ
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hP0 : IsProbabilityMeasure (bernoulliMix 0) := isProbabilityMeasure_bernoulliMix h0_mem
  have hP1 : IsProbabilityMeasure (bernoulliMix 1) := isProbabilityMeasure_bernoulliMix h1_mem
  have hRi_lb : ∀ i : I, α / 2 ≤ R i (bernoulliMix τ) f := by
    intro i
    have hf0 : f =ᵐ[bernoulliMix 0] fun _ ↦ (1 : ℝ) := by
      change ∀ᵐ x ∂bernoulliMix 0, f x = 1
      rw [bernoulliMix_zero, ae_dirac_iff (measurableSet_eq_fun hf_meas measurable_const)]
      simp [f]
    have hf1 : f =ᵐ[bernoulliMix 1] fun _ ↦ (0 : ℝ) := by
      change ∀ᵐ x ∂bernoulliMix 1, f x = 0
      rw [bernoulliMix_one, ae_dirac_iff (measurableSet_eq_fun hf_meas measurable_const)]
      simp [f]
    have hR0 : R i (bernoulliMix 0) f = 1 := by
      rw [(h_rm i (bernoulliMix 0)).congr_ae hf
          ((isRiskSpace_boundedMeasurableRiskSpace ℝ).const_mem 1) hf0,
        (h_rm i (bernoulliMix 0)).map_const_of_posHom (h_hom i (bernoulliMix 0)) 1]
    have hR1 : R i (bernoulliMix 1) f = 0 := by
      rw [(h_rm i (bernoulliMix 1)).congr_ae hf
          ((isRiskSpace_boundedMeasurableRiskSpace ℝ).const_mem 0) hf1,
        (h_rm i (bernoulliMix 1)).map_const_of_posHom (h_hom i (bernoulliMix 1)) 0]
    have hcv := (concaveOn_bernoulliRisk_Icc (h_conc i) hf).2 h1_mem h0_mem
      hτ.1 (sub_nonneg.mpr hτ.2) (by ring)
    simp only [bernoulliRisk_apply, smul_eq_mul, mul_one, mul_zero, add_zero, hR0, hR1] at hcv
    have hmul : τ * 0 + (1 - τ) * 1 = α / 2 := by simp [τ]
    linarith
  have hvar : rvValueAtRisk (bernoulliMix τ) (1 - α) f = 0 := by
    have hfeq : (bernoulliMix τ).map f = (bernoulliMix τ).map id := by
      refine Measure.map_congr ?_
      change ∀ᵐ x ∂bernoulliMix τ, f x = id x
      rw [ae_iff, bernoulliMix_def, add_apply, smul_apply, smul_apply]
      have h0 : f 0 = id 0 := by simp [f]
      have h1 : f 1 = id 1 := by simp [f]
      have hs : MeasurableSet {a : ℝ | ¬f a = id a} :=
        (measurableSet_eq_fun hf_meas measurable_id).compl
      rw [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
        Set.indicator_of_notMem (by simp [h0]), Set.indicator_of_notMem (by simp [h1]),
        smul_zero, smul_zero, add_zero]
    rw [rvValueAtRisk_apply, hfeq, ← rvValueAtRisk_apply, rvValueAtRisk_bernoulliMix_id hα hτ]
    exact ite_eq_right (fun hlt ↦ absurd hlt (not_lt.mpr (by dsimp [τ]; linarith [hα.1])))
  by_cases hbdd : BddAbove (Set.range fun i ↦ R i (bernoulliMix τ) f)
  · obtain ⟨i₀⟩ := ‹Nonempty I›
    have hge : α / 2 ≤ sSup (Set.range fun i ↦ R i (bernoulliMix τ) f) :=
      (hRi_lb i₀).trans (le_csSup hbdd ⟨i₀, rfl⟩)
    rw [hsup (bernoulliMix τ) f hf, hvar] at hge
    linarith [hα.1]
  · let g : ℝ → ℝ := fun x ↦ f x + 1
    have hg : g ∈ boundedMeasurableRiskSpace ℝ :=
      (isRiskSpace_boundedMeasurableRiskSpace ℝ).add_const_mem hf 1
    have hnotbdd_g : ¬ BddAbove (Set.range fun i ↦ R i (bernoulliMix τ) g) := by
      rintro ⟨M, hM⟩
      apply hbdd
      refine ⟨M - 1, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hRi_g : R i (bernoulliMix τ) g = R i (bernoulliMix τ) f + 1 :=
        (h_rm i (bernoulliMix τ)).isTransEquivOn f hf 1
      have hle := hM ⟨i, rfl⟩
      linarith
    have hzero_g : sSup (Set.range fun i ↦ R i (bernoulliMix τ) g) = 0 :=
      Real.sSup_of_not_bddAbove hnotbdd_g
    have hvar_g : rvValueAtRisk (bernoulliMix τ) (1 - α) g = 1 := by
      have htrans := isTransEquivOn_rvValueAtRisk (bernoulliMix τ) hα f hf_meas 1
      dsimp only [g] at *
      rw [htrans, hvar, zero_add]
    have heq := hsup (bernoulliMix τ) g hg
    rw [hzero_g, hvar_g] at heq
    norm_num at heq

/-- **Erratum 3** (`Non-convex-Nov16.tex`, Eq. `(2.9)`, lines 616–623): at `α = 1 / 2` and
`τ = 3 / 4 ∈ [α, 1]`,
`rvExpectedShortfall (bernoulliMix (3 / 4)) (1 - 1 / 2) id = 1 / 2 ≠ 1`. -/
theorem erratum_bernoulliAVaR_at_three_quarters :
    (1 / 2 : ℝ) ≤ 3 / 4 ∧
      rvExpectedShortfall (bernoulliMix (3 / 4)) (1 - (1 / 2 : ℝ)) id = 1 / 2 ∧
      rvExpectedShortfall (bernoulliMix (3 / 4)) (1 - (1 / 2 : ℝ)) id ≠ 1 := by
  have h := rvExpectedShortfall_bernoulliMix_id (α := 1 / 2) ⟨by norm_num, by norm_num⟩
    (τ := 3 / 4) ⟨by norm_num, by norm_num⟩
  have hval : min (1 : ℝ) ((1 / 2 : ℝ)⁻¹ * (1 - 3 / 4)) = 1 / 2 := by norm_num
  rw [hval] at h
  exact ⟨by norm_num, h, by rw [h]; norm_num⟩

end BernoulliBenchmark

/-! ### Statistical robustness of risk functionals (Section 2.2, lines 628–652) -/

section StatisticalRobustness

/-- The `ε`-contaminated measure `(1 - ε) • P + ε • δ_κ` on `ℝ` (lines 630–631). -/
@[expose]
noncomputable def contamMeasure (P : Measure ℝ) (ε κ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Measure.dirac κ

/-- Definitional equality for `Papers.arxiv_2611_23640.contamMeasure`. -/
lemma contamMeasure_def (P : Measure ℝ) (ε κ : ℝ) :
    contamMeasure P ε κ =
      ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Measure.dirac κ := rfl

/-- For a probability measure `P` and `ε ∈ [0, 1]`, `contamMeasure P ε κ` is a probability
measure. -/
theorem isProbabilityMeasure_contamMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (κ : ℝ) :
    IsProbabilityMeasure (contamMeasure P ε κ) := by
  have h_eq : 1 - (1 - ε) = ε := by ring
  simpa only [contamMeasure_def, h_eq] using
    isProbabilityMeasure_convexComb P (Measure.dirac κ)
      ⟨sub_nonneg.mpr hε.2, sub_le_self 1 hε.1⟩

/-- Cumulative distribution function of `contamMeasure P ε κ` for `ε ∈ [0, 1]`. -/
theorem cdf_contamMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (κ z : ℝ) :
    cdf (contamMeasure P ε κ) z = (1 - ε) * cdf P z + ε * if κ ≤ z then 1 else 0 := by
  have hPc : IsProbabilityMeasure (contamMeasure P ε κ) :=
    isProbabilityMeasure_contamMeasure P hε κ
  rw [cdf_eq_real, cdf_eq_real, contamMeasure_def]
  simp only [Measure.real, add_apply, smul_apply, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε.2),
    ENNReal.toReal_ofReal hε.1]
  congr 2
  rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply]
  simp only [Set.mem_Iic, Pi.one_apply]
  split_ifs <;> simp

/-- Expectation identity under `contamMeasure P ε κ` (lines 632–633). -/
theorem integral_contamMeasure (P : Measure ℝ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (κ : ℝ) {f : ℝ → ℝ} (hf : Integrable f P) :
    ∫ x, f x ∂(contamMeasure P ε κ) = (1 - ε) * ∫ x, f x ∂P + ε * f κ := by
  rw [contamMeasure_def, integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hε.2), ENNReal.toReal_ofReal hε.1, integral_dirac]

/-- Expectation is not statistically robust: for any `ε ∈ (0, 1)` and `M : ℝ`, a single Dirac
outlier shifts `∫ x, x ∂(contamMeasure P ε κ)` away from `∫ x, x ∂P` by more than `M`. -/
theorem not_robust_integral (P : Measure ℝ) (hP : Integrable id P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (M : ℝ) :
    ∃ κ : ℝ, M < |∫ x, x ∂(contamMeasure P ε κ) - ∫ x, x ∂P| := by
  refine ⟨∫ x, x ∂P + (|M| + 1) / ε, ?_⟩
  have hint := integral_contamMeasure P ⟨hε.1.le, hε.2.le⟩ (∫ x, x ∂P + (|M| + 1) / ε) hP
  simp only [id_eq] at hint
  rw [hint]
  have hdiff : ((1 - ε) * ∫ x, x ∂P + ε * (∫ x, x ∂P + (|M| + 1) / ε)) - ∫ x, x ∂P =
      |M| + 1 := by
    field_simp [hε.1.ne']
    ring
  rw [hdiff, abs_of_pos (by positivity)]
  linarith [le_abs_self M]

/-- **Statistical robustness of Value-at-Risk (upper bound, line 634)**: for `0 ≤ ε < α < 1`,
`rvValueAtRisk (contamMeasure P ε κ) (1 - α) id` is at most
`rvValueAtRisk P (1 - (α - ε) / (1 - ε)) id`, uniformly in `κ : ℝ`. -/
theorem rvValueAtRisk_contamMeasure_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε α : ℝ} (hε0 : 0 ≤ ε) (hεα : ε < α) (hα1 : α < 1) (κ : ℝ) :
    rvValueAtRisk (contamMeasure P ε κ) (1 - α) id ≤
      rvValueAtRisk P (1 - (α - ε) / (1 - ε)) id := by
  have hε : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0, (hεα.trans hα1).le⟩
  have h1ε : 0 < 1 - ε := sub_pos.mpr (hεα.trans hα1)
  have hPc : IsProbabilityMeasure (contamMeasure P ε κ) :=
    isProbabilityMeasure_contamMeasure P hε κ
  have hβ1_0 : 0 < 1 - α := sub_pos.mpr hα1
  have hβ1_1 : 1 - α < 1 := sub_lt_self 1 (hε0.trans_lt hεα)
  have hβ2_0 : 0 < 1 - (α - ε) / (1 - ε) := by
    rw [sub_pos, div_lt_one h1ε]; linarith
  have hβ2_1 : 1 - (α - ε) / (1 - ε) < 1 := by
    rw [sub_lt_self_iff]; exact div_pos (sub_pos.mpr hεα) h1ε
  rw [rvValueAtRisk_eq_quantile, rvValueAtRisk_eq_quantile, Measure.map_id, Measure.map_id,
    Measure.quantile_le_iff _ hβ1_0 hβ1_1, cdf_contamMeasure P hε κ]
  have hcdf : 1 - (α - ε) / (1 - ε) ≤ cdf P (P.quantile (1 - (α - ε) / (1 - ε))) :=
    Measure.le_cdf_quantile P hβ2_1
  have hmul : (1 - ε) * (1 - (α - ε) / (1 - ε)) ≤
      (1 - ε) * cdf P (P.quantile (1 - (α - ε) / (1 - ε))) :=
    mul_le_mul_of_nonneg_left hcdf h1ε.le
  have hsimp : (1 - ε) * (1 - (α - ε) / (1 - ε)) = 1 - α := by
    field_simp [h1ε.ne']; ring
  have hdir : 0 ≤ ε * if κ ≤ P.quantile (1 - (α - ε) / (1 - ε)) then (1 : ℝ) else 0 :=
    mul_nonneg hε0 (by split_ifs <;> norm_num)
  linarith

/-- **Statistical robustness of Value-at-Risk (lower bound, line 634)**: for `0 ≤ ε < 1 - α`
and `0 < α`, `rvValueAtRisk P (1 - α / (1 - ε)) id` is at most
`rvValueAtRisk (contamMeasure P ε κ) (1 - α) id`, uniformly in `κ : ℝ`. -/
theorem le_rvValueAtRisk_contamMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε α : ℝ} (hε0 : 0 ≤ ε) (hεα : ε < 1 - α) (hα0 : 0 < α) (κ : ℝ) :
    rvValueAtRisk P (1 - α / (1 - ε)) id ≤
      rvValueAtRisk (contamMeasure P ε κ) (1 - α) id := by
  have hα1 : α < 1 := by linarith
  have hε1 : ε < 1 := by linarith
  have hε : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0, hε1.le⟩
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hPc : IsProbabilityMeasure (contamMeasure P ε κ) :=
    isProbabilityMeasure_contamMeasure P hε κ
  have hβ0_0 : 0 < 1 - α / (1 - ε) := by
    rw [sub_pos, div_lt_one h1ε]; linarith
  have hβ0_1 : 1 - α / (1 - ε) < 1 := by
    rw [sub_lt_self_iff]; exact div_pos hα0 h1ε
  have hβ1_1 : 1 - α < 1 := sub_lt_self 1 hα0
  rw [rvValueAtRisk_eq_quantile, rvValueAtRisk_eq_quantile, Measure.map_id, Measure.map_id,
    Measure.quantile_le_iff P hβ0_0 hβ0_1]
  have hcdf := Measure.le_cdf_quantile (contamMeasure P ε κ) hβ1_1
  rw [cdf_contamMeasure P hε κ] at hcdf
  have hdir :
      ε * (if κ ≤ (contamMeasure P ε κ).quantile (1 - α) then (1 : ℝ) else 0) ≤ ε :=
    mul_le_of_le_one_right hε0 (by split_ifs <;> norm_num)
  have hineq : 1 - α - ε ≤ (1 - ε) * cdf P ((contamMeasure P ε κ).quantile (1 - α)) := by
    linarith
  have hdiv := (div_le_iff₀' h1ε).mpr hineq
  have hsimp : (1 - α - ε) / (1 - ε) = 1 - α / (1 - ε) := by
    field_simp [h1ε.ne']; ring
  linarith

/-- **Eq. (2.10)** (`\label{inequal}`, lines 637–640): any risk functional concave in `P` and
satisfying `(A1)`–`(A3)` at `Measure.dirac κ` satisfies
`(1 - ε) * R P f + ε * f κ ≤ R (contamMeasure P ε κ) f`. -/
theorem contamMeasure_ineq_of_isConcaveInProb {Z : Submodule ℝ (ℝ → ℝ)} (hZ : IsRiskSpace Z)
    {R : Measure ℝ → (ℝ → ℝ) → ℝ} (hconc : IsConcaveInProb Z R)
    (P : Measure ℝ) [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (κ : ℝ) (hrm : IsRiskMeasureOn (Measure.dirac κ) Z (R (Measure.dirac κ)))
    (hpos : IsPosHomOn Z (R (Measure.dirac κ))) {f : ℝ → ℝ} (hf : f ∈ Z) :
    (1 - ε) * R P f + ε * f κ ≤ R (contamMeasure P ε κ) f := by
  have hdir : R (Measure.dirac κ) f = f κ := by
    have hae : f =ᵐ[Measure.dirac κ] fun _ ↦ f κ := by
      change ∀ᵐ x ∂Measure.dirac κ, f x = f κ
      rw [ae_dirac_iff (measurableSet_eq_fun (hZ.measurable hf) measurable_const)]
    rw [hrm.congr_ae hf (hZ.const_mem (f κ)) hae, hrm.map_const_of_posHom hpos (f κ)]
  have hc :=
    hconc P (Measure.dirac κ) (1 - ε) ⟨sub_nonneg.mpr hε.2, sub_le_self 1 hε.1⟩ f hf
  have h1 : 1 - (1 - ε) = ε := by ring
  rw [h1, hdir] at hc
  exact hc

/-- **Supremum extension of Eq. (2.10)** (lines 641–650): for any nonempty family
`{R_i}_{i ∈ I}` of risk functionals satisfying `(A1)`–`(A3)` at `Measure.dirac κ` and
concavity in `P`,
`(1 - ε) * (⨆ i, R_i P f) + ε * f κ ≤ ⨆ i, R_i (contamMeasure P ε κ) f`. -/
theorem iSup_contamMeasure_ineq_of_isConcaveInProb {Z : Submodule ℝ (ℝ → ℝ)}
    (hZ : IsRiskSpace Z) {I : Type*} [Nonempty I] (R : I → Measure ℝ → (ℝ → ℝ) → ℝ)
    (hconc : ∀ i, IsConcaveInProb Z (R i))
    (P : Measure ℝ) [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (κ : ℝ) (hrm : ∀ i, IsRiskMeasureOn (Measure.dirac κ) Z (R i (Measure.dirac κ)))
    (hpos : ∀ i, IsPosHomOn Z (R i (Measure.dirac κ))) {f : ℝ → ℝ} (hf : f ∈ Z)
    (hbdd : BddAbove (Set.range fun i ↦ R i (contamMeasure P ε κ) f)) :
    (1 - ε) * (⨆ i, R i P f) + ε * f κ ≤ ⨆ i, R i (contamMeasure P ε κ) f := by
  rcases eq_or_lt_of_le hε.2 with rfl | hε1
  · obtain ⟨i₀⟩ := ‹Nonempty I›
    have h1 :=
      contamMeasure_ineq_of_isConcaveInProb hZ (hconc i₀) P hε κ (hrm i₀) (hpos i₀) hf
    simp only [sub_self, zero_mul, one_mul, zero_add] at h1 ⊢
    exact h1.trans (le_ciSup hbdd i₀)
  · have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    have h_each : ∀ i : I,
        R i P f ≤ ((⨆ j, R j (contamMeasure P ε κ) f) - ε * f κ) / (1 - ε) := fun i ↦ by
      have hi := (contamMeasure_ineq_of_isConcaveInProb hZ (hconc i) P hε κ (hrm i) (hpos i)
        hf).trans (le_ciSup hbdd i)
      exact (le_div_iff₀' h1ε).mpr (by linarith)
    have hsup := ciSup_le h_each
    linarith [(le_div_iff₀' h1ε).mp hsup]

/-- **Eq. (2.10) for coherent spectral risk measures**: for any `IsRiskSpectrum σ` and
compactly supported probability measure `P` on `ℝ`,
`(1 - ε) * spectralRiskMeasure σ P + ε * κ ≤ spectralRiskMeasure σ (contamMeasure P ε κ)`.
-/
theorem spectralRiskMeasure_contamMeasure_ineq {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ)
    (P : Measure ℝ) [IsProbabilityMeasure P] (hP : ∃ B : ℝ, ∀ᵐ x ∂P, |x| ≤ B)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (κ : ℝ) :
    (1 - ε) * spectralRiskMeasure σ P + ε * κ ≤
      spectralRiskMeasure σ (contamMeasure P ε κ) := by
  obtain ⟨B, hB⟩ := hP
  let B₀ : ℝ := max B |κ|
  let f : ℝ → ℝ := fun x ↦ max (-B₀) (min B₀ x)
  have hf_meas : Measurable f := measurable_const.max (measurable_const.min measurable_id)
  have hf_bdd : ∀ x : ℝ, |f x| ≤ B₀ := fun x ↦ by
    have h0 : 0 ≤ B₀ := (abs_nonneg κ).trans (le_max_right B |κ|)
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self h0) (min_le_left _ _)⟩
  have hf : f ∈ boundedMeasurableRiskSpace ℝ := ⟨hf_meas, B₀, hf_bdd⟩
  have hf_eq_id : ∀ x : ℝ, |x| ≤ B₀ → f x = x := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := abs_le.mp hx
    simp only [f, min_eq_right h2, max_eq_right h1]
  have hfP : P.map f = P := by
    have hae : f =ᵐ[P] id := hB.mono fun x hx ↦ hf_eq_id x (hx.trans (le_max_left B |κ|))
    rw [Measure.map_congr hae, Measure.map_id]
  have hfκ : f κ = κ := hf_eq_id κ (le_max_right B |κ|)
  have hfPc : (contamMeasure P ε κ).map f = contamMeasure P ε κ := by
    have hae : f =ᵐ[contamMeasure P ε κ] id := by
      change ∀ᵐ x ∂(ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Measure.dirac κ),
        f x = id x
      rw [ae_iff, add_apply, smul_apply, smul_apply]
      have hP0 : P {a | ¬ f a = id a} = 0 := by
        rw [← ae_iff]
        exact hB.mono fun x hx ↦ hf_eq_id x (hx.trans (le_max_left B |κ|))
      have hd0 : Measure.dirac κ {a | ¬ f a = id a} = 0 := by
        change Measure.dirac κ {x | f x = id x}ᶜ = 0
        rw [Measure.dirac_apply' _ (measurableSet_eq_fun hf_meas measurable_id).compl,
          Set.indicator_of_notMem (by simp [hfκ])]
      rw [hP0, hd0, smul_zero, smul_zero, add_zero]
    rw [Measure.map_congr hae, Measure.map_id]
  have hineq := contamMeasure_ineq_of_isConcaveInProb (isRiskSpace_boundedMeasurableRiskSpace ℝ)
    (isConcaveInProb_spectralRiskMeasure hσ) P hε κ
    (isRiskMeasureOn_spectralRiskMeasure (Measure.dirac κ)
      (fun _ ht ↦ hσ.nonneg_of_mem_Ioo ht) hσ.setIntegral_eq_one)
    (fun f' hf' c hc ↦ isPosHomOn_spectralRiskMeasure (Measure.dirac κ) σ f' hf'.1 c hc) hf
  rwa [hfP, hfPc, hfκ] at hineq

/-- Coherent spectral risk measures are not statistically robust (lines 640–641): for any
`ε ∈ (0, 1)` and `M : ℝ`, choosing `κ` sufficiently large makes
`spectralRiskMeasure σ (contamMeasure P ε κ) - spectralRiskMeasure σ P > M`. -/
theorem not_robust_spectralRiskMeasure {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ)
    (P : Measure ℝ) [IsProbabilityMeasure P] (hP : ∃ B : ℝ, ∀ᵐ x ∂P, |x| ≤ B)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (M : ℝ) :
    ∃ κ : ℝ,
      M < spectralRiskMeasure σ (contamMeasure P ε κ) - spectralRiskMeasure σ P := by
  let κ : ℝ := (M + 1 + ε * |spectralRiskMeasure σ P|) / ε
  refine ⟨κ, ?_⟩
  have hineq := spectralRiskMeasure_contamMeasure_ineq hσ P hP ⟨hε.1.le, hε.2.le⟩ κ
  have hineq' : spectralRiskMeasure σ P - ε * spectralRiskMeasure σ P + ε * κ ≤
      spectralRiskMeasure σ (contamMeasure P ε κ) := by
    calc spectralRiskMeasure σ P - ε * spectralRiskMeasure σ P + ε * κ
        = (1 - ε) * spectralRiskMeasure σ P + ε * κ := by ring
      _ ≤ spectralRiskMeasure σ (contamMeasure P ε κ) := hineq
  have hκ_eq : ε * κ = M + 1 + ε * |spectralRiskMeasure σ P| := by
    dsimp only [κ]
    field_simp [hε.1.ne']
  have hle_abs : spectralRiskMeasure σ P ≤ |spectralRiskMeasure σ P| := le_abs_self _
  have hmul : ε * spectralRiskMeasure σ P ≤ ε * |spectralRiskMeasure σ P| := by
    nlinarith [hε.1]
  linarith

/-! ### Sierpiński's theorem and non-robustness on nonatomic spaces (line 651) -/

private lemma exists_subset_two_mul_le_of_isNonatomic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (hP : IsNonatomicMeasure P)
    {E : Set Ω} (hE : MeasurableSet E) (hpos : 0 < P E) :
    ∃ F, MeasurableSet F ∧ F ⊆ E ∧ 0 < P F ∧ 2 * P F ≤ P E := by
  obtain ⟨E₁, hE₁, hsub₁, hpos₁, hlt₁⟩ := hP E hE hpos
  let E₂ := E \ E₁
  have hE₂ : MeasurableSet E₂ := hE.diff hE₁
  have hdiff : P E₂ = P E - P E₁ :=
    measure_sdiff hsub₁ hE₁.nullMeasurableSet (measure_ne_top P E₁)
  have hsum : P E₁ + P E₂ = P E := by rw [hdiff, add_tsub_cancel_of_le hlt₁.le]
  have hpos₂ : 0 < P E₂ := by rw [hdiff]; exact tsub_pos_of_lt hlt₁
  rcases le_total (P E₁) (P E₂) with h12 | h21
  · exact ⟨E₁, hE₁, hsub₁, hpos₁,
      by rw [two_mul]; exact (add_le_add_right h12 _).trans_eq hsum⟩
  · exact ⟨E₂, hE₂, Set.sdiff_subset, hpos₂,
      by rw [two_mul]; exact (add_le_add_left h21 _).trans_eq hsum⟩

private lemma exists_subset_pow_le_of_isNonatomic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (hP : IsNonatomicMeasure P)
    {E : Set Ω} (hE : MeasurableSet E) (hpos : 0 < P E) :
    ∀ n : ℕ, ∃ F, MeasurableSet F ∧ F ⊆ E ∧ 0 < P F ∧
      (P F).toReal ≤ (P E).toReal / (2 : ℝ) ^ n := by
  intro n
  induction n with
  | zero => exact ⟨E, hE, Subset.rfl, hpos, by simp⟩
  | succ k ih =>
    obtain ⟨Fk, hFk, hsub_k, hpos_k, hle_k⟩ := ih
    obtain ⟨F', hF', hsub', hpos', h2le⟩ :=
      exists_subset_two_mul_le_of_isNonatomic P hP hFk hpos_k
    refine ⟨F', hF', hsub'.trans hsub_k, hpos', ?_⟩
    have htoReal : 2 * (P F').toReal ≤ (P Fk).toReal := by
      have h2 := ENNReal.toReal_mono (measure_ne_top P Fk) h2le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2
    rw [pow_succ, ← div_div]
    linarith

private lemma exists_subset_toReal_lt_of_isNonatomic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (hP : IsNonatomicMeasure P)
    {E : Set Ω} (hE : MeasurableSet E) (hpos : 0 < P E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F, MeasurableSet F ∧ F ⊆ E ∧ 0 < P F ∧ (P F).toReal < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((P E).toReal / δ)
  obtain ⟨F, hF, hsub, hposF, hle⟩ := exists_subset_pow_le_of_isNonatomic P hP hE hpos n
  refine ⟨F, hF, hsub, hposF, hle.trans_lt ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    (div_nonneg ENNReal.toReal_nonneg hδ.le).trans_lt hn
  have hn_pow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h1 : (P E).toReal / (2 : ℝ) ^ n ≤ (P E).toReal / (n : ℝ) :=
    div_le_div_of_nonneg_left ENNReal.toReal_nonneg hn_pos hn_pow.le
  have h2 : (P E).toReal / (n : ℝ) < δ :=
    (div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ hδ).mp hn])
  exact h1.trans_lt h2

/-- **Sierpiński's theorem**: for any finite nonatomic measure `P`, measurable set `A`, and
`r ∈ [0, (P A).toReal]`, there exists a measurable subset `B ⊆ A` with `P B = ENNReal.ofReal r`.
-/
theorem exists_subset_measure_eq_of_isNonatomic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (hP : IsNonatomicMeasure P)
    {A : Set Ω} (hA : MeasurableSet A) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (P A).toReal) :
    ∃ B, MeasurableSet B ∧ B ⊆ A ∧ P B = ENNReal.ofReal r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · exact ⟨∅, MeasurableSet.empty, Set.empty_subset A, by simp⟩
  rcases eq_or_lt_of_le hr.2 with rfl | hrA
  · exact ⟨A, hA, Subset.rfl, (ENNReal.ofReal_toReal (measure_ne_top P A)).symm⟩
  classical
  let SubA := { B : Set Ω // MeasurableSet B ∧ B ⊆ A ∧ (P B).toReal ≤ r }
  let S : SubA → Set (Set Ω) := fun B ↦
    { C : Set Ω | MeasurableSet C ∧ C ⊆ A \ B.1 ∧ (P C).toReal ≤ r - (P B.1).toReal }
  let m : SubA → ℝ := fun B ↦ sSup ((fun C ↦ (P C).toReal) '' S B)
  have hS_ne : ∀ B : SubA, ((fun C ↦ (P C).toReal) '' S B).Nonempty := fun B ↦
    ⟨0, ∅, ⟨MeasurableSet.empty, Set.empty_subset _, by simp [B.2.2]⟩, by simp⟩
  have hS_bdd : ∀ B : SubA, BddAbove ((fun C ↦ (P C).toReal) '' S B) := fun B ↦
    ⟨r - (P B.1).toReal, by rintro _ ⟨C, hC, rfl⟩; exact hC.2.2⟩
  have hm_nonneg : ∀ B : SubA, 0 ≤ m B := fun B ↦
    le_csSup (hS_bdd B)
      ⟨∅, ⟨MeasurableSet.empty, Set.empty_subset _, by simp [B.2.2]⟩, by simp⟩
  let pickC : (B : SubA) → { C : Set Ω // C ∈ S B ∧ m B / 2 ≤ (P C).toReal } := fun B ↦
    if hm : 0 < m B then
      let hex : ∃ C ∈ S B, m B / 2 < (P C).toReal := by
        obtain ⟨x, ⟨C, hC, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (hS_ne B) (half_lt_self hm)
        exact ⟨C, hC, hx⟩
      ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.le⟩
    else
      ⟨∅, ⟨MeasurableSet.empty, Set.empty_subset _, by simp [B.2.2]⟩,
        by simp [le_antisymm (not_lt.mp hm) (hm_nonneg B)]⟩
  let step : SubA → SubA := fun B ↦
    ⟨B.1 ∪ (pickC B).1, B.2.1.union (pickC B).2.1.1,
      Set.union_subset B.2.2.1 ((pickC B).2.1.2.1.trans Set.sdiff_subset), by
      have hdisj : Disjoint B.1 (pickC B).1 :=
        Set.disjoint_left.mpr fun _ hxB hxC ↦ ((pickC B).2.1.2.1 hxC).2 hxB
      rw [measure_union hdisj (pickC B).2.1.1,
        ENNReal.toReal_add (measure_ne_top P B.1) (measure_ne_top P _)]
      linarith [(pickC B).2.1.2.2]⟩
  let seq : ℕ → SubA :=
    Nat.rec ⟨∅, MeasurableSet.empty, Set.empty_subset A, by simp [hr0.le]⟩
      (fun _ B ↦ step B)
  have hseq_mono : Monotone (fun n ↦ (seq n).1) := monotone_nat_of_le_succ fun n ↦
    Set.subset_union_left
  let B_inf : Set Ω := ⋃ n : ℕ, (seq n).1
  have hB_meas : MeasurableSet B_inf := MeasurableSet.iUnion fun n ↦ (seq n).2.1
  have hB_sub : B_inf ⊆ A := Set.iUnion_subset fun n ↦ (seq n).2.2.1
  have htend_meas : Tendsto (fun n ↦ P (seq n).1) atTop (𝓝 (P B_inf)) :=
    tendsto_measure_iUnion_atTop hseq_mono
  have htend_real : Tendsto (fun n ↦ (P (seq n).1).toReal) atTop (𝓝 (P B_inf).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P B_inf)).tendsto.comp htend_meas
  have hB_le : (P B_inf).toReal ≤ r :=
    le_of_tendsto htend_real (Eventually.of_forall fun n ↦ (seq n).2.2.2)
  have htend_diff : Tendsto (fun n ↦ (P (pickC (seq n)).1).toReal) atTop (𝓝 0) := by
    have hdiff_eq : (fun n ↦ (P (pickC (seq n)).1).toReal) =
        fun n ↦ (P (seq (n + 1)).1).toReal - (P (seq n).1).toReal := by
      ext n
      have hdisj : Disjoint (seq n).1 (pickC (seq n)).1 :=
        Set.disjoint_left.mpr fun _ hxB hxC ↦ ((pickC (seq n)).2.1.2.1 hxC).2 hxB
      change (P (pickC (seq n)).1).toReal =
        (P ((seq n).1 ∪ (pickC (seq n)).1)).toReal - (P (seq n).1).toReal
      rw [measure_union hdisj (pickC (seq n)).2.1.1,
        ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
      ring
    rw [hdiff_eq]
    have hsub := (htend_real.comp (tendsto_add_atTop_nat 1)).sub htend_real
    simpa only [Function.comp_def, sub_self] using hsub
  have htend_m : Tendsto (fun n ↦ m (seq n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htend_diff.const_mul 2) (fun n ↦ hm_nonneg (seq n)) fun n ↦ ?_
    linarith [(pickC (seq n)).2.2]
  have hB_eq : (P B_inf).toReal = r := by
    by_contra hne
    have hlt : (P B_inf).toReal < r := lt_of_le_of_ne hB_le hne
    have hdiff_pos : 0 < P (A \ B_inf) := by
      rw [measure_sdiff hB_sub hB_meas.nullMeasurableSet (measure_ne_top P B_inf)]
      refine tsub_pos_of_lt ?_
      exact (ENNReal.toReal_lt_toReal (measure_ne_top P B_inf) (measure_ne_top P A)).mp
        (hlt.trans hrA)
    obtain ⟨F, hF, hFsub, hFpos, hFlt⟩ := exists_subset_toReal_lt_of_isNonatomic P hP
      (hA.diff hB_meas) hdiff_pos (sub_pos.mpr hlt)
    have hF_mem : ∀ n : ℕ, F ∈ S (seq n) := fun n ↦ by
      refine ⟨hF, fun ω hω ↦ ?_, ?_⟩
      · have hωAB := hFsub hω
        exact ⟨hωAB.1, fun hωn ↦ hωAB.2 (Set.mem_iUnion.mpr ⟨n, hωn⟩)⟩
      · have hle_inf : (P (seq n).1).toReal ≤ (P B_inf).toReal :=
          ENNReal.toReal_mono (measure_ne_top P B_inf)
            (measure_mono (Set.subset_iUnion (fun k ↦ (seq k).1) n))
        linarith
    have hF_le_m : ∀ n : ℕ, (P F).toReal ≤ m (seq n) := fun n ↦
      le_csSup (hS_bdd (seq n)) ⟨F, hF_mem n, rfl⟩
    have hF_le_0 : (P F).toReal ≤ 0 :=
      ge_of_tendsto htend_m (Eventually.of_forall hF_le_m)
    have hF_toReal_pos : 0 < (P F).toReal :=
      ENNReal.toReal_pos hFpos.ne' (measure_ne_top P F)
    linarith
  exact ⟨B_inf, hB_meas, hB_sub,
    by rw [← hB_eq, ENNReal.ofReal_toReal (measure_ne_top P B_inf)]⟩

private lemma exists_partition_aux {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (hP : IsNonatomicMeasure P) (N : ℕ) (hN : 1 ≤ N) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (E : Set Ω), MeasurableSet E →
      P E = ENNReal.ofReal ((k : ℝ) / (N : ℝ)) →
      ∃ A : Fin k → Set Ω, (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
        (∀ i, MeasurableSet (A i)) ∧
        (⋃ i, A i) = E ∧ ∀ i, P (A i) = ENNReal.ofReal (1 / (N : ℝ)) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro _ E hE hPE
    rcases m with _ | m'
    · refine ⟨fun _ ↦ E, fun i j hij ↦ absurd (Fin.ext (by omega)) hij,
        fun _ ↦ hE, ?_, ?_⟩
      · ext x; simp
      · intro i; simpa using hPE
    · have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have h1N_mem : (1 / (N : ℝ)) ∈ Set.Icc (0 : ℝ) (P E).toReal := by
        rw [hPE, ENNReal.toReal_ofReal (by positivity)]
        refine ⟨by positivity, ?_⟩
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ m' + 2)) hNpos.le
      obtain ⟨B, hB, hBsub, hPB⟩ := exists_subset_measure_eq_of_isNonatomic P hP hE h1N_mem
      have hPE' : P (E \ B) = ENNReal.ofReal (((m' + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        rw [measure_sdiff hBsub hB.nullMeasurableSet (measure_ne_top P B), hPE, hPB,
          ← ENNReal.ofReal_sub _ (by positivity)]
        congr 1
        push_cast
        ring
      obtain ⟨A', hA'_disj, hA'_meas, hA'_uni, hA'_eq⟩ :=
        ih (by omega) (E \ B) (hE.diff hB) hPE'
      refine ⟨Fin.cons B A', ?_, ?_, ?_, ?_⟩
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j' =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            exact Set.disjoint_left.mpr fun ω hωB hωj ↦ by
              have hωE : ω ∈ E \ B := hA'_uni ▸ Set.mem_iUnion.mpr ⟨j', hωj⟩
              exact hωE.2 hωB
        | succ i' =>
          induction j using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            exact Set.disjoint_left.mpr fun ω hωi hωB ↦ by
              have hωE : ω ∈ E \ B := hA'_uni ▸ Set.mem_iUnion.mpr ⟨i', hωi⟩
              exact hωE.2 hωB
          | succ j' =>
            simp only [Fin.cons_succ]
            exact hA'_disj (fun h ↦ hij (congrArg Fin.succ h))
      · intro i
        induction i using Fin.cases with
        | zero => simpa using hB
        | succ i' => simpa using hA'_meas i'
      · ext ω
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          induction i using Fin.cases with
          | zero => exact hBsub hi
          | succ i' =>
            have hωE : ω ∈ E \ B := hA'_uni ▸ Set.mem_iUnion.mpr ⟨i', hi⟩
            exact hωE.1
        · intro hωE
          by_cases hωB : ω ∈ B
          · exact ⟨0, hωB⟩
          · have hω' : ω ∈ ⋃ i, A' i := hA'_uni ▸ ⟨hωE, hωB⟩
            obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp hω'
            exact ⟨i'.succ, hi'⟩
      · intro i
        induction i using Fin.cases with
        | zero => simpa using hPB
        | succ i' => simpa using hA'_eq i'

/-- For any `N ≥ 1` and nonatomic probability measure `P`, there exists a measurable partition
`A : Fin N → Set Ω` of `Set.univ` into `N` pairwise disjoint sets each of measure `1 / N`. -/
theorem exists_partition_measure_eq_of_isNonatomic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hP : IsNonatomicMeasure P)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ A : Fin N → Set Ω, (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
      (∀ i, MeasurableSet (A i)) ∧
      (⋃ i, A i) = Set.univ ∧ ∀ i, P (A i) = ENNReal.ofReal (1 / (N : ℝ)) :=
  exists_partition_aux P hP N hN N hN Set.univ MeasurableSet.univ (by
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    simp [div_self hN0])

/-- **Non-robustness of law-invariant coherent risk measures on a nonatomic space** (line 651):
for any nonatomic probability measure `P` and any law-invariant coherent risk measure `R` on
`boundedMeasurableRiskSpace Ω`, for every `ε ∈ (0, 1)` and `M : ℝ`, there exist a measurable
set `A₀` with `0 < (P A₀).toReal ≤ ε` and `κ : ℝ` such that `X := κ • A₀.indicator 1`
satisfies `P.map X = contamMeasure (Measure.dirac 0) (P A₀).toReal κ`, `R 0 = 0`, and
`M < R X`. -/
theorem nonRobust_of_coherent_isNonatomic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hP : IsNonatomicMeasure P)
    {R : (Ω → ℝ) → ℝ}
    (h_law : IsLawInvariantOn P (boundedMeasurableRiskSpace Ω) R)
    (h_coh : IsCoherentRiskOn P (boundedMeasurableRiskSpace Ω) R)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (M : ℝ) :
    ∃ (A₀ : Set Ω) (κ : ℝ),
      MeasurableSet A₀ ∧ 0 < (P A₀).toReal ∧ (P A₀).toReal ≤ ε ∧
      let X : Ω → ℝ := κ • A₀.indicator (fun _ ↦ (1 : ℝ))
      X ∈ boundedMeasurableRiskSpace Ω ∧
        P.map X = contamMeasure (Measure.dirac 0) (P A₀).toReal κ ∧
        R 0 = 0 ∧ M < R X := by
  let N : ℕ := Nat.ceil ε⁻¹
  have hN2 : 2 ≤ N := by
    have h1 : (1 : ℝ) < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
    have h1N : (1 : ℝ) < (N : ℝ) := h1.trans_le (Nat.le_ceil ε⁻¹)
    exact_mod_cast h1N
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨A, hA_disj, hA_meas, hA_uni, hA_eq⟩ :=
    exists_partition_measure_eq_of_isNonatomic P hP N hN1
  let i₀ : Fin N := ⟨0, by omega⟩
  let A₀ : Set Ω := A i₀
  let κ : ℝ := (N : ℝ) * (max M 0 + 1)
  have hκ_pos : 0 < κ := mul_pos hNpos (by positivity)
  have hPA₀ : (P A₀).toReal = 1 / (N : ℝ) := by
    rw [hA_eq i₀, ENNReal.toReal_ofReal (by positivity)]
  have hPA₀_pos : 0 < (P A₀).toReal := by rw [hPA₀]; positivity
  have hPA₀_le : (P A₀).toReal ≤ ε := by
    rw [hPA₀, one_div]
    exact (inv_le_comm₀ hNpos hε.1).mpr (Nat.le_ceil ε⁻¹)
  let X_i : Fin N → Ω → ℝ := fun i ↦ κ • (A i).indicator (fun _ ↦ (1 : ℝ))
  have hX_mem : ∀ i : Fin N, X_i i ∈ boundedMeasurableRiskSpace Ω := fun i ↦ by
    refine ⟨(measurable_const.indicator (hA_meas i)).const_mul κ, κ, fun ω ↦ ?_⟩
    simp only [X_i, Pi.smul_apply, smul_eq_mul]
    by_cases hω : ω ∈ A i <;> simp [hω, abs_of_pos hκ_pos, hκ_pos.le]
  have hX_dist : ∀ i : Fin N, DistEquiv P (X_i i) (X_i i₀) := fun i z ↦ by
    have hset : ∀ j : Fin N, {ω : Ω | X_i j ω ≤ z} =
        if 0 ≤ z then if κ ≤ z then Set.univ else (A j)ᶜ
        else if κ ≤ z then A j else ∅ := by
      intro j
      ext ω
      simp only [Set.mem_ofPred_eq, X_i, Pi.smul_apply, smul_eq_mul]
      by_cases hmem : ω ∈ A j
      · rw [Set.indicator_of_mem hmem, mul_one]
        by_cases h0 : 0 ≤ z <;> by_cases hκ : κ ≤ z <;> simp [h0, hκ, hmem]
      · rw [Set.indicator_of_notMem hmem, mul_zero]
        by_cases h0 : 0 ≤ z <;> by_cases hκ : κ ≤ z <;> simp [h0, hκ, hmem]
    rw [hset i, hset i₀]
    split_ifs
    · rfl
    · rw [measure_compl (hA_meas i) (measure_ne_top P _),
        measure_compl (hA_meas i₀) (measure_ne_top P _), hA_eq i, hA_eq i₀]
    · rw [hA_eq i, hA_eq i₀]
    · rfl
  have hR_eq : ∀ i : Fin N, R (X_i i) = R (X_i i₀) := fun i ↦
    h_law (X_i i) (hX_mem i) (X_i i₀) (hX_mem i₀) (hX_dist i)
  have hsum_X : (∑ i : Fin N, X_i i) = fun _ : Ω ↦ κ := by
    ext ω
    simp only [Finset.sum_apply, X_i, Pi.smul_apply, smul_eq_mul]
    have hω_uni : ω ∈ ⋃ i, A i := hA_uni.symm ▸ Set.mem_univ ω
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hω_uni
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      have hnot : ω ∉ A k := fun hk ↦ Set.disjoint_left.mp (hA_disj hkj) hk hj
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hR_sum : R (∑ i : Fin N, X_i i) ≤ ∑ i : Fin N, R (X_i i) := by
    have hsub_fin : ∀ s : Finset (Fin N),
        R (∑ i ∈ s, X_i i) ≤ ∑ i ∈ s, R (X_i i) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [h_coh.map_zero]
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        have hs_mem : (∑ i ∈ s, X_i i) ∈ boundedMeasurableRiskSpace Ω :=
          Submodule.sum_mem _ fun i _ ↦ hX_mem i
        exact (h_coh.subadditive (hX_mem a) hs_mem).trans (add_le_add le_rfl ih)
    exact hsub_fin Finset.univ
  have hR_lb : M < R (X_i i₀) := by
    have hconst : R (∑ i : Fin N, X_i i) = κ := by
      rw [hsum_X, h_coh.map_const κ]
    have hsum_eq : ∑ i : Fin N, R (X_i i) = (N : ℝ) * R (X_i i₀) := by
      simp [hR_eq]
    rw [hconst, hsum_eq] at hR_sum
    have hlt_κ : (N : ℝ) * M < κ := by
      dsimp only [κ]
      nlinarith [le_max_left M 0]
    nlinarith
  have hmap_eq : P.map (X_i i₀) = contamMeasure (Measure.dirac 0) (P A₀).toReal κ := by
    classical
    ext s hs
    rw [Measure.map_apply (hX_mem i₀).1 hs, contamMeasure_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    have hpre : X_i i₀ ⁻¹' s =
        if (0 : ℝ) ∈ s then if κ ∈ s then Set.univ else A₀ᶜ
        else if κ ∈ s then A₀ else ∅ := by
      ext ω
      simp only [Set.mem_preimage, X_i, Pi.smul_apply, smul_eq_mul]
      by_cases hmem : ω ∈ A₀
      · have hmem' : ω ∈ A i₀ := hmem
        rw [Set.indicator_of_mem hmem', mul_one]
        by_cases h0 : (0 : ℝ) ∈ s <;> by_cases hκ : κ ∈ s <;>
          simp [A₀, hmem', h0, hκ]
      · have hmem' : ω ∉ A i₀ := hmem
        rw [Set.indicator_of_notMem hmem', mul_zero]
        by_cases h0 : (0 : ℝ) ∈ s <;> by_cases hκ : κ ∈ s <;>
          simp [A₀, hmem', h0, hκ]
    rw [hpre]
    have hPA₀_le_1 : (P A₀).toReal ≤ 1 := by
      rw [hPA₀, div_le_one hNpos]; exact_mod_cast hN1
    have hP_A₀ : P A₀ = ENNReal.ofReal (P A₀).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top P A₀)).symm
    have hP_A₀c : P A₀ᶜ = ENNReal.ofReal (1 - (P A₀).toReal) := by
      rw [measure_compl (hA_meas i₀) (measure_ne_top P A₀), measure_univ]
      refine ENNReal.sub_eq_of_eq_add (measure_ne_top P A₀) ?_
      nth_rw 2 [hP_A₀]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hPA₀_le_1) hPA₀_pos.le,
        sub_add_cancel, ENNReal.ofReal_one]
    split_ifs with h0 hκ hκ
    · simp only [measure_univ, Set.indicator_of_mem h0, Set.indicator_of_mem hκ, Pi.one_apply,
        mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hPA₀_le_1) hPA₀_pos.le, sub_add_cancel,
        ENNReal.ofReal_one]
    · rw [hP_A₀c]
      simp only [Set.indicator_of_mem h0, Set.indicator_of_notMem hκ, Pi.one_apply,
        mul_one, mul_zero, add_zero]
    · nth_rw 1 [hP_A₀]
      simp only [Set.indicator_of_notMem h0, Set.indicator_of_mem hκ, Pi.one_apply,
        mul_zero, mul_one, zero_add]
    · simp only [measure_empty, Set.indicator_of_notMem h0, Set.indicator_of_notMem hκ,
        mul_zero, add_zero]
  exact ⟨A₀, κ, hA_meas i₀, hPA₀_pos, hPA₀_le, hX_mem i₀,
    hmap_eq, h_coh.map_zero, hR_lb⟩

end StatisticalRobustness

end Papers.arxiv_2611_23640
