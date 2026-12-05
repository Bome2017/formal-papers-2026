module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Srijan Chattopadhyay, Sifan Liu, and Snigdha Panigrahi, "On the optimality of antithetic
randomization for cross-validation", arXiv:2608.08089 (2026-08-08),
https://arxiv.org/abs/2608.08089. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2608_08089.Defs
public import Papers.arxiv_2608_08089.HardThresholdRidge

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2608_08089.AsymptoticTools

/-!
# Reducible Variance for Non-Smooth Piecewise-Smooth Cross-Validation

This module proves the small-noise increment bound and the small-`α` asymptotic scaling of the
expected conditional variance (reducible variance) of `K`-fold randomized cross-validation for
piecewise-smooth estimators with Lipschitz threshold discontinuities, under standard Lean axioms.

## Main declarations

- **Small-noise increment bound**:
  `integrable_norm_sq_mul_piecewiseSmoothEstimator_diff_sq`, `small_noise_increment_isBigO`.
- **Piecewise-smooth reducible variance asymptotics**:
  `reducibleVariance_nonsmooth_isBigO_of_rho_eq`, `reducibleVariance_nonsmooth_isTheta_of_rho_gt`.
- **Hard-thresholded ridge specialization and witnesses**:
  `reducibleVariance_hardThresholdRidge_isBigO_of_rho_eq`,
  `reducibleVariance_hardThresholdRidge_isTheta_of_rho_gt`,
  `reducibleVariance_hardThresholdRidge_witness`, `witnessCollinearOmega`,
  `witnessCollinearOmega_def`, `witnessCollinearOmega_apply`,
  `isExchangeableNormalRandomization_witnessCollinear`,
  `reducibleVariance_hardThresholdRidge_isTheta_witness`.

## Source correspondence

- `main.tex` (`arXiv:2608.08089`), Section 5.1 and Appendix A:
  - Lemma A.3 (, lines 1513–1653):
    `integrable_norm_sq_mul_piecewiseSmoothEstimator_diff_sq`, `small_noise_increment_isBigO`;
  - Theorem 5.1 (, lines 537–549 & 1336–1511):
    `reducibleVariance_nonsmooth_isBigO_of_rho_eq`,
    `reducibleVariance_nonsmooth_isTheta_of_rho_gt`,
    `reducibleVariance_hardThresholdRidge_isBigO_of_rho_eq`,
    `reducibleVariance_hardThresholdRidge_isTheta_of_rho_gt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Asymptotics
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2608_08089

/-! ### 1. Small-Noise Increment Bound -/

section SmallNoiseIncrement

private lemma eventually_Ioc_nhdsWithin_Ioi {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ∈ Set.Ioc 0 δ := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun x hx hpos ↦ ⟨hpos, ?_⟩⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hx
  exact hx.le

private lemma integrable_norm_sq_mul_norm_sq_of_memLp_four
    {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {P : Measure Ω} {W : Ω → E} {V : Ω → F} (hW : MemLp W 4 P) (hV : MemLp V 4 P) :
    Integrable (fun x ↦ ‖W x‖ ^ 2 * ‖V x‖ ^ 2) P := by
  have hW4 : Integrable (fun x ↦ ‖W x‖ ^ 4) P := hW.integrable_norm_pow (by norm_num)
  have hV4 : Integrable (fun x ↦ ‖V x‖ ^ 4) P := hV.integrable_norm_pow (by norm_num)
  have haesm : AEStronglyMeasurable (fun x ↦ ‖W x‖ ^ 2 * ‖V x‖ ^ 2) P :=
    (hW.aestronglyMeasurable.norm.pow 2).mul (hV.aestronglyMeasurable.norm.pow 2)
  refine ((hW4.add hV4).div_const 2).mono' haesm (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  nlinarith [sq_nonneg (‖W x‖ ^ 2 - ‖V x‖ ^ 2)]

/-- Integrability of `x ↦ ‖ω x‖² ‖g(Y x + ε • ω x) - g(Y x)‖²` for `0 ≤ ε ≤ √(α₀ / 2)`
at an inflation radius `α₀ > 0` where `f₀` and `a l` belong to `L⁴`. -/
theorem integrable_norm_sq_mul_piecewiseSmoothEstimator_diff_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ α₀ ε : ℝ} (hσ : 0 < σ) (hα₀ : 0 < α₀)
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h)
    (hf₀ : MemLp f₀ 4 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)))
    (ha : ∀ l : Fin m, MemLp (a l) 4 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)))
    {Y ω : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : IndepFun ω Y P)
    (hε0 : 0 ≤ ε) (hε : ε ≤ √(α₀ / 2)) :
    Integrable (fun x ↦ ‖ω x‖ ^ 2 *
      ‖piecewiseSmoothEstimator f₀ a h (Y x + ε • ω x) -
        piecewiseSmoothEstimator f₀ a h (Y x)‖ ^ 2) P := by
  obtain ⟨_, _, hshift⟩ := memLp_four_piecewiseSmoothEstimator_shift_of_alpha0
    hσ hα₀ hc hf₀ ha hY hω hIndep.symm
  have hgε : MemLp (fun x ↦ piecewiseSmoothEstimator f₀ a h (Y x + ε • ω x)) 4 P :=
    (hshift hε0 hε).1
  have hg0 : MemLp (fun x ↦ piecewiseSmoothEstimator f₀ a h (Y x)) 4 P := by
    simpa using (hshift le_rfl (Real.sqrt_nonneg _)).1
  have hω4 : MemLp ω 4 P := hω.hasGaussianLaw.memLp (by norm_num)
  exact integrable_norm_sq_mul_norm_sq_of_memLp_four hω4 (hgε.sub hg0)

section SmoothIncrement

open scoped Matrix.Norms.Frobenius

private lemma weakDiff_increment_sq_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ α₀ : ℝ} (hσ : 0 < σ) (hα₀ : 0 < α₀)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hf : IsWeaklyDiffWithMoments μ σ f Df)
    (hf4 : MemLp f 4 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)))
    (hDf2 : MemLp Df 2 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)))
    {Y ω : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : IndepFun ω Y P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ √(α₀ / 2) →
      Integrable (fun x ↦ ‖ω x‖ ^ 2 * ‖f (Y x + ε • ω x) - f (Y x)‖ ^ 2) P ∧
      ∫ x, ‖ω x‖ ^ 2 * ‖f (Y x + ε • ω x) - f (Y x)‖ ^ 2 ∂P ≤ C * ε ^ 2 := by
  obtain ⟨K₀, hK₀, hbound_f⟩ :=
    uniform_gaussian_shift_bound_npow (F := EuclideanSpace ℝ (Fin n)) (m := 0)
      hσ hα₀ hY hω hIndep.symm
  obtain ⟨KM, hKM, hbound_Df⟩ :=
    uniform_gaussian_shift_bound_matrix (ι₁ := Fin n) (ι₂ := Fin n) (m := 4)
      hσ hα₀ (by norm_num) hY hω hIndep.symm
  let ν := multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)
  let I_Df : ℝ := ∫ u, ‖Df u‖ ^ 2 ∂ν
  have hI_Df_nn : 0 ≤ I_Df := integral_nonneg fun _ ↦ sq_nonneg _
  have hDf2' : MemLp Df (ENNReal.ofReal 2) ν := by simpa using hDf2
  refine ⟨KM * I_Df, mul_nonneg hKM hI_Df_nn, fun {ε} hε0 hε ↦ ?_⟩
  have hf_shift (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ √(α₀ / 2)) :
      MemLp (fun x ↦ f (Y x + r • ω x)) 4 P := by
    obtain ⟨hint, _⟩ := hbound_f (p := 4) (by norm_num) hf4 hr0 hr
    simp only [pow_zero, one_mul] at hint
    have haesm : AEStronglyMeasurable (fun x ↦ f (Y x + r • ω x)) P :=
      (hf.measurable_val.comp_aemeasurable
        (hY.aemeasurable.add (hω.aemeasurable.const_smul r))).aestronglyMeasurable
    exact memLp_four_of_integrable_norm_pow_four haesm hint
  have hfε : MemLp (fun x ↦ f (Y x + ε • ω x)) 4 P := hf_shift ε hε0.le hε
  have hf0 : MemLp (fun x ↦ f (Y x)) 4 P := by
    simpa using hf_shift 0 le_rfl (Real.sqrt_nonneg _)
  have hω4 : MemLp ω 4 P := hω.hasGaussianLaw.memLp (by norm_num)
  have hint_lhs : Integrable (fun x ↦ ‖ω x‖ ^ 2 * ‖f (Y x + ε • ω x) - f (Y x)‖ ^ 2) P :=
    integrable_norm_sq_mul_norm_sq_of_memLp_four hω4 (hfε.sub hf0)
  refine ⟨hint_lhs, ?_⟩
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμI : IsProbabilityMeasure μI := ⟨by simp [μI]⟩
  let Φ : Ω × ℝ → ℝ := fun q ↦ ‖ω q.1‖ ^ 4 * frobeniusSq (Df (Y q.1 + (q.2 * ε) • ω q.1))
  have hΦ_nn (q : Ω × ℝ) : 0 ≤ Φ q :=
    mul_nonneg (pow_nonneg (norm_nonneg _) 4) (frobeniusSq_nonneg _)
  have hae_le : ∀ᵐ x ∂P,
      ENNReal.ofReal (‖ω x‖ ^ 2 * ‖f (Y x + ε • ω x) - f (Y x)‖ ^ 2) ≤
        ENNReal.ofReal (ε ^ 2) * ∫⁻ t, ENNReal.ofReal (Φ (x, t)) ∂μI := by
    filter_upwards [weakDiff_norm_sq_gaussian_shift_ae_le hσ hε0 hf hY hω hIndep.symm,
      intervalIntegrable_frobeniusSq_of_weakDiff hσ hε0 hf hY hω hIndep.symm] with x hx hfrob
    have hmul : ‖ω x‖ ^ 2 * ‖f (Y x + ε • ω x) - f (Y x)‖ ^ 2 ≤
        ε ^ 2 * ∫ t in (0 : ℝ)..1, Φ (x, t) := by
      have step := mul_le_mul_of_nonneg_left hx (sq_nonneg ‖ω x‖)
      have hrew : ‖ω x‖ ^ 2 * (ε ^ 2 * ∫ t in (0 : ℝ)..1,
          frobeniusSq (Df (Y x + t • (ε • ω x))) * ‖ω x‖ ^ 2) =
          ε ^ 2 * ∫ t in (0 : ℝ)..1, Φ (x, t) := by
        rw [← mul_assoc, mul_comm (‖ω x‖ ^ 2) (ε ^ 2), mul_assoc,
          ← intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [Φ]
        rw [smul_smul]
        ring
      exact step.trans_eq hrew
    have hfrob_I : Integrable (fun t : ℝ ↦ Φ (x, t)) μI := by
      have hfrob' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (hfrob.const_mul (‖ω x‖ ^ 4))
      refine hfrob'.congr_fun_ae (.of_forall fun t ↦ ?_)
      dsimp only [Φ]
      rw [smul_smul]
    rw [intervalIntegral.integral_of_le zero_le_one] at hmul
    calc ENNReal.ofReal (‖ω x‖ ^ 2 * ‖f (Y x + ε • ω x) - f (Y x)‖ ^ 2)
        ≤ ENNReal.ofReal (ε ^ 2 * ∫ t, Φ (x, t) ∂μI) := ENNReal.ofReal_le_ofReal hmul
      _ = ENNReal.ofReal (ε ^ 2) * ENNReal.ofReal (∫ t, Φ (x, t) ∂μI) :=
          ENNReal.ofReal_mul (sq_nonneg ε)
      _ = ENNReal.ofReal (ε ^ 2) * ∫⁻ t, ENNReal.ofReal (Φ (x, t)) ∂μI := by
          rw [ofReal_integral_eq_lintegral_ofReal hfrob_I (ae_of_all _ fun t ↦ hΦ_nn (x, t))]
  have hΦ_aemeas : AEMeasurable (fun q : Ω × ℝ ↦ ENNReal.ofReal (Φ q)) (P.prod μI) := by
    have hfrob_meas : Measurable (fun u : EuclideanSpace ℝ (Fin n) ↦ frobeniusSq (Df u)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          hf.measurable_deriv)).pow_const 2
    have hY_fst : AEMeasurable (fun q : Ω × ℝ ↦ Y q.1) (P.prod μI) :=
      hY.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hω_fst : AEMeasurable (fun q : Ω × ℝ ↦ ω q.1) (P.prod μI) :=
      hω.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have ht_snd : AEMeasurable (fun q : Ω × ℝ ↦ q.2 * ε) (P.prod μI) :=
      (measurable_snd.mul_const ε).aemeasurable
    have harg : AEMeasurable (fun q : Ω × ℝ ↦ Y q.1 + (q.2 * ε) • ω q.1) (P.prod μI) :=
      hY_fst.add (ht_snd.smul hω_fst)
    exact ((hω_fst.norm.pow_const 4).mul (hfrob_meas.comp_aemeasurable harg)).ennreal_ofReal
  have hslice_le : ∀ᵐ t ∂μI,
      ∫⁻ x, ENNReal.ofReal (Φ (x, t)) ∂P ≤ ENNReal.ofReal (KM * I_Df) := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    have ht0 : 0 ≤ t * ε := mul_nonneg ht.1.le hε0.le
    have ht1 : t * ε ≤ √(α₀ / 2) :=
      (mul_le_of_le_one_left hε0.le ht.2).trans hε
    obtain ⟨hint_t, hle_t⟩ := hbound_Df (p := 2) (by norm_num) hDf2' ht0 ht1
    have heq_t : (fun x ↦ Φ (x, t)) =
        fun x ↦ ‖ω x‖ ^ (4 : ℝ) * ‖Df (Y x + (t * ε) • ω x)‖ ^ (2 : ℝ) := by
      ext x
      dsimp only [Φ]
      rw [frobeniusSq_eq_norm_sq, Real.rpow_ofNat, Real.rpow_ofNat]
    have hint_Φ : Integrable (fun x ↦ Φ (x, t)) P := heq_t ▸ hint_t
    have hle_Φ : ∫ x, Φ (x, t) ∂P ≤ KM * I_Df := by
      rw [heq_t]
      refine hle_t.trans_eq ?_
      simp only [I_Df, Real.rpow_ofNat]
      rfl
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Φ (ae_of_all _ fun x ↦ hΦ_nn (x, t))]
    exact ENNReal.ofReal_le_ofReal hle_Φ
  have hP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hlint_le :
      ENNReal.ofReal (∫ x, ‖ω x‖ ^ 2 * ‖f (Y x + ε • ω x) - f (Y x)‖ ^ 2 ∂P) ≤
        ENNReal.ofReal ((KM * I_Df) * ε ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
      (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc ∫⁻ x, ENNReal.ofReal (‖ω x‖ ^ 2 * ‖f (Y x + ε • ω x) - f (Y x)‖ ^ 2) ∂P
        ≤ ∫⁻ x, ENNReal.ofReal (ε ^ 2) * ∫⁻ t, ENNReal.ofReal (Φ (x, t)) ∂μI ∂P :=
          lintegral_mono_ae hae_le
      _ = ENNReal.ofReal (ε ^ 2) * ∫⁻ x, ∫⁻ t, ENNReal.ofReal (Φ (x, t)) ∂μI ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (ε ^ 2) * ∫⁻ t, ∫⁻ x, ENNReal.ofReal (Φ (x, t)) ∂P ∂μI := by
          rw [lintegral_lintegral_swap hΦ_aemeas]
      _ ≤ ENNReal.ofReal (ε ^ 2) * ∫⁻ _t, ENNReal.ofReal (KM * I_Df) ∂μI :=
          mul_le_mul_of_nonneg_left (lintegral_mono_ae hslice_le) zero_le
      _ = ENNReal.ofReal ((KM * I_Df) * ε ^ 2) := by
          rw [lintegral_const, measure_univ, mul_one,
            ← ENNReal.ofReal_mul (sq_nonneg ε), mul_comm]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hKM hI_Df_nn) (sq_nonneg ε))).mp
    hlint_le

end SmoothIncrement

private lemma indicator_diff_norm_sq_le_strip {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) {s₁ s₂ b : ℝ} (hs : |s₂ - s₁| ≤ b) :
    ‖(if 0 < s₂ then v else 0) - (if 0 < s₁ then v else 0)‖ ^ 2 ≤
      if |s₁| ≤ b then ‖v‖ ^ 2 else 0 := by
  by_cases h₂ : 0 < s₂ <;> by_cases h₁ : 0 < s₁
  · simp only [h₂, h₁, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    split_ifs <;> positivity
  · have h_abs : |s₁| ≤ b := by
      have hs₁_le : s₁ ≤ 0 := not_lt.mp h₁
      have hle : |s₁| ≤ |s₂ - s₁| := by
        rw [abs_of_nonpos hs₁_le, abs_of_pos (by linarith)]
        linarith
      exact hle.trans hs
    simp [h₂, h₁, h_abs]
  · have h_abs : |s₁| ≤ b := by
      have hs₂_le : s₂ ≤ 0 := not_lt.mp h₂
      have hle : |s₁| ≤ |s₂ - s₁| := by
        rw [abs_of_pos h₁, abs_of_neg (by linarith)]
        linarith
      exact hle.trans hs
    simp [h₂, h₁, h_abs]
  · simp only [h₂, h₁, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    split_ifs <;> positivity

private lemma setIntegral_threshold_strip_le {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ t₀ C r : ℝ} (hσ : 0 < σ) (ht₀ : 0 < t₀)
    {a_l : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da_l : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h_l : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_wd : IsWeaklyDiffWithMoments μ σ a_l Da_l)
    (hh_meas : Measurable h_l)
    {p mCond : ℝ → ℝ} (hp_meas : Measurable p) (hm_meas : Measurable mCond)
    (hp_nn : ∀ s, 0 ≤ p s)
    (hdens : ((multivariateGaussian μ (σ ^ 2 • 1)).map h_l).restrict (Set.Ioo (-t₀) t₀) =
      (volume.restrict (Set.Ioo (-t₀) t₀)).withDensity (fun s ↦ ENNReal.ofReal (p s)))
    (hcond : (fun y ↦ mCond (h_l y)) =ᵐ[multivariateGaussian μ (σ ^ 2 • 1)]
      condExpGiven h_l (fun y ↦ ‖a_l y‖ ^ 2) (multivariateGaussian μ (σ ^ 2 • 1)))
    (hC : ∀ᵐ s ∂(volume.restrict (Set.Icc (-t₀) t₀)), p s * mCond s ≤ C)
    (hr0 : 0 ≤ r) (hr : r ≤ t₀ / 2) :
    ∫ y in {y | |h_l y| ≤ r}, ‖a_l y‖ ^ 2 ∂(multivariateGaussian μ (σ ^ 2 • 1)) ≤
      2 * max C 0 * r := by
  let γ := multivariateGaussian μ (σ ^ 2 • 1)
  have hγ_prob : IsProbabilityMeasure γ := by dsimp [γ]; infer_instance
  let S : Set ℝ := Set.Icc (-r) r
  have hS_sub_Ioo : S ⊆ Set.Ioo (-t₀) t₀ := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hS_sub_Icc : S ⊆ Set.Icc (-t₀) t₀ :=
    hS_sub_Ioo.trans Set.Ioo_subset_Icc_self
  have hpre : {y : EuclideanSpace ℝ (Fin n) | |h_l y| ≤ r} = h_l ⁻¹' S := by
    ext y
    simp [S, abs_le]
  have ha2_lp : MemLp a_l 2 γ :=
    ha_wd.memLp_two_comp hσ ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have ha2_int : Integrable (fun y ↦ ‖a_l y‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm ha2_lp.aestronglyMeasurable).1 ha2_lp
  have hpre_m : MeasurableSet[MeasurableSpace.comap h_l inferInstance] (h_l ⁻¹' S) :=
    ⟨S, measurableSet_Icc, rfl⟩
  have hstep1 :
      ∫ y in h_l ⁻¹' S, ‖a_l y‖ ^ 2 ∂γ = ∫ y in h_l ⁻¹' S, mCond (h_l y) ∂γ := by
    rw [← setIntegral_condExp hh_meas.comap_le ha2_int hpre_m, ← condExpGiven_def]
    exact setIntegral_congr_ae (hh_meas measurableSet_Icc) (hcond.symm.mono fun y hy _ ↦ hy)
  have hstep2 :
      ∫ y in h_l ⁻¹' S, mCond (h_l y) ∂γ = ∫ s in S, mCond s ∂(γ.map h_l) :=
    (setIntegral_map measurableSet_Icc hm_meas.aestronglyMeasurable hh_meas.aemeasurable).symm
  have hrest_eq :
      (γ.map h_l).restrict S =
        (volume.restrict S).withDensity (fun s ↦ ENNReal.ofReal (p s)) := by
    calc (γ.map h_l).restrict S
        = ((γ.map h_l).restrict (Set.Ioo (-t₀) t₀)).restrict S := by
          rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hS_sub_Ioo]
      _ = ((volume.restrict (Set.Ioo (-t₀) t₀)).withDensity
            (fun s ↦ ENNReal.ofReal (p s))).restrict S := by rw [hdens]
      _ = (volume.restrict S).withDensity (fun s ↦ ENNReal.ofReal (p s)) := by
          rw [restrict_withDensity measurableSet_Icc,
            Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hS_sub_Ioo]
  have hstep3 :
      ∫ s in S, mCond s ∂(γ.map h_l) = ∫ s in S, p s * mCond s ∂volume := by
    rw [hrest_eq,
      integral_withDensity_eq_integral_toReal_smul₀ hp_meas.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) mCond]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp [ENNReal.toReal_ofReal (hp_nn s), smul_eq_mul]
  have hpm_nn_ae : ∀ᵐ s ∂(volume.restrict S), 0 ≤ p s * mCond s := by
    have hce_nn : 0 ≤ᵐ[γ] condExpGiven h_l (fun y ↦ ‖a_l y‖ ^ 2) γ := by
      rw [condExpGiven_def]
      exact condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hm_nn_γ : ∀ᵐ y ∂γ, 0 ≤ mCond (h_l y) := by
      filter_upwards [hcond, hce_nn] with y hy1 hy2
      exact hy2.trans_eq hy1.symm
    have hm_nn_map : ∀ᵐ s ∂(γ.map h_l), 0 ≤ mCond s :=
      (ae_map_iff hh_meas.aemeasurable (measurableSet_le measurable_const hm_meas)).2 hm_nn_γ
    have hm_nn_wd :
        ∀ᵐ s ∂((volume.restrict S).withDensity (fun s ↦ ENNReal.ofReal (p s))), 0 ≤ mCond s :=
      hrest_eq ▸ ae_restrict_of_ae hm_nn_map
    rw [ae_withDensity_iff hp_meas.ennreal_ofReal] at hm_nn_wd
    filter_upwards [hm_nn_wd] with s hs
    rcases (hp_nn s).eq_or_lt with hp0 | hp_pos
    · simp [← hp0]
    · exact mul_nonneg hp_pos.le (hs (ENNReal.ofReal_ne_zero_iff.mpr hp_pos))
  have hpm_le_ae : ∀ᵐ s ∂(volume.restrict S), p s * mCond s ≤ max C 0 := by
    have hC_S : ∀ᵐ s ∂(volume.restrict S), p s * mCond s ≤ C :=
      ae_mono (Measure.restrict_mono hS_sub_Icc le_rfl) hC
    filter_upwards [hC_S] with s hs
    exact hs.trans (le_max_left C 0)
  have hS_fin : IsFiniteMeasure (volume.restrict S) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hpm_int : Integrable (fun s ↦ p s * mCond s) (volume.restrict S) := by
    refine (integrable_const (max C 0)).mono' (hp_meas.mul hm_meas).aestronglyMeasurable ?_
    filter_upwards [hpm_nn_ae, hpm_le_ae] with s h1 h2
    rwa [Real.norm_of_nonneg h1]
  rw [hpre, hstep1, hstep2, hstep3]
  calc ∫ s, p s * mCond s ∂(volume.restrict S)
      ≤ ∫ _s, max C 0 ∂(volume.restrict S) :=
        integral_mono_ae hpm_int (integrable_const _) hpm_le_ae
    _ = 2 * max C 0 * r := by
        rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        ring

private lemma threshold_crossing_increment_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y ω : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : IndepFun ω Y P)
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsPiecewiseSmooth μ σ f₀ Df₀ a Da h) (l : Fin m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε →
      Integrable (fun x ↦ ‖ω x‖ ^ 2 *
        ‖(if 0 < h l (Y x + ε • ω x) then a l (Y x) else 0) -
          (if 0 < h l (Y x) then a l (Y x) else 0)‖ ^ 2) P ∧
      ∫ x, ‖ω x‖ ^ 2 *
        ‖(if 0 < h l (Y x + ε • ω x) then a l (Y x) else 0) -
          (if 0 < h l (Y x) then a l (Y x) else 0)‖ ^ 2 ∂P ≤ K * ε := by
  obtain ⟨L, hLip⟩ := hg.threshold_lipschitz l
  obtain ⟨t₀, ht₀, p, mCond, hp_meas, hm_meas, hp_nn, hdens, hcond, C, hC⟩ :=
    hg.local_boundary_density l
  let γY := multivariateGaussian μ (σ ^ 2 • 1)
  let γω := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)
  have hP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have ha_wd := hg.components.a_weakDiff l
  have hh_meas := hg.components.h_measurable l
  have ha_meas := ha_wd.measurable_val
  have ha2_γY_lp : MemLp (a l) 2 γY :=
    ha_wd.memLp_two_comp hσ ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have ha2_γY_int : Integrable (fun y ↦ ‖a l y‖ ^ 2) γY :=
    (memLp_two_iff_integrable_sq_norm ha2_γY_lp.aestronglyMeasurable).1 ha2_γY_lp
  let Ia : ℝ := ∫ y, ‖a l y‖ ^ 2 ∂γY
  have hIa_nn : 0 ≤ Ia := integral_nonneg fun _ ↦ sq_nonneg _
  have hw3_int : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 3) γω :=
    (IsGaussian.memLp_id γω 3 (by simp)).integrable_norm_pow (by norm_num)
  let Iw3 : ℝ := ∫ w, ‖w‖ ^ 3 ∂γω
  have hIw3_nn : 0 ≤ Iw3 := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
  let A₁ : ℝ := 2 * max C 0 * (L : ℝ)
  let A₂ : ℝ := Ia * (2 / t₀) * (L : ℝ)
  have hA₁_nn : 0 ≤ A₁ := by positivity
  have hA₂_nn : 0 ≤ A₂ := by positivity
  refine ⟨(A₁ + A₂) * Iw3, mul_nonneg (add_nonneg hA₁_nn hA₂_nn) hIw3_nn, fun {ε} hε ↦ ?_⟩
  let v : Ω → EuclideanSpace ℝ (Fin n) := fun x ↦
    (if 0 < h l (Y x + ε • ω x) then a l (Y x) else 0) -
      (if 0 < h l (Y x) then a l (Y x) else 0)
  let ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    ‖q.2‖ ^ 2 * (if |h l q.1| ≤ (L : ℝ) * ε * ‖q.2‖ then ‖a l q.1‖ ^ 2 else 0)
  have hψ_meas : Measurable ψ := by
    have hcond_set : MeasurableSet
        {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          |h l q.1| ≤ (L : ℝ) * ε * ‖q.2‖} :=
      measurableSet_le ( continuous_abs.measurable.comp (hh_meas.comp measurable_fst) )
        (measurable_const.mul (measurable_norm.comp measurable_snd))
    exact ((measurable_norm.comp measurable_snd).pow_const 2).mul
      (Measurable.ite hcond_set ((measurable_norm.comp (ha_meas.comp measurable_fst)).pow_const 2)
        measurable_const)
  have hω4 : MemLp ω 4 P := hω.hasGaussianLaw.memLp (by norm_num)
  have haY4 : MemLp (a l ∘ Y) 4 P := ha_wd.memLp_four_comp hσ hY
  have hdom_P : Integrable (fun x ↦ ‖ω x‖ ^ 2 * ‖a l (Y x)‖ ^ 2) P :=
    integrable_norm_sq_mul_norm_sq_of_memLp_four hω4 haY4
  have hv_aemeas : AEMeasurable v P := by
    have h1 : AEMeasurable (fun x ↦ if 0 < h l (Y x + ε • ω x) then a l (Y x) else 0) P := by
      let f1 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) :=
        fun q ↦ if 0 < h l (q.1 + ε • q.2) then a l q.1 else 0
      have hf1 : Measurable f1 :=
        Measurable.ite
          (measurableSet_lt measurable_const
            (hh_meas.comp (measurable_fst.add (measurable_snd.const_smul ε))))
          (ha_meas.comp measurable_fst) measurable_const
      exact hf1.comp_aemeasurable (hY.aemeasurable.prodMk hω.aemeasurable)
    have h2 : AEMeasurable (fun x ↦ if 0 < h l (Y x) then a l (Y x) else 0) P :=
      (Measurable.ite (measurableSet_lt measurable_const hh_meas) ha_meas
        measurable_const).comp_aemeasurable hY.aemeasurable
    exact h1.sub h2
  have hv_le_ψ (x : Ω) : ‖ω x‖ ^ 2 * ‖v x‖ ^ 2 ≤ ψ (Y x, ω x) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hlip_x : |h l (Y x + ε • ω x) - h l (Y x)| ≤ (L : ℝ) * ε * ‖ω x‖ := by
      have hd := hLip.dist_le_mul (Y x + ε • ω x) (Y x)
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hε.le] at hd
      linarith
    exact indicator_diff_norm_sq_le_strip (a l (Y x)) hlip_x
  have hψ_le_dom (x : Ω) : ψ (Y x, ω x) ≤ ‖ω x‖ ^ 2 * ‖a l (Y x)‖ ^ 2 := by
    dsimp only [ψ]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have hint_v : Integrable (fun x ↦ ‖ω x‖ ^ 2 * ‖v x‖ ^ 2) P := by
    have haesm : AEStronglyMeasurable (fun x ↦ ‖ω x‖ ^ 2 * ‖v x‖ ^ 2) P :=
      (hω.aemeasurable.norm.pow_const 2).aestronglyMeasurable.mul
        (hv_aemeas.norm.pow_const 2).aestronglyMeasurable
    refine hdom_P.mono' haesm (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact (hv_le_ψ x).trans (hψ_le_dom x)
  have hint_ψ_P : Integrable (fun x ↦ ψ (Y x, ω x)) P := by
    have haesm : AEStronglyMeasurable (fun x ↦ ψ (Y x, ω x)) P :=
      (hψ_meas.comp_aemeasurable (hY.aemeasurable.prodMk hω.aemeasurable)).aestronglyMeasurable
    refine hdom_P.mono' haesm (.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ ψ (Y x, ω x) := by
      dsimp only [ψ]
      refine mul_nonneg (sq_nonneg _) ?_
      split_ifs <;> positivity
    rw [Real.norm_of_nonneg hnn]
    exact hψ_le_dom x
  refine ⟨hint_v, ?_⟩
  have hmap_prod : P.map (fun x ↦ (Y x, ω x)) = γY.prod γω := by
    have hind := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hω.aemeasurable).mp
      hIndep.symm
    rw [hind, hY.map_eq, hω.map_eq]
  have hint_ψ_prod : Integrable ψ (γY.prod γω) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hψ_meas.aestronglyMeasurable
      (hY.aemeasurable.prodMk hω.aemeasurable)).2 hint_ψ_P
  have hmap_eq : ∫ x, ψ (Y x, ω x) ∂P = ∫ w, (∫ y, ψ (y, w) ∂γY) ∂γω := by
    rw [← integral_map (hY.aemeasurable.prodMk hω.aemeasurable) hψ_meas.aestronglyMeasurable,
      hmap_prod, integral_prod_symm ψ hint_ψ_prod]
  have hinter_w (w : EuclideanSpace ℝ (Fin n)) :
      ∫ y, ψ (y, w) ∂γY ≤ (A₁ + A₂) * ε * ‖w‖ ^ 3 := by
    let r : ℝ := (L : ℝ) * ε * ‖w‖
    have hr0 : 0 ≤ r := by positivity
    have hinner_eq : ∫ y, ψ (y, w) ∂γY =
        ‖w‖ ^ 2 * ∫ y in {y | |h l y| ≤ r}, ‖a l y‖ ^ 2 ∂γY := by
      have hmeas_S : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | |h l y| ≤ r} :=
        measurableSet_le (continuous_abs.measurable.comp hh_meas) measurable_const
      rw [← integral_indicator hmeas_S]
      dsimp only [ψ]
      rw [integral_const_mul]
      rfl
    rw [hinner_eq]
    by_cases hcase : r ≤ t₀ / 2
    · have hstrip := setIntegral_threshold_strip_le hσ ht₀ ha_wd hh_meas hp_meas hm_meas
        hp_nn hdens hcond hC hr0 hcase
      calc ‖w‖ ^ 2 * ∫ y in {y | |h l y| ≤ r}, ‖a l y‖ ^ 2 ∂γY
          ≤ ‖w‖ ^ 2 * (2 * max C 0 * r) :=
            mul_le_mul_of_nonneg_left hstrip (sq_nonneg _)
        _ = A₁ * ε * ‖w‖ ^ 3 := by
            dsimp only [A₁, r]
            ring
        _ ≤ (A₁ + A₂) * ε * ‖w‖ ^ 3 := by
            have hnn : 0 ≤ A₂ * ε * ‖w‖ ^ 3 := by positivity
            linarith
    · push Not at hcase
      have hset_le : ∫ y in {y | |h l y| ≤ r}, ‖a l y‖ ^ 2 ∂γY ≤ Ia :=
        setIntegral_le_integral ha2_γY_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      have hone_le : 1 ≤ (2 / t₀) * r := by
        have hpos : 0 < t₀ := ht₀
        rw [div_mul_eq_mul_div, one_le_div hpos]
        linarith
      calc ‖w‖ ^ 2 * ∫ y in {y | |h l y| ≤ r}, ‖a l y‖ ^ 2 ∂γY
          ≤ ‖w‖ ^ 2 * Ia := mul_le_mul_of_nonneg_left hset_le (sq_nonneg _)
        _ ≤ ‖w‖ ^ 2 * Ia * ((2 / t₀) * r) :=
            le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hIa_nn) hone_le
        _ = A₂ * ε * ‖w‖ ^ 3 := by
            dsimp only [A₂, r]
            ring
        _ ≤ (A₁ + A₂) * ε * ‖w‖ ^ 3 := by
            have hnn : 0 ≤ A₁ * ε * ‖w‖ ^ 3 := by positivity
            linarith
  have hint_slice : Integrable (fun w ↦ ∫ y, ψ (y, w) ∂γY) γω := by
    simpa using hint_ψ_prod.swap.integral_prod_left
  calc ∫ x, ‖ω x‖ ^ 2 * ‖v x‖ ^ 2 ∂P
      ≤ ∫ x, ψ (Y x, ω x) ∂P := integral_mono hint_v hint_ψ_P hv_le_ψ
    _ = ∫ w, (∫ y, ψ (y, w) ∂γY) ∂γω := hmap_eq
    _ ≤ ∫ w, (A₁ + A₂) * ε * ‖w‖ ^ 3 ∂γω :=
        integral_mono hint_slice (hw3_int.const_mul ((A₁ + A₂) * ε)) hinter_w
    _ = ((A₁ + A₂) * Iw3) * ε := by
        rw [integral_const_mul]
        dsimp only [Iw3]
        ring

/-- Small-noise increment bound for piecewise-smooth estimators:
`𝔼[‖ω‖² ‖g(Y + ε ω) - g(Y)‖²] = O(ε)` as `ε → 0⁺`. -/
theorem small_noise_increment_isBigO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y ω : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : IndepFun ω Y P)
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsPiecewiseSmooth μ σ f₀ Df₀ a Da h) :
    (fun ε : ℝ ↦ ∫ x, ‖ω x‖ ^ 2 *
        ‖piecewiseSmoothEstimator f₀ a h (Y x + ε • ω x) -
          piecewiseSmoothEstimator f₀ a h (Y x)‖ ^ 2 ∂P)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ ↦ ε) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨α₀, hα₀, hf4, hDf2, ha_mem⟩ :=
    exists_common_alpha0_memLp_of_isPiecewiseSmoothComponents hσ hg.components
  obtain ⟨Cf, hCf_nn, hCf⟩ :=
    weakDiff_increment_sq_bound hσ hα₀ hg.components.f₀_weakDiff hf4 hDf2 hY hω hIndep
  choose Ca hCa_nn hCa using fun l : Fin m ↦
    weakDiff_increment_sq_bound hσ hα₀ (hg.components.a_weakDiff l)
      (ha_mem l).1 (ha_mem l).2 hY hω hIndep
  choose Ka hKa_nn hKa using fun l : Fin m ↦
    threshold_crossing_increment_bound hσ hY hω hIndep hg l
  let δ : ℝ := √(α₀ / 2)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (half_pos hα₀)
  let C_tot : ℝ :=
    3 * Cf * δ + 3 * (m : ℝ) * (∑ l : Fin m, Ca l) * δ + 3 * (m : ℝ) * ∑ l : Fin m, Ka l
  refine IsBigO.of_bound C_tot ?_
  filter_upwards [eventually_Ioc_nhdsWithin_Ioi hδ] with ε ⟨hε0, hε⟩
  let g := piecewiseSmoothEstimator f₀ a h
  have hint_g : Integrable (fun x ↦ ‖ω x‖ ^ 2 * ‖g (Y x + ε • ω x) - g (Y x)‖ ^ 2) P :=
    integrable_norm_sq_mul_piecewiseSmoothEstimator_diff_sq hσ hα₀ hg.components
      hf4 (fun l ↦ (ha_mem l).1) hY hω hIndep hε0.le hε
  obtain ⟨hint_f, hle_f⟩ := hCf hε0 hε
  have hint_a (l : Fin m) :
      Integrable (fun x ↦ ‖ω x‖ ^ 2 * ‖a l (Y x + ε • ω x) - a l (Y x)‖ ^ 2) P :=
    (hCa l hε0 hε).1
  have hle_a (l : Fin m) :
      ∫ x, ‖ω x‖ ^ 2 * ‖a l (Y x + ε • ω x) - a l (Y x)‖ ^ 2 ∂P ≤ Ca l * ε ^ 2 :=
    (hCa l hε0 hε).2
  have hint_cross (l : Fin m) :
      Integrable (fun x ↦ ‖ω x‖ ^ 2 *
        ‖(if 0 < h l (Y x + ε • ω x) then a l (Y x) else 0) -
          (if 0 < h l (Y x) then a l (Y x) else 0)‖ ^ 2) P :=
    (hKa l hε0).1
  have hle_cross (l : Fin m) :
      ∫ x, ‖ω x‖ ^ 2 *
        ‖(if 0 < h l (Y x + ε • ω x) then a l (Y x) else 0) -
          (if 0 < h l (Y x) then a l (Y x) else 0)‖ ^ 2 ∂P ≤ Ka l * ε :=
    (hKa l hε0).2
  have hpt (x : Ω) :
      ‖ω x‖ ^ 2 * ‖g (Y x + ε • ω x) - g (Y x)‖ ^ 2 ≤
        3 * (‖ω x‖ ^ 2 * ‖f₀ (Y x + ε • ω x) - f₀ (Y x)‖ ^ 2) +
          3 * (m : ℝ) * (∑ l : Fin m,
            ‖ω x‖ ^ 2 * ‖a l (Y x + ε • ω x) - a l (Y x)‖ ^ 2) +
          3 * (m : ℝ) * ∑ l : Fin m,
            ‖ω x‖ ^ 2 * ‖(if 0 < h l (Y x + ε • ω x) then a l (Y x) else 0) -
              (if 0 < h l (Y x) then a l (Y x) else 0)‖ ^ 2 := by
    let u₀ := f₀ (Y x + ε • ω x) - f₀ (Y x)
    let u₁ : Fin m → EuclideanSpace ℝ (Fin n) := fun l ↦
      if 0 < h l (Y x + ε • ω x) then a l (Y x + ε • ω x) - a l (Y x) else 0
    let u₂ : Fin m → EuclideanSpace ℝ (Fin n) := fun l ↦
      (if 0 < h l (Y x + ε • ω x) then a l (Y x) else 0) -
        (if 0 < h l (Y x) then a l (Y x) else 0)
    have hdecomp : g (Y x + ε • ω x) - g (Y x) =
        u₀ + (∑ l : Fin m, u₁ l) + ∑ l : Fin m, u₂ l := by
      simp only [g, piecewiseSmoothEstimator_apply, u₀]
      have hterm (l : Fin m) :
          (if 0 < h l (Y x + ε • ω x) then a l (Y x + ε • ω x) else 0) -
              (if 0 < h l (Y x) then a l (Y x) else 0) = u₁ l + u₂ l := by
        dsimp only [u₁, u₂]
        split_ifs <;> abel
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ hterm l
    have hnorm3 : ‖g (Y x + ε • ω x) - g (Y x)‖ ≤
        ‖u₀‖ + ‖∑ l : Fin m, u₁ l‖ + ‖∑ l : Fin m, u₂ l‖ := by
      rw [hdecomp]
      calc ‖u₀ + (∑ l : Fin m, u₁ l) + ∑ l : Fin m, u₂ l‖
          ≤ ‖u₀ + ∑ l : Fin m, u₁ l‖ + ‖∑ l : Fin m, u₂ l‖ := norm_add_le _ _
        _ ≤ ‖u₀‖ + ‖∑ l : Fin m, u₁ l‖ + ‖∑ l : Fin m, u₂ l‖ := by
            gcongr
            exact norm_add_le _ _
    have hsq3 : ‖g (Y x + ε • ω x) - g (Y x)‖ ^ 2 ≤
        3 * (‖u₀‖ ^ 2 + ‖∑ l : Fin m, u₁ l‖ ^ 2 + ‖∑ l : Fin m, u₂ l‖ ^ 2) := by
      have hle_sq : ‖g (Y x + ε • ω x) - g (Y x)‖ ^ 2 ≤
          (‖u₀‖ + ‖∑ l : Fin m, u₁ l‖ + ‖∑ l : Fin m, u₂ l‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm3 2
      refine hle_sq.trans ?_
      nlinarith [sq_nonneg (‖u₀‖ - ‖∑ l : Fin m, u₁ l‖),
        sq_nonneg (‖∑ l : Fin m, u₁ l‖ - ‖∑ l : Fin m, u₂ l‖),
        sq_nonneg (‖u₀‖ - ‖∑ l : Fin m, u₂ l‖)]
    have hcs₁ : ‖∑ l : Fin m, u₁ l‖ ^ 2 ≤
        (m : ℝ) * ∑ l : Fin m, ‖a l (Y x + ε • ω x) - a l (Y x)‖ ^ 2 := by
      have h1 : ‖∑ l : Fin m, u₁ l‖ ^ 2 ≤ (∑ l : Fin m, ‖u₁ l‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ))
        (fun l ↦ ‖u₁ l‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h2
      refine (h1.trans h2).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_)
        (Nat.cast_nonneg m))
      dsimp only [u₁]
      split_ifs <;> [exact le_rfl; simp]
    have hcs₂ : ‖∑ l : Fin m, u₂ l‖ ^ 2 ≤ (m : ℝ) * ∑ l : Fin m, ‖u₂ l‖ ^ 2 := by
      have h1 : ‖∑ l : Fin m, u₂ l‖ ^ 2 ≤ (∑ l : Fin m, ‖u₂ l‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ))
        (fun l ↦ ‖u₂ l‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h2
      exact h1.trans h2
    have hcomb : ‖g (Y x + ε • ω x) - g (Y x)‖ ^ 2 ≤
        3 * ‖u₀‖ ^ 2 + 3 * (m : ℝ) * (∑ l : Fin m, ‖a l (Y x + ε • ω x) - a l (Y x)‖ ^ 2) +
          3 * (m : ℝ) * ∑ l : Fin m, ‖u₂ l‖ ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg ‖ω x‖)
    refine hmul.trans_eq ?_
    simp only [u₀, u₂, ← Finset.mul_sum]
    ring
  let term₀ : Ω → ℝ := fun x ↦ 3 * (‖ω x‖ ^ 2 * ‖f₀ (Y x + ε • ω x) - f₀ (Y x)‖ ^ 2)
  let term₁ : Ω → ℝ := fun x ↦ 3 * (m : ℝ) *
    ∑ l : Fin m, ‖ω x‖ ^ 2 * ‖a l (Y x + ε • ω x) - a l (Y x)‖ ^ 2
  let term₂ : Ω → ℝ := fun x ↦ 3 * (m : ℝ) * ∑ l : Fin m,
    ‖ω x‖ ^ 2 * ‖(if 0 < h l (Y x + ε • ω x) then a l (Y x) else 0) -
      (if 0 < h l (Y x) then a l (Y x) else 0)‖ ^ 2
  have hint_t₀ : Integrable term₀ P := hint_f.const_mul 3
  have hint_t₁ : Integrable term₁ P :=
    (integrable_finsetSum Finset.univ fun l _ ↦ hint_a l).const_mul (3 * (m : ℝ))
  have hint_t₂ : Integrable term₂ P :=
    (integrable_finsetSum Finset.univ fun l _ ↦ hint_cross l).const_mul (3 * (m : ℝ))
  have hint_rhs : Integrable (fun x ↦ term₀ x + term₁ x + term₂ x) P :=
    (hint_t₀.add hint_t₁).add hint_t₂
  have hint_nonneg : 0 ≤ ∫ x, ‖ω x‖ ^ 2 * ‖g (Y x + ε • ω x) - g (Y x)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hint_nonneg, Real.norm_of_nonneg hε0.le]
  calc ∫ x, ‖ω x‖ ^ 2 * ‖g (Y x + ε • ω x) - g (Y x)‖ ^ 2 ∂P
      ≤ ∫ x, (term₀ x + term₁ x + term₂ x) ∂P :=
        integral_mono hint_g hint_rhs hpt
    _ = 3 * (∫ x, ‖ω x‖ ^ 2 * ‖f₀ (Y x + ε • ω x) - f₀ (Y x)‖ ^ 2 ∂P) +
          3 * (m : ℝ) * (∑ l : Fin m,
            ∫ x, ‖ω x‖ ^ 2 * ‖a l (Y x + ε • ω x) - a l (Y x)‖ ^ 2 ∂P) +
          3 * (m : ℝ) * ∑ l : Fin m,
            ∫ x, ‖ω x‖ ^ 2 * ‖(if 0 < h l (Y x + ε • ω x) then a l (Y x) else 0) -
              (if 0 < h l (Y x) then a l (Y x) else 0)‖ ^ 2 ∂P := by
        rw [integral_add (f := fun x ↦ term₀ x + term₁ x) (g := term₂)
            (hint_t₀.add hint_t₁) hint_t₂,
          integral_add (f := term₀) (g := term₁) hint_t₀ hint_t₁]
        dsimp only [term₀, term₁, term₂]
        rw [integral_const_mul, integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ fun l _ ↦ hint_a l,
          integral_finsetSum Finset.univ fun l _ ↦ hint_cross l]
    _ ≤ 3 * (Cf * ε ^ 2) + 3 * (m : ℝ) * (∑ l : Fin m, Ca l * ε ^ 2) +
          3 * (m : ℝ) * ∑ l : Fin m, Ka l * ε := by
        gcongr
        · exact hle_a _
        · exact hle_cross _
    _ = (3 * Cf * ε + 3 * (m : ℝ) * (∑ l : Fin m, Ca l) * ε +
          3 * (m : ℝ) * ∑ l : Fin m, Ka l) * ε := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring
    _ ≤ C_tot * ε := by
        have hsum_Ca_nn : 0 ≤ ∑ l : Fin m, Ca l := Finset.sum_nonneg fun l _ ↦ hCa_nn l
        dsimp only [C_tot]
        gcongr

end SmallNoiseIncrement

/-! ### 2. Reducible Variance for Piecewise-Smooth Estimators -/

section NonSmoothVariance

private def nonsmoothA {Ω : Type*} {n K : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ) : Ω → ℝ :=
  fun x ↦ ((K : ℝ))⁻¹ * ∑ k : Fin K, ‖Y x - g (Y x + √α • ω k x)‖ ^ 2

private def nonsmoothB {Ω : Type*} {n K : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ) : Ω → ℝ :=
  fun x ↦ (2 / ((K : ℝ) * √α)) * ∑ k : Fin K,
    ⟪ω k x, g (Y x + √α • ω k x) - g (Y x)⟫_ℝ

private def nonsmoothR {Ω : Type*} {n K : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ) : Ω → ℝ :=
  fun x ↦ nonsmoothA Y ω g α x + nonsmoothB Y ω g α x

private def nonsmoothT {Ω : Type*} {n K : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ) : Ω → ℝ :=
  fun x ↦ (2 / √α) * ⟪omegaBar ω x, g (Y x) - Y x⟫_ℝ

private lemma cvEstimator_eq_nonsmoothR_add_nonsmoothT
    {Ω : Type*} {n K : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α) :
    cvEstimator Y ω g α = nonsmoothR Y ω g α + nonsmoothT Y ω g α := by
  ext x
  rw [Pi.add_apply, cvEstimator_eq hα x, nonsmoothR, nonsmoothA, nonsmoothB, nonsmoothT,
    omegaBar_apply, real_inner_smul_left, sum_inner]
  have hsplit (k : Fin K) :
      ⟪ω k x, g (Y x + √α • ω k x) - Y x⟫_ℝ =
        ⟪ω k x, g (Y x + √α • ω k x) - g (Y x)⟫_ℝ + ⟪ω k x, g (Y x) - Y x⟫_ℝ := by
    rw [← inner_add_right]
    congr 1
    abel
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma exists_nonsmoothR_condVar_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K m : ℕ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsPiecewiseSmooth μ σ f₀ Df₀ a Da h) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ CR : ℝ, 0 ≤ CR ∧ ∀ {α : ℝ}, 0 < α → α ≤ δ →
      MemLp (nonsmoothR Y ω (piecewiseSmoothEstimator f₀ a h) α) 2 P ∧
      ∫ x, Var[nonsmoothR Y ω (piecewiseSmoothEstimator f₀ a h) α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P ≤ CR * (√α)⁻¹ := by
  have hP : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  have hσ : 0 < σ := hRand.sigma_pos
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hRand.k_pos
  let g := piecewiseSmoothEstimator f₀ a h
  obtain ⟨α₀, hα₀, hf4, _, ha4⟩ :=
    exists_common_alpha0_of_isPiecewiseSmoothComponents hσ hg.components
  choose Cg hCg_nn hCg using fun k : Fin K ↦
    memLp_four_piecewiseSmoothEstimator_shift_of_alpha0 hσ hα₀ hg.components
      hf4 (fun l ↦ (ha4 l).1) hY (hRand.marginal_gaussian k) (hRand.indep_fold k).symm
  have hbigO_sum :
      (fun ε : ℝ ↦ ∑ k : Fin K,
          ∫ x, ‖ω k x‖ ^ 2 * ‖g (Y x + ε • ω k x) - g (Y x)‖ ^ 2 ∂P)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ ↦ ε) := by
    have hfn :
        (fun ε : ℝ ↦ ∑ k : Fin K,
            ∫ x, ‖ω k x‖ ^ 2 * ‖g (Y x + ε • ω k x) - g (Y x)‖ ^ 2 ∂P) =
          ∑ k ∈ Finset.univ, fun ε : ℝ ↦
            ∫ x, ‖ω k x‖ ^ 2 * ‖g (Y x + ε • ω k x) - g (Y x)‖ ^ 2 ∂P := by
      ext ε
      simp
    rw [hfn]
    exact IsBigO.sum fun k _ ↦
      small_noise_increment_isBigO hσ hY (hRand.marginal_gaussian k) (hRand.indep_fold k) hg
  obtain ⟨CB', hCB'_pos, hCB'_ev⟩ := hbigO_sum.exists_pos
  rw [isBigOWith_iff, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hCB'_ev
  obtain ⟨δ_ε, hδ_ε_pos, hδ_ε⟩ := hCB'_ev
  let δ : ℝ := min 1 (min (α₀ / 2) ((δ_ε / 2) ^ 2))
  have hδ_pos : 0 < δ := by positivity
  have hY4 : MemLp Y 4 P := hY.hasGaussianLaw.memLp (by norm_num)
  have hY4_int : Integrable (fun x ↦ ‖Y x‖ ^ 4) P := hY4.integrable_norm_pow (by norm_num)
  let IY4 : ℝ := ∫ x, ‖Y x‖ ^ 4 ∂P
  have hIY4_nn : 0 ≤ IY4 := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
  let CA : ℝ := ((K : ℝ))⁻¹ * ∑ k : Fin K, 8 * (IY4 + Cg k)
  have hCA_nn : 0 ≤ CA :=
    mul_nonneg (inv_nonneg.mpr hK_pos.le)
      (Finset.sum_nonneg fun k _ ↦ by linarith [hIY4_nn, hCg_nn k])
  let CB : ℝ := (4 / (K : ℝ)) * CB'
  have hCB_nn : 0 ≤ CB := by positivity
  refine ⟨δ, hδ_pos, 2 * CA + 2 * CB, by positivity, fun {α} hα0 hα_δ ↦ ?_⟩
  have hα_le_1 : α ≤ 1 := hα_δ.trans (min_le_left _ _)
  have hα_le_α₀ : α ≤ α₀ / 2 :=
    hα_δ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_le_δε : α ≤ (δ_ε / 2) ^ 2 :=
    hα_δ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsqrt_pos : 0 < √α := Real.sqrt_pos.mpr hα0
  have hsqrt_le_1 : √α ≤ 1 := Real.sqrt_le_one.mpr hα_le_1
  have hsqrt_le_α₀ : √α ≤ √(α₀ / 2) := Real.sqrt_le_sqrt hα_le_α₀
  have hsqrt_lt_δε : √α < δ_ε := by
    have hle : √α ≤ δ_ε / 2 :=
      (Real.sqrt_le_sqrt hα_le_δε).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  -- Step 1: L² membership and O(1) second moment of A_α
  have hqk_lp (k : Fin K) : MemLp (fun x ↦ ‖Y x - g (Y x + √α • ω k x)‖ ^ 2) 2 P := by
    have hu4 : MemLp (fun x ↦ Y x - g (Y x + √α • ω k x)) 4 P :=
      hY4.sub (hCg k hsqrt_pos.le hsqrt_le_α₀).1
    have haesm : AEStronglyMeasurable (fun x ↦ ‖Y x - g (Y x + √α • ω k x)‖ ^ 2) P :=
      hu4.aestronglyMeasurable.norm.pow 2
    rw [memLp_two_iff_integrable_sq haesm]
    refine (hu4.integrable_norm_pow (by norm_num)).congr (.of_forall fun x ↦ ?_)
    ring
  have hA_lp : MemLp (nonsmoothA Y ω g α) 2 P := by
    have hsum : MemLp (fun x ↦ ∑ k : Fin K, ‖Y x - g (Y x + √α • ω k x)‖ ^ 2) 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦ hqk_lp k
    exact hsum.const_mul ((K : ℝ))⁻¹
  have hA_sq_le : ∫ x, nonsmoothA Y ω g α x ^ 2 ∂P ≤ CA := by
    have hqk_sq_le (k : Fin K) :
        ∫ x, (‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2 ∂P ≤ 8 * (IY4 + Cg k) := by
      obtain ⟨hg4_k, hCg_k⟩ := hCg k hsqrt_pos.le hsqrt_le_α₀
      have hg4_int : Integrable (fun x ↦ ‖g (Y x + √α • ω k x)‖ ^ 4) P :=
        hg4_k.integrable_norm_pow (by norm_num)
      have hpt_k (x : Ω) :
          (‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2 ≤
            8 * (‖Y x‖ ^ 4 + ‖g (Y x + √α • ω k x)‖ ^ 4) := by
        have htri : ‖Y x - g (Y x + √α • ω k x)‖ ≤ ‖Y x‖ + ‖g (Y x + √α • ω k x)‖ :=
          norm_sub_le _ _
        have hsq1 : ‖Y x - g (Y x + √α • ω k x)‖ ^ 2 ≤
            2 * (‖Y x‖ ^ 2 + ‖g (Y x + √α • ω k x)‖ ^ 2) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖Y x‖ - ‖g (Y x + √α • ω k x)‖)]
        have hsq2 := pow_le_pow_left₀ (sq_nonneg _) hsq1 2
        nlinarith [sq_nonneg (‖Y x‖ ^ 2 - ‖g (Y x + √α • ω k x)‖ ^ 2)]
      calc ∫ x, (‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2 ∂P
          ≤ ∫ x, 8 * (‖Y x‖ ^ 4 + ‖g (Y x + √α • ω k x)‖ ^ 4) ∂P :=
            integral_mono (hqk_lp k).integrable_sq ((hY4_int.add hg4_int).const_mul 8) hpt_k
        _ = 8 * (IY4 + ∫ x, ‖g (Y x + √α • ω k x)‖ ^ 4 ∂P) := by
            rw [integral_const_mul, integral_add hY4_int hg4_int]
        _ ≤ 8 * (IY4 + Cg k) := by gcongr
    have hpt_A (x : Ω) : nonsmoothA Y ω g α x ^ 2 ≤
        ((K : ℝ))⁻¹ * ∑ k : Fin K, (‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2 := by
      dsimp only [nonsmoothA]
      rw [mul_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin K ↦ (1 : ℝ))
        (fun k ↦ ‖Y x - g (Y x + √α • ω k x)‖ ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      calc (((K : ℝ))⁻¹) ^ 2 * (∑ k : Fin K, ‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2
          ≤ (((K : ℝ))⁻¹) ^ 2 * ((K : ℝ) * ∑ k : Fin K,
              (‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = ((K : ℝ))⁻¹ * ∑ k : Fin K, (‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2 := by
            field_simp [hK_pos.ne']
    calc ∫ x, nonsmoothA Y ω g α x ^ 2 ∂P
        ≤ ∫ x, ((K : ℝ))⁻¹ * ∑ k : Fin K, (‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2 ∂P :=
          integral_mono hA_lp.integrable_sq
            ((integrable_finsetSum Finset.univ fun k _ ↦ (hqk_lp k).integrable_sq).const_mul _)
            hpt_A
      _ = ((K : ℝ))⁻¹ * ∑ k : Fin K, ∫ x, (‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2 ∂P := by
          rw [integral_const_mul,
            integral_finsetSum Finset.univ fun k _ ↦ (hqk_lp k).integrable_sq]
      _ ≤ CA := by
          dsimp only [CA]
          gcongr
          exact hqk_sq_le _
  -- Step 2: L² membership and O((√α)⁻¹) second moment of B_α
  have hint_inc (k : Fin K) :
      Integrable (fun x ↦ ‖ω k x‖ ^ 2 * ‖g (Y x + √α • ω k x) - g (Y x)‖ ^ 2) P :=
    integrable_norm_sq_mul_piecewiseSmoothEstimator_diff_sq hσ hα₀ hg.components
      hf4 (fun l ↦ (ha4 l).1) hY (hRand.marginal_gaussian k) (hRand.indep_fold k)
      hsqrt_pos.le hsqrt_le_α₀
  have hwk_lp (k : Fin K) :
      MemLp (fun x ↦ ⟪ω k x, g (Y x + √α • ω k x) - g (Y x)⟫_ℝ) 2 P := by
    have hg_diff_aemeas : AEMeasurable (fun x ↦ g (Y x + √α • ω k x) - g (Y x)) P :=
      (hg.components.measurable_estimator.comp_aemeasurable
        (hY.aemeasurable.add ((hRand.aemeasurable_omega k).const_smul (√α)))).sub
        (hg.components.measurable_estimator.comp_aemeasurable hY.aemeasurable)
    have haesm : AEStronglyMeasurable
        (fun x ↦ ⟪ω k x, g (Y x + √α • ω k x) - g (Y x)⟫_ℝ) P :=
      (hRand.memLp_omega k).aestronglyMeasurable.inner hg_diff_aemeas.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq haesm]
    refine (hint_inc k).mono' (haesm.pow 2) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs := abs_real_inner_le_norm (ω k x) (g (Y x + √α • ω k x) - g (Y x))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    simpa [sq_abs, mul_pow] using hsq
  have hB_lp : MemLp (nonsmoothB Y ω g α) 2 P := by
    have hsum : MemLp (fun x ↦ ∑ k : Fin K,
        ⟪ω k x, g (Y x + √α • ω k x) - g (Y x)⟫_ℝ) 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦ hwk_lp k
    exact hsum.const_mul (2 / ((K : ℝ) * √α))
  have hB_sq_le : ∫ x, nonsmoothB Y ω g α x ^ 2 ∂P ≤ CB * (√α)⁻¹ := by
    have hpt_B (x : Ω) : nonsmoothB Y ω g α x ^ 2 ≤
        (4 / ((K : ℝ) * α)) * ∑ k : Fin K,
          ‖ω k x‖ ^ 2 * ‖g (Y x + √α • ω k x) - g (Y x)‖ ^ 2 := by
      dsimp only [nonsmoothB]
      rw [mul_pow]
      have hcoef : (2 / ((K : ℝ) * √α)) ^ 2 * (K : ℝ) = 4 / ((K : ℝ) * α) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hα0.le]
        field_simp [hK_pos.ne', hα0.ne']
        ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin K ↦ (1 : ℝ))
        (fun k ↦ ⟪ω k x, g (Y x + √α • ω k x) - g (Y x)⟫_ℝ)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hstep1 :
          (2 / ((K : ℝ) * √α)) ^ 2 *
              (∑ k : Fin K, ⟪ω k x, g (Y x + √α • ω k x) - g (Y x)⟫_ℝ) ^ 2 ≤
            (4 / ((K : ℝ) * α)) * ∑ k : Fin K,
              ⟪ω k x, g (Y x + √α • ω k x) - g (Y x)⟫_ℝ ^ 2 := by
        calc (2 / ((K : ℝ) * √α)) ^ 2 *
              (∑ k : Fin K, ⟪ω k x, g (Y x + √α • ω k x) - g (Y x)⟫_ℝ) ^ 2
            ≤ (2 / ((K : ℝ) * √α)) ^ 2 * ((K : ℝ) * ∑ k : Fin K,
                ⟪ω k x, g (Y x + √α • ω k x) - g (Y x)⟫_ℝ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = (4 / ((K : ℝ) * α)) * ∑ k : Fin K,
                ⟪ω k x, g (Y x + √α • ω k x) - g (Y x)⟫_ℝ ^ 2 := by
              rw [← mul_assoc, hcoef]
      refine hstep1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
        (by positivity))
      have hcs_k := abs_real_inner_le_norm (ω k x) (g (Y x + √α • ω k x) - g (Y x))
      have hsq_k := pow_le_pow_left₀ (abs_nonneg _) hcs_k 2
      simpa [sq_abs, mul_pow] using hsq_k
    have hsum_inc_le :
        ∑ k : Fin K, ∫ x, ‖ω k x‖ ^ 2 * ‖g (Y x + √α • ω k x) - g (Y x)‖ ^ 2 ∂P ≤
          CB' * √α := by
      have hdist : dist (√α) 0 < δ_ε := by
        rwa [Real.dist_eq, sub_zero, abs_of_pos hsqrt_pos]
      have hb := hδ_ε hdist hsqrt_pos
      have hsum_nn :
          0 ≤ ∑ k : Fin K, ∫ x, ‖ω k x‖ ^ 2 * ‖g (Y x + √α • ω k x) - g (Y x)‖ ^ 2 ∂P :=
        Finset.sum_nonneg fun k _ ↦
          integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rwa [Real.norm_of_nonneg hsum_nn, Real.norm_of_nonneg hsqrt_pos.le] at hb
    calc ∫ x, nonsmoothB Y ω g α x ^ 2 ∂P
        ≤ ∫ x, (4 / ((K : ℝ) * α)) * ∑ k : Fin K,
            ‖ω k x‖ ^ 2 * ‖g (Y x + √α • ω k x) - g (Y x)‖ ^ 2 ∂P :=
          integral_mono hB_lp.integrable_sq
            ((integrable_finsetSum Finset.univ fun k _ ↦ hint_inc k).const_mul _) hpt_B
      _ = (4 / ((K : ℝ) * α)) * ∑ k : Fin K,
            ∫ x, ‖ω k x‖ ^ 2 * ‖g (Y x + √α • ω k x) - g (Y x)‖ ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_inc k]
      _ ≤ (4 / ((K : ℝ) * α)) * (CB' * √α) :=
          mul_le_mul_of_nonneg_left hsum_inc_le (by positivity)
      _ = CB * (√α)⁻¹ := by
          dsimp only [CB]
          field_simp [hK_pos.ne', hα0.ne', hsqrt_pos.ne']
          rw [Real.sq_sqrt hα0.le]
  -- Step 3: Combine A_α and B_α into R_α
  have hR_lp : MemLp (nonsmoothR Y ω g α) 2 P := hA_lp.add hB_lp
  refine ⟨hR_lp, ?_⟩
  have hone_le_inv_sqrt : 1 ≤ (√α)⁻¹ := one_le_inv₀ hsqrt_pos |>.mpr hsqrt_le_1
  have hR_sq_le : ∫ x, nonsmoothR Y ω g α x ^ 2 ∂P ≤ (2 * CA + 2 * CB) * (√α)⁻¹ := by
    have hpt_R (x : Ω) : nonsmoothR Y ω g α x ^ 2 ≤
        2 * nonsmoothA Y ω g α x ^ 2 + 2 * nonsmoothB Y ω g α x ^ 2 := by
      dsimp only [nonsmoothR]
      nlinarith [sq_nonneg (nonsmoothA Y ω g α x - nonsmoothB Y ω g α x)]
    calc ∫ x, nonsmoothR Y ω g α x ^ 2 ∂P
        ≤ ∫ x, (2 * nonsmoothA Y ω g α x ^ 2 + 2 * nonsmoothB Y ω g α x ^ 2) ∂P :=
          integral_mono hR_lp.integrable_sq
            ((hA_lp.integrable_sq.const_mul 2).add (hB_lp.integrable_sq.const_mul 2)) hpt_R
      _ = 2 * (∫ x, nonsmoothA Y ω g α x ^ 2 ∂P) + 2 * (∫ x, nonsmoothB Y ω g α x ^ 2 ∂P) := by
          rw [integral_add (hA_lp.integrable_sq.const_mul 2) (hB_lp.integrable_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * CA + 2 * (CB * (√α)⁻¹) := by gcongr
      _ ≤ 2 * (CA * (√α)⁻¹) + 2 * (CB * (√α)⁻¹) := by
          gcongr
          exact le_mul_of_one_le_right hCA_nn hone_le_inv_sqrt
      _ = (2 * CA + 2 * CB) * (√α)⁻¹ := by ring
  exact (integral_condVarGiven_le_integral_sq hY_meas hR_lp).trans hR_sq_le

/-- Antithetic (`ρ = -1 / (K - 1)`) reducible variance rate for piecewise-smooth estimators:
`𝔼[Var[cvEstimator Y ω g α | Y]] = O(α^{-1/2})` as `α → 0⁺`. -/
theorem reducibleVariance_nonsmooth_isBigO_of_rho_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K m : ℕ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsPiecewiseSmooth μ σ f₀ Df₀ a Da h)
    (hρ : ρ = -(1 / ((K : ℝ) - 1))) :
    (fun α : ℝ ↦ ∫ x,
        Var[cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun α : ℝ ↦ α ^ (-(1 / 2 : ℝ))) := by
  let g := piecewiseSmoothEstimator f₀ a h
  obtain ⟨δ, hδ_pos, CR, _, hCR⟩ :=
    exists_nonsmoothR_condVar_bound hRand hY_meas hY hg
  have hsum_zero := sum_omega_ae_eq_zero_of_rho_eq hRand hρ
  refine IsBigO.of_bound CR ?_
  filter_upwards [eventually_Ioc_nhdsWithin_Ioi hδ_pos] with α ⟨hα0, hα_δ⟩
  have hcv_ae : cvEstimator Y ω g α =ᵐ[P] nonsmoothR Y ω g α := by
    rw [cvEstimator_eq_nonsmoothR_add_nonsmoothT Y ω g hα0]
    filter_upwards [hsum_zero] with x hx
    simp [nonsmoothT, omegaBar_apply, hx]
  have hvar_eq :
      ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P =
        ∫ x, Var[nonsmoothR Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P :=
    integral_congr_ae (condVar_congr_ae hcv_ae)
  have hvar_nn :
      0 ≤ ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P :=
    integral_nonneg_of_ae (condVar_nonneg (MeasurableSpace.comap Y inferInstance) _ P)
  have hrpow_pos : 0 < α ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hα0 _
  have hrpow_eq : (√α)⁻¹ = α ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hα0.le]
  rw [Real.norm_of_nonneg hvar_nn, Real.norm_of_nonneg hrpow_pos.le, hvar_eq, ← hrpow_eq]
  exact (hCR hα0 hα_δ).2

/-- Non-antithetic (`ρ > -1 / (K - 1)`) reducible variance rate for piecewise-smooth estimators:
when `𝔼[‖g(Y) - Y‖²] > 0`, `𝔼[Var[cvEstimator Y ω g α | Y]] = Θ(α⁻¹)` as `α → 0⁺`. -/
theorem reducibleVariance_nonsmooth_isTheta_of_rho_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K m : ℕ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsPiecewiseSmooth μ σ f₀ Df₀ a Da h)
    (hρ : -(1 / ((K : ℝ) - 1)) < ρ)
    (h_nondegen : 0 < ∫ x, ‖piecewiseSmoothEstimator f₀ a h (Y x) - Y x‖ ^ 2 ∂P) :
    (fun α : ℝ ↦ ∫ x,
        Var[cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P)
      =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun α : ℝ ↦ α⁻¹) := by
  have hP : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  let g := piecewiseSmoothEstimator f₀ a h
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ g y - y
  have hF_meas : Measurable F := hg.components.measurable_estimator.sub measurable_id
  have hgY_lp : MemLp (g ∘ Y) 2 P :=
    (memLp_four_piecewiseSmoothEstimator hRand.sigma_pos hg.components hY).mono_exponent
      (by norm_num)
  have hFY_lp : MemLp (F ∘ Y) 2 P := hgY_lp.sub hY.hasGaussianLaw.memLp_two
  obtain ⟨δ_R, hδ_R_pos, CR, hCR_nn, hCR⟩ :=
    exists_nonsmoothR_condVar_bound hRand hY_meas hY hg
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hRand.k_pos
  have hK1_pos : 0 < (K : ℝ) - 1 := hRand.k_sub_one_pos
  have hfac_pos : 0 < 1 + ((K : ℝ) - 1) * ρ := by
    have hmul := mul_lt_mul_of_pos_right hρ hK1_pos
    have hneg1 : -(1 / ((K : ℝ) - 1)) * ((K : ℝ) - 1) = -1 := by
      field_simp [hK1_pos.ne']
    linarith
  let cρ : ℝ :=
    (4 * σ ^ 2 / (K : ℝ)) * (1 + ((K : ℝ) - 1) * ρ) * ∫ x, ‖g (Y x) - Y x‖ ^ 2 ∂P
  have hcρ_pos : 0 < cρ := by
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hRand.sigma_pos
    positivity
  let δ₀ : ℝ := min 1 (min δ_R ((cρ / (16 * (CR + 1))) ^ 2))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hbounds : ∀ {α : ℝ}, α ∈ Set.Ioc 0 δ₀ →
      (cρ / 2) * α⁻¹ ≤
          ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P ∧
        ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P ≤
          (2 * CR + 2 * cρ) * α⁻¹ := by
    rintro α ⟨hα0, hα_δ₀⟩
    have hα_le_1 : α ≤ 1 := hα_δ₀.trans (min_le_left _ _)
    have hα_le_δR : α ≤ δ_R :=
      hα_δ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hα_le_c : α ≤ (cρ / (16 * (CR + 1))) ^ 2 :=
      hα_δ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hR_lp, hVR_le⟩ := hCR hα0 hα_le_δR
    have hT_lp : MemLp (nonsmoothT Y ω g α) 2 P := by
      change MemLp (fun x ↦ (2 / √α) * ⟪omegaBar ω x, F (Y x)⟫_ℝ) 2 P
      exact memLp_inner_omegaBar hRand hY_meas hF_meas hFY_lp
    have hVT_eq :
        ∫ x, Var[nonsmoothT Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P =
          cρ * α⁻¹ := by
      have h1 := integral_condVarGiven_inner_omegaBar (α := α) hRand hY_meas hF_meas hFY_lp hα0
      have hT_def : (fun z ↦ (2 / √α) * ⟪omegaBar ω z, F (Y z)⟫_ℝ) = nonsmoothT Y ω g α := rfl
      rw [hT_def] at h1
      rw [h1]
      dsimp only [cρ, F]
      field_simp [hα0.ne', hK_pos.ne']
    have hcv_eq := cvEstimator_eq_nonsmoothR_add_nonsmoothT Y ω g hα0
    have hsqrt_pos : 0 < √α := Real.sqrt_pos.mpr hα0
    have hsqrt_le_1 : √α ≤ 1 := Real.sqrt_le_one.mpr hα_le_1
    have hinv_sqrt_eq : (√α)⁻¹ = √α * α⁻¹ := by
      field_simp [hα0.ne', hsqrt_pos.ne']
      exact (Real.sq_sqrt hα0.le).symm
    constructor
    · -- Lower bound: cρ / 2 * α⁻¹ ≤ E[Var(CV_α | Y)]
      have hlow := le_integral_condVarGiven_add hY_meas hR_lp hT_lp
      rw [← hcv_eq, hVT_eq] at hlow
      have hVR_nn :
          0 ≤ ∫ x, Var[nonsmoothR Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P :=
        integral_nonneg_of_ae (condVar_nonneg _ _ P)
      have hprod_le :
          (∫ x, Var[nonsmoothR Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P) *
              (cρ * α⁻¹) ≤
            ((cρ / 4) * α⁻¹) ^ 2 := by
        have hsqrt_le_c : √α ≤ cρ / (16 * (CR + 1)) :=
          (Real.sqrt_le_sqrt hα_le_c).trans_eq (Real.sqrt_sq (by positivity))
        have hCR_sqrt_le : CR * √α ≤ cρ / 16 := by
          have h1 : CR * √α ≤ (CR + 1) * (cρ / (16 * (CR + 1))) :=
            mul_le_mul (by linarith) hsqrt_le_c hsqrt_pos.le (by positivity)
          have h2 : (CR + 1) * (cρ / (16 * (CR + 1))) = cρ / 16 := by
            have hne : CR + 1 ≠ 0 := by positivity
            field_simp [hne]
          exact h1.trans_eq h2
        calc (∫ x, Var[nonsmoothR Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P) *
              (cρ * α⁻¹)
            ≤ (CR * (√α)⁻¹) * (cρ * α⁻¹) :=
              mul_le_mul_of_nonneg_right hVR_le (by positivity)
          _ = (CR * √α) * cρ * (α⁻¹) ^ 2 := by
              rw [hinv_sqrt_eq]
              ring
          _ ≤ (cρ / 16) * cρ * (α⁻¹) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCR_sqrt_le hcρ_pos.le) (sq_nonneg _)
          _ = ((cρ / 4) * α⁻¹) ^ 2 := by ring
      have hcs_le :
          2 * √((∫ x, Var[nonsmoothR Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P) *
              (cρ * α⁻¹)) ≤
            (cρ / 2) * α⁻¹ := by
        have hsq_rt := (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (by positivity))
        linarith
      linarith
    · -- Upper bound: E[Var(CV_α | Y)] ≤ (2 * CR + 2 * cρ) * α⁻¹
      have hup := integral_condVarGiven_add_le Y hR_lp hT_lp
      rw [← hcv_eq, hVT_eq] at hup
      have hinv_sqrt_le : (√α)⁻¹ ≤ α⁻¹ := by
        rw [hinv_sqrt_eq]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hα0.le) hsqrt_le_1
      calc ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P
          ≤ 2 * (∫ x, Var[nonsmoothR Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P) +
              2 * (cρ * α⁻¹) := hup
        _ ≤ 2 * (CR * (√α)⁻¹) + 2 * (cρ * α⁻¹) := by gcongr
        _ ≤ 2 * (CR * α⁻¹) + 2 * (cρ * α⁻¹) := by gcongr
        _ = (2 * CR + 2 * cρ) * α⁻¹ := by ring
  refine ⟨IsBigO.of_bound (2 * CR + 2 * cρ) ?_, IsBigO.of_bound (2 / cρ) ?_⟩
  · filter_upwards [eventually_Ioc_nhdsWithin_Ioi hδ₀_pos] with α hα
    obtain ⟨hlow, hup⟩ := hbounds hα
    have hα0 : 0 < α := hα.1
    have hvar_nn :
        0 ≤ ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P :=
      le_trans (by positivity) hlow
    rw [Real.norm_of_nonneg hvar_nn, Real.norm_of_nonneg (inv_nonneg.mpr hα0.le)]
    exact hup
  · filter_upwards [eventually_Ioc_nhdsWithin_Ioi hδ₀_pos] with α hα
    obtain ⟨hlow, _⟩ := hbounds hα
    have hα0 : 0 < α := hα.1
    have hvar_nn :
        0 ≤ ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P :=
      le_trans (by positivity) hlow
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hα0.le), Real.norm_of_nonneg hvar_nn]
    calc α⁻¹ = (2 / cρ) * ((cρ / 2) * α⁻¹) := by
          field_simp [hcρ_pos.ne']
      _ ≤ (2 / cρ) *
            ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P :=
          mul_le_mul_of_nonneg_left hlow (by positivity)

end NonSmoothVariance

/-! ### 3. Hard-Thresholded Ridge Specialization and Non-Vacuity Witnesses -/

section HardThresholdRidgeVariance

/-- Antithetic (`ρ = -1 / (K - 1)`) reducible variance rate `O(α^{-1/2})` for the
hard-thresholded ridge estimator `hardThresholdRidgeEstimator X lam τ` (`τ ≥ 0`). -/
theorem reducibleVariance_hardThresholdRidge_isBigO_of_rho_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p K : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) {τ : Fin p → ℝ} (hτ : ∀ j : Fin p, 0 ≤ τ j)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hρ : ρ = -(1 / ((K : ℝ) - 1))) :
    (fun α : ℝ ↦ ∫ x,
        Var[cvEstimator Y ω (hardThresholdRidgeEstimator X lam τ) α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun α : ℝ ↦ α ^ (-(1 / 2 : ℝ))) := by
  have hest :
      hardThresholdRidgeEstimator X lam τ =
        piecewiseSmoothEstimator 0 (hardThresholdRidgeAmp X lam)
          (hardThresholdRidgeThresh X lam τ) :=
    funext (hardThresholdRidgeEstimator_eq_piecewiseSmoothEstimator X lam hτ)
  rw [hest]
  exact reducibleVariance_nonsmooth_isBigO_of_rho_eq hRand hY_meas hY
    (isPiecewiseSmooth_hardThresholdRidge X lam τ μ hRand.sigma_pos) hρ

/-- Non-antithetic (`ρ > -1 / (K - 1)`) reducible variance rate `Θ(α⁻¹)` for the
hard-thresholded ridge estimator `hardThresholdRidgeEstimator X lam τ` (`τ ≥ 0`). -/
theorem reducibleVariance_hardThresholdRidge_isTheta_of_rho_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p K : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) {τ : Fin p → ℝ} (hτ : ∀ j : Fin p, 0 ≤ τ j)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hρ : -(1 / ((K : ℝ) - 1)) < ρ)
    (h_nondegen : 0 < ∫ x, ‖hardThresholdRidgeEstimator X lam τ (Y x) - Y x‖ ^ 2 ∂P) :
    (fun α : ℝ ↦ ∫ x,
        Var[cvEstimator Y ω (hardThresholdRidgeEstimator X lam τ) α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P)
      =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun α : ℝ ↦ α⁻¹) := by
  have hest :
      hardThresholdRidgeEstimator X lam τ =
        piecewiseSmoothEstimator 0 (hardThresholdRidgeAmp X lam)
          (hardThresholdRidgeThresh X lam τ) :=
    funext (hardThresholdRidgeEstimator_eq_piecewiseSmoothEstimator X lam hτ)
  rw [hest] at h_nondegen ⊢
  exact reducibleVariance_nonsmooth_isTheta_of_rho_gt hRand hY_meas hY
    (isPiecewiseSmooth_hardThresholdRidge X lam τ μ hRand.sigma_pos) hρ h_nondegen

/-- Concrete non-vacuous antithetic `O(α^{-1/2})` rate on the `n = 2`, `p = 2`, `K = 2`
identity-design hard-thresholded ridge witness. -/
theorem reducibleVariance_hardThresholdRidge_witness :
    (fun α : ℝ ↦ ∫ q,
        Var[cvEstimator witnessY witnessOmega
            (hardThresholdRidgeEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1)) α;
          witnessMeasure | MeasurableSpace.comap witnessY inferInstance] q ∂witnessMeasure)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun α : ℝ ↦ α ^ (-(1 / 2 : ℝ))) := by
  have hY_law : HasLaw witnessY
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) ^ 2 • 1))
      witnessMeasure := by
    rw [one_pow, one_smul]
    exact (measurePreserving_fst :
      MeasurePreserving witnessY witnessMeasure (multivariateGaussian 0 1)).hasLaw
  exact reducibleVariance_hardThresholdRidge_isBigO_of_rho_eq
    (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ zero_le_one)
    isExchangeableNormalRandomization_witness measurable_fst hY_law (by norm_num)

/-- Collinear `2`-fold randomization `ω⁰(y, z) = z`, `ω¹(y, z) = z` (`ρ = 1`) on `witnessMeasure`,
serving as a concrete non-antithetic witness. -/
def witnessCollinearOmega :
    Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ q ↦ q.2

/-- Unfolding lemma for `witnessCollinearOmega`. -/
theorem witnessCollinearOmega_def :
    witnessCollinearOmega = fun _ q ↦ q.2 := by
  rfl

/-- Pointwise evaluation of `witnessCollinearOmega`. -/
@[simp, grind =]
theorem witnessCollinearOmega_apply (k : Fin 2)
    (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    witnessCollinearOmega k q = q.2 := by
  rfl

/-- Verification of `IsExchangeableNormalRandomization` with `σ = 1`, `ρ = 1` on
`witnessCollinearOmega`. -/
theorem isExchangeableNormalRandomization_witnessCollinear :
    IsExchangeableNormalRandomization witnessMeasure witnessY witnessCollinearOmega 1 1 := by
  let γ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
  have hP : IsProbabilityMeasure witnessMeasure :=
    isExchangeableNormalRandomization_witness.isProbabilityMeasure
  have h_snd : HasLaw Prod.snd γ witnessMeasure :=
    (measurePreserving_snd (μ := γ) (ν := γ)).hasLaw
  have h_meas (k : Fin 2) : Measurable (witnessCollinearOmega k) := measurable_snd
  have h_marg (k : Fin 2) :
      HasLaw (witnessCollinearOmega k)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) ^ 2 • 1))
        witnessMeasure := by
    rw [one_pow, one_smul]
    exact h_snd
  refine
    { two_le_folds := le_rfl
      sigma_pos := one_pos
      rho_mem := by norm_num
      indep_data := ?_
      exchangeable := ?_
      marginal_gaussian := h_marg
      equicovariance := ?_ }
  · let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun z _ ↦ z
    have hf : Measurable f := Measurable.of_eval fun _ ↦ measurable_id
    have hω_eq : (fun q k ↦ witnessCollinearOmega k q) = f ∘ Prod.snd := rfl
    rw [hω_eq]
    exact (indepFun_prod₀ measurable_id.aemeasurable measurable_id.aemeasurable).symm.comp
      hf measurable_id
  · rw [exchangeableFamily_fin_iff_perm (fun k ↦ (h_meas k).aemeasurable)]
    intro _
    rfl
  · intro _ _ _ i j
    have hmap :
        cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z i, fun z ↦ z j;
          witnessMeasure.map Prod.snd] =
          cov[fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.2 i,
            fun q ↦ q.2 j; witnessMeasure] :=
      covariance_map (by fun_prop) (by fun_prop) h_snd.aemeasurable
    change cov[fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.2 i,
      fun q ↦ q.2 j; witnessMeasure] = _
    rw [← hmap, h_snd.map_eq, covariance_eval_multivariateGaussian Matrix.PosSemidef.one]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

/-- Concrete non-vacuous non-antithetic `Θ(α⁻¹)` rate on the `n = 2`, `p = 2`, `K = 2`
identity-design hard-thresholded ridge witness with `ρ = 1 > -1`. -/
theorem reducibleVariance_hardThresholdRidge_isTheta_witness :
    (fun α : ℝ ↦ ∫ q,
        Var[cvEstimator witnessY witnessCollinearOmega
            (hardThresholdRidgeEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1)) α;
          witnessMeasure | MeasurableSpace.comap witnessY inferInstance] q ∂witnessMeasure)
      =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun α : ℝ ↦ α⁻¹) := by
  have hY_law : HasLaw witnessY
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) ^ 2 • 1))
      witnessMeasure := by
    rw [one_pow, one_smul]
    exact (measurePreserving_fst :
      MeasurePreserving witnessY witnessMeasure (multivariateGaussian 0 1)).hasLaw
  exact reducibleVariance_hardThresholdRidge_isTheta_of_rho_gt
    (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ zero_le_one)
    isExchangeableNormalRandomization_witnessCollinear measurable_fst hY_law
    (by norm_num) hardThresholdRidge_witness_nondegen

end HardThresholdRidgeVariance

end Papers.arxiv_2608_08089
