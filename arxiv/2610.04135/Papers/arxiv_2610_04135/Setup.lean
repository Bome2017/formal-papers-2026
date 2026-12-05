module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JungHo Lee, Edward H. Kennedy, "Minimax
   Rates for Learning Smooth Populations of Parameters", arXiv:2610.04135,
   https://arxiv.org/abs/2610.04135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.AlgebraicJackson
public import Papers.arxiv_2610_04135.BernsteinDurrmeyer
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.Distributions.Binomial.Measurability
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Smooth Binomial Mixture Model, Risk Measures, and Le Cam / Chi-Squared Reduction

Formalizes the statistical setup and two-point lower-bound reductions for nonparametric density
estimation in the binomial mixture model $X_i \mid Q_i = q \sim \mathrm{Bin}(t_i, q)$,
$Q_i \stackrel{\mathrm{iid}}{\sim} p$ on $[0, 1]$:

1. **Hölder density class** `holderDensityClass` ($\mathcal{H}^s(L, p_{\max})$) of nonnegative
   unit-integral functions on $[0, 1]$ with bounded $C^s([0, 1])$ Hölder norm and uniform norm,
   together with constant and zero-mean perturbation membership criteria
   (`one_mem_holderDensityClass`, `one_add_smul_mem_holderDensityClass`).
2. **Binomial mixture measures and minimax risk**: the mixing measure `mixingMeasure`, the
   binomial Markov kernel `binomialKernel`, the induced marginal `binomialMixtureMeasure`, the
   product sample law `binomialSampleMeasure`, exact evaluation of singleton probabilities via
   `binomialMixtureOp`, uniform upper and lower singleton bounds, finite-box
   integrability (`integrable_of_binomialSampleMeasure`), `pointwiseRisk`, `worstCaseRisk`,
   `minimaxRiskHet`, and `minimaxRisk`.
3. **Chi-squared divergence and Le Cam two-point reductions**: the Bernstein–Durrmeyer quadratic
   bound `chiSqDiv_binomialMixtureMeasure_le`, the heterogeneous Bretagnolle–Huber / chi-squared
   minimax lower bound `minimaxRiskHet_ge_of_two_hypotheses_chiSq`, and the indistinguishable-law
   lower bound `minimaxRiskHet_ge_of_eq_laws` (plus homogeneous-trial specializations).

## Main declarations

* `holderDensityClass`, `holderDensityClass_def`, `mem_holderDensityClass_iff`,
  `one_mem_holderDensityClass`, `one_add_smul_mem_holderDensityClass`
* `mixingMeasure`, `mixingMeasure_def`, `binomialKernel`, `binomialKernel_def`,
  `binomialMixtureMeasure`, `binomialMixtureMeasure_def`, `binomialSampleMeasure`,
  `binomialSampleMeasure_def`, `measurable_binomialKernel`, `isProbabilityMeasure_mixingMeasure`,
  `isProbabilityMeasure_binomialMixtureMeasure`, `isProbabilityMeasure_binomialSampleMeasure`,
  `binomialMixtureMeasure_real_singleton`, `binomialMixtureMeasure_one_real_singleton`,
  `binomialMixtureMeasure_real_singleton_le`, `binomialMixtureMeasure_real_singleton_ge`,
  `binomialMixtureMeasure_compl_Iic_eq_zero`, `integrable_of_binomialSampleMeasure`
* `pointwiseRisk`, `pointwiseRisk_def`, `worstCaseRisk`, `worstCaseRisk_def`, `minimaxRiskHet`,
  `minimaxRiskHet_def`, `minimaxRisk`, `minimaxRisk_def`,
  `bddAbove_pointwiseRisk_holderDensityClass`, `pointwiseRisk_nonneg`, `worstCaseRisk_nonneg`,
  `pointwiseRisk_le_worstCaseRisk`, `minimaxRiskHet_nonneg`, `minimaxRiskHet_le_worstCaseRisk`,
  `minimaxRisk_le_worstCaseRisk`
* `chiSqDiv_binomialMixtureMeasure_le`, `minimaxRiskHet_ge_of_two_hypotheses_chiSq`,
  `minimaxRisk_ge_of_two_hypotheses_chiSq`, `binomialMixtureMeasure_eq_of_perturbation_zero`,
  `minimaxRiskHet_ge_of_eq_laws`, `minimaxRisk_ge_of_eq_laws`

## Source correspondence

* `main.tex` (`arXiv:2610.04135`):
  - `\label{sec:setup}`: $\mathcal{H}^s(L, p_{\max})$, binomial mixture sampling model, and
    minimax absolute pointwise risk $\mathcal{R}_{n,t}$.
  - `\label{sec:shared_framework}`: smooth perturbation framework around the uniform density and
    chi-squared upper bound via the Bernstein–Durrmeyer operator.
  - `\label{sec:fundamental_limits}`, `\label{sec:proofs_trial_only_lower_bound}`: Le Cam
    two-point lower bounds for statistically close and indistinguishable binomial mixtures.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_04135

/-! ### Section 1: Hölder Density Class -/

section HolderDensityClass

/-- The $s$-Hölder mixing density class $\mathcal{H}^s(L, p_{\max})$ on $[0, 1]$: nonnegative
functions integrating to $1$ over $[0, 1]$ with $C^{\lfloor s \rfloor^*, \alpha}([0, 1])$
regularity, `Real.holderNormIcc s p ≤ L`, and `Real.supNormIcc p ≤ pMax`. -/
def holderDensityClass (s L pMax : ℝ) : Set (ℝ → ℝ) :=
  {p : ℝ → ℝ |
    (∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p q) ∧
    (∫ q in (0 : ℝ)..1, p q = 1) ∧
    ContDiffOn ℝ (Real.holderIntPart s) p (Set.Icc (0 : ℝ) 1) ∧
    (∃ H ≥ 0, ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (Real.holderIntPart s) p (Set.Icc (0 : ℝ) 1) q -
        iteratedDerivWithin (Real.holderIntPart s) p (Set.Icc (0 : ℝ) 1) q'| ≤
        H * |q - q'| ^ Real.holderFracPart s) ∧
    Real.holderNormIcc s p ≤ L ∧
    Real.supNormIcc p ≤ pMax}

/-- Definitional unfolding of `holderDensityClass`. -/
lemma holderDensityClass_def (s L pMax : ℝ) :
    holderDensityClass s L pMax =
      {p : ℝ → ℝ |
        (∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p q) ∧
        (∫ q in (0 : ℝ)..1, p q = 1) ∧
        ContDiffOn ℝ (Real.holderIntPart s) p (Set.Icc (0 : ℝ) 1) ∧
        (∃ H ≥ 0, ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
          |iteratedDerivWithin (Real.holderIntPart s) p (Set.Icc (0 : ℝ) 1) q -
            iteratedDerivWithin (Real.holderIntPart s) p (Set.Icc (0 : ℝ) 1) q'| ≤
            H * |q - q'| ^ Real.holderFracPart s) ∧
        Real.holderNormIcc s p ≤ L ∧
        Real.supNormIcc p ≤ pMax} := rfl

/-- Membership characterization for `holderDensityClass`. -/
@[simp, grind =]
theorem mem_holderDensityClass_iff (s L pMax : ℝ) (p : ℝ → ℝ) :
    p ∈ holderDensityClass s L pMax ↔
      (∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p q) ∧
      (∫ q in (0 : ℝ)..1, p q = 1) ∧
      ContDiffOn ℝ (Real.holderIntPart s) p (Set.Icc (0 : ℝ) 1) ∧
      (∃ H ≥ 0, ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin (Real.holderIntPart s) p (Set.Icc (0 : ℝ) 1) q -
          iteratedDerivWithin (Real.holderIntPart s) p (Set.Icc (0 : ℝ) 1) q'| ≤
          H * |q - q'| ^ Real.holderFracPart s) ∧
      Real.holderNormIcc s p ≤ L ∧
      Real.supNormIcc p ≤ pMax := by
  rw [holderDensityClass_def, Set.mem_ofPred_eq]

private lemma iteratedDerivWithin_const_sub_const_eq_zero (r : ℕ) (c : ℝ) (s : Set ℝ)
    (q q' : ℝ) :
    iteratedDerivWithin r (fun _ ↦ c) s q - iteratedDerivWithin r (fun _ ↦ c) s q' = 0 := by
  cases r with
  | zero => simp
  | succ k => simp [iteratedDerivWithin_const]

/-- The uniform reference density `fun _ ↦ 1` belongs to `holderDensityClass s L pMax` whenever
`1 ≤ L` and `1 ≤ pMax`. -/
theorem one_mem_holderDensityClass {s L pMax : ℝ} (hL : 1 ≤ L) (hpMax : 1 ≤ pMax) :
    (fun _ : ℝ ↦ (1 : ℝ)) ∈ holderDensityClass s L pMax := by
  refine (mem_holderDensityClass_iff s L pMax _).mpr ⟨fun _ _ ↦ zero_le_one, by simp,
    contDiffOn_const, ⟨0, le_rfl, fun q _ q' _ ↦ ?_⟩, ?_, ?_⟩
  · rw [iteratedDerivWithin_const_sub_const_eq_zero, abs_zero, zero_mul]
  · simpa only [Real.holderNormIcc_const_one] using hL
  · simpa only [Real.supNormIcc_const, abs_one] using hpMax

/-- Perturbations `q ↦ 1 + c * g q` of the uniform reference density by a zero-mean $C^s([0, 1])$
function `g` belong to `holderDensityClass s L pMax` and stay bounded below by `1 / 2` on `[0, 1]`
under smallness bounds on `|c| * Real.holderNormIcc s g` and `|c| * Real.supNormIcc g`. -/
theorem one_add_smul_mem_holderDensityClass {s L pMax c : ℝ} {g : ℝ → ℝ}
    (hg_cd : ContDiffOn ℝ (Real.holderIntPart s) g (Set.Icc (0 : ℝ) 1))
    (hg_holder : ∃ H ≥ 0, ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (Real.holderIntPart s) g (Set.Icc (0 : ℝ) 1) q -
        iteratedDerivWithin (Real.holderIntPart s) g (Set.Icc (0 : ℝ) 1) q'| ≤
        H * |q - q'| ^ Real.holderFracPart s)
    (hg_int : ∫ q in (0 : ℝ)..1, g q = 0)
    (hc_norm : |c| * Real.holderNormIcc s g ≤ min (L - 1) (pMax - 1))
    (hc_sup : |c| * Real.supNormIcc g ≤ 1 / 2) :
    (fun q ↦ 1 + c * g q) ∈ holderDensityClass s L pMax ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ 1 + c * g q := by
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := hg_cd.continuousOn
  have hge_half : ∀ q ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ 1 + c * g q := fun q hq ↦ by
    have hbd : |c * g q| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_le_supNormIcc hg_cont hq) (abs_nonneg c)).trans
        hc_sup
    linarith [(abs_le.mp hbd).1]
  refine ⟨(mem_holderDensityClass_iff s L pMax _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hge_half⟩
  · exact fun q hq ↦ le_trans (by norm_num) (hge_half q hq)
  · have hg_intble : IntervalIntegrable g volume 0 1 :=
      hg_cont.intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_add intervalIntegrable_const (hg_intble.const_mul c),
      intervalIntegral.integral_const_mul, hg_int, mul_zero, add_zero]
    simp
  · exact contDiffOn_const.add (contDiffOn_const.mul hg_cd)
  · obtain ⟨H, hH_nn, hH⟩ := hg_holder
    refine ⟨|c| * H, mul_nonneg (abs_nonneg c) hH_nn, fun q hq q' hq' ↦ ?_⟩
    have hdiff : iteratedDerivWithin (Real.holderIntPart s) (fun q ↦ 1 + c * g q)
          (Set.Icc (0 : ℝ) 1) q -
        iteratedDerivWithin (Real.holderIntPart s) (fun q ↦ 1 + c * g q)
          (Set.Icc (0 : ℝ) 1) q' =
        c * (iteratedDerivWithin (Real.holderIntPart s) g (Set.Icc (0 : ℝ) 1) q -
          iteratedDerivWithin (Real.holderIntPart s) g (Set.Icc (0 : ℝ) 1) q') := by
      cases hr : Real.holderIntPart s with
      | zero => simp [iteratedDerivWithin_zero]; ring
      | succ k =>
        rw [iteratedDerivWithin_const_add (Nat.succ_pos k) 1,
          iteratedDerivWithin_const_add (Nat.succ_pos k) 1,
          iteratedDerivWithin_const_mul_field, iteratedDerivWithin_const_mul_field, mul_sub]
    rw [hdiff, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hH q hq q' hq') (abs_nonneg c)
  · obtain ⟨H, _, hH⟩ := hg_holder
    have hadd_eq : (fun q ↦ 1 + c * g q) = (fun _ : ℝ ↦ (1 : ℝ)) + c • g := rfl
    have hc_cd : ContDiffOn ℝ (Real.holderIntPart s) (c • g) (Set.Icc (0 : ℝ) 1) := by
      simpa only [Pi.smul_def] using hg_cd.const_smul c
    have hcH : ∃ H₂ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin (Real.holderIntPart s) (c • g) (Set.Icc 0 1) x -
          iteratedDerivWithin (Real.holderIntPart s) (c • g) (Set.Icc 0 1) y| ≤
          H₂ * |x - y| ^ Real.holderFracPart s :=
      ⟨|c| * H, fun x hx y hy ↦ by
        have hsmul (z : ℝ) : iteratedDerivWithin (Real.holderIntPart s) (c • g) (Set.Icc 0 1) z =
            c * iteratedDerivWithin (Real.holderIntPart s) g (Set.Icc 0 1) z := by
          rw [iteratedDerivWithin_const_smul_field, smul_eq_mul]
        rw [hsmul x, hsmul y, ← mul_sub, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hH x hx y hy) (abs_nonneg c)⟩
    have h1H : ∃ H₁ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin (Real.holderIntPart s) (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) x -
          iteratedDerivWithin (Real.holderIntPart s) (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) y| ≤
          H₁ * |x - y| ^ Real.holderFracPart s :=
      ⟨0, fun x _ y _ ↦ by
        rw [iteratedDerivWithin_const_sub_const_eq_zero, abs_zero, zero_mul]⟩
    have htri := Real.holderNormIcc_add_le contDiffOn_const hc_cd h1H hcH
    rw [← hadd_eq, Real.holderNormIcc_const_one, Real.holderNormIcc_smul] at htri
    linarith [hc_norm.trans (min_le_left _ _)]
  · have hadd_eq : (fun q ↦ 1 + c * g q) = (fun _ : ℝ ↦ (1 : ℝ)) + c • g := rfl
    have hc_cont : ContinuousOn (c • g) (Set.Icc 0 1) := by
      simpa only [Pi.smul_def, smul_eq_mul] using continuousOn_const.fun_mul hg_cont
    have htri := Real.supNormIcc_add_le (continuousOn_const (c := (1 : ℝ))) hc_cont
    rw [← hadd_eq, Real.supNormIcc_const, abs_one, Real.supNormIcc_smul] at htri
    have hsup_le : Real.supNormIcc g ≤ Real.holderNormIcc s g := by
      simpa only [iteratedDerivWithin_zero] using
        Real.supNormIcc_iteratedDerivWithin_le_holderNormIcc (Nat.zero_le (Real.holderIntPart s)) g
    have hmul_le : |c| * Real.supNormIcc g ≤ |c| * Real.holderNormIcc s g :=
      mul_le_mul_of_nonneg_left hsup_le (abs_nonneg c)
    linarith [hc_norm.trans (min_le_right _ _)]

end HolderDensityClass

/-! ### Section 2: Binomial Mixture Measures and Minimax Pointwise Risk -/

section BinomialMixtureMeasures

/-- The mixing measure on $\mathbb{R}$ supported on $[0, 1]$ with Lebesgue density `p`. -/
def mixingMeasure (p : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun q ↦ ENNReal.ofReal (p q))

/-- Definitional unfolding of `mixingMeasure`. -/
lemma mixingMeasure_def (p : ℝ → ℝ) :
    mixingMeasure p =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun q ↦ ENNReal.ofReal (p q)) := rfl

/-- The binomial Markov kernel mapping a mixing parameter `q : ℝ` (projected onto `[0, 1]`)
to `ProbabilityTheory.binomial t (Set.projIcc 0 1 zero_le_one q)` on `ℕ`. -/
def binomialKernel (t : ℕ) (q : ℝ) : Measure ℕ :=
  ProbabilityTheory.binomial t (Set.projIcc (0 : ℝ) 1 zero_le_one q)

/-- Definitional unfolding of `binomialKernel`. -/
lemma binomialKernel_def (t : ℕ) (q : ℝ) :
    binomialKernel t q = ProbabilityTheory.binomial t (Set.projIcc (0 : ℝ) 1 zero_le_one q) := rfl

/-- The marginal binomial mixture law of a single observation with `t` trials and mixing
density `p`. -/
def binomialMixtureMeasure (t : ℕ) (p : ℝ → ℝ) : Measure ℕ :=
  (mixingMeasure p).bind (binomialKernel t)

/-- Definitional unfolding of `binomialMixtureMeasure`. -/
lemma binomialMixtureMeasure_def (t : ℕ) (p : ℝ → ℝ) :
    binomialMixtureMeasure t p = (mixingMeasure p).bind (binomialKernel t) := rfl

/-- The joint product distribution of `n` independent observations with heterogeneous trial counts
`t : Fin n → ℕ` and common mixing density `p`. -/
def binomialSampleMeasure {n : ℕ} (t : Fin n → ℕ) (p : ℝ → ℝ) : Measure (Fin n → ℕ) :=
  Measure.pi (fun i ↦ binomialMixtureMeasure (t i) p)

/-- Definitional unfolding of `binomialSampleMeasure`. -/
lemma binomialSampleMeasure_def {n : ℕ} (t : Fin n → ℕ) (p : ℝ → ℝ) :
    binomialSampleMeasure t p = Measure.pi (fun i ↦ binomialMixtureMeasure (t i) p) := rfl

/-- Measurability of `binomialKernel t : ℝ → Measure ℕ`. -/
@[fun_prop]
theorem measurable_binomialKernel (t : ℕ) : Measurable (binomialKernel t) := by
  have hcomp : binomialKernel t =
      (fun p : ℕ × unitInterval ↦ ProbabilityTheory.binomial p.1 p.2) ∘
        fun q : ℝ ↦ (t, Set.projIcc (0 : ℝ) 1 zero_le_one q) := rfl
  rw [hcomp]
  exact TauCeti.Probability.measurable_binomial.comp
    (measurable_const.prodMk continuous_projIcc.measurable)

private lemma mixingMeasure_univ_eq {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Set.Icc 0 1))
    (hp_nonneg : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p q) :
    mixingMeasure p Set.univ = ENNReal.ofReal (∫ q in (0 : ℝ)..1, p q) := by
  rw [mixingMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← ofReal_integral_eq_lintegral_ofReal (hp_cont.intervalIntegrable_of_Icc zero_le_one).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun q hq ↦ hp_nonneg q (Ioc_subset_Icc_self hq)),
    intervalIntegral.integral_of_le zero_le_one]

private lemma isFiniteMeasure_mixingMeasure_of_continuousOn {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 1)) (hp_nonneg : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p q) :
    IsFiniteMeasure (mixingMeasure p) :=
  ⟨by rw [mixingMeasure_univ_eq hp_cont hp_nonneg]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_binomialMixtureMeasure_of_continuousOn (t : ℕ) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 1)) (hp_nonneg : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p q) :
    IsFiniteMeasure (binomialMixtureMeasure t p) := by
  have hfin := isFiniteMeasure_mixingMeasure_of_continuousOn hp_cont hp_nonneg
  constructor
  rw [binomialMixtureMeasure_def,
    Measure.bind_apply MeasurableSet.univ (measurable_binomialKernel t).aemeasurable]
  have hone : (fun q : ℝ ↦ binomialKernel t q Set.univ) = fun _ ↦ (1 : ℝ≥0∞) := by
    ext q; dsimp only [binomialKernel]; exact measure_univ
  rw [hone, lintegral_const, one_mul]
  exact measure_lt_top (mixingMeasure p) Set.univ

/-- `mixingMeasure p` is a probability measure whenever `p ∈ holderDensityClass s L pMax`. -/
theorem isProbabilityMeasure_mixingMeasure {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) : IsProbabilityMeasure (mixingMeasure p) := by
  obtain ⟨hp_nn, hp_int, hp_cd, -⟩ := (mem_holderDensityClass_iff s L pMax p).mp hp
  exact ⟨by rw [mixingMeasure_univ_eq hp_cd.continuousOn hp_nn, hp_int, ENNReal.ofReal_one]⟩

/-- `binomialMixtureMeasure t p` is a probability measure whenever
`p ∈ holderDensityClass s L pMax`. -/
theorem isProbabilityMeasure_binomialMixtureMeasure (t : ℕ) {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) : IsProbabilityMeasure (binomialMixtureMeasure t p) := by
  have := isProbabilityMeasure_mixingMeasure hp
  rw [binomialMixtureMeasure_def]
  exact isProbabilityMeasure_bind (measurable_binomialKernel t).aemeasurable
    (ae_of_all _ fun q ↦ by rw [binomialKernel_def]; infer_instance)

/-- `binomialSampleMeasure t p` is a probability measure whenever
`p ∈ holderDensityClass s L pMax`. -/
theorem isProbabilityMeasure_binomialSampleMeasure {n : ℕ} (t : Fin n → ℕ) {s L pMax : ℝ}
    {p : ℝ → ℝ} (hp : p ∈ holderDensityClass s L pMax) :
    IsProbabilityMeasure (binomialSampleMeasure t p) := by
  have : ∀ i, IsProbabilityMeasure (binomialMixtureMeasure (t i) p) :=
    fun i ↦ isProbabilityMeasure_binomialMixtureMeasure (t i) hp
  rw [binomialSampleMeasure_def]
  infer_instance

/-- Exact singleton mass of `binomialMixtureMeasure t p` via `binomialMixtureOp`. -/
theorem binomialMixtureMeasure_real_singleton (t x : ℕ) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 1)) (hp_nonneg : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p q) :
    (binomialMixtureMeasure t p).real {x} = binomialMixtureOp t p x := by
  have hp_aem : AEMeasurable p (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hp_cont.aemeasurable measurableSet_Icc
  have hp_nn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] p :=
    ae_restrict_of_forall_mem measurableSet_Icc hp_nonneg
  rw [binomialMixtureMeasure_def, Measure.bind_apply_real
    (measurable_binomialKernel t).aemeasurable (measurableSet_singleton x)
    (ae_of_all _ fun q ↦ by rw [binomialKernel_def]; exact measure_ne_top _ _),
    mixingMeasure_def, TauCeti.Probability.integral_withDensity_ofReal hp_aem hp_nn]
  have hcongr : Set.EqOn
      (fun q ↦ p q • (binomialKernel t q).real {x})
      (fun q ↦ (bernsteinPolynomial ℝ t x).eval q * p q) (Set.Icc 0 1) := by
    intro q hq
    dsimp only
    rw [smul_eq_mul, binomialKernel_def, ProbabilityTheory.binomial_real_singleton,
      Set.projIcc_of_mem zero_le_one hq]
    by_cases hxt : x ≤ t
    · simp [bernsteinPolynomial, mul_comm (p q)]
    · have hlt : t < x := Nat.lt_of_not_ge hxt
      simp [Nat.choose_eq_zero_of_lt hlt, bernsteinPolynomial.eq_zero_of_lt ℝ hlt]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, binomialMixtureOp_def]

/-- Under the uniform mixing density `1`, the binomial mixture law is discrete uniform on
`{0, ..., t}`. -/
theorem binomialMixtureMeasure_one_real_singleton (t x : ℕ) :
    (binomialMixtureMeasure t (fun _ ↦ 1)).real {x} =
      if x ≤ t then 1 / ((t : ℝ) + 1) else 0 := by
  rw [binomialMixtureMeasure_real_singleton t x continuousOn_const fun _ _ ↦ zero_le_one]
  split_ifs with hx
  · exact binomialMixtureOp_one hx
  · exact binomialMixtureOp_of_lt (Nat.lt_of_not_ge hx) _

/-- Uniform upper bound `(binomialMixtureMeasure t p).real {x} ≤ pMax / (t + 1)` for
`p ∈ holderDensityClass s L pMax`. -/
theorem binomialMixtureMeasure_real_singleton_le (t x : ℕ) {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) :
    (binomialMixtureMeasure t p).real {x} ≤ pMax / ((t : ℝ) + 1) := by
  obtain ⟨hp_nn, _, hp_cd, _, _, hp_sup⟩ := (mem_holderDensityClass_iff s L pMax p).mp hp
  rw [binomialMixtureMeasure_real_singleton t x hp_cd.continuousOn hp_nn]
  refine (le_abs_self _).trans (abs_binomialMixtureOp_le_of_bounded t x
    (hp_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one) fun q hq ↦ ?_)
  exact (Real.abs_le_supNormIcc hp_cd.continuousOn hq).trans hp_sup

/-- Uniform lower bound `c₀ / (t + 1) ≤ (binomialMixtureMeasure t p).real {x}` when `x ≤ t`
and `c₀ ≤ p` on `[0, 1]`. -/
theorem binomialMixtureMeasure_real_singleton_ge (t x : ℕ) {s L pMax c₀ : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) (hc₀ : ∀ q ∈ Set.Icc (0 : ℝ) 1, c₀ ≤ p q)
    (hx : x ≤ t) :
    c₀ / ((t : ℝ) + 1) ≤ (binomialMixtureMeasure t p).real {x} := by
  obtain ⟨hp_nn, _, hp_cd, -⟩ := (mem_holderDensityClass_iff s L pMax p).mp hp
  rw [binomialMixtureMeasure_real_singleton t x hp_cd.continuousOn hp_nn,
    ← binomialMixtureOp_const hx c₀]
  exact binomialMixtureOp_mono t x intervalIntegrable_const
    (hp_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one) hc₀

/-- Every binomial mixture measure assigns zero mass outside `{0, ..., t}`. -/
theorem binomialMixtureMeasure_compl_Iic_eq_zero (t : ℕ) (p : ℝ → ℝ) :
    binomialMixtureMeasure t p (Set.Iic t)ᶜ = 0 := by
  rw [binomialMixtureMeasure_def,
    Measure.bind_apply measurableSet_Iic.compl (measurable_binomialKernel t).aemeasurable]
  have hzero : ∀ q : ℝ, binomialKernel t q (Set.Iic t)ᶜ = 0 := fun q ↦ by
    rw [binomialKernel_def, ProbabilityTheory.binomial_eq_sum_dirac, _root_.sum_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic.compl,
      Set.indicator_of_notMem (by simp [Finset.mem_Iic.mp hk]), mul_zero]
  simp_rw [hzero, lintegral_zero]

private lemma ae_mem_piFinset_Iic {n : ℕ} (t : Fin n → ℕ) {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) :
    ∀ᵐ x ∂binomialSampleMeasure t p,
      x ∈ (Fintype.piFinset fun i ↦ Finset.Iic (t i) : Set (Fin n → ℕ)) := by
  have := isProbabilityMeasure_binomialSampleMeasure t hp
  have : ∀ i : Fin n, IsProbabilityMeasure (binomialMixtureMeasure (t i) p) :=
    fun i ↦ isProbabilityMeasure_binomialMixtureMeasure (t i) hp
  have hcoord : ∀ i : Fin n, binomialMixtureMeasure (t i) p (Set.Iic (t i)) = 1 := fun i ↦ by
    rw [← prob_compl_eq_zero_iff measurableSet_Iic]
    exact binomialMixtureMeasure_compl_Iic_eq_zero (t i) p
  let box : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.Iic (t i)
  have hbox_meas : binomialSampleMeasure t p (box : Set (Fin n → ℕ)) = 1 := by
    have hset : (box : Set (Fin n → ℕ)) = Set.univ.pi (fun i ↦ Set.Iic (t i)) := by
      ext x; simp [box]
    rw [hset, binomialSampleMeasure_def, Measure.pi_pi]
    simp [hcoord]
  rw [ae_iff]
  change binomialSampleMeasure t p (box : Set (Fin n → ℕ))ᶜ = 0
  rwa [prob_compl_eq_zero_iff box.measurableSet]

/-- Any measurable real-valued function on `Fin n → ℕ` is integrable under
`binomialSampleMeasure t p` for `p ∈ holderDensityClass s L pMax`. -/
theorem integrable_of_binomialSampleMeasure {n : ℕ} (t : Fin n → ℕ) {s L pMax : ℝ}
    {p : ℝ → ℝ} (hp : p ∈ holderDensityClass s L pMax) {f : (Fin n → ℕ) → ℝ}
    (hf : Measurable f) :
    Integrable f (binomialSampleMeasure t p) := by
  have := isProbabilityMeasure_binomialSampleMeasure t hp
  let box : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.Iic (t i)
  refine (integrable_const (∑ y ∈ box, |f y|)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_mem_piFinset_Iic t hp] with x hx
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) hx

/-- Pointwise $L^1$ absolute estimation risk $\mathbb{E}_p |\widehat{p}(X) - p(u)|$. -/
def pointwiseRisk {n : ℕ} (t : Fin n → ℕ) (pHat : (Fin n → ℕ) → ℝ) (p : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ x, |pHat x - p u| ∂binomialSampleMeasure t p

/-- Definitional unfolding of `pointwiseRisk`. -/
lemma pointwiseRisk_def {n : ℕ} (t : Fin n → ℕ) (pHat : (Fin n → ℕ) → ℝ) (p : ℝ → ℝ)
    (u : ℝ) :
    pointwiseRisk t pHat p u = ∫ x, |pHat x - p u| ∂binomialSampleMeasure t p := rfl

/-- Worst-case pointwise risk of an estimator `pHat` over `holderDensityClass s L pMax`. -/
def worstCaseRisk {n : ℕ} (t : Fin n → ℕ) (s L pMax u : ℝ)
    (pHat : (Fin n → ℕ) → ℝ) : ℝ :=
  sSup ((fun p ↦ pointwiseRisk t pHat p u) '' holderDensityClass s L pMax)

/-- Definitional unfolding of `worstCaseRisk`. -/
lemma worstCaseRisk_def {n : ℕ} (t : Fin n → ℕ) (s L pMax u : ℝ) (pHat : (Fin n → ℕ) → ℝ) :
    worstCaseRisk t s L pMax u pHat =
      sSup ((fun p ↦ pointwiseRisk t pHat p u) '' holderDensityClass s L pMax) := rfl

/-- Heterogeneous-trial minimax absolute pointwise risk over all measurable estimators. -/
def minimaxRiskHet (n : ℕ) (t : Fin n → ℕ) (s L pMax u : ℝ) : ℝ :=
  sInf ((worstCaseRisk t s L pMax u) '' {pHat : (Fin n → ℕ) → ℝ | Measurable pHat})

/-- Definitional unfolding of `minimaxRiskHet`. -/
lemma minimaxRiskHet_def (n : ℕ) (t : Fin n → ℕ) (s L pMax u : ℝ) :
    minimaxRiskHet n t s L pMax u =
      sInf ((worstCaseRisk t s L pMax u) '' {pHat : (Fin n → ℕ) → ℝ | Measurable pHat}) := rfl

/-- Homogeneous-trial minimax absolute pointwise risk $\mathcal{R}_{n, t}$. -/
def minimaxRisk (n t : ℕ) (s L pMax u : ℝ) : ℝ :=
  minimaxRiskHet n (fun _ ↦ t) s L pMax u

/-- Definitional unfolding of `minimaxRisk`. -/
lemma minimaxRisk_def (n t : ℕ) (s L pMax u : ℝ) :
    minimaxRisk n t s L pMax u = minimaxRiskHet n (fun _ ↦ t) s L pMax u := rfl

/-- Nonnegativity of `pointwiseRisk`. -/
theorem pointwiseRisk_nonneg {n : ℕ} (t : Fin n → ℕ) (pHat : (Fin n → ℕ) → ℝ) (p : ℝ → ℝ)
    (u : ℝ) : 0 ≤ pointwiseRisk t pHat p u :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- Nonnegativity of `worstCaseRisk`. -/
theorem worstCaseRisk_nonneg {n : ℕ} (t : Fin n → ℕ) (s L pMax u : ℝ)
    (pHat : (Fin n → ℕ) → ℝ) : 0 ≤ worstCaseRisk t s L pMax u pHat :=
  Real.sSup_nonneg <| by rintro _ ⟨p, -, rfl⟩; exact pointwiseRisk_nonneg t pHat p u

/-- For `u ∈ [0, 1]`, the pointwise risk over `holderDensityClass s L pMax` is bounded above. -/
theorem bddAbove_pointwiseRisk_holderDensityClass {n : ℕ} (t : Fin n → ℕ) (s L pMax : ℝ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (pHat : (Fin n → ℕ) → ℝ) :
    BddAbove ((fun p ↦ pointwiseRisk t pHat p u) '' holderDensityClass s L pMax) := by
  let box : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.Iic (t i)
  refine ⟨(∑ x ∈ box, |pHat x|) + pMax, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have := isProbabilityMeasure_binomialSampleMeasure t hp
  obtain ⟨_, _, hp_cd, _, _, hp_sup⟩ := (mem_holderDensityClass_iff s L pMax p).mp hp
  have hpu : |p u| ≤ pMax := (Real.abs_le_supNormIcc hp_cd.continuousOn hu).trans hp_sup
  have hint : Integrable (fun x ↦ |pHat x - p u|) (binomialSampleMeasure t p) :=
    integrable_of_binomialSampleMeasure t hp (measurable_of_countable _)
  have hle_ae : ∀ᵐ x ∂binomialSampleMeasure t p,
      |pHat x - p u| ≤ (∑ y ∈ box, |pHat y|) + pMax := by
    filter_upwards [ae_mem_piFinset_Iic t hp] with x hx
    exact (abs_sub (pHat x) (p u)).trans
      (add_le_add (Finset.single_le_sum (fun y _ ↦ abs_nonneg (pHat y)) hx) hpu)
  dsimp only
  rw [pointwiseRisk_def]
  exact (integral_mono_ae hint (integrable_const _) hle_ae).trans_eq (by simp)

/-- Pointwise risk at `p ∈ holderDensityClass s L pMax` is bounded by `worstCaseRisk` when
`u ∈ [0, 1]`. -/
theorem pointwiseRisk_le_worstCaseRisk {n : ℕ} (t : Fin n → ℕ) {s L pMax u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (pHat : (Fin n → ℕ) → ℝ) {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) :
    pointwiseRisk t pHat p u ≤ worstCaseRisk t s L pMax u pHat :=
  le_csSup (bddAbove_pointwiseRisk_holderDensityClass t s L pMax hu pHat) ⟨p, hp, rfl⟩

/-- Nonnegativity of `minimaxRiskHet`. -/
theorem minimaxRiskHet_nonneg (n : ℕ) (t : Fin n → ℕ) (s L pMax u : ℝ) :
    0 ≤ minimaxRiskHet n t s L pMax u :=
  Real.sInf_nonneg <| by rintro _ ⟨pHat, -, rfl⟩; exact worstCaseRisk_nonneg t s L pMax u pHat

/-- Any measurable estimator gives an upper bound on `minimaxRiskHet`. -/
theorem minimaxRiskHet_le_worstCaseRisk {n : ℕ} (t : Fin n → ℕ) (s L pMax u : ℝ)
    {pHat : (Fin n → ℕ) → ℝ} (hpHat : Measurable pHat) :
    minimaxRiskHet n t s L pMax u ≤ worstCaseRisk t s L pMax u pHat :=
  csInf_le ⟨0, by rintro _ ⟨q, -, rfl⟩; exact worstCaseRisk_nonneg t s L pMax u q⟩
    ⟨pHat, hpHat, rfl⟩

/-- Any measurable estimator gives an upper bound on `minimaxRisk`. -/
theorem minimaxRisk_le_worstCaseRisk (n t : ℕ) (s L pMax u : ℝ)
    {pHat : (Fin n → ℕ) → ℝ} (hpHat : Measurable pHat) :
    minimaxRisk n t s L pMax u ≤ worstCaseRisk (fun _ ↦ t) s L pMax u pHat :=
  minimaxRiskHet_le_worstCaseRisk (fun _ ↦ t) s L pMax u hpHat

end BinomialMixtureMeasures

/-! ### Section 3: Chi-Squared Divergence Bound and Le Cam Two-Point Reductions -/

section LeCamReductions

/-- **Bernstein–Durrmeyer chi-squared bound**: for symmetric perturbations
`pPlus = 1 + Δ * g` and `pMinus = 1 - Δ * g` on `[0, 1]` with `c₀ ≤ pMinus` on `[0, 1]`
(`0 < c₀`), the Pearson $\chi^2$-divergence between `binomialMixtureMeasure t pPlus` and
`binomialMixtureMeasure t pMinus` is bounded by `(4 * Δ ^ 2 / c₀) * ⟨g, M_t g⟩_{L^2([0, 1])}`. -/
theorem chiSqDiv_binomialMixtureMeasure_le (t : ℕ) {s L pMax Δ c₀ : ℝ}
    {pPlus pMinus g : ℝ → ℝ}
    (hpPlus : pPlus ∈ holderDensityClass s L pMax)
    (hpMinus : pMinus ∈ holderDensityClass s L pMax)
    (hp_eq : ∀ q ∈ Set.Icc (0 : ℝ) 1, pPlus q = 1 + Δ * g q ∧ pMinus q = 1 - Δ * g q)
    (hc₀ : 0 < c₀) (hpMinus_ge : ∀ q ∈ Set.Icc (0 : ℝ) 1, c₀ ≤ pMinus q)
    (hg_cont : ContinuousOn g (Set.Icc 0 1)) :
    InformationTheory.chiSqDiv (binomialMixtureMeasure t pPlus)
        (binomialMixtureMeasure t pMinus) ≤
      ENNReal.ofReal ((4 * Δ ^ 2 / c₀) *
        ∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp t g q) := by
  let μ := binomialMixtureMeasure t pPlus
  let ν := binomialMixtureMeasure t pMinus
  have := isProbabilityMeasure_binomialMixtureMeasure t hpPlus
  have := isProbabilityMeasure_binomialMixtureMeasure t hpMinus
  obtain ⟨hpPlus_nn, _, hpPlus_cd, -⟩ := (mem_holderDensityClass_iff s L pMax pPlus).mp hpPlus
  obtain ⟨hpMinus_nn, _, hpMinus_cd, -⟩ := (mem_holderDensityClass_iff s L pMax pMinus).mp hpMinus
  have hν_ge : ∀ x ≤ t, c₀ / ((t : ℝ) + 1) ≤ ν.real {x} := fun x hx ↦
    binomialMixtureMeasure_real_singleton_ge t x hpMinus hpMinus_ge hx
  have hν_pos : ∀ x ≤ t, 0 < ν.real {x} := fun x hx ↦
    lt_of_lt_of_le (div_pos hc₀ (by positivity)) (hν_ge x hx)
  have hν_ne : ∀ x ≤ t, ν {x} ≠ 0 := fun x hx h0 ↦ by
    have hreal : ν.real {x} = 0 := by simp [measureReal_def, h0]
    exact (hν_pos x hx).ne' hreal
  have hμν : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun S _ hS ↦ by
    have hsub : S ⊆ (Set.Iic t)ᶜ := fun x hx hle ↦
      hν_ne x hle (measure_mono_null (Set.singleton_subset_iff.mpr hx) hS)
    exact measure_mono_null hsub (binomialMixtureMeasure_compl_Iic_eq_zero t pPlus)
  have hν_eq : ν = ∑ x ∈ Finset.range (t + 1), ν {x} • Measure.dirac x := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [_root_.sum_apply]
    by_cases hk : k ∈ Finset.range (t + 1)
    · rw [Finset.sum_eq_single k (fun x _ hxk ↦ by simp [hxk]) (fun h ↦ absurd hk h)]
      simp
    · rw [Finset.sum_eq_zero fun x hx ↦ by
          have hxk : x ≠ k := fun h ↦ hk (h ▸ hx)
          simp [hxk]]
      have hkt : k ∈ (Set.Iic t)ᶜ := by
        simp only [Finset.mem_range, not_lt] at hk
        simpa [Set.mem_Iic] using hk
      exact measure_mono_null (Set.singleton_subset_iff.mpr hkt)
        (binomialMixtureMeasure_compl_Iic_eq_zero t pMinus)
  have hdiff : ∀ x : ℕ, μ.real {x} - ν.real {x} = 2 * Δ * binomialMixtureOp t g x := by
    intro x
    rw [binomialMixtureMeasure_real_singleton t x hpPlus_cd.continuousOn hpPlus_nn,
      binomialMixtureMeasure_real_singleton t x hpMinus_cd.continuousOn hpMinus_nn,
      binomialMixtureOp_def, binomialMixtureOp_def,
      binomialMixtureOp_def]
    have hc : ContinuousOn (fun q : ℝ ↦ (bernsteinPolynomial ℝ t x).eval q) (Set.uIcc 0 1) :=
      (bernsteinPolynomial ℝ t x).continuous.continuousOn
    have hI1 : IntervalIntegrable (fun q ↦ (bernsteinPolynomial ℝ t x).eval q * pPlus q)
        volume 0 1 :=
      (hpPlus_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one).continuousOn_mul hc
    have hI2 : IntervalIntegrable (fun q ↦ (bernsteinPolynomial ℝ t x).eval q * pMinus q)
        volume 0 1 :=
      (hpMinus_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one).continuousOn_mul hc
    rw [← intervalIntegral.integral_sub hI1 hI2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hq
    obtain ⟨h1, h2⟩ := hp_eq q hq
    rw [h1, h2]
    ring
  have hchi_eq : InformationTheory.chiSqDiv μ ν =
      ENNReal.ofReal (∑ x ∈ Finset.range (t + 1),
        (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x}) := by
    rw [InformationTheory.chiSqDiv_of_ac hμν]
    nth_rw 1 [hν_eq]
    rw [lintegral_finsetSum_measure]
    have hterm : ∀ x ∈ Finset.range (t + 1),
        ∫⁻ y, ENNReal.ofReal (((μ.rnDeriv ν y).toReal - 1) ^ 2) ∂(ν {x} • Measure.dirac x) =
          ENNReal.ofReal ((μ.real {x} - ν.real {x}) ^ 2 / ν.real {x}) := fun x hx ↦ by
      have hxt : x ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [lintegral_smul_measure, lintegral_dirac,
        Measure.rnDeriv_eq_measure_singleton_div (hν_ne x hxt) (measure_ne_top ν {x}),
        ENNReal.toReal_div, ← measureReal_def, ← measureReal_def,
        ← ENNReal.ofReal_toReal (measure_ne_top ν {x}), ← measureReal_def, smul_eq_mul,
        ← ENNReal.ofReal_mul measureReal_nonneg]
      congr 1
      have hne : ν.real {x} ≠ 0 := (hν_pos x hxt).ne'
      field_simp [hne]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun x hx ↦
      div_nonneg (sq_nonneg _) (hν_pos x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))).le]
  rw [hchi_eq, integral_mul_bernsteinDurrmeyerOp t g
    (hg_cont.intervalIntegrable_of_Icc zero_le_one)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ x ∈ Finset.range (t + 1), (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x}
      ≤ ∑ x ∈ Finset.range (t + 1),
          (4 * Δ ^ 2 / c₀) * (((t : ℝ) + 1) * (binomialMixtureOp t g x *
            binomialMixtureOp t g x)) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hxt : x ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        rw [hdiff x]
        have hnum : (2 * Δ * binomialMixtureOp t g x) ^ 2 =
            4 * Δ ^ 2 * (binomialMixtureOp t g x) ^ 2 := by ring
        rw [hnum]
        have hinv : (ν.real {x})⁻¹ ≤ (c₀ / ((t : ℝ) + 1))⁻¹ :=
          inv_anti₀ (div_pos hc₀ (by positivity)) (hν_ge x hxt)
        have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
        rw [div_eq_mul_inv]
        refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq ?_
        rw [sq]
        field_simp [hc₀.ne', ht1]
    _ = (4 * Δ ^ 2 / c₀) * (((t : ℝ) + 1) * ∑ x ∈ Finset.range (t + 1),
          binomialMixtureOp t g x * binomialMixtureOp t g x) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- **Le Cam / Bretagnolle–Huber chi-squared minimax lower bound**: if `pPlus, pMinus` belong to
`holderDensityClass s L pMax` with separation `2 * Δ ≤ |pPlus u - pMinus u|` at `u ∈ [0, 1]`, and
the summed coordinate $\chi^2$-divergence is at most `ENNReal.ofReal α` (`0 ≤ α`), then
`(1 / 4) * Δ * exp (-α) ≤ minimaxRiskHet n t s L pMax u`. -/
theorem minimaxRiskHet_ge_of_two_hypotheses_chiSq {n : ℕ} (t : Fin n → ℕ)
    {s L pMax u Δ α : ℝ} {pPlus pMinus : ℝ → ℝ}
    (hpPlus : pPlus ∈ holderDensityClass s L pMax)
    (hpMinus : pMinus ∈ holderDensityClass s L pMax)
    (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hΔ : 0 ≤ Δ) (hsep : 2 * Δ ≤ |pPlus u - pMinus u|)
    (hα : 0 ≤ α)
    (hchi : ∑ i : Fin n, InformationTheory.chiSqDiv
        (binomialMixtureMeasure (t i) pPlus) (binomialMixtureMeasure (t i) pMinus) ≤
        ENNReal.ofReal α) :
    (1 / 4 : ℝ) * Δ * Real.exp (-α) ≤ minimaxRiskHet n t s L pMax u := by
  have hP_coord : ∀ i : Fin n,
      IsProbabilityMeasure (binomialMixtureMeasure (t i) pPlus) ∧
      IsProbabilityMeasure (binomialMixtureMeasure (t i) pMinus) := fun i ↦
    ⟨isProbabilityMeasure_binomialMixtureMeasure (t i) hpPlus,
      isProbabilityMeasure_binomialMixtureMeasure (t i) hpMinus⟩
  have := fun i ↦ (hP_coord i).1
  have := fun i ↦ (hP_coord i).2
  let PPlus := binomialSampleMeasure t pPlus
  let PMinus := binomialSampleMeasure t pMinus
  have := isProbabilityMeasure_binomialSampleMeasure t hpPlus
  have := isProbabilityMeasure_binomialSampleMeasure t hpMinus
  have hkl_coord : ∀ i : Fin n,
      InformationTheory.klDiv
        (binomialMixtureMeasure (t i) pPlus) (binomialMixtureMeasure (t i) pMinus) ≠ ∞ :=
    fun i ↦ by
      have hle := (InformationTheory.klDiv_le_chiSqDiv _ _).trans
        ((Finset.single_le_sum (f := fun j ↦ InformationTheory.chiSqDiv
          (binomialMixtureMeasure (t j) pPlus) (binomialMixtureMeasure (t j) pMinus))
          (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans hchi)
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hkl_fin : InformationTheory.klDiv PPlus PMinus ≠ ∞ := by
    change InformationTheory.klDiv (binomialSampleMeasure t pPlus)
      (binomialSampleMeasure t pMinus) ≠ ∞
    rw [binomialSampleMeasure_def, binomialSampleMeasure_def,
      InformationTheory.klDiv_pi_ne_top_iff]
    exact hkl_coord
  have hkl_le : (InformationTheory.klDiv PPlus PMinus).toReal ≤ α := by
    have hsum_eq : (InformationTheory.klDiv PPlus PMinus).toReal =
        ∑ i : Fin n, (InformationTheory.klDiv
          (binomialMixtureMeasure (t i) pPlus) (binomialMixtureMeasure (t i) pMinus)).toReal := by
      change (InformationTheory.klDiv (binomialSampleMeasure t pPlus)
        (binomialSampleMeasure t pMinus)).toReal = _
      rw [binomialSampleMeasure_def, binomialSampleMeasure_def]
      exact InformationTheory.toReal_klDiv_pi_eq_sum hkl_coord
    have hchi_fin : ∀ i : Fin n, InformationTheory.chiSqDiv
        (binomialMixtureMeasure (t i) pPlus) (binomialMixtureMeasure (t i) pMinus) ≠ ∞ :=
      fun i ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans hchi)
    have hsum_le : ∑ i : Fin n, (InformationTheory.klDiv
        (binomialMixtureMeasure (t i) pPlus) (binomialMixtureMeasure (t i) pMinus)).toReal ≤
        ∑ i : Fin n, (InformationTheory.chiSqDiv
          (binomialMixtureMeasure (t i) pPlus) (binomialMixtureMeasure (t i) pMinus)).toReal :=
      Finset.sum_le_sum fun i _ ↦
        ENNReal.toReal_mono (hchi_fin i) (InformationTheory.klDiv_le_chiSqDiv _ _)
    have hchi_real : (∑ i : Fin n, (InformationTheory.chiSqDiv
        (binomialMixtureMeasure (t i) pPlus) (binomialMixtureMeasure (t i) pMinus)).toReal) ≤
        α := by
      rw [← ENNReal.toReal_sum fun i _ ↦ hchi_fin i, ← ENNReal.toReal_ofReal hα]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hchi
    exact hsum_eq ▸ hsum_le.trans hchi_real
  refine le_csInf ⟨worstCaseRisk t s L pMax u (fun _ ↦ 0), ⟨fun _ ↦ 0, measurable_const, rfl⟩⟩ ?_
  rintro _ ⟨pHat, hpHat, rfl⟩
  have hsep_dist : 2 * Δ ≤ dist (pMinus u) (pPlus u) := by
    rw [Real.dist_eq, abs_sub_comm]; exact hsep
  have hmeas_evt : MeasurableSet {x : Fin n → ℕ | Δ ≤ dist (pHat x) (pMinus u)} :=
    measurableSet_le measurable_const (hpHat.dist measurable_const)
  have hbh := ProbabilityTheory.two_hypotheses_bretagnolleHuber_lower_bound
    PMinus PPlus hsep_dist hkl_fin pHat hmeas_evt
  have hexp : Real.exp (-α) ≤ Real.exp (-(InformationTheory.klDiv PPlus PMinus).toReal) :=
    Real.exp_le_exp.mpr (neg_le_neg hkl_le)
  have hbh_alpha : (1 / 4 : ℝ) * Real.exp (-α) ≤
      max (PMinus.real {x | Δ ≤ |pHat x - pMinus u|})
        (PPlus.real {x | Δ ≤ |pHat x - pPlus u|}) := by
    simp only [Real.dist_eq] at hbh
    exact (mul_le_mul_of_nonneg_left hexp (by norm_num)).trans hbh
  have hmarkov_minus : Δ * PMinus.real {x | Δ ≤ |pHat x - pMinus u|} ≤
      pointwiseRisk t pHat pMinus u :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      (integrable_of_binomialSampleMeasure t hpMinus
        (continuous_abs.measurable.comp (hpHat.sub measurable_const))) Δ
  have hmarkov_plus : Δ * PPlus.real {x | Δ ≤ |pHat x - pPlus u|} ≤
      pointwiseRisk t pHat pPlus u :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      (integrable_of_binomialSampleMeasure t hpPlus
        (continuous_abs.measurable.comp (hpHat.sub measurable_const))) Δ
  calc (1 / 4 : ℝ) * Δ * Real.exp (-α)
      = Δ * ((1 / 4 : ℝ) * Real.exp (-α)) := by ring
    _ ≤ Δ * max (PMinus.real {x | Δ ≤ |pHat x - pMinus u|})
          (PPlus.real {x | Δ ≤ |pHat x - pPlus u|}) := mul_le_mul_of_nonneg_left hbh_alpha hΔ
    _ = max (Δ * PMinus.real {x | Δ ≤ |pHat x - pMinus u|})
          (Δ * PPlus.real {x | Δ ≤ |pHat x - pPlus u|}) := mul_max_of_nonneg _ _ hΔ
    _ ≤ max (pointwiseRisk t pHat pMinus u) (pointwiseRisk t pHat pPlus u) :=
        max_le_max hmarkov_minus hmarkov_plus
    _ ≤ worstCaseRisk t s L pMax u pHat :=
        max_le (pointwiseRisk_le_worstCaseRisk t hu pHat hpMinus)
          (pointwiseRisk_le_worstCaseRisk t hu pHat hpPlus)

/-- Homogeneous-trial specialization of `minimaxRiskHet_ge_of_two_hypotheses_chiSq`. -/
theorem minimaxRisk_ge_of_two_hypotheses_chiSq (n t : ℕ) {s L pMax u Δ α : ℝ}
    {pPlus pMinus : ℝ → ℝ}
    (hpPlus : pPlus ∈ holderDensityClass s L pMax)
    (hpMinus : pMinus ∈ holderDensityClass s L pMax)
    (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hΔ : 0 ≤ Δ) (hsep : 2 * Δ ≤ |pPlus u - pMinus u|)
    (hα : 0 ≤ α)
    (hchi : (n : ℝ≥0∞) * InformationTheory.chiSqDiv
        (binomialMixtureMeasure t pPlus) (binomialMixtureMeasure t pMinus) ≤
        ENNReal.ofReal α) :
    (1 / 4 : ℝ) * Δ * Real.exp (-α) ≤ minimaxRisk n t s L pMax u := by
  rw [minimaxRisk_def]
  refine minimaxRiskHet_ge_of_two_hypotheses_chiSq (fun _ ↦ t) hpPlus hpMinus hu hΔ hsep hα ?_
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hchi

/-- If a zero-mean continuous perturbation `g` is annihilated by `binomialMixtureOp t`,
then `pPlus = 1 + Δ * g` and `pMinus = 1 - Δ * g` induce identical binomial mixture laws. -/
theorem binomialMixtureMeasure_eq_of_perturbation_zero (t : ℕ) {Δ : ℝ}
    {pPlus pMinus g : ℝ → ℝ}
    (hpPlus_cont : ContinuousOn pPlus (Set.Icc 0 1))
    (hpPlus_nn : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pPlus q)
    (hpMinus_cont : ContinuousOn pMinus (Set.Icc 0 1))
    (hpMinus_nn : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pMinus q)
    (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hp_eq : ∀ q ∈ Set.Icc (0 : ℝ) 1, pPlus q = 1 + Δ * g q ∧ pMinus q = 1 - Δ * g q)
    (hg_zero : ∀ x, binomialMixtureOp t g x = 0) :
    binomialMixtureMeasure t pPlus = binomialMixtureMeasure t pMinus := by
  have := isFiniteMeasure_binomialMixtureMeasure_of_continuousOn t hpPlus_cont hpPlus_nn
  have := isFiniteMeasure_binomialMixtureMeasure_of_continuousOn t hpMinus_cont hpMinus_nn
  refine Measure.ext_of_measureReal_singleton fun x ↦ ?_
  rw [binomialMixtureMeasure_real_singleton t x hpPlus_cont hpPlus_nn,
    binomialMixtureMeasure_real_singleton t x hpMinus_cont hpMinus_nn]
  have h1 : binomialMixtureOp t pPlus x =
      binomialMixtureOp t (fun _ ↦ 1) x + Δ * binomialMixtureOp t g x := by
    rw [binomialMixtureOp_def, binomialMixtureOp_def,
      binomialMixtureOp_def]
    have hc : ContinuousOn (fun q : ℝ ↦ (bernsteinPolynomial ℝ t x).eval q) (Set.uIcc 0 1) :=
      (bernsteinPolynomial ℝ t x).continuous.continuousOn
    have hIg : IntervalIntegrable (fun q ↦ (bernsteinPolynomial ℝ t x).eval q * g q)
        volume 0 1 :=
      (hg_cont.intervalIntegrable_of_Icc zero_le_one).continuousOn_mul hc
    rw [← intervalIntegral.integral_const_mul,
      show (∫ q in (0 : ℝ)..1, (bernsteinPolynomial ℝ t x).eval q * 1) =
        ∫ q in (0 : ℝ)..1, (bernsteinPolynomial ℝ t x).eval q by simp,
      ← intervalIntegral.integral_add ((bernsteinPolynomial ℝ t x).continuous.intervalIntegrable
        0 1) (hIg.const_mul Δ)]
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hq
    rw [(hp_eq q hq).1]
    ring
  have h2 : binomialMixtureOp t pMinus x =
      binomialMixtureOp t (fun _ ↦ 1) x - Δ * binomialMixtureOp t g x := by
    rw [binomialMixtureOp_def, binomialMixtureOp_def,
      binomialMixtureOp_def]
    have hc : ContinuousOn (fun q : ℝ ↦ (bernsteinPolynomial ℝ t x).eval q) (Set.uIcc 0 1) :=
      (bernsteinPolynomial ℝ t x).continuous.continuousOn
    have hIg : IntervalIntegrable (fun q ↦ (bernsteinPolynomial ℝ t x).eval q * g q)
        volume 0 1 :=
      (hg_cont.intervalIntegrable_of_Icc zero_le_one).continuousOn_mul hc
    rw [← intervalIntegral.integral_const_mul,
      show (∫ q in (0 : ℝ)..1, (bernsteinPolynomial ℝ t x).eval q * 1) =
        ∫ q in (0 : ℝ)..1, (bernsteinPolynomial ℝ t x).eval q by simp,
      ← intervalIntegral.integral_sub ((bernsteinPolynomial ℝ t x).continuous.intervalIntegrable
        0 1) (hIg.const_mul Δ)]
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hq
    rw [(hp_eq q hq).2]
    ring
  rw [h1, h2, hg_zero x, mul_zero, add_zero, sub_zero]

/-- **Indistinguishable-law minimax lower bound**: if `pPlus, pMinus ∈ holderDensityClass s L pMax`
satisfy `2 * Δ ≤ |pPlus u - pMinus u|` at `u ∈ [0, 1]` and induce the exact same marginal law
`binomialMixtureMeasure (t i) pPlus = binomialMixtureMeasure (t i) pMinus` for every `i`, then
`Δ ≤ minimaxRiskHet n t s L pMax u`. -/
theorem minimaxRiskHet_ge_of_eq_laws {n : ℕ} (t : Fin n → ℕ)
    {s L pMax u Δ : ℝ} {pPlus pMinus : ℝ → ℝ}
    (hpPlus : pPlus ∈ holderDensityClass s L pMax)
    (hpMinus : pMinus ∈ holderDensityClass s L pMax)
    (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hsep : 2 * Δ ≤ |pPlus u - pMinus u|)
    (heq : ∀ i : Fin n,
      binomialMixtureMeasure (t i) pPlus = binomialMixtureMeasure (t i) pMinus) :
    Δ ≤ minimaxRiskHet n t s L pMax u := by
  have hsample : binomialSampleMeasure t pPlus = binomialSampleMeasure t pMinus := by
    rw [binomialSampleMeasure_def, binomialSampleMeasure_def]
    exact congrArg Measure.pi (funext heq)
  have := isProbabilityMeasure_binomialSampleMeasure t hpPlus
  refine le_csInf ⟨worstCaseRisk t s L pMax u (fun _ ↦ 0), ⟨fun _ ↦ 0, measurable_const, rfl⟩⟩ ?_
  rintro _ ⟨pHat, hpHat, rfl⟩
  have hintPlus : Integrable (fun x ↦ |pHat x - pPlus u|) (binomialSampleMeasure t pPlus) :=
    integrable_of_binomialSampleMeasure t hpPlus
      (continuous_abs.measurable.comp (hpHat.sub measurable_const))
  have hintMinus : Integrable (fun x ↦ |pHat x - pMinus u|) (binomialSampleMeasure t pPlus) := by
    rw [hsample]
    exact integrable_of_binomialSampleMeasure t hpMinus
      (continuous_abs.measurable.comp (hpHat.sub measurable_const))
  have hsum : 2 * Δ ≤ pointwiseRisk t pHat pPlus u + pointwiseRisk t pHat pMinus u := by
    rw [pointwiseRisk_def, pointwiseRisk_def, ← hsample, ← integral_add hintPlus hintMinus]
    calc 2 * Δ
        = ∫ _, 2 * Δ ∂binomialSampleMeasure t pPlus := by simp
      _ ≤ ∫ x, (|pHat x - pPlus u| + |pHat x - pMinus u|) ∂binomialSampleMeasure t pPlus := by
          refine integral_mono (integrable_const _) (hintPlus.add hintMinus) fun x ↦ ?_
          have htri : |pPlus u - pMinus u| ≤ |pHat x - pPlus u| + |pHat x - pMinus u| := by
            rw [abs_sub_comm (pHat x) (pPlus u)]
            exact (abs_sub_le (pPlus u) (pHat x) (pMinus u))
          exact hsep.trans htri
  have hmax : Δ ≤ max (pointwiseRisk t pHat pPlus u) (pointwiseRisk t pHat pMinus u) := by
    linarith [le_max_left (pointwiseRisk t pHat pPlus u) (pointwiseRisk t pHat pMinus u),
      le_max_right (pointwiseRisk t pHat pPlus u) (pointwiseRisk t pHat pMinus u)]
  exact hmax.trans (max_le (pointwiseRisk_le_worstCaseRisk t hu pHat hpPlus)
    (pointwiseRisk_le_worstCaseRisk t hu pHat hpMinus))

/-- Homogeneous-trial specialization of `minimaxRiskHet_ge_of_eq_laws`. -/
theorem minimaxRisk_ge_of_eq_laws (n t : ℕ) {s L pMax u Δ : ℝ} {pPlus pMinus : ℝ → ℝ}
    (hpPlus : pPlus ∈ holderDensityClass s L pMax)
    (hpMinus : pMinus ∈ holderDensityClass s L pMax)
    (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hsep : 2 * Δ ≤ |pPlus u - pMinus u|)
    (heq : binomialMixtureMeasure t pPlus = binomialMixtureMeasure t pMinus) :
    Δ ≤ minimaxRisk n t s L pMax u := by
  rw [minimaxRisk_def]
  exact minimaxRiskHet_ge_of_eq_laws (fun _ ↦ t) hpPlus hpMinus hu hsep fun _ ↦ heq

end LeCamReductions

end Papers.arxiv_2610_04135
