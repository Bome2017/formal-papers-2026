module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sing-Yun Wu, Sheng Yun Wu, I-Min Chiang,
   Tai-Yue Li, "Rank-Refined Quantum-Behaved Particle Swarm Optimization for Quantum Molecular
   Generation", arXiv:2607.10284, https://arxiv.org/abs/2607.10284. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Papers.arxiv_2607_10284.Defs
public import Papers.arxiv_2607_10284.QMGObjective
public import Papers.arxiv_2607_10284.RankRefinedMeanBest
public import Papers.arxiv_2607_10284.RefinementAndClipping

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Probabilistic Law, Moments, Tails, and Contraction Regimes of QPSO Updates

This module derives the exact probability laws and statistical properties of the QPSO local
attractor (Eq. (7)) and particle update rule (Eq. (8)) from Sing-Yun Wu, Sheng Yun Wu,
I-Min Chiang, and Tai-Yue Li, *Rank-Refined Quantum-Behaved Particle Swarm Optimization for
Quantum Molecular Generation* (`arXiv:2607.10284`, `main.tex`,
Section 3.3, lines 121–146), together with concrete non-degenerate 9-heavy-atom benchmark
witnesses (`D = 134`, `M = 64` and `M = 128`). All results hold unconditionally under standard
Lean axioms.

## Main definitions

* `localAttractorCoord`: scalar coordinate form `φ * p + (1 - φ) * g` of Eq. (7).
* `qpsoNoiseMeasure`: joint probability law `rademacherMeasure.prod (uniformMeasure 0 1)` of
  independent uniform sign `b ∈ {-1, +1}` and uniform step `r ~ U(0, 1)` in Eq. (8).

## Main results

* `localAttractor_mem_box`, `localAttractor_dist_le`, `localAttractorCoord_law_of_lt`,
  `localAttractorCoord_expectation`, `localAttractorCoord_variance`: convex geometry and
  exact uniform law, mean `(p + g) / 2`, and variance `(p - g)^2 / 12` of Eq. (7).
* `uniformMeasure_map_log_inv`: exact inverse-transform pushforward
  `(uniformMeasure 0 1).map (fun r ↦ log (1 / r)) = expMeasure 1`.
* `qpsoStepCoord_law_eq_laplace`, `qpsoStepCoord_law_eq_dirac`: exact Laplace transition law
  `laplaceMeasure a (α * |m - x|)` of Eq. (8) (and `dirac a` in the degenerate case).
* `qpsoStepCoord_expectation`, `qpsoStepCoord_variance`, `qpsoStepCoord_abs_moment`,
  `qpsoStepCoord_expected_abs_dev`, `qpsoStepCoord_two_sided_tail`, `qpsoStepCoord_charFun`:
  exact unbiasedness, variance `2 α^2 (m - x)^2`, `n`-th absolute central moments
  `n! (α |m - x|)^n`, exponential two-sided tail decay, and characteristic function of Eq. (8).
* `qpsoStep_log_lyapunov`, `qpsoStep_log_lyapunov_neg_iff`,
  `paper_alpha_schedule_contraction_regimes`: exact log-Lyapunov exponent `log α - γ`,
  exact threshold `α < exp γ`, and verification of the paper's schedule `α ∈ [0.3, 1.2]`.
* `benchmark_nine_heavy_atom_witness`: unconditional non-degenerate joint-hypothesis witness
  at the 9-heavy-atom benchmark (`D = 134`, `M = 64` convex and `M = 128` extrapolative).
-/

public section

namespace Papers.arxiv_2607_10284

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Local Attractor Geometry and Law (Section 3.3, Eq. 7) -/

/-- Single-coordinate local attractor `φ * p + (1 - φ) * g` (`main.tex`, Eq. (7)). -/
def localAttractorCoord (p g φ : ℝ) : ℝ :=
  φ * p + (1 - φ) * g

/-- Definitional equation for `localAttractorCoord`. -/
theorem localAttractorCoord_eq (p g φ : ℝ) :
    localAttractorCoord p g φ = φ * p + (1 - φ) * g := by
  unfold localAttractorCoord
  rfl

/-- Box invariance of the local attractor `a_i^t`: if `p, g ∈ B` and `φ ∈ [0, 1]^D`, then
`localAttractor φ p g ∈ B` (`main.tex`, Eq. (7)). -/
theorem localAttractor_mem_box {D : ℕ} (B : ParamBox D) {φ p g : EuclideanSpace ℝ (Fin D)}
    (hφ : ∀ d : Fin D, φ d ∈ Set.Icc (0 : ℝ) 1) (hp : B.mem p) (hg : B.mem g) :
    B.mem (localAttractor φ p g) := by
  rw [ParamBox.mem_iff] at hp hg ⊢
  intro d
  rw [localAttractor_apply]
  have hφd := hφ d
  have hpd := hp d
  have hgd := hg d
  constructor <;> nlinarith [hφd.1, hφd.2, hpd.1, hpd.2, hgd.1, hgd.2]

/-- Contraction toward `g`: for `φ ∈ [0, 1]^D`, `‖localAttractor φ p g - g‖ ≤ ‖p - g‖`. -/
theorem localAttractor_dist_le {D : ℕ} {φ p g : EuclideanSpace ℝ (Fin D)}
    (hφ : ∀ d : Fin D, φ d ∈ Set.Icc (0 : ℝ) 1) :
    ‖localAttractor φ p g - g‖ ≤ ‖p - g‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hcoord : (localAttractor φ p g - g) d = φ d * (p - g) d := by
    change localAttractor φ p g d - g d = φ d * (p d - g d)
    rw [localAttractor_apply]
    ring
  rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  have hφd := hφ d
  have hsq : |φ d| ^ 2 ≤ 1 := by
    rw [abs_of_nonneg hφd.1]
    nlinarith [hφd.1, hφd.2]
  nlinarith [sq_nonneg |(p - g) d|]

/-- Exact distribution of the local attractor coordinate when `g < p` and `φ ~ U(0, 1)`:
`localAttractorCoord p g φ ~ U(g, p)` (`main.tex`, Eq. (7)). -/
theorem localAttractorCoord_law_of_lt {p g : ℝ} (hgp : g < p) :
    (TauCeti.Probability.uniformMeasure 0 1).map (localAttractorCoord p g) =
      TauCeti.Probability.uniformMeasure g p := by
  have hfun : localAttractorCoord p g = fun φ : ℝ ↦ g + (p - g) * φ := by
    funext φ
    rw [localAttractorCoord_eq]
    ring
  rw [hfun]
  exact TauCeti.Probability.map_uniformMeasure_affine hgp

/-- Exact expectation of the local attractor coordinate under `φ ~ U(0, 1)`:
`𝔼[φ * p + (1 - φ) * g] = (p + g) / 2` (`main.tex`, Eq. (7)). -/
theorem localAttractorCoord_expectation (p g : ℝ) :
    ∫ φ, localAttractorCoord p g φ ∂TauCeti.Probability.uniformMeasure 0 1 = (p + g) / 2 := by
  have hfun : (fun φ : ℝ ↦ localAttractorCoord p g φ) = fun φ ↦ g + (p - g) * φ := by
    funext φ
    rw [localAttractorCoord_eq]
    ring
  rw [hfun]
  have hint_id : Integrable (fun φ : ℝ ↦ φ) (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.integrable_uniformMeasure
      (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [integral_add (integrable_const g) (hint_id.const_mul (p - g)), integral_const,
    integral_const_mul]
  have hprob : (TauCeti.Probability.uniformMeasure 0 1).real Set.univ = 1 := by
    simp [Measure.real]
  have hid : ∫ φ : ℝ, φ ∂TauCeti.Probability.uniformMeasure 0 1 = (0 + 1) / 2 :=
    TauCeti.Probability.integral_id_uniformMeasure zero_lt_one
  rw [hprob, one_smul, hid]
  ring

/-- Exact variance of the local attractor coordinate under `φ ~ U(0, 1)`:
`Var(φ * p + (1 - φ) * g) = (p - g)^2 / 12` (`main.tex`, Eq. (7)). -/
theorem localAttractorCoord_variance (p g : ℝ) :
    variance (localAttractorCoord p g) (TauCeti.Probability.uniformMeasure 0 1) =
      (p - g) ^ 2 / 12 := by
  have hfun : localAttractorCoord p g = fun φ : ℝ ↦ g + (p - g) * φ := by
    funext φ
    rw [localAttractorCoord_eq]
    ring
  rw [hfun]
  have hmeas : AEStronglyMeasurable (fun φ : ℝ ↦ (p - g) * φ)
      (TauCeti.Probability.uniformMeasure 0 1) :=
    (measurable_const.mul measurable_id).aestronglyMeasurable
  rw [variance_const_add hmeas g]
  have hmul : variance (fun φ : ℝ ↦ (p - g) * φ) (TauCeti.Probability.uniformMeasure 0 1) =
      (p - g) ^ 2 * variance id (TauCeti.Probability.uniformMeasure 0 1) :=
    variance_const_mul (p - g) id (TauCeti.Probability.uniformMeasure 0 1)
  rw [hmul, TauCeti.Probability.variance_id_uniformMeasure zero_lt_one]
  ring

/-! ### Exact Inverse-Transform Law: `r ~ U(0, 1) ↦ ln(1 / r) ~ Exp(1)` -/

/-- Joint coordinate noise measure `(b, r) ~ Rademacher ⊗ Uniform(0, 1)` for Eq. (8)
(`main.tex`, Section 3.3, lines 132–146). -/
noncomputable def qpsoNoiseMeasure : Measure (ℝ × ℝ) :=
  TauCeti.Probability.rademacherMeasure.prod (TauCeti.Probability.uniformMeasure 0 1)

/-- Definitional equation for `qpsoNoiseMeasure`. -/
theorem qpsoNoiseMeasure_eq :
    qpsoNoiseMeasure =
      TauCeti.Probability.rademacherMeasure.prod (TauCeti.Probability.uniformMeasure 0 1) := by
  unfold qpsoNoiseMeasure
  rfl

/-- `qpsoNoiseMeasure` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureQpsoNoiseMeasure : IsProbabilityMeasure qpsoNoiseMeasure := by
  rw [qpsoNoiseMeasure_eq]
  infer_instance

private lemma uniformMeasure_zero_one_apply (s : Set ℝ) :
    TauCeti.Probability.uniformMeasure 0 1 s = volume (s ∩ Set.Ioc (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  simp

private lemma uniformMeasure_log_inv_le (t : ℝ) :
    TauCeti.Probability.uniformMeasure 0 1 {r : ℝ | Real.log (1 / r) ≤ t} =
      if 0 ≤ t then ENNReal.ofReal (1 - Real.exp (-t)) else 0 := by
  rw [uniformMeasure_zero_one_apply]
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]
    have hset : {r : ℝ | Real.log (1 / r) ≤ t} ∩ Set.Ioc (0 : ℝ) 1 =
        Set.Icc (Real.exp (-t)) 1 := by
      ext r
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_Icc, one_div, Real.log_inv]
      constructor
      · rintro ⟨hlog, hr0, hr1⟩
        refine ⟨?_, hr1⟩
        rw [← Real.exp_log hr0]
        exact Real.exp_le_exp.mpr (by linarith)
      · rintro ⟨hexp, hr1⟩
        have hr0 : 0 < r := lt_of_lt_of_le (Real.exp_pos (-t)) hexp
        refine ⟨?_, hr0, hr1⟩
        have hle : -t ≤ Real.log r := (Real.le_log_iff_exp_le hr0).mpr hexp
        linarith
    rw [hset, Real.volume_Icc]
  · simp only [ht, ↓reduceIte]
    have htlt : t < 0 := lt_of_not_ge ht
    have hset : {r : ℝ | Real.log (1 / r) ≤ t} ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
      ext r
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false, not_and,
        one_div, Real.log_inv]
      intro hlog hr0 hr1
      have hlog_nonpos : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
      linarith
    rw [hset, measure_empty]

private lemma uniformMeasure_neg_log_inv_le (t : ℝ) :
    TauCeti.Probability.uniformMeasure 0 1 {r : ℝ | -Real.log (1 / r) ≤ t} =
      if t < 0 then ENNReal.ofReal (Real.exp t) else 1 := by
  rw [uniformMeasure_zero_one_apply]
  by_cases ht : t < 0
  · simp only [ht, ↓reduceIte]
    have hexp_lt : Real.exp t < 1 := Real.exp_lt_one_iff.mpr ht
    have hset : {r : ℝ | -Real.log (1 / r) ≤ t} ∩ Set.Ioc (0 : ℝ) 1 =
        Set.Ioc 0 (Real.exp t) := by
      ext r
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, one_div, Real.log_inv, neg_neg]
      constructor
      · rintro ⟨hlog, hr0, _⟩
        exact ⟨hr0, (Real.log_le_iff_le_exp hr0).mp hlog⟩
      · rintro ⟨hr0, hrexp⟩
        exact ⟨(Real.log_le_iff_le_exp hr0).mpr hrexp, hr0, le_trans hrexp hexp_lt.le⟩
    rw [hset, Real.volume_Ioc, sub_zero]
  · simp only [ht, ↓reduceIte]
    have hge : 0 ≤ t := le_of_not_gt ht
    have hset : {r : ℝ | -Real.log (1 / r) ≤ t} ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 := by
      ext r
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, one_div, Real.log_inv, neg_neg,
        and_iff_right_iff_imp]
      rintro ⟨hr0, hr1⟩
      exact le_trans (Real.log_nonpos hr0.le hr1) hge
    rw [hset, Real.volume_Ioc]
    simp

/-- Exact inverse-transform law: pushing `U(0, 1)` forward by `r ↦ ln(1 / r)` produces the
standard unit-rate exponential distribution `Exp(1)` (`main.tex`, Eq. (8)). -/
theorem uniformMeasure_map_log_inv :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun r : ℝ ↦ Real.log (1 / r)) =
      ProbabilityTheory.expMeasure 1 := by
  let f : ℝ → ℝ := fun r ↦ Real.log (1 / r)
  have hf : Measurable f := Real.measurable_log.comp (measurable_const.div measurable_id)
  have : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  rw [ProbabilityTheory.cdf_eq_real, Measure.real, Measure.map_apply hf measurableSet_Iic,
    ProbabilityTheory.cdf_expMeasure_eq one_pos]
  have hpre : f ⁻¹' Set.Iic x = {r : ℝ | Real.log (1 / r) ≤ x} := rfl
  rw [hpre, uniformMeasure_log_inv_le]
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte, one_mul]
    rw [ENNReal.toReal_ofReal]
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · simp [hx]

/-! ### Exact Laplace Transition Law of QPSO Coordinate Update (Section 3.3, Eq. 8) -/

/-- Exact Laplace transition law for the QPSO coordinate update Eq. (8) (`main.tex`, Section 3.3,
lines 132–146): for `α > 0` and `m ≠ x`, sampling `b ~ Rademacher` and `r ~ U(0, 1)` independently
gives `a + b * α * |m - x| * ln(1 / r) ~ Laplace(a, α * |m - x|)`. -/
theorem qpsoStepCoord_law_eq_laplace (a x m : ℝ) {α : ℝ} (hα : 0 < α) (hmx : m ≠ x) :
    qpsoNoiseMeasure.map (fun p : ℝ × ℝ ↦ qpsoStepCoord a x m α p.1 p.2) =
      TauCeti.Probability.laplaceMeasure a (α * |m - x|) := by
  let L : ℝ := α * |m - x|
  have hL : 0 < L := mul_pos hα (abs_pos.mpr (sub_ne_zero.mpr hmx))
  let g : ℝ × ℝ → ℝ := fun p ↦ qpsoStepCoord a x m α p.1 p.2
  have hg : Measurable g := by
    have hfun : g = fun p : ℝ × ℝ ↦ a + p.1 * (α * |m - x| * Real.log (1 / p.2)) := by
      funext p
      exact qpsoStepCoord_eq a x m α p.1 p.2
    rw [hfun]
    exact measurable_const.add
      (measurable_fst.mul (measurable_const.mul
        (Real.measurable_log.comp (measurable_const.div measurable_snd))))
  have : IsProbabilityMeasure (qpsoNoiseMeasure.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure a L) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hL a
  refine Measure.eq_of_cdf _ _ ?_
  ext y
  rw [ProbabilityTheory.cdf_eq_real, Measure.real, Measure.map_apply hg measurableSet_Iic,
    TauCeti.Probability.cdf_laplaceMeasure_eq hL a y]
  have hmeas_pre : MeasurableSet (g ⁻¹' Set.Iic y) := hg measurableSet_Iic
  rw [qpsoNoiseMeasure_eq, Measure.prod_apply hmeas_pre, TauCeti.Probability.rademacherMeasure_eq]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  have hleft_set : Prod.mk (-1 : ℝ) ⁻¹' (g ⁻¹' Set.Iic y) =
      {r : ℝ | -Real.log (1 / r) ≤ (y - a) / L} := by
    ext r
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, g, qpsoStepCoord_eq]
    constructor
    · intro h
      have h1 : -L * Real.log (1 / r) ≤ y - a := by linarith
      rw [le_div_iff₀ hL]
      linarith
    · intro h
      rw [le_div_iff₀ hL] at h
      linarith
  have hright_set : Prod.mk (1 : ℝ) ⁻¹' (g ⁻¹' Set.Iic y) =
      {r : ℝ | Real.log (1 / r) ≤ (y - a) / L} := by
    ext r
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, g, qpsoStepCoord_eq]
    constructor
    · intro h
      rw [le_div_iff₀ hL]
      linarith
    · intro h
      rw [le_div_iff₀ hL] at h
      linarith
  rw [hleft_set, hright_set, uniformMeasure_neg_log_inv_le, uniformMeasure_log_inv_le]
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
    congr 1
  by_cases hya : y < a
  · have hdiv_neg : (y - a) / L < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hya) hL
    have hnot : ¬ (0 ≤ (y - a) / L) := not_le.mpr hdiv_neg
    simp only [hya, hdiv_neg, hnot, ↓reduceIte]
    change (((1 / 2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((y - a) / L)) +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * 0).toReal = Real.exp ((y - a) / L) / 2
    rw [mul_zero, add_zero, hhalf, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (Real.exp_pos _).le)]
    ring
  · have hya_ge : a ≤ y := le_of_not_gt hya
    have hdiv_nn : 0 ≤ (y - a) / L := div_nonneg (sub_nonneg.mpr hya_ge) hL.le
    have hnot : ¬ ((y - a) / L < 0) := not_lt.mpr hdiv_nn
    simp only [hya, hdiv_nn, hnot, ↓reduceIte]
    change (((1 / 2 : ℝ≥0) : ℝ≥0∞) * 1 +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 - Real.exp (-((y - a) / L)))).toReal =
      1 - Real.exp (-(y - a) / L) / 2
    rw [mul_one, hhalf, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num)]
    · have hexp_le : Real.exp (-((y - a) / L)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      rw [ENNReal.toReal_ofReal (by nlinarith)]
      have hneg : -((y - a) / L) = -(y - a) / L := by ring
      rw [hneg]
      ring
    · have hexp_le : Real.exp (-((y - a) / L)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      nlinarith

/-- Degenerate transition law: when `α = 0` or `m = x`, the QPSO update Eq. (8) collapses
deterministically to `Measure.dirac a`. -/
theorem qpsoStepCoord_law_eq_dirac (a x m α : ℝ) (hdeg : α = 0 ∨ m = x) :
    qpsoNoiseMeasure.map (fun p : ℝ × ℝ ↦ qpsoStepCoord a x m α p.1 p.2) =
      Measure.dirac a := by
  have hconst : (fun p : ℝ × ℝ ↦ qpsoStepCoord a x m α p.1 p.2) = fun _ ↦ a := by
    funext p
    rw [qpsoStepCoord_eq]
    rcases hdeg with rfl | rfl <;> simp
  rw [hconst, Measure.map_const]
  simp

/-! ### Exact Moments, Tails, Characteristic Function & Lyapunov Regimes (Eq. 8) -/

private lemma measurable_qpsoStepCoord (a x m α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ qpsoStepCoord a x m α p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ qpsoStepCoord a x m α p.1 p.2) =
      fun p : ℝ × ℝ ↦ a + p.1 * (α * |m - x| * Real.log (1 / p.2)) := by
    funext p
    exact qpsoStepCoord_eq a x m α p.1 p.2
  rw [hfun]
  exact measurable_const.add
    (measurable_fst.mul (measurable_const.mul
      (Real.measurable_log.comp (measurable_const.div measurable_snd))))

/-- Exact unbiasedness of the QPSO particle update Eq. (8): for all `α ≥ 0` and `a, x, m ∈ ℝ`,
`𝔼[x^{t+1}] = a^t` (`main.tex`, Section 3.3, Eq. (8)). -/
theorem qpsoStepCoord_expectation (a x m : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∫ p, qpsoStepCoord a x m α p.1 p.2 ∂qpsoNoiseMeasure = a := by
  by_cases hdeg : α = 0 ∨ m = x
  · have hconst : (fun p : ℝ × ℝ ↦ qpsoStepCoord a x m α p.1 p.2) = fun _ ↦ a := by
      funext p
      rw [qpsoStepCoord_eq]
      rcases hdeg with rfl | rfl <;> simp
    rw [hconst, integral_const]
    simp [Measure.real]
  · push Not at hdeg
    have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hdeg.1)
    have hL : 0 < α * |m - x| := mul_pos hαpos (abs_pos.mpr (sub_ne_zero.mpr hdeg.2))
    have hmeas : AEMeasurable (fun p : ℝ × ℝ ↦ qpsoStepCoord a x m α p.1 p.2) qpsoNoiseMeasure :=
      (measurable_qpsoStepCoord a x m α).aemeasurable
    have hpush := integral_map hmeas (measurable_id.aestronglyMeasurable)
    have hid : ∫ y, y ∂(qpsoNoiseMeasure.map (fun p : ℝ × ℝ ↦ qpsoStepCoord a x m α p.1 p.2)) =
        ∫ p, qpsoStepCoord a x m α p.1 p.2 ∂qpsoNoiseMeasure := hpush
    rw [← hid, qpsoStepCoord_law_eq_laplace a x m hαpos hdeg.2,
      TauCeti.Probability.integral_id_laplaceMeasure hL a]

/-- Exact variance of the QPSO particle update Eq. (8): for all `α ≥ 0` and `a, x, m ∈ ℝ`,
`Var(x^{t+1}) = 2 α^2 (m - x)^2` (`main.tex`, Section 3.3, Eq. (8)). -/
theorem qpsoStepCoord_variance (a x m : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    variance (fun p : ℝ × ℝ ↦ qpsoStepCoord a x m α p.1 p.2) qpsoNoiseMeasure =
      2 * α ^ 2 * (m - x) ^ 2 := by
  have hmeas : AEMeasurable (fun p : ℝ × ℝ ↦ qpsoStepCoord a x m α p.1 p.2) qpsoNoiseMeasure :=
    (measurable_qpsoStepCoord a x m α).aemeasurable
  rw [← variance_id_map hmeas]
  by_cases hdeg : α = 0 ∨ m = x
  · rw [qpsoStepCoord_law_eq_dirac a x m α hdeg, variance_dirac]
    rcases hdeg with rfl | rfl <;> ring
  · push Not at hdeg
    have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hdeg.1)
    have hL : 0 < α * |m - x| := mul_pos hαpos (abs_pos.mpr (sub_ne_zero.mpr hdeg.2))
    rw [qpsoStepCoord_law_eq_laplace a x m hαpos hdeg.2,
      TauCeti.Probability.variance_id_laplaceMeasure hL a, mul_pow, sq_abs]
    ring

/-- Exact `n`-th absolute central moment of the QPSO update Eq. (8):
`𝔼[|x^{t+1} - a^t|^n] = n! * (α * |m - x|)^n` for `α > 0` and `m ≠ x`. -/
theorem qpsoStepCoord_abs_moment (a x m : ℝ) {α : ℝ} (hα : 0 < α) (hmx : m ≠ x) (n : ℕ) :
    ∫ p, |qpsoStepCoord a x m α p.1 p.2 - a| ^ n ∂qpsoNoiseMeasure =
      (Nat.factorial n : ℝ) * (α * |m - x|) ^ n := by
  have hL : 0 < α * |m - x| := mul_pos hα (abs_pos.mpr (sub_ne_zero.mpr hmx))
  have hmeas : AEMeasurable (fun p : ℝ × ℝ ↦ qpsoStepCoord a x m α p.1 p.2) qpsoNoiseMeasure :=
    (measurable_qpsoStepCoord a x m α).aemeasurable
  have hfun : Measurable (fun y : ℝ ↦ |y - a| ^ n) :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).pow n).measurable
  have hpush := integral_map hmeas hfun.aestronglyMeasurable
  rw [← hpush, qpsoStepCoord_law_eq_laplace a x m hα hmx,
    TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hL a n]

/-- Exact expected `L^1` displacement of Eq. (8):
`𝔼[|x^{t+1} - a^t|] = α * |m - x|` for all `α ≥ 0` and `a, x, m ∈ ℝ`. -/
theorem qpsoStepCoord_expected_abs_dev (a x m : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∫ p, |qpsoStepCoord a x m α p.1 p.2 - a| ∂qpsoNoiseMeasure = α * |m - x| := by
  by_cases hdeg : α = 0 ∨ m = x
  · have hconst : (fun p : ℝ × ℝ ↦ |qpsoStepCoord a x m α p.1 p.2 - a|) = fun _ ↦ (0 : ℝ) := by
      funext p
      rw [qpsoStepCoord_eq]
      rcases hdeg with rfl | rfl <;> simp
    rw [hconst, integral_zero]
    rcases hdeg with rfl | rfl <;> simp
  · push Not at hdeg
    have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hdeg.1)
    have h1 := qpsoStepCoord_abs_moment a x m hαpos hdeg.2 1
    simpa using h1

/-- Exact two-sided exponential tail decay of the QPSO update Eq. (8): for `α > 0`, `m ≠ x`,
and `δ > 0`, `ℙ(|x^{t+1} - a^t| > δ) = exp(-δ / (α * |m - x|))`. -/
theorem qpsoStepCoord_two_sided_tail (a x m : ℝ) {α δ : ℝ}
    (hα : 0 < α) (hmx : m ≠ x) (hδ : 0 < δ) :
    qpsoNoiseMeasure.real {p : ℝ × ℝ | δ < |qpsoStepCoord a x m α p.1 p.2 - a|} =
      Real.exp (-δ / (α * |m - x|)) := by
  let L : ℝ := α * |m - x|
  have hL : 0 < L := mul_pos hα (abs_pos.mpr (sub_ne_zero.mpr hmx))
  let g : ℝ × ℝ → ℝ := fun p ↦ qpsoStepCoord a x m α p.1 p.2
  have hg : Measurable g := measurable_qpsoStepCoord a x m α
  have hpre : {p : ℝ × ℝ | δ < |g p - a|} = g ⁻¹' (Set.Iio (a - δ) ∪ Set.Ioi (a + δ)) := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have hmeas_union : MeasurableSet (Set.Iio (a - δ) ∪ Set.Ioi (a + δ)) :=
    measurableSet_Iio.union measurableSet_Ioi
  rw [hpre, Measure.real, ← Measure.map_apply hg hmeas_union,
    qpsoStepCoord_law_eq_laplace a x m hα hmx]
  have hdisj : Disjoint (Set.Iio (a - δ)) (Set.Ioi (a + δ)) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    simp only [mem_Iio, mem_Ioi] at hy1 hy2
    linarith
  rw [measure_union hdisj measurableSet_Ioi]
  have hIio_eq_Iic :
      TauCeti.Probability.laplaceMeasure a L (Set.Iio (a - δ)) =
        TauCeti.Probability.laplaceMeasure a L (Set.Iic (a - δ)) := by
    have hsplit : Set.Iic (a - δ) = Set.Iio (a - δ) ∪ {a - δ} := Iio_union_right.symm
    have hdisj' : Disjoint (Set.Iio (a - δ)) {a - δ} := by
      simp [Set.disjoint_singleton_right]
    have hsing : TauCeti.Probability.laplaceMeasure a L {a - δ} = 0 := by
      rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
        withDensity_apply _ (measurableSet_singleton _)]
      simp [Measure.restrict_singleton]
    rw [hsplit, measure_union hdisj' (measurableSet_singleton _), hsing, add_zero]
  rw [hIio_eq_Iic]
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure a L) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hL a
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hleft :
      (TauCeti.Probability.laplaceMeasure a L (Set.Iic (a - δ))).toReal =
        Real.exp (-δ / L) / 2 := by
    have h := TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hL (x := a - δ) (μ := a)
      (by linarith)
    simpa [Measure.real, sub_sub_cancel_left] using h
  have hright :
      (TauCeti.Probability.laplaceMeasure a L (Set.Ioi (a + δ))).toReal =
        Real.exp (-δ / L) / 2 := by
    have h := TauCeti.Probability.measureReal_Ioi_laplaceMeasure hL (x := a + δ) (μ := a)
      (by linarith)
    simpa [Measure.real, add_sub_cancel_left] using h
  rw [hleft, hright]
  ring

/-- Exact characteristic function of the QPSO coordinate update Eq. (8):
`φ(t) = exp(i a t) / (1 + (α |m - x|)^2 t^2)` for `α > 0` and `m ≠ x`. -/
theorem qpsoStepCoord_charFun (a x m : ℝ) {α : ℝ} (hα : 0 < α) (hmx : m ≠ x) (t : ℝ) :
    charFun (qpsoNoiseMeasure.map (fun p : ℝ × ℝ ↦ qpsoStepCoord a x m α p.1 p.2)) t =
      Complex.exp (Complex.I * a * t) / (1 + ((α * |m - x|) : ℂ) ^ 2 * (t : ℂ) ^ 2) := by
  have hL : 0 < α * |m - x| := mul_pos hα (abs_pos.mpr (sub_ne_zero.mpr hmx))
  rw [qpsoStepCoord_law_eq_laplace a x m hα hmx,
    TauCeti.Probability.charFun_laplaceMeasure hL a t]
  push_cast
  rfl

/-- Exact multiplicative log-Lyapunov exponent of the QPSO step factor `α * ln(1 / r)` under
`r ~ U(0, 1)`: `𝔼[ln(α * ln(1 / r))] = ln α - γ`, where `γ` is the Euler–Mascheroni constant. -/
theorem qpsoStep_log_lyapunov {α : ℝ} (hα : 0 < α) :
    ∫ r, Real.log (α * Real.log (1 / r)) ∂TauCeti.Probability.uniformMeasure 0 1 =
      Real.log α - Real.eulerMascheroniConstant := by
  let f : ℝ → ℝ := fun r ↦ Real.log (1 / r)
  have hf : Measurable f := Real.measurable_log.comp (measurable_const.div measurable_id)
  have hg : Measurable (fun e : ℝ ↦ Real.log (α * e)) :=
    Real.measurable_log.comp (measurable_const.mul measurable_id)
  have hpush := integral_map (μ := TauCeti.Probability.uniformMeasure 0 1)
    hf.aemeasurable hg.aestronglyMeasurable
  have heq :
      ∫ r, Real.log (α * Real.log (1 / r)) ∂TauCeti.Probability.uniformMeasure 0 1 =
        ∫ e, Real.log (α * e) ∂ProbabilityTheory.expMeasure 1 := by
    rw [← uniformMeasure_map_log_inv]
    exact hpush.symm
  rw [heq]
  have hae : (fun e : ℝ ↦ Real.log (α * e)) =ᵐ[ProbabilityTheory.expMeasure 1]
      fun e : ℝ ↦ Real.log α + Real.log e := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e he
    exact Real.log_mul (ne_of_gt hα) (ne_of_gt he)
  rw [integral_congr_ae hae]
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hint_log : Integrable Real.log (ProbabilityTheory.expMeasure 1) :=
    TauCeti.Probability.integrable_log_expMeasure one_pos
  rw [integral_add (integrable_const _) hint_log, integral_const,
    TauCeti.Probability.integral_log_expMeasure one_pos]
  simp [Measure.real, sub_eq_add_neg]

/-- Exact log-Lyapunov stability threshold: `𝔼[ln(α * ln(1 / r))] < 0` if and only if
`α < exp γ` (the classical QPSO stability boundary `e^γ ≈ 1.781`). -/
theorem qpsoStep_log_lyapunov_neg_iff {α : ℝ} (hα : 0 < α) :
    (∫ r, Real.log (α * Real.log (1 / r)) ∂TauCeti.Probability.uniformMeasure 0 1) < 0 ↔
      α < Real.exp Real.eulerMascheroniConstant := by
  rw [qpsoStep_log_lyapunov hα, sub_lt_zero, Real.log_lt_iff_lt_exp hα]

/-- Verification of the paper's contraction–expansion schedule `α ∈ [α_min, α_max] = [0.3, 1.2]`
(`main.tex`, Section 3.3, line 146):
1. Every `α ∈ [0.3, 1.2]` lies strictly inside the log-Lyapunov stability region `α < exp γ`.
2. At `α_min = 0.3`, the expected `L^1` step size strictly contracts `|m - x|` whenever `m ≠ x`.
3. At `α_max = 1.2`, the expected `L^1` step size strictly expands `|m - x|` whenever `m ≠ x`. -/
theorem paper_alpha_schedule_contraction_regimes :
    (∀ α : ℝ, α ∈ Set.Icc (3 / 10 : ℝ) (6 / 5) →
      (∫ r, Real.log (α * Real.log (1 / r)) ∂TauCeti.Probability.uniformMeasure 0 1) < 0) ∧
    (∀ a x m : ℝ, m ≠ x →
      (∫ p, |qpsoStepCoord a x m (3 / 10) p.1 p.2 - a| ∂qpsoNoiseMeasure) < |m - x|) ∧
    (∀ a x m : ℝ, m ≠ x →
      |m - x| < ∫ p, |qpsoStepCoord a x m (6 / 5) p.1 p.2 - a| ∂qpsoNoiseMeasure) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α hα
    have hαpos : 0 < α := by linarith [hα.1]
    rw [qpsoStep_log_lyapunov_neg_iff hαpos]
    have hgamma : (1 / 2 : ℝ) < Real.eulerMascheroniConstant :=
      Real.one_half_lt_eulerMascheroniConstant
    have hexp1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have h := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    have hexp2 : Real.exp (1 / 2 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
      Real.exp_lt_exp.mpr hgamma
    linarith [hα.2]
  · intro a x m hmx
    rw [qpsoStepCoord_expected_abs_dev a x m (by norm_num)]
    have hpos : 0 < |m - x| := abs_pos.mpr (sub_ne_zero.mpr hmx)
    linarith
  · intro a x m hmx
    rw [qpsoStepCoord_expected_abs_dev a x m (by norm_num)]
    have hpos : 0 < |m - x| := abs_pos.mpr (sub_ne_zero.mpr hmx)
    linarith

/-! ### Unconditional Non-Degenerate 9-Heavy-Atom Benchmark Witness -/

/-- Unconditional non-degenerate joint-hypothesis witness on the paper's 9-heavy-atom QMG
benchmark (`D = qmgParamDim 9 = 134`, `ρ = 0.015 = 3 / 200`, `paperRefinementConfig`,
`M = 64` convex regime and `M = 128` extrapolative regime; `main.tex`, Sections 2–4). -/
theorem benchmark_nine_heavy_atom_witness :
    ∃ (B : ParamBox (qmgParamDim 9))
      (p64 : Fin 64 → EuclideanSpace ℝ (Fin (qmgParamDim 9)))
      (p128 : Fin 128 → EuclideanSpace ℝ (Fin (qmgParamDim 9)))
      (v : EuclideanSpace ℝ (Fin (qmgParamDim 9))),
      qmgParamDim 9 = 134 ∧
      (∀ d : Fin (qmgParamDim 9), B.lower d < B.upper d) ∧
      (∀ j : Fin 64, B.mem (p64 j)) ∧
      Antitone (fun j : Fin 64 ↦ inner ℝ v (p64 j)) ∧
      inner ℝ v (meanBest p64) < inner ℝ v (rrMeanBest (3 / 200) p64) ∧
      rrMeanBest (3 / 200) p64 ∈ convexHull ℝ (Set.range p64) ∧
      B.mem (guidedAttractor paperRefinementConfig (rrMeanBest (3 / 200) p64)
        B.lower B.upper (4 / 5) (4 / 5)) ∧
      (∀ j : Fin 128, B.mem (p128 j)) ∧
      rrMeanBest (3 / 200) p128 ∉ convexHull ℝ (Set.range p128) ∧
      B.mem (boxClip B (rrMeanBest (3 / 200) p128)) := by
  let D := qmgParamDim 9
  have hD : D = 134 := qmgParamDim_nine
  have hD1 : 1 ≤ D := by omega
  let B : ParamBox D :=
    { lower := 0
      upper := (EuclideanSpace.equiv (Fin D) ℝ).symm (fun _ ↦ 1)
      lower_le := fun _ ↦ by change (0 : ℝ) ≤ 1; norm_num }
  let d0 : Fin D := ⟨0, by omega⟩
  let v : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single d0 (1 : ℝ)
  let p64 : Fin 64 → EuclideanSpace ℝ (Fin D) :=
    fun j ↦ if j.val < 32 then v else 0
  have hreg128 : (128 : ℝ)⁻¹ < (3 / 200 : ℝ) :=
    paper_rr_convex_and_extrapolative_regimes.2 128 (by omega)
  obtain ⟨p128, hp128_icc, _, hp128_out⟩ :=
    rrMeanBest_extrapolates_of_gt_inv (D := D) (M := 128) hD1 (by omega) hreg128
  refine ⟨B, p64, p128, v, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp128_out, boxClip_mem B _⟩
  · intro d
    change (0 : ℝ) < 1
    norm_num
  · intro j
    rw [ParamBox.mem_iff]
    intro d
    by_cases hj : j.val < 32
    · simp only [p64, hj, ↓reduceIte, v, B]
      have he : (EuclideanSpace.single d0 (1 : ℝ)).ofLp d = if d = d0 then 1 else 0 := by simp
      change (EuclideanSpace.single d0 (1 : ℝ)).ofLp d ∈ Set.Icc (0 : ℝ) 1
      rw [he]
      split_ifs <;> norm_num
    · simp only [p64, hj, ↓reduceIte, B]
      change (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1
      norm_num
  · intro j₁ j₂ hle
    have hjle : j₁.val ≤ j₂.val := hle
    by_cases h1 : j₁.val < 32 <;> by_cases h2 : j₂.val < 32
    · simp [p64, h1, h2]
    · simp [p64, h1, h2, v]
    · omega
    · simp [p64, h1, h2]
  · refine inner_rrMeanBest_gt_meanBest_of_strict_gap (by omega) (by norm_num) v ?_ ?_
    · intro j₁ j₂ hle
      have hjle : j₁.val ≤ j₂.val := hle
      by_cases h1 : j₁.val < 32 <;> by_cases h2 : j₂.val < 32
      · simp [p64, h1, h2]
      · simp [p64, h1, h2, v]
      · omega
      · simp [p64, h1, h2]
    · have h0 : (0 : ℕ) < 32 := by omega
      have h63 : ¬ (63 : ℕ) < 32 := by omega
      simp [p64, h0, h63, v]
  · exact rrMeanBest_mem_convexHull (by omega) (by norm_num)
      (Or.inr (paper_rr_convex_and_extrapolative_regimes.1 64 (by omega) (by omega))) p64
  · refine guidedAttractor_mem_box B paperRefinementConfig ?_ B.lower_mem B.upper_mem _ _
    refine rrMeanBest_mem_box B (by omega) (by norm_num)
      (Or.inr (paper_rr_convex_and_extrapolative_regimes.1 64 (by omega) (by omega))) ?_
    intro j
    rw [ParamBox.mem_iff]
    intro d
    by_cases hj : j.val < 32
    · simp only [p64, hj, ↓reduceIte, v, B]
      have he : (EuclideanSpace.single d0 (1 : ℝ)).ofLp d = if d = d0 then 1 else 0 := by simp
      change (EuclideanSpace.single d0 (1 : ℝ)).ofLp d ∈ Set.Icc (0 : ℝ) 1
      rw [he]
      split_ifs <;> norm_num
    · simp only [p64, hj, ↓reduceIte, B]
      change (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1
      norm_num
  · intro j
    rw [ParamBox.mem_iff]
    intro d
    exact hp128_icc j d

end Papers.arxiv_2607_10284

end
