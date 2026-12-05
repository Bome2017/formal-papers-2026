module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, Wei Xu, "Uniform Local Asymptotics
   for Lévy Processes with Subexponential Jumps", arXiv:2608.11637,
   https://arxiv.org/abs/2608.11637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11637.Defs
public import PaperLib.Probability.LevyProcess.ConvSemigroup
public import PaperLib.Probability.LevyProcess.LevyKhintchine

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Small-Jump and Big-Jump Marginal Laws and Laplace Bounds

Canonical one-dimensional marginal laws `smallJumpLaw` ($M_t$) and `bigJumpLaw` ($Z_t$) for the
Lévy–Itô decomposition $X_t = M_t + Z_t$ in Section 3 of `arXiv:2608.11637` (lines 635–646,
728–732), together with their characteristic functions, semigroup convolution factorization, window
disintegration, and exponential Laplace transform bounds for $M_t$.

## Main declarations

- `Papers.«arxiv-2608.11637».bigJumpLaw`, `Papers.«arxiv-2608.11637».smallJumpLaw`
- `Papers.«arxiv-2608.11637».bigJumpLaw_add`, `Papers.«arxiv-2608.11637».smallJumpLaw_add`
- `Papers.«arxiv-2608.11637».charFun_bigJumpLaw`, `Papers.«arxiv-2608.11637».charFun_smallJumpLaw`
- `Papers.«arxiv-2608.11637».map_eq_smallJumpLaw_conv_bigJumpLaw`
- `Papers.«arxiv-2608.11637».prob_localWindow_eq_integral_smallJumpLaw`
- `Papers.«arxiv-2608.11637».integrable_exp_mul_smallJumpLaw`,
  `Papers.«arxiv-2608.11637».integral_exp_mul_smallJumpLaw`

## Source correspondence

- `26LocalProbSub1001.tex` (`arXiv:2608.11637`), Section 3 (lines 635–646, 728–732).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_11637

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology Asymptotics RealInnerProductSpace BoundedContinuousFunction

/-! ### 0. Shared Measure, Complex, and Markov Helpers -/

lemma min_eq_sq_of_abs_le {y : ℝ} (h : |y| ≤ 1) : min |y| (y ^ 2) = y ^ 2 :=
  min_eq_right (by rw [← sq_abs]; nlinarith [abs_nonneg y])

lemma min_eq_abs_of_not_le {y : ℝ} (h : ¬|y| ≤ 1) : min |y| (y ^ 2) = |y| :=
  min_eq_left (by rw [← sq_abs]; nlinarith [not_le.mp h])

lemma isFiniteMeasure_restrict_Iic_neg {ν : Measure ℝ} (hν : IsLevyMeasure ν) {a : ℝ}
    (ha : 0 < a) : IsFiniteMeasure (ν.restrict (Iic (-a))) :=
  ⟨by rw [Measure.restrict_apply_univ]
      have hsub : Iic (-a) ⊆ {y : ℝ | a ≤ ‖y‖} := fun y (hy : y ≤ -a) ↦ by
        rw [mem_ofPred_eq, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
      exact (measure_mono hsub).trans_lt (hν.measure_norm_ge_lt_top ha)⟩

lemma markov_ofReal_le {μ : Measure ℝ} {S : Set ℝ} {g : ℝ → ℝ} {c B : ℝ} (hc : 0 < c)
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ)
    (hS : ∀ x ∈ S, c ≤ g x) (hB : ∫ x, g x ∂μ ≤ B) : μ S ≤ ENNReal.ofReal (B / c) := by
  have hsub : S ⊆ {x | ENNReal.ofReal c ≤ ENNReal.ofReal (g x)} :=
    fun x hx ↦ ENNReal.ofReal_le_ofReal (hS x hx)
  have hm := (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
    ((mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable _).trans_eq
      (ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)).symm)
  rw [ENNReal.ofReal_div_of_pos hc]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by rw [mul_comm]; exact hm.trans (ENNReal.ofReal_le_ofReal hB))

lemma markov_real_ofReal_le {μ : Measure ℝ} {S : Set ℝ} {g : ℝ → ℝ}
    {c B : ℝ} (hc : 0 < c) (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ)
    (hS : ∀ x ∈ S, c ≤ g x) (hB : ∫ x, g x ∂μ ≤ B) : c * μ.real S ≤ B := by
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (markov_ofReal_le hc hg_meas hg_nn hg_int hS hB)
  rw [← measureReal_def,
    ENNReal.toReal_ofReal (div_nonneg ((integral_nonneg hg_nn).trans hB) hc.le)] at h1
  exact (le_div_iff₀' hc).mp h1

lemma integrable_cexp_sub_one_sub_linear {ν : Measure ℝ}
    (hint : Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν) (z : ℝ) :
    Integrable (fun y : ℝ ↦
      Complex.exp ((z * y : ℝ) * Complex.I) - 1 - ((z * y : ℝ) * Complex.I)) ν := by
  refine (hint.const_mul (2 + |z| + 3 * z ^ 2)).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  have hlin : ‖((z * y : ℝ) : ℂ) * Complex.I‖ = |z * y| := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖Complex.exp ((z * y : ℝ) * Complex.I) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
  have htri : ‖Complex.exp ((z * y : ℝ) * Complex.I) - 1 - ((z * y : ℝ) * Complex.I)‖ ≤
      2 + |z * y| := (norm_sub_le _ _).trans (by linarith)
  by_cases hy : |y| ≤ 1
  · rw [min_eq_sq_of_abs_le hy]
    by_cases hzy : |z * y| ≤ 1
    · have h2 := Complex.norm_exp_sub_one_sub_id_le (hlin.trans_le hzy)
      rw [hlin, sq_abs, mul_pow] at h2; nlinarith [sq_nonneg y, sq_nonneg z, abs_nonneg z]
    · nlinarith [not_le.mp hzy, sq_abs (z * y), sq_nonneg y, abs_nonneg z]
  · rw [min_eq_abs_of_not_le hy]; rw [abs_mul] at htri
    nlinarith [not_le.mp hy, sq_nonneg z, mul_nonneg (sq_nonneg z) (abs_nonneg y)]

lemma cexp_Iic_re_im {ν : Measure ℝ}
    (hint : Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν) (z : ℝ) :
    let I := ∫ y in Iic (1 : ℝ),
      (Complex.exp ((z * y : ℝ) * Complex.I) - 1 - ((z * y : ℝ) * Complex.I)) ∂ν
    I.re = -∫ y in Iic (1 : ℝ), (1 - Real.cos (z * y)) ∂ν ∧
      I.im = ∫ y in Iic (1 : ℝ), (Real.sin (z * y) - z * y) ∂ν := by
  have hg := (integrable_cexp_sub_one_sub_linear hint z).integrableOn (s := Iic 1)
  have hre_pt : ∀ w : ℝ, (Complex.exp ((w : ℂ) * Complex.I) - 1 -
      (w : ℂ) * Complex.I).re = -(1 - Real.cos w) := fun w ↦ by
    rw [Complex.sub_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him_pt : ∀ w : ℝ, (Complex.exp ((w : ℂ) * Complex.I) - 1 -
      (w : ℂ) * Complex.I).im = Real.sin w - w := fun w ↦ by
    rw [Complex.sub_im, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  refine ⟨?_, ?_⟩
  · rw [← Complex.reCLM_apply, (Complex.reCLM.integral_comp_comm hg).symm, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [Complex.reCLM_apply, hre_pt (z * y)])
  · rw [← Complex.imCLM_apply, (Complex.imCLM.integral_comp_comm hg).symm]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [Complex.imCLM_apply, him_pt (z * y)])

/-! ### 1. Canonical Small-Jump and Big-Jump Marginal Laws -/

private lemma integrable_sub_smoothTrunc {ν : Measure ℝ}
    (hint : Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν) :
    Integrable (fun y : ℝ ↦ y - y / (1 + y ^ 2)) ν := by
  have hcont : Continuous (fun y : ℝ ↦ y - y / (1 + y ^ 2)) :=
    continuous_id.sub (continuous_id.div (continuous_const.add (continuous_id.pow 2))
      fun _ ↦ by positivity)
  refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hden : 0 < 1 + y ^ 2 := by positivity
  rw [Real.norm_eq_abs, show y - y / (1 + y ^ 2) = y * y ^ 2 / (1 + y ^ 2) by
    field_simp [hden.ne']; ring, abs_div, abs_mul, abs_of_nonneg (sq_nonneg y), abs_of_pos hden]
  by_cases hy : |y| ≤ 1
  · rw [min_eq_sq_of_abs_le hy]
    exact (div_le_self (by positivity) (by linarith [sq_nonneg y])).trans (by nlinarith)
  · rw [min_eq_abs_of_not_le hy, div_le_iff₀ hden]; nlinarith [abs_nonneg y]

/-- Marginal law of the compensated big-jump martingale $Z_t = \int_0^t \int_1^\infty y\,
\widetilde{N}(ds, dy)$ for $t \ge 0$ (and $\delta_0$ if $t < 0$ or $\nu((1, \infty)) = \infty$). -/
def bigJumpLaw (ν : Measure ℝ) (t : ℝ) : Measure ℝ := by
  classical
  exact if 0 ≤ t ∧ ν (Ioi 1) < ∞ then
    Measure.dirac (-(t * ∫ y in Ioi (1 : ℝ), y ∂ν)) ∗
      compoundPoissonSemigroup (ν.restrict (Ioi 1)) t.toNNReal
  else Measure.dirac 0

/-- Explicit formula for `bigJumpLaw ν t` when `t ≥ 0` and `ν (Ioi 1) < ∞`. -/
theorem bigJumpLaw_of_nonneg {ν : Measure ℝ} (hfin : ν (Ioi 1) < ∞) {t : ℝ} (ht : 0 ≤ t) :
    bigJumpLaw ν t = Measure.dirac (-(t * ∫ y in Ioi (1 : ℝ), y ∂ν)) ∗
      compoundPoissonSemigroup (ν.restrict (Ioi 1)) t.toNNReal := by simp [bigJumpLaw, ht, hfin]

@[simp, grind =]
theorem bigJumpLaw_zero (ν : Measure ℝ) : bigJumpLaw ν 0 = Measure.dirac 0 := by
  unfold bigJumpLaw; split_ifs <;> simp

private lemma measurable_single_zero :
    Measurable (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) := by
  rw [show (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) =
      fun y ↦ y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by ext y i; fin_cases i; simp]
  exact measurable_id.smul_const _

private def smallJumpTriplet (σ : ℝ) (ν : Measure ℝ) (hν : IsLevyMeasure ν) : LevyTriplet 1 where
  drift := EuclideanSpace.single 0 (-∫ y in Iic (1 : ℝ), (y - y / (1 + y ^ 2)) ∂ν)
  cov := Matrix.diagonal (fun _ : Fin 1 ↦ σ ^ 2)
  cov_posSemidef := Matrix.PosSemidef.diagonal (fun _ ↦ sq_nonneg σ)
  levyMeasure := (ν.restrict (Iic 1)).map (EuclideanSpace.single (0 : Fin 1))
  isLevyMeasure := ⟨by
    rw [Measure.map_apply measurable_single_zero isClosed_singleton.measurableSet,
      show (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) ⁻¹' {0} = {0} from
        Set.ext fun y ↦ ⟨fun h ↦ by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h,
          fun h ↦ by simp [mem_singleton_iff.mp h]⟩,
      Measure.restrict_apply isClosed_singleton.measurableSet]
    exact measure_mono_null inter_subset_left hν.1, by
    rw [lintegral_map (by fun_prop) measurable_single_zero]
    refine ((setLIntegral_le_lintegral _ _).trans_eq (lintegral_congr fun y ↦ ?_)).trans_lt hν.2
    have hnorm : ‖(EuclideanSpace.single (0 : Fin 1) y : EuclideanSpace ℝ (Fin 1))‖ = ‖y‖ := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    simp [hnorm]⟩

/-- Marginal law of the centered small-jump martingale $M_t = \sigma B_t + \int_0^t
\int_{-\infty}^1 y\,\widetilde{N}(ds, dy)$ for $\sigma \ge 0$, Lévy measure $\nu$ integrating
$|y| \wedge y^2$, and $t \ge 0$ (and $\delta_0$ otherwise). -/
def smallJumpLaw (σ : ℝ) (ν : Measure ℝ) (t : ℝ) : Measure ℝ := by
  classical
  exact if h : 0 ≤ σ ∧ IsLevyMeasure ν ∧ Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν ∧ 0 ≤ t then
    (levyKhintchineSemigroup (smallJumpTriplet σ ν h.2.1) t.toNNReal).map
      (EuclideanSpace.proj (0 : Fin 1))
  else Measure.dirac 0

private lemma smallJumpLaw_of_params {σ : ℝ} {ν : Measure ℝ} (hσ : 0 ≤ σ) (hν : IsLevyMeasure ν)
    (hint : Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν) {t : ℝ} (ht : 0 ≤ t) :
    smallJumpLaw σ ν t = (levyKhintchineSemigroup (smallJumpTriplet σ ν hν) t.toNNReal).map
      (EuclideanSpace.proj (0 : Fin 1)) := by
  unfold smallJumpLaw; exact dite_eq_left_of_eq_true (eq_true ⟨hσ, hν, hint, ht⟩)

private lemma smallJumpLaw_of_not {σ : ℝ} {ν : Measure ℝ} {t : ℝ}
    (h : ¬(0 ≤ σ ∧ IsLevyMeasure ν ∧ Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν ∧ 0 ≤ t)) :
    smallJumpLaw σ ν t = Measure.dirac 0 := by
  unfold smallJumpLaw; exact dite_eq_right_of_eq_false (eq_false h)

@[simp, grind =]
theorem smallJumpLaw_zero (σ : ℝ) (ν : Measure ℝ) : smallJumpLaw σ ν 0 = Measure.dirac 0 := by
  by_cases h : 0 ≤ σ ∧ IsLevyMeasure ν ∧ Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν ∧ 0 ≤ (0 : ℝ)
  · rw [smallJumpLaw_of_params h.1 h.2.1 h.2.2.1 le_rfl]; simp
  · exact smallJumpLaw_of_not h

/-- Every marginal `bigJumpLaw ν t` is a probability measure. -/
theorem isProbabilityMeasure_bigJumpLaw (ν : Measure ℝ) (t : ℝ) :
    IsProbabilityMeasure (bigJumpLaw ν t) := by
  unfold bigJumpLaw; split_ifs with h
  · let : IsFiniteMeasure (ν.restrict (Ioi 1)) := ⟨by rw [Measure.restrict_apply_univ]; exact h.2⟩
    infer_instance
  · infer_instance

/-- Every marginal `bigJumpLaw ν t` is a probability measure. -/
instance instIsProbabilityMeasureBigJumpLaw (ν : Measure ℝ) (t : ℝ) :
    IsProbabilityMeasure (bigJumpLaw ν t) := isProbabilityMeasure_bigJumpLaw ν t

/-- Every marginal `smallJumpLaw σ ν t` is a probability measure. -/
theorem isProbabilityMeasure_smallJumpLaw (σ : ℝ) (ν : Measure ℝ) (t : ℝ) :
    IsProbabilityMeasure (smallJumpLaw σ ν t) := by
  by_cases h : 0 ≤ σ ∧ IsLevyMeasure ν ∧ Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν ∧ 0 ≤ t
  · rw [smallJumpLaw_of_params h.1 h.2.1 h.2.2.1 h.2.2.2]
    exact (Measure.isProbabilityMeasure_map_iff
      (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.aemeasurable).mpr inferInstance
  · rw [smallJumpLaw_of_not h]; infer_instance

/-- Every marginal `smallJumpLaw σ ν t` is a probability measure. -/
instance instIsProbabilityMeasureSmallJumpLaw (σ : ℝ) (ν : Measure ℝ) (t : ℝ) :
    IsProbabilityMeasure (smallJumpLaw σ ν t) := isProbabilityMeasure_smallJumpLaw σ ν t

/-- Convolution semigroup property of `bigJumpLaw` on $[0, \infty)$. -/
theorem bigJumpLaw_add {ν : Measure ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    bigJumpLaw ν (s + t) = bigJumpLaw ν s ∗ bigJumpLaw ν t := by
  by_cases hfin : ν (Ioi 1) < ∞
  · let : IsFiniteMeasure (ν.restrict (Ioi 1)) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    rw [bigJumpLaw_of_nonneg hfin (add_nonneg hs ht), bigJumpLaw_of_nonneg hfin hs,
      bigJumpLaw_of_nonneg hfin ht]
    set c : ℝ := ∫ y in Ioi (1 : ℝ), y ∂ν
    rw [show Measure.dirac (-((s + t) * c)) = Measure.dirac (-(s * c)) ∗ Measure.dirac (-(t * c)) by
        rw [Measure.dirac_conv_dirac]; congr 1; ring,
      Real.toNNReal_add hs ht, (isConvSemigroup_compoundPoissonSemigroup (ν.restrict (Ioi 1))).conv,
      Measure.conv_assoc, ← Measure.conv_assoc (Measure.dirac (-(t * c))),
      Measure.conv_comm (Measure.dirac (-(t * c))), Measure.conv_assoc, ← Measure.conv_assoc]
  · unfold bigJumpLaw; simp [hfin]

/-- Convolution semigroup property of `smallJumpLaw` on $[0, \infty)$. -/
theorem smallJumpLaw_add {σ : ℝ} {ν : Measure ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    smallJumpLaw σ ν (s + t) = smallJumpLaw σ ν s ∗ smallJumpLaw σ ν t := by
  by_cases h : 0 ≤ σ ∧ IsLevyMeasure ν ∧ Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν
  · rw [smallJumpLaw_of_params h.1 h.2.1 h.2.2 (add_nonneg hs ht),
      smallJumpLaw_of_params h.1 h.2.1 h.2.2 hs, smallJumpLaw_of_params h.1 h.2.1 h.2.2 ht,
      Real.toNNReal_add hs ht, levyKhintchineSemigroup_add_time]
    exact Measure.map_conv_continuousLinearMap (EuclideanSpace.proj (0 : Fin 1))
  · rw [smallJumpLaw_of_not fun hh ↦ h ⟨hh.1, hh.2.1, hh.2.2.1⟩,
      smallJumpLaw_of_not fun hh ↦ h ⟨hh.1, hh.2.1, hh.2.2.1⟩,
      smallJumpLaw_of_not fun hh ↦ h ⟨hh.1, hh.2.1, hh.2.2.1⟩]; simp

lemma charFun_shifted_compoundPoisson {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hint : Integrable (fun y : ℝ ↦ y) ρ) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    charFun (Measure.dirac (-(t * ∫ y, y ∂ρ)) ∗ compoundPoissonSemigroup ρ t.toNNReal) z =
      Complex.exp ((t : ℂ) * ∫ y,
        (Complex.exp ((z * y : ℝ) * Complex.I) - 1 - ((z * y : ℝ) * Complex.I)) ∂ρ) := by
  rw [charFun_conv, charFun_dirac, charFun_compoundPoissonSemigroup, Real.coe_toNNReal t ht,
    ← Complex.exp_add]; congr 1
  have h1 : Integrable (fun y : ℝ ↦ Complex.exp ((z * y : ℝ) * Complex.I) - 1) ρ :=
    Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun _ ↦
      (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
  have h2 : Integrable (fun y : ℝ ↦ ((z * y : ℝ) : ℂ) * Complex.I) ρ :=
    ((hint.const_mul z).ofReal).mul_const Complex.I
  simp_rw [show ∀ y : ℝ, inner ℝ y z = z * y from fun _ ↦ by simp]
  have hsub := integral_sub h1 h2
  rw [integral_mul_const, integral_complex_ofReal, integral_const_mul] at hsub
  rw [hsub]; push_cast; ring

lemma charFun_smallJumpLaw_of_params {σ : ℝ} {ν : Measure ℝ} (hσ : 0 ≤ σ)
    (hν : IsLevyMeasure ν) (hint : Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν) {t : ℝ}
    (ht : 0 ≤ t) (z : ℝ) :
    charFun (smallJumpLaw σ ν t) z = Complex.exp ((t : ℂ) * (-((σ ^ 2 / 2 * z ^ 2 : ℝ) : ℂ) +
      ∫ y in Iic (1 : ℝ), (Complex.exp ((z * y : ℝ) * Complex.I) - 1 -
        ((z * y : ℝ) * Complex.I)) ∂ν)) := by
  rw [smallJumpLaw_of_params hσ hν hint ht]
  set τ := smallJumpTriplet σ ν hν; set μ := levyKhintchineSemigroup τ t.toNNReal
  have hmap : charFun (μ.map (EuclideanSpace.proj (0 : Fin 1))) z =
      charFun μ (EuclideanSpace.single 0 z) := by
    rw [charFun_apply_real, integral_map
      (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.aemeasurable (by fun_prop),
      charFun_apply]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [EuclideanSpace.inner_single_right])
  rw [hmap, charFun_levyKhintchineSemigroup, Real.coe_toNNReal t ht]; congr 1; congr 1
  rw [levyKhintchineExponent_def]
  have hker_int := integrable_levyKhintchineKernel τ.isLevyMeasure (EuclideanSpace.single 0 z)
  have hker_eval : ∀ y : ℝ,
      levyKhintchineKernel (EuclideanSpace.single (0 : Fin 1) z) (EuclideanSpace.single 0 y) =
        Complex.exp ((z * y : ℝ) * Complex.I) - 1 -
          (((z * y / (1 + y ^ 2) : ℝ) : ℂ) * Complex.I) := fun y ↦ by
    rw [levyKhintchineKernel_def, EuclideanSpace.inner_single_left, EuclideanSpace.norm_eq]
    simp [mul_comm, Real.sq_sqrt (sq_nonneg y)]
  have hint_map : ∫ w, levyKhintchineKernel (EuclideanSpace.single 0 z) w ∂τ.levyMeasure =
      ∫ y in Iic (1 : ℝ), (Complex.exp ((z * y : ℝ) * Complex.I) - 1 -
        (((z * y / (1 + y ^ 2) : ℝ) : ℂ) * Complex.I)) ∂ν := by
    change ∫ w, _ ∂((ν.restrict (Iic 1)).map (EuclideanSpace.single 0)) = _
    rw [integral_map measurable_single_zero.aemeasurable hker_int.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hker_eval)
  have hdr : ⟪τ.drift, EuclideanSpace.single (0 : Fin 1) z⟫ =
      -(z * ∫ y in Iic (1 : ℝ), (y - y / (1 + y ^ 2)) ∂ν) := by
    dsimp only [τ, smallJumpTriplet]; rw [EuclideanSpace.inner_single_left]; simp [mul_comm]
  have hcov : (EuclideanSpace.single (0 : Fin 1) z).ofLp ⬝ᵥ
      τ.cov.mulVec (EuclideanSpace.single (0 : Fin 1) z).ofLp = σ ^ 2 * z ^ 2 := by
    dsimp only [τ, smallJumpTriplet]; simp [dotProduct, Matrix.mulVec_diagonal]; ring
  rw [hint_map, hdr, hcov]
  have hcomp : IntegrableOn (fun y : ℝ ↦
      levyKhintchineKernel (EuclideanSpace.single (0 : Fin 1) z) (EuclideanSpace.single 0 y))
      (Iic 1) ν :=
    (integrable_map_measure hker_int.aestronglyMeasurable
      measurable_single_zero.aemeasurable).mp hker_int
  have hA : IntegrableOn (fun y : ℝ ↦ Complex.exp ((z * y : ℝ) * Complex.I) - 1 -
      (((z * y / (1 + y ^ 2) : ℝ) : ℂ) * Complex.I)) (Iic 1) ν :=
    IntegrableOn.congr_fun hcomp (fun y _ ↦ hker_eval y) measurableSet_Iic
  have hB : IntegrableOn (fun y : ℝ ↦ ((z * (y - y / (1 + y ^ 2)) : ℝ) : ℂ) * Complex.I)
      (Iic 1) ν :=
    (((integrable_sub_smoothTrunc hint).integrableOn).const_mul z).ofReal.mul_const Complex.I
  have hsub := integral_sub hA hB
  simp_rw [show ∀ y : ℝ, (Complex.exp ((z * y : ℝ) * Complex.I) - 1 -
      (((z * y / (1 + y ^ 2) : ℝ) : ℂ) * Complex.I)) -
      (((z * (y - y / (1 + y ^ 2)) : ℝ) : ℂ) * Complex.I) =
    Complex.exp ((z * y : ℝ) * Complex.I) - 1 - ((z * y : ℝ) * Complex.I) from
    fun _ ↦ by push_cast; ring] at hsub
  rw [hsub, integral_mul_const, integral_complex_ofReal, integral_const_mul]; push_cast; ring

/-- Characteristic function of `bigJumpLaw ν t` for a centered Lévy process. -/
theorem charFun_bigJumpLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    charFun (bigJumpLaw ν t) z = Complex.exp ((t : ℂ) * ∫ y in Ioi (1 : ℝ),
      (Complex.exp ((z * y : ℝ) * Complex.I) - 1 - ((z * y : ℝ) * Complex.I)) ∂ν) := by
  let : IsFiniteMeasure (ν.restrict (Ioi 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hX.measure_Ioi_lt_top zero_lt_one⟩
  rw [bigJumpLaw_of_nonneg (hX.measure_Ioi_lt_top zero_lt_one) ht]
  exact charFun_shifted_compoundPoisson hX.integrableOn_id_Ioi_one ht z

/-- Characteristic function of `smallJumpLaw σ ν t` for a centered Lévy process. -/
theorem charFun_smallJumpLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    charFun (smallJumpLaw σ ν t) z = Complex.exp ((t : ℂ) * (-((σ ^ 2 / 2 * z ^ 2 : ℝ) : ℂ) +
      ∫ y in Iic (1 : ℝ), (Complex.exp ((z * y : ℝ) * Complex.I) - 1 -
        ((z * y : ℝ) * Complex.I)) ∂ν)) :=
  charFun_smallJumpLaw_of_params hX.sigma_nonneg hX.isLevyMeasure hX.integrable_min_abs_sq ht z

/-- **Marginal Lévy–Itô convolution factorization**: for every $t \ge 0$, the marginal law of
$X_t$ equals the convolution of `smallJumpLaw σ ν t` and `bigJumpLaw ν t`. -/
theorem map_eq_smallJumpLaw_conv_bigJumpLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) {t : ℝ}
    (ht : 0 ≤ t) : P.map (X t) = smallJumpLaw σ ν t ∗ bigJumpLaw ν t := by
  let := hX.isProbabilityMeasure; have hm := hX.isLevyProcess.measurable_eval ht
  let : IsProbabilityMeasure (P.map (X t)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun z ↦ ?_)
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop),
    show (∫ ω, Complex.exp ((z : ℂ) * (X t ω : ℂ) * Complex.I) ∂P) =
        ∫ ω, Complex.exp ((z * X t ω : ℝ) * Complex.I) ∂P from
      integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; rfl),
    hX.charFun_eval ht z, charFun_conv, charFun_smallJumpLaw hX ht z, charFun_bigJumpLaw hX ht z,
    ← Complex.exp_add]; congr 1
  have hsplit := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic (1 : ℝ)))
    (integrable_cexp_sub_one_sub_linear hX.integrable_min_abs_sq z)
  rw [compl_Iic] at hsplit; rw [← hsplit]; ring

/-- **Window disintegration along the small-jump law** (L729–732). -/
theorem prob_localWindow_eq_integral_smallJumpLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) {s : ℝ}
    (hs : 0 ≤ s) (x : ℝ) (δ : ℝ≥0∞) :
    P.real {ω | X s ω ∈ localWindow x δ} =
      ∫ y, (bigJumpLaw ν s).real (localWindow (x - y) δ) ∂(smallJumpLaw σ ν s) := by
  let := hX.isProbabilityMeasure; have hm := hX.isLevyProcess.measurable_eval hs
  have hS := measurableSet_localWindow x δ
  rw [measureReal_def, show {ω | X s ω ∈ localWindow x δ} = X s ⁻¹' localWindow x δ from rfl,
    ← Measure.map_apply hm hS, map_eq_smallJumpLaw_conv_bigJumpLaw hX hs]
  set μM := smallJumpLaw σ ν s; set μZ := bigJumpLaw ν s
  have hmem : ∀ y z : ℝ, y + z ∈ localWindow x δ ↔ z ∈ localWindow (x - y) δ := fun y z ↦ by
    by_cases hδ : δ = ∞
    · rw [hδ, localWindow_top, localWindow_top]; simp only [mem_Ioi]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [localWindow_of_ne_top _ hδ, localWindow_of_ne_top _ hδ]; simp only [mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hind_eq : ∀ y : ℝ, (fun z ↦ (localWindow x δ).indicator (1 : ℝ → ℝ≥0∞) (y + z)) =
      (localWindow (x - y) δ).indicator 1 := fun y ↦ funext fun z ↦ by
    by_cases hz : z ∈ localWindow (x - y) δ
    · rw [indicator_of_mem hz, indicator_of_mem ((hmem y z).mpr hz)]; rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt (hmem y z).mp hz)]
  have hconv : (μM ∗ μZ) (localWindow x δ) = ∫⁻ y, μZ (localWindow (x - y) δ) ∂μM := by
    rw [← lintegral_indicator_one hS, Measure.lintegral_conv (measurable_one.indicator hS)]
    exact lintegral_congr fun y ↦ by
      rw [hind_eq y, lintegral_indicator_one (measurableSet_localWindow (x - y) δ)]
  have hl_meas : Measurable (fun y : ℝ ↦ μZ (localWindow (x - y) δ)) := by
    rw [show (fun y : ℝ ↦ μZ (localWindow (x - y) δ)) =
        fun y ↦ ∫⁻ z, (localWindow x δ).indicator (1 : ℝ → ℝ≥0∞) (y + z) ∂μZ from
      funext fun y ↦ by rw [hind_eq y, lintegral_indicator_one (measurableSet_localWindow _ δ)]]
    exact ((measurable_one.indicator hS).comp measurable_add).lintegral_prod_right'
  have hg_int : Integrable (fun y : ℝ ↦ μZ.real (localWindow (x - y) δ)) μM :=
    Integrable.of_bound hl_meas.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
  rw [hconv, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
    hg_int.aestronglyMeasurable]
  exact congrArg ENNReal.toReal
    (lintegral_congr fun y ↦ (ENNReal.ofReal_toReal (measure_ne_top μZ _)).symm)

/-! ### 2. Laplace Transform Bound for `smallJumpLaw` -/

private lemma exp_sub_one_sub_nonneg (u : ℝ) : 0 ≤ Real.exp u - 1 - u := by
  linarith [Real.add_one_le_exp u]

lemma exp_sub_one_sub_le_of_le {u M : ℝ} (hM : 0 ≤ M) (hu : u ≤ M) :
    Real.exp u - 1 - u ≤ Real.exp (M + 1) * min |u| (u ^ 2) := by
  by_cases habs : |u| ≤ 1
  · rw [min_eq_sq_of_abs_le habs]
    have hc := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Complex.norm_real, Real.norm_eq_abs] at hc
    have hre : Real.exp u - 1 - u ≤ ‖Complex.exp (u : ℂ) - (1 + (u : ℂ))‖ := by
      rw [show Complex.exp (u : ℂ) - (1 + (u : ℂ)) = ((Real.exp u - 1 - u : ℝ) : ℂ) by
          rw [← Complex.ofReal_exp]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    rw [sq_abs] at hc
    exact (hre.trans hc).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (sq_nonneg u))
  · rw [min_eq_abs_of_not_le habs]
    rcases lt_or_ge u 0 with hneg | hpos
    · rw [abs_of_neg hneg]
      nlinarith [Real.exp_le_one_iff.mpr hneg.le, Real.one_le_exp (by positivity : 0 ≤ M + 1)]
    · have hu1 : 1 < u := by have := not_le.mp habs; rwa [abs_of_nonneg hpos] at this
      rw [abs_of_nonneg hpos]
      nlinarith [Real.exp_le_exp.mpr (by linarith : u ≤ M + 1), Real.exp_pos (M + 1)]

lemma integrableOn_exp_sub_one_sub_Iic {ν : Measure ℝ}
    (hint : Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν) {lam : ℝ} (hlam : 0 ≤ lam) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (lam * y) - 1 - lam * y) (Iic 1) ν := by
  refine (hint.integrableOn.const_mul (Real.exp (lam + 1) * (lam + lam ^ 2))).mono'
    (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Iic fun y (hy : y ≤ 1) ↦ ?_)
  rw [Real.norm_of_nonneg (exp_sub_one_sub_nonneg (lam * y))]
  refine (exp_sub_one_sub_le_of_le hlam (by nlinarith)).trans ?_
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [abs_mul, abs_of_nonneg hlam, mul_pow]
  by_cases h1 : |y| ≤ 1
  · rw [min_eq_sq_of_abs_le h1]
    exact (min_le_right _ _).trans (by nlinarith [sq_nonneg y, mul_nonneg hlam (sq_nonneg y)])
  · rw [min_eq_abs_of_not_le h1]
    exact (min_le_left _ _).trans (by nlinarith [abs_nonneg y, sq_nonneg lam])

private def smallJumpCutSet (k : ℕ) : Set ℝ := {y : ℝ | y ≤ 1 ∧ (1 : ℝ) / ((k : ℝ) + 1) ≤ |y|}

private lemma isFiniteMeasure_restrict_smallJumpCutSet {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (k : ℕ) : IsFiniteMeasure (ν.restrict (smallJumpCutSet k)) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact (measure_mono fun _ hy ↦ by simpa [Real.norm_eq_abs] using hy.2).trans_lt
        (hν.measure_norm_ge_lt_top (by positivity))⟩

private lemma lintegral_exp_smallJumpLaw_le {σ : ℝ} {ν : Measure ℝ} (hσ : 0 ≤ σ)
    (hν : IsLevyMeasure ν) (hint : Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν) {t : ℝ}
    (ht : 0 ≤ t) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (lam * y)) ∂(smallJumpLaw σ ν t) ≤
      ENNReal.ofReal (Real.exp (t * (σ ^ 2 * lam ^ 2 / 2 +
        ∫ y in Iic (1 : ℝ), (Real.exp (lam * y) - 1 - lam * y) ∂ν))) := by
  let approx : ℕ → Measure ℝ := fun k ↦
    let νk := ν.restrict (smallJumpCutSet k)
    gaussianReal 0 (t * σ ^ 2).toNNReal ∗
      (Measure.dirac (-(t * ∫ y, y ∂νk)) ∗ compoundPoissonSemigroup νk t.toNNReal)
  have hprob : ∀ k : ℕ, IsProbabilityMeasure (approx k) := fun k ↦ by
    let := isFiniteMeasure_restrict_smallJumpCutSet hν k; dsimp [approx]; infer_instance
  have hid_k : ∀ k : ℕ, Integrable (fun y : ℝ ↦ y) (ν.restrict (smallJumpCutSet k)) := fun k ↦ by
    let := isFiniteMeasure_restrict_smallJumpCutSet hν k
    refine ((hint.integrableOn (s := smallJumpCutSet k)).add (integrable_const (1 : ℝ))).mono'
      measurable_id.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    change ‖y‖ ≤ min |y| (y ^ 2) + 1; rw [Real.norm_eq_abs]
    by_cases hy : |y| ≤ 1
    · linarith [le_min (abs_nonneg y) (sq_nonneg y)]
    · rw [min_eq_abs_of_not_le hy]; linarith
  have htend_char : ∀ z : ℝ, Tendsto (fun k : ℕ ↦ charFun (approx k) z) atTop
      (𝓝 (charFun (smallJumpLaw σ ν t) z)) := fun z ↦ by
    have hck : ∀ k : ℕ, charFun (approx k) z =
        Complex.exp ((t : ℂ) * (-((σ ^ 2 / 2 * z ^ 2 : ℝ) : ℂ) + ∫ y in smallJumpCutSet k,
          (Complex.exp ((z * y : ℝ) * Complex.I) - 1 - ((z * y : ℝ) * Complex.I)) ∂ν)) := fun k ↦ by
      let := isFiniteMeasure_restrict_smallJumpCutSet hν k
      dsimp only [approx]
      rw [charFun_conv, charFun_gaussianReal, charFun_shifted_compoundPoisson (hid_k k) ht z,
        Real.coe_toNNReal (t * σ ^ 2) (mul_nonneg ht (sq_nonneg σ)), ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hck, charFun_smallJumpLaw_of_params hσ hν hint ht z]
    refine ((by fun_prop : Continuous fun w : ℂ ↦
      Complex.exp ((t : ℂ) * (-((σ ^ 2 / 2 * z ^ 2 : ℝ) : ℂ) + w))).tendsto _).comp ?_
    have hm : ∀ k : ℕ, MeasurableSet {y : ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ |y|} :=
      fun _ ↦ measurableSet_le measurable_const continuous_abs.measurable
    have hf := (integrable_cexp_sub_one_sub_linear hint z).integrableOn (s := Iic 1)
    simp_rw [show ∀ k : ℕ, (∫ y in smallJumpCutSet k,
        (Complex.exp ((z * y : ℝ) * Complex.I) - 1 - ((z * y : ℝ) * Complex.I)) ∂ν) =
        ∫ y in Iic (1 : ℝ), ({y : ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ |y|}).indicator
          (fun y ↦ Complex.exp ((z * y : ℝ) * Complex.I) - 1 - ((z * y : ℝ) * Complex.I)) y ∂ν
      from fun k ↦ by
        rw [integral_indicator (μ := ν.restrict (Iic 1)) (hm k), Measure.restrict_restrict (hm k)]
        congr 2; ext y; simp [smallJumpCutSet, and_comm]]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun y ↦
        ‖Complex.exp ((z * y : ℝ) * Complex.I) - 1 - ((z * y : ℝ) * Complex.I)‖)
      (fun k ↦ hf.aestronglyMeasurable.indicator (hm k)) hf.norm
      (fun _ ↦ ae_of_all _ fun y ↦ norm_indicator_le_norm_self _ _) ?_
    have hae : ∀ᵐ y ∂(ν.restrict (Iic 1)), y ≠ 0 := by
      rw [ae_iff]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (by simpa [not_not] using hν.1))
        bot_le
    filter_upwards [hae] with y hy
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (abs_pos.mpr hy)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ (indicator_of_mem
      ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le) _).symm⟩)
  let μseq : ℕ → ProbabilityMeasure ℝ :=
    fun k ↦ @Measure.toProbabilityMeasure _ _ (approx k) (hprob k)
  let μ₀ : ProbabilityMeasure ℝ := (smallJumpLaw σ ν t).toProbabilityMeasure
  obtain ⟨μlim, ⟨hchar_lim, htend_pm⟩, _⟩ :=
    TauCeti.exists_probabilityMeasure_of_tendsto_charFun (μ := μseq) continuous_charFun.continuousAt
      htend_char
  rw [show μlim = μ₀ from
    ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun hchar_lim)] at htend_pm
  have htend := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend_pm
  have hf_meas : Measurable (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (lam * y))) := by fun_prop
  have hexp_k : ∀ k : ℕ, ∫⁻ y, ENNReal.ofReal (Real.exp (lam * y)) ∂(approx k) =
      ENNReal.ofReal (Real.exp (t * (σ ^ 2 * lam ^ 2 / 2 +
        ∫ y in smallJumpCutSet k, (Real.exp (lam * y) - 1 - lam * y) ∂ν))) := fun k ↦ by
    set νk := ν.restrict (smallJumpCutSet k); let := isFiniteMeasure_restrict_smallJumpCutSet hν k
    have hconv : ∀ (μ₁ μ₂ : Measure ℝ) [SFinite μ₂],
        ∫⁻ z, ENNReal.ofReal (Real.exp (lam * z)) ∂(μ₁ ∗ μ₂) =
          (∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂μ₁) *
            (∫⁻ y, ENNReal.ofReal (Real.exp (lam * y)) ∂μ₂) := fun _ _ _ ↦ by
      rw [Measure.lintegral_conv hf_meas]
      simp_rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
        lintegral_const_mul _ hf_meas, lintegral_mul_const _ hf_meas]
    dsimp only [approx]; rw [hconv, hconv]
    have hgauss : ∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂(gaussianReal 0 (t * σ ^ 2).toNNReal) =
        ENNReal.ofReal (Real.exp (t * (σ ^ 2 * lam ^ 2 / 2))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal lam)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]; congr 1
      have hmgf := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := (t * σ ^ 2).toNNReal)) lam
      rw [mgf] at hmgf; exact hmgf.trans (by
        congr 1; simp [Real.coe_toNNReal (t * σ ^ 2) (mul_nonneg ht (sq_nonneg σ))]; ring)
    have hdir : ∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂(Measure.dirac (-(t * ∫ y, y ∂νk))) =
        ENNReal.ofReal (Real.exp (-(lam * (t * ∫ y, y ∂νk)))) := by
      rw [lintegral_dirac' _ hf_meas]; ring_nf
    have hcp : ∫⁻ y, ENNReal.ofReal (Real.exp (lam * y)) ∂(compoundPoissonSemigroup νk t.toNNReal) =
        ENNReal.ofReal (Real.exp (t * ∫ y, (Real.exp (lam * y) - 1) ∂νk)) := by
      by_cases hρ : νk Set.univ = 0
      · rw [Measure.measure_univ_eq_zero.mp hρ, compoundPoissonSemigroup_zero_measure]; simp
      rw [compoundPoissonSemigroup_def]; set q := ProbabilityTheory.cond νk Set.univ
      let : IsProbabilityMeasure q := cond_isProbabilityMeasure hρ
      have hsupp : νk (Ioi 1) = 0 := by
        rw [Measure.restrict_apply measurableSet_Ioi, show Ioi (1 : ℝ) ∩ smallJumpCutSet k = ∅ by
          ext y; simp only [mem_inter_iff, mem_Ioi, smallJumpCutSet, mem_ofPred_eq,
            mem_empty_iff_false, iff_false, not_and]; intro h1 h2 _; linarith]; simp
      have hexp_int : Integrable (fun y : ℝ ↦ Real.exp (lam * y)) q := by
        refine Integrable.of_bound (by fun_prop) (Real.exp lam) ?_
        have hae : ∀ᵐ y ∂q, y ≤ 1 := by
          rw [ae_iff, show {y : ℝ | ¬y ≤ 1} = Ioi 1 by ext y; simp]
          simp [q, ProbabilityTheory.cond, hsupp]
        filter_upwards [hae] with y hy
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (by nlinarith)
      set A : ℝ := ∫ y, Real.exp (lam * y) ∂q
      have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      have hq_lint : ∫⁻ y, ENNReal.ofReal (Real.exp (lam * y)) ∂q = ENNReal.ofReal A :=
        (ofReal_integral_eq_lintegral_ofReal hexp_int
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
      have hpow : ∀ n : ℕ, ∫⁻ z, ENNReal.ofReal (Real.exp (lam * z)) ∂(q.convolutionPower n) =
          ENNReal.ofReal (A ^ n) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Measure.lintegral_convolutionPower_succ q n _ hf_meas]
          simp_rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
            lintegral_const_mul _ hf_meas, hq_lint]
          rw [lintegral_mul_const _ hf_meas, ih,
            ← ENNReal.ofReal_mul (pow_nonneg hA_nn n), pow_succ]
      rw [TauCeti.Probability.lintegral_compoundPoissonMeasure]; simp_rw [hpow]
      set r : ℝ≥0 := (νk Set.univ).toNNReal * t.toNNReal
      rw [TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun n ↦ pow_nonneg hA_nn n) r
        (TauCeti.Probability.hasSum_pow_poissonMeasure r A)]; congr 1; congr 1
      have hmass : νk.real Set.univ ≠ 0 := by
        rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨hρ, measure_ne_top νk Set.univ⟩
      have hAq : A - 1 = (νk.real Set.univ)⁻¹ * ∫ y, (Real.exp (lam * y) - 1) ∂νk := by
        rw [show A - 1 = ∫ y, (Real.exp (lam * y) - 1) ∂q by
          dsimp only [A]
          rw [integral_sub hexp_int (integrable_const 1), integral_const, probReal_univ]; simp]
        simp only [q, ProbabilityTheory.cond, Measure.restrict_univ, integral_smul_measure,
          ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def]
      rw [show (r : ℝ) = νk.real Set.univ * t by
        simp [r, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal, Real.coe_toNNReal t ht,
          measureReal_def], hAq]
      field_simp [hmass]
    rw [hgauss, hdir, hcp, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]; congr 1; congr 1
    have h1 : Integrable (fun y : ℝ ↦ Real.exp (lam * y) - 1) νk := by
      refine Integrable.of_bound (by fun_prop) (Real.exp lam + 1) ?_
      filter_upwards [ae_restrict_of_forall_mem
        (measurableSet_Iic.inter (measurableSet_le measurable_const continuous_abs.measurable))
        fun _ hy ↦ hy.1] with y (hy : y ≤ 1)
      exact (norm_sub_le _ _).trans (by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one]; gcongr; nlinarith)
    change _ = t * (σ ^ 2 * lam ^ 2 / 2 + ∫ y, (Real.exp (lam * y) - 1 - lam * y) ∂νk)
    rw [integral_sub h1 ((hid_k k).const_mul lam), integral_const_mul]; ring
  set B : ℝ := Real.exp (t * (σ ^ 2 * lam ^ 2 / 2 +
    ∫ y in Iic (1 : ℝ), (Real.exp (lam * y) - 1 - lam * y) ∂ν))
  have htrunc : ∀ M : ℕ,
      ∫⁻ y, ENNReal.ofReal (min (Real.exp (lam * y)) (M : ℝ)) ∂(smallJumpLaw σ ν t) ≤
        ENNReal.ofReal B := fun M ↦ by
    let fM : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y ↦ min (Real.exp (lam * y)) (M : ℝ)) (by fun_prop) (M : ℝ) (fun y ↦ by
        rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le (Nat.cast_nonneg M))]
        exact min_le_right _ _)
    have hk_le : ∀ k : ℕ, ∫ y, fM y ∂(approx k) ≤ B := fun k ↦ by
      let := hprob k
      have h1 : ENNReal.ofReal (∫ y, fM y ∂(approx k)) ≤
          ∫⁻ y, ENNReal.ofReal (Real.exp (lam * y)) ∂(approx k) :=
        (ofReal_integral_eq_lintegral_ofReal (fM.integrable _)
          (ae_of_all _ fun _ ↦ le_min (Real.exp_pos _).le (Nat.cast_nonneg M))).trans_le
          (lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
      rw [hexp_k k] at h1
      have hset_le := setIntegral_mono_set (integrableOn_exp_sub_one_sub_Iic hint hlam)
        (ae_of_all _ fun y ↦ exp_sub_one_sub_nonneg (lam * y))
        (show smallJumpCutSet k ≤ᵐ[ν] Iic 1 from ae_of_all _ fun _ hy ↦ hy.1)
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp
        (h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith) ht))))
    exact (ofReal_integral_eq_lintegral_ofReal (fM.integrable _)
      (ae_of_all _ fun _ ↦ le_min (Real.exp_pos _).le (Nat.cast_nonneg M))).symm.trans_le
      (ENNReal.ofReal_le_ofReal (le_of_tendsto (htend fM) (Eventually.of_forall hk_le)))
  have hsup_eq : ∀ y : ℝ,
      (⨆ M : ℕ, ENNReal.ofReal (min (Real.exp (lam * y)) (M : ℝ))) =
        ENNReal.ofReal (Real.exp (lam * y)) := fun y ↦
    le_antisymm (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
      (let ⟨M, hM⟩ := exists_nat_ge (Real.exp (lam * y))
       le_iSup_of_le M (by rw [min_eq_left hM]))
  simp_rw [← hsup_eq]
  rw [lintegral_iSup' (f := fun M y ↦ ENNReal.ofReal (min (Real.exp (lam * y)) (M : ℝ)))
    (fun _ ↦ (by fun_prop : Measurable _).aemeasurable)
    (ae_of_all _ fun _ _ _ h12 ↦
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr h12)))]
  exact iSup_le htrunc

/-- Exponential integrability of `smallJumpLaw σ ν t` for all $\lambda \ge 0$. -/
theorem integrable_exp_mul_smallJumpLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) {t : ℝ}
    (ht : 0 ≤ t) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun y : ℝ ↦ Real.exp (lam * y)) (smallJumpLaw σ ν t) := by
  refine ⟨(by fun_prop : Continuous fun y : ℝ ↦ Real.exp (lam * y)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  exact (lintegral_congr fun y ↦ by rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]).trans_lt
    ((lintegral_exp_smallJumpLaw_le hX.sigma_nonneg hX.isLevyMeasure hX.integrable_min_abs_sq ht
      hlam).trans_lt ENNReal.ofReal_lt_top)

/-- **Laplace transform bound for `smallJumpLaw`** for all $t \ge 0$ and $\lambda \ge 0$. -/
theorem integral_exp_mul_smallJumpLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) {t : ℝ}
    (ht : 0 ≤ t) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ y, Real.exp (lam * y) ∂(smallJumpLaw σ ν t) ≤ Real.exp (t * (σ ^ 2 * lam ^ 2 / 2 +
      ∫ y in Iic (1 : ℝ), (Real.exp (lam * y) - 1 - lam * y) ∂ν)) := by
  have hl := lintegral_exp_smallJumpLaw_le hX.sigma_nonneg hX.isLevyMeasure
    hX.integrable_min_abs_sq ht hlam
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_smallJumpLaw hX ht hlam)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hl

end Papers.arxiv_2608_11637
