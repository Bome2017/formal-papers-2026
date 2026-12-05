module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Summability.StepanoffAlmostPeriodic
public import Papers.arxiv_2604_04162.Defs
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Complex.IsolatedSingularity
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Stepanoff Almost Periodic Laplace Pairs (`ex:almostperiodic`)

This module formalizes Example `ex:almostperiodic` (Section 5, L745–787) of
Fontinha–Buescu–Ramalho (`arXiv:2604.04162`):

1. **Unconditional Bochner–Fejér Stepanoff convergence (L775–785)**: for every Stepanoff almost
   periodic function $f : \mathbb{R} \to \mathbb{C}$, the half-line cutoffs `apRightFn f` and
   `apLeftFn f` satisfy `apRightFn f t - apLeftFn f t = f t`, and Bochner–Fejér trigonometric
   polynomials $S_N$ supported on `Fourier.bohrSpectrum f` converge to `apRightFn f - apLeftFn f`
   in `Fourier.stepanoffNorm` (`exists_bochnerFejer_transition_seq`).
2. **Half-plane Laplace integrability**: every Stepanoff almost periodic function $f$ has
   exponentially integrable Laplace kernels $t \mapsto e^{-s t} f(t)$ on $(0, \infty)$ for
   $\mathrm{Re}\,s > 0$ and on $(-\infty, 0]$ for $\mathrm{Re}\,s < 0$, inducing bilateral
   Laplace convergence for `apRightFn f` and `apLeftFn f`.
3. **Repaired Laplace-pair theorem for discrete spectrum and summable Bohr–Fourier series (repaired
   L765–773)**: the literal claim at L765–773 for *arbitrary* Stepanoff almost periodic functions
   fails when `Fourier.bohrSpectrum f` has finite accumulation points (see `Errata.lean`); under the
   sharp additional hypotheses of discrete spectrum and absolutely summable Bohr–Fourier
   coefficients, `apLaplaceSeries f` is meromorphic on $\mathbb{C}$, analytic off
   $\{i \lambda : \lambda \in \sigma(f)\}$, has simple poles at $s = i \lambda$ with residue
   `Fourier.bohrFourierCoeff f lam`, forms an absolutely continuous Laplace pair
   `(apLeftFn f, apRightFn f)` on $\Omega_{-\infty, \infty}$ with separatrix $\mathrm{Re}\,s = 0$,
   and recovers $f = f_r - f_l$ almost everywhere as its Bohr–Fourier series.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Example `\label{ex:almostperiodic}` (L745–787): `apRightFn`, `apLeftFn`,
    `exists_bochnerFejer_transition_seq`, `integrableOn_cexp_neg_mul_Ioi_of_stepanoff`,
    `integrableOn_cexp_neg_mul_Iic_of_stepanoff`, `apLaplaceSeries`,
    `meromorphicOn_apLaplaceSeries`, `analyticAt_apLaplaceSeries`,
    `isPoleOfOrderAt_apLaplaceSeries`, `residue_apLaplaceSeries`,
    `ae_eq_bohrFourierSeries`, `isAbsContLaplacePair_apLaplaceSeries`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Half-Line Cutoffs and Unconditional Bochner–Fejér Convergence (L775–785) -/

/-- Right half-line cutoff $f_r(t) = f(t) H(t)$ supported on $[0, \infty)$. -/
def apRightFn (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  if 0 ≤ t then f t else 0

/-- Function-level unfolding of `apRightFn`. -/
theorem apRightFn_def (f : ℝ → ℂ) :
    apRightFn f = fun t : ℝ ↦ if 0 ≤ t then f t else 0 := by unfold apRightFn; rfl

/-- Pointwise evaluation of `apRightFn`. -/
@[simp, grind =]
theorem apRightFn_apply (f : ℝ → ℂ) (t : ℝ) :
    apRightFn f t = if 0 ≤ t then f t else 0 := by unfold apRightFn; rfl

/-- Left half-line cutoff $f_l(t) = f(t) (H(t) - 1)$ supported on $(-\infty, 0)$. -/
def apLeftFn (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t < 0 then -f t else 0

/-- Function-level unfolding of `apLeftFn`. -/
theorem apLeftFn_def (f : ℝ → ℂ) :
    apLeftFn f = fun t : ℝ ↦ if t < 0 then -f t else 0 := by unfold apLeftFn; rfl

/-- Pointwise evaluation of `apLeftFn`. -/
@[simp, grind =]
theorem apLeftFn_apply (f : ℝ → ℂ) (t : ℝ) :
    apLeftFn f t = if t < 0 then -f t else 0 := by unfold apLeftFn; rfl

/-- Indicator representation of `apRightFn`. -/
theorem apRightFn_eq_indicator (f : ℝ → ℂ) :
    apRightFn f = (Ici (0 : ℝ)).indicator f := by
  ext t; simp [apRightFn_apply, indicator, mem_Ici]

/-- Indicator representation of `apLeftFn`. -/
theorem apLeftFn_eq_indicator (f : ℝ → ℂ) :
    apLeftFn f = (Iio (0 : ℝ)).indicator (-f) := by
  ext t; simp [apLeftFn_apply, indicator, mem_Iio]

/-- Pointwise transition decomposition $f_r(t) - f_l(t) = f(t)$. -/
theorem apRightFn_sub_apLeftFn (f : ℝ → ℂ) (t : ℝ) :
    apRightFn f t - apLeftFn f t = f t := by
  by_cases ht : 0 ≤ t
  · simp [apRightFn_apply, apLeftFn_apply, ht, not_lt.mpr ht]
  · simp [apRightFn_apply, apLeftFn_apply, ht, lt_of_not_ge ht]

/-- Function-level transition decomposition $f_r - f_l = f$. -/
theorem apRightFn_sub_apLeftFn_fun (f : ℝ → ℂ) :
    apRightFn f - apLeftFn f = f :=
  funext (apRightFn_sub_apLeftFn f)

/-- `apRightFn f` is locally integrable whenever `f` is locally integrable. -/
theorem locallyIntegrable_apRightFn {f : ℝ → ℂ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (apRightFn f) volume := by
  rw [apRightFn_eq_indicator]
  exact hf.indicator measurableSet_Ici

/-- `apLeftFn f` is locally integrable whenever `f` is locally integrable. -/
theorem locallyIntegrable_apLeftFn {f : ℝ → ℂ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (apLeftFn f) volume := by
  rw [apLeftFn_eq_indicator]
  exact hf.neg.indicator measurableSet_Iio

/-- **Unconditional Bochner–Fejér convergence in Stepanoff norm (L775–785)**: for any Stepanoff
almost periodic function $f : \mathbb{R} \to \mathbb{C}$, there exist finite subsets
$F_N \subseteq \sigma(f)$ and kernels $k_N : \mathbb{R} \to [0, 1]$ supported on $F_N$ such that
the Bochner–Fejér sums converge to `apRightFn f - apLeftFn f` in `Fourier.stepanoffNorm`. -/
theorem exists_bochnerFejer_transition_seq {f : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f) :
    ∃ (F : ℕ → Finset ℝ) (k : ℕ → ℝ → ℝ),
      (∀ N : ℕ, (↑(F N) ⊆ Fourier.bohrSpectrum f) ∧ (∀ lam, 0 ≤ k N lam ∧ k N lam ≤ 1) ∧
        (∀ lam ∉ F N, k N lam = 0)) ∧
      Tendsto (fun N : ℕ ↦ Fourier.stepanoffNorm (fun t : ℝ ↦
        (apRightFn f t - apLeftFn f t) -
          ∑ lam ∈ F N, ((k N lam : ℝ) : ℂ) * Fourier.bohrFourierCoeff f lam *
            Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ)))) atTop (𝓝 0) := by
  obtain ⟨F, k, hk_prop, htend⟩ := hf.exists_bochnerFejer_seq
  refine ⟨F, k, hk_prop, htend.congr fun N ↦ congrArg Fourier.stepanoffNorm (funext fun t ↦ ?_)⟩
  rw [apRightFn_sub_apLeftFn, Fourier.trigPolynomial_apply]
  congr 1
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  simp only [smul_eq_mul]
  ring

/-! ### Half-Plane Laplace Integrability of Stepanoff Almost Periodic Functions -/

private lemma integrableOn_cexp_neg_mul_Ioi_of_stepanoffENorm {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_fin : Fourier.stepanoffENorm f < ⊤)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (Ioi 0) volume := by
  refine ⟨((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ))).aestronglyMeasurable.mul hf_meas).restrict, ?_⟩
  have hcov : Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Ico (n : ℝ) ((n : ℝ) + 1) := fun t ht ↦
    mem_iUnion.mpr ⟨Nat.floor t, Nat.floor_le (le_of_lt ht), Nat.lt_floor_add_one t⟩
  let r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-s.re))
  have hr_lt_one : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have hterm (n : ℕ) :
      ∫⁻ t in Ico (n : ℝ) ((n : ℝ) + 1), ‖Complex.exp (-s * (t : ℂ)) * f t‖ₑ ≤
        r ^ n * Fourier.stepanoffENorm f := by
    have hpt : ∀ t ∈ Ico (n : ℝ) ((n : ℝ) + 1),
        ‖Complex.exp (-s * (t : ℂ)) * f t‖ₑ ≤ r ^ n * ‖f t‖ₑ := fun t ht ↦ by
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
      gcongr
      calc ENNReal.ofReal (Real.exp (-s.re * t))
          ≤ ENNReal.ofReal (Real.exp (-s.re) ^ n) := ENNReal.ofReal_le_ofReal <| by
              rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
        _ = r ^ n := by dsimp [r]; rw [ENNReal.ofReal_pow (Real.exp_pos _).le n]
    calc ∫⁻ t in Ico (n : ℝ) ((n : ℝ) + 1), ‖Complex.exp (-s * (t : ℂ)) * f t‖ₑ
        ≤ ∫⁻ t in Ico (n : ℝ) ((n : ℝ) + 1), r ^ n * ‖f t‖ₑ :=
          setLIntegral_mono' measurableSet_Ico hpt
      _ = r ^ n * ∫⁻ t in Ico (n : ℝ) ((n : ℝ) + 1), ‖f t‖ₑ :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      _ ≤ r ^ n * Fourier.stepanoffENorm f := by
          gcongr; exact Fourier.setLIntegral_Ico_enorm_le_stepanoffENorm f n
  have hsum_lt : (∑' n : ℕ, r ^ n * Fourier.stepanoffENorm f) < ⊤ := by
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr_lt_one)) hf_fin
  change ∫⁻ t in Ioi (0 : ℝ), ‖Complex.exp (-s * (t : ℂ)) * f t‖ₑ < ⊤
  calc ∫⁻ t in Ioi (0 : ℝ), ‖Complex.exp (-s * (t : ℂ)) * f t‖ₑ
      ≤ ∫⁻ t in ⋃ n : ℕ, Ico (n : ℝ) ((n : ℝ) + 1), ‖Complex.exp (-s * (t : ℂ)) * f t‖ₑ :=
        lintegral_mono_set hcov
    _ ≤ ∑' n : ℕ, ∫⁻ t in Ico (n : ℝ) ((n : ℝ) + 1), ‖Complex.exp (-s * (t : ℂ)) * f t‖ₑ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, r ^ n * Fourier.stepanoffENorm f := tsum_le_tsum hterm
    _ < ⊤ := hsum_lt

private lemma stepanoffENorm_neg_arg_le {f : ℝ → ℂ} :
    Fourier.stepanoffENorm (fun t : ℝ ↦ f (-t)) ≤ Fourier.stepanoffENorm f := by
  refine Fourier.stepanoffENorm_le_iff.mpr fun x ↦ ?_
  have hmp : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hemb : MeasurableEmbedding (fun t : ℝ ↦ -t) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' Ioc (-x - 1) (-x) = Ico x (x + 1) := by
    ext t; simp only [mem_preimage, mem_Ioc, mem_Ico]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  have heq : ∫⁻ t in Ico x (x + 1), ‖f (-t)‖ₑ = ∫⁻ u in Ioc (-x - 1) (-x), ‖f u‖ₑ := by
    rw [← hpre]
    exact hmp.setLIntegral_comp_preimage_emb hemb (fun u ↦ ‖f u‖ₑ) (Ioc (-x - 1) (-x))
  rw [heq, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
  simpa [sub_add_cancel] using Fourier.setLIntegral_Ico_enorm_le_stepanoffENorm f (-x - 1)

/-- For any Stepanoff almost periodic function $f$, $t \mapsto e^{-s t} f(t)$ is Lebesgue
integrable on $(0, \infty)$ whenever $\mathrm{Re}\,s > 0$. -/
theorem integrableOn_cexp_neg_mul_Ioi_of_stepanoff {f : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (Ioi 0) volume :=
  integrableOn_cexp_neg_mul_Ioi_of_stepanoffENorm
    hf.locallyIntegrable.aestronglyMeasurable hf.stepanoffENorm_lt_top hs

/-- For any Stepanoff almost periodic function $f$, $t \mapsto e^{-s t} f(t)$ is Lebesgue
integrable on $(-\infty, 0]$ whenever $\mathrm{Re}\,s < 0$. -/
theorem integrableOn_cexp_neg_mul_Iic_of_stepanoff {f : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f) {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (Iic 0) volume := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hemb : MeasurableEmbedding (fun t : ℝ ↦ -t) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hIoi := integrableOn_cexp_neg_mul_Ioi_of_stepanoffENorm
    (hf.locallyIntegrable.aestronglyMeasurable.comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving)
    (stepanoffENorm_neg_arg_le.trans_lt hf.stepanoffENorm_lt_top)
    (by simpa using neg_pos.mpr hs : 0 < (-s).re)
  have hcomp : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(-s) * ((-t : ℝ) : ℂ)) * f (-(-t)))
      (Iio 0) volume := by
    rw [← show (fun t : ℝ ↦ -t) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) from by ext t; simp]
    exact (hmp.integrableOn_comp_preimage hemb).mpr hIoi
  exact (integrableOn_Iic_iff_integrableOn_Iio).mpr <|
    hcomp.congr_fun (fun t _ ↦ by simp [Complex.ofReal_neg, mul_neg, neg_mul]) measurableSet_Iio

private lemma cexp_neg_mul_apRightFn_eq (f : ℝ → ℂ) (s : ℂ) :
    (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * apRightFn f t) =
      (Ici (0 : ℝ)).indicator (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) := by
  ext t
  by_cases ht : 0 ≤ t <;> simp [apRightFn_apply, indicator_of_mem, indicator_of_notMem, ht]

private lemma cexp_neg_mul_apLeftFn_eq (f : ℝ → ℂ) (s : ℂ) :
    (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * apLeftFn f t) =
      (Iio (0 : ℝ)).indicator (fun t : ℝ ↦ -(Complex.exp (-s * (t : ℂ)) * f t)) := by
  ext t
  by_cases ht : t < 0 <;> simp [apLeftFn_apply, indicator_of_mem, indicator_of_notMem, ht]

/-- For any Stepanoff almost periodic function $f$, $t \mapsto e^{-s t} f_r(t)$ is integrable on
$\mathbb{R}$ whenever $\mathrm{Re}\,s > 0$. -/
theorem integrable_cexp_neg_mul_apRightFn {f : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * apRightFn f t) volume := by
  rw [cexp_neg_mul_apRightFn_eq, integrable_indicator_iff measurableSet_Ici]
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (integrableOn_cexp_neg_mul_Ioi_of_stepanoff hf hs)

/-- For any Stepanoff almost periodic function $f$, $t \mapsto e^{-s t} f_l(t)$ is integrable on
$\mathbb{R}$ whenever $\mathrm{Re}\,s < 0$. -/
theorem integrable_cexp_neg_mul_apLeftFn {f : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f) {s : ℂ} (hs : s.re < 0) :
    Integrable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * apLeftFn f t) volume := by
  rw [cexp_neg_mul_apLeftFn_eq, integrable_indicator_iff measurableSet_Iio]
  exact ((integrableOn_Iic_iff_integrableOn_Iio).mp
    (integrableOn_cexp_neg_mul_Iic_of_stepanoff hf hs)).neg

private lemma tendsto_intervalIntegral_of_integrable {h : ℝ → ℂ} (hh : Integrable h volume) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, h t) (atBot ×ˢ atTop) (𝓝 (∫ t : ℝ, h t)) := by
  have htop := intervalIntegral_tendsto_integral_Ioi 0 hh.integrableOn tendsto_id
  have hbot := intervalIntegral_tendsto_integral_Iic 0 hh.integrableOn tendsto_id
  have hsplit : ∫ t : ℝ, h t = (∫ t in Iic (0 : ℝ), h t) + ∫ t in Ioi (0 : ℝ), h t := by
    rw [← setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl) measurableSet_Ioi
      hh.integrableOn hh.integrableOn, Iic_union_Ioi, setIntegral_univ]
  rw [hsplit]
  refine ((hbot.comp tendsto_fst).add (htop.comp tendsto_snd)).congr fun p ↦ ?_
  exact intervalIntegral.integral_add_adjacent_intervals hh.intervalIntegrable hh.intervalIntegrable

/-- Bilateral Laplace convergence of `apRightFn f` on the right half-plane $\mathrm{Re}\,s > 0$. -/
theorem tendsto_bilateral_cexp_apRightFn {f : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, Complex.exp (-s * (t : ℂ)) * apRightFn f t)
      (atBot ×ˢ atTop) (𝓝 (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t)) := by
  have heq_int : (∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * apRightFn f t) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t := by
    rw [cexp_neg_mul_apRightFn_eq, integral_indicator measurableSet_Ici,
      integral_Ici_eq_integral_Ioi]
  rw [← heq_int]
  exact tendsto_intervalIntegral_of_integrable (integrable_cexp_neg_mul_apRightFn hf hs)

/-- Bilateral Laplace convergence of `apLeftFn f` on the left half-plane $\mathrm{Re}\,s < 0$. -/
theorem tendsto_bilateral_cexp_apLeftFn {f : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f) {s : ℂ} (hs : s.re < 0) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, Complex.exp (-s * (t : ℂ)) * apLeftFn f t)
      (atBot ×ˢ atTop) (𝓝 (-∫ t in Iic (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t)) := by
  have heq_int : (∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * apLeftFn f t) =
      -∫ t in Iic (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t := by
    rw [cexp_neg_mul_apLeftFn_eq, integral_indicator measurableSet_Iio, integral_neg]
    exact congrArg Neg.neg (setIntegral_congr_set Iio_ae_eq_Iic)
  rw [← heq_int]
  exact tendsto_intervalIntegral_of_integrable (integrable_cexp_neg_mul_apLeftFn hf hs)

/-! ### Uniqueness of Bohr–Fourier Coefficients and Series Transition Identity -/

/-- If all Bohr–Fourier coefficients of a Stepanoff almost periodic function $h$ vanish, then
`Fourier.stepanoffNorm h = 0`. -/
theorem stepanoffNorm_eq_zero_of_bohrFourierCoeff_eq_zero {h : ℝ → ℂ}
    (hh : Fourier.IsStepanoffAlmostPeriodic h)
    (hcoeff : ∀ lam : ℝ, Fourier.bohrFourierCoeff h lam = 0) :
    Fourier.stepanoffNorm h = 0 := by
  refine le_antisymm ?_ (Fourier.stepanoffNorm_nonneg h)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨F, k, _, _, hnorm⟩ := hh.exists_bochnerFejer_approx hε
  have hzero : (fun t : ℝ ↦ h t -
      Fourier.trigPolynomial F (fun lam ↦ ((k lam : ℝ) : ℂ) • Fourier.bohrFourierCoeff h lam)
        t) = h := by
    ext t
    simp [Fourier.trigPolynomial_apply, hcoeff]
  rw [hzero] at hnorm
  linarith

/-- If all Bohr–Fourier coefficients of a Stepanoff almost periodic function $h$ vanish, then
$h = 0$ Lebesgue almost everywhere on $\mathbb{R}$. -/
theorem ae_eq_zero_of_isStepanoffAlmostPeriodic_of_bohrFourierCoeff_eq_zero {h : ℝ → ℂ}
    (hh : Fourier.IsStepanoffAlmostPeriodic h)
    (hcoeff : ∀ lam : ℝ, Fourier.bohrFourierCoeff h lam = 0) :
    h =ᵐ[volume] 0 := by
  have henorm : Fourier.stepanoffENorm h = 0 := by
    have hto := stepanoffNorm_eq_zero_of_bohrFourierCoeff_eq_zero hh hcoeff
    rw [Fourier.stepanoffNorm_def, ENNReal.toReal_eq_zero_iff] at hto
    exact hto.resolve_right hh.stepanoffENorm_lt_top.ne
  have hunit : ∀ n : ℤ, ∀ᵐ t ∂volume, t ∈ Ico (n : ℝ) ((n : ℝ) + 1) → h t = 0 := by
    intro n
    have hlint : ∫⁻ t in Ico (n : ℝ) ((n : ℝ) + 1), ‖h t‖ₑ = 0 :=
      le_antisymm
        ((Fourier.setLIntegral_Ico_enorm_le_stepanoffENorm h n).trans_eq henorm)
        bot_le
    have hae : ∀ᵐ t ∂(volume.restrict (Ico (n : ℝ) ((n : ℝ) + 1))), ‖h t‖ₑ = 0 :=
      (lintegral_eq_zero_iff' hh.locallyIntegrable.aestronglyMeasurable.eNorm.restrict).mp hlint
    rw [ae_restrict_iff' measurableSet_Ico] at hae
    filter_upwards [hae] with t ht hmem
    exact eNorm_eq_zero.mp (ht hmem)
  filter_upwards [ae_all_iff.mpr hunit] with t ht
  exact ht (Int.floor t) ⟨Int.floor_le t, Int.lt_floor_add_one t⟩

/-- **Uniqueness of Bohr–Fourier coefficients** for Stepanoff almost periodic functions: if two
Stepanoff almost periodic functions have identical Bohr–Fourier coefficients, they agree Lebesgue
almost everywhere on $\mathbb{R}$. -/
theorem ae_eq_of_isStepanoffAlmostPeriodic_of_bohrFourierCoeff_eq {f g : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f) (hg : Fourier.IsStepanoffAlmostPeriodic g)
    (hcoeff : ∀ lam : ℝ, Fourier.bohrFourierCoeff f lam = Fourier.bohrFourierCoeff g lam) :
    f =ᵐ[volume] g := by
  have hsub : (f - g) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_isStepanoffAlmostPeriodic_of_bohrFourierCoeff_eq_zero (hf.sub hg) ?_
    intro lam
    rw [hf.bohrFourierCoeff_sub hg lam, hcoeff lam, sub_self]
  filter_upwards [hsub] with t ht
  exact sub_eq_zero.mp ht

private lemma continuous_tsum_bohrSeries {a : ℝ → ℂ} (hsum : Summable fun lam : ℝ ↦ ‖a lam‖) :
    Continuous fun t : ℝ ↦ ∑' lam : ℝ, a lam * Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ)) := by
  refine continuous_tsum (u := fun lam : ℝ ↦ ‖a lam‖) (fun lam ↦ by fun_prop) hsum ?_
  intro lam t
  rw [norm_mul, Complex.norm_exp]
  have hre : ((lam : ℂ) * Complex.I * (t : ℂ)).re = 0 := by simp [mul_assoc]
  rw [hre, Real.exp_zero, mul_one]

private lemma norm_tsum_bohrSeries_sub_trigPolynomial_le {a : ℝ → ℂ}
    (hsum : Summable fun lam : ℝ ↦ ‖a lam‖) (S : Finset ℝ) (t : ℝ) :
    ‖(∑' lam : ℝ, a lam * Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ))) -
        Fourier.trigPolynomial S a t‖ ≤
      ∑' lam : ↑((S : Set ℝ)ᶜ), ‖a lam.1‖ := by
  let term : ℝ → ℂ := fun lam ↦ a lam * Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ))
  have hterm_norm (lam : ℝ) : ‖term lam‖ = ‖a lam‖ := by
    dsimp [term]
    rw [norm_mul, Complex.norm_exp]
    have hre : ((lam : ℂ) * Complex.I * (t : ℂ)).re = 0 := by simp [mul_assoc]
    rw [hre, Real.exp_zero, mul_one]
  have hterm_sum : Summable term :=
    hsum.of_norm_bounded (fun lam ↦ (hterm_norm lam).le)
  have hdiff : (∑' lam : ℝ, term lam) - Fourier.trigPolynomial S a t =
      ∑' lam : ↑((S : Set ℝ)ᶜ), term lam.1 := by
    rw [Fourier.trigPolynomial_complex_apply,
      ← hterm_sum.sum_add_tsum_compl (s := S), add_sub_cancel_left]
  rw [hdiff]
  have hsub_sum : Summable fun lam : ↑((S : Set ℝ)ᶜ) ↦ ‖term lam.1‖ := by
    simpa [Function.comp_def, hterm_norm] using hsum.comp_injective Subtype.coe_injective
  refine (norm_tsum_le_tsum_norm hsub_sum).trans_eq ?_
  exact tsum_congr fun lam ↦ hterm_norm lam.1

private lemma exists_finset_tail_lt {a : ℝ → ℂ} (hsum : Summable fun lam : ℝ ↦ ‖a lam‖)
    (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset ℝ, μ ∈ S ∧ ∑' lam : ↑((S : Set ℝ)ᶜ), ‖a lam.1‖ < δ := by
  have htend : Tendsto (fun S : Finset ℝ ↦ ∑ lam ∈ S, ‖a lam‖) atTop
      (𝓝 (∑' lam : ℝ, ‖a lam‖)) := hsum.hasSum
  obtain ⟨S₀, hS₀⟩ := (htend.eventually (Metric.ball_mem_nhds _ hδ)).exists
  let S : Finset ℝ := insert μ S₀
  have hle_sum : ∑ lam ∈ S₀, ‖a lam‖ ≤ ∑ lam ∈ S, ‖a lam‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert μ S₀)
      (fun _ _ _ ↦ norm_nonneg _)
  have hsplit₀ := hsum.sum_add_tsum_compl (s := S₀)
  have htail₀ : 0 ≤ ∑' lam : ↑((S₀ : Set ℝ)ᶜ), ‖a lam.1‖ :=
    tsum_nonneg fun _ ↦ norm_nonneg _
  have hdist : dist (∑ lam ∈ S₀, ‖a lam‖) (∑' lam : ℝ, ‖a lam‖) < δ := hS₀
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith)] at hdist
  have hsplit := hsum.sum_add_tsum_compl (s := S)
  refine ⟨S, Finset.mem_insert_self μ S₀, ?_⟩
  linarith

private lemma isStepanoffAlmostPeriodic_tsum_bohrSeries {a : ℝ → ℂ}
    (hsum : Summable fun lam : ℝ ↦ ‖a lam‖) :
    Fourier.IsStepanoffAlmostPeriodic
      (fun t : ℝ ↦ ∑' lam : ℝ, a lam * Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ))) := by
  rw [Fourier.isStepanoffAlmostPeriodic_iff]
  refine ⟨(continuous_tsum_bohrSeries hsum).locallyIntegrable, fun ε hε ↦ ?_⟩
  obtain ⟨S, -, htail⟩ := exists_finset_tail_lt hsum 0 (half_pos hε)
  refine ⟨S, a, (Fourier.stepanoffENorm_le_of_norm_le
    (fun t ↦ (norm_tsum_bohrSeries_sub_trigPolynomial_le hsum S t).trans htail.le)).trans_lt ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)

private lemma bohrFourierCoeff_tsum_bohrSeries {a : ℝ → ℂ}
    (hsum : Summable fun lam : ℝ ↦ ‖a lam‖) (μ : ℝ) :
    Fourier.bohrFourierCoeff
      (fun t : ℝ ↦ ∑' lam : ℝ, a lam * Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ))) μ =
      a μ := by
  let g : ℝ → ℂ := fun t ↦ ∑' lam : ℝ, a lam * Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ))
  have hg : Fourier.IsStepanoffAlmostPeriodic g := isStepanoffAlmostPeriodic_tsum_bohrSeries hsum
  have hnorm_zero : ‖Fourier.bohrFourierCoeff g μ - a μ‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨S, hμS, htail⟩ := exists_finset_tail_lt hsum μ hε
    have hstep_le : Fourier.stepanoffNorm (g - Fourier.trigPolynomial S a) ≤
        ∑' lam : ↑((S : Set ℝ)ᶜ), ‖a lam.1‖ :=
      Fourier.stepanoffNorm_le_of_norm_le
        (norm_tsum_bohrSeries_sub_trigPolynomial_le hsum S)
    have hcoeff_sub : Fourier.bohrFourierCoeff (g - Fourier.trigPolynomial S a) μ =
        Fourier.bohrFourierCoeff g μ - a μ := by
      rw [hg.bohrFourierCoeff_sub (Fourier.isStepanoffAlmostPeriodic_trigPolynomial S a) μ,
        Fourier.bohrFourierCoeff_trigPolynomial,
        ite_eq_left_iff.mpr fun h ↦ absurd hμS h]
    have hbd := (hg.sub
      (Fourier.isStepanoffAlmostPeriodic_trigPolynomial S a)).norm_bohrFourierCoeff_le_stepanoffNorm
        μ
    rw [hcoeff_sub] at hbd
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-- **Bohr–Fourier series representation**: if $f$ is Stepanoff almost periodic with absolutely
summable Bohr–Fourier coefficients, then $f$ agrees almost everywhere with its Bohr–Fourier series.
-/
theorem ae_eq_bohrFourierSeries {f : ℝ → ℂ} (hf : Fourier.IsStepanoffAlmostPeriodic f)
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖) :
    f =ᵐ[volume] fun t : ℝ ↦
      ∑' lam : ℝ, Fourier.bohrFourierCoeff f lam *
        Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ)) :=
  ae_eq_of_isStepanoffAlmostPeriodic_of_bohrFourierCoeff_eq hf
    (isStepanoffAlmostPeriodic_tsum_bohrSeries hsum)
    (fun lam ↦ (bohrFourierCoeff_tsum_bohrSeries hsum lam).symm)

/-- **Transition identity for `apRightFn f - apLeftFn f`**: under absolutely summable Bohr–Fourier
coefficients, `apRightFn f - apLeftFn f` agrees almost everywhere with its Bohr–Fourier series. -/
theorem apRightFn_sub_apLeftFn_ae_eq_bohrFourierSeries {f : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f)
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖) :
    (fun t : ℝ ↦ apRightFn f t - apLeftFn f t) =ᵐ[volume] fun t : ℝ ↦
      ∑' lam : ℝ, Fourier.bohrFourierCoeff f lam *
        Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ)) := by
  simpa only [apRightFn_sub_apLeftFn] using ae_eq_bohrFourierSeries hf hsum

/-! ### Repaired Laplace Pair for Discrete Spectrum and Summable Coefficients (L765–773) -/

/-- The meromorphic Bohr–Fourier Laplace series
$F(s) = \sum_{\lambda \in \mathbb{R}} \frac{a(f, \lambda)}{s - i\lambda}$. -/
def apLaplaceSeries (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∑' lam : ℝ, Fourier.bohrFourierCoeff f lam / (s - (lam : ℂ) * Complex.I)

/-- Function-level unfolding of `apLaplaceSeries`. -/
theorem apLaplaceSeries_def (f : ℝ → ℂ) :
    apLaplaceSeries f = fun s : ℂ ↦
      ∑' lam : ℝ, Fourier.bohrFourierCoeff f lam / (s - (lam : ℂ) * Complex.I) := by
  unfold apLaplaceSeries; rfl

/-- Pointwise evaluation of `apLaplaceSeries`. -/
@[simp, grind =]
theorem apLaplaceSeries_apply (f : ℝ → ℂ) (s : ℂ) :
    apLaplaceSeries f s =
      ∑' lam : ℝ, Fourier.bohrFourierCoeff f lam / (s - (lam : ℂ) * Complex.I) := by
  unfold apLaplaceSeries; rfl

private lemma sub_im_le_norm_sub_mul_I_of_notMem_Icc {s : ℂ} {R lam : ℝ} (hR : 0 ≤ R)
    (hnot : lam ∉ Icc (-R) R) :
    R - |s.im| ≤ ‖s - (lam : ℂ) * Complex.I‖ := by
  have hR_lt : R < |lam| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hgt
  have him_diff : (s - (lam : ℂ) * Complex.I).im = s.im - lam := by simp
  calc R - |s.im| ≤ |lam| - |s.im| := by linarith
    _ ≤ |lam - s.im| := abs_sub_abs_le_abs_sub lam s.im
    _ = |s.im - lam| := abs_sub_comm lam s.im
    _ = |(s - (lam : ℂ) * Complex.I).im| := by rw [him_diff]
    _ ≤ ‖s - (lam : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _

private lemma norm_div_sub_mul_I_le {f : ℝ → ℂ} {s : ℂ} {R C : ℝ}
    (hdisc : (Fourier.bohrSpectrum f ∩ Icc (-R) R).Finite) (hC : 0 < C)
    (hbd : C ≤ R - |s.im|) {lam : ℝ} (hnot : lam ∉ hdisc.toFinset) :
    ‖Fourier.bohrFourierCoeff f lam / (s - (lam : ℂ) * Complex.I)‖ ≤
      ‖Fourier.bohrFourierCoeff f lam‖ / C := by
  by_cases ha : Fourier.bohrFourierCoeff f lam = 0
  · simp [ha]
  · have hnot_Icc : lam ∉ Icc (-R) R := fun hmem ↦ hnot
      (hdisc.mem_toFinset.mpr ⟨(Fourier.mem_bohrSpectrum_iff f lam).mpr ha, hmem⟩)
    have hden : C ≤ ‖s - (lam : ℂ) * Complex.I‖ :=
      hbd.trans (sub_im_le_norm_sub_mul_I_of_notMem_Icc (by linarith [abs_nonneg s.im]) hnot_Icc)
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hC hden

private lemma exists_local_decomp_apLaplaceSeries {f : ℝ → ℂ}
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖)
    (hdisc : ∀ R : ℝ, (Fourier.bohrSpectrum f ∩ Set.Icc (-R) R).Finite) (s₀ : ℂ) :
    ∃ (F : Finset ℝ) (tail : ℂ → ℂ),
      (↑F = Fourier.bohrSpectrum f ∩ Icc (-(|s₀.im| + 1)) (|s₀.im| + 1)) ∧
      AnalyticAt ℂ tail s₀ ∧
      apLaplaceSeries f =ᶠ[𝓝 s₀]
        fun s : ℂ ↦
          (∑ lam ∈ F, Fourier.bohrFourierCoeff f lam / (s - (lam : ℂ) * Complex.I)) +
            tail s := by
  let R : ℝ := |s₀.im| + 1
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  let F : Finset ℝ := (hdisc R).toFinset
  let a : ℝ → ℂ := Fourier.bohrFourierCoeff f
  let tailTerm : ℝ → ℂ → ℂ := fun lam s ↦
    if lam ∈ F then 0 else a lam / (s - (lam : ℂ) * Complex.I)
  let tail : ℂ → ℂ := fun s ↦ ∑' lam : ℝ, tailTerm lam s
  have him_lt : ∀ s ∈ Metric.ball s₀ (1 / 2), |s.im| < R - 1 / 2 := fun s hs ↦ by
    have him : |s.im - s₀.im| < 1 / 2 := (Complex.abs_im_le_norm (s - s₀)).trans_lt
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hs)
    have htri := abs_add_le (s.im - s₀.im) s₀.im
    rw [sub_add_cancel] at htri
    linarith
  have htail_bd : ∀ lam : ℝ, ∀ s ∈ Metric.ball s₀ (1 / 2), ‖tailTerm lam s‖ ≤ 2 * ‖a lam‖ := by
    intro lam s hs
    dsimp [tailTerm]
    split_ifs with hmem
    · rw [norm_zero]; positivity
    · have hbd := norm_div_sub_mul_I_le (s := s) (hdisc R) (by positivity : (0 : ℝ) < 1 / 2)
        (by linarith [him_lt s hs]) hmem
      linarith
  have htail_diff : ∀ lam : ℝ, ∀ s ∈ Metric.ball s₀ (1 / 2),
      DifferentiableAt ℂ (tailTerm lam) s := by
    intro lam s hs
    by_cases hmem : lam ∈ F
    · rw [show tailTerm lam = fun _ ↦ 0 from funext fun z ↦ by simp [tailTerm, hmem]]
      exact differentiableAt_const 0
    · rw [show tailTerm lam = fun z ↦ a lam / (z - (lam : ℂ) * Complex.I) from
        funext fun z ↦ by simp [tailTerm, hmem]]
      by_cases ha_ne : a lam = 0
      · simp [ha_ne]
      · have hnot_Icc : lam ∉ Icc (-R) R := fun hm ↦ hmem
          ((hdisc R).mem_toFinset.mpr ⟨(Fourier.mem_bohrSpectrum_iff f lam).mpr ha_ne, hm⟩)
        have hden_ne : s - (lam : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
          have h1 := sub_im_le_norm_sub_mul_I_of_notMem_Icc (s := s) hR_nn hnot_Icc
          rw [h0, norm_zero] at h1
          linarith [him_lt s hs]
        exact (differentiableAt_const (a lam)).div
          (differentiableAt_id.sub (differentiableAt_const _)) hden_ne
  have hloc : SummableLocallyUniformlyOn tailTerm (Metric.ball s₀ (1 / 2)) := by
    refine SummableLocallyUniformlyOn_of_locally_bounded Metric.isOpen_ball fun K hK _ ↦
      ⟨fun lam ↦ 2 * ‖a lam‖, hsum.mul_left 2, fun lam s hs ↦ htail_bd lam s (hK hs)⟩
  have htail_an : AnalyticAt ℂ tail s₀ :=
    (hloc.differentiableOn Metric.isOpen_ball htail_diff).analyticAt
      (Metric.ball_mem_nhds s₀ (by norm_num))
  refine ⟨F, tail, (hdisc R).coe_toFinset, htail_an, Filter.eventuallyEq_of_mem
    (Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 2)) fun s hs ↦ ?_⟩
  let headTerm : ℝ → ℂ := fun lam ↦
    if lam ∈ F then a lam / (s - (lam : ℂ) * Complex.I) else 0
  have hhead_sum : Summable headTerm :=
    summable_of_ne_finset_zero (s := F) fun lam hlam ↦ by simp [headTerm, hlam]
  have htail_sum : Summable (fun lam ↦ tailTerm lam s) :=
    (hsum.mul_left 2).of_norm_bounded (fun lam ↦ htail_bd lam s hs)
  have hadd : (fun lam : ℝ ↦ headTerm lam + tailTerm lam s) =
      fun lam : ℝ ↦ a lam / (s - (lam : ℂ) * Complex.I) := by
    ext lam; dsimp [headTerm, tailTerm]; split_ifs <;> simp
  have hhead_eq : ∑' lam : ℝ, headTerm lam =
      ∑ lam ∈ F, a lam / (s - (lam : ℂ) * Complex.I) := by
    rw [tsum_eq_sum (s := F) fun lam hlam ↦ by simp [headTerm, hlam]]
    exact Finset.sum_congr rfl fun lam hlam ↦ by simp [headTerm, hlam]
  conv_lhs =>
    rw [apLaplaceSeries_apply, ← hadd, hhead_sum.tsum_add htail_sum, hhead_eq]

/-- Pointwise summability of `apLaplaceSeries f s` away from
$\{i \lambda : \lambda \in \sigma(f)\}$ under discrete spectrum and summable Bohr–Fourier
coefficients. -/
theorem summable_apLaplaceSeries {f : ℝ → ℂ}
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖)
    (hdisc : ∀ R : ℝ, (Fourier.bohrSpectrum f ∩ Set.Icc (-R) R).Finite)
    {s : ℂ} (hs : s ∉ {z : ℂ | ∃ lam ∈ Fourier.bohrSpectrum f, z = (lam : ℂ) * Complex.I}) :
    Summable fun lam : ℝ ↦ Fourier.bohrFourierCoeff f lam / (s - (lam : ℂ) * Complex.I) := by
  let R : ℝ := |s.im| + 1
  let F : Finset ℝ := (hdisc R).toFinset
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hlow : ∃ c : ℝ, 0 < c ∧ ∀ lam ∈ Fourier.bohrSpectrum f,
      c ≤ ‖s - (lam : ℂ) * Complex.I‖ := by
    by_cases hne : F.Nonempty
    · refine ⟨min 1 (F.inf' hne fun lam ↦ ‖s - (lam : ℂ) * Complex.I‖), ?_, fun lam hlam ↦ ?_⟩
      · refine lt_min zero_lt_one ((Finset.lt_inf'_iff hne).2 fun lam hlam ↦ ?_)
        have hmem : lam ∈ Fourier.bohrSpectrum f := ((hdisc R).mem_toFinset.mp hlam).1
        exact norm_pos_iff.mpr fun h0 ↦ hs ⟨lam, hmem, sub_eq_zero.mp h0⟩
      · by_cases hmem : lam ∈ F
        · exact (min_le_right _ _).trans (Finset.inf'_le _ hmem)
        · have hnot_Icc : lam ∉ Icc (-R) R := fun hm ↦
            hmem ((hdisc R).mem_toFinset.mpr ⟨hlam, hm⟩)
          have h1 : 1 ≤ ‖s - (lam : ℂ) * Complex.I‖ := by
            have hsub := sub_im_le_norm_sub_mul_I_of_notMem_Icc (s := s) hR_nn hnot_Icc
            dsimp [R] at hsub
            linarith
          exact (min_le_left _ _).trans h1
    · refine ⟨1, zero_lt_one, fun lam hlam ↦ ?_⟩
      have hnot_F : lam ∉ F := fun hm ↦ hne ⟨lam, hm⟩
      have hnot_Icc : lam ∉ Icc (-R) R := fun hm ↦
        hnot_F ((hdisc R).mem_toFinset.mpr ⟨hlam, hm⟩)
      have hsub := sub_im_le_norm_sub_mul_I_of_notMem_Icc (s := s) hR_nn hnot_Icc
      dsimp [R] at hsub
      linarith
  obtain ⟨c, hc, hbd⟩ := hlow
  refine (hsum.div_const c).of_norm_bounded fun lam ↦ ?_
  by_cases ha : Fourier.bohrFourierCoeff f lam = 0
  · simp only [ha, zero_div, norm_zero, le_rfl]
  · have hlam : lam ∈ Fourier.bohrSpectrum f := (Fourier.mem_bohrSpectrum_iff f lam).mpr ha
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hc (hbd lam hlam)

/-- Under discrete Bohr spectrum and summable Bohr–Fourier coefficients, `apLaplaceSeries f` is
meromorphic on all of $\mathbb{C}$. -/
theorem meromorphicOn_apLaplaceSeries {f : ℝ → ℂ}
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖)
    (hdisc : ∀ R : ℝ, (Fourier.bohrSpectrum f ∩ Set.Icc (-R) R).Finite) :
    MeromorphicOn (apLaplaceSeries f) univ := by
  intro s₀ _
  obtain ⟨F, tail, _, htail_an, hEq⟩ := exists_local_decomp_apLaplaceSeries hsum hdisc s₀
  refine ((MeromorphicAt.fun_sum fun lam _ ↦ by fun_prop).add
    htail_an.meromorphicAt).congr (nhdsWithin_le_nhds hEq.symm)

/-- Away from $\{i \lambda : \lambda \in \sigma(f)\}$, `apLaplaceSeries f` is complex analytic. -/
theorem analyticAt_apLaplaceSeries {f : ℝ → ℂ}
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖)
    (hdisc : ∀ R : ℝ, (Fourier.bohrSpectrum f ∩ Set.Icc (-R) R).Finite)
    {s₀ : ℂ} (hs₀ : s₀ ∉ {z : ℂ | ∃ lam ∈ Fourier.bohrSpectrum f, z = (lam : ℂ) * Complex.I}) :
    AnalyticAt ℂ (apLaplaceSeries f) s₀ := by
  obtain ⟨F, tail, hF_coe, htail_an, hEq⟩ := exists_local_decomp_apLaplaceSeries hsum hdisc s₀
  refine ((Finset.analyticAt_fun_sum F fun lam hlam ↦ ?_).add htail_an).congr hEq.symm
  have hmem : lam ∈ (F : Set ℝ) := hlam
  rw [hF_coe] at hmem
  exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
    fun h0 ↦ hs₀ ⟨lam, hmem.1, sub_eq_zero.mp h0⟩

/-- `apLaplaceSeries f` is analytic on the complement of $\{i \lambda : \lambda \in \sigma(f)\}$. -/
theorem analyticOnNhd_apLaplaceSeries {f : ℝ → ℂ}
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖)
    (hdisc : ∀ R : ℝ, (Fourier.bohrSpectrum f ∩ Set.Icc (-R) R).Finite) :
    AnalyticOnNhd ℂ (apLaplaceSeries f)
      {z : ℂ | ∃ lam ∈ Fourier.bohrSpectrum f, z = (lam : ℂ) * Complex.I}ᶜ :=
  fun _ hs ↦ analyticAt_apLaplaceSeries hsum hdisc hs

private lemma exists_simplePole_decomp {f : ℝ → ℂ}
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖)
    (hdisc : ∀ R : ℝ, (Fourier.bohrSpectrum f ∩ Set.Icc (-R) R).Finite)
    {lam₀ : ℝ} (hlam₀ : lam₀ ∈ Fourier.bohrSpectrum f) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ((lam₀ : ℂ) * Complex.I) ∧
      apLaplaceSeries f =ᶠ[𝓝 ((lam₀ : ℂ) * Complex.I)]
        fun s : ℂ ↦ Fourier.bohrFourierCoeff f lam₀ / (s - (lam₀ : ℂ) * Complex.I) + g s := by
  let s₀ : ℂ := (lam₀ : ℂ) * Complex.I
  obtain ⟨F, tail, hF_coe, htail_an, hEq⟩ := exists_local_decomp_apLaplaceSeries hsum hdisc s₀
  have hlam₀_F : lam₀ ∈ F := by
    change lam₀ ∈ (F : Set ℝ)
    rw [hF_coe]
    refine ⟨hlam₀, ?_⟩
    have him : s₀.im = lam₀ := by simp [s₀]
    rw [him]
    exact ⟨by linarith [neg_le_abs lam₀], by linarith [le_abs_self lam₀]⟩
  let g : ℂ → ℂ := fun s ↦
    (∑ lam ∈ F.erase lam₀, Fourier.bohrFourierCoeff f lam / (s - (lam : ℂ) * Complex.I)) +
      tail s
  have hg_an : AnalyticAt ℂ g s₀ := by
    refine (Finset.analyticAt_fun_sum (F.erase lam₀) fun lam hlam ↦ ?_).add htail_an
    have hne : s₀ - (lam : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [s₀, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, Complex.zero_im] at him
      exact (Finset.mem_erase.mp hlam).1 (sub_eq_zero.mp him).symm
    exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) hne
  refine ⟨g, hg_an, ?_⟩
  filter_upwards [hEq] with s hs
  rw [hs, ← Finset.add_sum_erase _ _ hlam₀_F, add_assoc]

/-- At each spectral frequency $\lambda \in \sigma(f)$, `apLaplaceSeries f` has a simple pole at
$s = i \lambda$. -/
theorem isPoleOfOrderAt_apLaplaceSeries {f : ℝ → ℂ}
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖)
    (hdisc : ∀ R : ℝ, (Fourier.bohrSpectrum f ∩ Set.Icc (-R) R).Finite)
    {lam : ℝ} (hlam : lam ∈ Fourier.bohrSpectrum f) :
    Complex.IsPoleOfOrderAt (apLaplaceSeries f) ((lam : ℂ) * Complex.I) 1 := by
  let s₀ : ℂ := (lam : ℂ) * Complex.I
  obtain ⟨g, hg_an, hEq⟩ := exists_simplePole_decomp hsum hdisc hlam
  rw [Complex.isPoleOfOrderAt_iff_tendsto_mul_pow_ne_zero]
  refine ⟨one_pos, meromorphicOn_apLaplaceSeries hsum hdisc s₀ (mem_univ s₀),
    Fourier.bohrFourierCoeff f lam, (Fourier.mem_bohrSpectrum_iff f lam).mp hlam, ?_⟩
  have hlim : Tendsto (fun z : ℂ ↦ Fourier.bohrFourierCoeff f lam + (z - s₀) * g z)
      (𝓝[≠] s₀) (𝓝 (Fourier.bohrFourierCoeff f lam)) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ Fourier.bohrFourierCoeff f lam + (z - s₀) * g z)
        s₀ :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hg_an.continuousAt)
    simpa [s₀] using hcont.continuousWithinAt.tendsto
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hEq, self_mem_nhdsWithin] with z hz hzne
  rw [hz, pow_one, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hzne)]

/-- At every frequency $\lambda \in \mathbb{R}$, the residue of `apLaplaceSeries f` at $i \lambda$
equals `Fourier.bohrFourierCoeff f lam`. -/
theorem residue_apLaplaceSeries {f : ℝ → ℂ}
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖)
    (hdisc : ∀ R : ℝ, (Fourier.bohrSpectrum f ∩ Set.Icc (-R) R).Finite) (lam : ℝ) :
    TauCeti.Contour.residue (apLaplaceSeries f) ((lam : ℂ) * Complex.I) =
      Fourier.bohrFourierCoeff f lam := by
  let s₀ : ℂ := (lam : ℂ) * Complex.I
  by_cases hlam : lam ∈ Fourier.bohrSpectrum f
  · obtain ⟨g, hg_an, hEq⟩ := exists_simplePole_decomp hsum hdisc hlam
    have hEqNE : apLaplaceSeries f =ᶠ[𝓝[≠] s₀]
        (fun s : ℂ ↦ Fourier.bohrFourierCoeff f lam / (s - s₀)) + g :=
      nhdsWithin_le_nhds hEq
    rw [TauCeti.Contour.residue_congr_nhdsNE hEqNE,
      TauCeti.Contour.residue_add (by fun_prop) hg_an.meromorphicAt,
      TauCeti.Contour.residue_eq_zero_of_analyticAt hg_an, add_zero]
    simpa [s₀] using TauCeti.Contour.residue_const_div_sub_pow
      (Fourier.bohrFourierCoeff f lam) s₀ 0
  · have hcoeff0 : Fourier.bohrFourierCoeff f lam = 0 := by
      by_contra hne
      exact hlam ((Fourier.mem_bohrSpectrum_iff f lam).mpr hne)
    have hs₀_not : s₀ ∉ {z : ℂ | ∃ μ ∈ Fourier.bohrSpectrum f, z = (μ : ℂ) * Complex.I} := by
      rintro ⟨μ, hμ, hEq_s⟩
      have him := congrArg Complex.im hEq_s
      simp only [s₀, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.I_re, mul_one, mul_zero, add_zero] at him
      exact hlam (him ▸ hμ)
    rw [hcoeff0]
    exact TauCeti.Contour.residue_eq_zero_of_analyticAt
      (analyticAt_apLaplaceSeries hsum hdisc hs₀_not)

private lemma tsum_eq_subtype_bohrSpectrum {f : ℝ → ℂ} (g : ℝ → ℂ)
    (hg : ∀ lam : ℝ, Fourier.bohrFourierCoeff f lam = 0 → g lam = 0) :
    (∑' lam : ℝ, g lam) = ∑' lam : ↥(Fourier.bohrSpectrum f), g lam.1 := by
  refine (tsum_subtype_eq_of_support_subset fun lam hne ↦ ?_).symm
  rw [Fourier.mem_bohrSpectrum_iff]
  exact fun h0 ↦ hne (hg lam h0)

private lemma setIntegral_cexp_neg_mul_eq {f : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f)
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖)
    {A : Set ℝ} (hA : MeasurableSet A) {s c : ℂ}
    (hre_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s.re * t)) A volume)
    (heval : ∀ lam : ℝ,
      c * (∫ t in A, Complex.exp (-(s - (lam : ℂ) * Complex.I) * (t : ℂ))) =
        (s - (lam : ℂ) * Complex.I)⁻¹) :
    c * (∫ t in A, Complex.exp (-s * (t : ℂ)) * f t) = apLaplaceSeries f s := by
  let a : ℝ → ℂ := Fourier.bohrFourierCoeff f
  let g : ℝ → ℂ := fun t ↦ ∑' lam : ℝ, a lam * Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ))
  have hcongr : ∫ t in A, Complex.exp (-s * (t : ℂ)) * f t =
      ∫ t in A, Complex.exp (-s * (t : ℂ)) * g t := by
    refine setIntegral_congr_ae hA ?_
    filter_upwards [ae_eq_bohrFourierSeries hf hsum] with t ht _
    rw [ht]
  rw [hcongr]
  have : Countable ↥(Fourier.bohrSpectrum f) := hf.countable_bohrSpectrum.to_subtype
  let F : ↥(Fourier.bohrSpectrum f) → ℝ → ℂ := fun lam t ↦
    a lam.1 * Complex.exp (-(s - (lam.1 : ℂ) * Complex.I) * (t : ℂ))
  have hnorm_F (lam : ↥(Fourier.bohrSpectrum f)) (t : ℝ) :
      ‖F lam t‖ = ‖a lam.1‖ * Real.exp (-s.re * t) := by
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(s - (lam.1 : ℂ) * Complex.I) * (t : ℂ)).re = -s.re * t := by simp
    rw [hre]
  have hF_int (lam : ↥(Fourier.bohrSpectrum f)) : Integrable (F lam) (volume.restrict A) := by
    refine Integrable.mono' (hre_int.const_mul ‖a lam.1‖)
      (by fun_prop : Continuous (F lam)).aestronglyMeasurable ?_
    filter_upwards with t
    exact (hnorm_F lam t).le
  have hF_norm_sum :
      Summable fun lam : ↥(Fourier.bohrSpectrum f) ↦ ∫ t in A, ‖F lam t‖ := by
    have heq (lam : ↥(Fourier.bohrSpectrum f)) :
        ∫ t in A, ‖F lam t‖ = ‖a lam.1‖ * ∫ t in A, Real.exp (-s.re * t) := by
      simp_rw [hnorm_F, integral_const_mul]
    simp_rw [heq]
    exact (hsum.comp_injective Subtype.coe_injective).mul_right _
  have hintegrand : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * g t) =
      fun t : ℝ ↦ ∑' lam : ↥(Fourier.bohrSpectrum f), F lam t := by
    ext t
    have hg_sub : g t = ∑' lam : ↥(Fourier.bohrSpectrum f),
        a lam.1 * Complex.exp ((lam.1 : ℂ) * Complex.I * (t : ℂ)) :=
      tsum_eq_subtype_bohrSpectrum _ fun lam h0 ↦ by simp [a, h0]
    rw [hg_sub, ← tsum_mul_left]
    refine tsum_congr fun lam ↦ ?_
    dsimp [F]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  have hap_sub : apLaplaceSeries f s =
      ∑' lam : ↥(Fourier.bohrSpectrum f), a lam.1 / (s - (lam.1 : ℂ) * Complex.I) := by
    rw [apLaplaceSeries_apply]
    exact tsum_eq_subtype_bohrSpectrum _ fun lam h0 ↦ by simp [h0]
  rw [hintegrand, ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum,
    ← tsum_mul_left, hap_sub]
  refine tsum_congr fun lam ↦ ?_
  dsimp [F, a]
  rw [integral_const_mul, mul_left_comm, heval lam.1, div_eq_mul_inv]

private lemma integral_Ioi_cexp_neg_mul_apSeries {f : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f)
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖)
    {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t) = apLaplaceSeries f s := by
  simpa only [one_mul] using setIntegral_cexp_neg_mul_eq hf hsum measurableSet_Ioi (c := 1)
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0) fun lam ↦ by
      have hre : (-(s - (lam : ℂ) * Complex.I)).re < 0 := by simp [hs]
      rw [one_mul, integral_exp_mul_complex_Ioi hre 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [neg_div_neg_eq, one_div]

private lemma neg_integral_Iic_cexp_neg_mul_apSeries {f : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f)
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖)
    {s : ℂ} (hs : s.re < 0) :
    (-∫ t in Iic (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t) = apLaplaceSeries f s := by
  simpa only [neg_one_mul] using setIntegral_cexp_neg_mul_eq hf hsum measurableSet_Iic (c := -1)
    (integrableOn_exp_mul_Iic (neg_pos.mpr hs) 0) fun lam ↦ by
      have hre : 0 < (-(s - (lam : ℂ) * Complex.I)).re := by simp [hs]
      rw [neg_one_mul, integral_exp_mul_complex_Iic hre 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [div_neg, neg_neg, one_div]

/-- **Repaired Laplace-pair theorem for Stepanoff almost periodic functions** (repaired
L765–773): assuming discrete Bohr spectrum and absolutely summable Bohr–Fourier coefficients,
`(apLeftFn f, apRightFn f)` forms an absolutely continuous Laplace pair for `apLaplaceSeries f` on
$\Omega_{-\infty, \infty} = \mathbb{C}$ with separatrix $\mathrm{Re}\,s = 0$. -/
theorem isAbsContLaplacePair_apLaplaceSeries {f : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f)
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖)
    (hdisc : ∀ R : ℝ, (Fourier.bohrSpectrum f ∩ Set.Icc (-R) R).Finite) :
    IsAbsContLaplacePair (apLaplaceSeries f) (apLeftFn f) (apRightFn f) ⊥ 0 ⊤ where
  hac := EReal.bot_lt_coe 0
  hcb := EReal.coe_lt_top 0
  meromorphicOn := fun s _ ↦ meromorphicOn_apLaplaceSeries hsum hdisc s (mem_univ s)
  locInt_left := locallyIntegrable_apLeftFn hf.locallyIntegrable
  locInt_right := locallyIntegrable_apRightFn hf.locallyIntegrable
  rep_left := fun s hs ↦ by
    rw [mem_verticalStrip_iff] at hs
    have hs_neg : s.re < 0 := EReal.coe_lt_coe_iff.mp hs.2
    rw [← neg_integral_Iic_cexp_neg_mul_apSeries hf hsum hs_neg]
    exact tendsto_bilateral_cexp_apLeftFn hf hs_neg
  rep_right := fun s hs ↦ by
    rw [mem_verticalStrip_iff] at hs
    have hs_pos : 0 < s.re := EReal.coe_lt_coe_iff.mp hs.1
    rw [← integral_Ioi_cexp_neg_mul_apSeries hf hsum hs_pos]
    exact tendsto_bilateral_cexp_apRightFn hf hs_pos

/-- **Combined repaired `ex:almostperiodic` theorem**: for a Stepanoff almost periodic function $f$
with discrete spectrum and summable Bohr–Fourier coefficients, `apLaplaceSeries f` forms a
Laplace pair `(apLeftFn f, apRightFn f)` on $\mathbb{C}$ with separatrix $\mathrm{Re}\,s = 0$, is
analytic off $\{i \lambda : \lambda \in \sigma(f)\}$, has simple poles with residue
`Fourier.bohrFourierCoeff f lam` at each $s = i \lambda$ ($\lambda \in \sigma(f)$), and satisfies
the almost-everywhere Bohr–Fourier transition identity. -/
theorem repaired_stepanoff_almostPeriodic_laplacePair {f : ℝ → ℂ}
    (hf : Fourier.IsStepanoffAlmostPeriodic f)
    (hsum : Summable fun lam : ℝ ↦ ‖Fourier.bohrFourierCoeff f lam‖)
    (hdisc : ∀ R : ℝ, (Fourier.bohrSpectrum f ∩ Set.Icc (-R) R).Finite) :
    IsAbsContLaplacePair (apLaplaceSeries f) (apLeftFn f) (apRightFn f) ⊥ 0 ⊤ ∧
      AnalyticOnNhd ℂ (apLaplaceSeries f)
        {z : ℂ | ∃ lam ∈ Fourier.bohrSpectrum f, z = (lam : ℂ) * Complex.I}ᶜ ∧
      (∀ lam ∈ Fourier.bohrSpectrum f,
        Complex.IsPoleOfOrderAt (apLaplaceSeries f) ((lam : ℂ) * Complex.I) 1 ∧
          TauCeti.Contour.residue (apLaplaceSeries f) ((lam : ℂ) * Complex.I) =
            Fourier.bohrFourierCoeff f lam) ∧
      (fun t : ℝ ↦ apRightFn f t - apLeftFn f t) =ᵐ[volume] fun t : ℝ ↦
        ∑' lam : ℝ, Fourier.bohrFourierCoeff f lam *
          Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ)) :=
  ⟨isAbsContLaplacePair_apLaplaceSeries hf hsum hdisc,
    analyticOnNhd_apLaplaceSeries hsum hdisc,
    fun lam hlam ↦ ⟨isPoleOfOrderAt_apLaplaceSeries hsum hdisc hlam,
      residue_apLaplaceSeries hsum hdisc lam⟩,
    apRightFn_sub_apLeftFn_ae_eq_bohrFourierSeries hf hsum⟩

end Papers.arxiv_2604_04162

end
