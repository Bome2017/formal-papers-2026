module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Aman Kumbhakar, Juliane U.
   Klamser, Tridib Sadhu, "Current fluctuations in a gas of active Ornstein-Uhlenbeck
   particles", arXiv:2608.25916 (v1), https://arxiv.org/abs/2608.25916. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25916.Defs
public import Papers.arxiv_2608_25916.PropagatorAndRegimes
public import Papers.arxiv_2608_25916.SingleTimeFactors
public import Papers.arxiv_2608_25916.TwoTimeAnnealed
public import Papers.arxiv_2608_25916.TwoTimeQuenched

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Two-Time Connected Current Correlations

This module derives the exact two-time connected current correlations
`\langle Q_{t_1} Q_{t_2} \rangle = \partial_{\lambda_1} \partial_{\lambda_2} \mu(0, 0)` across
all five initial ensembles from the underlying two-time cumulant generating functions, and proves
the strict separation between the `(\mathrm{qu}, \mathrm{qu})` and `(\mathrm{qu}, 0)` ensembles
even at uniform equilibrium density `\rho_a = \rho_b = \rho > 0`.

## Main declarations

* `mixedSecondCumulant`, `twoTimeCorrAnAn`, `twoTimeCorrAnQu`, `twoTimeCorrQuAn`,
  `twoTimeCorrQuQu`, `twoTimeCorrQuZero`, `driftDiffSq` — mixed second cumulant functional and
  ensemble-specific two-time connected current correlations, together with
  `\gamma_{12}^2 = (a_{t_1} - a_{t_2})^2`.
* `twoTimeCorrAnAn_eq`, `twoTimeCorrAnQu_eq` — exact `(\mathrm{an}, \mathrm{an})` and
  `(\mathrm{an}, \mathrm{qu})` two-time correlation (`Main.tex` Eq. (13a), `eq: correlation AA`).
* `twoTimeCorrQuAn_eq` — exact `(\mathrm{qu}, \mathrm{an})` two-time correlation (`Main.tex`
  Eq. (13b), `eq: correlation QA`).
* `twoTimeCorrQuQu_eq` — exact `(\mathrm{qu}, \mathrm{qu})` two-time correlation (`Main.tex`
  Eq. (13c), `eq: correlation QQ`).
* `twoTimeCorrQuZero_eq` — exact `(\mathrm{qu}, 0)` two-time correlation (`Main.tex` Eq. (13d),
  `eq: correlation Q0`).
* `twoTimeCorrQuQu_lt_twoTimeCorrQuZero`, `twoTimeCorrQuQu_ne_twoTimeCorrQuZero_of_eq_density`,
  `exists_twoTimeCgfQuQu_ne_twoTimeCgfQuZero_of_eq_density` — strict inequality between
  `(\mathrm{qu}, \mathrm{qu})` and `(\mathrm{qu}, 0)` two-time correlations and non-coincidence
  of the two-time CGFs even at equilibrium `\rho_a = \rho_b = \rho > 0` (`Main.tex` line 220,
  `Supp_Mat.tex` line 330).

## Source correspondence

* `Main.tex` (`arXiv:2608.25916v1`), Section "Main results" (`eq:correlations`,
  `eq: correlation AA`, `eq: correlation QA`, `eq: correlation QQ`, `eq: correlation Q0`,
  lines 197–224).
* `Supp_Mat.tex` (`arXiv:2608.25916v1`), Section "Two-time current statistics" (lines 272, 289,
  323, 330).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped NNReal Topology

namespace Papers.arxiv_2608_25916

/-! ### 1. Mixed second cumulant and two-time connected correlation definitions -/

private lemma integrableOn_Ioi_neg_of_Iic {g : ℝ → ℝ}
    (hg : IntegrableOn g (Iic (0 : ℝ))) :
    IntegrableOn (fun y : ℝ => g (-y)) (Ioi (0 : ℝ)) := by
  have hme : MeasurableEmbedding (fun z : ℝ => -z) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have h1 : IntegrableOn g (Iic (-0 : ℝ)) := by simpa using hg
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hme.integrableOn_map_iff] at h1
  simp only [Function.comp_def, neg_preimage, neg_Iic, neg_zero] at h1
  exact Iff.mp integrableOn_Ici_iff_integrableOn_Ioi h1

private lemma integral_Ioi_neg_eq_Iic_zero (g : ℝ → ℝ) :
    ∫ y in Ioi (0 : ℝ), g (-y) = ∫ y in Iic (0 : ℝ), g y := by
  have h := integral_comp_neg_Iic (0 : ℝ) (fun y => g (-y))
  simpa only [neg_zero, neg_neg] using h.symm

/-- Mixed second cumulant `\partial_{\lambda_1} \partial_{\lambda_2} \mu(\lambda_1, \lambda_2)`
evaluated at `(\lambda_1, \lambda_2) = (0, 0)`. -/
def mixedSecondCumulant (μ : ℝ → ℝ → ℝ) : ℝ :=
  deriv (fun lam1 : ℝ => deriv (fun lam2 : ℝ => μ lam1 lam2) 0) 0

@[simp]
theorem mixedSecondCumulant_apply (μ : ℝ → ℝ → ℝ) :
    mixedSecondCumulant μ =
      deriv (fun lam1 : ℝ => deriv (fun lam2 : ℝ => μ lam1 lam2) 0) 0 := (rfl)

/-- Squared velocity-memory drift difference `\gamma_{12}^2 = (a_{t_1} - a_{t_2})^2`
(`Main.tex` line 215). -/
def driftDiffSq (D τ pe t1 t2 : ℝ) : ℝ :=
  (driftCoeff D τ pe t1 - driftCoeff D τ pe t2) ^ 2

@[simp]
theorem driftDiffSq_apply (D τ pe t1 t2 : ℝ) :
    driftDiffSq D τ pe t1 t2 = (driftCoeff D τ pe t1 - driftCoeff D τ pe t2) ^ 2 := (rfl)

/-- Connected two-time current correlation
`\langle Q_{t_1} Q_{t_2} \rangle_{\mathrm{an},\mathrm{an}}`
obtained as the mixed second derivative of `twoTimeCgfAnAn` at `(0, 0)`. -/
def twoTimeCorrAnAn (D τ pe ρa ρb t1 t2 : ℝ) : ℝ :=
  mixedSecondCumulant (twoTimeCgfAnAn D τ pe ρa ρb t1 t2)

@[simp]
theorem twoTimeCorrAnAn_apply (D τ pe ρa ρb t1 t2 : ℝ) :
    twoTimeCorrAnAn D τ pe ρa ρb t1 t2 =
      mixedSecondCumulant (twoTimeCgfAnAn D τ pe ρa ρb t1 t2) := (rfl)

/-- Connected two-time current correlation
`\langle Q_{t_1} Q_{t_2} \rangle_{\mathrm{an},\mathrm{qu}}`
obtained as the mixed second derivative of `twoTimeCgfAnQu` at `(0, 0)`. -/
def twoTimeCorrAnQu (D τ pe ρa ρb t1 t2 : ℝ) : ℝ :=
  mixedSecondCumulant (twoTimeCgfAnQu D τ pe ρa ρb t1 t2)

@[simp]
theorem twoTimeCorrAnQu_apply (D τ pe ρa ρb t1 t2 : ℝ) :
    twoTimeCorrAnQu D τ pe ρa ρb t1 t2 =
      mixedSecondCumulant (twoTimeCgfAnQu D τ pe ρa ρb t1 t2) := (rfl)

/-- Connected two-time current correlation
`\langle Q_{t_1} Q_{t_2} \rangle_{\mathrm{qu},\mathrm{an}}`
obtained as the mixed second derivative of `twoTimeCgfQuAn` at `(0, 0)`. -/
def twoTimeCorrQuAn (D τ pe ρa ρb t1 t2 : ℝ) : ℝ :=
  mixedSecondCumulant (twoTimeCgfQuAn D τ pe ρa ρb t1 t2)

@[simp]
theorem twoTimeCorrQuAn_apply (D τ pe ρa ρb t1 t2 : ℝ) :
    twoTimeCorrQuAn D τ pe ρa ρb t1 t2 =
      mixedSecondCumulant (twoTimeCgfQuAn D τ pe ρa ρb t1 t2) := (rfl)

/-- Connected two-time current correlation
`\langle Q_{t_1} Q_{t_2} \rangle_{\mathrm{qu},\mathrm{qu}}`
obtained as the mixed second derivative of `twoTimeCgfQuQu` at `(0, 0)`. -/
def twoTimeCorrQuQu (D τ pe ρa ρb t1 t2 : ℝ) : ℝ :=
  mixedSecondCumulant (twoTimeCgfQuQu D τ pe ρa ρb t1 t2)

@[simp]
theorem twoTimeCorrQuQu_apply (D τ pe ρa ρb t1 t2 : ℝ) :
    twoTimeCorrQuQu D τ pe ρa ρb t1 t2 =
      mixedSecondCumulant (twoTimeCgfQuQu D τ pe ρa ρb t1 t2) := (rfl)

/-- Connected two-time current correlation `\langle Q_{t_1} Q_{t_2} \rangle_{\mathrm{qu},0}`
obtained as the mixed second derivative of `twoTimeCgfQuZero` at `(0, 0)`. -/
def twoTimeCorrQuZero (D τ pe ρa ρb t1 t2 : ℝ) : ℝ :=
  mixedSecondCumulant (twoTimeCgfQuZero D τ pe ρa ρb t1 t2)

@[simp]
theorem twoTimeCorrQuZero_apply (D τ pe ρa ρb t1 t2 : ℝ) :
    twoTimeCorrQuZero D τ pe ρa ρb t1 t2 =
      mixedSecondCumulant (twoTimeCgfQuZero D τ pe ρa ρb t1 t2) := (rfl)

/-! ### 2. Annealed-position two-time correlations (Eq. (13a)) -/

private lemma hasDerivAt_exp_sub_one_zero :
    HasDerivAt (fun x : ℝ => Real.exp x - 1) 1 0 :=
  ((Real.hasDerivAt_exp 0).sub_const 1).congr_deriv (by simp)

private lemma hasDerivAt_exp_neg_sub_one_zero :
    HasDerivAt (fun x : ℝ => Real.exp (-x) - 1) (-1) 0 :=
  (((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)).sub_const 1).congr_deriv (by simp)

/-- Exact two-time connected current correlation in the `(\mathrm{an}, \mathrm{an})` ensemble
(`Main.tex` Eq. (13a), `eq: correlation AA`). -/
theorem twoTimeCorrAnAn_eq {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe ρa ρb : ℝ)
    (ht1 : 0 < t1) (ht12 : t1 < t2) :
    twoTimeCorrAnAn D τ pe ρa ρb t1 t2 =
      correlationPrefactor ρa ρb *
        (annealedStd D τ pe t1 + annealedStd D τ pe t2 - annealedStd D τ pe (t2 - t1)) := by
  have ht2 : 0 < t2 := ht1.trans ht12
  let c2 : ℝ := annealedStd D τ pe t2 / √(2 * π)
  let K : ℝ := (annealedStd D τ pe t1 + annealedStd D τ pe t2 -
    annealedStd D τ pe (t2 - t1)) / √(8 * π)
  have hinner : ∀ lam1 : ℝ,
      deriv (fun lam2 : ℝ => twoTimeCgfAnAn D τ pe ρa ρb t1 t2 lam1 lam2) 0 =
        c2 * (ρa - ρb) +
          K * (ρa * (Real.exp lam1 - 1) - ρb * (Real.exp (-lam1) - 1)) := fun lam1 => by
    have hrew : (fun lam2 : ℝ => twoTimeCgfAnAn D τ pe ρa ρb t1 t2 lam1 lam2) =
        fun lam2 : ℝ => cgfAnAn D τ pe ρa ρb t1 lam1 +
          c2 * (ρa * (Real.exp lam2 - 1) + ρb * (Real.exp (-lam2) - 1)) +
          K * (ρa * (Real.exp lam1 - 1) * (Real.exp lam2 - 1) +
            ρb * (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1)) := by
      ext lam2
      rw [twoTimeCgfAnAn_eq hD hτ pe ρa ρb ht1 ht12 lam1 lam2,
        cgfAnAn_eq hD hτ pe ρa ρb ht2 lam2]
    rw [hrew]
    have hd1 : HasDerivAt
        (fun lam2 : ℝ => c2 * (ρa * (Real.exp lam2 - 1) + ρb * (Real.exp (-lam2) - 1)))
        (c2 * (ρa * 1 + ρb * (-1))) 0 :=
      ((hasDerivAt_exp_sub_one_zero.const_mul ρa).add
        (hasDerivAt_exp_neg_sub_one_zero.const_mul ρb)).const_mul c2
    have hd2 : HasDerivAt
        (fun lam2 : ℝ => K * (ρa * (Real.exp lam1 - 1) * (Real.exp lam2 - 1) +
          ρb * (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1)))
        (K * (ρa * (Real.exp lam1 - 1) * 1 + ρb * (Real.exp (-lam1) - 1) * (-1))) 0 :=
      ((hasDerivAt_exp_sub_one_zero.const_mul (ρa * (Real.exp lam1 - 1))).add
        (hasDerivAt_exp_neg_sub_one_zero.const_mul (ρb * (Real.exp (-lam1) - 1)))).const_mul K
    exact (((hd1.const_add (cgfAnAn D τ pe ρa ρb t1 lam1)).add hd2).congr_deriv (by ring)).deriv
  rw [twoTimeCorrAnAn_apply, mixedSecondCumulant_apply, funext hinner]
  have hd_outer : HasDerivAt
      (fun lam1 : ℝ => c2 * (ρa - ρb) +
        K * (ρa * (Real.exp lam1 - 1) - ρb * (Real.exp (-lam1) - 1)))
      (K * (ρa * 1 - ρb * (-1))) 0 :=
    (((hasDerivAt_exp_sub_one_zero.const_mul ρa).sub
      (hasDerivAt_exp_neg_sub_one_zero.const_mul ρb)).const_mul K).const_add (c2 * (ρa - ρb))
  rw [hd_outer.deriv, correlationPrefactor_apply]
  dsimp only [K]
  ring

/-- Exact two-time connected current correlation in the `(\mathrm{an}, \mathrm{qu})` ensemble
(`Main.tex` Eq. (13a), `eq: correlation AA`). -/
theorem twoTimeCorrAnQu_eq {D τ pe t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe)
    (ρa ρb : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    twoTimeCorrAnQu D τ pe ρa ρb t1 t2 =
      correlationPrefactor ρa ρb *
        (annealedStd D τ pe t1 + annealedStd D τ pe t2 - annealedStd D τ pe (t2 - t1)) := by
  have heq : twoTimeCgfAnQu D τ pe ρa ρb t1 t2 = twoTimeCgfAnAn D τ pe ρa ρb t1 t2 := by
    ext lam1 lam2
    exact twoTimeCgfAnQu_eq_twoTimeCgfAnAn hD hτ hpe ht1 ht12 lam1 lam2
  rw [twoTimeCorrAnQu_apply, heq, ← twoTimeCorrAnAn_apply]
  exact twoTimeCorrAnAn_eq hD hτ pe ρa ρb ht1 ht12

/-! ### 3. Master parametric differentiation of log-bivariate generating integrals -/

private def twoTimeComb (ε lam1 lam2 p1 p2 p12 : ℝ) : ℝ :=
  1 + (Real.exp (ε * lam1) - 1) * p1 + (Real.exp (ε * lam2) - 1) * p2 +
    (Real.exp (ε * lam1) - 1) * (Real.exp (ε * lam2) - 1) * p12

private lemma abs_eq_one_of_sq_eq_one {ε : ℝ} (hε : ε ^ 2 = 1) : |ε| = 1 := by
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;> simp

private lemma abs_exp_mul_sub_one_le {ε lam : ℝ} (hε : ε ^ 2 = 1) :
    |Real.exp (ε * lam) - 1| ≤ |Real.exp lam - 1| + |Real.exp (-lam) - 1| := by
  rcases sq_eq_one_iff.mp hε with rfl | rfl
  · rw [one_mul]; exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [neg_one_mul]; exact le_add_of_nonneg_left (abs_nonneg _)

private lemma exp_neg_abs_le_one_add {ε lam p : ℝ} (hε : ε ^ 2 = 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    Real.exp (-|lam|) ≤ 1 + (Real.exp (ε * lam) - 1) * p := by
  have h1 : Real.exp (-|lam|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg lam])
  have h2 : Real.exp (-|lam|) ≤ Real.exp (ε * lam) := by
    refine Real.exp_le_exp.mpr ?_
    have habs : |ε * lam| = |lam| := by rw [abs_mul, abs_eq_one_of_sq_eq_one hε, one_mul]
    linarith [neg_abs_le (ε * lam)]
  have hid : 1 + (Real.exp (ε * lam) - 1) * p = (1 - p) * 1 + p * Real.exp (ε * lam) := by ring
  rw [hid]
  calc Real.exp (-|lam|)
      = (1 - p) * Real.exp (-|lam|) + p * Real.exp (-|lam|) := by ring
    _ ≤ (1 - p) * 1 + p * Real.exp (ε * lam) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp1))
        (mul_le_mul_of_nonneg_left h2 hp0)

private lemma hasDerivAt_log_twoTimeComb_snd {x1 x2 R ε : ℝ} (hR : |R| ≤ 1) (_hε : ε ^ 2 = 1)
    (lam1 lam2 : ℝ) :
    let p1 := cdf (gaussianReal 0 1) x1
    let p2 := cdf (gaussianReal 0 1) x2
    let p12 := bivariateStdGaussianCDF x1 x2 R
    HasDerivAt (fun l2 : ℝ => Real.log (twoTimeComb ε lam1 l2 p1 p2 p12))
      (ε * Real.exp (ε * lam2) * (p2 + (Real.exp (ε * lam1) - 1) * p12) /
        twoTimeComb ε lam1 lam2 p1 p2 p12) lam2 := by
  dsimp only
  let p1 := cdf (gaussianReal 0 1) x1
  let p2 := cdf (gaussianReal 0 1) x2
  let p12 := bivariateStdGaussianCDF x1 x2 R
  have hpos : 0 < twoTimeComb ε lam1 lam2 p1 p2 p12 := by
    have hb := (twoTimeCombination_bounds (lam1 := ε * lam1) (lam2 := ε * lam2)
      (x1 := x1) (x2 := x2) hR).1
    exact (Real.exp_pos _).trans_le hb
  have hexp : HasDerivAt (fun l2 : ℝ => Real.exp (ε * l2) - 1) (ε * Real.exp (ε * lam2)) lam2 := by
    have hlin : HasDerivAt (fun l2 : ℝ => ε * l2) ε lam2 := by
      simpa using (hasDerivAt_id lam2).const_mul ε
    exact (((Real.hasDerivAt_exp (ε * lam2)).comp lam2 hlin).sub_const 1).congr_deriv (by ring)
  have hcomb : HasDerivAt (fun l2 : ℝ => twoTimeComb ε lam1 l2 p1 p2 p12)
      (ε * Real.exp (ε * lam2) * (p2 + (Real.exp (ε * lam1) - 1) * p12)) lam2 := by
    have hrew : (fun l2 : ℝ => twoTimeComb ε lam1 l2 p1 p2 p12) =
        fun l2 : ℝ => (1 + (Real.exp (ε * lam1) - 1) * p1) +
          (Real.exp (ε * l2) - 1) * (p2 + (Real.exp (ε * lam1) - 1) * p12) := by
      ext l2; dsimp [twoTimeComb]; ring
    rw [hrew]
    exact ((hexp.mul_const _).const_add _).congr_deriv (by ring)
  exact hcomb.log hpos.ne'

private lemma hasDerivAt_ratio_twoTimeComb_fst {x1 x2 R ε : ℝ} (_hR : |R| ≤ 1) (hε : ε ^ 2 = 1)
    (lam1 : ℝ) :
    let p1 := cdf (gaussianReal 0 1) x1
    let p2 := cdf (gaussianReal 0 1) x2
    let p12 := bivariateStdGaussianCDF x1 x2 R
    HasDerivAt
      (fun l1 : ℝ => ε * (p2 + (Real.exp (ε * l1) - 1) * p12) /
        (1 + (Real.exp (ε * l1) - 1) * p1))
      (Real.exp (ε * lam1) * (p12 - p1 * p2) /
        (1 + (Real.exp (ε * lam1) - 1) * p1) ^ 2) lam1 := by
  dsimp only
  let p1 := cdf (gaussianReal 0 1) x1
  let p2 := cdf (gaussianReal 0 1) x2
  let p12 := bivariateStdGaussianCDF x1 x2 R
  have hden_pos : 0 < 1 + (Real.exp (ε * lam1) - 1) * p1 :=
    (Real.exp_pos _).trans_le (exp_neg_abs_le_one_add hε (cdf_nonneg _ _) (cdf_le_one _ _))
  have hexp : HasDerivAt (fun l1 : ℝ => Real.exp (ε * l1) - 1) (ε * Real.exp (ε * lam1)) lam1 := by
    have hlin : HasDerivAt (fun l1 : ℝ => ε * l1) ε lam1 := by
      simpa using (hasDerivAt_id lam1).const_mul ε
    exact (((Real.hasDerivAt_exp (ε * lam1)).comp lam1 hlin).sub_const 1).congr_deriv (by ring)
  have hnum : HasDerivAt (fun l1 : ℝ => ε * (p2 + (Real.exp (ε * l1) - 1) * p12))
      (ε * (ε * Real.exp (ε * lam1) * p12)) lam1 :=
    ((hexp.mul_const p12).const_add p2).const_mul ε
  have hden : HasDerivAt (fun l1 : ℝ => 1 + (Real.exp (ε * l1) - 1) * p1)
      (ε * Real.exp (ε * lam1) * p1) lam1 :=
    (hexp.mul_const p1).const_add 1
  refine (hnum.div hden hden_pos.ne').congr_deriv ?_
  congr 1
  linear_combination Real.exp (ε * lam1) * (p12 - p1 * p2) * hε

private lemma integrable_mul_log_twoTimeComb {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w ε x1 x2 : α → ℝ} {R : ℝ} (hR : |R| ≤ 1)
    (hw_m : Measurable w) (hε_m : Measurable ε) (hx1_m : Measurable x1) (hx2_m : Measurable x2)
    (hε_sq : ∀ a, ε a ^ 2 = 1)
    (hi1 : Integrable (fun a => |w a| * cdf (gaussianReal 0 1) (x1 a)) μ)
    (hi2 : Integrable (fun a => |w a| * cdf (gaussianReal 0 1) (x2 a)) μ)
    (lam1 lam2 : ℝ) :
    Integrable (fun a => w a * Real.log (twoTimeComb (ε a) lam1 lam2
      (cdf (gaussianReal 0 1) (x1 a)) (cdf (gaussianReal 0 1) (x2 a))
      (bivariateStdGaussianCDF (x1 a) (x2 a) R))) μ := by
  let m : ℝ := Real.exp (-|lam1| - |lam2|)
  have hm_pos : 0 < m := Real.exp_pos _
  have hm_le : m ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg lam1, abs_nonneg lam2])
  let K1 : ℝ := |Real.exp lam1 - 1| + |Real.exp (-lam1) - 1|
  let K2 : ℝ := |Real.exp lam2 - 1| + |Real.exp (-lam2) - 1|
  have hp1_m : Measurable (fun a => cdf (gaussianReal 0 1) (x1 a)) :=
    (monotone_cdf _).measurable.comp hx1_m
  have hp2_m : Measurable (fun a => cdf (gaussianReal 0 1) (x2 a)) :=
    (monotone_cdf _).measurable.comp hx2_m
  have hp12_m : Measurable (fun a => bivariateStdGaussianCDF (x1 a) (x2 a) R) :=
    (measurable_bivariateStdGaussianCDF R).comp (hx1_m.prodMk hx2_m)
  have hC_m : Measurable (fun a => twoTimeComb (ε a) lam1 lam2
      (cdf (gaussianReal 0 1) (x1 a)) (cdf (gaussianReal 0 1) (x2 a))
      (bivariateStdGaussianCDF (x1 a) (x2 a) R)) := by
    dsimp only [twoTimeComb]
    have he1 : Measurable (fun a => Real.exp (ε a * lam1) - 1) :=
      (Real.continuous_exp.measurable.comp (hε_m.mul measurable_const)).sub measurable_const
    have he2 : Measurable (fun a => Real.exp (ε a * lam2) - 1) :=
      (Real.continuous_exp.measurable.comp (hε_m.mul measurable_const)).sub measurable_const
    exact ((measurable_const.add (he1.mul hp1_m)).add (he2.mul hp2_m)).add
      ((he1.mul he2).mul hp12_m)
  have hdom : Integrable (fun a => m⁻¹ * ((K1 + K1 * K2) * (|w a| * cdf (gaussianReal 0 1) (x1 a)) +
      K2 * (|w a| * cdf (gaussianReal 0 1) (x2 a)))) μ :=
    ((hi1.const_mul (K1 + K1 * K2)).add (hi2.const_mul K2)).const_mul m⁻¹
  refine hdom.mono' (hw_m.mul hC_m.log).aestronglyMeasurable (ae_of_all _ fun a => ?_)
  let p1 := cdf (gaussianReal 0 1) (x1 a)
  let p2 := cdf (gaussianReal 0 1) (x2 a)
  let p12 := bivariateStdGaussianCDF (x1 a) (x2 a) R
  have hlow : m ≤ twoTimeComb (ε a) lam1 lam2 p1 p2 p12 := by
    have hb := (twoTimeCombination_bounds (lam1 := ε a * lam1) (lam2 := ε a * lam2)
      (x1 := x1 a) (x2 := x2 a) hR).1
    have habs1 : |ε a * lam1| = |lam1| := by
      rw [abs_mul, abs_eq_one_of_sq_eq_one (hε_sq a), one_mul]
    have habs2 : |ε a * lam2| = |lam2| := by
      rw [abs_mul, abs_eq_one_of_sq_eq_one (hε_sq a), one_mul]
    rwa [habs1, habs2] at hb
  have hlog := abs_log_le_inv_mul_abs_sub_one hm_pos hm_le hlow
  have hsub : |twoTimeComb (ε a) lam1 lam2 p1 p2 p12 - 1| ≤ (K1 + K1 * K2) * p1 + K2 * p2 := by
    have hrew : twoTimeComb (ε a) lam1 lam2 p1 p2 p12 - 1 =
        (Real.exp (ε a * lam1) - 1) * p1 + (Real.exp (ε a * lam2) - 1) * p2 +
          (Real.exp (ε a * lam1) - 1) * (Real.exp (ε a * lam2) - 1) * p12 := by
      dsimp [twoTimeComb]; ring
    rw [hrew]
    have htri := abs_add_three ((Real.exp (ε a * lam1) - 1) * p1)
      ((Real.exp (ε a * lam2) - 1) * p2)
      ((Real.exp (ε a * lam1) - 1) * (Real.exp (ε a * lam2) - 1) * p12)
    dsimp only [p1, p2, p12] at htri ⊢
    simp only [abs_mul, abs_of_nonneg (cdf_nonneg _ _),
      abs_of_nonneg (bivariateStdGaussianCDF_nonneg _ _ _)] at htri
    have hk1 : |Real.exp (ε a * lam1) - 1| ≤ K1 := abs_exp_mul_sub_one_le (lam := lam1) (hε_sq a)
    have hk2 : |Real.exp (ε a * lam2) - 1| ≤ K2 := abs_exp_mul_sub_one_le (lam := lam2) (hε_sq a)
    have hb12 := bivariateStdGaussianCDF_le_fst (x1 := x1 a) (x2 := x2 a) hR
    have hmul12 : |Real.exp (ε a * lam1) - 1| * |Real.exp (ε a * lam2) - 1| ≤ K1 * K2 :=
      mul_le_mul hk1 hk2 (abs_nonneg _) (by dsimp [K1]; positivity)
    have ht1_le := mul_le_mul_of_nonneg_right hk1 (cdf_nonneg (gaussianReal 0 1) (x1 a))
    have ht2_le := mul_le_mul_of_nonneg_right hk2 (cdf_nonneg (gaussianReal 0 1) (x2 a))
    have ht3_le := mul_le_mul hmul12 hb12 (bivariateStdGaussianCDF_nonneg (x1 a) (x2 a) R)
      (by dsimp [K1, K2]; positivity)
    linarith
  rw [Real.norm_eq_abs, abs_mul]
  calc |w a| * |Real.log (twoTimeComb (ε a) lam1 lam2 p1 p2 p12)|
      ≤ |w a| * (m⁻¹ * |twoTimeComb (ε a) lam1 lam2 p1 p2 p12 - 1|) :=
        mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
    _ ≤ |w a| * (m⁻¹ * ((K1 + K1 * K2) * p1 + K2 * p2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hm_pos.le))
          (abs_nonneg _)
    _ = m⁻¹ * ((K1 + K1 * K2) * (|w a| * p1) + K2 * (|w a| * p2)) := by ring

private lemma mixedSecondCumulant_integral_log_twoTimeComb
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w ε x1 x2 : α → ℝ} {R : ℝ} (hR : |R| ≤ 1)
    (hw_m : Measurable w) (hε_m : Measurable ε) (hx1_m : Measurable x1) (hx2_m : Measurable x2)
    (hε_sq : ∀ a, ε a ^ 2 = 1)
    (hi1 : Integrable (fun a => |w a| * cdf (gaussianReal 0 1) (x1 a)) μ)
    (hi2 : Integrable (fun a => |w a| * cdf (gaussianReal 0 1) (x2 a)) μ) :
    mixedSecondCumulant (fun lam1 lam2 => ∫ a, w a * Real.log (twoTimeComb (ε a) lam1 lam2
        (cdf (gaussianReal 0 1) (x1 a)) (cdf (gaussianReal 0 1) (x2 a))
        (bivariateStdGaussianCDF (x1 a) (x2 a) R)) ∂μ) =
      ∫ a, w a * (bivariateStdGaussianCDF (x1 a) (x2 a) R -
        cdf (gaussianReal 0 1) (x1 a) * cdf (gaussianReal 0 1) (x2 a)) ∂μ := by
  let p1 : α → ℝ := fun a => cdf (gaussianReal 0 1) (x1 a)
  let p2 : α → ℝ := fun a => cdf (gaussianReal 0 1) (x2 a)
  let p12 : α → ℝ := fun a => bivariateStdGaussianCDF (x1 a) (x2 a) R
  have hp1_m : Measurable p1 := (monotone_cdf _).measurable.comp hx1_m
  have hp2_m : Measurable p2 := (monotone_cdf _).measurable.comp hx2_m
  have hp12_m : Measurable p12 := (measurable_bivariateStdGaussianCDF R).comp (hx1_m.prodMk hx2_m)
  let H : ℝ → α → ℝ := fun lam1 a =>
    w a * (ε a * (p2 a + (Real.exp (ε a * lam1) - 1) * p12 a) /
      (1 + (Real.exp (ε a * lam1) - 1) * p1 a))
  have hstep1 : ∀ lam1 : ℝ,
      deriv (fun lam2 : ℝ => ∫ a, w a * Real.log (twoTimeComb (ε a) lam1 lam2
        (p1 a) (p2 a) (p12 a)) ∂μ) 0 = ∫ a, H lam1 a ∂μ := fun lam1 => by
    let G : ℝ → α → ℝ := fun lam2 a =>
      w a * Real.log (twoTimeComb (ε a) lam1 lam2 (p1 a) (p2 a) (p12 a))
    let G' : ℝ → α → ℝ := fun lam2 a =>
      w a * (ε a * Real.exp (ε a * lam2) * (p2 a + (Real.exp (ε a * lam1) - 1) * p12 a) /
        twoTimeComb (ε a) lam1 lam2 (p1 a) (p2 a) (p12 a))
    let K1 : ℝ := |Real.exp lam1 - 1| + |Real.exp (-lam1) - 1|
    let bnd1 : α → ℝ := fun a =>
      Real.exp (|lam1| + 2) * (K1 * (|w a| * p1 a) + |w a| * p2 a)
    have hG_meas : ∀ᶠ l2 in 𝓝 (0 : ℝ), AEStronglyMeasurable (G l2) μ :=
      Eventually.of_forall fun l2 =>
        (integrable_mul_log_twoTimeComb hR hw_m hε_m hx1_m hx2_m hε_sq hi1 hi2
          lam1 l2).aestronglyMeasurable
    have hG0_int : Integrable (G 0) μ :=
      integrable_mul_log_twoTimeComb hR hw_m hε_m hx1_m hx2_m hε_sq hi1 hi2 lam1 0
    have hG'0_meas : AEStronglyMeasurable (G' 0) μ := by
      have he1 : Measurable (fun a => Real.exp (ε a * lam1) - 1) :=
        (Real.continuous_exp.measurable.comp (hε_m.mul measurable_const)).sub measurable_const
      have he0 : Measurable (fun a => Real.exp (ε a * (0 : ℝ))) :=
        Real.continuous_exp.measurable.comp (hε_m.mul measurable_const)
      have hC0 : Measurable (fun a => twoTimeComb (ε a) lam1 0 (p1 a) (p2 a) (p12 a)) := by
        dsimp only [twoTimeComb]
        have hz : Measurable (fun a => Real.exp (ε a * (0 : ℝ)) - 1) := he0.sub measurable_const
        exact ((measurable_const.add (he1.mul hp1_m)).add (hz.mul hp2_m)).add
          ((he1.mul hz).mul hp12_m)
      exact (hw_m.mul (((hε_m.mul he0).mul (hp2_m.add (he1.mul hp12_m))).div
        hC0)).aestronglyMeasurable
    have hbnd1_int : Integrable bnd1 μ :=
      ((hi1.const_mul K1).add hi2).const_mul (Real.exp (|lam1| + 2))
    have hG'_bnd : ∀ᵐ a ∂μ, ∀ l2 ∈ Metric.ball (0 : ℝ) 1, ‖G' l2 a‖ ≤ bnd1 a := by
      refine ae_of_all _ fun a l2 hl2 => ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hl2
      have habs1 : |ε a * lam1| = |lam1| := by
        rw [abs_mul, abs_eq_one_of_sq_eq_one (hε_sq a), one_mul]
      have habs2 : |ε a * l2| = |l2| := by
        rw [abs_mul, abs_eq_one_of_sq_eq_one (hε_sq a), one_mul]
      have hC_low : Real.exp (-|lam1| - 1) ≤ twoTimeComb (ε a) lam1 l2 (p1 a) (p2 a) (p12 a) := by
        have hb := (twoTimeCombination_bounds (lam1 := ε a * lam1) (lam2 := ε a * l2)
          (x1 := x1 a) (x2 := x2 a) hR).1
        rw [habs1, habs2] at hb
        exact (Real.exp_le_exp.mpr (by linarith)).trans hb
      have hC_pos : 0 < twoTimeComb (ε a) lam1 l2 (p1 a) (p2 a) (p12 a) :=
        (Real.exp_pos _).trans_le hC_low
      have hexp2_le : Real.exp (ε a * l2) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by linarith [le_abs_self (ε a * l2), habs2])
      have hnum_le : |p2 a + (Real.exp (ε a * lam1) - 1) * p12 a| ≤ K1 * p1 a + p2 a := by
        have htri := abs_add_le (p2 a) ((Real.exp (ε a * lam1) - 1) * p12 a)
        rw [abs_of_nonneg (cdf_nonneg _ _), abs_mul,
          abs_of_nonneg (bivariateStdGaussianCDF_nonneg _ _ _)] at htri
        have hk1 := abs_exp_mul_sub_one_le (lam := lam1) (hε_sq a)
        have hb12 := bivariateStdGaussianCDF_le_fst (x1 := x1 a) (x2 := x2 a) hR
        have hprod : |Real.exp (ε a * lam1) - 1| * p12 a ≤ K1 * p1 a :=
          mul_le_mul hk1 hb12 (bivariateStdGaussianCDF_nonneg _ _ _) (by dsimp [K1]; positivity)
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul,
        abs_eq_one_of_sq_eq_one (hε_sq a), one_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos hC_pos]
      have hquot : Real.exp (ε a * l2) * |p2 a + (Real.exp (ε a * lam1) - 1) * p12 a| /
          twoTimeComb (ε a) lam1 l2 (p1 a) (p2 a) (p12 a) ≤
          Real.exp (|lam1| + 2) * (K1 * p1 a + p2 a) := by
        rw [div_le_iff₀ hC_pos]
        have hexp_prod : Real.exp 1 ≤ Real.exp (|lam1| + 2) * Real.exp (-|lam1| - 1) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc Real.exp (ε a * l2) * |p2 a + (Real.exp (ε a * lam1) - 1) * p12 a|
            ≤ Real.exp 1 * (K1 * p1 a + p2 a) :=
              mul_le_mul hexp2_le hnum_le (abs_nonneg _) (Real.exp_pos _).le
          _ ≤ (Real.exp (|lam1| + 2) * Real.exp (-|lam1| - 1)) * (K1 * p1 a + p2 a) :=
              mul_le_mul_of_nonneg_right hexp_prod
                (add_nonneg (mul_nonneg (by dsimp [K1]; positivity) (cdf_nonneg _ _))
                  (cdf_nonneg _ _))
          _ = Real.exp (|lam1| + 2) * (K1 * p1 a + p2 a) * Real.exp (-|lam1| - 1) := by ring
          _ ≤ Real.exp (|lam1| + 2) * (K1 * p1 a + p2 a) *
                twoTimeComb (ε a) lam1 l2 (p1 a) (p2 a) (p12 a) :=
              mul_le_mul_of_nonneg_left hC_low
                (mul_nonneg (Real.exp_pos _).le
                  (add_nonneg (mul_nonneg (by dsimp [K1]; positivity) (cdf_nonneg _ _))
                    (cdf_nonneg _ _)))
      calc |w a| * (Real.exp (ε a * l2) * |p2 a + (Real.exp (ε a * lam1) - 1) * p12 a| /
              twoTimeComb (ε a) lam1 l2 (p1 a) (p2 a) (p12 a))
          ≤ |w a| * (Real.exp (|lam1| + 2) * (K1 * p1 a + p2 a)) :=
            mul_le_mul_of_nonneg_left hquot (abs_nonneg _)
        _ = bnd1 a := by dsimp [bnd1]; ring
    have hG_diff : ∀ᵐ a ∂μ, ∀ l2 ∈ Metric.ball (0 : ℝ) 1,
        HasDerivAt (fun x => G x a) (G' l2 a) l2 :=
      ae_of_all _ fun a l2 _ =>
        (hasDerivAt_log_twoTimeComb_snd hR (hε_sq a) lam1 l2).const_mul (w a)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) one_pos) hG_meas hG0_int hG'0_meas hG'_bnd hbnd1_int
      hG_diff).2
    rw [hd.deriv]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp [G', H, twoTimeComb]
    simp
  rw [mixedSecondCumulant_apply, funext hstep1]
  let H' : ℝ → α → ℝ := fun lam1 a =>
    w a * (Real.exp (ε a * lam1) * (p12 a - p1 a * p2 a) /
      (1 + (Real.exp (ε a * lam1) - 1) * p1 a) ^ 2)
  let bnd2 : α → ℝ := fun a => (2 * Real.exp 3) * (|w a| * p1 a)
  have hH_meas : ∀ᶠ l1 in 𝓝 (0 : ℝ), AEStronglyMeasurable (H l1) μ := by
    refine Eventually.of_forall fun l1 => ?_
    have he1 : Measurable (fun a => Real.exp (ε a * l1) - 1) :=
      (Real.continuous_exp.measurable.comp (hε_m.mul measurable_const)).sub measurable_const
    exact (hw_m.mul ((hε_m.mul (hp2_m.add (he1.mul hp12_m))).div
      (measurable_const.add (he1.mul hp1_m)))).aestronglyMeasurable
  have hH0_int : Integrable (H 0) μ := by
    refine hi2.mono' ?_ (ae_of_all _ fun a => ?_)
    · have he1 : Measurable (fun a => Real.exp (ε a * (0 : ℝ)) - 1) :=
        (Real.continuous_exp.measurable.comp (hε_m.mul measurable_const)).sub measurable_const
      exact (hw_m.mul ((hε_m.mul (hp2_m.add (he1.mul hp12_m))).div
        (measurable_const.add (he1.mul hp1_m)))).aestronglyMeasurable
    · dsimp only [H, p1, p2, p12]
      rw [Real.norm_eq_abs]
      simp only [mul_zero, Real.exp_zero, sub_self, zero_mul, add_zero, div_one,
        abs_mul, abs_eq_one_of_sq_eq_one (hε_sq a), one_mul,
        abs_of_nonneg (cdf_nonneg _ _), le_rfl]
  have hH'0_meas : AEStronglyMeasurable (H' 0) μ := by
    have he0 : Measurable (fun a => Real.exp (ε a * (0 : ℝ))) :=
      Real.continuous_exp.measurable.comp (hε_m.mul measurable_const)
    have hz : Measurable (fun a => Real.exp (ε a * (0 : ℝ)) - 1) := he0.sub measurable_const
    exact (hw_m.mul ((he0.mul (hp12_m.sub (hp1_m.mul hp2_m))).div
      ((measurable_const.add (hz.mul hp1_m)).pow_const 2))).aestronglyMeasurable
  have hbnd2_int : Integrable bnd2 μ := hi1.const_mul (2 * Real.exp 3)
  have hH'_bnd : ∀ᵐ a ∂μ, ∀ l1 ∈ Metric.ball (0 : ℝ) 1, ‖H' l1 a‖ ≤ bnd2 a := by
    refine ae_of_all _ fun a l1 hl1 => ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hl1
    have habs1 : |ε a * l1| = |l1| := by
      rw [abs_mul, abs_eq_one_of_sq_eq_one (hε_sq a), one_mul]
    have hden_low : Real.exp (-1) ≤ 1 + (Real.exp (ε a * l1) - 1) * p1 a := by
      have h0 := exp_neg_abs_le_one_add (hε_sq a)
        (cdf_nonneg (gaussianReal 0 1) (x1 a)) (cdf_le_one (gaussianReal 0 1) (x1 a)) (lam := l1)
      exact (Real.exp_le_exp.mpr (by linarith)).trans h0
    have hden_pos : 0 < 1 + (Real.exp (ε a * l1) - 1) * p1 a := (Real.exp_pos _).trans_le hden_low
    have hden_sq_low : Real.exp (-2) ≤ (1 + (Real.exp (ε a * l1) - 1) * p1 a) ^ 2 := by
      have hsq : Real.exp (-2) = Real.exp (-1) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; norm_num
      rw [hsq]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hden_low 2
    have hexp1_le : Real.exp (ε a * l1) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by linarith [le_abs_self (ε a * l1), habs1])
    have hdiff_le : |p12 a - p1 a * p2 a| ≤ 2 * p1 a := by
      have hb12 := bivariateStdGaussianCDF_le_fst (x1 := x1 a) (x2 := x2 a) hR
      have hp12_nn := bivariateStdGaussianCDF_nonneg (x1 a) (x2 a) R
      have hp1_nn := cdf_nonneg (gaussianReal 0 1) (x1 a)
      have hp2_nn := cdf_nonneg (gaussianReal 0 1) (x2 a)
      have hp2_le1 := cdf_le_one (gaussianReal 0 1) (x2 a)
      have hprod_le : p1 a * p2 a ≤ p1 a := mul_le_of_le_one_right hp1_nn hp2_le1
      have hprod_nn : 0 ≤ p1 a * p2 a := mul_nonneg hp1_nn hp2_nn
      dsimp only [p1, p2, p12] at hprod_le hprod_nn ⊢
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (sq_pos_of_pos hden_pos)]
    have hquot : Real.exp (ε a * l1) * |p12 a - p1 a * p2 a| /
        (1 + (Real.exp (ε a * l1) - 1) * p1 a) ^ 2 ≤ 2 * Real.exp 3 * p1 a := by
      rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
      have hexp3 : Real.exp 1 = Real.exp 3 * Real.exp (-2) := by
        rw [← Real.exp_add]; congr 1; norm_num
      calc Real.exp (ε a * l1) * |p12 a - p1 a * p2 a|
          ≤ Real.exp 1 * (2 * p1 a) :=
            mul_le_mul hexp1_le hdiff_le (abs_nonneg _) (Real.exp_pos _).le
        _ = 2 * Real.exp 3 * p1 a * Real.exp (-2) := by rw [hexp3]; ring
        _ ≤ 2 * Real.exp 3 * p1 a * (1 + (Real.exp (ε a * l1) - 1) * p1 a) ^ 2 :=
            mul_le_mul_of_nonneg_left hden_sq_low
              (mul_nonneg (by positivity) (cdf_nonneg (gaussianReal 0 1) (x1 a)))
    calc |w a| * (Real.exp (ε a * l1) * |p12 a - p1 a * p2 a| /
            (1 + (Real.exp (ε a * l1) - 1) * p1 a) ^ 2)
        ≤ |w a| * (2 * Real.exp 3 * p1 a) := mul_le_mul_of_nonneg_left hquot (abs_nonneg _)
      _ = bnd2 a := by dsimp [bnd2]; ring
  have hH_diff : ∀ᵐ a ∂μ, ∀ l1 ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun x => H x a) (H' l1 a) l1 :=
    ae_of_all _ fun a l1 _ =>
      (hasDerivAt_ratio_twoTimeComb_fst hR (hε_sq a) l1).const_mul (w a)
  have hd2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) one_pos) hH_meas hH0_int hH'0_meas hH'_bnd hbnd2_int
    hH_diff).2
  rw [hd2.deriv]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp [H', p1, p2, p12]
  simp

/-! ### 4. Quenched-position two-time correlations (Eqs. (13b), (13c), (13d)) -/

private lemma integral_domainWall_bivariate_sub_zero {s1 s2 R : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hR : |R| ≤ 1) (ρa ρb : ℝ) :
    ∫ y : ℝ, domainWallDensity ρa ρb y *
        (bivariateStdGaussianCDF ((if y ≤ 0 then 1 else -1) * y / s1)
            ((if y ≤ 0 then 1 else -1) * y / s2) R -
          cdf (gaussianReal 0 1) ((if y ≤ 0 then 1 else -1) * y / s1) *
            cdf (gaussianReal 0 1) ((if y ≤ 0 then 1 else -1) * y / s2)) =
      correlationPrefactor ρa ρb *
        (√(s1 ^ 2 + s2 ^ 2) - √(s1 ^ 2 - 2 * R * s1 * s2 + s2 ^ 2)) := by
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  obtain ⟨hiR_Iic, hvR_Iic⟩ := integral_Iic_bivariateStdGaussianCDF_div hs1 hs2 hR
  obtain ⟨hi0_Iic, hv0_Iic⟩ := integral_Iic_bivariateStdGaussianCDF_div hs1 hs2 h0
  let dIic : ℝ → ℝ := fun y =>
    bivariateStdGaussianCDF (y / s1) (y / s2) R - bivariateStdGaussianCDF (y / s1) (y / s2) 0
  have hdIic_int : IntegrableOn dIic (Iic 0) := hiR_Iic.sub hi0_Iic
  have hdIic_val : ∫ y in Iic (0 : ℝ), dIic y =
      (√(s1 ^ 2 + s2 ^ 2) - √(s1 ^ 2 - 2 * R * s1 * s2 + s2 ^ 2)) / (2 * √(2 * π)) := by
    rw [show dIic = fun y => bivariateStdGaussianCDF (y / s1) (y / s2) R -
      bivariateStdGaussianCDF (y / s1) (y / s2) 0 from rfl,
      integral_sub hiR_Iic hi0_Iic, hvR_Iic, hv0_Iic]
    have hzero_rad : s1 ^ 2 - 2 * 0 * s1 * s2 + s2 ^ 2 = s1 ^ 2 + s2 ^ 2 := by ring
    rw [hzero_rad]
    ring
  have hdIoi_int : IntegrableOn (fun y : ℝ => dIic (-y)) (Ioi 0) :=
    integrableOn_Ioi_neg_of_Iic hdIic_int
  let F : ℝ → ℝ := fun y => domainWallDensity ρa ρb y *
    (bivariateStdGaussianCDF ((if y ≤ 0 then 1 else -1) * y / s1)
        ((if y ≤ 0 then 1 else -1) * y / s2) R -
      cdf (gaussianReal 0 1) ((if y ≤ 0 then 1 else -1) * y / s1) *
        cdf (gaussianReal 0 1) ((if y ≤ 0 then 1 else -1) * y / s2))
  have hF_Iic_eq : EqOn F (fun y => ρa * dIic y) (Iic 0) := fun y hy => by
    change y ≤ 0 at hy
    simp only [F, dIic, domainWallDensity_of_nonpos hy, hy, ↓reduceIte, one_mul,
      bivariateStdGaussianCDF_zero]
  have hF_Ioi_eq : EqOn F (fun y => ρb * dIic (-y)) (Ioi 0) := fun y hy => by
    change 0 < y at hy
    have hnot : ¬ (y ≤ 0) := not_le.mpr hy
    simp only [F, dIic, domainWallDensity_of_pos hy, hnot, ↓reduceIte, neg_one_mul,
      bivariateStdGaussianCDF_zero]
  have hF_Iic_int : IntegrableOn F (Iic 0) :=
    IntegrableOn.congr_fun (hdIic_int.const_mul ρa)
      (fun y hy => (hF_Iic_eq hy).symm) measurableSet_Iic
  have hF_Ioi_int : IntegrableOn F (Ioi 0) :=
    IntegrableOn.congr_fun (hdIoi_int.const_mul ρb)
      (fun y hy => (hF_Ioi_eq hy).symm) measurableSet_Ioi
  change ∫ y : ℝ, F y = _
  rw [← intervalIntegral.integral_Iic_add_Ioi hF_Iic_int hF_Ioi_int,
    setIntegral_congr_fun measurableSet_Iic hF_Iic_eq,
    setIntegral_congr_fun measurableSet_Ioi hF_Ioi_eq,
    integral_const_mul, integral_const_mul]
  have hneg : ∫ y in Ioi (0 : ℝ), dIic (-y) = ∫ y in Iic (0 : ℝ), dIic y :=
    integral_Ioi_neg_eq_Iic_zero dIic
  have h8 : 2 * √(2 * π) = √(8 * π) := by
    symm
    rw [show (8 : ℝ) * π = 2 ^ 2 * (2 * π) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [hneg, hdIic_val, h8, correlationPrefactor_apply]
  ring

private lemma mixedSecondCumulant_domainWall_gaussian {s1 s2 R : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hR : |R| ≤ 1) (ρa ρb : ℝ) :
    mixedSecondCumulant (fun lam1 lam2 => ∫ y : ℝ, domainWallDensity ρa ρb y *
      Real.log (twoTimeComb (if y ≤ 0 then 1 else -1) lam1 lam2
        (cdf (gaussianReal 0 1) ((if y ≤ 0 then 1 else -1) * y / s1))
        (cdf (gaussianReal 0 1) ((if y ≤ 0 then 1 else -1) * y / s2))
        (bivariateStdGaussianCDF ((if y ≤ 0 then 1 else -1) * y / s1)
          ((if y ≤ 0 then 1 else -1) * y / s2) R))) =
      correlationPrefactor ρa ρb *
        (√(s1 ^ 2 + s2 ^ 2) - √(s1 ^ 2 - 2 * R * s1 * s2 + s2 ^ 2)) := by
  let ε : ℝ → ℝ := fun y => if y ≤ 0 then 1 else -1
  have hε_m : Measurable ε :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const
  have hε_sq : ∀ y : ℝ, ε y ^ 2 = 1 := fun y => by
    dsimp [ε]; by_cases hy : y ≤ 0 <;> simp [hy]
  have hint_scale : ∀ {s : ℝ} (hs : 0 < s),
      Integrable (fun y : ℝ => |domainWallDensity ρa ρb y| *
        cdf (gaussianReal 0 1) (ε y * y / s)) volume := by
    intro s hs
    have hIic := (integral_Iic_cdf_gaussianReal_div hs).1
    have hIoi : IntegrableOn (fun y : ℝ => cdf (gaussianReal 0 1) (-y / s)) (Ioi 0) :=
      integrableOn_Ioi_neg_of_Iic hIic
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine IntegrableOn.congr_fun (hIic.const_mul |ρa|) (fun y hy => ?_) measurableSet_Iic
      change y ≤ 0 at hy
      simp [ε, hy]
    · refine IntegrableOn.congr_fun (hIoi.const_mul |ρb|) (fun y hy => ?_) measurableSet_Ioi
      change 0 < y at hy
      simp [ε, domainWallDensity_of_pos hy, not_le.mpr hy]
  have hx1_m : Measurable (fun y : ℝ => ε y * y / s1) :=
    (hε_m.mul measurable_id).div_const s1
  have hx2_m : Measurable (fun y : ℝ => ε y * y / s2) :=
    (hε_m.mul measurable_id).div_const s2
  rw [mixedSecondCumulant_integral_log_twoTimeComb hR (measurable_domainWallDensity ρa ρb) hε_m
    hx1_m hx2_m hε_sq (hint_scale hs1) (hint_scale hs2)]
  exact integral_domainWall_bivariate_sub_zero hs1 hs2 hR ρa ρb

/-- Exact two-time connected current correlation in the `(\mathrm{qu}, \mathrm{an})` ensemble
(`Main.tex` Eq. (13b), `eq: correlation QA`). -/
theorem twoTimeCorrQuAn_eq {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe ρa ρb : ℝ)
    (ht1 : 0 < t1) (ht12 : t1 < t2) :
    twoTimeCorrQuAn D τ pe ρa ρb t1 t2 =
      correlationPrefactor ρa ρb *
        (√(annealedVar D τ pe t1 + annealedVar D τ pe t2) - annealedStd D τ pe (t2 - t1)) := by
  have ht2 : 0 < t2 := ht1.trans ht12
  have hs1 := annealedStd_pos hD hτ pe ht1
  have hs2 := annealedStd_pos hD hτ pe ht2
  have hR := (abs_annealedCorrCoeff_lt_one hD hτ pe ht1 ht12).le
  have hfun : twoTimeCgfQuAn D τ pe ρa ρb t1 t2 = fun lam1 lam2 =>
      ∫ y : ℝ, domainWallDensity ρa ρb y *
        Real.log (twoTimeComb (if y ≤ 0 then 1 else -1) lam1 lam2
          (cdf (gaussianReal 0 1) ((if y ≤ 0 then 1 else -1) * y / annealedStd D τ pe t1))
          (cdf (gaussianReal 0 1) ((if y ≤ 0 then 1 else -1) * y / annealedStd D τ pe t2))
          (bivariateStdGaussianCDF ((if y ≤ 0 then 1 else -1) * y / annealedStd D τ pe t1)
            ((if y ≤ 0 then 1 else -1) * y / annealedStd D τ pe t2)
            (annealedCorrCoeff D τ pe t1 t2))) := by
    ext lam1 lam2
    rw [twoTimeCgfQuAn_apply]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [twoTimeComb]
    congr 2
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte, one_mul, twoTimeAnnealedFactor_of_nonpos hy,
        annealedParticleFactor_of_nonpos hy,
        integral_Ioi_annealedPropagator_eq_cdf hD hτ pe ht1 y,
        integral_Ioi_annealedPropagator_eq_cdf hD hτ pe ht2 y,
        integral_Ioi_twoTimeAnnealedPropagator hD hτ pe ht1 ht12 y]
      ring
    · have hy' : 0 < y := lt_of_not_ge hy
      simp only [hy, ↓reduceIte, neg_one_mul, twoTimeAnnealedFactor_of_pos hy',
        annealedParticleFactor_of_pos hy',
        integral_Iic_annealedPropagator_eq_cdf hD hτ pe ht1 y,
        integral_Iic_annealedPropagator_eq_cdf hD hτ pe ht2 y,
        integral_Iic_twoTimeAnnealedPropagator hD hτ pe ht1 ht12 y]
      ring
  rw [twoTimeCorrQuAn_apply, hfun, mixedSecondCumulant_domainWall_gaussian hs1 hs2 hR ρa ρb]
  have hsq1 : annealedStd D τ pe t1 ^ 2 = annealedVar D τ pe t1 := by
    rw [annealedStd_apply]; exact Real.sq_sqrt (annealedVar_pos hD hτ pe ht1).le
  have hsq2 : annealedStd D τ pe t2 ^ 2 = annealedVar D τ pe t2 := by
    rw [annealedStd_apply]; exact Real.sq_sqrt (annealedVar_pos hD hτ pe ht2).le
  have hrad : annealedStd D τ pe t1 ^ 2 -
      2 * annealedCorrCoeff D τ pe t1 t2 * annealedStd D τ pe t1 * annealedStd D τ pe t2 +
      annealedStd D τ pe t2 ^ 2 = annealedVar D τ pe (t2 - t1) := by
    have hmid : 2 * annealedCorrCoeff D τ pe t1 t2 * annealedStd D τ pe t1 *
        annealedStd D τ pe t2 = 2 * annealedCov12 D τ pe t1 t2 := by
      rw [annealedCorrCoeff_apply]
      field_simp [(mul_pos hs1 hs2).ne']
    rw [hmid, hsq1, hsq2]
    linarith [annealedVar_sub_two_mul_annealedCov12_add D τ pe t1 t2]
  rw [hrad, hsq1, hsq2, ← annealedStd_apply]

/-- Exact two-time connected current correlation in the `(\mathrm{qu}, 0)` ensemble
(`Main.tex` Eq. (13d), `eq: correlation Q0`). -/
theorem twoTimeCorrQuZero_eq {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe ρa ρb : ℝ)
    (ht1 : 0 < t1) (ht12 : t1 < t2) :
    twoTimeCorrQuZero D τ pe ρa ρb t1 t2 =
      correlationPrefactor ρa ρb *
        (√(quenchedVar D τ pe t1 + quenchedVar D τ pe t2) -
          √(annealedVar D τ pe (t2 - t1) - driftDiffSq D τ pe t1 t2)) := by
  have ht2 : 0 < t2 := ht1.trans ht12
  have hs1 := quenchedStd_pos hD hτ pe ht1
  have hs2 := quenchedStd_pos hD hτ pe ht2
  have hR := (abs_quenchedCorrCoeff_lt_one hD hτ pe ht1 ht12).le
  have hmp0 : ∀ (y t : ℝ), meanPos τ y 0 t = y := fun y t => by simp [meanPos_apply]
  have hfun : twoTimeCgfQuZero D τ pe ρa ρb t1 t2 = fun lam1 lam2 =>
      ∫ y : ℝ, domainWallDensity ρa ρb y *
        Real.log (twoTimeComb (if y ≤ 0 then 1 else -1) lam1 lam2
          (cdf (gaussianReal 0 1) ((if y ≤ 0 then 1 else -1) * y / quenchedStd D τ pe t1))
          (cdf (gaussianReal 0 1) ((if y ≤ 0 then 1 else -1) * y / quenchedStd D τ pe t2))
          (bivariateStdGaussianCDF ((if y ≤ 0 then 1 else -1) * y / quenchedStd D τ pe t1)
            ((if y ≤ 0 then 1 else -1) * y / quenchedStd D τ pe t2)
            (quenchedCorrCoeff D τ pe t1 t2))) := by
    ext lam1 lam2
    rw [twoTimeCgfQuZero_apply]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [twoTimeComb]
    congr 2
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte, one_mul, twoTimeParticleFactor_of_nonpos hy,
        singleParticleFactor_of_nonpos hy,
        integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht1 y 0,
        integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht2 y 0,
        integral_Ioi_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y 0, hmp0]
      ring
    · have hy' : 0 < y := lt_of_not_ge hy
      simp only [hy, ↓reduceIte, neg_one_mul, twoTimeParticleFactor_of_pos hy',
        singleParticleFactor_of_pos hy',
        integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht1 y 0,
        integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht2 y 0,
        integral_Iic_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y 0, hmp0]
      ring
  rw [twoTimeCorrQuZero_apply, hfun, mixedSecondCumulant_domainWall_gaussian hs1 hs2 hR ρa ρb]
  have hsq1 : quenchedStd D τ pe t1 ^ 2 = quenchedVar D τ pe t1 := by
    rw [quenchedStd_apply]; exact Real.sq_sqrt (quenchedVar_pos hD hτ pe ht1).le
  have hsq2 : quenchedStd D τ pe t2 ^ 2 = quenchedVar D τ pe t2 := by
    rw [quenchedStd_apply]; exact Real.sq_sqrt (quenchedVar_pos hD hτ pe ht2).le
  have hrad : quenchedStd D τ pe t1 ^ 2 -
      2 * quenchedCorrCoeff D τ pe t1 t2 * quenchedStd D τ pe t1 * quenchedStd D τ pe t2 +
      quenchedStd D τ pe t2 ^ 2 =
      annealedVar D τ pe (t2 - t1) - driftDiffSq D τ pe t1 t2 := by
    have hmid : 2 * quenchedCorrCoeff D τ pe t1 t2 * quenchedStd D τ pe t1 *
        quenchedStd D τ pe t2 = 2 * quenchedCov12 D τ pe t1 t2 := by
      rw [quenchedCorrCoeff_apply]
      field_simp [(mul_pos hs1 hs2).ne']
    rw [hmid, hsq1, hsq2, driftDiffSq_apply]
    linarith [quenchedVar_sub_two_mul_quenchedCov12_add hD.le hτ pe t1 t2]
  rw [hrad, hsq1, hsq2]

private lemma integrable_prod_mb_domainWall_cdf {D τ pe : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hpe : 0 < pe) (ρa ρb t : ℝ) (ht : 0 < t) :
    Integrable (fun uy : ℝ × ℝ => |maxwellBoltzmannPDF D τ pe uy.1 *
        domainWallDensity ρa ρb uy.2| *
      cdf (gaussianReal 0 1)
        ((if uy.2 ≤ 0 then 1 else -1) * meanPos τ uy.2 uy.1 t / quenchedStd D τ pe t))
      ((volume : Measure ℝ).prod volume) := by
  have hs := quenchedStd_pos hD hτ pe ht
  let M : ℝ := max |ρa| |ρb|
  have hM_nn : 0 ≤ M := (abs_nonneg ρa).trans (le_max_left _ _)
  let c : ℝ := |τ * (1 - Real.exp (-t / τ))|
  let A : ℝ := 2 * M * (quenchedStd D τ pe t / √(2 * π))
  let B : ℝ := 2 * M * c
  let H : ℝ × ℝ → ℝ := fun uy =>
    |maxwellBoltzmannPDF D τ pe uy.1 * domainWallDensity ρa ρb uy.2| *
      cdf (gaussianReal 0 1)
        ((if uy.2 ≤ 0 then 1 else -1) * meanPos τ uy.2 uy.1 t / quenchedStd D τ pe t)
  have hmb_m : Measurable (maxwellBoltzmannPDF D τ pe) := by
    rw [funext (maxwellBoltzmannPDF_apply D τ pe)]; exact measurable_gaussianPDFReal 0 _
  have hε_m : Measurable (fun uy : ℝ × ℝ => if uy.2 ≤ 0 then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const
  have hH_m : Measurable H := by
    refine (continuous_abs.measurable.comp ((hmb_m.comp measurable_fst).mul
      ((measurable_domainWallDensity ρa ρb).comp measurable_snd))).mul ?_
    exact (monotone_cdf _).measurable.comp
      ((hε_m.mul (by simp only [meanPos_apply]; fun_prop)).div_const _)
  have hy_part : ∀ u : ℝ, Integrable (fun y : ℝ => H (u, y)) volume ∧
      ∫ y : ℝ, ‖H (u, y)‖ ≤ maxwellBoltzmannPDF D τ pe u * (A + B * |u|) := fun u => by
    let d : ℝ := u * τ * (1 - Real.exp (-t / τ))
    have hIic := integrableOn_cdf_shift_Iic hs d
    have hIoi_base := integrableOn_cdf_shift_Iic hs (-d)
    let gIoi : ℝ → ℝ := fun y => cdf (gaussianReal 0 1) ((-y - d) / quenchedStd D τ pe t)
    have hIoi_int : IntegrableOn gIoi (Ioi 0) := by
      have h := integrableOn_Ioi_neg_of_Iic hIoi_base.1
      exact h.congr_fun (fun y _ => rfl) measurableSet_Ioi
    have hIoi_le : ∫ y in Ioi (0 : ℝ), gIoi y ≤ quenchedStd D τ pe t / √(2 * π) + |d| := by
      have hv : ∫ y in Ioi (0 : ℝ), gIoi y =
          ∫ y in Iic (0 : ℝ), cdf (gaussianReal 0 1) ((y + -d) / quenchedStd D τ pe t) :=
        integral_Ioi_neg_eq_Iic_zero
          (fun y : ℝ => cdf (gaussianReal 0 1) ((y + -d) / quenchedStd D τ pe t))
      rw [hv, ← abs_neg d]; exact hIoi_base.2
    have hH_nn : ∀ y : ℝ, 0 ≤ H (u, y) := fun y =>
      mul_nonneg (abs_nonneg _) (cdf_nonneg _ _)
    have hmb_nn := maxwellBoltzmannPDF_nonneg D τ pe u
    have hle_Iic : ∀ y ∈ Iic (0 : ℝ), H (u, y) ≤
        maxwellBoltzmannPDF D τ pe u * M *
          cdf (gaussianReal 0 1) ((y + d) / quenchedStd D τ pe t) := fun y hy => by
      change y ≤ 0 at hy
      have hdw : |domainWallDensity ρa ρb y| ≤ M := by
        rw [domainWallDensity_of_nonpos hy]; exact le_max_left _ _
      have hm : meanPos τ y u t = y + d := meanPos_apply τ y u t
      dsimp only [H]
      rw [abs_mul, abs_of_nonneg hmb_nn, ite_eq_left hy, one_mul, hm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdw hmb_nn) (cdf_nonneg _ _)
    have hle_Ioi : ∀ y ∈ Ioi (0 : ℝ), H (u, y) ≤
        maxwellBoltzmannPDF D τ pe u * M * gIoi y := fun y hy => by
      change 0 < y at hy
      have hdw : |domainWallDensity ρa ρb y| ≤ M := by
        rw [domainWallDensity_of_pos hy]; exact le_max_right _ _
      have hm : -meanPos τ y u t = -y - d := by rw [meanPos_apply]; dsimp only [d]; ring
      dsimp only [H]
      rw [abs_mul, abs_of_nonneg hmb_nn, ite_eq_right (not_le.mpr hy), neg_one_mul, hm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdw hmb_nn) (cdf_nonneg _ _)
    have hHy_m : Measurable (fun y : ℝ => H (u, y)) :=
      hH_m.comp (measurable_const.prodMk measurable_id)
    have h1 : IntegrableOn (fun y : ℝ => H (u, y)) (Iic 0) :=
      (hIic.1.const_mul (maxwellBoltzmannPDF D τ pe u * M)).mono' hHy_m.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Iic fun y hy => by
          rw [Real.norm_of_nonneg (hH_nn y)]; exact hle_Iic y hy)
    have h2 : IntegrableOn (fun y : ℝ => H (u, y)) (Ioi 0) :=
      (hIoi_int.const_mul (maxwellBoltzmannPDF D τ pe u * M)).mono' hHy_m.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => by
          rw [Real.norm_of_nonneg (hH_nn y)]; exact hle_Ioi y hy)
    have hfull : Integrable (fun y : ℝ => H (u, y)) volume := by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact h1.union h2
    refine ⟨hfull, ?_⟩
    rw [← intervalIntegral.integral_Iic_add_Ioi h1.norm h2.norm]
    have hb1 : ∫ y in Iic (0 : ℝ), ‖H (u, y)‖ ≤
        maxwellBoltzmannPDF D τ pe u * M * (quenchedStd D τ pe t / √(2 * π) + |d|) := by
      calc ∫ y in Iic (0 : ℝ), ‖H (u, y)‖
          ≤ ∫ y in Iic (0 : ℝ), maxwellBoltzmannPDF D τ pe u * M *
              cdf (gaussianReal 0 1) ((y + d) / quenchedStd D τ pe t) :=
            setIntegral_mono_on h1.norm (hIic.1.const_mul _) measurableSet_Iic fun y hy => by
              rw [Real.norm_of_nonneg (hH_nn y)]; exact hle_Iic y hy
        _ = maxwellBoltzmannPDF D τ pe u * M *
              ∫ y in Iic (0 : ℝ), cdf (gaussianReal 0 1) ((y + d) / quenchedStd D τ pe t) :=
            integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hIic.2 (mul_nonneg hmb_nn hM_nn)
    have hb2 : ∫ y in Ioi (0 : ℝ), ‖H (u, y)‖ ≤
        maxwellBoltzmannPDF D τ pe u * M * (quenchedStd D τ pe t / √(2 * π) + |d|) := by
      calc ∫ y in Ioi (0 : ℝ), ‖H (u, y)‖
          ≤ ∫ y in Ioi (0 : ℝ), maxwellBoltzmannPDF D τ pe u * M * gIoi y :=
            setIntegral_mono_on h2.norm (hIoi_int.const_mul _) measurableSet_Ioi fun y hy => by
              rw [Real.norm_of_nonneg (hH_nn y)]; exact hle_Ioi y hy
        _ = maxwellBoltzmannPDF D τ pe u * M * ∫ y in Ioi (0 : ℝ), gIoi y :=
            integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hIoi_le (mul_nonneg hmb_nn hM_nn)
    have hd_abs : |d| = c * |u| := by dsimp [d, c]; rw [mul_assoc, abs_mul, mul_comm |u|]
    have halg : maxwellBoltzmannPDF D τ pe u * M * (quenchedStd D τ pe t / √(2 * π) + |d|) * 2 =
        maxwellBoltzmannPDF D τ pe u * (A + B * |u|) := by
      rw [hd_abs]; dsimp [A, B]; ring
    linarith
  have hu_dom : Integrable (fun u : ℝ => maxwellBoltzmannPDF D τ pe u * (A + B * |u|)) volume := by
    have hv_ne : Real.toNNReal (D * pe ^ 2 / τ) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
    have hu1 : Integrable (fun u : ℝ => maxwellBoltzmannPDF D τ pe u) volume := by
      simp_rw [maxwellBoltzmannPDF_apply]; exact integrable_gaussianPDFReal 0 _
    have hu2 : Integrable (fun u : ℝ => |u| * maxwellBoltzmannPDF D τ pe u) volume := by
      have h := integrable_abs_gaussianReal 0 (Real.toNNReal (D * pe ^ 2 / τ))
      rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv_ne] at h
      simpa [maxwellBoltzmannPDF_apply, smul_eq_mul, mul_comm] using h
    refine ((hu1.const_mul A).add (hu2.const_mul B)).congr (ae_of_all _ fun u => ?_)
    dsimp only [Pi.add_apply]; ring
  rw [integrable_prod_iff hH_m.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun u => (hy_part u).1, ?_⟩
  refine hu_dom.mono' hH_m.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (hy_part u).2

private lemma integral_mb_bivariateCDF_meanPos {D τ pe t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht1 : 0 < t1) (ht12 : t1 < t2)
    {sgn r : ℝ} (hsgn : sgn ^ 2 = 1) (hr : |r| ≤ 1) (y : ℝ) :
    ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        bivariateStdGaussianCDF (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1)
          (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2) r =
      bivariateStdGaussianCDF (sgn * y / annealedStd D τ pe t1)
        (sgn * y / annealedStd D τ pe t2)
        ((r * quenchedStd D τ pe t1 * quenchedStd D τ pe t2 +
          driftCoeff D τ pe t1 * driftCoeff D τ pe t2) /
          (annealedStd D τ pe t1 * annealedStd D τ pe t2)) := by
  have ht2 : 0 < t2 := ht1.trans ht12
  have hs1 := quenchedStd_pos hD hτ pe ht1
  have hs2 := quenchedStd_pos hD hτ pe ht2
  let s0 : ℝ := √(D * pe ^ 2 / τ)
  have hv_ne : Real.toNNReal (D * pe ^ 2 / τ) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  let g : ℝ → ℝ := fun u => bivariateStdGaussianCDF
    (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1)
    (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2) r
  have hg_m : Measurable g := (measurable_bivariateStdGaussianCDF r).comp
    (Measurable.prodMk (by simp only [meanPos_apply]; fun_prop)
      (by simp only [meanPos_apply]; fun_prop))
  have hsub : (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * g u) =
      ∫ z : ℝ, gaussianPDFReal 0 1 z * g (s0 * z) := by
    have hmap : gaussianReal 0 (Real.toNNReal (D * pe ^ 2 / τ)) =
        (gaussianReal 0 1).map (fun z : ℝ => s0 * z) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1; apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mk]
      exact (Real.sq_sqrt (by positivity)).symm
    have hlhs : (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * g u) =
        ∫ u : ℝ, g u ∂gaussianReal 0 (Real.toNNReal (D * pe ^ 2 / τ)) := by
      simp only [maxwellBoltzmannPDF_apply, integral_gaussianReal_eq_integral_smul hv_ne,
        smul_eq_mul]
    have hrhs : (∫ z : ℝ, gaussianPDFReal 0 1 z * g (s0 * z)) =
        ∫ z : ℝ, g (s0 * z) ∂gaussianReal 0 1 := by
      simp only [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
    rw [hlhs, hmap, integral_map (by fun_prop) hg_m.aestronglyMeasurable, ← hrhs]
  rw [hsub]
  have hd_eq : ∀ t : ℝ, s0 * (τ * (1 - Real.exp (-t / τ))) = driftCoeff D τ pe t := fun t => by
    rw [driftCoeff_apply]
    have hs0_τ : s0 * τ = pe * √(D * τ) := by
      dsimp only [s0]
      rw [show D * pe ^ 2 / τ = pe ^ 2 * (D / τ) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hpe.le, Real.sqrt_div hD.le, mul_assoc]
      have hsqt : √τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
      rw [show √D / √τ * τ = √D * √τ by field_simp [hsqt]; rw [Real.sq_sqrt hτ.le],
        ← Real.sqrt_mul hD.le τ]
    linear_combination (1 - Real.exp (-t / τ)) * hs0_τ
  have hrew : (fun z : ℝ => gaussianPDFReal 0 1 z * g (s0 * z)) = fun z : ℝ =>
      gaussianPDFReal 0 1 z * bivariateStdGaussianCDF
        ((sgn * y - (-sgn * driftCoeff D τ pe t1) * z) / quenchedStd D τ pe t1)
        ((sgn * y - (-sgn * driftCoeff D τ pe t2) * z) / quenchedStd D τ pe t2) r := by
    ext z; dsimp only [g]
    rw [meanPos_apply, meanPos_apply, ← hd_eq t1, ← hd_eq t2]
    congr 2 <;> ring
  have hs_var1 : quenchedStd D τ pe t1 ^ 2 + (-sgn * driftCoeff D τ pe t1) ^ 2 =
      annealedVar D τ pe t1 := by
    rw [quenchedStd_apply, Real.sq_sqrt (quenchedVar_pos hD hτ pe ht1).le, mul_pow, neg_sq, hsgn,
      one_mul, quenchedVar_apply]; ring
  have hs_var2 : quenchedStd D τ pe t2 ^ 2 + (-sgn * driftCoeff D τ pe t2) ^ 2 =
      annealedVar D τ pe t2 := by
    rw [quenchedStd_apply, Real.sq_sqrt (quenchedVar_pos hD hτ pe ht2).le, mul_pow, neg_sq, hsgn,
      one_mul, quenchedVar_apply]; ring
  rw [hrew, integral_gaussianReal_bivariateStdGaussianCDF hs1 hs2 hr
    (-sgn * driftCoeff D τ pe t1) (-sgn * driftCoeff D τ pe t2) (sgn * y) (sgn * y),
    hs_var1, hs_var2, ← annealedStd_apply, ← annealedStd_apply]
  congr 1
  rw [show (-sgn * driftCoeff D τ pe t1) * (-sgn * driftCoeff D τ pe t2) =
    sgn ^ 2 * (driftCoeff D τ pe t1 * driftCoeff D τ pe t2) by ring, hsgn, one_mul]

/-- Exact two-time connected current correlation in the `(\mathrm{qu}, \mathrm{qu})` ensemble
(`Main.tex` Eq. (13c), `eq: correlation QQ`). -/
theorem twoTimeCorrQuQu_eq {D τ pe t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe)
    (ρa ρb : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    twoTimeCorrQuQu D τ pe ρa ρb t1 t2 =
      correlationPrefactor ρa ρb *
        (√(quenchedVar D τ pe t1 + quenchedVar D τ pe t2 + driftDiffSq D τ pe t1 t2) -
          annealedStd D τ pe (t2 - t1)) := by
  have ht2 : 0 < t2 := ht1.trans ht12
  have hs1 := quenchedStd_pos hD hτ pe ht1
  have hs2 := quenchedStd_pos hD hτ pe ht2
  have has1 := annealedStd_pos hD hτ pe ht1
  have has2 := annealedStd_pos hD hτ pe ht2
  have hR := (abs_quenchedCorrCoeff_lt_one hD hτ pe ht1 ht12).le
  have hR_tilde := (abs_annealedCorrCoeff_lt_one hD hτ pe ht1 ht12).le
  have hR_drift := (abs_driftCoeff_mul_div_annealedStd_lt_one hD hτ pe ht1 ht12).le
  let w : ℝ × ℝ → ℝ := fun uy => maxwellBoltzmannPDF D τ pe uy.1 * domainWallDensity ρa ρb uy.2
  let ε : ℝ × ℝ → ℝ := fun uy => if uy.2 ≤ 0 then 1 else -1
  let x1 : ℝ × ℝ → ℝ := fun uy => ε uy * meanPos τ uy.2 uy.1 t1 / quenchedStd D τ pe t1
  let x2 : ℝ × ℝ → ℝ := fun uy => ε uy * meanPos τ uy.2 uy.1 t2 / quenchedStd D τ pe t2
  have hmb_m : Measurable (maxwellBoltzmannPDF D τ pe) := by
    rw [funext (maxwellBoltzmannPDF_apply D τ pe)]; exact measurable_gaussianPDFReal 0 _
  have hw_m : Measurable w :=
    (hmb_m.comp measurable_fst).mul ((measurable_domainWallDensity ρa ρb).comp measurable_snd)
  have hε_m : Measurable ε :=
    Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const
  have hx1_m : Measurable x1 :=
    (hε_m.mul (by simp only [meanPos_apply]; fun_prop)).div_const _
  have hx2_m : Measurable x2 :=
    (hε_m.mul (by simp only [meanPos_apply]; fun_prop)).div_const _
  have hε_sq : ∀ uy : ℝ × ℝ, ε uy ^ 2 = 1 := fun uy => by
    dsimp [ε]; by_cases hy : uy.2 ≤ 0 <;> simp [hy]
  have hi1 := integrable_prod_mb_domainWall_cdf hD hτ hpe ρa ρb t1 ht1
  have hi2 := integrable_prod_mb_domainWall_cdf hD hτ hpe ρa ρb t2 ht2
  have hcomb_eq : ∀ (lam1 lam2 y u : ℝ),
      twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u =
        twoTimeComb (ε (u, y)) lam1 lam2 (cdf (gaussianReal 0 1) (x1 (u, y)))
          (cdf (gaussianReal 0 1) (x2 (u, y)))
          (bivariateStdGaussianCDF (x1 (u, y)) (x2 (u, y)) (quenchedCorrCoeff D τ pe t1 t2)) := by
    intro lam1 lam2 y u
    dsimp only [twoTimeComb, ε, x1, x2]
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte, one_mul, twoTimeParticleFactor_of_nonpos hy,
        singleParticleFactor_of_nonpos hy,
        integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
        integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht2 y u,
        integral_Ioi_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u]
      ring
    · have hy' : 0 < y := lt_of_not_ge hy
      simp only [hy, ↓reduceIte, neg_one_mul, twoTimeParticleFactor_of_pos hy',
        singleParticleFactor_of_pos hy',
        integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
        integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht2 y u,
        integral_Iic_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u]
      ring
  have hcgf_prod : twoTimeCgfQuQu D τ pe ρa ρb t1 t2 = fun lam1 lam2 =>
      ∫ uy : ℝ × ℝ, w uy * Real.log (twoTimeComb (ε uy) lam1 lam2
        (cdf (gaussianReal 0 1) (x1 uy)) (cdf (gaussianReal 0 1) (x2 uy))
        (bivariateStdGaussianCDF (x1 uy) (x2 uy) (quenchedCorrCoeff D τ pe t1 t2)))
        ∂((volume : Measure ℝ).prod volume) := by
    ext lam1 lam2
    have hint_prod := integrable_mul_log_twoTimeComb hR hw_m hε_m hx1_m hx2_m hε_sq hi1 hi2
      lam1 lam2
    rw [twoTimeCgfQuQu_apply, integral_prod_symm _ hint_prod]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [w]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [hcomb_eq lam1 lam2 y u]
    ring
  rw [twoTimeCorrQuQu_apply, hcgf_prod,
    mixedSecondCumulant_integral_log_twoTimeComb hR hw_m hε_m hx1_m hx2_m hε_sq hi1 hi2]
  have hdiff_int : Integrable (fun uy : ℝ × ℝ => w uy *
      (bivariateStdGaussianCDF (x1 uy) (x2 uy) (quenchedCorrCoeff D τ pe t1 t2) -
        cdf (gaussianReal 0 1) (x1 uy) * cdf (gaussianReal 0 1) (x2 uy)))
      ((volume : Measure ℝ).prod volume) := by
    refine (hi1.const_mul 2).mono' ?_ (ae_of_all _ fun uy => ?_)
    · exact (hw_m.mul (((measurable_bivariateStdGaussianCDF _).comp (hx1_m.prodMk hx2_m)).sub
        (((monotone_cdf _).measurable.comp hx1_m).mul
          ((monotone_cdf _).measurable.comp hx2_m)))).aestronglyMeasurable
    · have hb12 := bivariateStdGaussianCDF_le_fst (x1 := x1 uy) (x2 := x2 uy) hR
      have hp12_nn := bivariateStdGaussianCDF_nonneg (x1 uy) (x2 uy)
        (quenchedCorrCoeff D τ pe t1 t2)
      have hp1_nn := cdf_nonneg (gaussianReal 0 1) (x1 uy)
      have hp2_nn := cdf_nonneg (gaussianReal 0 1) (x2 uy)
      have hp2_le1 := cdf_le_one (gaussianReal 0 1) (x2 uy)
      have hprod_le : cdf (gaussianReal 0 1) (x1 uy) * cdf (gaussianReal 0 1) (x2 uy) ≤
          cdf (gaussianReal 0 1) (x1 uy) := mul_le_of_le_one_right hp1_nn hp2_le1
      have hprod_nn : 0 ≤ cdf (gaussianReal 0 1) (x1 uy) * cdf (gaussianReal 0 1) (x2 uy) :=
        mul_nonneg hp1_nn hp2_nn
      have hsub_le : |bivariateStdGaussianCDF (x1 uy) (x2 uy) (quenchedCorrCoeff D τ pe t1 t2) -
          cdf (gaussianReal 0 1) (x1 uy) * cdf (gaussianReal 0 1) (x2 uy)| ≤
          2 * cdf (gaussianReal 0 1) (x1 uy) := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_mul]
      calc |w uy| * |bivariateStdGaussianCDF (x1 uy) (x2 uy) (quenchedCorrCoeff D τ pe t1 t2) -
              cdf (gaussianReal 0 1) (x1 uy) * cdf (gaussianReal 0 1) (x2 uy)|
          ≤ |w uy| * (2 * cdf (gaussianReal 0 1) (x1 uy)) :=
            mul_le_mul_of_nonneg_left hsub_le (abs_nonneg _)
        _ = 2 * (|w uy| * cdf (gaussianReal 0 1) (x1 uy)) := by ring
  rw [integral_prod_symm _ hdiff_int]
  let rDrift : ℝ := (driftCoeff D τ pe t1 * driftCoeff D τ pe t2) /
    (annealedStd D τ pe t1 * annealedStd D τ pe t2)
  have hinner_y : ∀ y : ℝ, ∫ u : ℝ, w (u, y) *
      (bivariateStdGaussianCDF (x1 (u, y)) (x2 (u, y)) (quenchedCorrCoeff D τ pe t1 t2) -
        cdf (gaussianReal 0 1) (x1 (u, y)) * cdf (gaussianReal 0 1) (x2 (u, y))) =
      domainWallDensity ρa ρb y *
        (bivariateStdGaussianCDF ((if y ≤ 0 then 1 else -1) * y / annealedStd D τ pe t1)
            ((if y ≤ 0 then 1 else -1) * y / annealedStd D τ pe t2)
            (annealedCorrCoeff D τ pe t1 t2) -
          bivariateStdGaussianCDF ((if y ≤ 0 then 1 else -1) * y / annealedStd D τ pe t1)
            ((if y ≤ 0 then 1 else -1) * y / annealedStd D τ pe t2) rDrift) := fun y => by
    let sgn : ℝ := if y ≤ 0 then 1 else -1
    have hsgn : sgn ^ 2 = 1 := by dsimp [sgn]; by_cases hy : y ≤ 0 <;> simp [hy]
    have hmb_int : Integrable (maxwellBoltzmannPDF D τ pe) volume := by
      rw [funext (maxwellBoltzmannPDF_apply D τ pe)]; exact integrable_gaussianPDFReal 0 _
    have hterm_int : ∀ r : ℝ, Integrable (fun u : ℝ => maxwellBoltzmannPDF D τ pe u *
        bivariateStdGaussianCDF (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1)
          (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2) r) volume := fun r => by
      have hm : Measurable (fun u : ℝ => bivariateStdGaussianCDF
          (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1)
          (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2) r) :=
        (measurable_bivariateStdGaussianCDF r).comp
          (Measurable.prodMk (by simp only [meanPos_apply]; fun_prop)
            (by simp only [meanPos_apply]; fun_prop))
      refine hmb_int.mono' (hmb_m.mul hm).aestronglyMeasurable (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u),
        abs_of_nonneg (bivariateStdGaussianCDF_nonneg _ _ _)]
      exact mul_le_of_le_one_right (maxwellBoltzmannPDF_nonneg D τ pe u)
        (bivariateStdGaussianCDF_le_one _ _ _)
    have hpull : ∫ u : ℝ, w (u, y) *
        (bivariateStdGaussianCDF (x1 (u, y)) (x2 (u, y)) (quenchedCorrCoeff D τ pe t1 t2) -
          cdf (gaussianReal 0 1) (x1 (u, y)) * cdf (gaussianReal 0 1) (x2 (u, y))) =
        domainWallDensity ρa ρb y *
          ((∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
              bivariateStdGaussianCDF (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1)
                (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2)
                (quenchedCorrCoeff D τ pe t1 t2)) -
            ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
              bivariateStdGaussianCDF (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1)
                (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2) 0) := by
      rw [← integral_sub (hterm_int _) (hterm_int 0), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only [w, x1, x2, ε, sgn]
      rw [← bivariateStdGaussianCDF_zero]
      ring
    rw [hpull, integral_mb_bivariateCDF_meanPos hD hτ hpe ht1 ht12 hsgn hR y,
      integral_mb_bivariateCDF_meanPos hD hτ hpe ht1 ht12 hsgn (by norm_num : |(0 : ℝ)| ≤ 1) y]
    have hcorr1 : (quenchedCorrCoeff D τ pe t1 t2 * quenchedStd D τ pe t1 *
        quenchedStd D τ pe t2 + driftCoeff D τ pe t1 * driftCoeff D τ pe t2) /
        (annealedStd D τ pe t1 * annealedStd D τ pe t2) = annealedCorrCoeff D τ pe t1 t2 := by
      rw [quenchedCorrCoeff_apply, mul_assoc (quenchedCov12 D τ pe t1 t2 / _),
        div_mul_cancel₀ _ (mul_pos hs1 hs2).ne',
        ← annealedCov12_eq_quenchedCov12_add hD.le hτ pe t1 t2, ← annealedCorrCoeff_apply]
    have hcorr0 : (0 * quenchedStd D τ pe t1 * quenchedStd D τ pe t2 +
        driftCoeff D τ pe t1 * driftCoeff D τ pe t2) /
        (annealedStd D τ pe t1 * annealedStd D τ pe t2) = rDrift := by
      dsimp only [rDrift]; ring
    rw [hcorr1, hcorr0]
  rw [integral_congr_ae (ae_of_all _ hinner_y)]
  obtain ⟨hi1_Iic, hv1_Iic⟩ := integral_Iic_bivariateStdGaussianCDF_div has1 has2 hR_tilde
  obtain ⟨hi2_Iic, hv2_Iic⟩ := integral_Iic_bivariateStdGaussianCDF_div has1 has2 hR_drift
  let dIic : ℝ → ℝ := fun y =>
    bivariateStdGaussianCDF (y / annealedStd D τ pe t1) (y / annealedStd D τ pe t2)
        (annealedCorrCoeff D τ pe t1 t2) -
      bivariateStdGaussianCDF (y / annealedStd D τ pe t1) (y / annealedStd D τ pe t2) rDrift
  have hdIic_int : IntegrableOn dIic (Iic 0) := hi1_Iic.sub hi2_Iic
  have hdIoi_int : IntegrableOn (fun y : ℝ => dIic (-y)) (Ioi 0) :=
    integrableOn_Ioi_neg_of_Iic hdIic_int
  let G : ℝ → ℝ := fun y => domainWallDensity ρa ρb y *
    (bivariateStdGaussianCDF ((if y ≤ 0 then 1 else -1) * y / annealedStd D τ pe t1)
        ((if y ≤ 0 then 1 else -1) * y / annealedStd D τ pe t2)
        (annealedCorrCoeff D τ pe t1 t2) -
      bivariateStdGaussianCDF ((if y ≤ 0 then 1 else -1) * y / annealedStd D τ pe t1)
        ((if y ≤ 0 then 1 else -1) * y / annealedStd D τ pe t2) rDrift)
  have hG_Iic_eq : EqOn G (fun y => ρa * dIic y) (Iic 0) := fun y hy => by
    change y ≤ 0 at hy
    simp only [G, dIic, domainWallDensity_of_nonpos hy, hy, ↓reduceIte, one_mul]
  have hG_Ioi_eq : EqOn G (fun y => ρb * dIic (-y)) (Ioi 0) := fun y hy => by
    change 0 < y at hy
    simp only [G, dIic, domainWallDensity_of_pos hy, not_le.mpr hy, ↓reduceIte, neg_one_mul]
  have hG_Iic_int : IntegrableOn G (Iic 0) :=
    IntegrableOn.congr_fun (hdIic_int.const_mul ρa)
      (fun y hy => (hG_Iic_eq hy).symm) measurableSet_Iic
  have hG_Ioi_int : IntegrableOn G (Ioi 0) :=
    IntegrableOn.congr_fun (hdIoi_int.const_mul ρb)
      (fun y hy => (hG_Ioi_eq hy).symm) measurableSet_Ioi
  change ∫ y : ℝ, G y = _
  rw [← intervalIntegral.integral_Iic_add_Ioi hG_Iic_int hG_Ioi_int,
    setIntegral_congr_fun measurableSet_Iic hG_Iic_eq,
    setIntegral_congr_fun measurableSet_Ioi hG_Ioi_eq,
    integral_const_mul, integral_const_mul]
  have hneg : ∫ y in Ioi (0 : ℝ), dIic (-y) = ∫ y in Iic (0 : ℝ), dIic y :=
    integral_Ioi_neg_eq_Iic_zero dIic
  have hsq1 : annealedStd D τ pe t1 ^ 2 = annealedVar D τ pe t1 := by
    rw [annealedStd_apply]; exact Real.sq_sqrt (annealedVar_pos hD hτ pe ht1).le
  have hsq2 : annealedStd D τ pe t2 ^ 2 = annealedVar D τ pe t2 := by
    rw [annealedStd_apply]; exact Real.sq_sqrt (annealedVar_pos hD hτ pe ht2).le
  have hrad1 : annealedStd D τ pe t1 ^ 2 -
      2 * annealedCorrCoeff D τ pe t1 t2 * annealedStd D τ pe t1 * annealedStd D τ pe t2 +
      annealedStd D τ pe t2 ^ 2 = annealedVar D τ pe (t2 - t1) := by
    have hmid : 2 * annealedCorrCoeff D τ pe t1 t2 * annealedStd D τ pe t1 *
        annealedStd D τ pe t2 = 2 * annealedCov12 D τ pe t1 t2 := by
      rw [annealedCorrCoeff_apply]; field_simp [(mul_pos has1 has2).ne']
    rw [hmid, hsq1, hsq2]
    linarith [annealedVar_sub_two_mul_annealedCov12_add D τ pe t1 t2]
  have hrad2 : annealedStd D τ pe t1 ^ 2 -
      2 * rDrift * annealedStd D τ pe t1 * annealedStd D τ pe t2 +
      annealedStd D τ pe t2 ^ 2 =
      quenchedVar D τ pe t1 + quenchedVar D τ pe t2 + driftDiffSq D τ pe t1 t2 := by
    have hmid : 2 * rDrift * annealedStd D τ pe t1 * annealedStd D τ pe t2 =
        2 * driftCoeff D τ pe t1 * driftCoeff D τ pe t2 := by
      dsimp only [rDrift]; field_simp [(mul_pos has1 has2).ne']
    rw [hmid, hsq1, hsq2, quenchedVar_apply, quenchedVar_apply, driftDiffSq_apply]
    ring
  have hdIic_val : ∫ y in Iic (0 : ℝ), dIic y =
      (√(quenchedVar D τ pe t1 + quenchedVar D τ pe t2 + driftDiffSq D τ pe t1 t2) -
        annealedStd D τ pe (t2 - t1)) / √(8 * π) := by
    have h8 : 2 * √(2 * π) = √(8 * π) := by
      symm
      rw [show (8 : ℝ) * π = 2 ^ 2 * (2 * π) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [show dIic = fun y => bivariateStdGaussianCDF (y / annealedStd D τ pe t1)
          (y / annealedStd D τ pe t2) (annealedCorrCoeff D τ pe t1 t2) -
        bivariateStdGaussianCDF (y / annealedStd D τ pe t1)
          (y / annealedStd D τ pe t2) rDrift from rfl,
      integral_sub hi1_Iic hi2_Iic, hv1_Iic, hv2_Iic, hrad1, hrad2, ← annealedStd_apply, h8]
    ring
  rw [hneg, hdIic_val, correlationPrefactor_apply]
  ring

/-! ### 5. Strict separation between `(\mathrm{qu}, \mathrm{qu})` and `(\mathrm{qu}, 0)` -/

/-- Strict positivity `\gamma_{12}^2 = (a_{t_1} - a_{t_2})^2 > 0` for `D, \tau, \mathrm{Pe} > 0`
and `t_1 < t_2`. -/
theorem driftDiffSq_pos {D τ pe t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe)
    (ht12 : t1 < t2) :
    0 < driftDiffSq D τ pe t1 t2 := by
  rw [driftDiffSq_apply]
  apply sq_pos_of_ne_zero
  rw [driftCoeff_apply, driftCoeff_apply]
  have hexp : Real.exp (-t2 / τ) < Real.exp (-t1 / τ) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg ht12) hτ)
  have hc : 0 < pe * √(D * τ) := by positivity
  nlinarith

/-- Strict inequality `\langle Q_{t_1} Q_{t_2} \rangle_{\mathrm{qu},\mathrm{qu}} <`
`\langle Q_{t_1} Q_{t_2} \rangle_{\mathrm{qu},0}` for all `D, \tau, \mathrm{Pe} > 0`,
`\rho_a + \rho_b > 0`, and `0 < t_1 < t_2` (`Main.tex` line 220). -/
theorem twoTimeCorrQuQu_lt_twoTimeCorrQuZero {D τ pe ρa ρb t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (hρ : 0 < ρa + ρb)
    (ht1 : 0 < t1) (ht12 : t1 < t2) :
    twoTimeCorrQuQu D τ pe ρa ρb t1 t2 < twoTimeCorrQuZero D τ pe ρa ρb t1 t2 := by
  rw [twoTimeCorrQuQu_eq hD hτ hpe ρa ρb ht1 ht12, twoTimeCorrQuZero_eq hD hτ pe ρa ρb ht1 ht12]
  have hpref : 0 < correlationPrefactor ρa ρb := by
    rw [correlationPrefactor_apply]; positivity
  refine mul_lt_mul_of_pos_left ?_ hpref
  set A : ℝ := quenchedVar D τ pe t1 + quenchedVar D τ pe t2
  set δ : ℝ := driftDiffSq D τ pe t1 t2
  set B : ℝ := annealedVar D τ pe (t2 - t1) - δ
  have hA_pos : 0 < A := add_pos (quenchedVar_pos hD hτ pe ht1)
    (quenchedVar_pos hD hτ pe (ht1.trans ht12))
  have hδ_pos : 0 < δ := driftDiffSq_pos hD hτ hpe ht12
  have hAB : A - B = 2 * quenchedCov12 D τ pe t1 t2 := by
    dsimp only [A, B, δ]
    rw [driftDiffSq_apply]
    linarith [quenchedVar_sub_two_mul_quenchedCov12_add hD.le hτ pe t1 t2]
  have hB_pos : 0 < B := by
    have hqf := quenchedVar_quadratic_form_ge hD hτ pe ht1 ht12 1
    have h2D : 0 < 2 * D * (t2 - t1) := mul_pos (mul_pos two_pos hD) (sub_pos.mpr ht12)
    have hB_eq : B = quenchedVar D τ pe t2 - 2 * 1 * quenchedCov12 D τ pe t1 t2 +
        1 ^ 2 * quenchedVar D τ pe t1 := by dsimp only [A, B] at hAB ⊢; linarith
    linarith
  have hAB_pos : 0 < A - B := by rw [hAB]; linarith [quenchedCov12_pos hD hτ pe ht1 ht12]
  have hBδ : annealedStd D τ pe (t2 - t1) = √(B + δ) := by
    rw [annealedStd_apply]; congr 1; dsimp only [B]; ring
  rw [hBδ]
  have hden1 : 0 < √A + √B := by positivity
  have hden2 : 0 < √(A + δ) + √(B + δ) := by positivity
  have hrat1 : √(A + δ) - √(B + δ) = (A - B) / (√(A + δ) + √(B + δ)) := by
    rw [eq_div_iff hden2.ne']
    calc (√(A + δ) - √(B + δ)) * (√(A + δ) + √(B + δ))
        = √(A + δ) ^ 2 - √(B + δ) ^ 2 := by ring
      _ = (A + δ) - (B + δ) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ = A - B := by ring
  have hrat2 : √A - √B = (A - B) / (√A + √B) := by
    rw [eq_div_iff hden1.ne']
    calc (√A - √B) * (√A + √B) = √A ^ 2 - √B ^ 2 := by ring
      _ = A - B := by rw [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_pos.le]
  rw [hrat1, hrat2]
  refine div_lt_div_of_pos_left hAB_pos hden1 ?_
  exact add_lt_add (Real.sqrt_lt_sqrt hA_pos.le (by linarith))
    (Real.sqrt_lt_sqrt hB_pos.le (by linarith))

/-- At uniform equilibrium density `\rho_a = \rho_b = \rho > 0`, the two-time correlations
`\langle Q_{t_1} Q_{t_2} \rangle_{\mathrm{qu},\mathrm{qu}}` and
`\langle Q_{t_1} Q_{t_2} \rangle_{\mathrm{qu},0}` remain strictly distinct (`Main.tex` line 220,
`Supp_Mat.tex` line 330). -/
theorem twoTimeCorrQuQu_ne_twoTimeCorrQuZero_of_eq_density {D τ pe ρ t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (hρ : 0 < ρ)
    (ht1 : 0 < t1) (ht12 : t1 < t2) :
    twoTimeCorrQuQu D τ pe ρ ρ t1 t2 ≠ twoTimeCorrQuZero D τ pe ρ ρ t1 t2 :=
  (twoTimeCorrQuQu_lt_twoTimeCorrQuZero hD hτ hpe (by linarith) ht1 ht12).ne

/-- Unlike single-time CGFs (which coincide at `\rho_a = \rho_b = \rho`), the two-time CGFs
`twoTimeCgfQuQu` and `twoTimeCgfQuZero` do not coincide even at uniform equilibrium density
`\rho > 0` (`Main.tex` line 220, `Supp_Mat.tex` line 330). -/
theorem exists_twoTimeCgfQuQu_ne_twoTimeCgfQuZero_of_eq_density {D τ pe ρ t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (hρ : 0 < ρ)
    (ht1 : 0 < t1) (ht12 : t1 < t2) :
    ∃ lam1 lam2 : ℝ,
      twoTimeCgfQuQu D τ pe ρ ρ t1 t2 lam1 lam2 ≠
        twoTimeCgfQuZero D τ pe ρ ρ t1 t2 lam1 lam2 := by
  by_contra h_eq
  push Not at h_eq
  have hfn : twoTimeCgfQuQu D τ pe ρ ρ t1 t2 = twoTimeCgfQuZero D τ pe ρ ρ t1 t2 := by
    ext lam1 lam2; exact h_eq lam1 lam2
  apply twoTimeCorrQuQu_ne_twoTimeCorrQuZero_of_eq_density hD hτ hpe hρ ht1 ht12
  rw [twoTimeCorrQuQu_apply, twoTimeCorrQuZero_apply, hfn]

end Papers.arxiv_2608_25916
