module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Christophe Mourrat and Adrien Schertzer, "On the local nature of the de Almeida-Thouless
line for mixed p-spin glasses", arXiv:2602.04383 (v1), https://arxiv.org/abs/2602.04383.
Original paper copyright (c) 2026 Jean-Christophe Mourrat and Adrien Schertzer, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_04383.HopfLax
public import Papers.arxiv_2602_04383.ReplicaSymmetric
public import Papers.arxiv_2602_04383.ZeroFieldPhase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2602_04383.ATInclusion
import Papers.arxiv_2602_04383.HighTempRS
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Failure of the Generalized de Almeida–Thouless Criterion (`arXiv:2602.04383v1`)

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the main
results of Jean-Christophe Mourrat and Adrien Schertzer, *"On the local nature of the de
Almeida-Thouless line for mixed $p$-spin glasses"*
(`The_generalized_AT-line.tex`, `arXiv:2602.04383v1`):

- **Theorem 1 (`\label{theorem:main}`, lines 251–256, 479–537) & Jagannath–Tobasco
  Conjecture 1.6 (`\cite[Conjecture~1.6]{JagTob}`, lines 244–245, 323)**:
  `mem_atRegion_zero_field_of_sq_mul_two_c2_le_one`,
  `mem_atRegionLiteral_zero_field_of_sq_mul_two_c2_le_one`,
  `not_mem_rsRegion_mixedCounterexample`, `exists_mixedPSpin_atRegion_not_subset_rsRegion`,
  `theorem_main`, `JagannathTobascoConjecture`, `not_jagannathTobascoConjecture`.
- **Remark 2 (`\label{rem:singl}`, lines 257–271, 537–614)**: `zeroFieldRSFreeEnergySet`,
  `criticalBeta`, `nonempty_zeroFieldRSFreeEnergySet`, `bddAbove_zeroFieldRSFreeEnergySet`,
  `zero_lt_criticalBeta`, `paperParisiInf_criticalBeta_eq_rsZero`, `mem_rsRegion_criticalBeta`,
  `criticalBeta_eq_sSup_rsRegion`, `isUniqueMinOn_rsFreeEnergy_zero_at_criticalBeta`,
  `exists_delta_isUniqueMinOn_rsFreeEnergy_mixedCounterexample`,
  `exists_mixedPSpin_unique_rsMinimizer_atCoeff_lt_one_not_mem_rsRegion`, `rsMinimizers`,
  `nonempty_rsMinimizers`, `rsMinimizers_subset_atFixedPoints`, `atInfRSMin`,
  `bddBelow_atCoeff_rsMinimizers_image`, `exists_isMinOn_rsMinimizers`, `atRegionRSMin`,
  `rsRegion_subset_atRegionRSMin`, `atRegionRSMin_subset_atRegion`,
  `exists_mixedPSpin_atRegionRSMin_not_subset_rsRegion`.
- **Remark 3 (`\label{r.pure.psin}`, lines 273–280)**: re-exported from `ZeroFieldPhase`
  (`exists_pos_not_mem_rsRegion_of_c2_eq_zero`,
  `atRegion_inter_zero_field_ne_rsRegion_of_c2_eq_zero`,
  `exists_pureThreeSpin_c2_eq_zero_witness`).
- **Joint non-vacuity witness**: `exists_nondegenerate_joint_witness`.

## Formalization notes

- Both the canonical square-rooted AT definitions (`atRegion`, `atCoeff`) and the literal
  un-square-rooted definitions from lines 221 and 225 (`atRegionLiteral`, `atCoeffLiteral`)
  violate the conjectured inclusion into `rsRegion`. Formalization-note counterexamples for the
  literal typographical slips live in the companion formalization-notes module of this package
  (see `Papers/arxiv_2602_04383/README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2602_04383

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

private lemma paperParisiInf_zero_le_sqrt {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {β : ℝ} (hlow : 2 * Real.log 2 < β ^ 2 * xi0 c 1) :
    paperParisiInf c β 0 ≤ Real.sqrt (2 * (β ^ 2 * xi0 c 1) * Real.log 2) - Real.log 2 := by
  let w : ℕ → ℝ := scaledPSpinWeight c β
  have hw := hc.isAdmissiblePSpinWeights_mul_sqrt β
  have hlow_w : 2 * Real.log 2 < pSpinCovSeries w 1 := by
    rw [← xi_def, xi_eq_sq_mul_xi0]; exact hlow
  let Ω : ℕ → Type := fun N ↦ PSpinCouplingIndex N → ℝ
  let P : ∀ N, Measure (Ω N) := fun N ↦
    Measure.infinitePi fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1
  let g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ := fun _ idx ω ↦ ω idx
  have htend := (mixed_pSpin_parisi_formula.{0} hw 0).2.2.1 Ω P g
    fun N _ ↦ isStandardGaussianDisorder_infinitePi N
  rw [paperParisiInf_eq_parisiVariationalInf_sub_log_two hc β 0]
  have h1 : parisiVariationalInf w 0 ≤ Real.sqrt (2 * pSpinCovSeries w 1 * Real.log 2) :=
    le_of_tendsto' htend fun N ↦ by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [pSpinFreeEnergy_zero_dim]; exact Real.sqrt_nonneg _
      · exact pSpinFreeEnergy_zero_le_sqrt hN hw hlow_w (isStandardGaussianDisorder_infinitePi N)
  rw [← xi_def, xi_eq_sq_mul_xi0] at h1; linarith

private lemma log_cosh_ge_abs_sub_log_two (x : ℝ) :
    |x| - Real.log 2 ≤ Real.log (Real.cosh x) := by
  have h1 : Real.exp |x| ≤ 2 * Real.cosh x := by
    rw [← Real.cosh_abs x, Real.cosh_eq]; linarith [Real.exp_pos (-|x|)]
  have hlog := Real.log_le_log (Real.exp_pos |x|) h1
  rw [Real.log_exp, Real.log_mul two_ne_zero (Real.cosh_pos x).ne'] at hlog; linarith

private lemma rsFreeEnergy_zero_ge_abs_expectation {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {β : ℝ} (hβ : 0 ≤ β) :
    β * Real.sqrt (xi0Deriv c q) * Real.sqrt (2 / Real.pi) - Real.log 2 ≤
      rsFreeEnergy c q β 0 := by
  set s : ℝ := β * Real.sqrt (xi0Deriv c q)
  have hs : 0 ≤ s := mul_nonneg hβ (Real.sqrt_nonneg _)
  have hint_abs : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) :=
    TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have hint_lc : Integrable (fun z : ℝ ↦ Real.log (Real.cosh (s * z))) (gaussianReal 0 1) := by
    refine ((hint_abs.const_mul s).add (integrable_const (Real.log 2))).mono'
      (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).log
        fun z ↦ (Real.cosh_pos _).ne').aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh _))]
    have hcosh_le : Real.cosh (s * z) ≤ Real.exp (s * |z|) := by
      have h1 : Real.exp (s * z) ≤ Real.exp (s * |z|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self z) hs)
      have h2 : Real.exp (-(s * z)) ≤ Real.exp (s * |z|) := by
        have hneg : -(s * z) = s * (-z) := by ring
        rw [hneg]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs z) hs)
      rw [Real.cosh_eq]; linarith
    have hup := (Real.log_le_log (Real.cosh_pos _) hcosh_le).trans_eq (Real.log_exp _)
    dsimp only [Pi.add_apply]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hrem : 0 ≤ xi0 c 1 - xi0 c q - (1 - q) * xi0Deriv c q := by
    let g : ℝ → ℝ := fun r ↦ xi0 c r - xi0 c q - (r - q) * xi0Deriv c q
    have hg_deriv : ∀ r : ℝ, HasDerivAt g (xi0Deriv c r - xi0Deriv c q) r := fun r ↦ by
      have hd1 := (hasDerivAt_xi0 hc r).fun_sub (hasDerivAt_const r (xi0 c q))
      have hd2 := ((hasDerivAt_id r).fun_sub (hasDerivAt_const r q)).mul_const (xi0Deriv c q)
      exact (hd1.fun_sub hd2).congr_deriv (by ring)
    have hg_cont : Continuous g :=
      continuous_iff_continuousAt.mpr fun r ↦ (hg_deriv r).continuousAt
    have hg_mono : MonotoneOn g (Set.Ici q) :=
      monotoneOn_of_deriv_nonneg (convex_Ici q) hg_cont.continuousOn
        (fun r _ ↦ (hg_deriv r).differentiableAt.differentiableWithinAt)
        fun r hr ↦ by
          rw [(hg_deriv r).deriv]
          have hrq : q ≤ r := interior_subset hr
          exact sub_nonneg.mpr
            (monotoneOn_xi0Deriv hc (Set.mem_Ici.mpr hq.1)
              (Set.mem_Ici.mpr (hq.1.trans hrq)) hrq)
    have hg0 : g q = 0 := by dsimp only [g]; ring
    have hg1 := hg_mono le_rfl hq.2 hq.2
    dsimp only [g] at hg1; linarith
  have hconv_nn : 0 ≤ (1 / 2) * β ^ 2 * (xi0 c 1 - xi0 c q - (1 - q) * xi0Deriv c q) := by
    positivity
  rw [rsFreeEnergy_def]
  have hint_ge := integral_mono ((hint_abs.const_mul s).sub (integrable_const (Real.log 2)))
    hint_lc fun z ↦ by
      have hlc := log_cosh_ge_abs_sub_log_two (s * z)
      rwa [abs_mul, abs_of_nonneg hs] at hlc
  dsimp only [Pi.sub_apply] at hint_ge
  rw [integral_sub (hint_abs.const_mul s) (integrable_const (Real.log 2)),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    TauCeti.Probability.integral_abs_gaussianReal] at hint_ge
  simpa [s, zero_add] using add_le_add hint_ge hconv_nn

/-! ### Section 1: Zero-Field AT Inclusion and RS Breakdown for Mixed Perturbations -/

section TheoremOne

/-- At zero external field $h = 0$, if $\beta^2 \xi_0''(0) = 2 \beta^2 c_2 \le 1$, then
$(\beta, 0) \in \mathrm{AT}$. -/
theorem mem_atRegion_zero_field_of_sq_mul_two_c2_le_one {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) {β : ℝ} (hβ : β ^ 2 * (2 * c 2) ≤ 1) :
    (β, 0) ∈ atRegion c := by
  rw [mem_atRegion_iff]
  calc atInf c β 0 ≤ atCoeff c 0 β 0 := atInf_le_of_mem (zero_mem_atFixedPoints_zero c β)
    _ = β ^ 2 * (2 * c 2) := atCoeff_zero_zero hc β
    _ ≤ 1 := hβ

/-- Literal-formula counterpart of `mem_atRegion_zero_field_of_sq_mul_two_c2_le_one`. -/
theorem mem_atRegionLiteral_zero_field_of_sq_mul_two_c2_le_one {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) {β : ℝ} (hβ : β ^ 2 * (2 * c 2) ≤ 1) :
    (β, 0) ∈ atRegionLiteral c := by
  rw [mem_atRegionLiteral_iff]
  calc atInfLiteral c β 0 ≤ atCoeffLiteral c 0 β 0 :=
        atInfLiteral_le_of_mem (zero_mem_atFixedPointsLiteral_zero c β)
    _ = β ^ 2 * (2 * c 2) := atCoeffLiteral_zero_zero hc β
    _ ≤ 1 := hβ

private lemma one_sub_pow_sub_mul_ge_three_eighths {p : ℕ} (hp : 3 ≤ p) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    (3 / 8 : ℝ) ≤ 1 - q ^ p - (p : ℝ) * (1 - q) * q ^ (p - 1) := by
  have hqpow : q ^ (p - 1) ≤ (1 / 2 : ℝ) ^ 2 :=
    (pow_le_pow_left₀ hq0 hq1 (p - 1)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ p - 1))
  have hgeom : 1 - q ^ p = (1 - q) * ∑ j ∈ Finset.range p, q ^ j := by
    simpa [mul_comm] using (geom_sum_mul_neg q p).symm
  have hdiff :
      1 - q ^ p - (p : ℝ) * (1 - q) * q ^ (p - 1) =
        (1 - q) * ∑ j ∈ Finset.range p, (q ^ j - q ^ (p - 1)) := by
    rw [hgeom, Finset.mul_sum]
    have hp1 : (p : ℝ) * (1 - q) * q ^ (p - 1) =
        ∑ _j ∈ Finset.range p, (1 - q) * q ^ (p - 1) := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hp1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  have hp0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun j : ℕ ↦ q ^ j - q ^ (p - 1))
    (fun j hj ↦ sub_nonneg.mpr (pow_le_pow_of_le_one hq0 (by linarith)
      (Nat.le_pred_of_lt (Finset.mem_range.mp hj)))) hp0
  simp only [pow_zero] at hle
  have h1q : (1 / 2 : ℝ) ≤ 1 - q := by linarith
  have hterm : (3 / 4 : ℝ) ≤ 1 - q ^ (p - 1) := by linarith
  have hprod : (1 - q) * (1 - q ^ (p - 1)) ≤
      (1 - q) * ∑ j ∈ Finset.range p, (q ^ j - q ^ (p - 1)) :=
    mul_le_mul_of_nonneg_left hle (by linarith)
  nlinarith

private lemma rsFreeEnergy_mixedCounterexample_lower_le_half {p : ℕ} (hp : 3 ≤ p)
    {C : ℝ} (hC : 0 ≤ C) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (β : ℝ) :
    (3 / 16 : ℝ) * β ^ 2 * C ^ p / (p : ℝ) ≤
      rsFreeEnergy (mixedCounterexampleCoeffs p C) q β 0 := by
  have h1cosh : ∀ x : ℝ, 1 ≤ Real.cosh x := fun x ↦ by
    nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x, sq_nonneg (Real.sinh x)]
  have hint_nn :
      0 ≤ ∫ z, Real.log (Real.cosh (0 + β * Real.sqrt
        (xi0Deriv (mixedCounterexampleCoeffs p C) q) * z)) ∂gaussianReal 0 1 :=
    integral_nonneg fun z ↦ Real.log_nonneg (h1cosh _)
  rw [rsFreeEnergy_def]
  have hxi1 : xi0 (mixedCounterexampleCoeffs p C) 1 = 1 / 2 + C ^ p / (p : ℝ) := by
    rw [xi0_mixedCounterexample hp hC 1]; ring
  have hxiq : xi0 (mixedCounterexampleCoeffs p C) q = q ^ 2 / 2 + (C * q) ^ p / (p : ℝ) :=
    xi0_mixedCounterexample hp hC q
  have hxi'q :
      xi0Deriv (mixedCounterexampleCoeffs p C) q = q + C ^ p * q ^ (p - 1) :=
    xi0Deriv_mixedCounterexample hp hC q
  have hpoly :
      xi0 (mixedCounterexampleCoeffs p C) 1 - xi0 (mixedCounterexampleCoeffs p C) q -
        (1 - q) * xi0Deriv (mixedCounterexampleCoeffs p C) q =
      (1 / 2) * (1 - q) ^ 2 +
        (C ^ p / (p : ℝ)) * (1 - q ^ p - (p : ℝ) * (1 - q) * q ^ (p - 1)) := by
    rw [hxi1, hxiq, hxi'q, mul_pow]
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    field_simp [hp0]; ring
  have hbr := one_sub_pow_sub_mul_ge_three_eighths hp hq0 hq1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hCp_nn : 0 ≤ C ^ p / (p : ℝ) := div_nonneg (pow_nonneg hC p) hp_pos.le
  have hsq_nn : 0 ≤ (1 / 2 : ℝ) * (1 - q) ^ 2 := by positivity
  have hcomb :
      (3 / 8 : ℝ) * (C ^ p / (p : ℝ)) ≤
        xi0 (mixedCounterexampleCoeffs p C) 1 - xi0 (mixedCounterexampleCoeffs p C) q -
          (1 - q) * xi0Deriv (mixedCounterexampleCoeffs p C) q := by
    rw [hpoly]; nlinarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (1 / 2) * β ^ 2)
  linarith [show (1 / 2 : ℝ) * β ^ 2 * ((3 / 8 : ℝ) * (C ^ p / (p : ℝ))) =
    (3 / 16 : ℝ) * β ^ 2 * C ^ p / (p : ℝ) by ring]

private lemma sech_sq_le_inv_sq {x : ℝ} (hx : x ≠ 0) :
    (Real.cosh x)⁻¹ ^ 2 ≤ x⁻¹ ^ 2 := by
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hsinh_ge : |x| ≤ Real.sinh |x| := by
    have hmono : MonotoneOn (fun y : ℝ ↦ Real.sinh y - y) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_sinh.sub continuous_id).continuousOn
        (fun y _ ↦
          ((Real.hasDerivAt_sinh y).sub
            (hasDerivAt_id y)).differentiableAt.differentiableWithinAt)
        fun y _ ↦ by
          have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh t - t) (Real.cosh y - 1) y :=
            (Real.hasDerivAt_sinh y).fun_sub (hasDerivAt_id y)
          rw [hd.deriv]
          have h1 : 1 ≤ Real.cosh y := by
            nlinarith [Real.cosh_sq_sub_sinh_sq y, Real.cosh_pos y, sq_nonneg (Real.sinh y)]
          linarith
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)
    simp only [Real.sinh_zero, sub_zero] at h0; linarith
  have hcosh_ge : |x| ≤ Real.cosh x := by
    calc |x| ≤ Real.sinh |x| := hsinh_ge
      _ ≤ Real.cosh |x| := by
          rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-|x|)]
      _ = Real.cosh x := Real.cosh_abs x
  have hinv : (Real.cosh x)⁻¹ ≤ |x|⁻¹ := inv_anti₀ hxpos hcosh_ge
  have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos x).le) hinv 2
  simpa [sq_abs] using hsq

private lemma one_sub_integral_tanh_sq_le {s : ℝ} (hs : 0 < s) (δ : ℝ) (hδ : 0 < δ) :
    1 - (∫ z, Real.tanh (s * z) ^ 2 ∂gaussianReal 0 1) ≤
      δ + 1 / (s ^ 2 * δ ^ 2) := by
  have hcont_tanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  have h1cosh : ∀ x : ℝ, 1 ≤ Real.cosh x := fun x ↦ by
    nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x, sq_nonneg (Real.sinh x)]
  have hint_tanh : Integrable (fun z ↦ Real.tanh (s * z) ^ 2) (gaussianReal 0 1) :=
    Integrable.of_bound ((hcont_tanh.comp (continuous_const.mul continuous_id)).pow 2
      |>.aestronglyMeasurable) 1 (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (tanh_sq_lt_one _).le)
  have hsub_eq :
      1 - (∫ z, Real.tanh (s * z) ^ 2 ∂gaussianReal 0 1) =
        ∫ z, (Real.cosh (s * z))⁻¹ ^ 2 ∂gaussianReal 0 1 := by
    have h1int : (1 : ℝ) = ∫ _z : ℝ, (1 : ℝ) ∂gaussianReal 0 1 := by simp
    rw [h1int, ← integral_sub (integrable_const (1 : ℝ)) hint_tanh]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hc : Real.cosh (s * z) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hc]; linarith [Real.cosh_sq_sub_sinh_sq (s * z)]
  rw [hsub_eq]
  have hint_sech : Integrable (fun z ↦ (Real.cosh (s * z))⁻¹ ^ 2) (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono'
      (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
        (fun z ↦ (Real.cosh_pos _).ne')).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos _).le) (inv_le_one_of_one_le₀ (h1cosh _))
  let B : Set ℝ := {z : ℝ | |z| ≤ δ}
  have hBm : MeasurableSet B := isClosed_le continuous_abs continuous_const |>.measurableSet
  have hpt : ∀ z : ℝ,
      (Real.cosh (s * z))⁻¹ ^ 2 ≤ B.indicator (fun _ ↦ (1 : ℝ)) z + 1 / (s ^ 2 * δ ^ 2) := by
    intro z
    by_cases hz : z ∈ B
    · simp only [B, Set.mem_ofPred_eq] at hz
      simp only [Set.indicator_of_mem (show z ∈ B from hz)]
      have h1 : (Real.cosh (s * z))⁻¹ ^ 2 ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos _).le) (inv_le_one_of_one_le₀ (h1cosh _))
      linarith [show (0 : ℝ) ≤ 1 / (s ^ 2 * δ ^ 2) by positivity]
    · simp only [B, Set.mem_ofPred_eq, not_le] at hz
      simp only [Set.indicator_of_notMem (show z ∉ B from not_le.mpr hz), zero_add]
      have hsz : s * z ≠ 0 := mul_ne_zero hs.ne' (abs_pos.mp (lt_trans hδ hz))
      have hsech := sech_sq_le_inv_sq hsz
      have hlow : s ^ 2 * δ ^ 2 ≤ (s * z) ^ 2 := by
        have h1 : δ ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ hδ.le hz.le 2
        calc s ^ 2 * δ ^ 2 ≤ s ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
          _ = (s * z) ^ 2 := by ring
      have hinv_le : (s * z)⁻¹ ^ 2 ≤ 1 / (s ^ 2 * δ ^ 2) := by
        rw [one_div]
        calc (s * z)⁻¹ ^ 2 = ((s * z) ^ 2)⁻¹ := inv_pow (s * z) 2
          _ ≤ (s ^ 2 * δ ^ 2)⁻¹ := inv_anti₀ (by positivity) hlow
      exact hsech.trans hinv_le
  have hint_ind : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator hBm
  have hmono := integral_mono hint_sech (hint_ind.add (integrable_const _)) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add hint_ind (integrable_const _), integral_indicator hBm,
    setIntegral_const, smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul] at hmono
  have hprob : (gaussianReal 0 1).real B ≤ δ := by
    have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ 1 / 2 := fun x ↦ by
      rw [gaussianPDFReal]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsqrt : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi * 1) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      have hexp : Real.exp (-(x - 0) ^ 2 / (2 * 1)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
      calc (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * 1))
          ≤ (2 : ℝ)⁻¹ * 1 := mul_le_mul (inv_anti₀ (by norm_num) hsqrt) hexp
            (Real.exp_pos _).le (by norm_num)
        _ = 1 / 2 := by norm_num
    have hB_eq : B = Set.Icc (-δ) δ := by ext z; simp [B, abs_le]
    have hmeas_eq : (gaussianReal 0 1).real B = ∫ x in B, gaussianPDFReal 0 1 x := by
      have h1 := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero
        (f := B.indicator (fun _ ↦ (1 : ℝ)))
      rw [integral_indicator hBm, setIntegral_const, smul_eq_mul, mul_one] at h1
      rw [h1, ← integral_indicator hBm]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ B <;> simp [hx, smul_eq_mul]
    rw [hmeas_eq, hB_eq]
    have hle_vol : ∫ x in Set.Icc (-δ) δ, gaussianPDFReal 0 1 x ≤
        ∫ _x in Set.Icc (-δ) δ, (1 / 2 : ℝ) :=
      setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (integrableOn_const (C := (1 / 2 : ℝ)) (hC := by simp)
          (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ ↦ hpdf_le x
    rw [setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul,
      ENNReal.toReal_ofReal (by linarith)] at hle_vol
    linarith [show (δ - -δ) * (1 / 2 : ℝ) = δ by ring]
  linarith

private lemma rsFreeEnergy_mixedCounterexample_final_compare {p : ℕ} (hp : 3 ≤ p)
    {β C s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hC4 : 4 ≤ C)
    (hs2_strong : (99 / 100 : ℝ) * β ^ 2 * C ^ p ≤ s ^ 2)
    (hlog_small : Real.log 2 ≤ (1 / 100 : ℝ) * s) :
    Real.sqrt (2 * (β ^ 2 * xi0 (mixedCounterexampleCoeffs p C) 1) * Real.log 2) <
      s * Real.sqrt (2 / Real.pi) - Real.log 2 := by
  have hCpos : 0 < C := by linarith
  have hCp_pos : 0 < C ^ p := pow_pos hCpos p
  have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hsqrt_pi : (79 / 100 : ℝ) ≤ Real.sqrt (2 / Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  have h78s : (78 / 100 : ℝ) * s ≤ s * Real.sqrt (2 / Real.pi) - Real.log 2 := by nlinarith
  have hxi1 : xi0 (mixedCounterexampleCoeffs p C) 1 = 1 / 2 + C ^ p / (p : ℝ) := by
    rw [xi0_mixedCounterexample hp hCpos.le 1]; ring
  have hCp_ge : 64 ≤ C ^ p := by
    have : (64 : ℝ) ≤ 4 ^ p :=
      (by norm_num : (64 : ℝ) ≤ 4 ^ 3).trans (pow_le_pow_right₀ (by norm_num) hp)
    exact this.trans (pow_le_pow_left₀ (by norm_num) hC4 p)
  have hxi_le : 1 / 2 + C ^ p / (p : ℝ) ≤ (45 / 128 : ℝ) * C ^ p := by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hdiv : C ^ p / (p : ℝ) ≤ C ^ p / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hp3
    linarith
  have h1 : 2 * (β ^ 2 * xi0 (mixedCounterexampleCoeffs p C) 1) * Real.log 2 <
      (1 / 2 : ℝ) * β ^ 2 * C ^ p := by
    rw [hxi1]
    have hinner : 2 * (1 / 2 + C ^ p / (p : ℝ)) * Real.log 2 < (1 / 2 : ℝ) * C ^ p := by
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hxi_le (by norm_num : (0 : ℝ) ≤ 2))
        hlog2_lt.le (Real.log_nonneg one_le_two) (by positivity)
      linarith
    calc 2 * (β ^ 2 * (1 / 2 + C ^ p / (p : ℝ))) * Real.log 2
        = β ^ 2 * (2 * (1 / 2 + C ^ p / (p : ℝ)) * Real.log 2) := by ring
      _ < β ^ 2 * ((1 / 2 : ℝ) * C ^ p) :=
          mul_lt_mul_of_pos_left hinner (sq_pos_of_pos hβ)
      _ = (1 / 2 : ℝ) * β ^ 2 * C ^ p := by ring
  have h2 : (1 / 2 : ℝ) * β ^ 2 * C ^ p ≤ ((78 / 100 : ℝ) * s) ^ 2 := by
    have : ((78 / 100 : ℝ) * s) ^ 2 = (78 / 100 : ℝ) ^ 2 * s ^ 2 := by ring
    rw [this]
    have hnum : (1 / 2 : ℝ) ≤ (78 / 100 : ℝ) ^ 2 * (99 / 100 : ℝ) := by norm_num
    calc (1 / 2 : ℝ) * β ^ 2 * C ^ p
        = (1 / 2 : ℝ) * (β ^ 2 * C ^ p) := by ring
      _ ≤ ((78 / 100 : ℝ) ^ 2 * (99 / 100 : ℝ)) * (β ^ 2 * C ^ p) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (78 / 100 : ℝ) ^ 2 * ((99 / 100 : ℝ) * β ^ 2 * C ^ p) := by ring
      _ ≤ (78 / 100 : ℝ) ^ 2 * s ^ 2 :=
          mul_le_mul_of_nonneg_left hs2_strong (by positivity)
  exact lt_of_lt_of_le ((Real.sqrt_lt' (by positivity)).mpr (h1.trans_le h2)) h78s

private lemma rsFreeEnergy_mixedCounterexample_lower_ge_half {p : ℕ} (hp : 3 ≤ p)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C → ∀ q : ℝ, q ∈ Set.Icc (1 / 2 : ℝ) 1 →
      q ∈ atFixedPoints (mixedCounterexampleCoeffs p C) β 0 →
      Real.sqrt (2 * (β ^ 2 * xi0 (mixedCounterexampleCoeffs p C) 1) * Real.log 2) <
        rsFreeEnergy (mixedCounterexampleCoeffs p C) q β 0 := by
  let δ : ℝ := 1 / (200 * (p : ℝ))
  have hδ : 0 < δ := by positivity
  let C₁ : ℝ := max 4 (max ((2 : ℝ) ^ p / (β ^ 2 * δ ^ 3))
    ((100 * Real.log 2 / β + 1) ^ 2))
  refine ⟨C₁, by positivity, fun C hC q hq hqfp ↦ ?_⟩
  have hC4 : (4 : ℝ) ≤ C := (le_max_left _ _).trans hC
  have hCδ : (2 : ℝ) ^ p / (β ^ 2 * δ ^ 3) ≤ C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hC
  have hClog : (100 * Real.log 2 / β + 1) ^ 2 ≤ C :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hC
  have hCpos : 0 < C := by linarith
  have hc := isFiniteNonnegPSpinCoeffs_mixedCounterexample hp hCpos.le
  have hxi'q :
      xi0Deriv (mixedCounterexampleCoeffs p C) q = q + C ^ p * q ^ (p - 1) :=
    xi0Deriv_mixedCounterexample hp hCpos.le q
  have hxi'q_ge : C ^ p * (1 / 2 : ℝ) ^ (p - 1) ≤ xi0Deriv (mixedCounterexampleCoeffs p C) q := by
    rw [hxi'q]
    have h1 : (1 / 2 : ℝ) ^ (p - 1) ≤ q ^ (p - 1) :=
      pow_le_pow_left₀ (by norm_num) hq.1 (p - 1)
    have hprod : C ^ p * (1 / 2 : ℝ) ^ (p - 1) ≤ C ^ p * q ^ (p - 1) :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg hCpos.le p)
    linarith [hq.1]
  set s : ℝ := β * Real.sqrt (xi0Deriv (mixedCounterexampleCoeffs p C) q)
  have hs_sq : s ^ 2 = β ^ 2 * xi0Deriv (mixedCounterexampleCoeffs p C) q := by
    dsimp only [s]; rw [mul_pow, Real.sq_sqrt (xi0Deriv_nonneg (by linarith [hq.1]))]
  have hs_pos : 0 < s := by
    have : 0 < xi0Deriv (mixedCounterexampleCoeffs p C) q :=
      lt_of_lt_of_le (by positivity) hxi'q_ge
    dsimp only [s]; positivity
  rw [mem_atFixedPoints_iff] at hqfp
  simp only [add_zero] at hqfp
  have hq_eq : q = ∫ z, Real.tanh (s * z) ^ 2 ∂gaussianReal 0 1 := by
    have h1 := hqfp.2.symm
    have hder_eq : Real.sqrt (xiDeriv (mixedCounterexampleCoeffs p C) β q) = s := by
      rw [xiDeriv_eq_sq_mul_xi0Deriv, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]
    rwa [hder_eq] at h1
  have h1mq := one_sub_integral_tanh_sq_le hs_pos δ hδ
  rw [← hq_eq] at h1mq
  have hinv_le : 1 / (s ^ 2 * δ ^ 2) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have hCp1 : C ≤ C ^ p := by simpa using pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ p)
    have hs2_ge : β ^ 2 * C ^ p * (1 / 2 : ℝ) ^ (p - 1) ≤ s ^ 2 := by
      rw [hs_sq]; nlinarith [sq_pos_of_pos hβ]
    have hpow2 : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le p 1)
    have hmulδ : (2 : ℝ) ^ p ≤ C * (β ^ 2 * δ ^ 3) :=
      (div_le_iff₀ (by positivity)).mp hCδ
    have hstep1 : (2 : ℝ) ^ (p - 1) ≤ C ^ p * β ^ 2 * δ ^ 3 := by
      have : C * (β ^ 2 * δ ^ 3) ≤ C ^ p * (β ^ 2 * δ ^ 3) :=
        mul_le_mul_of_nonneg_right hCp1 (by positivity)
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left hstep1
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (p - 1))
    rw [← mul_pow] at hstep2
    norm_num at hstep2
    calc δ * (s ^ 2 * δ ^ 2) = s ^ 2 * δ ^ 3 := by ring
      _ ≥ (β ^ 2 * C ^ p * (1 / 2 : ℝ) ^ (p - 1)) * δ ^ 3 :=
        mul_le_mul_of_nonneg_right hs2_ge (by positivity)
      _ = (1 / 2 : ℝ) ^ (p - 1) * (C ^ p * β ^ 2 * δ ^ 3) := by ring
      _ ≥ 1 := hstep2
  have hq_close : 1 - 2 * δ ≤ q := by linarith
  have hq_pow_ge : (99 / 100 : ℝ) ≤ q ^ (p - 1) := by
    have hδ_le : 2 * δ ≤ 1 := by
      dsimp only [δ]
      have hp_ge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have hber : 1 - ((p - 1 : ℕ) : ℝ) * (2 * δ) ≤ (1 - 2 * δ) ^ (p - 1) := by
      have h1 := one_add_mul_le_pow (a := -(2 * δ)) (by linarith) (p - 1)
      have h2 : (1 + -(2 * δ)) ^ (p - 1) = (1 - 2 * δ) ^ (p - 1) := by ring_nf
      linarith
    have hsub_le : ((p - 1 : ℕ) : ℝ) * (2 * δ) ≤ 1 / 100 := by
      dsimp only [δ]
      have hp_cast : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      calc ((p - 1 : ℕ) : ℝ) * (2 * (1 / (200 * (p : ℝ))))
          ≤ (p : ℝ) * (2 * (1 / (200 * (p : ℝ)))) :=
            mul_le_mul_of_nonneg_right hp_cast (by positivity)
        _ = 1 / 100 := by field_simp [hp_pos.ne']; norm_num
    exact (by linarith : (99 / 100 : ℝ) ≤ 1 - ((p - 1 : ℕ) : ℝ) * (2 * δ)).trans
      (hber.trans (pow_le_pow_left₀ (by linarith) hq_close (p - 1)))
  have hs2_strong : (99 / 100 : ℝ) * β ^ 2 * C ^ p ≤ s ^ 2 := by
    rw [hs_sq, hxi'q]
    have h1 : (99 / 100 : ℝ) * C ^ p ≤ C ^ p * q ^ (p - 1) := by
      nlinarith [pow_pos hCpos p]
    have h2 : (99 / 100 : ℝ) * β ^ 2 * C ^ p ≤ β ^ 2 * (C ^ p * q ^ (p - 1)) := by
      calc (99 / 100 : ℝ) * β ^ 2 * C ^ p = β ^ 2 * ((99 / 100 : ℝ) * C ^ p) := by ring
        _ ≤ β ^ 2 * (C ^ p * q ^ (p - 1)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg β)
    nlinarith [sq_nonneg β, hq.1]
  have hrs_ge : s * Real.sqrt (2 / Real.pi) - Real.log 2 ≤
      rsFreeEnergy (mixedCounterexampleCoeffs p C) q β 0 :=
    rsFreeEnergy_zero_ge_abs_expectation hc ⟨by linarith [hq.1], hq.2⟩ hβ.le
  have hlog_small : Real.log 2 ≤ (1 / 100 : ℝ) * s := by
    have hC_ge : 100 * Real.log 2 / β + 1 ≤ Real.sqrt C := by
      have := Real.sqrt_le_sqrt hClog
      rwa [Real.sqrt_sq (by positivity)] at this
    have hsqrt_le : Real.sqrt C ≤ s / β := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hβ)]
      have h1 : C ≤ (99 / 100 : ℝ) * C ^ p := by
        have : 4 ≤ C ^ (p - 1) :=
          (by norm_num : (4 : ℝ) ≤ 4 ^ 1).trans
            ((pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ p - 1)).trans
              (pow_le_pow_left₀ (by norm_num) hC4 (p - 1)))
        have hpow : C ^ p = C * C ^ (p - 1) := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
        nlinarith
      have h2 : C * β ^ 2 ≤ (99 / 100 : ℝ) * β ^ 2 * C ^ p := by
        nlinarith [sq_pos_of_pos hβ]
      linarith
    have hmul := mul_le_mul_of_nonneg_left (hC_ge.trans hsqrt_le) hβ.le
    rw [mul_div_cancel₀ _ hβ.ne', mul_add, mul_div_cancel₀ _ hβ.ne'] at hmul
    linarith
  exact (rsFreeEnergy_mixedCounterexample_final_compare hp hβ hs_pos hC4 hs2_strong
    hlog_small).trans_le hrs_ge

/-- **RS breakdown at zero field for mixed perturbations**: for every $p \ge 3$ and $\beta > 0$,
there exists $C_0 > 0$ such that for all $C \ge C_0$, $(\beta, 0) \notin \mathrm{RS}$ for
$\xi_0(r) = \frac{1}{2} r^2 + \frac{1}{p}(Cr)^p$. -/
theorem not_mem_rsRegion_mixedCounterexample {p : ℕ} (hp : 3 ≤ p) {β : ℝ} (hβ : 0 < β) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      (β, 0) ∉ rsRegion (mixedCounterexampleCoeffs p C) := by
  obtain ⟨C₁, hC₁, hge_half⟩ := rsFreeEnergy_mixedCounterexample_lower_ge_half hp hβ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₂ : ℝ := max 1 ((2 * Real.log 2 / β ^ 2 + 1) * (p : ℝ))
  let C₃ : ℝ := max 1 ((128 * Real.log 2 / β ^ 2 + 1) * (p : ℝ))
  refine ⟨max C₁ (max C₂ C₃), by positivity, fun C hC hrs ↦ ?_⟩
  have hC_ge1 : C₁ ≤ C := (le_max_left _ _).trans hC
  have hC_ge2 : C₂ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans hC
  have hC_ge3 : C₃ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans hC
  have hCpos : 0 < C := lt_of_lt_of_le hC₁ hC_ge1
  have hc := isFiniteNonnegPSpinCoeffs_mixedCounterexample hp hCpos.le
  have hxi1 : xi0 (mixedCounterexampleCoeffs p C) 1 = 1 / 2 + C ^ p / (p : ℝ) := by
    rw [xi0_mixedCounterexample hp hCpos.le 1]; ring
  have hxi1_pos : 0 < xi0 (mixedCounterexampleCoeffs p C) 1 := by rw [hxi1]; positivity
  have hC1 : (1 : ℝ) ≤ C := (le_max_left _ _).trans hC_ge2
  have hlow : 2 * Real.log 2 < β ^ 2 * xi0 (mixedCounterexampleCoeffs p C) 1 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hCp : C ≤ C ^ p := by simpa using pow_le_pow_right₀ hC1 (by omega : 1 ≤ p)
    have hdiv : 2 * Real.log 2 / β ^ 2 + 1 ≤ C ^ p / (p : ℝ) :=
      (le_div_iff₀ hp_pos).mpr (((le_max_right _ _).trans hC_ge2).trans hCp)
    rw [hxi1]
    have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
    have hmul :=
      mul_lt_mul_of_pos_left (by linarith : 2 * Real.log 2 / β ^ 2 < 1 / 2 + C ^ p / (p : ℝ)) hβ2
    rwa [mul_div_cancel₀ _ hβ2.ne'] at hmul
  have hinf_le := paperParisiInf_zero_le_sqrt hc hlow
  rw [mem_rsRegion_iff] at hrs
  obtain ⟨q, hq, hqmin, _⟩ := hrs
  have hq_val : rsFreeEnergy (mixedCounterexampleCoeffs p C) q β 0 =
      paperParisiInf (mixedCounterexampleCoeffs p C) β 0 := by
    rw [← paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hq β 0]
    exact hqmin
  by_cases hq_half : q ≤ 1 / 2
  · have hlow_half := rsFreeEnergy_mixedCounterexample_lower_le_half hp hCpos.le hq.1 hq_half β
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hCp : C ≤ C ^ p := by simpa using pow_le_pow_right₀ hC1 (by omega : 1 ≤ p)
    have hdiv3 : 128 * Real.log 2 / β ^ 2 + 1 ≤ C ^ p / (p : ℝ) :=
      (le_div_iff₀ hp_pos).mpr (((le_max_right _ _).trans hC_ge3).trans hCp)
    have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
    have hmul3 := mul_lt_mul_of_pos_left
      (by linarith : 128 * Real.log 2 / β ^ 2 < C ^ p / (p : ℝ)) hβ2
    rw [mul_div_cancel₀ _ hβ2.ne'] at hmul3
    have hxi_le_2 : xi0 (mixedCounterexampleCoeffs p C) 1 ≤ 2 * (C ^ p / (p : ℝ)) := by
      rw [hxi1]; linarith [show (1 / 2 : ℝ) ≤ 128 * Real.log 2 / β ^ 2 + 1 by
        have : 0 ≤ 128 * Real.log 2 / β ^ 2 := by positivity
        linarith]
    have hsq_lt :
        2 * (β ^ 2 * xi0 (mixedCounterexampleCoeffs p C) 1) * Real.log 2 <
          ((3 / 16 : ℝ) * β ^ 2 * C ^ p / (p : ℝ)) ^ 2 := by
      have h1 : 2 * (β ^ 2 * xi0 (mixedCounterexampleCoeffs p C) 1) * Real.log 2 ≤
          4 * Real.log 2 * (β ^ 2 * C ^ p / (p : ℝ)) := by
        have hmul_le :
            2 * (β ^ 2 * xi0 (mixedCounterexampleCoeffs p C) 1) * Real.log 2 ≤
              2 * (β ^ 2 * (2 * (C ^ p / (p : ℝ)))) * Real.log 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hxi_le_2 (sq_nonneg β)) (by norm_num))
            hlog2_pos.le
        linarith [show 2 * (β ^ 2 * (2 * (C ^ p / (p : ℝ)))) * Real.log 2 =
          4 * Real.log 2 * (β ^ 2 * C ^ p / (p : ℝ)) by ring]
      have h2 : 4 * Real.log 2 < (3 / 16 : ℝ) ^ 2 * (β ^ 2 * C ^ p / (p : ℝ)) := by
        have : 128 * Real.log 2 < β ^ 2 * C ^ p / (p : ℝ) := by
          linarith [show β ^ 2 * (C ^ p / (p : ℝ)) = β ^ 2 * C ^ p / (p : ℝ) by ring]
        linarith
      have hpos_term : 0 < β ^ 2 * C ^ p / (p : ℝ) := by positivity
      calc 2 * (β ^ 2 * xi0 (mixedCounterexampleCoeffs p C) 1) * Real.log 2
          ≤ 4 * Real.log 2 * (β ^ 2 * C ^ p / (p : ℝ)) := h1
        _ < ((3 / 16 : ℝ) ^ 2 * (β ^ 2 * C ^ p / (p : ℝ))) * (β ^ 2 * C ^ p / (p : ℝ)) :=
          mul_lt_mul_of_pos_right h2 hpos_term
        _ = ((3 / 16 : ℝ) * β ^ 2 * C ^ p / (p : ℝ)) ^ 2 := by ring
    have hsqrt_lt :
        Real.sqrt (2 * (β ^ 2 * xi0 (mixedCounterexampleCoeffs p C) 1) * Real.log 2) <
          (3 / 16 : ℝ) * β ^ 2 * C ^ p / (p : ℝ) :=
      (Real.sqrt_lt' (by positivity)).mpr hsq_lt
    linarith
  · push Not at hq_half
    have hq_min_on : IsMinOn (fun r ↦ rsFreeEnergy (mixedCounterexampleCoeffs p C) r β 0)
        (Set.Icc 0 1) q := by
      intro r hr
      change rsFreeEnergy (mixedCounterexampleCoeffs p C) q β 0 ≤
        rsFreeEnergy (mixedCounterexampleCoeffs p C) r β 0
      rw [← paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hr β 0,
        ← paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hq β 0, hqmin]
      exact paperParisiInf_le_paperParisiFunctional hc β 0 (parisiDirac r hr)
    have hq_fp := isMinOn_rsFreeEnergy_mem_atFixedPoints hc hxi1_pos hβ.ne' 0 hq hq_min_on
    have hgt := hge_half C hC_ge1 q ⟨hq_half.le, hq.2⟩ hq_fp
    linarith

/-- **Theorem 1**: for every $p \ge 3$ and $\beta \in (0, 1)$, there
exists $C > 0$ such that the mixed $p$-spin model $\xi_0(r) = \frac{1}{2} r^2 + \frac{1}{p}(Cr)^p$
satisfies $\xi_0''(0) > 0$, $(\beta, 0) \in \mathrm{AT}$
(and $(\beta, 0) \in \mathrm{AT}_{\mathrm{lit}}$),
and $(\beta, 0) \notin \mathrm{RS}$; hence $\mathrm{AT} \not\subset \mathrm{RS}$. -/
theorem exists_mixedPSpin_atRegion_not_subset_rsRegion {p : ℕ} (hp : 3 ≤ p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (c : ℕ → ℝ),
      IsFiniteNonnegPSpinCoeffs c ∧
      0 < xi0SecondDeriv c 0 ∧
      (β, 0) ∈ atRegion c ∧
      (β, 0) ∈ atRegionLiteral c ∧
      (β, 0) ∉ rsRegion c ∧
      ¬ (atRegion c ⊆ rsRegion c) ∧
      ¬ (atRegionLiteral c ⊆ rsRegion c) := by
  obtain ⟨C₀, hC₀, hnot_rs⟩ := not_mem_rsRegion_mixedCounterexample hp hβ0
  let c := mixedCounterexampleCoeffs p C₀
  have hc := isFiniteNonnegPSpinCoeffs_mixedCounterexample hp hC₀.le
  have hc2 : c 2 = 1 / 2 := mixedCounterexampleCoeffs_two hp C₀
  have hβsq : β ^ 2 * (2 * c 2) ≤ 1 := by
    rw [hc2]
    nlinarith [sq_nonneg β]
  have hat := mem_atRegion_zero_field_of_sq_mul_two_c2_le_one hc hβsq
  have hat_lit := mem_atRegionLiteral_zero_field_of_sq_mul_two_c2_le_one hc hβsq
  have hnrs := hnot_rs C₀ le_rfl
  refine ⟨c, hc, ?_, hat, hat_lit, hnrs, fun hsub ↦ hnrs (hsub hat),
    fun hsub ↦ hnrs (hsub hat_lit)⟩
  rw [xi0SecondDeriv_mixedCounterexample_zero hp hC₀.le]
  exact zero_lt_one

/-- Unconditional failure of the generalized de Almeida–Thouless inclusion: there exist
finite-support nonnegative mixed $p$-spin coefficients `c` with $\xi_0''(0) > 0$ such that neither
$\mathrm{AT}$ nor $\mathrm{AT}_{\mathrm{lit}}$ is contained in $\mathrm{RS}$. -/
theorem theorem_main :
    ∃ (c : ℕ → ℝ),
      IsFiniteNonnegPSpinCoeffs c ∧
      0 < xi0SecondDeriv c 0 ∧
      ¬ (atRegion c ⊆ rsRegion c) ∧
      ¬ (atRegionLiteral c ⊆ rsRegion c) := by
  obtain ⟨c, hc, hxi2, _, _, _, hsub, hsubLit⟩ :=
    exists_mixedPSpin_atRegion_not_subset_rsRegion (by decide : 3 ≤ 3)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨c, hc, hxi2, hsub, hsubLit⟩

/-- Conjecture 1.6 of Jagannath–Tobasco (`The_generalized_AT-line.tex`, lines 244–245, 323):
for every mixed $p$-spin model $\xi_0$ with $\xi_0''(0) > 0$, $\mathrm{AT} = \mathrm{RS}$. -/
def JagannathTobascoConjecture : Prop :=
  ∀ c : ℕ → ℝ, IsFiniteNonnegPSpinCoeffs c → 0 < xi0SecondDeriv c 0 → atRegion c = rsRegion c

lemma jagannathTobascoConjecture_def :
    JagannathTobascoConjecture = (∀ c : ℕ → ℝ, IsFiniteNonnegPSpinCoeffs c →
      0 < xi0SecondDeriv c 0 → atRegion c = rsRegion c) := rfl

/-- Refutation of Jagannath–Tobasco Conjecture 1.6 (`The_generalized_AT-line.tex`, lines 244–256,
323): $\mathrm{AT} = \mathrm{RS}$ fails even among mixed $p$-spin models with $\xi_0''(0) > 0$. -/
theorem not_jagannathTobascoConjecture : ¬ JagannathTobascoConjecture := by
  intro hconj
  obtain ⟨c, hc, hxi2, hnsub, _⟩ := theorem_main
  rw [hconj c hc hxi2] at hnsub; exact hnsub Set.Subset.rfl

end TheoremOne

/-! ### Section 2: Critical Temperature and Failure Around the Unique RS Minimizer -/

section RemarkTwo

/-- Set of inverse temperatures $\beta \ge 0$ at which the zero-field Parisi infimum equals the
annealed replica-symmetric value $\frac{1}{2}\beta^2\xi_0(1)$ (`The_generalized_AT-line.tex`
line 544). -/
def zeroFieldRSFreeEnergySet (c : ℕ → ℝ) : Set ℝ :=
  {β : ℝ | 0 ≤ β ∧ paperParisiInf c β 0 = (1 / 2) * β ^ 2 * xi0 c 1}

lemma zeroFieldRSFreeEnergySet_def (c : ℕ → ℝ) : zeroFieldRSFreeEnergySet c =
    {β : ℝ | 0 ≤ β ∧ paperParisiInf c β 0 = (1 / 2) * β ^ 2 * xi0 c 1} := rfl

@[simp, grind =] lemma mem_zeroFieldRSFreeEnergySet_iff (c : ℕ → ℝ) (β : ℝ) :
    β ∈ zeroFieldRSFreeEnergySet c ↔
      0 ≤ β ∧ paperParisiInf c β 0 = (1 / 2) * β ^ 2 * xi0 c 1 := Iff.rfl

/-- Zero-field critical inverse temperature
$\beta_c = \sup\{\beta \ge 0 : \lim_{N\to\infty} F_N(\beta, 0) = \frac{1}{2}\beta^2\xi_0(1)\}$
(`The_generalized_AT-line.tex` line 544). -/
noncomputable def criticalBeta (c : ℕ → ℝ) : ℝ :=
  sSup (zeroFieldRSFreeEnergySet c)

lemma criticalBeta_def (c : ℕ → ℝ) : criticalBeta c = sSup (zeroFieldRSFreeEnergySet c) := rfl

/-- Nonemptiness of `zeroFieldRSFreeEnergySet c`. -/
theorem nonempty_zeroFieldRSFreeEnergySet {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    (zeroFieldRSFreeEnergySet c).Nonempty :=
  ⟨0, le_rfl, by simpa using paperParisiInf_eq_rsZero_of_high_temp hc (β := 0) (by norm_num)⟩

/-- Upper boundedness of `zeroFieldRSFreeEnergySet c` whenever $\xi_0(1) > 0$. -/
theorem bddAbove_zeroFieldRSFreeEnergySet {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) : BddAbove (zeroFieldRSFreeEnergySet c) := by
  refine ⟨Real.sqrt (8 * Real.log 2 / xi0 c 1), fun β hβ ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_pos : 0 < β := lt_of_le_of_lt (Real.sqrt_nonneg _) hgt
  have hdiv_lt : 8 * Real.log 2 / xi0 c 1 < β ^ 2 := (Real.sqrt_lt' hβ_pos).mp hgt
  have h8 : 8 * Real.log 2 < β ^ 2 * xi0 c 1 := (div_lt_iff₀ hxi).mp hdiv_lt
  have hlow : 2 * Real.log 2 < β ^ 2 * xi0 c 1 := by linarith
  have hinf := paperParisiInf_zero_le_sqrt hc hlow
  have hX_pos : 0 < β ^ 2 * xi0 c 1 := by linarith
  have hdiff_pos : 0 < (1 / 4 : ℝ) * (β ^ 2 * xi0 c 1) * (β ^ 2 * xi0 c 1 - 8 * Real.log 2) :=
    mul_pos (by positivity) (sub_pos.mpr h8)
  have hsq :
      2 * (β ^ 2 * xi0 c 1) * Real.log 2 < ((1 / 2 : ℝ) * (β ^ 2 * xi0 c 1)) ^ 2 := by
    linarith [show ((1 / 2 : ℝ) * (β ^ 2 * xi0 c 1)) ^ 2 - 2 * (β ^ 2 * xi0 c 1) * Real.log 2 =
      (1 / 4 : ℝ) * (β ^ 2 * xi0 c 1) * (β ^ 2 * xi0 c 1 - 8 * Real.log 2) by ring]
  have hsqrt :
      Real.sqrt (2 * (β ^ 2 * xi0 c 1) * Real.log 2) < (1 / 2 : ℝ) * (β ^ 2 * xi0 c 1) :=
    (Real.sqrt_lt' (by positivity)).mpr hsq
  linarith [hβ.2]

/-- Strict positivity $0 < \beta_c$ whenever $\xi_0(1) > 0$. -/
theorem zero_lt_criticalBeta {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) : 0 < criticalBeta c := by
  let β₀ : ℝ := 1 / (2 * Real.sqrt (xi0 c 1))
  have hβ₀_pos : 0 < β₀ := by positivity
  have hβ₀_sq : β₀ ^ 2 * xi0 c 1 ≤ 1 / 4 := by
    dsimp only [β₀]; rw [div_pow, mul_pow, Real.sq_sqrt hxi.le]
    field_simp [hxi.ne']; norm_num
  have hmem : β₀ ∈ zeroFieldRSFreeEnergySet c :=
    ⟨hβ₀_pos.le, paperParisiInf_eq_rsZero_of_high_temp hc hβ₀_sq⟩
  exact lt_of_lt_of_le hβ₀_pos (le_csSup (bddAbove_zeroFieldRSFreeEnergySet hc hxi) hmem)

/-- Continuity of the annealed identity at $\beta_c$:
$\inf_\mu \mathcal{P}(\mu; \xi_0, \beta_c, 0) = \frac{1}{2}\beta_c^2\xi_0(1)$. -/
theorem paperParisiInf_criticalBeta_eq_rsZero {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    paperParisiInf c (criticalBeta c) 0 = (1 / 2) * (criticalBeta c) ^ 2 * xi0 c 1 := by
  rcases (xi0_nonneg (c := c) zero_le_one).eq_or_lt with hxi0 | hxi
  · exact paperParisiInf_eq_rsZero_of_high_temp hc (by rw [← hxi0, mul_zero]; norm_num)
  · exact paperParisiInf_eq_rsZero_of_isLUB hc (nonempty_zeroFieldRSFreeEnergySet hc)
      (fun _ hβ ↦ hβ.2)
      (Real.isLUB_sSup (nonempty_zeroFieldRSFreeEnergySet hc)
        (bddAbove_zeroFieldRSFreeEnergySet hc hxi))

/-- Membership of the critical inverse temperature in the replica-symmetric phase:
$(\beta_c, 0) \in \mathrm{RS}$ whenever $\xi_0(1) > 0$
(`The_generalized_AT-line.tex`, lines 549–550, 564). -/
theorem mem_rsRegion_criticalBeta {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) : (criticalBeta c, 0) ∈ rsRegion c :=
  (mem_rsRegion_zero_field_iff hc hxi (zero_lt_criticalBeta hc hxi).ne').mpr
    (paperParisiInf_criticalBeta_eq_rsZero hc)

/-- Equivalence of the two characterizations of the zero-field critical inverse temperature
(`The_generalized_AT-line.tex`, lines 540 and 544):
$\beta_c = \sup\{\beta \ge 0 : (\beta, 0) \in \mathrm{RS}\}$. -/
theorem criticalBeta_eq_sSup_rsRegion {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) :
    criticalBeta c = sSup {β : ℝ | 0 ≤ β ∧ (β, 0) ∈ rsRegion c} := by
  have hsub : {β : ℝ | 0 ≤ β ∧ (β, 0) ∈ rsRegion c} ⊆ zeroFieldRSFreeEnergySet c := by
    rintro β ⟨hβ0, hmem⟩
    have hβne : β ≠ 0 := (parisiMinimizer_zero_field_eq_diracZero_of_mem_rsRegion hc hxi hmem).1
    exact ⟨hβ0, (mem_rsRegion_zero_field_iff hc hxi hβne).mp hmem⟩
  have hbdd : BddAbove {β : ℝ | 0 ≤ β ∧ (β, 0) ∈ rsRegion c} :=
    BddAbove.mono hsub (bddAbove_zeroFieldRSFreeEnergySet hc hxi)
  have hmem : criticalBeta c ∈ {β : ℝ | 0 ≤ β ∧ (β, 0) ∈ rsRegion c} :=
    ⟨(zero_lt_criticalBeta hc hxi).le, mem_rsRegion_criticalBeta hc hxi⟩
  refine le_antisymm (le_csSup hbdd hmem) ?_
  rw [criticalBeta_def]
  exact csSup_le ⟨criticalBeta c, hmem⟩ fun β hβ ↦
    le_csSup (bddAbove_zeroFieldRSFreeEnergySet hc hxi) (hsub hβ)

private lemma paperParisiInf_mixedCounterexample_lt_of_ge_one {p : ℕ} (hp : 3 ≤ p)
    {C : ℝ} (hC1 : 1 ≤ C)
    (hlow1 : 2 * Real.log 2 < 1 ^ 2 * xi0 (mixedCounterexampleCoeffs p C) 1)
    {β : ℝ} (hβ1 : 1 ≤ β) :
    paperParisiInf (mixedCounterexampleCoeffs p C) β 0 <
      (1 / 2) * β ^ 2 * xi0 (mixedCounterexampleCoeffs p C) 1 := by
  have hCpos : 0 < C := by linarith
  have hc := isFiniteNonnegPSpinCoeffs_mixedCounterexample hp hCpos.le
  let w : ℕ → ℝ := scaledPSpinWeight (mixedCounterexampleCoeffs p C) β
  have hw := hc.isAdmissiblePSpinWeights_mul_sqrt β
  have hlow : 2 * Real.log 2 < β ^ 2 * xi0 (mixedCounterexampleCoeffs p C) 1 := by
    have hβsq : 1 ^ 2 ≤ β ^ 2 := by nlinarith
    nlinarith [xi0_nonneg (c := mixedCounterexampleCoeffs p C) zero_le_one]
  have hlow_w : 2 * Real.log 2 < pSpinCovSeries w 1 := by
    rw [← xi_def, xi_eq_sq_mul_xi0]; exact hlow
  have hinf_le := paperParisiInf_zero_le_sqrt hc hlow
  have hlt := sqrt_two_mul_cov_mul_log_two_lt_parisiFunctional_diracZero hw hlow_w
  rw [parisiFunctional_zero_diracZero hw, ← xi_def, xi_eq_sq_mul_xi0] at hlt; linarith

/-- Uniqueness of the global minimizer $q = 0$ of $q \mapsto F_{\mathrm{RS}}(q, \beta_c, 0)$
on $[0, 1]$ (`The_generalized_AT-line.tex`, lines 564–565). -/
theorem isUniqueMinOn_rsFreeEnergy_zero_at_criticalBeta {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hxi : 0 < xi0 c 1) :
    ∀ q ∈ Set.Icc (0 : ℝ) 1, q ≠ 0 →
      rsFreeEnergy c 0 (criticalBeta c) 0 < rsFreeEnergy c q (criticalBeta c) 0 := by
  have hβc_pos : 0 < criticalBeta c := zero_lt_criticalBeta hc hxi
  obtain ⟨_, _, huniq⟩ := existsUnique_paperParisiMinimizer hc hβc_pos.ne' hxi 0
  have hdirac_min :
      paperParisiFunctional c (criticalBeta c) 0 parisiDiracZero =
        paperParisiInf c (criticalBeta c) 0 := by
    rw [paperParisiFunctional_diracZero hc (criticalBeta c) 0,
      paperParisiInf_criticalBeta_eq_rsZero hc,
      Real.cosh_zero, Real.log_one, zero_add, xi_eq_sq_mul_xi0]
    ring
  intro q hq hq0
  have hne_meas : parisiDirac q hq ≠ parisiDiracZero := fun heq ↦ by
    rw [← parisiDirac_zero] at heq; exact hq0 (parisiDirac_inj hq ⟨le_rfl, zero_le_one⟩ heq)
  have hstrict :
      paperParisiFunctional c (criticalBeta c) 0 parisiDiracZero <
        paperParisiFunctional c (criticalBeta c) 0 (parisiDirac q hq) := by
    have hle := paperParisiInf_le_paperParisiFunctional hc (criticalBeta c) 0 (parisiDirac q hq)
    refine lt_of_le_of_ne (hdirac_min.symm ▸ hle) fun heq ↦ hne_meas ?_
    exact (huniq (parisiDirac q hq) (heq.symm.trans hdirac_min)).trans
      (huniq parisiDiracZero hdirac_min).symm
  rw [← parisiDirac_zero] at hstrict
  rwa [paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc ⟨le_rfl, zero_le_one⟩,
    paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hq] at hstrict

/-- Persistence of the unique global RS minimizer $q = 0$ on $[\beta_c, \beta_c + \delta]$ for
mixed $p$-spin perturbations when $\beta_c < 1$ (`The_generalized_AT-line.tex`, lines 565–613). -/
theorem exists_delta_isUniqueMinOn_rsFreeEnergy_mixedCounterexample
    {p : ℕ} (hp : 3 ≤ p) {C : ℝ} (hCpos : 0 < C)
    (hβc_lt1 : criticalBeta (mixedCounterexampleCoeffs p C) < 1) :
    ∃ δ : ℝ, 0 < δ ∧ criticalBeta (mixedCounterexampleCoeffs p C) + δ < 1 ∧
      ∀ β ∈ Set.Icc (criticalBeta (mixedCounterexampleCoeffs p C))
          (criticalBeta (mixedCounterexampleCoeffs p C) + δ),
        ∀ q ∈ Set.Icc (0 : ℝ) 1, q ≠ 0 →
          rsFreeEnergy (mixedCounterexampleCoeffs p C) 0 β 0 <
            rsFreeEnergy (mixedCounterexampleCoeffs p C) q β 0 := by
  let c := mixedCounterexampleCoeffs p C
  have hc := isFiniteNonnegPSpinCoeffs_mixedCounterexample hp hCpos.le
  have hxi1 : 0 < xi0 c 1 := by rw [xi0_mixedCounterexample hp hCpos.le 1]; positivity
  let βc := criticalBeta c
  have hβc_pos : 0 < βc := zero_lt_criticalBeta hc hxi1
  let δ₁ : ℝ := (1 - βc) / 2
  have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; linarith
  have hβ₁_lt1 : βc + δ₁ < 1 := by dsimp only [δ₁]; linarith
  have h1mβ : 0 < 1 - (βc + δ₁) ^ 2 := by nlinarith
  let ε : ℝ := min (1 / 2) ((1 - (βc + δ₁) ^ 2) / (8 * (1 + C ^ p)))
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_bound : (βc + δ₁) ^ 2 * (1 + C ^ p * ε) ^ 2 ≤ (1 + (βc + δ₁) ^ 2) / 2 := by
    have hε_le : ε ≤ (1 - (βc + δ₁) ^ 2) / (8 * (1 + C ^ p)) := min_le_right _ _
    have hCp_pos : 0 < 1 + C ^ p := by positivity
    have hmul : C ^ p * ε ≤ (1 - (βc + δ₁) ^ 2) / 8 := by
      have h1 : (1 + C ^ p) * ε ≤ (1 - (βc + δ₁) ^ 2) / 8 := by
        have := (le_div_iff₀ (by positivity : 0 < 8 * (1 + C ^ p))).mp hε_le; linarith
      nlinarith [pow_pos hCpos p]
    have hsq_le : (1 + C ^ p * ε) ^ 2 ≤ 1 + 3 * (C ^ p * ε) := by
      have : C ^ p * ε ≤ 1 := by linarith [sq_nonneg (βc + δ₁)]
      nlinarith [mul_nonneg (pow_nonneg hCpos.le p) hε_pos.le]
    have hβ_le1 : (βc + δ₁) ^ 2 ≤ 1 := by nlinarith
    have hprod_le : (βc + δ₁) ^ 2 * (C ^ p * ε) ≤ C ^ p * ε :=
      mul_le_of_le_one_left (by positivity) hβ_le1
    calc (βc + δ₁) ^ 2 * (1 + C ^ p * ε) ^ 2
        ≤ (βc + δ₁) ^ 2 * (1 + 3 * (C ^ p * ε)) :=
          mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
      _ = (βc + δ₁) ^ 2 + 3 * ((βc + δ₁) ^ 2 * (C ^ p * ε)) := by ring
      _ ≤ (1 + (βc + δ₁) ^ 2) / 2 := by linarith
  have hquad :
      ∀ β ∈ Set.Icc βc (βc + δ₁), ∀ q ∈ Set.Icc (0 : ℝ) ε,
        (βc ^ 2 * (1 - (βc + δ₁) ^ 2) / 8) * q ^ 2 ≤
          rsFreeEnergy c q β 0 - rsFreeEnergy c 0 β 0 := by
    intro β hβ q hq
    have hge := rsFreeEnergy_sub_zero_ge (c := c) hq.1 β
    have hq_xi :
        (1 / 2 : ℝ) * q ^ 2 ≤ q * xi0Deriv c q - xi0 c q := by
      rw [xi0Deriv_mixedCounterexample hp hCpos.le q,
        xi0_mixedCounterexample hp hCpos.le q, mul_pow]
      have hsub_nn : 0 ≤ C ^ p * q ^ p - C ^ p * q ^ p / (p : ℝ) := by
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
        have hdiv : C ^ p * q ^ p / (p : ℝ) ≤ C ^ p * q ^ p :=
          div_le_self (mul_nonneg (pow_nonneg hCpos.le p) (pow_nonneg hq.1 p)) hp_ge1
        linarith
      have hqp : q * (C ^ p * q ^ (p - 1)) = C ^ p * q ^ p := by
        calc q * (C ^ p * q ^ (p - 1)) = C ^ p * (q ^ (p - 1) * q) := by ring
          _ = C ^ p * q ^ ((p - 1) + 1) := by rw [← pow_succ]
          _ = C ^ p * q ^ p := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      linarith
    have hxi'_le : xi0Deriv c q ≤ q * (1 + C ^ p * ε) := by
      rw [xi0Deriv_mixedCounterexample hp hCpos.le q]
      have hqp1 : q ^ (p - 1) ≤ q * ε := by
        have h1 : q ^ (p - 1) ≤ q ^ 2 :=
          pow_le_pow_of_le_one hq.1 (hq.2.trans hε_lt1.le) (by omega : 2 ≤ p - 1)
        have h2 : q ^ 2 ≤ q * ε := by rw [sq]; exact mul_le_mul_of_nonneg_left hq.2 hq.1
        exact h1.trans h2
      nlinarith [pow_pos hCpos p]
    have hβ_sq_le : β ^ 2 ≤ (βc + δ₁) ^ 2 :=
      pow_le_pow_left₀ (le_trans hβc_pos.le hβ.1) hβ.2 2
    have hβ_sq_ge : βc ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hβc_pos.le hβ.1 2
    have hxi'_sq : (xi0Deriv c q) ^ 2 ≤ q ^ 2 * (1 + C ^ p * ε) ^ 2 := by
      calc (xi0Deriv c q) ^ 2 ≤ (q * (1 + C ^ p * ε)) ^ 2 :=
            pow_le_pow_left₀ (xi0Deriv_nonneg hq.1) hxi'_le 2
        _ = q ^ 2 * (1 + C ^ p * ε) ^ 2 := by ring
    have hterm4 :
        (1 / 4 : ℝ) * β ^ 4 * (xi0Deriv c q) ^ 2 ≤
          (1 / 4 : ℝ) * β ^ 2 * ((1 + (βc + δ₁) ^ 2) / 2) * q ^ 2 := by
      rw [show (1 / 4 : ℝ) * β ^ 4 * (xi0Deriv c q) ^ 2 =
          (1 / 4 : ℝ) * β ^ 2 * (β ^ 2 * (xi0Deriv c q) ^ 2) by ring,
        show (1 / 4 : ℝ) * β ^ 2 * ((1 + (βc + δ₁) ^ 2) / 2) * q ^ 2 =
          (1 / 4 : ℝ) * β ^ 2 * (((1 + (βc + δ₁) ^ 2) / 2) * q ^ 2) by ring]
      have hinner : β ^ 2 * (xi0Deriv c q) ^ 2 ≤
          ((1 + (βc + δ₁) ^ 2) / 2) * q ^ 2 := by
        calc β ^ 2 * (xi0Deriv c q) ^ 2
            ≤ (βc + δ₁) ^ 2 * (q ^ 2 * (1 + C ^ p * ε) ^ 2) :=
              mul_le_mul hβ_sq_le hxi'_sq (sq_nonneg _) (by positivity)
          _ = ((βc + δ₁) ^ 2 * (1 + C ^ p * ε) ^ 2) * q ^ 2 := by ring
          _ ≤ ((1 + (βc + δ₁) ^ 2) / 2) * q ^ 2 :=
              mul_le_mul_of_nonneg_right hε_bound (sq_nonneg q)
      exact mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ (1 / 4 : ℝ) * β ^ 2)
    have hterm2 :
        (1 / 4 : ℝ) * β ^ 2 * q ^ 2 ≤ (1 / 2 : ℝ) * β ^ 2 * (q * xi0Deriv c q - xi0 c q) := by
      nlinarith [sq_nonneg β]
    have hsub_eq :
        (1 / 4 : ℝ) * β ^ 2 * q ^ 2 -
          (1 / 4 : ℝ) * β ^ 2 * ((1 + (βc + δ₁) ^ 2) / 2) * q ^ 2 =
        (β ^ 2 * (1 - (βc + δ₁) ^ 2) / 8) * q ^ 2 := by ring
    have hfinal :
        (βc ^ 2 * (1 - (βc + δ₁) ^ 2) / 8) * q ^ 2 ≤
          (β ^ 2 * (1 - (βc + δ₁) ^ 2) / 8) * q ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg q)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hβ_sq_ge h1mβ.le) (by norm_num)
    linarith
  let diffFn : ℝ × ℝ → ℝ := fun p' ↦ rsFreeEnergy c p'.1 p'.2 0 - rsFreeEnergy c 0 p'.2 0
  have hdiff_cont : Continuous diffFn :=
    ((continuous_rsFreeEnergy hc).comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const))).sub
      ((continuous_rsFreeEnergy hc).comp (continuous_const.prodMk
        (continuous_snd.prodMk continuous_const)))
  let Kq : Set ℝ := Set.Icc ε 1
  have hKq_comp : IsCompact Kq := isCompact_Icc
  have hKq_ne : Kq.Nonempty := ⟨1, ⟨hε_lt1.le, le_rfl⟩⟩
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hKq_comp.exists_isMinOn hKq_ne
    (hdiff_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
  let η : ℝ := diffFn (q₀, βc)
  have hη_pos : 0 < η := by
    dsimp only [η, diffFn]
    have hq₀_ne : q₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le hε_pos hq₀_mem.1)
    have hq₀_icc : q₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hε_pos.le hq₀_mem.1, hq₀_mem.2⟩
    linarith [isUniqueMinOn_rsFreeEnergy_zero_at_criticalBeta hc hxi1 q₀ hq₀_icc hq₀_ne]
  let Krect : Set (ℝ × ℝ) := Kq ×ˢ Set.Icc βc (βc + δ₁)
  have hunif : UniformContinuousOn diffFn Krect :=
    (hKq_comp.prod isCompact_Icc).uniformContinuousOn_of_continuous hdiff_cont.continuousOn
  obtain ⟨δ₂, hδ₂_pos, hδ₂_unif⟩ :=
    Metric.uniformContinuousOn_iff.mp hunif (η / 2) (half_pos hη_pos)
  refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁ (half_pos hδ₂_pos),
    lt_of_le_of_lt (add_le_add_right (min_le_left δ₁ (δ₂ / 2)) βc) hβ₁_lt1, fun β hβ q hq hq0 ↦ ?_⟩
  have hβ_rect : β ∈ Set.Icc βc (βc + δ₁) :=
    ⟨hβ.1, hβ.2.trans (add_le_add_right (min_le_left δ₁ (δ₂ / 2)) βc)⟩
  by_cases hq_le_ε : q ≤ ε
  · have hq_pos : 0 < q := lt_of_le_of_ne hq.1 hq0.symm
    have hq_quad := hquad β hβ_rect q ⟨hq.1, hq_le_ε⟩
    have hc₀ : 0 < βc ^ 2 * (1 - (βc + δ₁) ^ 2) / 8 := by positivity
    have hpos_q2 : 0 < (βc ^ 2 * (1 - (βc + δ₁) ^ 2) / 8) * q ^ 2 :=
      mul_pos hc₀ (sq_pos_of_pos hq_pos)
    linarith
  · push Not at hq_le_ε; have hq_Kq : q ∈ Kq := ⟨hq_le_ε.le, hq.2⟩
    have hdist : dist (q, β) (q, βc) < δ₂ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hβ.1)]
      have hle : β - βc ≤ δ₂ / 2 := by linarith [hβ.2, min_le_right δ₁ (δ₂ / 2)]
      linarith
    have hclose := hδ₂_unif (q, β) ⟨hq_Kq, hβ_rect⟩ (q, βc) ⟨hq_Kq, ⟨le_rfl, by linarith⟩⟩ hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hmin_q : η ≤ diffFn (q, βc) := hq₀_min hq_Kq
    dsimp only [diffFn] at hclose hmin_q; linarith

/-- **Remark 2 (`\label{rem:singl}`, lines 257–271, 537–614)**: there exist mixed $p$-spin
coefficients `c` with $\xi_0''(0) > 0$ and parameters $(\beta, h)$ such that the replica-symmetric
functional $q \mapsto \mathcal{P}(\delta_q; \xi_0, \beta, h)$ on $[0, 1]$ admits a unique
minimizer $q^* \in [0, 1]$ satisfying $\alpha(q^*, \beta, h) < 1$ (and
$\alpha_{\mathrm{lit}}(q^*, \beta, h) < 1$), yet $(\beta, h) \notin \mathrm{RS}$. -/
theorem exists_mixedPSpin_unique_rsMinimizer_atCoeff_lt_one_not_mem_rsRegion :
    ∃ (c : ℕ → ℝ) (β h qStar : ℝ) (hqStar : qStar ∈ Set.Icc (0 : ℝ) 1),
      IsFiniteNonnegPSpinCoeffs c ∧
      0 < xi0SecondDeriv c 0 ∧
      0 < β ∧
      qStar ∈ atFixedPoints c β h ∧
      (∀ q : ℝ, ∀ hq : q ∈ Set.Icc (0 : ℝ) 1, q ≠ qStar →
        paperParisiFunctional c β h (parisiDirac qStar hqStar) <
          paperParisiFunctional c β h (parisiDirac q hq)) ∧
      atCoeff c qStar β h < 1 ∧
      atCoeffLiteral c qStar β h < 1 ∧
      (β, h) ∉ rsRegion c := by
  let C : ℝ := max 1 ((2 * Real.log 2 / 1 ^ 2 + 1) * 3)
  have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
  have hCpos : 0 < C := by linarith
  let c := mixedCounterexampleCoeffs 3 C
  have hc := isFiniteNonnegPSpinCoeffs_mixedCounterexample (by decide : 3 ≤ 3) hCpos.le
  have hxi1_eq : xi0 c 1 = 1 / 2 + C ^ 3 / 3 := by
    rw [xi0_mixedCounterexample (by decide : 3 ≤ 3) hCpos.le 1]; ring
  have hxi1_pos : 0 < xi0 c 1 := by rw [hxi1_eq]; positivity
  have hlow1 : 2 * Real.log 2 < 1 ^ 2 * xi0 c 1 := by
    have hCp : C ≤ C ^ 3 := by simpa using pow_le_pow_right₀ hC1 (by decide : 1 ≤ 3)
    have hdiv : 2 * Real.log 2 / 1 ^ 2 + 1 ≤ C ^ 3 / 3 := by
      rw [le_div_iff₀ (by norm_num)]; exact (le_max_right _ _).trans hCp
    rw [hxi1_eq]; linarith
  have hle1_set : ∀ β ∈ zeroFieldRSFreeEnergySet c, β ≤ 1 := by
    intro β hβ; by_contra hgt; push Not at hgt
    have hlt := paperParisiInf_mixedCounterexample_lt_of_ge_one (by decide : 3 ≤ 3) hC1 hlow1 hgt.le
    linarith [hβ.2]
  have hbdd : BddAbove (zeroFieldRSFreeEnergySet c) := ⟨1, hle1_set⟩
  have hβc_lt1 : criticalBeta c < 1 := by
    have hle1 : criticalBeta c ≤ 1 := csSup_le (nonempty_zeroFieldRSFreeEnergySet hc) hle1_set
    refine lt_of_le_of_ne hle1 fun heq ↦ ?_
    have hval := paperParisiInf_criticalBeta_eq_rsZero hc; rw [heq] at hval
    have hlt := paperParisiInf_mixedCounterexample_lt_of_ge_one (by decide : 3 ≤ 3) hC1 hlow1 le_rfl
    linarith
  obtain ⟨δ, hδ_pos, hβc_δ_lt1, huniq_rs⟩ :=
    exists_delta_isUniqueMinOn_rsFreeEnergy_mixedCounterexample (by decide : 3 ≤ 3) hCpos hβc_lt1
  let β : ℝ := criticalBeta c + δ / 2
  have hβc_pos : 0 < criticalBeta c := zero_lt_criticalBeta hc hxi1_pos
  have hβ_gt : criticalBeta c < β := by dsimp only [β]; linarith
  have hβ_le : β ≤ criticalBeta c + δ := by dsimp only [β]; linarith
  have hβ_pos : 0 < β := lt_trans hβc_pos hβ_gt
  have hβ_lt1 : β < 1 := by linarith
  have hat_lt1 : atCoeff c 0 β 0 < 1 := by
    rw [atCoeff_zero_zero hc β, mixedCounterexampleCoeffs_two (by decide : 3 ≤ 3) C]; nlinarith
  have hatLit_lt1 : atCoeffLiteral c 0 β 0 < 1 := by
    rw [atCoeffLiteral_zero_zero hc β, mixedCounterexampleCoeffs_two (by decide : 3 ≤ 3) C]
    nlinarith
  have hnot_mem_set : β ∉ zeroFieldRSFreeEnergySet c := fun hmem ↦
    not_lt_of_ge (le_csSup hbdd hmem) hβ_gt
  have hinf_lt : paperParisiInf c β 0 < (1 / 2) * β ^ 2 * xi0 c 1 := by
    have hle : paperParisiInf c β 0 ≤ (1 / 2) * β ^ 2 * xi0 c 1 := by
      calc paperParisiInf c β 0 ≤ paperParisiFunctional c β 0 parisiDiracZero :=
            paperParisiInf_le_paperParisiFunctional hc β 0 parisiDiracZero
        _ = (1 / 2) * β ^ 2 * xi0 c 1 := by
            rw [paperParisiFunctional_diracZero hc β 0, Real.cosh_zero, Real.log_one, zero_add,
              xi_eq_sq_mul_xi0]; ring
    refine lt_of_le_of_ne hle fun heq ↦ hnot_mem_set ⟨hβ_pos.le, heq⟩
  refine ⟨c, β, 0, 0, ⟨le_rfl, zero_le_one⟩, hc, ?_, hβ_pos, zero_mem_atFixedPoints_zero c β, ?_,
    hat_lt1, hatLit_lt1, ?_⟩
  · rw [xi0SecondDeriv_mixedCounterexample_zero (by decide : 3 ≤ 3) hCpos.le]; exact zero_lt_one
  · intro q hq hq0
    rw [paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc ⟨le_rfl, zero_le_one⟩ β 0,
      paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hq β 0]
    exact huniq_rs β ⟨hβ_gt.le, hβ_le⟩ q hq hq0
  · rintro ⟨q, hq, hqmin, _⟩
    change paperParisiFunctional c β 0 (parisiDirac q hq) = paperParisiInf c β 0 at hqmin
    have hq_le : rsFreeEnergy c 0 β 0 ≤ rsFreeEnergy c q β 0 := by
      by_cases hq0 : q = 0
      · subst hq0; exact le_rfl
      · exact (huniq_rs β ⟨hβ_gt.le, hβ_le⟩ q hq hq0).le
    rw [← paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc ⟨le_rfl, zero_le_one⟩ β 0,
      ← paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hq β 0, hqmin,
      parisiDirac_zero, paperParisiFunctional_diracZero hc β 0,
      Real.cosh_zero, Real.log_one, zero_add, xi_eq_sq_mul_xi0] at hq_le
    linarith

/-- Set of global minimizers $q \in [0, 1]$ of the replica-symmetric free energy
$q \mapsto F_{\mathrm{RS}}(q, \beta, h)$ (`The_generalized_AT-line.tex`, lines 260–268). -/
noncomputable def rsMinimizers (c : ℕ → ℝ) (β h : ℝ) : Set ℝ :=
  {q ∈ Set.Icc (0 : ℝ) 1 | IsMinOn (fun r ↦ rsFreeEnergy c r β h) (Set.Icc (0 : ℝ) 1) q}

lemma rsMinimizers_def (c : ℕ → ℝ) (β h : ℝ) : rsMinimizers c β h =
    {q ∈ Set.Icc (0 : ℝ) 1 | IsMinOn (fun r ↦ rsFreeEnergy c r β h) (Set.Icc (0 : ℝ) 1) q} := rfl

@[simp, grind =] lemma mem_rsMinimizers_iff (c : ℕ → ℝ) (β h q : ℝ) :
    q ∈ rsMinimizers c β h ↔
      q ∈ Set.Icc (0 : ℝ) 1 ∧ IsMinOn (fun r ↦ rsFreeEnergy c r β h) (Set.Icc (0 : ℝ) 1) q :=
  Iff.rfl

/-- Nonemptiness of the global RS minimizer set `rsMinimizers c β h` by compactness of `[0, 1]`
and continuity of $q \mapsto F_{\mathrm{RS}}(q, \beta, h)$. -/
theorem nonempty_rsMinimizers {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β h : ℝ) :
    (rsMinimizers c β h).Nonempty := by
  have hcont : Continuous (fun q : ℝ ↦ rsFreeEnergy c q β h) :=
    (continuous_rsFreeEnergy hc).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, le_rfl, zero_le_one⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) hcont.continuousOn
  exact ⟨q₀, hq₀_mem, hq₀_min⟩

/-- Every global minimizer $q \in [0, 1]$ of $q \mapsto F_{\mathrm{RS}}(q, \beta, h)$ belongs to
the self-consistency fixed-point set $Q^*(\beta, h)$ (`The_generalized_AT-line.tex`, line 268). -/
theorem rsMinimizers_subset_atFixedPoints {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0) (h : ℝ) :
    rsMinimizers c β h ⊆ atFixedPoints c β h :=
  fun _ hq ↦ isMinOn_rsFreeEnergy_mem_atFixedPoints hc hxi hβ h hq.1 hq.2

/-- Infimum of the AT stability coefficient $\alpha(q, \beta, h)$ over global minimizers $q$ of
the RS functional (`The_generalized_AT-line.tex`, line 268). -/
noncomputable def atInfRSMin (c : ℕ → ℝ) (β h : ℝ) : ℝ :=
  sInf ((fun q ↦ atCoeff c q β h) '' rsMinimizers c β h)

lemma atInfRSMin_def (c : ℕ → ℝ) (β h : ℝ) :
    atInfRSMin c β h = sInf ((fun q ↦ atCoeff c q β h) '' rsMinimizers c β h) := rfl

/-- Lower boundedness of the image of `atCoeff` on `rsMinimizers c β h` (guarding `sInf`). -/
theorem bddBelow_atCoeff_rsMinimizers_image (c : ℕ → ℝ) (β h : ℝ) :
    BddBelow ((fun q ↦ atCoeff c q β h) '' rsMinimizers c β h) :=
  ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact atCoeff_nonneg c hq.1.1 β h⟩

/-- Attainment of the infimum in `atInfRSMin c β h` on `rsMinimizers c β h`. -/
theorem exists_isMinOn_rsMinimizers {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β h : ℝ) :
    ∃ q ∈ rsMinimizers c β h, atCoeff c q β h = atInfRSMin c β h := by
  have hcont_rs : Continuous (fun q : ℝ ↦ rsFreeEnergy c q β h) :=
    (continuous_rsFreeEnergy hc).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨q₀, hq₀⟩ := nonempty_rsMinimizers hc β h
  have hset : rsMinimizers c β h =
      Set.Icc (0 : ℝ) 1 ∩ {q : ℝ | rsFreeEnergy c q β h = rsFreeEnergy c q₀ β h} := by
    ext q
    exact ⟨fun ⟨hq, hqmin⟩ ↦ ⟨hq, le_antisymm (hqmin hq₀.1) (hq₀.2 hq)⟩,
      fun ⟨hq, heq⟩ ↦ ⟨hq, fun r hr ↦ heq.trans_le (hq₀.2 hr)⟩⟩
  have hcomp : IsCompact (rsMinimizers c β h) := by
    rw [hset]; exact isCompact_Icc.inter_right (isClosed_eq hcont_rs continuous_const)
  obtain ⟨q, hq, hmin⟩ := hcomp.exists_isMinOn (nonempty_rsMinimizers hc β h)
    (continuous_atCoeff hc β h).continuousOn
  refine ⟨q, hq, ?_⟩
  rw [atInfRSMin_def]
  refine le_antisymm ?_ (csInf_le (bddBelow_atCoeff_rsMinimizers_image c β h) ⟨q, hq, rfl⟩)
  exact le_csInf ⟨atCoeff c q β h, q, hq, rfl⟩ fun _ ⟨q', hq', heq⟩ ↦ heq ▸ hmin hq'

/-- Smaller AT candidate region obtained by minimizing $\alpha(q, \beta, h)$ over RS minimizers
rather than all of $Q^*(\beta, h)$ (`The_generalized_AT-line.tex`, lines 268–269). -/
def atRegionRSMin (c : ℕ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | atInfRSMin c p.1 p.2 ≤ 1}

lemma atRegionRSMin_def (c : ℕ → ℝ) :
    atRegionRSMin c = {p : ℝ × ℝ | atInfRSMin c p.1 p.2 ≤ 1} := rfl

@[simp, grind =] lemma mem_atRegionRSMin_iff (c : ℕ → ℝ) (β h : ℝ) :
    (β, h) ∈ atRegionRSMin c ↔ atInfRSMin c β h ≤ 1 := Iff.rfl

/-- Every replica-symmetric point $(\beta, h) \in \mathrm{RS}$ satisfies the AT stability test at
the corresponding RS minimizer, establishing $\mathrm{RS} \subseteq \mathrm{AT}_{\mathrm{RSmin}}$.
-/
theorem rsRegion_subset_atRegionRSMin {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    rsRegion c ⊆ atRegionRSMin c := by
  rintro ⟨β, h⟩ hrs
  rw [mem_atRegionRSMin_iff, atInfRSMin_def]
  by_cases hβ : β = 0
  · subst hβ; obtain ⟨q₀, hq₀⟩ := nonempty_rsMinimizers hc 0 h
    refine (csInf_le (bddBelow_atCoeff_rsMinimizers_image c 0 h) ⟨q₀, hq₀, rfl⟩).trans ?_
    dsimp only
    rw [atCoeff_def, xiSecondDeriv_zero_left, zero_mul]; exact zero_le_one
  · rcases (xi0_nonneg (c := c) zero_le_one).eq_or_lt with hxi0 | hxi_pos
    · obtain ⟨q₀, hq₀⟩ := nonempty_rsMinimizers hc β h
      obtain ⟨P, hP⟩ := hc.exists_support_bound
      have hsum0 : ∑ k ∈ Finset.range P, c (k + 2) * (1 : ℝ) ^ (k + 2) = 0 := by
        rw [← xi0_eq_sum hc hP 1, ← hxi0]
      have hall : ∀ k ∈ Finset.range P, c (k + 2) = 0 := fun k hk ↦ by
        have hs := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg (hc.nonneg (j + 2)) (by positivity)).mp hsum0
        simpa using hs k hk
      have hxi2 : xi0SecondDeriv c q₀ = 0 := by
        rw [xi0SecondDeriv_eq_sum hc hP q₀]
        exact Finset.sum_eq_zero fun k hk ↦ by simp [hall k hk]
      refine (csInf_le (bddBelow_atCoeff_rsMinimizers_image c β h) ⟨q₀, hq₀, rfl⟩).trans ?_
      dsimp only
      rw [atCoeff_def, xiSecondDeriv_eq_sq_mul_xi0SecondDeriv, hxi2, mul_zero, zero_mul]
      exact zero_le_one
    · obtain ⟨q, hq_icc, huniq⟩ := (mem_rsRegion_iff c β h).mp hrs
      have hglobal : ∀ μ : ParisiMeasure,
          paperParisiFunctional c β h (parisiDirac q hq_icc) ≤ paperParisiFunctional c β h μ :=
        fun μ ↦ by
          rw [huniq.1, ← paperParisiInf_def]
          exact paperParisiInf_le_paperParisiFunctional hc β h μ
      have hrs_min : IsMinOn (fun r ↦ rsFreeEnergy c r β h) (Set.Icc 0 1) q := fun r hr ↦ by
        change rsFreeEnergy c q β h ≤ rsFreeEnergy c r β h
        rw [← paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hq_icc β h,
          ← paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hr β h]
        exact hglobal (parisiDirac r hr)
      have hq_fp := isMinOn_rsFreeEnergy_mem_atFixedPoints hc hxi_pos hβ h hq_icc hrs_min
      have hat_le : atCoeff c q β h ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨q₂, hq₂, m, hm0, hm1, _, hlt⟩ :=
          not_isMinimizer_parisiDirac_of_one_lt_atCoeff hc hxi_pos hβ h hq_fp hgt
        exact absurd hlt
          (not_lt_of_ge (hglobal (twoAtomParisiMeasure q q₂ hq_icc hq₂ m hm0 hm1)))
      exact (csInf_le (bddBelow_atCoeff_rsMinimizers_image c β h)
        ⟨q, ⟨hq_icc, hrs_min⟩, rfl⟩).trans hat_le

/-- Restricting the AT infimum to RS minimizers yields a smaller region
(`The_generalized_AT-line.tex`, line 268). -/
theorem atRegionRSMin_subset_atRegion {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0) (h : ℝ) :
    (β, h) ∈ atRegionRSMin c → (β, h) ∈ atRegion c := by
  intro hmem
  rw [mem_atRegionRSMin_iff, atInfRSMin_def] at hmem; rw [mem_atRegion_iff, atInf_def]
  obtain ⟨q₀, hq₀⟩ := nonempty_rsMinimizers hc β h
  have hne : ((fun q ↦ atCoeff c q β h) '' rsMinimizers c β h).Nonempty :=
    ⟨atCoeff c q₀ β h, q₀, hq₀, rfl⟩
  have hle :
      sInf ((fun q ↦ atCoeff c q β h) '' atFixedPoints c β h) ≤
        sInf ((fun q ↦ atCoeff c q β h) '' rsMinimizers c β h) :=
    csInf_le_csInf (bddBelow_atCoeff_image c β h) hne
      (Set.image_mono (rsMinimizers_subset_atFixedPoints hc hxi hβ h))
  exact hle.trans hmem

/-- **Remark 2 (`\label{rem:singl}`, lines 268–271)**: even the smaller AT region defined using
only global minimizers of $q \mapsto \mathcal{P}(\delta_q; \xi_0, \beta, h)$ on $[0, 1]$ fails to
be contained in $\mathrm{RS}$ for mixed $p$-spin models with $\xi_0''(0) > 0$. -/
theorem exists_mixedPSpin_atRegionRSMin_not_subset_rsRegion :
    ∃ (c : ℕ → ℝ),
      IsFiniteNonnegPSpinCoeffs c ∧ 0 < xi0SecondDeriv c 0 ∧ ¬ (atRegionRSMin c ⊆ rsRegion c) := by
  obtain ⟨c, β, h, qStar, hqStar, hc, hxi2, _, _, huniq, hat_lt1, _, hnrs⟩ :=
    exists_mixedPSpin_unique_rsMinimizer_atCoeff_lt_one_not_mem_rsRegion
  have hqStar_min : qStar ∈ rsMinimizers c β h := by
    refine ⟨hqStar, fun r hr ↦ ?_⟩
    by_cases hrq : r = qStar
    · subst hrq; exact le_rfl
    · have hlt := huniq r hr hrq
      rw [paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hqStar β h,
        paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hr β h] at hlt
      exact hlt.le
  have hat_rsmin : (β, h) ∈ atRegionRSMin c := by
    rw [mem_atRegionRSMin_iff]
    exact (csInf_le (bddBelow_atCoeff_rsMinimizers_image c β h)
      ⟨qStar, hqStar_min, rfl⟩).trans hat_lt1.le
  exact ⟨c, hc, hxi2, fun hsub ↦ hnrs (hsub hat_rsmin)⟩

end RemarkTwo

/-! ### Section 3: Unconditional Joint-Hypothesis Non-Vacuity Witness -/

section JointWitness

/-- Unconditional joint-hypothesis non-vacuity witness instantiating `skCoeffs`,
`mixedCounterexampleCoeffs 3 C` ($C > 0$), and the canonical Kolmogorov infinite-product Gaussian
disorder sequence across `IsFiniteNonnegPSpinCoeffs`, `IsStandardGaussianDisorder`, `rsRegion`,
`atRegionRSMin`, `atRegion`, `IsPaperParisiPDESol`, and free-energy convergence. -/
theorem exists_nondegenerate_joint_witness :
    ∃ (C : ℝ) (u : ℝ → ℝ → ℝ),
      0 < C ∧
      IsFiniteNonnegPSpinCoeffs skCoeffs ∧ 0 < xi0SecondDeriv skCoeffs 0 ∧
      IsFiniteNonnegPSpinCoeffs (mixedCounterexampleCoeffs 3 C) ∧
      0 < xi0SecondDeriv (mixedCounterexampleCoeffs 3 C) 0 ∧
      (∀ N : ℕ, IsStandardGaussianDisorder
        (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1))
        (fun idx (ω : PSpinCouplingIndex N → ℝ) ↦ ω idx)) ∧
      (1 / 2, 0) ∈ rsRegion skCoeffs ∧ (1 / 2, 0) ∈ atRegionRSMin skCoeffs ∧
      (1 / 2, 0) ∈ atRegion skCoeffs ∧
      (1 / 2, 0) ∈ atRegion (mixedCounterexampleCoeffs 3 C) ∧
      (1 / 2, 0) ∉ rsRegion (mixedCounterexampleCoeffs 3 C) ∧
      IsPaperParisiPDESol skCoeffs (1 / 2) parisiDiracZero u ∧
      Tendsto
        (fun N : ℕ ↦ paperFreeEnergy
          (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1))
          skCoeffs (fun idx (ω : PSpinCouplingIndex N → ℝ) ↦ ω idx) (1 / 2) 0)
        atTop (𝓝 (paperParisiInf skCoeffs (1 / 2) 0)) := by
  obtain ⟨C, hCpos, hnot_rs⟩ :=
    not_mem_rsRegion_mixedCounterexample (by decide : 3 ≤ 3) (by norm_num : (0 : ℝ) < 1 / 2)
  have hc_sk := isFiniteNonnegPSpinCoeffs_skCoeffs
  have hc_mix := isFiniteNonnegPSpinCoeffs_mixedCounterexample (by decide : 3 ≤ 3) hCpos.le
  have hxi1_sk : 0 < xi0 skCoeffs 1 := by rw [xi0_skCoeffs]; norm_num
  have hht_sk : (1 / 2 : ℝ) ^ 2 * xi0 skCoeffs 1 ≤ 1 / 4 := by rw [xi0_skCoeffs]; norm_num
  have hrs_sk : (1 / 2, 0) ∈ rsRegion skCoeffs :=
    mem_rsRegion_zero_field_of_high_temp hc_sk (by norm_num) hxi1_sk hht_sk
  have hrsmin_sk := rsRegion_subset_atRegionRSMin hc_sk hrs_sk
  have hat_sk := atRegionRSMin_subset_atRegion hc_sk hxi1_sk (by norm_num) 0 hrsmin_sk
  have hβsq_mix : (1 / 2 : ℝ) ^ 2 * (2 * mixedCounterexampleCoeffs 3 C 2) ≤ 1 := by
    rw [mixedCounterexampleCoeffs_two (by decide : 3 ≤ 3) C]; norm_num
  have hat_mix := mem_atRegion_zero_field_of_sq_mul_two_c2_le_one hc_mix hβsq_mix
  let u : ℝ → ℝ → ℝ := fun r x ↦
    parisiDiracZeroSol (scaledPSpinWeight skCoeffs (1 / 2)) r x - Real.log 2
  have hu : IsPaperParisiPDESol skCoeffs (1 / 2) parisiDiracZero u := by
    rw [isPaperParisiPDESol_iff_satisfiesParisiPDE]
    have heq : (fun r x ↦ u r x + Real.log 2) =
        parisiDiracZeroSol (scaledPSpinWeight skCoeffs (1 / 2)) := by
      ext r x; dsimp only [u]; ring
    rw [heq]
    exact satisfiesParisiPDE_diracZero (hc_sk.isAdmissiblePSpinWeights_mul_sqrt (1 / 2))
  let Ω : ℕ → Type := fun N ↦ PSpinCouplingIndex N → ℝ
  let P : ∀ N, Measure (Ω N) := fun N ↦
    Measure.infinitePi fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1
  let g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ := fun _ idx ω ↦ ω idx
  have htend := tendsto_paperFreeEnergy_eq_paperParisiInf.{0} hc_sk (1 / 2) 0 Ω P g
    fun N _ ↦ isStandardGaussianDisorder_infinitePi N
  refine ⟨C, u, hCpos, hc_sk, ?_, hc_mix, ?_, isStandardGaussianDisorder_infinitePi,
    hrs_sk, hrsmin_sk, hat_sk, hat_mix, hnot_rs C le_rfl, hu, htend⟩
  · rw [xi0SecondDeriv_skCoeffs 0]; exact zero_lt_one
  · rw [xi0SecondDeriv_mixedCounterexample_zero (by decide : 3 ≤ 3) hCpos.le]; exact zero_lt_one

end JointWitness

end Papers.arxiv_2602_04383
