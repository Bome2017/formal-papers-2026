module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, "Exact solution of the
   Glauber-Ising model on the finite-length semi-open chain", arXiv:2606.16848 (v2),
   https://arxiv.org/abs/2606.16848, DOI: https://doi.org/10.3390/e28070771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealSeries
public import Papers.arxiv_2606_16848.ThetaAndScaling

import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counterexamples to Source Equations in `arXiv:2606.16848v2`

Formal counterexamples on canonical Jacobi theta carriers (`Real.jacobiThetaSeries`,
`jacobiTheta₂`, `jacobiThetaThree`, `jacobiThetaTwo`) establishing that literal readings of four
discrepancies in `Glauber-semiouvert.tex` (`arXiv:2606.16848v2`)
are false under the standing parameter assumptions:

1. Prefactor `2 / π` vs `2` in Equations (2.6) and (2.2.7b) (lines 358 and 439).
2. Gaussian exponent and complex theta argument in the RHS of Equation (2.3.4) (line 532).
3. Trigonometric difference typo `cos((π/N)(x-x')k) - cos((π/N)(x-x')k)` in Appendix B (line 806).
4. Positive-exponent denominator `1 - exp(c_eq * L)` in Appendix C (line 904).

## Main declarations

* `Papers.«arxiv-2606.16848».erratum_eq_2_6_counterexample`:
  disproves the `2 / π` prefactor in Equations (2.6) and (2.2.7b) at `(s, y) = (1, 1/4)`.
* `Papers.«arxiv-2606.16848».erratum_eq_2_3_4_counterexample`:
  disproves the literal RHS of Equation (2.3.4) at `(x, y) = (2, 4)`.
* `Papers.«arxiv-2606.16848».erratum_appendix_B_trig_counterexample`:
  disproves the literal intermediate equality in Appendix B (line 806) at
  `(N, x, x', t) = (2, 1, 1, 1)`.
* `Papers.«arxiv-2606.16848».erratum_appendix_C_ipdf_counterexample`:
  shows that the literal Appendix C normalization formula (line 904) is strictly negative and
  integrates to `-exp(-c_eq * L) ≠ 1` for all `c_eq > 0` and `L > 0`.

## Source correspondence

* Equations (2.6) and (2.2.7b), lines 358 and 439 (`Glauber-semiouvert.tex`).
* Equation (2.3.4), line 532 (`Glauber-semiouvert.tex`).
* Appendix B, lines 805–813 (`Glauber-semiouvert.tex`).
* Appendix C, lines 902–910 (`Glauber-semiouvert.tex`).
-/

public section

open Complex Real MeasureTheory Set Filter Topology
open scoped Real Interval

namespace Papers.arxiv_2606_16848

private lemma summable_rpow_half_sq_nat' {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Summable fun n : ℕ ↦ q ^ (((n : ℝ) + 1 / 2) ^ 2) := by
  refine (summable_geometric_of_lt_one hq₀.le hq₁).of_nonneg_of_le
    (fun _ ↦ Real.rpow_nonneg hq₀.le _) fun n ↦ ?_
  rw [← Real.rpow_natCast q n]
  exact Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁.le
    (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

/-- **Counterexample to the literal prefactor $2/\pi$ in Equations (2.6) and (2.2.7b)**:
evaluating at $(s, y) = (1, 1/4)$, the integral $\int_0^{1/4} \vartheta_2(\pi v,
e^{-4\pi^2})\,\mathrm{d}v$ is strictly positive, so replacing the true prefactor $2$ with
$2 / \pi$ produces a strictly different value. -/
theorem erratum_eq_2_6_counterexample :
    (∫ u in (0 : ℝ)..(1 : ℝ),
      jacobiThetaThree (Real.pi / 2 * (u + 1 / 4)) (Real.exp (-Real.pi ^ 2 * 1))) ≠
      1 - 2 / Real.pi *
        ∫ v in (0 : ℝ)..(1 / 4 : ℝ),
          jacobiThetaTwo (Real.pi * v) (Real.exp (-4 * Real.pi ^ 2 * 1)) := by
  have htrue := integral_jacobiThetaThree_eq_sub_integral_jacobiThetaTwo (s := 1) one_pos (1 / 4)
  let q : ℝ := Real.exp (-4 * Real.pi ^ 2 * 1)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hsum_v : ∀ v : ℝ, Summable fun n : ℕ ↦
      q ^ (((n : ℝ) + 1 / 2) ^ 2) * Real.cos ((2 * (n : ℝ) + 1) * (Real.pi * v)) := by
    intro v
    refine (summable_rpow_half_sq_nat' hq0 hq1).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq0 _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hq0.le _) (Real.abs_cos_le_one _)
  have hint_pos : 0 < ∫ v in (0 : ℝ)..(1 / 4 : ℝ), jacobiThetaTwo (Real.pi * v) q := by
    have hpt : ∀ v ∈ Set.Icc (0 : ℝ) (1 / 4 : ℝ),
        0 < jacobiThetaTwo (Real.pi * v) q := by
      intro v hv
      rw [jacobiThetaTwo_eq_two_mul_tsum_nat hq0 hq1 (Real.pi * v)]
      have hterm_sum := hsum_v v
      have hsplit0 := hterm_sum.tsum_eq_zero_add
      have htail_sum : Summable fun n : ℕ ↦ q ^ (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 :=
        (summable_rpow_half_sq_nat' hq0 hq1).comp_injective Nat.succ_injective
      have htail_le :
          |∑' n : ℕ, q ^ (((((n + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)) *
              Real.cos ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (Real.pi * v))| ≤
            ∑' n : ℕ, q ^ (((((n + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)) := by
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum (fun n ↦ ?_) ?_ htail_sum)
        · exact (hterm_sum.comp_injective Nat.succ_injective).norm
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq0 _)]
          exact mul_le_of_le_one_right (Real.rpow_nonneg hq0.le _) (Real.abs_cos_le_one _)
        · exact (hterm_sum.comp_injective Nat.succ_injective).norm
      have htail_geom :
          ∑' n : ℕ, q ^ (((((n + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)) ≤
            ∑' n : ℕ, q ^ (9 / 4 : ℝ) * q ^ n := by
        refine htail_sum.tsum_le_tsum (fun n ↦ ?_)
          ((summable_geometric_of_lt_one hq0.le hq1).mul_left _)
        rw [← Real.rpow_natCast q n, ← Real.rpow_add hq0]
        refine Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le ?_
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hgeom_val :
          ∑' n : ℕ, q ^ (9 / 4 : ℝ) * q ^ n = q ^ (9 / 4 : ℝ) / (1 - q) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, ← div_eq_mul_inv]
      have hq_lt : q ≤ 1 / 4 := by
        have hexp : q ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
        have h2 : Real.exp 1 ≥ 2 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
        have h4 : Real.exp 2 ≥ 4 := by
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        have hinv : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
        have : (Real.exp 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
        linarith
      have hcos_ge : 1 / 2 ≤ Real.cos ((2 * (0 : ℝ) + 1) * (Real.pi * v)) := by
        have hang0 : 0 ≤ Real.pi * v := mul_nonneg Real.pi_pos.le hv.1
        have hang1 : Real.pi * v ≤ Real.pi / 4 := by nlinarith [Real.pi_pos, hv.2]
        have hcos1 : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * v) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨hang0, hang1.trans (by linarith [Real.pi_pos])⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hang1
        have hpi4 : 1 / 2 ≤ Real.cos (Real.pi / 4) := by
          rw [Real.cos_pi_div_four]
          nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        simpa using hpi4.trans hcos1
      have h0_ge : 1 / 2 * q ^ (1 / 4 : ℝ) ≤
          q ^ (((0 : ℝ) + 1 / 2) ^ 2) * Real.cos ((2 * (0 : ℝ) + 1) * (Real.pi * v)) := by
        have hexp0 : ((0 : ℝ) + 1 / 2) ^ 2 = 1 / 4 := by norm_num
        rw [hexp0, mul_comm (q ^ (1 / 4 : ℝ))]
        exact mul_le_mul_of_nonneg_right hcos_ge (Real.rpow_nonneg hq0.le _)
      have hq94 : q ^ (9 / 4 : ℝ) = q ^ (1 / 4 : ℝ) * q ^ (2 : ℝ) := by
        rw [← Real.rpow_add hq0]; congr 1; norm_num
      have htail_small : q ^ (9 / 4 : ℝ) / (1 - q) < 1 / 2 * q ^ (1 / 4 : ℝ) := by
        rw [hq94, div_lt_iff₀ (sub_pos.mpr hq1)]
        have hq2 : q ^ (2 : ℝ) ≤ 1 / 16 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          nlinarith [hq0]
        nlinarith [Real.rpow_pos_of_pos hq0 (1 / 4 : ℝ)]
      have htail_lt : ∑' n : ℕ, q ^ (((((n + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)) *
            Real.cos ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (Real.pi * v)) >
          -(1 / 2 * q ^ (1 / 4 : ℝ)) := by
        have := (abs_le.mp (htail_le.trans (htail_geom.trans_eq hgeom_val))).1
        linarith
      rw [hsplit0]
      push_cast at htail_lt ⊢
      linarith
    have hcont : Continuous fun v : ℝ ↦ jacobiThetaTwo (Real.pi * v) q := by
      have hcont_sum : Continuous fun v : ℝ ↦
          ∑' n : ℕ, q ^ (((n : ℝ) + 1 / 2) ^ 2) *
            Real.cos ((2 * (n : ℝ) + 1) * (Real.pi * v)) := by
        refine continuous_tsum
          (fun n ↦ continuous_const.mul
            (Real.continuous_cos.comp (continuous_const.mul (continuous_const.mul continuous_id))))
          (summable_rpow_half_sq_nat' hq0 hq1) fun n v ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq0 _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hq0.le _) (Real.abs_cos_le_one _)
      exact (continuous_const.mul hcont_sum).congr fun v ↦
        (jacobiThetaTwo_eq_two_mul_tsum_nat hq0 hq1 (Real.pi * v)).symm
    exact intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
      (fun v hv ↦ (hpt v ⟨hv.1.le, hv.2⟩).le)
      ⟨0, ⟨le_rfl, by norm_num⟩, hpt 0 ⟨le_rfl, by norm_num⟩⟩
  intro hfalse
  have hlt : 2 / Real.pi < (2 : ℝ) :=
    div_lt_self (by norm_num) (by linarith [Real.pi_gt_three])
  nlinarith [htrue, hfalse, hint_pos, hlt]

/-- **Counterexample to the literal second equality of Equation (2.3.4)**:
at $(x, y) = (2, 4)$, the left-hand side $\int_0^{1/2} \vartheta_3(\frac{\pi}{2} u,
e^{-\pi^2/64})\,\mathrm{d}u$ is strictly less than $1$, whereas the printed right-hand side
$\frac{8}{\sqrt{\pi}} \int_0^{1/2} e^{-2 u^2} \mathrm{Re}\vartheta_3(4 i u,
e^{-64})\,\mathrm{d}u$ is at least $\frac{10}{3\sqrt{\pi}} > 1$. -/
theorem erratum_eq_2_3_4_counterexample :
    (∫ u in (0 : ℝ)..((2 : ℝ) / 4),
      jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 / (4 * 4 ^ 2)))) ≠
      2 * (4 : ℝ) / Real.sqrt Real.pi *
        ∫ u in (0 : ℝ)..((2 : ℝ) / 4),
          Real.exp (-(4 : ℝ) * u ^ 2 / 2) *
            (jacobiThetaThreeComplex (Complex.I * (u : ℂ) * (4 : ℂ))
              (Complex.I * ((4 * (4 : ℝ) ^ 2 / Real.pi : ℝ) : ℂ))).re := by
  have hs : 0 < (1 : ℝ) / 64 := by norm_num
  have hpi : 0 < Real.pi * (1 / 64) := mul_pos Real.pi_pos hs
  have hint_pos : ∀ u : ℝ,
      0 < jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 / (4 * 4 ^ 2))) := by
    intro u
    rw [show -Real.pi ^ 2 / (4 * (4 : ℝ) ^ 2) = -Real.pi ^ 2 * (1 / 64) by ring,
      jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs u]
    exact Real.jacobiTheta₂Cos_pos hpi (u / 2)
  have hcont_lhs : Continuous fun u : ℝ ↦
      jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 / (4 * 4 ^ 2))) := by
    have hc := (continuous_jacobiTheta₂Cos hpi).comp (continuous_id.div_const 2)
    refine hc.congr fun u ↦ ?_
    simp only [Function.comp_apply, id_eq]
    rw [show -Real.pi ^ 2 / (4 * (4 : ℝ) ^ 2) = -Real.pi ^ 2 * (1 / 64) by ring,
      jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs u]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume)
    (hcont_lhs.intervalIntegrable 0 (1 / 2)) (hcont_lhs.intervalIntegrable (1 / 2) 1)
  have hrem_pos : 0 < ∫ u in (1 / 2 : ℝ)..(1 : ℝ),
      jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 / (4 * 4 ^ 2))) :=
    intervalIntegral.integral_pos (by norm_num) hcont_lhs.continuousOn
      (fun u _ ↦ (hint_pos u).le) ⟨1, ⟨by norm_num, by norm_num⟩, hint_pos 1⟩
  have hone : (∫ u in (0 : ℝ)..(1 : ℝ),
      jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 / (4 * 4 ^ 2)))) = 1 := by
    rw [show -Real.pi ^ 2 / (4 * (4 : ℝ) ^ 2) = -Real.pi ^ 2 * (1 / 64) by ring]
    exact integral_jacobiThetaThree_zero_one hs
  have hlhs_lt : (∫ u in (0 : ℝ)..((2 : ℝ) / 4),
      jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 / (4 * 4 ^ 2)))) < 1 := by
    rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num]
    linarith
  set τ : ℂ := Complex.I * ((4 * (4 : ℝ) ^ 2 / Real.pi : ℝ) : ℂ)
  have hτ : 0 < τ.im := by
    simp only [τ, mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact div_pos (by norm_num) Real.pi_pos
  have htheta_ge : ∀ u : ℝ,
      1 ≤ (jacobiThetaThreeComplex (Complex.I * (u : ℂ) * (4 : ℂ)) τ).re := by
    intro u
    have hsum := (summable_jacobiTheta₂_term_iff
      (Complex.I * (u : ℂ) * (4 : ℂ) / (Real.pi : ℂ)) τ).mpr hτ
    rw [jacobiThetaThreeComplex_def, jacobiTheta₂, Complex.re_tsum hsum]
    have hre_nonneg : ∀ n : ℤ,
        0 ≤ (jacobiTheta₂_term n (Complex.I * (u : ℂ) * (4 : ℂ) / (Real.pi : ℂ)) τ).re := by
      intro n
      simp only [jacobiTheta₂_term, τ]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (Complex.I * (u : ℂ) * (4 : ℂ) / (Real.pi : ℂ)) +
          (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 *
            (Complex.I * ((4 * (4 : ℝ) ^ 2 / Real.pi : ℝ) : ℂ)) =
          ((-8 * (n : ℝ) * u - 64 * (n : ℝ) ^ 2 : ℝ) : ℂ) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi]
        linear_combination (8 * (n : ℂ) * (u : ℂ) + 64 * (n : ℂ) ^ 2) * Complex.I_sq
      rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
      exact (Real.exp_pos _).le
    have hsum_re : Summable fun n : ℤ ↦
        (jacobiTheta₂_term n (Complex.I * (u : ℂ) * (4 : ℂ) / (Real.pi : ℂ)) τ).re :=
      Complex.reCLM.summable hsum
    have h0 := hsum_re.le_tsum (0 : ℤ) fun n _ ↦ hre_nonneg n
    have h0_eq :
        (jacobiTheta₂_term 0 (Complex.I * (u : ℂ) * (4 : ℂ) / (Real.pi : ℂ)) τ).re = 1 := by
      simp [jacobiTheta₂_term]
    linarith
  have hcont_theta : Continuous fun u : ℝ ↦
      (jacobiThetaThreeComplex (Complex.I * (u : ℂ) * (4 : ℂ)) τ).re := by
    have hc : Continuous fun z : ℂ ↦ jacobiTheta₂ z τ :=
      continuous_iff_continuousAt.mpr fun z ↦
        (differentiableAt_jacobiTheta₂_fst z hτ).continuousAt
    have harg : Continuous fun u : ℝ ↦ Complex.I * (u : ℂ) * (4 : ℂ) / (Real.pi : ℂ) :=
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).div_const _
    exact Complex.continuous_re.comp (hc.comp harg)
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (-(4 : ℝ) * u ^ 2 / 2) *
        (jacobiThetaThreeComplex (Complex.I * (u : ℂ) * (4 : ℂ)) τ).re)
      volume 0 ((2 : ℝ) / 4) :=
    ((Real.continuous_exp.comp (by fun_prop)).mul hcont_theta).intervalIntegrable 0 ((2 : ℝ) / 4)
  have hint_low : IntervalIntegrable (fun u : ℝ ↦ 1 - 2 * u ^ 2) volume 0 ((2 : ℝ) / 4) :=
    Continuous.intervalIntegrable (by fun_prop) 0 ((2 : ℝ) / 4)
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hint_low hint_rhs fun u hu ↦ ?_
  · have hlow_eval : (∫ u in (0 : ℝ)..((2 : ℝ) / 4), (1 - 2 * u ^ 2)) = 5 / 12 := by
      have hderiv : ∀ u ∈ [[(0 : ℝ), ((2 : ℝ) / 4)]],
          HasDerivAt (fun t ↦ t - 2 / 3 * t ^ 3) (1 - 2 * u ^ 2) u := by
        intro u _
        have h3 := (hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ)
        refine ((hasDerivAt_id u).sub h3).congr_deriv ?_
        norm_num
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_low]
      norm_num
    have hsqrt_lt : Real.sqrt Real.pi < 2 := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
    have hrhs_gt : 1 < 2 * (4 : ℝ) / Real.sqrt Real.pi *
        ∫ u in (0 : ℝ)..((2 : ℝ) / 4),
          Real.exp (-(4 : ℝ) * u ^ 2 / 2) *
            (jacobiThetaThreeComplex (Complex.I * (u : ℂ) * (4 : ℂ))
              (Complex.I * ((4 * (4 : ℝ) ^ 2 / Real.pi : ℝ) : ℂ))).re := by
      have h1 : 5 / 12 ≤ ∫ u in (0 : ℝ)..((2 : ℝ) / 4),
          Real.exp (-(4 : ℝ) * u ^ 2 / 2) *
            (jacobiThetaThreeComplex (Complex.I * (u : ℂ) * (4 : ℂ)) τ).re := by
        simpa [hlow_eval] using hmono
      have h2 : 8 / Real.sqrt Real.pi * (5 / 12) ≤
          2 * (4 : ℝ) / Real.sqrt Real.pi *
            ∫ u in (0 : ℝ)..((2 : ℝ) / 4),
              Real.exp (-(4 : ℝ) * u ^ 2 / 2) *
                (jacobiThetaThreeComplex (Complex.I * (u : ℂ) * (4 : ℂ)) τ).re := by
        have hpos : 0 ≤ 8 / Real.sqrt Real.pi := by positivity
        nlinarith
      have h3 : 1 < 8 / Real.sqrt Real.pi * (5 / 12) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
        linarith
      exact h3.trans_le h2
    exact ne_of_lt (hlhs_lt.trans hrhs_gt)
  · have hexp_ge : 1 - 2 * u ^ 2 ≤ Real.exp (-(4 : ℝ) * u ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (-(4 : ℝ) * u ^ 2 / 2)]
    have hnonneg : 0 ≤ 1 - 2 * u ^ 2 := by nlinarith [hu.1, hu.2]
    nlinarith [htheta_ge u]

/-- **Counterexample to the literal Appendix B intermediate equality** (line 806 of
`Glauber-semiouvert.tex`): the printed second cosine writes `x - x'` instead of `x + x'`, making
the difference identically `0`, whereas the next line evaluates to `4 * ∑ sin(...) * sin(...)`,
whose derivative at `x = 0` at `N = 2, x' = 1, t = 1` is strictly positive. -/
theorem erratum_appendix_B_trig_counterexample :
    (deriv (fun x : ℝ ↦
      2 * ∑' k : ℕ, Real.exp (-2 * Real.pi ^ 2 * 1 / (2 : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) *
        (Real.cos (Real.pi / 2 * (x - 1) * ((k + 1 : ℕ) : ℝ)) -
         Real.cos (Real.pi / 2 * (x - 1) * ((k + 1 : ℕ) : ℝ)))) 0) ≠
      (4 * (Real.pi / 2) *
        ∑' k : ℕ, Real.exp (-2 * Real.pi ^ 2 * 1 / (2 : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) *
          ((k + 1 : ℕ) : ℝ) * Real.sin (Real.pi / 2 * 1 * ((k + 1 : ℕ) : ℝ))) := by
  have hzero : (fun x : ℝ ↦
      2 * ∑' k : ℕ, Real.exp (-2 * Real.pi ^ 2 * 1 / (2 : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) *
        (Real.cos (Real.pi / 2 * (x - 1) * ((k + 1 : ℕ) : ℝ)) -
         Real.cos (Real.pi / 2 * (x - 1) * ((k + 1 : ℕ) : ℝ)))) = fun _ ↦ 0 := by
    ext x; simp
  rw [hzero, deriv_const]
  let q : ℝ := Real.exp (-Real.pi ^ 2 / 2)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hsum : Summable fun k : ℕ ↦
      q ^ ((k + 1) ^ 2) * ((k + 1 : ℕ) : ℝ) * Real.sin (Real.pi / 2 * ((k + 1 : ℕ) : ℝ)) := by
    have hpow := (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 1 hpi)
    refine hpow.of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hq0 _),
      abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k))]
    have hqeq : q ^ ((k + 1) ^ 2) =
        Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / 2)) := by
      simp only [q, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hqeq, pow_one, mul_comm ((k + 1 : ℕ) : ℝ)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hsplit := hsum.tsum_eq_zero_add
  have h0_eq : q ^ ((0 + 1) ^ 2) * ((0 + 1 : ℕ) : ℝ) *
      Real.sin (Real.pi / 2 * ((0 + 1 : ℕ) : ℝ)) = q := by
    simp [Real.sin_pi_div_two]
  have htail_sum : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * q ^ ((k + 2) ^ 2) := by
    have hpow := (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 1 hpi).comp_injective
      Nat.succ_injective
    refine hpow.congr fun k ↦ ?_
    simp only [Function.comp_apply, pow_one, q, ← Real.exp_nat_mul]
    congr 1; congr 1; push_cast; ring
  have htail_le : |∑' k : ℕ, q ^ ((k + 1 + 1) ^ 2) * ((k + 1 + 1 : ℕ) : ℝ) *
        Real.sin (Real.pi / 2 * ((k + 1 + 1 : ℕ) : ℝ))| ≤
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * q ^ ((k + 2) ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum (fun k ↦ ?_) ?_ htail_sum)
    · exact (hsum.comp_injective Nat.succ_injective).norm
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hq0 _),
        abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _))]
      have : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by norm_cast
      rw [this, show (k + 1 + 1) ^ 2 = (k + 2) ^ 2 by ring, mul_comm (q ^ _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    · exact (hsum.comp_injective Nat.succ_injective).norm
  have hq_le_8 : q ≤ 1 / 8 := by
    have hexp : q ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
    have h2 : Real.exp 1 ≥ 2 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h4 : Real.exp 4 ≥ 16 := by
      have h2' : Real.exp 2 ≥ 4 := by
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hinv : Real.exp (-4) = (Real.exp 4)⁻¹ := Real.exp_neg 4
    have : (Real.exp 4)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
    linarith
  have h2q_lt : 2 * q < 1 := by linarith
  have htail_geom : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * q ^ ((k + 2) ^ 2) ≤
      ∑' k : ℕ, 2 * q ^ 4 * (2 * q) ^ k := by
    refine htail_sum.tsum_le_tsum (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) h2q_lt).mul_left _)
    have hkn : ((k + 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hk2 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
          have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)
          linarith
        push_cast at ih ⊢
        rw [pow_succ]
        linarith
    have hpow_le : q ^ ((k + 2) ^ 2) ≤ q ^ (4 + k) := by
      refine pow_le_pow_of_le_one hq0.le hq1.le ?_
      nlinarith
    rw [pow_add q 4 k] at hpow_le
    rw [mul_pow]
    calc ((k + 2 : ℕ) : ℝ) * q ^ ((k + 2) ^ 2)
        ≤ (2 * (2 : ℝ) ^ k) * (q ^ 4 * q ^ k) :=
          mul_le_mul hkn hpow_le (by positivity) (by positivity)
      _ = 2 * q ^ 4 * ((2 : ℝ) ^ k * q ^ k) := by ring
  have hgeom_val : ∑' k : ℕ, 2 * q ^ 4 * (2 * q) ^ k = 2 * q ^ 4 / (1 - 2 * q) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h2q_lt, ← div_eq_mul_inv]
  have hsmall : 2 * q ^ 4 / (1 - 2 * q) < q := by
    rw [div_lt_iff₀ (sub_pos.mpr h2q_lt)]
    have hq3 : q ^ 3 ≤ (1 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hq0.le hq_le_8 3
    nlinarith [hq0, hq_le_8]
  have hpos_sum : 0 < ∑' k : ℕ,
      Real.exp (-2 * Real.pi ^ 2 * 1 / (2 : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) *
        ((k + 1 : ℕ) : ℝ) * Real.sin (Real.pi / 2 * 1 * ((k + 1 : ℕ) : ℝ)) := by
    have hcongr : (∑' k : ℕ,
        Real.exp (-2 * Real.pi ^ 2 * 1 / (2 : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) *
          ((k + 1 : ℕ) : ℝ) * Real.sin (Real.pi / 2 * 1 * ((k + 1 : ℕ) : ℝ))) =
        ∑' k : ℕ, q ^ ((k + 1) ^ 2) * ((k + 1 : ℕ) : ℝ) *
          Real.sin (Real.pi / 2 * ((k + 1 : ℕ) : ℝ)) := by
      refine tsum_congr fun k ↦ ?_
      simp only [q, ← Real.exp_nat_mul]
      congr 2
      · congr 1; push_cast; ring
      · congr 1; ring
    rw [hcongr, hsplit, h0_eq]
    have htail_bound := (abs_le.mp (htail_le.trans (htail_geom.trans_eq hgeom_val))).1
    push_cast at htail_bound ⊢
    linarith
  have hpos_rhs : 0 < 4 * (Real.pi / 2) *
      ∑' k : ℕ, Real.exp (-2 * Real.pi ^ 2 * 1 / (2 : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) *
        ((k + 1 : ℕ) : ℝ) * Real.sin (Real.pi / 2 * 1 * ((k + 1 : ℕ) : ℝ)) :=
    mul_pos (mul_pos (by norm_num) hpi) hpos_sum
  exact hpos_rhs.ne

/-- **Counterexample to the literal Appendix C IPDF normalization formula** (line 904 of
`Glauber-semiouvert.tex`): for all `c > 0` and `L > 0`, the printed expression
`p(x) = c * exp (-c * x) / (1 - exp (c * L))` is strictly negative on `[0, L]` and integrates
over `[0, L]` to `-exp (-c * L) ≠ 1` (unlike the repaired denominator `1 - exp (-c * L)` used on
lines 908–909 and Equation (3.6)). -/
theorem erratum_appendix_C_ipdf_counterexample {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    (∀ x ∈ Set.Icc 0 L, c * Real.exp (-c * x) / (1 - Real.exp (c * L)) < 0) ∧
      (∫ x in (0 : ℝ)..L, c * Real.exp (-c * x) / (1 - Real.exp (c * L))) =
        -Real.exp (-c * L) ∧
      (∫ x in (0 : ℝ)..L, c * Real.exp (-c * x) / (1 - Real.exp (c * L))) ≠ 1 := by
  have hden_neg : 1 - Real.exp (c * L) < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc hL))
  have hneg : ∀ x ∈ Set.Icc 0 L, c * Real.exp (-c * x) / (1 - Real.exp (c * L)) < 0 := by
    intro x _
    exact div_neg_of_pos_of_neg (mul_pos hc (Real.exp_pos _)) hden_neg
  have hint : (∫ x in (0 : ℝ)..L, c * Real.exp (-c * x) / (1 - Real.exp (c * L))) =
      -Real.exp (-c * L) := by
    have hderiv : ∀ x ∈ [[(0 : ℝ), L]],
        HasDerivAt (fun t ↦ -Real.exp (-c * t) / (1 - Real.exp (c * L)))
          (c * Real.exp (-c * x) / (1 - Real.exp (c * L))) x := by
      intro x _
      have h1 : HasDerivAt (fun t ↦ -c * t) (-c) x := by
        simpa using (hasDerivAt_id x).const_mul (-c)
      have h2 := h1.exp.neg.div_const (1 - Real.exp (c * L))
      refine h2.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 L)]
    simp only [mul_zero, Real.exp_zero]
    have hden_ne : 1 - Real.exp (c * L) ≠ 0 := hden_neg.ne
    have hmul : Real.exp (c * L) * Real.exp (-c * L) = 1 := by
      rw [← Real.exp_add, show c * L + -c * L = 0 by ring, Real.exp_zero]
    have hexp : Real.exp (-c * L) * (1 - Real.exp (c * L)) = -(1 - Real.exp (-c * L)) := by
      rw [mul_sub, mul_one, mul_comm (Real.exp (-c * L)), hmul]
      ring
    rw [div_sub_div_same, div_eq_iff hden_ne]
    nlinarith [hexp]
  have hne : (∫ x in (0 : ℝ)..L, c * Real.exp (-c * x) / (1 - Real.exp (c * L))) ≠ 1 := by
    rw [hint]
    linarith [Real.exp_pos (-c * L)]
  exact ⟨hneg, hint, hne⟩

end Papers.arxiv_2606_16848
