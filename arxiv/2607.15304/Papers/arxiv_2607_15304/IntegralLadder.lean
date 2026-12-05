module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bevelacqua, "From a Windowed Square
   Wave to the Hyperbolic Tangent, Even Zeta Values, and Dirichlet L-Values", arXiv:2607.15304
   (v1), https://arxiv.org/abs/2607.15304. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.DirichletBeta.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2607_15304.MainIdentity

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Climbing the Integral Ladder: Dirichlet $L$-Values and $\zeta(2k)$ (`arXiv:2607.15304`, Section 3)

This module formalizes Section 3 and Section 4 of `arXiv:2607.15304v1`:
- Corollary 4 (`sine_param_series`): termwise integration of Theorem 1 with respect to
  $d \in [0, 1/2]$;
- Corollary 5 (`sine_cube_series`): limit $z \to 0^+$ yielding the cubic odd sine Fourier series;
- Corollary 6 (`hasSum_dirichlet_beta_three_series`, `dirichletBeta_three_re`, `oddCharMod6`,
  `hasSum_dirichlet_L_mod6_three`, `dirichlet_L_mod6_three`, `oddCharMod8`,
  `hasSum_dirichlet_L_mod8_three`, `dirichlet_L_mod8_three`): evaluations at
  $d = 1/4, 1/6, 1/8$ and their Dirichlet $L$-function identifications at $s = 3$;
- Corollary 7 (`cosine_fourth_series`, `hasSum_zeta_four`, `zeta_four_sum`): fourth-order cosine
  series and $\zeta(4) = \pi^4 / 90$;
- Theorem 8 (`ladderPoly`, `ladderPoly_natDegree_le`, `ladder_cosine_series`, `ladder_sine_series`,
  `hasSum_zeta_two_mul_nat_eq_ladderPoly`, `riemannZeta_two_mul_nat_eq_ladderPoly`): inductive
  polynomial ladder $Q_m \in \mathbb{Q}[X]$ of degree $\le m$ and the evaluation
  $\zeta(2k) = \frac{(2\pi)^{2k} Q_{2k-1}(0)}{2^{2k} - 1}$ for all $k \ge 1$;
- Section 4 remark (`no_delay_all_sine_one`): impossibility of realizing $\zeta(3)$ via
  $\sin(2\pi n d)$.

## Main declarations

- `Papers.arxiv_2607_15304.hasSum_sine_param_series`,
  `Papers.arxiv_2607_15304.sine_param_series`: Corollary 4.
- `Papers.arxiv_2607_15304.hasSum_sine_cube_series`,
  `Papers.arxiv_2607_15304.sine_cube_series`: Corollary 5.
- `Papers.arxiv_2607_15304.hasSum_dirichlet_beta_three_series`,
  `Papers.arxiv_2607_15304.dirichletBeta_three_re`,
  `Papers.arxiv_2607_15304.oddCharMod6`, `Papers.arxiv_2607_15304.dirichlet_L_mod6_three`,
  `Papers.arxiv_2607_15304.oddCharMod8`, `Papers.arxiv_2607_15304.dirichlet_L_mod8_three`:
  Corollary 6.
- `Papers.arxiv_2607_15304.cosine_fourth_series`, `Papers.arxiv_2607_15304.hasSum_zeta_four`,
  `Papers.arxiv_2607_15304.zeta_four_sum`: Corollary 7.
- `Papers.arxiv_2607_15304.ladderPoly`, `Papers.arxiv_2607_15304.ladderPoly_natDegree_le`,
  `Papers.arxiv_2607_15304.ladder_cosine_series`, `Papers.arxiv_2607_15304.ladder_sine_series`,
  `Papers.arxiv_2607_15304.hasSum_zeta_two_mul_nat_eq_ladderPoly`,
  `Papers.arxiv_2607_15304.riemannZeta_two_mul_nat_eq_ladderPoly`: Theorem 8.

## Source correspondence (`main.tex`, `arXiv:2607.15304v1`)

- `\label{cor:sinseries}`,
  `\label{eq:integral300}`: `hasSum_sine_param_series`, `sine_param_series`.
- `\label{cor:sind}`, `\label{eq:integral500}`: `hasSum_sine_cube_series`, `sine_cube_series`.
- `\label{cor:sums}`: `hasSum_dirichlet_beta_three_series`, `dirichletBeta_three_re`,
  `oddCharMod6`, `hasSum_dirichlet_L_mod6_three`, `dirichlet_L_mod6_three`, `oddCharMod8`,
  `hasSum_dirichlet_L_mod8_three`, `dirichlet_L_mod8_three`.
- `\label{cor:cosd}`, `\label{eq:zeta4}`:
  `cosine_fourth_series`, `hasSum_odd_fourth_recip`, `hasSum_zeta_four`, `zeta_four_sum`.
- `\label{thm:zeta2k}`, `\label{eq:induction1}`--`\label{eq:induction4}`: `ladderPoly`,
  `ladderPoly_natDegree_le`, `ladder_cosine_series`, `ladder_sine_series`,
  `hasSum_zeta_two_mul_nat_eq_ladderPoly`, `riemannZeta_two_mul_nat_eq_ladderPoly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15304

open Complex Filter MeasureTheory PaperLib Polynomial Set
open scoped Topology

section TermwiseIntegration

private lemma hasSum_intervalIntegral_of_norm_le {f : ℕ → ℝ → ℝ} {B : ℕ → ℝ} {u v : ℝ}
    (hf_cont : ∀ n : ℕ, Continuous (f n))
    (hB_nn : ∀ n : ℕ, 0 ≤ B n)
    (hB_sum : Summable B)
    (hf_bound : ∀ n : ℕ, ∀ x ∈ uIcc u v, ‖f n x‖ ≤ B n) :
    HasSum (fun n : ℕ ↦ ∫ x in u..v, f n x) (∫ x in u..v, ∑' n : ℕ, f n x) := by
  have hf_summ : ∀ x ∈ uIcc u v, Summable (fun n : ℕ ↦ f n x) := fun x hx ↦
    hB_sum.of_norm_bounded (fun n ↦ hf_bound n x hx)
  let S : ℕ → ℝ → ℝ := fun N x ↦ ∑ n ∈ Finset.range N, f n x
  have hS_meas : ∀ N : ℕ, AEStronglyMeasurable (S N) (volume.restrict (uIoc u v)) := fun N ↦
    (Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ (hf_cont n).aestronglyMeasurable)
  have hconst_int : Integrable (fun _ : ℝ ↦ ∑' n : ℕ, B n) (volume.restrict (uIoc u v)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hS_bound : ∀ N : ℕ, ∀ᵐ x ∂(volume.restrict (uIoc u v)),
      ‖S N x‖ ≤ ∑' n : ℕ, B n := fun N ↦ by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    have hx_icc : x ∈ uIcc u v := Ioc_subset_Icc_self hx
    calc ‖S N x‖
      _ ≤ ∑ n ∈ Finset.range N, ‖f n x‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, B n := Finset.sum_le_sum fun n _ ↦ hf_bound n x hx_icc
      _ ≤ ∑' n : ℕ, B n := hB_sum.sum_le_tsum (Finset.range N) (fun n _ ↦ hB_nn n)
  have hS_ae : ∀ᵐ x ∂(volume.restrict (uIoc u v)),
      Tendsto (fun N : ℕ ↦ S N x) atTop (nhds (∑' n : ℕ, f n x)) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    exact (hf_summ x (Ioc_subset_Icc_self hx)).hasSum.tendsto_sum_nat
  have hdct := tendsto_integral_of_dominated_convergence
    (fun _ : ℝ ↦ ∑' n : ℕ, B n) hS_meas hconst_int hS_bound hS_ae
  have h_int_S : ∀ N : ℕ, (∫ x in u..v, S N x) = ∑ n ∈ Finset.range N, ∫ x in u..v, f n x := by
    intro N
    dsimp [S]
    induction N with
    | zero => simp
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) u v)
        ((hf_cont N).intervalIntegrable u v), ih]
  have h_tend_lhs : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ∫ x in u..v, f n x)
      atTop (nhds (∫ x in u..v, ∑' n : ℕ, f n x)) := by
    rcases le_total u v with huv | hvu
    · have h1 := hdct
      simp_rw [Set.uIoc_of_le huv, ← intervalIntegral.integral_of_le huv] at h1
      exact h1.congr h_int_S
    · have h1 := hdct.neg
      simp_rw [Set.uIoc_of_ge hvu, ← intervalIntegral.integral_of_ge hvu] at h1
      exact h1.congr h_int_S
  have h_int_summ : Summable (fun n : ℕ ↦ ∫ x in u..v, f n x) := by
    refine (hB_sum.mul_right |v - u|).of_norm_bounded fun n ↦ ?_
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun x hx ↦ hf_bound n x (Set.uIoc_subset_uIcc hx))
  rw [tendsto_nhds_unique h_tend_lhs h_int_summ.hasSum.tendsto_sum_nat]
  exact h_int_summ.hasSum

private lemma summable_one_div_odd_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ p) :=
  (Real.summable_one_div_nat_pow.mpr hp).comp_injective fun a b hab ↦ by
    have : a = b := by omega
    exact this

end TermwiseIntegration

section RungsThreeAndFour

/-- Series form of Corollary 4: for $0 \le d \le 1/2$ and $z > 0$,
$\sum_{n=0}^{\infty} \frac{\sin(2\pi(2n+1)d)}{(2n+1)((2n+1)^2 + 4z^2/\pi^2)} =
\frac{\pi^3}{8z^2}\frac{\sinh(z(1 - 2d))\sinh(2zd)}{\cosh z}$. -/
theorem hasSum_sine_param_series {d z : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (hz : 0 < z) :
    HasSum
      (fun n : ℕ ↦
        Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
          (((2 * n + 1 : ℕ) : ℝ) *
            (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)))
      (Real.pi ^ 3 / (8 * z ^ 2) *
        (Real.sinh (z * (1 - 2 * d)) * Real.sinh (2 * z * d) / Real.cosh z)) := by
  let f : ℕ → ℝ → ℝ := fun n x ↦
    Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * x) /
      (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)
  let B : ℕ → ℝ := fun n ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2
  have hB_sum : Summable B := summable_one_div_odd_pow one_lt_two
  have hf_bound : ∀ n : ℕ, ∀ x ∈ uIcc (0 : ℝ) d, ‖f n x‖ ≤ B n := fun n x _ ↦ by
    dsimp [f, B]
    have hden : 0 < ((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2 := by positivity
    rw [abs_div, abs_of_pos hden]
    calc |Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * x)| /
          (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)
      _ ≤ 1 / (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2) :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden.le
      _ ≤ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (by positivity)
            (le_add_of_nonneg_right (by positivity))
  have hint_sum := hasSum_intervalIntegral_of_norm_le (u := 0) (v := d)
    (fun n ↦ by dsimp [f]; fun_prop) (fun _ ↦ by positivity) hB_sum hf_bound
  have hterm_val : ∀ n : ℕ, (∫ x in (0 : ℝ)..d, f n x) =
      Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
        (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) *
          (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)) := fun n ↦ by
    dsimp [f]
    set c : ℝ := 2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ)
    set D : ℝ := ((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2
    have hc : c ≠ 0 := by dsimp [c]; positivity
    have hD : D ≠ 0 := by dsimp [D]; positivity
    have hd : ∀ x ∈ uIcc (0 : ℝ) d,
        HasDerivAt (fun t : ℝ ↦ Real.sin (c * t) / (c * D)) (Real.cos (c * x) / D) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x :=
        ((hasDerivAt_id' x).const_mul c).congr_deriv (mul_one c)
      exact (((Real.hasDerivAt_sin (c * x)).comp x h1).div_const (c * D)).congr_deriv
        (by field_simp [hc, hD])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
  have hrhs_eq : (∫ x in (0 : ℝ)..d, ∑' n : ℕ, f n x) =
      Real.pi ^ 2 / (8 * z) *
        ((Real.cosh z - Real.cosh (z * (1 - 4 * d))) / (4 * z * Real.cosh z)) := by
    have hcongr : (∫ x in (0 : ℝ)..d, ∑' n : ℕ, f n x) =
        ∫ x in (0 : ℝ)..d,
          Real.pi ^ 2 / (8 * z) * (Real.sinh (z * (1 - 4 * x)) / Real.cosh z) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hd0] at hx
      have hmain := main_cosine_identity hx.1 (hx.2.trans hd1) z
      dsimp [f]
      have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
      calc ∑' n : ℕ, Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * x) /
              (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)
        _ = Real.pi ^ 2 / (8 * z) *
              (8 * z / Real.pi ^ 2 *
                ∑' n : ℕ, Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * x) /
                  (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)) := by
            rw [← mul_assoc]
            have hcancel : Real.pi ^ 2 / (8 * z) * (8 * z / Real.pi ^ 2) = 1 := by
              field_simp [hz.ne', hpi]
            rw [hcancel, one_mul]
        _ = Real.pi ^ 2 / (8 * z) * (Real.sinh (z * (1 - 4 * x)) / Real.cosh z) := by
            rw [hmain]
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hcosh_ne : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    have hd : ∀ x ∈ uIcc (0 : ℝ) d,
        HasDerivAt (fun t : ℝ ↦ -Real.cosh (z * (1 - 4 * t)) / (4 * z * Real.cosh z))
          (Real.sinh (z * (1 - 4 * x)) / Real.cosh z) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ z * (1 - 4 * t)) (-4 * z) x := by
        have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 4 * t) (-4) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub
            (((hasDerivAt_id' x).const_mul 4).congr_deriv (mul_one 4))).congr_deriv (by ring)
        exact (hlin.const_mul z).congr_deriv (by ring)
      exact (((Real.hasDerivAt_cosh _).comp x h1).neg.div_const (4 * z * Real.cosh z)).congr_deriv
        (by field_simp [hz.ne', hcosh_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, sub_zero, mul_one]
    ring
  simp_rw [hterm_val] at hint_sum
  rw [hrhs_eq] at hint_sum
  have hmul := hint_sum.mul_left (2 * Real.pi)
  have hcosh_diff : Real.cosh z - Real.cosh (z * (1 - 4 * d)) =
      2 * Real.sinh (z * (1 - 2 * d)) * Real.sinh (2 * z * d) := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
    have e1 : Real.exp (z * (1 - 2 * d)) * Real.exp (2 * z * d) = Real.exp z := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (z * (1 - 2 * d)) * Real.exp (-(2 * z * d)) =
        Real.exp (z * (1 - 4 * d)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-(z * (1 - 2 * d))) * Real.exp (2 * z * d) =
        Real.exp (-(z * (1 - 4 * d))) := by
      rw [← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (-(z * (1 - 2 * d))) * Real.exp (-(2 * z * d)) = Real.exp (-z) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp z + Real.exp (-z)) / 2 -
          (Real.exp (z * (1 - 4 * d)) + Real.exp (-(z * (1 - 4 * d)))) / 2
      _ = (Real.exp (z * (1 - 2 * d)) * Real.exp (2 * z * d) +
            Real.exp (-(z * (1 - 2 * d))) * Real.exp (-(2 * z * d)) -
            Real.exp (z * (1 - 2 * d)) * Real.exp (-(2 * z * d)) -
            Real.exp (-(z * (1 - 2 * d))) * Real.exp (2 * z * d)) / 2 := by
          rw [e1, e2, e3, e4]; ring
      _ = 2 * ((Real.exp (z * (1 - 2 * d)) - Real.exp (-(z * (1 - 2 * d)))) / 2) *
            ((Real.exp (2 * z * d) - Real.exp (-(2 * z * d))) / 2) := by ring
  have hval : 2 * Real.pi *
      (Real.pi ^ 2 / (8 * z) *
        ((Real.cosh z - Real.cosh (z * (1 - 4 * d))) / (4 * z * Real.cosh z))) =
      Real.pi ^ 3 / (8 * z ^ 2) *
        (Real.sinh (z * (1 - 2 * d)) * Real.sinh (2 * z * d) / Real.cosh z) := by
    rw [hcosh_diff]
    have hcosh_ne : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    field_simp [hz.ne', hcosh_ne]
    ring
  rw [hval] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hden : ((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hn, hden]

/-- Corollary 4: for $0 \le d \le 1/2$ and $z > 0$,
$\sum_{n=0}^{\infty} \frac{\sin(2\pi(2n+1)d)}{(2n+1)((2n+1)^2 + 4z^2/\pi^2)} =
\frac{\pi^3}{8z^2}\frac{\sinh(z(1 - 2d))\sinh(2zd)}{\cosh z}$. -/
theorem sine_param_series {d z : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (hz : 0 < z) :
    (∑' n : ℕ,
      Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
        (((2 * n + 1 : ℕ) : ℝ) *
          (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2))) =
      Real.pi ^ 3 / (8 * z ^ 2) *
        (Real.sinh (z * (1 - 2 * d)) * Real.sinh (2 * z * d) / Real.cosh z) :=
  (hasSum_sine_param_series hd0 hd1 hz).tsum_eq

/-- Series form of Corollary 5: for $0 \le d \le 1/2$,
$\sum_{n=0}^{\infty} \frac{\sin(2\pi(2n+1)d)}{(2n+1)^3} = \frac{\pi^3(d - 2d^2)}{4}$. -/
theorem hasSum_sine_cube_series {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    HasSum
      (fun n : ℕ ↦
        Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
          ((2 * n + 1 : ℕ) : ℝ) ^ 3)
      (Real.pi ^ 3 * (d - 2 * d ^ 2) / 4) := by
  have hdom : Summable (fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 3) :=
    summable_one_div_odd_pow (by norm_num : 1 < 3)
  let F : ℝ → ℕ → ℝ := fun z n ↦
    Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
      (((2 * n + 1 : ℕ) : ℝ) *
        (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2))
  let G : ℕ → ℝ := fun n ↦
    Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) / ((2 * n + 1 : ℕ) : ℝ) ^ 3
  have hpt : ∀ n : ℕ, Tendsto (fun z : ℝ ↦ F z n) (𝓝[>] 0) (nhds (G n)) := fun n ↦ by
    dsimp [F, G]
    have hden_ne : ((2 * n + 1 : ℕ) : ℝ) *
        (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * (0 : ℝ) ^ 2 / Real.pi ^ 2) ≠ 0 := by positivity
    have hcont : ContinuousAt (fun z : ℝ ↦
        Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
          (((2 * n + 1 : ℕ) : ℝ) *
            (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2))) 0 :=
      ContinuousAt.div continuousAt_const (by fun_prop) hden_ne
    have h0 : Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
        (((2 * n + 1 : ℕ) : ℝ) *
          (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * (0 : ℝ) ^ 2 / Real.pi ^ 2)) =
        Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) / ((2 * n + 1 : ℕ) : ℝ) ^ 3 := by
      ring
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ n : ℕ, ‖F z n‖ ≤ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 3 := by
    refine Filter.Eventually.of_forall fun z n ↦ ?_
    dsimp [F]
    have hn_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
    have hq_pos : 0 < ((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2 := by positivity
    rw [abs_div, abs_of_pos (mul_pos hn_pos hq_pos)]
    calc |Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d)| /
          (((2 * n + 1 : ℕ) : ℝ) *
            (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2))
      _ ≤ 1 / (((2 * n + 1 : ℕ) : ℝ) *
            (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)) :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (mul_pos hn_pos hq_pos).le
      _ ≤ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 3 := by
          rw [show ((2 * n + 1 : ℕ) : ℝ) ^ 3 =
            ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) ^ 2 by ring]
          exact one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (by positivity)) hn_pos.le)
  have htsum_lim := tendsto_tsum_of_dominated_convergence hdom hpt hbound
  have h_id_lim : Tendsto (fun z : ℝ ↦ ∑' n : ℕ, F z n) (𝓝[>] 0)
      (nhds (Real.pi ^ 3 * (d - 2 * d ^ 2) / 4)) := by
    have hd1_deriv : HasDerivAt (fun z : ℝ ↦ Real.sinh (z * (1 - 2 * d))) (1 - 2 * d) 0 := by
      have h1 : HasDerivAt (fun z : ℝ ↦ z * (1 - 2 * d)) (1 - 2 * d) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (1 - 2 * d)
      exact ((Real.hasDerivAt_sinh _).comp 0 h1).congr_deriv (by simp)
    have hd2_deriv : HasDerivAt (fun z : ℝ ↦ Real.sinh (2 * z * d)) (2 * d) 0 := by
      have h1 : HasDerivAt (fun z : ℝ ↦ 2 * z * d) (2 * d) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const d).congr_deriv (by ring)
      exact ((Real.hasDerivAt_sinh _).comp 0 h1).congr_deriv (by simp)
    have hlim1 : Tendsto (fun z : ℝ ↦ Real.sinh (z * (1 - 2 * d)) / z)
        (𝓝[>] 0) (nhds (1 - 2 * d)) := by
      refine (hd1_deriv.tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr fun z ↦ ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hlim2 : Tendsto (fun z : ℝ ↦ Real.sinh (2 * z * d) / z)
        (𝓝[>] 0) (nhds (2 * d)) := by
      refine (hd2_deriv.tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr fun z ↦ ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hcosh_lim : Tendsto Real.cosh (𝓝[>] 0) (nhds 1) := by
      have hc : Tendsto Real.cosh (𝓝 0) (nhds 1) := by
        simpa using (Real.continuous_cosh.continuousAt (x := 0)).tendsto
      exact hc.mono_left nhdsWithin_le_nhds
    have hrhs_lim : Tendsto
        (fun z : ℝ ↦ Real.pi ^ 3 / 8 *
          ((Real.sinh (z * (1 - 2 * d)) / z) * (Real.sinh (2 * z * d) / z) / Real.cosh z))
        (𝓝[>] 0) (nhds (Real.pi ^ 3 * (d - 2 * d ^ 2) / 4)) := by
      have h1 := ((hlim1.mul hlim2).div hcosh_lim one_ne_zero).const_mul (Real.pi ^ 3 / 8)
      convert h1 using 2
      ring
    refine hrhs_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    rw [sine_param_series hd0 hd1 hz]
    have hcosh_ne : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    field_simp [hz.ne', hcosh_ne]
  have htsum_eq : (∑' n : ℕ, G n) = Real.pi ^ 3 * (d - 2 * d ^ 2) / 4 :=
    tendsto_nhds_unique htsum_lim h_id_lim
  rw [← htsum_eq]
  refine (hdom.of_norm_bounded fun n ↦ ?_).hasSum
  dsimp [G]
  rw [abs_div, abs_of_pos (show (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ 3 by positivity)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

/-- Corollary 5: for $0 \le d \le 1/2$,
$\sum_{n=0}^{\infty} \frac{\sin(2\pi(2n+1)d)}{(2n+1)^3} = \frac{\pi^3(d - 2d^2)}{4}$. -/
theorem sine_cube_series {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    (∑' n : ℕ,
      Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
        ((2 * n + 1 : ℕ) : ℝ) ^ 3) =
      Real.pi ^ 3 * (d - 2 * d ^ 2) / 4 :=
  (hasSum_sine_cube_series hd0 hd1).tsum_eq

/-- First identity of Corollary 6: Dirichlet beta value
$\beta(3) = \pi^3 / 32$ as an alternating odd-cube series
$\sum_{n=0}^{\infty} \frac{(-1)^n}{(2n+1)^3} = \frac{\pi^3}{32}$. -/
theorem hasSum_dirichlet_beta_three_series :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ 3) (Real.pi ^ 3 / 32) := by
  have h := hasSum_sine_cube_series
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  have hval : Real.pi ^ 3 * (1 / 4 - 2 * (1 / 4 : ℝ) ^ 2) / 4 = Real.pi ^ 3 / 32 := by ring
  rw [hval] at h
  refine h.congr_fun fun n ↦ ?_
  have hsin : Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * (1 / 4)) = (-1 : ℝ) ^ n := by
    have harg : 2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * (1 / 4) =
        Real.pi / 2 + (n : ℝ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
    ring
  rw [hsin]

/-- Identification of the first sum in Corollary 6 with `DirichletBeta.dirichletBeta 3`:
$\mathrm{Re}\,\beta(3) = \frac{\pi^3}{32}$. -/
theorem dirichletBeta_three_re :
    (DirichletBeta.dirichletBeta 3).re = Real.pi ^ 3 / 32 := by
  have h1 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ (3 : ℝ))
      (DirichletBeta.dirichletBeta 3).re :=
    DirichletBeta.hasSum_dirichletBeta_real (by norm_num : (1 : ℝ) < 3)
  have h2 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ (3 : ℝ))
      (Real.pi ^ 3 / 32) := by
    refine hasSum_dirichlet_beta_three_series.congr_fun fun n ↦ ?_
    push_cast
    norm_num
  exact h1.unique h2

/-- Second identity of Corollary 6: odd Dirichlet $L$-value at $s = 3$
modulo $6$ obtained by evaluating Corollary 5 at $d = 1/6$:
$\sum_{n=0}^{\infty} \frac{\sin(\pi(2n+1)/3) \cdot (2 / \sqrt{3})}{(2n+1)^3} =
\frac{\pi^3}{18\sqrt{3}}$. -/
theorem hasSum_dirichlet_L_mod6_three :
    HasSum
      (fun n : ℕ ↦
        (if (2 * n + 1) % 6 = 1 then (1 : ℝ)
         else if (2 * n + 1) % 6 = 5 then -1
         else 0) / ((2 * n + 1 : ℕ) : ℝ) ^ 3)
      (Real.pi ^ 3 / (18 * Real.sqrt 3)) := by
  have h := hasSum_sine_cube_series (by norm_num : (0 : ℝ) ≤ 1 / 6)
    (by norm_num : (1 / 6 : ℝ) ≤ 1 / 2)
  have hval : Real.pi ^ 3 * (1 / 6 - 2 * (1 / 6 : ℝ) ^ 2) / 4 = Real.pi ^ 3 / 36 := by ring
  rw [hval] at h
  have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hmul := h.mul_left (2 / Real.sqrt 3)
  have hrhs : 2 / Real.sqrt 3 * (Real.pi ^ 3 / 36) = Real.pi ^ 3 / (18 * Real.sqrt 3) := by
    field_simp [hsqrt]
    ring
  rw [hrhs] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  have hsin : Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * (1 / 6)) =
      (if (2 * n + 1) % 6 = 1 then (1 : ℝ)
       else if (2 * n + 1) % 6 = 5 then -1
       else 0) * (Real.sqrt 3 / 2) := by
    have hmod_r : ((2 * n + 1 : ℕ) : ℝ) =
        6 * (((2 * n + 1) / 6 : ℕ) : ℝ) + (((2 * n + 1) % 6 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (2 * n + 1) 6).symm
    have hrem : (2 * n + 1) % 6 = 1 ∨ (2 * n + 1) % 6 = 3 ∨ (2 * n + 1) % 6 = 5 := by omega
    have harg : 2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * (1 / 6) =
        Real.pi * (((2 * n + 1) % 6 : ℕ) : ℝ) / 3 +
        ((((2 * n + 1) / 6 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hmod_r, Int.cast_natCast]
      ring
    rw [harg, Real.sin_add_int_mul_two_pi]
    rcases hrem with h1 | h3 | h5
    · rw [h1]
      norm_num [Real.sin_pi_div_three]
    · rw [h3]
      norm_num [Real.sin_pi]
    · rw [h5]
      have hite :
          (if (5 : ℕ) = 1 then (1 : ℝ) else if (5 : ℕ) = 5 then -1 else 0) = -1 := by
        norm_num
      have hpi5 : Real.pi * ((5 : ℕ) : ℝ) / 3 = 2 * Real.pi - Real.pi / 3 := by norm_num; ring
      rw [hite, hpi5, Real.sin_two_pi_sub, Real.sin_pi_div_three]
      ring
  rw [hsin]
  field_simp [hsqrt]

/-- Third identity of Corollary 6: odd primitive Dirichlet $L$-value at $s = 3$
modulo $8$ obtained by evaluating Corollary 5 at $d = 1/8$:
$\sum_{n=0}^{\infty} \frac{\chi_8(2n+1)}{(2n+1)^3} = \frac{3\pi^3}{64\sqrt{2}}$. -/
theorem hasSum_dirichlet_L_mod8_three :
    HasSum
      (fun n : ℕ ↦
        (if (2 * n + 1) % 8 = 1 ∨ (2 * n + 1) % 8 = 3 then (1 : ℝ) else -1) /
          ((2 * n + 1 : ℕ) : ℝ) ^ 3)
      (3 * Real.pi ^ 3 / (64 * Real.sqrt 2)) := by
  have h := hasSum_sine_cube_series (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)
  have hval : Real.pi ^ 3 * (1 / 8 - 2 * (1 / 8 : ℝ) ^ 2) / 4 = 3 * Real.pi ^ 3 / 128 := by ring
  rw [hval] at h
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hmul := h.mul_left (2 / Real.sqrt 2)
  have hrhs : 2 / Real.sqrt 2 * (3 * Real.pi ^ 3 / 128) =
      3 * Real.pi ^ 3 / (64 * Real.sqrt 2) := by
    field_simp [hsqrt]
    ring
  rw [hrhs] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  have hsin : Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * (1 / 8)) =
      (if (2 * n + 1) % 8 = 1 ∨ (2 * n + 1) % 8 = 3 then (1 : ℝ) else -1) *
        (Real.sqrt 2 / 2) := by
    have hmod_r : ((2 * n + 1 : ℕ) : ℝ) =
        8 * (((2 * n + 1) / 8 : ℕ) : ℝ) + (((2 * n + 1) % 8 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (2 * n + 1) 8).symm
    have hrem : (2 * n + 1) % 8 = 1 ∨ (2 * n + 1) % 8 = 3 ∨
        (2 * n + 1) % 8 = 5 ∨ (2 * n + 1) % 8 = 7 := by omega
    have harg : 2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * (1 / 8) =
        Real.pi * (((2 * n + 1) % 8 : ℕ) : ℝ) / 4 +
        ((((2 * n + 1) / 8 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hmod_r, Int.cast_natCast]
      ring
    rw [harg, Real.sin_add_int_mul_two_pi]
    rcases hrem with h1 | h3 | h5 | h7
    · rw [h1]
      norm_num [Real.sin_pi_div_four]
    · rw [h3]
      have hite : (if (3 : ℕ) = 1 ∨ (3 : ℕ) = 3 then (1 : ℝ) else -1) = 1 := by norm_num
      have hpi3 : Real.pi * ((3 : ℕ) : ℝ) / 4 = Real.pi - Real.pi / 4 := by norm_num; ring
      rw [hite, hpi3, Real.sin_pi_sub, Real.sin_pi_div_four, one_mul]
    · rw [h5]
      have hite : (if (5 : ℕ) = 1 ∨ (5 : ℕ) = 3 then (1 : ℝ) else -1) = -1 := by norm_num
      have hpi5 : Real.pi * ((5 : ℕ) : ℝ) / 4 = Real.pi / 4 + Real.pi := by norm_num; ring
      rw [hite, hpi5, Real.sin_add_pi, Real.sin_pi_div_four]
      ring
    · rw [h7]
      have hite : (if (7 : ℕ) = 1 ∨ (7 : ℕ) = 3 then (1 : ℝ) else -1) = -1 := by norm_num
      have hpi7 : Real.pi * ((7 : ℕ) : ℝ) / 4 = 2 * Real.pi - Real.pi / 4 := by norm_num; ring
      rw [hite, hpi7, Real.sin_two_pi_sub, Real.sin_pi_div_four]
      ring
  rw [hsin]
  field_simp [hsqrt]

private def oddCharMod6UnitHom : (ZMod 6)ˣ →* ℤˣ where
  toFun u := if u.val = 1 then 1 else -1
  map_one' := by decide
  map_mul' := by decide

/-- The unique odd Dirichlet character modulo $6$ valued in $\mathbb{C}$ (induced from the
primitive quadratic character modulo $3$), taking $+1$ at $1 \pmod 6$, $-1$ at $5 \pmod 6$, and
$0$ on integers not coprime to $6$. -/
noncomputable def oddCharMod6 : DirichletCharacter ℂ 6 :=
  (MulChar.ofUnitHom oddCharMod6UnitHom).ringHomComp (Int.castRingHom ℂ)

/-- Value of `oddCharMod6` at $1 \in \mathbb{Z}/6\mathbb{Z}$. -/
theorem oddCharMod6_one : oddCharMod6 1 = 1 := by
  change (((MulChar.ofUnitHom oddCharMod6UnitHom) ((1 : (ZMod 6)ˣ) : ZMod 6) : ℤ) : ℂ) = 1
  rw [MulChar.ofUnitHom_coe, show oddCharMod6UnitHom 1 = 1 from by decide]
  norm_num

/-- Value of `oddCharMod6` at $5 \in \mathbb{Z}/6\mathbb{Z}$. -/
theorem oddCharMod6_five : oddCharMod6 5 = -1 := by
  have hu5 : (5 : ZMod 6) = ((-1 : (ZMod 6)ˣ) : ZMod 6) := by decide
  change (((MulChar.ofUnitHom oddCharMod6UnitHom) (5 : ZMod 6) : ℤ) : ℂ) = -1
  rw [hu5, MulChar.ofUnitHom_coe, show oddCharMod6UnitHom (-1) = -1 from by decide]
  norm_num

/-- The Dirichlet character `oddCharMod6` is odd (`oddCharMod6 (-1) = -1`). -/
theorem oddCharMod6_odd : oddCharMod6.Odd := by
  rw [DirichletCharacter.Odd]
  have hm1 : (-1 : ZMod 6) = 5 := by decide
  rw [hm1, oddCharMod6_five]

private lemma oddCharMod6_apply_natCast (n : ℕ) :
    oddCharMod6 ((n : ℕ) : ZMod 6) =
      if n % 6 = 1 then 1 else if n % 6 = 5 then -1 else 0 := by
  have hmod : ((n : ℕ) : ZMod 6) = (((n % 6 : ℕ) : ZMod 6)) :=
    (ZMod.natCast_mod n 6).symm
  rw [hmod]
  have hlt : n % 6 < 6 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 6
  · change (((MulChar.ofUnitHom oddCharMod6UnitHom) (0 : ZMod 6) : ℤ) : ℂ) = _
    rw [MulChar.map_nonunit _ (by decide)]; norm_num
  · simp [oddCharMod6_one]
  · change (((MulChar.ofUnitHom oddCharMod6UnitHom) (2 : ZMod 6) : ℤ) : ℂ) = _
    rw [MulChar.map_nonunit _ (by decide)]; norm_num
  · change (((MulChar.ofUnitHom oddCharMod6UnitHom) (3 : ZMod 6) : ℤ) : ℂ) = _
    rw [MulChar.map_nonunit _ (by decide)]; norm_num
  · change (((MulChar.ofUnitHom oddCharMod6UnitHom) (4 : ZMod 6) : ℤ) : ℂ) = _
    rw [MulChar.map_nonunit _ (by decide)]; norm_num
  · simp [oddCharMod6_five]

/-- Identification of the second sum in Corollary 6 with the Dirichlet
$L$-function of `oddCharMod6` at $s = 3$:
$L(3, \chi_{6,\mathrm{odd}}) = \frac{\pi^3}{18\sqrt{3}}$. -/
theorem dirichlet_L_mod6_three :
    DirichletCharacter.LFunction oddCharMod6 3 =
      ((Real.pi ^ 3 / (18 * Real.sqrt 3) : ℝ) : ℂ) := by
  rw [DirichletCharacter.LFunction_eq_LSeries oddCharMod6 (by norm_num : 1 < (3 : ℂ).re)]
  have hL : HasSum (LSeries.term (oddCharMod6 ·) 3) (LSeries (oddCharMod6 ·) 3) :=
    (oddCharMod6.LSeriesSummable_of_one_lt_re (by norm_num : 1 < (3 : ℂ).re)).LSeriesHasSum
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b hab ↦ by
    dsimp at hab; omega
  have hsupp : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ ↦ 2 * n + 1) →
      LSeries.term (oddCharMod6 ·) 3 m = 0 := by
    intro m hm
    have heven : m % 2 = 0 := by
      by_contra hodd
      refine hm ⟨m / 2, ?_⟩
      dsimp only; omega
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [LSeries.term_of_ne_zero hm0, oddCharMod6_apply_natCast]
      have h6 : m % 6 ≠ 1 ∧ m % 6 ≠ 5 := by omega
      rw [ite_eq_right h6.1, ite_eq_right h6.2, zero_div]
  have hcomp := (hinj.hasSum_iff hsupp).mpr hL
  have hreal := Complex.ofRealCLM.hasSum hasSum_dirichlet_L_mod6_three
  refine hcomp.unique (hreal.congr_fun fun n ↦ ?_)
  dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero (2 * n)), oddCharMod6_apply_natCast]
  split_ifs <;> simp

/-- The odd primitive quadratic Dirichlet character modulo $8$ valued in $\mathbb{C}$
(corresponding to the fundamental discriminant $-8$), obtained from `ZMod.χ₈'`. -/
def oddCharMod8 : DirichletCharacter ℂ 8 :=
  ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ)

/-- Definitional formula for `oddCharMod8` via `ZMod.χ₈'`. -/
theorem oddCharMod8_def : oddCharMod8 = ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ) := by
  unfold oddCharMod8
  rfl

/-- The Dirichlet character `oddCharMod8` is odd (`oddCharMod8 (-1) = -1`). -/
theorem oddCharMod8_odd : oddCharMod8.Odd := by
  rw [DirichletCharacter.Odd]
  change ((ZMod.χ₈' (-1 : ZMod 8) : ℤ) : ℂ) = -1
  rw [show ZMod.χ₈' (-1 : ZMod 8) = -1 from by decide]
  norm_num

/-- The Dirichlet character `oddCharMod8` is primitive of conductor $8$. -/
theorem oddCharMod8_isPrimitive : oddCharMod8.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : oddCharMod8.conductor ∣ 8 := oddCharMod8.conductor_dvd_level
  by_contra hne
  have h4 : oddCharMod8.conductor ∣ 4 := by
    have hle : oddCharMod8.conductor ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases h : oddCharMod8.conductor <;> simp_all
  have hfac : oddCharMod8.FactorsThrough 4 :=
    DirichletCharacter.FactorsThrough.mono oddCharMod8 oddCharMod8.factorsThrough_conductor h4
      (by decide : 4 ∣ 8)
  obtain ⟨ψ, hψ⟩ := hfac.existsUnique
  have h3 : oddCharMod8 (3 : ℤ) = ψ (3 : ℤ) := by
    rw [hψ.1, DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (by decide : 4 ∣ 8)
      (by decide : IsCoprime (3 : ℤ) 8)]
  have h7 : oddCharMod8 (7 : ℤ) = ψ (7 : ℤ) := by
    rw [hψ.1, DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (by decide : 4 ∣ 8)
      (by decide : IsCoprime (7 : ℤ) 8)]
  have hmod4 : ((7 : ℤ) : ZMod 4) = ((3 : ℤ) : ZMod 4) := by decide
  have h3v : oddCharMod8 (3 : ℤ) = 1 := by
    change ((ZMod.χ₈' ((3 : ℤ) : ZMod 8) : ℤ) : ℂ) = 1
    rw [show ZMod.χ₈' ((3 : ℤ) : ZMod 8) = 1 from by decide]
    norm_num
  have h7v : oddCharMod8 (7 : ℤ) = -1 := by
    change ((ZMod.χ₈' ((7 : ℤ) : ZMod 8) : ℤ) : ℂ) = -1
    rw [show ZMod.χ₈' ((7 : ℤ) : ZMod 8) = -1 from by decide]
    norm_num
  rw [h3, ← hmod4, ← h7, h7v] at h3v
  norm_num at h3v

private lemma oddCharMod8_apply_natCast (n : ℕ) :
    oddCharMod8 ((n : ℕ) : ZMod 8) =
      if n % 2 = 0 then 0
      else if n % 8 = 1 ∨ n % 8 = 3 then 1
      else -1 := by
  have hmod : ((n : ℕ) : ZMod 8) = (((n % 8 : ℕ) : ZMod 8)) :=
    (ZMod.natCast_mod n 8).symm
  rw [hmod]
  change ((ZMod.χ₈' (((n % 8 : ℕ) : ZMod 8)) : ℤ) : ℂ) = _
  have hlt : n % 8 < 8 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 8
  · rw [ite_eq_left (by omega : n % 2 = 0),
      show ZMod.χ₈' (((0 : ℕ) : ZMod 8)) = 0 from by decide]
    norm_num
  · rw [ite_eq_right (by omega : n % 2 ≠ 0),
      show ZMod.χ₈' (((1 : ℕ) : ZMod 8)) = 1 from by decide]
    norm_num
  · rw [ite_eq_left (by omega : n % 2 = 0),
      show ZMod.χ₈' (((2 : ℕ) : ZMod 8)) = 0 from by decide]
    norm_num
  · rw [ite_eq_right (by omega : n % 2 ≠ 0),
      show ZMod.χ₈' (((3 : ℕ) : ZMod 8)) = 1 from by decide]
    norm_num
  · rw [ite_eq_left (by omega : n % 2 = 0),
      show ZMod.χ₈' (((4 : ℕ) : ZMod 8)) = 0 from by decide]
    norm_num
  · rw [ite_eq_right (by omega : n % 2 ≠ 0),
      show ZMod.χ₈' (((5 : ℕ) : ZMod 8)) = -1 from by decide]
    norm_num
  · rw [ite_eq_left (by omega : n % 2 = 0),
      show ZMod.χ₈' (((6 : ℕ) : ZMod 8)) = 0 from by decide]
    norm_num
  · rw [ite_eq_right (by omega : n % 2 ≠ 0),
      show ZMod.χ₈' (((7 : ℕ) : ZMod 8)) = -1 from by decide]
    norm_num

/-- Identification of the third sum in Corollary 6 with the Dirichlet
$L$-function of the odd primitive character `oddCharMod8` at $s = 3$:
$L(3, \chi_8) = \frac{3\pi^3}{64\sqrt{2}}$. -/
theorem dirichlet_L_mod8_three :
    DirichletCharacter.LFunction oddCharMod8 3 =
      ((3 * Real.pi ^ 3 / (64 * Real.sqrt 2) : ℝ) : ℂ) := by
  rw [DirichletCharacter.LFunction_eq_LSeries oddCharMod8 (by norm_num : 1 < (3 : ℂ).re)]
  have hL : HasSum (LSeries.term (oddCharMod8 ·) 3) (LSeries (oddCharMod8 ·) 3) :=
    (oddCharMod8.LSeriesSummable_of_one_lt_re (by norm_num : 1 < (3 : ℂ).re)).LSeriesHasSum
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b hab ↦ by
    dsimp at hab; omega
  have hsupp : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ ↦ 2 * n + 1) →
      LSeries.term (oddCharMod8 ·) 3 m = 0 := by
    intro m hm
    have heven : m % 2 = 0 := by
      by_contra hodd
      refine hm ⟨m / 2, ?_⟩
      dsimp only; omega
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [LSeries.term_of_ne_zero hm0, oddCharMod8_apply_natCast, ite_eq_left heven, zero_div]
  have hcomp := (hinj.hasSum_iff hsupp).mpr hL
  have hreal := Complex.ofRealCLM.hasSum hasSum_dirichlet_L_mod8_three
  refine hcomp.unique (hreal.congr_fun fun n ↦ ?_)
  dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero (2 * n)), oddCharMod8_apply_natCast]
  have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
  rw [ite_eq_right hodd]
  split_ifs <;> simp

/-- Series form of Corollary 7: for $0 \le d \le 1/2$,
$\sum_{n=0}^{\infty} \frac{\cos(2\pi(2n+1)d)}{(2n+1)^4} =
\pi^4\left(\frac{1}{96} - \frac{d^2}{4} + \frac{d^3}{3}\right)$. -/
theorem hasSum_cosine_fourth_series {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    HasSum
      (fun n : ℕ ↦
        Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
          ((2 * n + 1 : ℕ) : ℝ) ^ 4)
      (Real.pi ^ 4 * (1 / 96 - d ^ 2 / 4 + d ^ 3 / 3)) := by
  let f : ℕ → ℝ → ℝ := fun n x ↦
    Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * x) / ((2 * n + 1 : ℕ) : ℝ) ^ 3
  let B : ℕ → ℝ := fun n ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 3
  have hB_sum : Summable B := summable_one_div_odd_pow (by norm_num : 1 < 3)
  have hf_bound : ∀ n : ℕ, ∀ x ∈ uIcc d (1 / 4 : ℝ), ‖f n x‖ ≤ B n := fun n x _ ↦ by
    dsimp [f, B]
    rw [abs_div, abs_of_pos (show (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ 3 by positivity)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have hint_sum := hasSum_intervalIntegral_of_norm_le (u := d) (v := 1 / 4)
    (fun n ↦ by dsimp [f]; fun_prop) (fun _ ↦ by positivity) hB_sum hf_bound
  have hterm_val : ∀ n : ℕ, (∫ x in d..(1 / 4 : ℝ), f n x) =
      Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
        (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) ^ 4) := fun n ↦ by
    dsimp [f]
    set c : ℝ := 2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ)
    set D : ℝ := ((2 * n + 1 : ℕ) : ℝ) ^ 3
    have hc : c ≠ 0 := by dsimp [c]; positivity
    have hD : D ≠ 0 := by dsimp [D]; positivity
    have hd : ∀ x ∈ uIcc d (1 / 4 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -Real.cos (c * t) / (c * D)) (Real.sin (c * x) / D) x :=
      fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x :=
        ((hasDerivAt_id' x).const_mul c).congr_deriv (mul_one c)
      exact (((Real.hasDerivAt_cos (c * x)).comp x h1).neg.div_const (c * D)).congr_deriv
        (by field_simp [hc, hD])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hcos_quarter : Real.cos (c * (1 / 4 : ℝ)) = 0 := by
      have harg : c * (1 / 4 : ℝ) = Real.pi / 2 + (n : ℝ) * Real.pi := by
        dsimp [c]; push_cast; ring
      rw [harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two]
      ring
    rw [hcos_quarter, neg_zero, zero_div, zero_sub, neg_div, neg_neg]
    dsimp [c, D]
    ring
  have hrhs_eq : (∫ x in d..(1 / 4 : ℝ), ∑' n : ℕ, f n x) =
      Real.pi ^ 3 / 4 *
        ((1 / 4) ^ 2 / 2 - 2 * (1 / 4 : ℝ) ^ 3 / 3 - (d ^ 2 / 2 - 2 * d ^ 3 / 3)) := by
    have hcongr : (∫ x in d..(1 / 4 : ℝ), ∑' n : ℕ, f n x) =
        ∫ x in d..(1 / 4 : ℝ), Real.pi ^ 3 * (x - 2 * x ^ 2) / 4 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      have hx0 : 0 ≤ x := by
        rw [Set.mem_uIcc] at hx
        rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hx1 : x ≤ 1 / 2 := by
        rw [Set.mem_uIcc] at hx
        rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      exact sine_cube_series hx0 hx1
    rw [hcongr]
    have hd : ∀ x ∈ uIcc d (1 / 4 : ℝ),
        HasDerivAt (fun t : ℝ ↦ Real.pi ^ 3 / 4 * (t ^ 2 / 2 - 2 * t ^ 3 / 3))
          (Real.pi ^ 3 * (x - 2 * x ^ 2) / 4) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - 2 * t ^ 3 / 3) (x - 2 * x ^ 2) x := by
        have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
        have hp3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := hasDerivAt_pow 3 x
        exact ((hp2.div_const 2).sub ((hp3.const_mul 2).div_const 3)).congr_deriv (by ring)
      exact (h1.const_mul (Real.pi ^ 3 / 4)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  simp_rw [hterm_val] at hint_sum
  rw [hrhs_eq] at hint_sum
  have hmul := hint_sum.mul_left (2 * Real.pi)
  have hval : 2 * Real.pi *
      (Real.pi ^ 3 / 4 *
        ((1 / 4) ^ 2 / 2 - 2 * (1 / 4 : ℝ) ^ 3 / 3 - (d ^ 2 / 2 - 2 * d ^ 3 / 3))) =
      Real.pi ^ 4 * (1 / 96 - d ^ 2 / 4 + d ^ 3 / 3) := by
    ring
  rw [hval] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn : ((2 * n + 1 : ℕ) : ℝ) ^ 4 ≠ 0 := by positivity
  field_simp [hpi, hn]

/-- Corollary 7: for $0 \le d \le 1/2$,
$\sum_{n=0}^{\infty} \frac{\cos(2\pi(2n+1)d)}{(2n+1)^4} =
\pi^4\left(\frac{1}{96} - \frac{d^2}{4} + \frac{d^3}{3}\right)$. -/
theorem cosine_fourth_series {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    (∑' n : ℕ,
      Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
        ((2 * n + 1 : ℕ) : ℝ) ^ 4) =
      Real.pi ^ 4 * (1 / 96 - d ^ 2 / 4 + d ^ 3 / 3) :=
  (hasSum_cosine_fourth_series hd0 hd1).tsum_eq

/-- Odd fourth-power reciprocal sum $\sum_{n=0}^{\infty} \frac{1}{(2n+1)^4} = \frac{\pi^4}{96}$. -/
theorem hasSum_odd_fourth_recip :
    HasSum (fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 4) (Real.pi ^ 4 / 96) := by
  convert hasSum_cosine_fourth_series le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
  · ext n; simp
  · ring

private lemma sum_range_two_mul_real (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), f k =
      ∑ k ∈ Finset.range N, f (2 * k) + ∑ k ∈ Finset.range N, f (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Equation `\label{eq:zeta4}`: $\zeta(4) = \sum_{n=1}^{\infty} \frac{1}{n^4} = \frac{\pi^4}{90}$,
deduced from `hasSum_odd_fourth_recip` by splitting into even and odd indices. -/
theorem hasSum_zeta_four_series :
    HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) (Real.pi ^ 4 / 90) := by
  have hodd := hasSum_odd_fourth_recip
  have hsumm : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 4)
  have heven :
      HasSum (fun n : ℕ ↦ 1 / ((2 * n : ℕ) : ℝ) ^ 4) ((∑' n : ℕ, 1 / (n : ℝ) ^ 4) / 16) := by
    have h1 := hsumm.hasSum.mul_left (1 / 16 : ℝ)
    rw [one_div_mul_eq_div] at h1
    refine h1.congr_fun fun n ↦ ?_
    push_cast
    ring
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlim_all : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), 1 / (k : ℝ) ^ 4)
      atTop (nhds (∑' n : ℕ, 1 / (n : ℝ) ^ 4)) :=
    hsumm.hasSum.tendsto_sum_nat.comp h2N
  have hlim_split : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), 1 / (k : ℝ) ^ 4)
      atTop (nhds ((∑' n : ℕ, 1 / (n : ℝ) ^ 4) / 16 + Real.pi ^ 4 / 96)) := by
    simp_rw [sum_range_two_mul_real]
    exact heven.tendsto_sum_nat.add hodd.tendsto_sum_nat
  have heq : (∑' n : ℕ, 1 / (n : ℝ) ^ 4) =
      (∑' n : ℕ, 1 / (n : ℝ) ^ 4) / 16 + Real.pi ^ 4 / 96 :=
    tendsto_nhds_unique hlim_all hlim_split
  have hval : (∑' n : ℕ, 1 / (n : ℝ) ^ 4) = Real.pi ^ 4 / 90 := by linarith
  rw [← hval]
  exact hsumm.hasSum

/-- Equation `\label{eq:zeta4}`: $\sum_{n=0}^{\infty} \frac{1}{n^4} = \frac{\pi^4}{90}$. -/
theorem zeta_four_sum :
    (∑' n : ℕ, 1 / (n : ℝ) ^ 4) = Real.pi ^ 4 / 90 :=
  hasSum_zeta_four_series.tsum_eq

end RungsThreeAndFour

section PolynomialLadderAndZeta2k

private noncomputable def ratPolyIntegral (P : ℚ[X]) : ℚ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    Polynomial.monomial (i + 1) (P.coeff i / ((i + 1 : ℕ) : ℚ))

private lemma ratPolyIntegral_natDegree_le (P : ℚ[X]) :
    (ratPolyIntegral P).natDegree ≤ P.natDegree + 1 := by
  unfold ratPolyIntegral
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
  have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

private lemma hasDerivAt_aeval_ratPolyIntegral (P : ℚ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Polynomial.aeval t (ratPolyIntegral P))
      (Polynomial.aeval x P) x := by
  have heq : (fun t : ℝ ↦ Polynomial.aeval t (ratPolyIntegral P)) =
      (fun t : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
        ((P.coeff i / ((i + 1 : ℕ) : ℚ) : ℚ) : ℝ) * t ^ (i + 1)) := by
    ext t
    unfold ratPolyIntegral
    simp [map_sum, Polynomial.aeval_monomial]
  rw [heq]
  have hterm : ∀ i ∈ Finset.range (P.natDegree + 1),
      HasDerivAt (fun t : ℝ ↦ ((P.coeff i / ((i + 1 : ℕ) : ℚ) : ℚ) : ℝ) * t ^ (i + 1))
        ((P.coeff i : ℝ) * x ^ i) x := fun i _ ↦ by
    have hp := hasDerivAt_pow (i + 1) x
    have hi_ne : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    refine (hp.const_mul ((P.coeff i / ((i + 1 : ℕ) : ℚ) : ℚ) : ℝ)).congr_deriv ?_
    push_cast
    field_simp [hi_ne]
  have hsum := HasDerivAt.fun_sum fun i hi ↦ hterm i hi
  convert hsum using 1
  rw [Polynomial.aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Algebra.smul_def]

private lemma intervalIntegral_aeval_ratPoly (P : ℚ[X]) (u v : ℝ) :
    (∫ x in u..v, Polynomial.aeval x P) =
      Polynomial.aeval v (ratPolyIntegral P) - Polynomial.aeval u (ratPolyIntegral P) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_aeval_ratPolyIntegral P x)
    (Continuous.intervalIntegrable ?_ u v)
  have heq : (fun x : ℝ ↦ Polynomial.aeval x P) =
      (fun x : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * x ^ i) := by
    ext x
    rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Algebra.smul_def]
  rw [heq]
  fun_prop

/-- Even-step polynomial integration operator $P \mapsto 2 \int_0^X P(t)\,dt$. -/
noncomputable def ladderStepEven (P : ℚ[X]) : ℚ[X] :=
  (2 : ℚ) • ratPolyIntegral P

/-- Odd-step polynomial integration operator $P \mapsto 2 \int_X^{1/4} P(t)\,dt$. -/
noncomputable def ladderStepOdd (P : ℚ[X]) : ℚ[X] :=
  Polynomial.C (2 * (ratPolyIntegral P).eval (1 / 4 : ℚ)) - (2 : ℚ) • ratPolyIntegral P

private noncomputable def ladderPair : ℕ → ℚ[X] × ℚ[X]
  | 0 => (Polynomial.C (1 / 8 : ℚ) - Polynomial.C (1 / 2 : ℚ) * Polynomial.X,
      ladderStepEven (Polynomial.C (1 / 8 : ℚ) - Polynomial.C (1 / 2 : ℚ) * Polynomial.X))
  | k + 1 =>
      let qOdd := ladderStepOdd (ladderPair k).2
      (qOdd, ladderStepEven qOdd)

/-- Recursive rational polynomials $Q_m \in \mathbb{Q}[X]$ ($m \ge 1$) of Theorem 8, with $Q_0 = 0$,
$Q_1(d) = \frac{1 - 4d}{8}$, $Q_{2m}(d) = \int_0^d 2 Q_{2m-1}(x)\,dx$, and
$Q_{2m+1}(d) = \int_d^{1/4} 2 Q_{2m}(x)\,dx$. -/
noncomputable def ladderPoly (m : ℕ) : ℚ[X] :=
  if m = 0 then 0
  else if m % 2 = 1 then (ladderPair (m / 2)).1
  else (ladderPair (m / 2 - 1)).2

/-- Base value $Q_0 = 0$. -/
theorem ladderPoly_zero : ladderPoly 0 = 0 := by
  simp [ladderPoly]

/-- Base polynomial $Q_1(X) = \frac{1}{8} - \frac{1}{2}X$. -/
theorem ladderPoly_one :
    ladderPoly 1 = Polynomial.C (1 / 8 : ℚ) - Polynomial.C (1 / 2 : ℚ) * Polynomial.X := by
  simp [ladderPoly, ladderPair]

/-- Evaluation of $Q_1$ at $d \in \mathbb{R}$: $Q_1(d) = \frac{1 - 4d}{8}$. -/
theorem aeval_ladderPoly_one (d : ℝ) :
    Polynomial.aeval d (ladderPoly 1) = (1 - 4 * d) / 8 := by
  rw [ladderPoly_one]
  simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat]
  ring

/-- Even-step polynomial identity $Q_{2m} = 2 \int_0^X Q_{2m-1}(t)\,dt$ for $m \ge 1$. -/
theorem ladderPoly_two_mul {m : ℕ} (hm : 1 ≤ m) :
    ladderPoly (2 * m) = ladderStepEven (ladderPoly (2 * m - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : 2 * (k + 1) ≠ 0 := by omega
  have h2 : (2 * (k + 1)) % 2 ≠ 1 := by omega
  have h3 : (2 * (k + 1)) / 2 - 1 = k := by omega
  have h4 : 2 * (k + 1) - 1 ≠ 0 := by omega
  have h5 : (2 * (k + 1) - 1) % 2 = 1 := by omega
  have h6 : (2 * (k + 1) - 1) / 2 = k := by omega
  unfold ladderPoly
  rw [ite_eq_right h1, ite_eq_right h2, h3, ite_eq_right h4, ite_eq_left h5, h6]
  cases k <;> rfl

/-- Odd-step polynomial identity $Q_{2m+1} = 2 \int_X^{1/4} Q_{2m}(t)\,dt$ for $m \ge 1$. -/
theorem ladderPoly_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) :
    ladderPoly (2 * m + 1) = ladderStepOdd (ladderPoly (2 * m)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : 2 * (k + 1) + 1 ≠ 0 := by omega
  have h2 : (2 * (k + 1) + 1) % 2 = 1 := by omega
  have h3 : (2 * (k + 1) + 1) / 2 = k + 1 := by omega
  have h4 : 2 * (k + 1) ≠ 0 := by omega
  have h5 : (2 * (k + 1)) % 2 ≠ 1 := by omega
  have h6 : (2 * (k + 1)) / 2 - 1 = k := by omega
  unfold ladderPoly
  rw [ite_eq_right h1, ite_eq_left h2, h3, ite_eq_right h4, ite_eq_right h5, h6]
  rfl

/-- Integral recurrence `\label{eq:qdef2k}`: for $m \ge 1$ and $d \in \mathbb{R}$,
$Q_{2m}(d) = \int_0^d 2 Q_{2m-1}(x)\,dx$. -/
theorem aeval_ladderPoly_two_mul {m : ℕ} (hm : 1 ≤ m) (d : ℝ) :
    Polynomial.aeval d (ladderPoly (2 * m)) =
      ∫ x in (0 : ℝ)..d, 2 * Polynomial.aeval x (ladderPoly (2 * m - 1)) := by
  rw [ladderPoly_two_mul hm, ladderStepEven, intervalIntegral.integral_const_mul,
    intervalIntegral_aeval_ratPoly]
  have h0 : Polynomial.aeval (0 : ℝ) (ratPolyIntegral (ladderPoly (2 * m - 1))) = 0 := by
    unfold ratPolyIntegral
    simp [map_sum, Polynomial.aeval_monomial]
  rw [h0, sub_zero]
  simp [Algebra.smul_def]

/-- Integral recurrence `\label{eq:qdef2kp1}`: for $m \ge 1$ and $d \in \mathbb{R}$,
$Q_{2m+1}(d) = \int_d^{1/4} 2 Q_{2m}(x)\,dx$. -/
theorem aeval_ladderPoly_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) (d : ℝ) :
    Polynomial.aeval d (ladderPoly (2 * m + 1)) =
      ∫ x in d..(1 / 4 : ℝ), 2 * Polynomial.aeval x (ladderPoly (2 * m)) := by
  rw [ladderPoly_two_mul_add_one hm, ladderStepOdd, intervalIntegral.integral_const_mul,
    intervalIntegral_aeval_ratPoly]
  have h14 : (1 / 4 : ℝ) = (Rat.castHom ℝ) (1 / 4 : ℚ) := by norm_num
  have hq : Polynomial.aeval (1 / 4 : ℝ) (ratPolyIntegral (ladderPoly (2 * m))) =
      Rat.cast (Polynomial.eval (1 / 4 : ℚ) (ratPolyIntegral (ladderPoly (2 * m)))) := by
    rw [h14, Polynomial.aeval_def]
    change Polynomial.eval₂ (Rat.castHom ℝ) ((Rat.castHom ℝ) (1 / 4 : ℚ))
        (ratPolyIntegral (ladderPoly (2 * m))) =
      (Rat.castHom ℝ) (Polynomial.eval₂ (RingHom.id ℚ) (1 / 4 : ℚ)
        (ratPolyIntegral (ladderPoly (2 * m))))
    rw [Polynomial.hom_eval₂]
    rfl
  rw [hq]
  simp [Algebra.smul_def]
  ring

/-- Degree bound of Theorem 8: for every $m \ge 1$, the rational polynomial $Q_m$ has
degree at most $m$. -/
theorem ladderPoly_natDegree_le : ∀ m : ℕ, 1 ≤ m → (ladderPoly m).natDegree ≤ m := by
  have hpair : ∀ k : ℕ,
      (ladderPair k).1.natDegree ≤ 2 * k + 1 ∧ (ladderPair k).2.natDegree ≤ 2 * k + 2 := by
    intro k
    induction k with
    | zero =>
      have h0 : (Polynomial.C (1 / 8 : ℚ) - Polynomial.C (1 / 2 : ℚ) * Polynomial.X).natDegree ≤
          1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C _).le.trans (by norm_num)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      refine ⟨h0, ?_⟩
      dsimp [ladderPair, ladderStepEven]
      have hdeg := ratPolyIntegral_natDegree_le
        (Polynomial.C (1 / 8 : ℚ) - Polynomial.C (1 / 2 : ℚ) * Polynomial.X)
      exact (Polynomial.natDegree_smul_le _ _).trans (by omega)
    | succ k ih =>
      have hdeg1 := ratPolyIntegral_natDegree_le (ladderPair k).2
      have hodd : (ladderStepOdd (ladderPair k).2).natDegree ≤ 2 * (k + 1) + 1 := by
        dsimp [ladderStepOdd]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C _).le.trans (by omega)
        · have hsmul := Polynomial.natDegree_smul_le (2 : ℚ) (ratPolyIntegral (ladderPair k).2)
          have hih2 := ih.2
          omega
      refine ⟨hodd, ?_⟩
      have hdeg2 := ratPolyIntegral_natDegree_le (ladderStepOdd (ladderPair k).2)
      dsimp [ladderPair, ladderStepEven]
      have hsmul :=
        Polynomial.natDegree_smul_le (2 : ℚ) (ratPolyIntegral (ladderStepOdd (ladderPair k).2))
      omega
  intro m hm
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 : 2 * (j + 1) ≠ 0 := by omega
    have h2 : (2 * (j + 1)) % 2 ≠ 1 := by omega
    have h3 : (2 * (j + 1)) / 2 - 1 = j := by omega
    unfold ladderPoly
    rw [ite_eq_right h1, ite_eq_right h2, h3]
    exact (hpair j).2
  · have h1 : 2 * k + 1 ≠ 0 := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    have h3 : (2 * k + 1) / 2 = k := by omega
    unfold ladderPoly
    rw [ite_eq_right h1, ite_eq_left h2, h3]
    exact (hpair k).1

private lemma aeval_ratPoly_continuous (P : ℚ[X]) :
    Continuous (fun x : ℝ ↦ Polynomial.aeval x P) := by
  have heq : (fun x : ℝ ↦ Polynomial.aeval x P) =
      (fun x : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * x ^ i) := by
    ext x
    rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Algebra.smul_def]
  rw [heq]
  fun_prop

private lemma ladder_inductive_pair (k : ℕ) (hk : 1 ≤ k) :
    (∀ d : ℝ, 0 ≤ d → d ≤ 1 / 2 →
      HasSum
        (fun n : ℕ ↦
          Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
            ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k))
        (Real.pi ^ (2 * k) * Polynomial.aeval d (ladderPoly (2 * k - 1)))) ∧
    (∀ d : ℝ, 0 ≤ d → d ≤ 1 / 2 →
      HasSum
        (fun n : ℕ ↦
          Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
            ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k + 1))
        (Real.pi ^ (2 * k + 1) * Polynomial.aeval d (ladderPoly (2 * k)))) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hcos1 : ∀ d : ℝ, 0 ≤ d → d ≤ 1 / 2 →
        HasSum
          (fun n : ℕ ↦
            Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
              ((2 * n + 1 : ℕ) : ℝ) ^ 2)
          (Real.pi ^ 2 * Polynomial.aeval d (ladderPoly 1)) := fun d hd0 hd1 ↦ by
      rw [aeval_ladderPoly_one]
      have h := hasSum_cosine_sq_series hd0 hd1
      convert h using 1
      ring
    refine ⟨hcos1, fun d hd0 hd1 ↦ ?_⟩
    have h := hasSum_sine_cube_series hd0 hd1
    have hq2 : Polynomial.aeval d (ladderPoly 2) = (d - 2 * d ^ 2) / 4 := by
      rw [aeval_ladderPoly_two_mul (m := 1) le_rfl d]
      have hcongr : (∫ x in (0 : ℝ)..d, 2 * Polynomial.aeval x (ladderPoly 1)) =
          ∫ x in (0 : ℝ)..d, 2 * ((1 - 4 * x) / 8) :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [aeval_ladderPoly_one]
      rw [hcongr]
      have hd : ∀ x ∈ uIcc (0 : ℝ) d,
          HasDerivAt (fun t : ℝ ↦ (t - 2 * t ^ 2) / 4) (2 * ((1 - 4 * x) / 8)) x := fun x _ ↦ by
        have hp2 := hasDerivAt_pow 2 x
        exact (((hasDerivAt_id' x).sub (hp2.const_mul 2)).div_const 4).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    rw [hq2]
    convert h using 2
    ring
  | succ k hk ih =>
    rcases ih with ⟨ih_cos, ih_sin⟩
    have hcos_succ : ∀ d : ℝ, 0 ≤ d → d ≤ 1 / 2 →
        HasSum
          (fun n : ℕ ↦
            Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
              ((2 * n + 1 : ℕ) : ℝ) ^ (2 * (k + 1)))
          (Real.pi ^ (2 * (k + 1)) * Polynomial.aeval d (ladderPoly (2 * (k + 1) - 1))) := by
      intro d hd0 hd1
      let f : ℕ → ℝ → ℝ := fun n x ↦
        Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * x) /
          ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k + 1)
      let B : ℕ → ℝ := fun n ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k + 1)
      have hB_sum : Summable B := summable_one_div_odd_pow (by omega)
      have hf_bound : ∀ n : ℕ, ∀ x ∈ uIcc d (1 / 4 : ℝ), ‖f n x‖ ≤ B n := fun n x _ ↦ by
        dsimp [f, B]
        rw [abs_div, abs_of_pos (show (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k + 1) by positivity)]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
      have hint_sum := hasSum_intervalIntegral_of_norm_le (u := d) (v := 1 / 4)
        (fun n ↦ by dsimp [f]; fun_prop) (fun _ ↦ by positivity) hB_sum hf_bound
      have hterm_val : ∀ n : ℕ, (∫ x in d..(1 / 4 : ℝ), f n x) =
          Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
            (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) ^ (2 * (k + 1))) := fun n ↦ by
        dsimp [f]
        set c : ℝ := 2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ)
        set D : ℝ := ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k + 1)
        have hc : c ≠ 0 := by dsimp [c]; positivity
        have hD : D ≠ 0 := by dsimp [D]; positivity
        have hd : ∀ x ∈ uIcc d (1 / 4 : ℝ),
            HasDerivAt (fun t : ℝ ↦ -Real.cos (c * t) / (c * D)) (Real.sin (c * x) / D) x :=
          fun x _ ↦ by
            have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x :=
              ((hasDerivAt_id' x).const_mul c).congr_deriv (mul_one c)
            exact (((Real.hasDerivAt_cos (c * x)).comp x h1).neg.div_const (c * D)).congr_deriv
              (by field_simp [hc, hD])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have hcos_quarter : Real.cos (c * (1 / 4 : ℝ)) = 0 := by
          have harg : c * (1 / 4 : ℝ) = Real.pi / 2 + (n : ℝ) * Real.pi := by
            dsimp [c]; push_cast; ring
          rw [harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two]
          ring
        rw [hcos_quarter, neg_zero, zero_div, zero_sub, neg_div, neg_neg,
          show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
        dsimp [c, D]
        ring
      have hrhs_eq : (∫ x in d..(1 / 4 : ℝ), ∑' n : ℕ, f n x) =
          Real.pi ^ (2 * k + 1) * Polynomial.aeval d (ladderPoly (2 * k + 1)) / 2 := by
        have hcongr : (∫ x in d..(1 / 4 : ℝ), ∑' n : ℕ, f n x) =
            ∫ x in d..(1 / 4 : ℝ),
              Real.pi ^ (2 * k + 1) * Polynomial.aeval x (ladderPoly (2 * k)) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          have hx0 : 0 ≤ x := by
            rw [Set.mem_uIcc] at hx
            rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
          have hx1 : x ≤ 1 / 2 := by
            rw [Set.mem_uIcc] at hx
            rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
          exact (ih_sin x hx0 hx1).tsum_eq
        rw [hcongr, aeval_ladderPoly_two_mul_add_one hk d,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        ring
      simp_rw [hterm_val] at hint_sum
      rw [hrhs_eq] at hint_sum
      have hmul := hint_sum.mul_left (2 * Real.pi)
      have hsub_idx : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub_idx]
      have hval : 2 * Real.pi *
          (Real.pi ^ (2 * k + 1) * Polynomial.aeval d (ladderPoly (2 * k + 1)) / 2) =
          Real.pi ^ (2 * (k + 1)) * Polynomial.aeval d (ladderPoly (2 * k + 1)) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
        ring
      rw [hval] at hmul
      refine hmul.congr_fun fun n ↦ ?_
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hn : ((2 * n + 1 : ℕ) : ℝ) ^ (2 * (k + 1)) ≠ 0 := by positivity
      field_simp [hpi, hn]
    refine ⟨hcos_succ, fun d hd0 hd1 ↦ ?_⟩
    let f : ℕ → ℝ → ℝ := fun n x ↦
      Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * x) /
        ((2 * n + 1 : ℕ) : ℝ) ^ (2 * (k + 1))
    let B : ℕ → ℝ := fun n ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ (2 * (k + 1))
    have hB_sum : Summable B := summable_one_div_odd_pow (by omega)
    have hf_bound : ∀ n : ℕ, ∀ x ∈ uIcc (0 : ℝ) d, ‖f n x‖ ≤ B n := fun n x _ ↦ by
      dsimp [f, B]
      rw [abs_div, abs_of_pos (show (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ (2 * (k + 1)) by positivity)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
    have hint_sum := hasSum_intervalIntegral_of_norm_le (u := 0) (v := d)
      (fun n ↦ by dsimp [f]; fun_prop) (fun _ ↦ by positivity) hB_sum hf_bound
    have hterm_val : ∀ n : ℕ, (∫ x in (0 : ℝ)..d, f n x) =
        Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
          (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) ^ (2 * (k + 1) + 1)) := fun n ↦ by
      dsimp [f]
      set c : ℝ := 2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ)
      set D : ℝ := ((2 * n + 1 : ℕ) : ℝ) ^ (2 * (k + 1))
      have hc : c ≠ 0 := by dsimp [c]; positivity
      have hD : D ≠ 0 := by dsimp [D]; positivity
      have hd : ∀ x ∈ uIcc (0 : ℝ) d,
          HasDerivAt (fun t : ℝ ↦ Real.sin (c * t) / (c * D)) (Real.cos (c * x) / D) x :=
        fun x _ ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x :=
            ((hasDerivAt_id' x).const_mul c).congr_deriv (mul_one c)
          exact (((Real.hasDerivAt_sin (c * x)).comp x h1).div_const (c * D)).congr_deriv
            (by field_simp [hc, hD])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [mul_zero, Real.sin_zero, zero_div, sub_zero, pow_succ]
      dsimp [c, D]
      ring
    have hrhs_eq : (∫ x in (0 : ℝ)..d, ∑' n : ℕ, f n x) =
        Real.pi ^ (2 * (k + 1)) * Polynomial.aeval d (ladderPoly (2 * (k + 1))) / 2 := by
      have hcongr : (∫ x in (0 : ℝ)..d, ∑' n : ℕ, f n x) =
          ∫ x in (0 : ℝ)..d,
            Real.pi ^ (2 * (k + 1)) * Polynomial.aeval x (ladderPoly (2 * (k + 1) - 1)) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hd0] at hx
        exact (hcos_succ x hx.1 (hx.2.trans hd1)).tsum_eq
      rw [hcongr, aeval_ladderPoly_two_mul (by omega : 1 ≤ k + 1) d,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    simp_rw [hterm_val] at hint_sum
    rw [hrhs_eq] at hint_sum
    have hmul := hint_sum.mul_left (2 * Real.pi)
    have hval : 2 * Real.pi *
        (Real.pi ^ (2 * (k + 1)) * Polynomial.aeval d (ladderPoly (2 * (k + 1))) / 2) =
        Real.pi ^ (2 * (k + 1) + 1) * Polynomial.aeval d (ladderPoly (2 * (k + 1))) := by
      rw [pow_succ]
      ring
    rw [hval] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hn : ((2 * n + 1 : ℕ) : ℝ) ^ (2 * (k + 1) + 1) ≠ 0 := by positivity
    field_simp [hpi, hn]

/-- Inductive cosine rung `\label{eq:induction1}` of Theorem 8: for $k \ge 1$ and
$0 \le d \le 1/2$,
$\sum_{n=0}^{\infty} \frac{\cos(2\pi(2n+1)d)}{(2n+1)^{2k}} = \pi^{2k} Q_{2k-1}(d)$. -/
theorem hasSum_ladder_cosine_series {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    HasSum
      (fun n : ℕ ↦
        Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
          ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k))
      (Real.pi ^ (2 * k) * Polynomial.aeval d (ladderPoly (2 * k - 1))) :=
  (ladder_inductive_pair k hk).1 d hd0 hd1

/-- Inductive sine rung `\label{eq:induction2}` of Theorem 8: for $k \ge 1$ and
$0 \le d \le 1/2$,
$\sum_{n=0}^{\infty} \frac{\sin(2\pi(2n+1)d)}{(2n+1)^{2k+1}} = \pi^{2k+1} Q_{2k}(d)$. -/
theorem hasSum_ladder_sine_series {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    HasSum
      (fun n : ℕ ↦
        Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
          ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k + 1))
      (Real.pi ^ (2 * k + 1) * Polynomial.aeval d (ladderPoly (2 * k))) :=
  (ladder_inductive_pair k hk).2 d hd0 hd1

/-- Equation `\label{eq:induction4}`: for every $k \ge 1$,
$\sum_{n=0}^{\infty} \frac{1}{(2n+1)^{2k}} = \pi^{2k} Q_{2k-1}(0)$. -/
theorem hasSum_odd_even_pow_recip {k : ℕ} (hk : 1 ≤ k) :
    HasSum
      (fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k))
      (Real.pi ^ (2 * k) * Polynomial.aeval (0 : ℝ) (ladderPoly (2 * k - 1))) := by
  simpa using hasSum_ladder_cosine_series hk le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Series form of Theorem 8: for every $k \ge 1$,
$\sum_{n=1}^{\infty} \frac{1}{n^{2k}} = \frac{(2\pi)^{2k} Q_{2k-1}(0)}{2^{2k} - 1}$. -/
theorem hasSum_zeta_two_mul_nat_eq_ladderPoly {k : ℕ} (hk : 1 ≤ k) :
    HasSum
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * k))
      ((2 * Real.pi) ^ (2 * k) * Polynomial.aeval (0 : ℝ) (ladderPoly (2 * k - 1)) /
        ((2 : ℝ) ^ (2 * k) - 1)) := by
  have hodd := hasSum_odd_even_pow_recip hk
  have hsumm : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * k)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have heven :
      HasSum (fun n : ℕ ↦ 1 / ((2 * n : ℕ) : ℝ) ^ (2 * k))
        ((∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) / (2 : ℝ) ^ (2 * k)) := by
    have h1 := hsumm.hasSum.mul_left (1 / (2 : ℝ) ^ (2 * k))
    rw [one_div_mul_eq_div] at h1
    refine h1.congr_fun fun n ↦ ?_
    push_cast
    rw [mul_pow]
    ring
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlim_all : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (2 * N), 1 / (j : ℝ) ^ (2 * k))
      atTop (nhds (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k))) :=
    hsumm.hasSum.tendsto_sum_nat.comp h2N
  have hlim_split : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (2 * N), 1 / (j : ℝ) ^ (2 * k))
      atTop (nhds ((∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) / (2 : ℝ) ^ (2 * k) +
        Real.pi ^ (2 * k) * Polynomial.aeval (0 : ℝ) (ladderPoly (2 * k - 1)))) := by
    simp_rw [sum_range_two_mul_real]
    exact heven.tendsto_sum_nat.add hodd.tendsto_sum_nat
  have heq : (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) =
      (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) / (2 : ℝ) ^ (2 * k) +
        Real.pi ^ (2 * k) * Polynomial.aeval (0 : ℝ) (ladderPoly (2 * k - 1)) :=
    tendsto_nhds_unique hlim_all hlim_split
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) :=
    one_lt_pow₀ one_lt_two (by omega)
  have h2pow_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have hsub_ne : (2 : ℝ) ^ (2 * k) - 1 ≠ 0 := by linarith
  have hval : (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) =
      (2 * Real.pi) ^ (2 * k) * Polynomial.aeval (0 : ℝ) (ladderPoly (2 * k - 1)) /
        ((2 : ℝ) ^ (2 * k) - 1) := by
    have hmul : (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) * ((2 : ℝ) ^ (2 * k) - 1) =
        (2 * Real.pi) ^ (2 * k) * Polynomial.aeval (0 : ℝ) (ladderPoly (2 * k - 1)) := by
      have h1 : (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) * (2 : ℝ) ^ (2 * k) =
          (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) +
            (2 : ℝ) ^ (2 * k) *
              (Real.pi ^ (2 * k) * Polynomial.aeval (0 : ℝ) (ladderPoly (2 * k - 1))) := by
        calc (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) * (2 : ℝ) ^ (2 * k)
          _ = ((∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) / (2 : ℝ) ^ (2 * k) +
                Real.pi ^ (2 * k) * Polynomial.aeval (0 : ℝ) (ladderPoly (2 * k - 1))) *
                (2 : ℝ) ^ (2 * k) := by rw [← heq]
          _ = (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) +
                (2 : ℝ) ^ (2 * k) *
                  (Real.pi ^ (2 * k) * Polynomial.aeval (0 : ℝ) (ladderPoly (2 * k - 1))) := by
              field_simp [h2pow_ne]
      rw [mul_pow]
      linarith
    exact eq_div_of_mul_eq hsub_ne hmul
  rw [← hval]
  exact hsumm.hasSum

/-- Theorem 8: for every $k \ge 1$,
$\zeta(2k) = \frac{(2\pi)^{2k} Q_{2k-1}(0)}{2^{2k} - 1}$ in $\mathbb{C}$. -/
theorem riemannZeta_two_mul_nat_eq_ladderPoly {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta (2 * (k : ℂ)) =
      (2 * (Real.pi : ℂ)) ^ (2 * k) *
          (((ladderPoly (2 * k - 1)).eval (0 : ℚ) : ℚ) : ℂ) /
        ((2 : ℂ) ^ (2 * k) - 1) := by
  have hk_ne : k ≠ 0 := by omega
  have hzeta_mathlib := riemannZeta_two_mul_nat hk_ne
  have hhas_mathlib := hasSum_zeta_nat hk_ne
  have hhas_ladder := hasSum_zeta_two_mul_nat_eq_ladderPoly hk
  have hreal_eq :
      (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) =
      (2 * Real.pi) ^ (2 * k) * Polynomial.aeval (0 : ℝ) (ladderPoly (2 * k - 1)) /
        ((2 : ℝ) ^ (2 * k) - 1) :=
    hhas_mathlib.unique hhas_ladder
  have hcast :
      (((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (2 * k) * Polynomial.aeval (0 : ℝ) (ladderPoly (2 * k - 1)) /
        ((2 : ℝ) ^ (2 * k) - 1) : ℝ) : ℂ) :=
    congrArg (fun r : ℝ ↦ (r : ℂ)) hreal_eq
  have haeval0 : (Polynomial.aeval (0 : ℝ) (ladderPoly (2 * k - 1)) : ℂ) =
      (((ladderPoly (2 * k - 1)).eval (0 : ℚ) : ℚ) : ℂ) := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]
    push_cast
    simp [Algebra.smul_def]
  rw [hzeta_mathlib]
  push_cast at hcast ⊢
  rw [haeval0] at hcast
  exact hcast

/-- Section 4 remark: there is no delay $d \in \mathbb{R}$ for which $\sin(2\pi(2n+1)d) = 1$
for all $n \in \mathbb{N}$ (preventing the odd-exponent ladder from yielding $\zeta(3)$). -/
theorem no_delay_all_sine_one :
    ¬ ∃ d : ℝ, ∀ n : ℕ, Real.sin (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) = 1 := by
  rintro ⟨d, hd⟩
  have h0 : Real.sin (2 * Real.pi * d) = 1 := by simpa using hd 0
  have h1 : Real.sin (3 * (2 * Real.pi * d)) = 1 := by
    have := hd 1
    convert this using 2
    push_cast
    ring
  rw [Real.sin_three_mul, h0] at h1
  norm_num at h1

end PolynomialLadderAndZeta2k

end Papers.arxiv_2607_15304
