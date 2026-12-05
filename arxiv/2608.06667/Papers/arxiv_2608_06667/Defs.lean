module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari M. Srivastava, Pradip Das, Firdoshi
   Parveen, "Sharp Bounds for Higher-Order Schippers Functionals Associated with Lune and Bean
   Domains", arXiv:2608.06667, https://arxiv.org/abs/2608.06667. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import PaperLib.Analysis.UnivalentFunctions.Starlike
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.Conformal.Schwarzian
public import TauCeti.Analysis.Complex.Sqrt

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Higher-Order Schippers Functionals, Lune Domains, and Bean Domains

This module develops foundational analytic definitions, operator recurrences, radial disk
primitives, and geometric function classes under standard Lean axioms on `Metric.ball (0 : ℂ) 1`:

1. Normalized Maclaurin series representations $f(z) = z + \sum_{n=2}^{\infty} a_n z^n$ and initial
   Taylor coefficients of the pre-Schwarzian derivative $f'' / f'$ (`logDeriv (deriv f)`) at `0`.
2. Schippers' higher-order Schwarzian derivatives $\sigma_n(f)$ ($n \ge 3$), holomorphy on locally
   univalent and schlicht maps, local germ and disk congruence, Möbius invariance at order $3$,
   origin formulas for $\sigma_3(f)(0)$ and $\sigma_4(f)(0)$, and rotational covariance.
3. The canonical radial primitive `diskIntegralZero`, its complex derivative, Taylor-coefficient
   shift formula, and third-order Schwarz composition identity for Maclaurin coefficients.
4. The Raina–Sokół lune kernel $q(z) = z + \sqrt{1 + z^2}$ (`luneDomFun`), its Carathéodory
   positivity, univalence, lune-domain inequality $|q(z)^2 - 1| < 2 |q(z)|$, Maclaurin coefficients
   up to order $3$, and the classes `IsLuneStarlike` ($\mathcal{S}_{\leftmoon}^*$) and
   `IsLuneConvex` ($\mathcal{C}_{\leftmoon}$) with Ma–Minda bridges, Alexander duality, rotational
   invariance, and ODE realizations `luneStarlikeRealize` and `luneConvexRealize`.
5. The Nandhini–Sruthakeerthi bean kernel $\mathfrak{B}(z) = \sqrt{1 + \tanh z}$ (`beanDomFun`),
   its slit-plane holomorphy, Carathéodory positivity, univalence, lower modulus bound, Maclaurin
   coefficients up to order $3$, and the class `IsBeanBoundedTurning`
   ($\mathcal{BT}_{\mathfrak{B}}$) with Noshiro–Warschawski univalence, rotational invariance, and
   realization `beanRealize`.

## Main declarations

- `Papers.arxiv_2608_06667.hasSum_taylorCoeffZero_shift_two`,
  `Papers.arxiv_2608_06667.preSchwarzian_zero`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_preSchwarzian_one`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_preSchwarzian_two`
- `Papers.arxiv_2608_06667.schippersDeriv`,
  `Papers.arxiv_2608_06667.differentiableOn_schippersDeriv`,
  `Papers.arxiv_2608_06667.differentiableOn_schippersDeriv_of_isSchlicht`,
  `Papers.arxiv_2608_06667.schippersDeriv_three_zero`,
  `Papers.arxiv_2608_06667.schippersDeriv_four_zero`
- `Papers.arxiv_2608_06667.diskIntegralZero`,
  `Papers.arxiv_2608_06667.hasDerivAt_diskIntegralZero`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_diskIntegralZero_succ`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_comp_three`
- `Papers.arxiv_2608_06667.luneDomFun`, `Papers.arxiv_2608_06667.IsLuneStarlike`,
  `Papers.arxiv_2608_06667.luneStarlikeRealize`, `Papers.arxiv_2608_06667.IsLuneConvex`,
  `Papers.arxiv_2608_06667.luneConvexRealize`
- `Papers.arxiv_2608_06667.beanDomFun`, `Papers.arxiv_2608_06667.IsBeanBoundedTurning`,
  `Papers.arxiv_2608_06667.beanRealize`

## Source correspondence

In `FD_PD.tex` (Section 1, lines 129–190):
- Normalized Taylor expansion (`\label{eq1}`, lines 150–152):
  `hasSum_taylorCoeffZero_shift_two`, `eq_add_tsum_taylorCoeffZero_shift_two`.
- Pre-Schwarzian expansion at `0` (lines 154–157): `preSchwarzian_zero`, `logDeriv_deriv_zero`,
  `taylorCoeffZero_preSchwarzian_zero`, `taylorCoeffZero_preSchwarzian_one`,
  `taylorCoeffZero_preSchwarzian_two`, `taylorCoeffZero_logDeriv_deriv_one`,
  `taylorCoeffZero_logDeriv_deriv_two`.
- Schippers higher-order Schwarzian derivatives (`\label{sg3}`, lines 139–165):
  `schippersDeriv`, `schippersDeriv_three`, `schippersDeriv_succ`, `schippersDeriv_four`,
  `differentiableOn_schippersDeriv`, `differentiableOn_schippersDeriv_of_isSchlicht`,
  `schippersDeriv_three_moebius`, `schippersDeriv_three_zero`, `schippersDeriv_four_zero`.
- Lune kernel and lune-starlike / lune-convex classes (lines 180–185): `luneDomFun`,
  `one_add_sq_mem_slitPlane`, `IsLuneStarlike`, `luneStarlikeRealize`, `IsLuneConvex`,
  `luneConvexRealize`.
- Bean kernel and bean bounded-turning class (lines 185–188): `beanDomFun`,
  `one_add_tanh_mem_slitPlane`, `IsBeanBoundedTurning`, `beanRealize`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2608_06667

/-! ### Normalized Taylor series and pre-Schwarzian initial coefficients -/

section PreSchwarzianCoeffs

/-- Normalized Maclaurin series representation on `Metric.ball (0 : ℂ) 1`: for normalized analytic
`f`, $\sum_{n=0}^{\infty} a_{n+2} z^{n+2}$ converges to `f z - z`. -/
theorem hasSum_taylorCoeffZero_shift_two {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)) (f z - z) := by
  have hshift := (hasSum_nat_add_iff' 2).mpr
    (Complex.hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz)
  simpa [Finset.sum_range_succ, hf.taylorCoeffZero_eq_zero, hf.taylorCoeffZero_eq_one] using hshift

/-- Pointwise `tsum` expansion `f z = z + ∑' n : ℕ, a_{n+2} z^{n+2}` on `Metric.ball (0 : ℂ) 1`. -/
theorem eq_add_tsum_taylorCoeffZero_shift_two {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    f z = z + ∑' n : ℕ, Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2) := by
  rw [(hasSum_taylorCoeffZero_shift_two hf hz).tsum_eq]; ring

private lemma analyticAt_preSchwarzian_zero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    AnalyticAt ℂ (fun z ↦ deriv (deriv f) z / deriv f z) 0 := by
  have hf_an := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  exact hf_an.deriv.deriv.div hf_an.deriv (by rw [hf.deriv_zero]; exact one_ne_zero)

private lemma preSchwarzian_mul_deriv_eventuallyEq {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    (fun z ↦ (deriv (deriv f) z / deriv f z) * deriv f z) =ᶠ[𝓝 (0 : ℂ)] deriv (deriv f) := by
  have h0 := isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)
  have hf1_cont := ((hf.differentiableOn.deriv isOpen_ball).differentiableAt h0).continuousAt
  filter_upwards [hf1_cont.eventually_ne (by rw [hf.deriv_zero]; exact one_ne_zero)] with _ hz
  exact div_mul_cancel₀ _ hz

/-- Value of the pre-Schwarzian quotient `f'' / f'` at `0` for normalized analytic `f`: `2 * a₂`. -/
theorem preSchwarzian_zero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    deriv (deriv f) 0 / deriv f 0 = 2 * Complex.taylorCoeffZero f 2 := by
  rw [hf.deriv_zero, div_one, Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one]
  ring

/-- Value of `logDeriv (deriv f) 0` for normalized analytic `f`: `2 * a₂`. -/
theorem logDeriv_deriv_zero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    logDeriv (deriv f) 0 = 2 * Complex.taylorCoeffZero f 2 := by
  rw [logDeriv_apply, preSchwarzian_zero hf]

/-- Zeroth Maclaurin coefficient of `f'' / f'` for normalized analytic `f`. -/
theorem taylorCoeffZero_preSchwarzian_zero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.taylorCoeffZero (fun z ↦ deriv (deriv f) z / deriv f z) 0 =
      2 * Complex.taylorCoeffZero f 2 := by
  rw [Complex.taylorCoeffZero_zero, preSchwarzian_zero hf]

/-- First Maclaurin coefficient of `f'' / f'` at `0`: `6 * a₃ - 4 * a₂ ^ 2`. -/
theorem taylorCoeffZero_preSchwarzian_one {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.taylorCoeffZero (fun z ↦ deriv (deriv f) z / deriv f z) 1 =
      6 * Complex.taylorCoeffZero f 3 - 4 * Complex.taylorCoeffZero f 2 ^ 2 := by
  let P : ℂ → ℂ := fun z ↦ deriv (deriv f) z / deriv f z
  have hP_an : AnalyticAt ℂ P 0 := analyticAt_preSchwarzian_zero hf
  have hf_an := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hd_prod : HasDerivAt (fun z ↦ P z * deriv f z)
      (deriv P 0 * deriv f 0 + P 0 * deriv (deriv f) 0) 0 :=
    hP_an.differentiableAt.hasDerivAt.mul hf_an.deriv.differentiableAt.hasDerivAt
  have hEq : deriv P 0 * deriv f 0 + P 0 * deriv (deriv f) 0 = iteratedDeriv 3 f 0 := by
    rw [← hd_prod.deriv, (preSchwarzian_mul_deriv_eventuallyEq hf).deriv_eq,
      iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have hP0 : P 0 = 2 * Complex.taylorCoeffZero f 2 := preSchwarzian_zero hf
  have ha2 : deriv (deriv f) 0 = 2 * Complex.taylorCoeffZero f 2 := by
    rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have ha3 : iteratedDeriv 3 f 0 = 6 * Complex.taylorCoeffZero f 3 := by
    rw [Complex.taylorCoeffZero_three]; ring
  rw [Complex.taylorCoeffZero_one]; change deriv P 0 = _
  rw [hP0, hf.deriv_zero, ha2, ha3] at hEq; linear_combination hEq

/-- First Maclaurin coefficient of `logDeriv (deriv f)` at `0`: `6 * a₃ - 4 * a₂ ^ 2`. -/
theorem taylorCoeffZero_logDeriv_deriv_one {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.taylorCoeffZero (logDeriv (deriv f)) 1 =
      6 * Complex.taylorCoeffZero f 3 - 4 * Complex.taylorCoeffZero f 2 ^ 2 := by
  rw [funext (logDeriv_apply (deriv f))]; exact taylorCoeffZero_preSchwarzian_one hf

/-- Second Maclaurin coefficient of `f'' / f'` at `0`: `12 * a₄ - 18 * a₂ * a₃ + 8 * a₂ ^ 3`. -/
theorem taylorCoeffZero_preSchwarzian_two {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.taylorCoeffZero (fun z ↦ deriv (deriv f) z / deriv f z) 2 =
      12 * Complex.taylorCoeffZero f 4 -
        18 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3 +
        8 * Complex.taylorCoeffZero f 2 ^ 3 := by
  let P : ℂ → ℂ := fun z ↦ deriv (deriv f) z / deriv f z
  have hP_an : AnalyticAt ℂ P 0 := analyticAt_preSchwarzian_zero hf
  have hf_an := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hev1 : (fun z ↦ deriv P z * deriv f z + P z * deriv (deriv f) z) =ᶠ[𝓝 (0 : ℂ)]
      deriv (deriv (deriv f)) := by
    filter_upwards [hP_an.eventually_analyticAt, hf_an.eventually_analyticAt,
      (preSchwarzian_mul_deriv_eventuallyEq hf).eventuallyEq_nhds] with z hPz hfz hevz
    exact (hPz.differentiableAt.hasDerivAt.mul
      hfz.deriv.differentiableAt.hasDerivAt).deriv.symm.trans hevz.deriv_eq
  have hd2 : HasDerivAt (fun z ↦ deriv P z * deriv f z + P z * deriv (deriv f) z)
      ((deriv (deriv P) 0 * deriv f 0 + deriv P 0 * deriv (deriv f) 0) +
        (deriv P 0 * deriv (deriv f) 0 + P 0 * deriv (deriv (deriv f)) 0)) 0 :=
    (hP_an.deriv.differentiableAt.hasDerivAt.mul hf_an.deriv.differentiableAt.hasDerivAt).fun_add
      (hP_an.differentiableAt.hasDerivAt.mul hf_an.deriv.deriv.differentiableAt.hasDerivAt)
  have hEq := hd2.deriv.symm.trans hev1.deriv_eq
  have hP0 : P 0 = 2 * Complex.taylorCoeffZero f 2 := preSchwarzian_zero hf
  have hP1 : deriv P 0 = 6 * Complex.taylorCoeffZero f 3 - 4 * Complex.taylorCoeffZero f 2 ^ 2 := by
    have h1 := taylorCoeffZero_preSchwarzian_one hf; rwa [Complex.taylorCoeffZero_one] at h1
  have ha2 : deriv (deriv f) 0 = 2 * Complex.taylorCoeffZero f 2 := by
    rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have ha3 : deriv (deriv (deriv f)) 0 = 6 * Complex.taylorCoeffZero f 3 := by
    rw [Complex.taylorCoeffZero_three, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    ring
  have ha4 : deriv (deriv (deriv (deriv f))) 0 = 24 * Complex.taylorCoeffZero f 4 := by
    rw [Complex.taylorCoeffZero_four, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one]; ring
  rw [hf.deriv_zero, hP0, hP1, ha2, ha3, ha4] at hEq
  rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (deriv P) 0 / 2 = _; linear_combination hEq / 2

/-- Second Maclaurin coefficient of `logDeriv (deriv f)` at `0`:
`12 * a₄ - 18 * a₂ * a₃ + 8 * a₂ ^ 3`. -/
theorem taylorCoeffZero_logDeriv_deriv_two {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.taylorCoeffZero (logDeriv (deriv f)) 2 =
      12 * Complex.taylorCoeffZero f 4 -
        18 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3 +
        8 * Complex.taylorCoeffZero f 2 ^ 3 := by
  rw [funext (logDeriv_apply (deriv f))]; exact taylorCoeffZero_preSchwarzian_two hf

end PreSchwarzianCoeffs

/-! ### Schippers higher-order Schwarzian derivatives -/

section SchippersDeriv

/-- Schippers' higher-order Schwarzian derivatives $\sigma_n(f)$: equal to `TauCeti.schwarzian f` at
order `n = 3`, generated recursively for `n ≥ 3` by
$\sigma_{n+1}(f) = \sigma_n(f)' - (n - 1) \sigma_n(f) (f'' / f')$, and `0` for `n < 3`. -/
noncomputable def schippersDeriv : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 0
  | 3, f => TauCeti.schwarzian f
  | m + 4, f => fun z ↦
      deriv (schippersDeriv (m + 3) f) z -
        (((m + 3 : ℕ) : ℂ) - 1) * schippersDeriv (m + 3) f z * (deriv (deriv f) z / deriv f z)

/-- Explicit characterization of `schippersDeriv` across all orders `n : ℕ`. -/
theorem schippersDeriv_def (n : ℕ) (f : ℂ → ℂ) :
    schippersDeriv n f =
      if n < 3 then 0
      else if n = 3 then TauCeti.schwarzian f
      else fun z ↦ deriv (schippersDeriv (n - 1) f) z -
        (((n - 1 : ℕ) : ℂ) - 1) * schippersDeriv (n - 1) f z *
          (deriv (deriv f) z / deriv f z) := by
  match n with
  | 0 | 1 | 2 | 3 => simp [schippersDeriv]
  | m + 4 =>
    have hlt : ¬ m + 4 < 3 := by omega
    have hne : m + 4 ≠ 3 := by omega
    have hsub : m + 4 - 1 = m + 3 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, hsub]; rfl

/-- Totalized vanishing of `schippersDeriv n f` for orders `n < 3`. -/
@[simp] theorem schippersDeriv_of_lt_three {n : ℕ} (hn : n < 3) (f : ℂ → ℂ) :
    schippersDeriv n f = 0 := by match n with | 0 | 1 | 2 => rfl | _ + 3 => omega

/-- At order `3`, `schippersDeriv 3 f` is `TauCeti.schwarzian f`. -/
@[simp, grind =] theorem schippersDeriv_three (f : ℂ → ℂ) :
    schippersDeriv 3 f = TauCeti.schwarzian f := by rfl

/-- Recurrence relation for Schippers' higher-order Schwarzian derivatives for `n ≥ 3`. -/
theorem schippersDeriv_succ {n : ℕ} (hn : 3 ≤ n) (f : ℂ → ℂ) (z : ℂ) :
    schippersDeriv (n + 1) f z =
      deriv (schippersDeriv n f) z -
        ((n : ℂ) - 1) * schippersDeriv n f z * (deriv (deriv f) z / deriv f z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Fourth-order Schippers derivative in terms of the classical Schwarzian derivative. -/
theorem schippersDeriv_four (f : ℂ → ℂ) (z : ℂ) :
    schippersDeriv 4 f z =
      deriv (TauCeti.schwarzian f) z -
        2 * TauCeti.schwarzian f z * (deriv (deriv f) z / deriv f z) := by
  have h := schippersDeriv_succ (le_refl 3) f z
  rw [schippersDeriv_three] at h; norm_num at h; exact h

/-- Holomorphy of `schippersDeriv n f` (`3 ≤ n`) on `Metric.ball (0 : ℂ) 1` for every locally
univalent holomorphic map (`DifferentiableOn` with nonvanishing derivative on `ball 0 1`). -/
theorem differentiableOn_schippersDeriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    DifferentiableOn ℂ (schippersDeriv n f) (Metric.ball 0 1) := by
  let P : ℂ → ℂ := fun z ↦ deriv (deriv f) z / deriv f z
  have hP : DifferentiableOn ℂ P (Metric.ball 0 1) :=
    ((hf.deriv isOpen_ball).deriv isOpen_ball).div (hf.deriv isOpen_ball) hne
  refine Nat.le_induction ?_ (fun k hk ih ↦ ?_) n hn
  · rw [schippersDeriv_three]
    refine ((hP.deriv isOpen_ball).sub ((hP.pow 2).div_const 2)).congr fun z hz ↦ ?_
    have hf_an : AnalyticAt ℂ f z := hf.analyticAt (isOpen_ball.mem_nhds hz)
    have hlog : logDeriv (deriv f) = P := funext fun y ↦ logDeriv_apply _ y
    rw [TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hf_an (hne z hz), hlog]; rfl
  · have hstep : schippersDeriv (k + 1) f = fun z ↦
        deriv (schippersDeriv k f) z - ((k : ℂ) - 1) * schippersDeriv k f z * P z :=
      funext (schippersDeriv_succ hk f)
    rw [hstep]
    exact (ih.deriv isOpen_ball).sub (((differentiableOn_const _).mul ih).mul hP)

/-- Holomorphy of `schippersDeriv n f` (`3 ≤ n`) on `Metric.ball (0 : ℂ) 1` for every schlicht
function `f`. -/
theorem differentiableOn_schippersDeriv_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    {n : ℕ} (hn : 3 ≤ n) : DifferentiableOn ℂ (schippersDeriv n f) (Metric.ball 0 1) :=
  differentiableOn_schippersDeriv hf.differentiableOn
    (fun _ hz ↦ TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hz) hn

/-- Local germ invariance: `schippersDeriv n f z` depends only on the germ of `f` at `z`. -/
theorem schippersDeriv_congr_nhds {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) (n : ℕ) :
    schippersDeriv n f₁ z = schippersDeriv n f₂ z := by
  induction n generalizing z with
  | zero => rfl
  | succ k ih =>
    rcases lt_trichotomy (k + 1) 3 with hlt | heq | hgt
    · rw [schippersDeriv_of_lt_three hlt, schippersDeriv_of_lt_three hlt]
    · rw [heq, schippersDeriv_three, schippersDeriv_three]; exact h.schwarzian_eq
    · have hk : 3 ≤ k := by omega
      have hev_k : schippersDeriv k f₁ =ᶠ[𝓝 z] schippersDeriv k f₂ :=
        h.eventuallyEq_nhds.mono fun _ hw ↦ ih hw
      rw [schippersDeriv_succ hk, schippersDeriv_succ hk, hev_k.deriv_eq, ih h,
        h.deriv.eq_of_nhds, h.deriv.deriv_eq]

/-- Disk congruence of `schippersDeriv` on `Metric.ball (0 : ℂ) 1`. -/
theorem schippersDeriv_congr_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1))
    (n : ℕ) : Set.EqOn (schippersDeriv n f₁) (schippersDeriv n f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ schippersDeriv_congr_nhds (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)) n

/-- Möbius postcomposition invariance of the third-order Schippers derivative. -/
theorem schippersDeriv_three_moebius {f : ℂ → ℂ} {z a b c d : ℂ} (hD : a * d - b * c ≠ 0)
    (hf : AnalyticAt ℂ f z) (hz : c * f z + d ≠ 0) :
    schippersDeriv 3 (fun y ↦ (a * f y + b) / (c * f y + d)) z = schippersDeriv 3 f z := by
  rw [schippersDeriv_three, schippersDeriv_three]
  exact TauCeti.schwarzian_moebius hD hf hz

private lemma schwarzian_eventuallyEq_preSchwarzian {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    TauCeti.schwarzian f =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ deriv (fun w ↦ deriv (deriv f) w / deriv f w) z -
        (deriv (deriv f) z / deriv f z) ^ 2 / 2 := by
  have hf_an := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hlog : logDeriv (deriv f) = fun w ↦ deriv (deriv f) w / deriv f w :=
    funext fun y ↦ logDeriv_apply _ y
  filter_upwards [hf_an.eventually_analyticAt,
    hf_an.deriv.continuousAt.eventually_ne (by rw [hf.deriv_zero]; exact one_ne_zero)]
    with z hfz hnez
  rw [TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hfz hnez, hlog]

/-- Evaluation of the third-order Schippers functional at `0`: `6 * (a₃ - a₂ ^ 2)`. -/
theorem schippersDeriv_three_zero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    schippersDeriv 3 f 0 =
      6 * (Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2) := by
  have hS := (schwarzian_eventuallyEq_preSchwarzian hf).self_of_nhds; dsimp only at hS
  have hP1 : deriv (fun w ↦ deriv (deriv f) w / deriv f w) 0 =
      6 * Complex.taylorCoeffZero f 3 - 4 * Complex.taylorCoeffZero f 2 ^ 2 := by
    have h1 := taylorCoeffZero_preSchwarzian_one hf; rwa [Complex.taylorCoeffZero_one] at h1
  rw [schippersDeriv_three, hS, hP1, preSchwarzian_zero hf]; ring

/-- Evaluation of the fourth-order Schippers functional at `0`:
`24 * (a₄ - 3 * a₂ * a₃ + 2 * a₂ ^ 3)`. -/
theorem schippersDeriv_four_zero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    schippersDeriv 4 f 0 =
      24 * (Complex.taylorCoeffZero f 4 -
        3 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3 +
        2 * Complex.taylorCoeffZero f 2 ^ 3) := by
  let P : ℂ → ℂ := fun w ↦ deriv (deriv f) w / deriv f w
  have hP_an : AnalyticAt ℂ P 0 := analyticAt_preSchwarzian_zero hf
  have hdS : HasDerivAt (fun z ↦ deriv P z - P z ^ 2 / 2)
      (deriv (deriv P) 0 - (2 * P 0 ^ (2 - 1) * deriv P 0) / 2) 0 :=
    hP_an.deriv.differentiableAt.hasDerivAt.fun_sub
      ((hP_an.differentiableAt.hasDerivAt.pow 2).div_const 2)
  have hS_deriv : deriv (TauCeti.schwarzian f) 0 =
      2 * Complex.taylorCoeffZero P 2 - P 0 * Complex.taylorCoeffZero P 1 := by
    rw [(schwarzian_eventuallyEq_preSchwarzian hf).deriv_eq, hdS.deriv,
      Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one,
      Complex.taylorCoeffZero_one]; ring
  have hS0 : TauCeti.schwarzian f 0 =
      6 * (Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2) := by
    rw [← schippersDeriv_three]; exact schippersDeriv_three_zero hf
  have hP0 : P 0 = 2 * Complex.taylorCoeffZero f 2 := preSchwarzian_zero hf
  have hP1 : Complex.taylorCoeffZero P 1 =
      6 * Complex.taylorCoeffZero f 3 - 4 * Complex.taylorCoeffZero f 2 ^ 2 :=
    taylorCoeffZero_preSchwarzian_one hf
  have hP2 : Complex.taylorCoeffZero P 2 =
      12 * Complex.taylorCoeffZero f 4 -
        18 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3 +
        8 * Complex.taylorCoeffZero f 2 ^ 3 :=
    taylorCoeffZero_preSchwarzian_two hf
  rw [schippersDeriv_four]
  change deriv (TauCeti.schwarzian f) 0 - 2 * TauCeti.schwarzian f 0 * P 0 = _
  rw [hS_deriv, hS0, hP0, hP1, hP2]; ring

end SchippersDeriv

/-! ### Canonical radial complex primitive and third-order composition coefficients -/

section DiskIntegralAndComp

/-- Canonical radial complex primitive `∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z)`. -/
noncomputable def diskIntegralZero (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z)

/-- Definitional formula for `diskIntegralZero`. -/
theorem diskIntegralZero_def (g : ℂ → ℂ) (z : ℂ) :
    diskIntegralZero g z = ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z) := by rfl

/-- `diskIntegralZero g` vanishes at `0`. -/
@[simp]
theorem diskIntegralZero_zero (g : ℂ → ℂ) : diskIntegralZero g 0 = 0 := by simp [diskIntegralZero]

/-- Fundamental theorem of calculus for `diskIntegralZero` on `Metric.ball (0 : ℂ) r`. -/
theorem hasDerivAt_diskIntegralZero {g : ℂ → ℂ} {r : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    HasDerivAt (diskIntegralZero g) (g z) z := by
  obtain ⟨G₀, hG₀⟩ := hg.isExactOn_ball
  have hseg : ∀ w ∈ Metric.ball (0 : ℂ) r, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (t : ℂ) * w ∈ Metric.ball (0 : ℂ) r := fun w hw t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht; rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt hw
  have heq : ∀ w ∈ Metric.ball (0 : ℂ) r, diskIntegralZero g w = G₀ w - G₀ 0 := fun w hw ↦ by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ G₀ ((s : ℂ) * w)) (w * g ((t : ℂ) * w)) t := fun t ht ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
        simpa using (hasDerivAt_id' t).ofReal_comp.mul_const w
      exact ((hG₀ _ (hseg w hw t ht)).scomp t hlin).congr_deriv (by rw [smul_eq_mul])
    have hint : IntervalIntegrable (fun t : ℝ ↦ w * g ((t : ℂ) * w)) volume 0 1 :=
      (continuousOn_const.mul (hg.continuousOn.comp
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        (hseg w hw))).intervalIntegrable
    simpa [diskIntegralZero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  exact ((hG₀ z hz).sub_const (G₀ 0)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq)

/-- Complex derivative of `diskIntegralZero g` on `Metric.ball (0 : ℂ) r`. -/
theorem deriv_diskIntegralZero {g : ℂ → ℂ} {r : ℝ} (hg : DifferentiableOn ℂ g (Metric.ball 0 r))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) : deriv (diskIntegralZero g) z = g z :=
  (hasDerivAt_diskIntegralZero hg hz).deriv

/-- Holomorphy of `diskIntegralZero g` on `Metric.ball (0 : ℂ) r`. -/
theorem differentiableOn_diskIntegralZero {g : ℂ → ℂ} {r : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) :
    DifferentiableOn ℂ (diskIntegralZero g) (Metric.ball 0 r) :=
  fun _ hz ↦ (hasDerivAt_diskIntegralZero hg hz).differentiableAt.differentiableWithinAt

/-- Agreement of integrands on `Metric.ball (0 : ℂ) r` implies agreement of `diskIntegralZero`. -/
theorem diskIntegralZero_congr_ball {g₁ g₂ : ℂ → ℂ} {r : ℝ}
    (heq : Set.EqOn g₁ g₂ (Metric.ball 0 r)) :
    Set.EqOn (diskIntegralZero g₁) (diskIntegralZero g₂) (Metric.ball 0 r) := fun z hz ↦ by
  rw [diskIntegralZero_def, diskIntegralZero_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hmem : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz
  rw [heq hmem]

/-- Termwise Maclaurin integration formula for `diskIntegralZero g` (`0 < r`). -/
theorem taylorCoeffZero_diskIntegralZero_succ {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (n : ℕ) :
    Complex.taylorCoeffZero (diskIntegralZero g) (n + 1) =
      Complex.taylorCoeffZero g n / ((n + 1 : ℕ) : ℂ) := by
  have hev : deriv (diskIntegralZero g) =ᶠ[𝓝 (0 : ℂ)] g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr))
      fun _ hz ↦ deriv_diskIntegralZero hg hz
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, iteratedDeriv_succ',
    hev.iteratedDeriv_eq n, Nat.factorial_succ, Nat.cast_mul, div_div, mul_comm]

private lemma taylorCoeffZero_mul_two {A B : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A (Metric.ball 0 1)) (hB : DifferentiableOn ℂ B (Metric.ball 0 1)) :
    Complex.taylorCoeffZero (fun z ↦ A z * B z) 2 =
      Complex.taylorCoeffZero A 2 * Complex.taylorCoeffZero B 0 +
        Complex.taylorCoeffZero A 1 * Complex.taylorCoeffZero B 1 +
        Complex.taylorCoeffZero A 0 * Complex.taylorCoeffZero B 2 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hA_an := hA.analyticAt (isOpen_ball.mem_nhds h0)
  have hB_an := hB.analyticAt (isOpen_ball.mem_nhds h0)
  have hev1 : deriv (fun z ↦ A z * B z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ deriv A z * B z + A z * deriv B z := by
    filter_upwards [hA_an.eventually_analyticAt, hB_an.eventually_analyticAt] with z hAz hBz
    exact (hAz.differentiableAt.hasDerivAt.mul hBz.differentiableAt.hasDerivAt).deriv
  have hd2 : HasDerivAt (fun z ↦ deriv A z * B z + A z * deriv B z)
      ((deriv (deriv A) 0 * B 0 + deriv A 0 * deriv B 0) +
        (deriv A 0 * deriv B 0 + A 0 * deriv (deriv B) 0)) 0 :=
    (hA_an.deriv.differentiableAt.hasDerivAt.mul hB_an.differentiableAt.hasDerivAt).fun_add
      (hA_an.differentiableAt.hasDerivAt.mul hB_an.deriv.differentiableAt.hasDerivAt)
  rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, hev1.deriv_eq, hd2.deriv,
    Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_one,
    Complex.taylorCoeffZero_one, Complex.taylorCoeffZero_zero, Complex.taylorCoeffZero_zero,
    iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]; ring

/-- Third-order Maclaurin coefficient of `G ∘ ω` for holomorphic `G` and Schwarz map `ω`. -/
theorem taylorCoeffZero_comp_three {G ω : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball 0 1))
    (hω : Complex.IsSchwarzMap ω) :
    Complex.taylorCoeffZero (G ∘ ω) 3 =
      Complex.taylorCoeffZero G 1 * Complex.taylorCoeffZero ω 3 +
        2 * Complex.taylorCoeffZero G 2 * Complex.taylorCoeffZero ω 1 *
          Complex.taylorCoeffZero ω 2 +
        Complex.taylorCoeffZero G 3 * Complex.taylorCoeffZero ω 1 ^ 3 := by
  have hG' : DifferentiableOn ℂ (deriv G) (Metric.ball 0 1) := hG.deriv isOpen_ball
  have hω' : DifferentiableOn ℂ (deriv ω) (Metric.ball 0 1) := hω.differentiableOn.deriv isOpen_ball
  have hev : deriv (G ∘ ω) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (deriv G ∘ ω) z * deriv ω z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)] with z hz
    exact (((hG.differentiableAt (isOpen_ball.mem_nhds (hω.mapsTo hz))).hasDerivAt).comp z
      ((hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)).deriv
  obtain ⟨hc0, hc1, hc2⟩ := Complex.taylorCoeffZero_comp_zero_one_two hG' hω
  have hprod := taylorCoeffZero_mul_two (hG'.comp hω.differentiableOn hω.mapsTo) hω'
  have hd3 : Complex.taylorCoeffZero (G ∘ ω) 3 =
      Complex.taylorCoeffZero (fun z ↦ (deriv G ∘ ω) z * deriv ω z) 2 / 3 := by
    rw [Complex.taylorCoeffZero_three, Complex.taylorCoeffZero_two, iteratedDeriv_succ',
      hev.iteratedDeriv_eq 2]; ring
  rw [hd3, hprod, hc0, hc1, hc2]
  simp only [Complex.taylorCoeffZero_zero, Complex.taylorCoeffZero_one, Complex.taylorCoeffZero_two,
    Complex.taylorCoeffZero_three, ← iteratedDeriv_succ', iteratedDeriv_succ, iteratedDeriv_zero]
  ring

/-- Subordination Maclaurin-coefficient expansion up to order `3`. -/
theorem exists_isSchwarzMap_taylorCoeffZero_three {F G : ℂ → ℂ}
    (hsub : Complex.IsSubordinate F G) (hG : DifferentiableOn ℂ G (Metric.ball 0 1)) :
    ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧ Set.EqOn F (G ∘ ω) (Metric.ball 0 1) ∧
      Complex.taylorCoeffZero F 0 = G 0 ∧
      Complex.taylorCoeffZero F 1 =
        Complex.taylorCoeffZero G 1 * Complex.taylorCoeffZero ω 1 ∧
      Complex.taylorCoeffZero F 2 =
        Complex.taylorCoeffZero G 1 * Complex.taylorCoeffZero ω 2 +
          Complex.taylorCoeffZero G 2 * Complex.taylorCoeffZero ω 1 ^ 2 ∧
      Complex.taylorCoeffZero F 3 =
        Complex.taylorCoeffZero G 1 * Complex.taylorCoeffZero ω 3 +
          2 * Complex.taylorCoeffZero G 2 * Complex.taylorCoeffZero ω 1 *
            Complex.taylorCoeffZero ω 2 +
          Complex.taylorCoeffZero G 3 * Complex.taylorCoeffZero ω 1 ^ 3 := by
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hsub
  obtain ⟨hc0, hc1, hc2⟩ := Complex.taylorCoeffZero_comp_zero_one_two hG hω
  exact ⟨ω, hω, heq,
    (Complex.taylorCoeffZero_congr_ball heq 0).trans hc0,
    (Complex.taylorCoeffZero_congr_ball heq 1).trans hc1,
    (Complex.taylorCoeffZero_congr_ball heq 2).trans hc2,
    (Complex.taylorCoeffZero_congr_ball heq 3).trans (taylorCoeffZero_comp_three hG hω)⟩

end DiskIntegralAndComp

/-! ### Rotational helpers on the open unit disk -/

section RotationHelpers

private lemma isSchwarzMap_comp_mul_of_norm_eq_one {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω)
    {u : ℂ} (hu : ‖u‖ = 1) : Complex.IsSchwarzMap (fun z ↦ ω (u * z)) := by
  have hmaps_rot : Set.MapsTo (fun z ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_mul, hu, one_mul]
  exact Complex.isSchwarzMap_iff.mpr
    ⟨hω.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) hmaps_rot,
      hω.mapsTo.comp hmaps_rot, by simp [hω.map_zero]⟩

private lemma isSubordinate_comp_mul_of_norm_eq_one {F Φ : ℂ → ℂ}
    (hsub : Complex.IsSubordinate F Φ) {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.IsSubordinate (fun z ↦ F (u * z)) Φ := by
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hsub
  refine Complex.isSubordinate_iff.mpr
    ⟨fun z ↦ ω (u * z), isSchwarzMap_comp_mul_of_norm_eq_one hω hu, fun z hz ↦ ?_⟩
  exact heq (by rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_mul, hu, one_mul])

private lemma hasDerivAt_comp_rot {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {u z : ℂ} (hu : ‖u‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ u⁻¹ * f (u * w)) (deriv f (u * z)) z := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have huz : u * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_mul, hu, one_mul]
  have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by simpa using (hasDerivAt_id' z).const_mul u
  exact (((hf.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt.comp z hlin).const_mul
    u⁻¹).congr_deriv (by field_simp [hu_ne])

private lemma deriv_comp_rot {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {u z : ℂ} (hu : ‖u‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun w ↦ u⁻¹ * f (u * w)) z = deriv f (u * z) :=
  (hasDerivAt_comp_rot hf hu hz).deriv

private lemma deriv_two_comp_rot {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {u z : ℂ} (hu : ‖u‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (deriv (fun w ↦ u⁻¹ * f (u * w))) z = u * deriv (deriv f) (u * z) := by
  have huz : u * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_mul, hu, one_mul]
  have hev : deriv (fun w ↦ u⁻¹ * f (u * w)) =ᶠ[𝓝 z] fun w ↦ deriv f (u * w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦ deriv_comp_rot hf hu hw
  have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by simpa using (hasDerivAt_id' z).const_mul u
  have hd2 := (((hf.deriv isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds huz)).hasDerivAt.comp z hlin).deriv
  rw [hev.deriv_eq]; exact hd2.trans (mul_comm _ _)

private lemma isNormalizedAnalytic_comp_rot {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {u : ℂ} (hu : ‖u‖ = 1) : Complex.IsNormalizedAnalytic (fun z ↦ u⁻¹ * f (u * z)) := by
  refine Complex.isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦
      (hasDerivAt_comp_rot hf.differentiableOn hu hz).differentiableAt.differentiableWithinAt,
      by simp [hf.map_zero], ?_⟩
  rw [deriv_comp_rot hf.differentiableOn hu (mem_ball_self one_pos), mul_zero, hf.deriv_zero]

private lemma isSchlicht_comp_rot {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.IsSchlicht (fun z ↦ u⁻¹ * f (u * z)) := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  rw [Complex.isSchlicht_iff_isNormalizedAnalytic_and_injOn]
  refine ⟨isNormalizedAnalytic_comp_rot hf.isNormalizedAnalytic hu, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_⟩
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) 1, u * z ∈ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_mul, hu, one_mul]
  exact mul_left_cancel₀ hu_ne
    (hf.injOn (hmem z₁ hz₁) (hmem z₂ hz₂) (mul_left_cancel₀ (inv_ne_zero hu_ne) heq))

/-- Rotational scaling of Maclaurin coefficients: for `u ≠ 0` and `1 ≤ n`, the `n`-th Taylor
coefficient at `0` of `z ↦ u⁻¹ * f (u * z)` equals `u ^ (n - 1) * taylorCoeffZero f n`. -/
theorem taylorCoeffZero_comp_rot (f : ℂ → ℂ) {u : ℂ} (hu : u ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Complex.taylorCoeffZero (fun z ↦ u⁻¹ * f (u * z)) n =
      u ^ (n - 1) * Complex.taylorCoeffZero f n := by
  have hiter : ∀ (k : ℕ) (g : ℂ → ℂ) (z : ℂ),
      iteratedDeriv k (fun w ↦ g (u * w)) z = u ^ k * iteratedDeriv k g (u * z) := by
    intro k; induction k with
    | zero => intro g z; simp
    | succ m ih =>
      intro g z
      have hd : deriv (fun w ↦ g (u * w)) = fun w ↦ u * deriv g (u * w) := funext fun w ↦ by
        by_cases hgd : DifferentiableAt ℂ g (u * w)
        · have hlin : HasDerivAt (fun t : ℂ ↦ u * t) u w := by
            simpa using (hasDerivAt_id' w).const_mul u
          exact (hgd.hasDerivAt.comp w hlin).deriv.trans (mul_comm _ _)
        · have hngd : ¬ DifferentiableAt ℂ (fun t ↦ g (u * t)) w := fun hc ↦ hgd <| by
            have hc' : DifferentiableAt ℂ (fun t ↦ g (u * t)) (u⁻¹ * (u * w)) :=
              (inv_mul_cancel_left₀ hu w).symm ▸ hc
            have hcomp := hc'.comp (u * w) (differentiableAt_id.const_mul u⁻¹)
            exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
              dsimp only [Function.comp_apply]; rw [mul_inv_cancel_left₀ hu])
          rw [deriv_zero_of_not_differentiableAt hgd, deriv_zero_of_not_differentiableAt hngd,
            mul_zero]
      rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, ih (deriv g) z,
        ← iteratedDeriv_succ', pow_succ]; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, iteratedDeriv_const_mul_field,
    hiter (m + 1) f 0, mul_zero, Nat.add_sub_cancel, pow_succ']; field_simp [hu]

/-- Rotational covariance of $\sigma_3(f)(0)$ under `z ↦ u⁻¹ * f (u * z)` (`‖u‖ = 1`). -/
theorem schippersDeriv_three_comp_rot_zero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    schippersDeriv 3 (fun z ↦ u⁻¹ * f (u * z)) 0 = u ^ 2 * schippersDeriv 3 f 0 := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  rw [schippersDeriv_three_zero (isNormalizedAnalytic_comp_rot hf hu), schippersDeriv_three_zero hf,
    taylorCoeffZero_comp_rot f hu_ne (by omega), taylorCoeffZero_comp_rot f hu_ne (by omega)]; ring

/-- Rotational covariance of $\sigma_4(f)(0)$ under `z ↦ u⁻¹ * f (u * z)` (`‖u‖ = 1`). -/
theorem schippersDeriv_four_comp_rot_zero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    schippersDeriv 4 (fun z ↦ u⁻¹ * f (u * z)) 0 = u ^ 3 * schippersDeriv 4 f 0 := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  rw [schippersDeriv_four_zero (isNormalizedAnalytic_comp_rot hf hu), schippersDeriv_four_zero hf,
    taylorCoeffZero_comp_rot f hu_ne (by omega), taylorCoeffZero_comp_rot f hu_ne (by omega),
    taylorCoeffZero_comp_rot f hu_ne (by omega)]; ring

end RotationHelpers

/-! ### Lune kernel and lune-starlike / lune-convex function classes -/

section LuneClasses

/-- The Raina–Sokół lune domain kernel $q(z) = z + \sqrt{1 + z^2}$. -/
noncomputable def luneDomFun (z : ℂ) : ℂ := z + Complex.sqrt (1 + z ^ 2)
/-- Function-level unfolding of `luneDomFun`. -/
theorem luneDomFun_def : luneDomFun = fun z ↦ z + Complex.sqrt (1 + z ^ 2) := by rfl
/-- Pointwise evaluation of `luneDomFun`. -/
@[simp, grind =] theorem luneDomFun_apply (z : ℂ) :
    luneDomFun z = z + Complex.sqrt (1 + z ^ 2) := by rfl
/-- Normalization at the origin: `luneDomFun 0 = 1`. -/
theorem luneDomFun_zero : luneDomFun 0 = 1 := by simp [luneDomFun, Complex.sqrt]

/-- For every `z ∈ Metric.ball (0 : ℂ) 1`, `1 + z ^ 2` has strictly positive real part. -/
theorem one_add_sq_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (1 + z ^ 2).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsq : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have hle : -(z ^ 2).re ≤ ‖z ^ 2‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  rw [Complex.add_re, Complex.one_re]; linarith

/-- For every `z ∈ Metric.ball (0 : ℂ) 1`, `1 + z ^ 2` belongs to `Complex.slitPlane`. -/
theorem one_add_sq_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ^ 2 ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_add_sq_re_pos hz))

/-- `luneDomFun` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_luneDomFun : DifferentiableOn ℂ luneDomFun (Metric.ball 0 1) := by
  refine differentiableOn_id.add fun z hz ↦ ?_
  exact ((Complex.differentiableAt_sqrt (one_add_sq_mem_slitPlane hz)).comp z
    ((differentiableAt_const (1 : ℂ)).add (differentiableAt_id.pow 2))).differentiableWithinAt

/-- `luneDomFun` maps `Metric.ball (0 : ℂ) 1` into `{w : ℂ | 0 < w.re}`. -/
theorem re_luneDomFun_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (luneDomFun z).re := by
  set s : ℂ := Complex.sqrt (1 + z ^ 2)
  have hs_pos : 0 < s.re := (Complex.sqrt_re_pos_iff (1 + z ^ 2)).mpr (one_add_sq_mem_slitPlane hz)
  have hs_sq : s ^ 2 = 1 + z ^ 2 := Complex.sq_sqrt (1 + z ^ 2)
  have hre_sq : s.re ^ 2 - s.im ^ 2 = 1 + z.re ^ 2 - z.im ^ 2 := by
    have h := congrArg Complex.re hs_sq
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.one_re] at h; linarith
  have hnorm_s : s.re ^ 2 + s.im ^ 2 = ‖1 + z ^ 2‖ := by
    have h1 := Complex.normSq_eq_norm_sq s
    rw [Complex.normSq_apply, ← norm_pow, hs_sq] at h1; linarith
  have hnorm_z : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    have h1 := Complex.normSq_eq_norm_sq z; rw [Complex.normSq_apply] at h1; linarith
  have hz_lt : ‖z‖ ^ 2 < 1 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hdiff : 0 < s.re ^ 2 - z.re ^ 2 := by nlinarith [norm_nonneg (1 + z ^ 2)]
  rw [luneDomFun_apply, Complex.add_re]
  rcases le_or_gt 0 z.re with hzre | hzre <;> nlinarith

/-- `luneDomFun` is nonvanishing throughout `Metric.ball (0 : ℂ) 1`. -/
theorem luneDomFun_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : luneDomFun z ≠ 0 :=
  fun h0 ↦ (re_luneDomFun_pos hz).ne' (by rw [h0, Complex.zero_re])

/-- `luneDomFun` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_luneDomFun : Complex.IsNormalizedCaratheodory luneDomFun :=
  Complex.isNormalizedCaratheodory_iff.mpr ⟨Complex.isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_luneDomFun, fun _ hz ↦ (re_luneDomFun_pos hz).le⟩, luneDomFun_zero⟩

/-- Exact quadratic identity `(luneDomFun z)^2 - 1 = 2 * z * luneDomFun z`. -/
theorem luneDomFun_sq_sub_one (z : ℂ) : luneDomFun z ^ 2 - 1 = 2 * z * luneDomFun z := by
  have hsq : (luneDomFun z - z) ^ 2 = 1 + z ^ 2 := by
    rw [luneDomFun_apply, add_sub_cancel_left, Complex.sq_sqrt]
  linear_combination hsq

/-- `luneDomFun` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_luneDomFun : Set.InjOn luneDomFun (Metric.ball 0 1) := by
  intro z₁ _ z₂ hz₂ heq
  have h1 := luneDomFun_sq_sub_one z₁; have h2 := luneDomFun_sq_sub_one z₂
  rw [heq] at h1
  have hdiff : 2 * (z₁ - z₂) * luneDomFun z₂ = 0 := by linear_combination h2 - h1
  rcases mul_eq_zero.mp hdiff with h2z | hw0
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h2z).resolve_left two_ne_zero)
  · exact absurd hw0 (luneDomFun_ne_zero hz₂)

/-- Lune image-domain inequality `‖luneDomFun z ^ 2 - 1‖ < 2 * ‖luneDomFun z‖` on `ball 0 1`. -/
theorem norm_luneDomFun_sq_sub_one_lt {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖luneDomFun z ^ 2 - 1‖ < 2 * ‖luneDomFun z‖ := by
  rw [luneDomFun_sq_sub_one z, norm_mul, norm_mul, Complex.norm_ofNat]
  nlinarith [norm_pos_iff.mpr (luneDomFun_ne_zero hz), mem_ball_zero_iff.mp hz]

private lemma iteratedDeriv_luneDomFun_zero :
    deriv luneDomFun 0 = 1 ∧
      iteratedDeriv 2 luneDomFun 0 = 1 ∧
      iteratedDeriv 3 luneDomFun 0 = 0 := by
  have hq_an :=
    differentiableOn_luneDomFun.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hev1 : (fun z ↦ (luneDomFun z - z) * deriv luneDomFun z) =ᶠ[𝓝 (0 : ℂ)] luneDomFun := by
    filter_upwards [hq_an.eventually_analyticAt] with z hqz
    have hdL : HasDerivAt (fun w ↦ luneDomFun w ^ 2 - 1)
        (2 * luneDomFun z ^ (2 - 1) * deriv luneDomFun z - 0) z :=
      (hqz.differentiableAt.hasDerivAt.pow 2).fun_sub (hasDerivAt_const z (1 : ℂ))
    have hdR : HasDerivAt (fun w ↦ 2 * w * luneDomFun w)
        ((2 * 1) * luneDomFun z + 2 * z * deriv luneDomFun z) z :=
      (((hasDerivAt_id' z).const_mul (2 : ℂ)).mul hqz.differentiableAt.hasDerivAt)
    have hEq := (hdL.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ (luneDomFun_sq_sub_one w).symm)).unique hdR
    linear_combination hEq / 2
  have hq1 : deriv luneDomFun 0 = 1 := by
    have h := hev1.self_of_nhds; dsimp only at h; rw [luneDomFun_zero] at h; linear_combination h
  have hev2 : (fun z ↦ (deriv luneDomFun z - 1) * deriv luneDomFun z +
      (luneDomFun z - z) * deriv (deriv luneDomFun) z) =ᶠ[𝓝 (0 : ℂ)] deriv luneDomFun := by
    filter_upwards [hq_an.eventually_analyticAt, hev1.eventuallyEq_nhds] with z hqz hevz
    exact (((hqz.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_id' z)).mul
      hqz.deriv.differentiableAt.hasDerivAt).deriv.symm.trans hevz.deriv_eq)
  have hq2 : deriv (deriv luneDomFun) 0 = 1 := by
    have h := hev2.self_of_nhds; dsimp only at h; rw [luneDomFun_zero, hq1] at h
    linear_combination h
  have hd3 : HasDerivAt (fun z ↦ (deriv luneDomFun z - 1) * deriv luneDomFun z +
      (luneDomFun z - z) * deriv (deriv luneDomFun) z)
      (((deriv (deriv luneDomFun) 0 - 0) * deriv luneDomFun 0 +
          (deriv luneDomFun 0 - 1) * deriv (deriv luneDomFun) 0) +
        ((deriv luneDomFun 0 - 1) * deriv (deriv luneDomFun) 0 +
          (luneDomFun 0 - 0) * deriv (deriv (deriv luneDomFun)) 0)) 0 :=
    (((hq_an.deriv.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const 0 (1 : ℂ))).mul
      hq_an.deriv.differentiableAt.hasDerivAt).fun_add
      ((hq_an.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_id' 0)).mul
        hq_an.deriv.deriv.differentiableAt.hasDerivAt))
  have hq3 : deriv (deriv (deriv luneDomFun)) 0 = 0 := by
    have hEq := hd3.deriv.symm.trans hev2.deriv_eq
    rw [luneDomFun_zero, hq1, hq2] at hEq; linear_combination hEq
  refine ⟨hq1, ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hq2]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hq3]

/-- Zeroth Maclaurin coefficient of `luneDomFun`: `1`. -/
theorem taylorCoeffZero_luneDomFun_zero : Complex.taylorCoeffZero luneDomFun 0 = 1 := by
  rw [Complex.taylorCoeffZero_zero, luneDomFun_zero]
/-- First Maclaurin coefficient of `luneDomFun`: `1`. -/
theorem taylorCoeffZero_luneDomFun_one : Complex.taylorCoeffZero luneDomFun 1 = 1 := by
  rw [Complex.taylorCoeffZero_one, iteratedDeriv_luneDomFun_zero.1]
/-- Second Maclaurin coefficient of `luneDomFun`: `1 / 2`. -/
theorem taylorCoeffZero_luneDomFun_two : Complex.taylorCoeffZero luneDomFun 2 = 1 / 2 := by
  rw [Complex.taylorCoeffZero_two, iteratedDeriv_luneDomFun_zero.2.1]
/-- Third Maclaurin coefficient of `luneDomFun`: `0`. -/
theorem taylorCoeffZero_luneDomFun_three : Complex.taylorCoeffZero luneDomFun 3 = 0 := by
  rw [Complex.taylorCoeffZero_three, iteratedDeriv_luneDomFun_zero.2.2, zero_div]

/-- The Raina–Sokół lune-starlike class $\mathcal{S}_{\leftmoon}^*$. -/
def IsLuneStarlike (f : ℂ → ℂ) : Prop :=
  Complex.IsSchlicht f ∧ Complex.IsSubordinate (Complex.logDerivNormalized f) luneDomFun
/-- Definitional formula for `IsLuneStarlike`. -/
theorem isLuneStarlike_def (f : ℂ → ℂ) : IsLuneStarlike f ↔
    Complex.IsSchlicht f ∧ Complex.IsSubordinate (Complex.logDerivNormalized f) luneDomFun := by rfl
/-- Definitional characterization of `IsLuneStarlike`. -/
@[simp, grind =] theorem isLuneStarlike_iff {f : ℂ → ℂ} : IsLuneStarlike f ↔
    Complex.IsSchlicht f ∧ Complex.IsSubordinate (Complex.logDerivNormalized f) luneDomFun := by rfl
/-- Every lune-starlike function belongs to `Complex.IsSchlicht`. -/
theorem IsLuneStarlike.isSchlicht {f : ℂ → ℂ} (hf : IsLuneStarlike f) : Complex.IsSchlicht f := hf.1
/-- Every lune-starlike function has `logDerivNormalized f` subordinate to `luneDomFun`. -/
theorem IsLuneStarlike.isSubordinate {f : ℂ → ℂ} (hf : IsLuneStarlike f) :
    Complex.IsSubordinate (Complex.logDerivNormalized f) luneDomFun := hf.2
/-- Every lune-starlike function belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsLuneStarlike.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsLuneStarlike f) :
    Complex.IsNormalizedAnalytic f := hf.1.isNormalizedAnalytic
/-- Every lune-starlike function has nonvanishing derivative on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLuneStarlike.deriv_ne_zero {f : ℂ → ℂ} (hf : IsLuneStarlike f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hf.1.differentiableOn isOpen_ball hf.1.injOn hz

/-- Equivalence between `IsLuneStarlike` and `Complex.IsMaMindaStarlike luneDomFun`. -/
theorem isLuneStarlike_iff_isMaMindaStarlike {f : ℂ → ℂ} :
    IsLuneStarlike f ↔ Complex.IsMaMindaStarlike luneDomFun f :=
  ⟨fun hf ↦ Complex.isMaMindaStarlike_iff.mpr
      ⟨hf.isNormalizedAnalytic, fun _ hz ↦ hf.1.dslope_ne_zero hz, hf.2⟩,
    fun hm ↦ ⟨hm.isSchlicht isNormalizedCaratheodory_luneDomFun, hm.isSubordinate⟩⟩

/-- Membership in `IsLuneStarlike` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLuneStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsLuneStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsLuneStarlike f₂ :=
  isLuneStarlike_iff_isMaMindaStarlike.mpr
    ((isLuneStarlike_iff_isMaMindaStarlike.mp hf).congr heq)

/-- Punctured-disk characterization of `IsLuneStarlike` via `z * deriv f z / f z`. -/
theorem isLuneStarlike_iff_mul_deriv_div {f : ℂ → ℂ} :
    IsLuneStarlike f ↔
      Complex.IsSchlicht f ∧ ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → z * deriv f z / f z = luneDomFun (ω z) := by
  refine ⟨fun ⟨hf, hsub⟩ ↦ ⟨hf, ?_⟩,
    fun ⟨hf, ω, hω, hpunct⟩ ↦ ⟨hf, Complex.isSubordinate_iff.mpr ⟨ω, hω, fun z hz ↦ ?_⟩⟩⟩
  · obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hsub
    exact ⟨ω, hω, fun z hz hz0 ↦
      (hf.logDerivNormalized_eq_mul_deriv_div hz hz0).symm.trans (heq hz)⟩
  · by_cases hz0 : z = 0
    · subst hz0; simp [hω.map_zero]
    · rw [hf.logDerivNormalized_eq_mul_deriv_div hz hz0, Function.comp_apply, hpunct z hz hz0]

/-- Rotational invariance of `IsLuneStarlike` under `z ↦ u⁻¹ * f (u * z)` (`‖u‖ = 1`). -/
theorem IsLuneStarlike.comp_rot {f : ℂ → ℂ} (hf : IsLuneStarlike f) {u : ℂ} (hu : ‖u‖ = 1) :
    IsLuneStarlike (fun z ↦ u⁻¹ * f (u * z)) := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  rw [isLuneStarlike_iff_mul_deriv_div] at hf ⊢
  obtain ⟨hfS, ω, hω, hpunct⟩ := hf
  refine ⟨isSchlicht_comp_rot hfS hu, fun z ↦ ω (u * z),
    isSchwarzMap_comp_mul_of_norm_eq_one hω hu, fun z hz hz0 ↦ ?_⟩
  have huz : u * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_mul, hu, one_mul]
  rw [deriv_comp_rot hfS.differentiableOn hu hz, ← hpunct (u * z) huz (mul_ne_zero hu_ne hz0)]
  field_simp [hu_ne]

/-- Positive witness: the identity map belongs to `IsLuneStarlike`. -/
theorem isLuneStarlike_id : IsLuneStarlike id :=
  isLuneStarlike_iff_isMaMindaStarlike.mpr
    (Complex.isMaMindaStarlike_id_of_map_zero_eq_one luneDomFun_zero)
/-- Negative witness: no constant function belongs to `IsLuneStarlike`. -/
theorem not_isLuneStarlike_const (c : ℂ) : ¬ IsLuneStarlike (fun _ ↦ c) :=
  fun hf ↦ Complex.not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic
/-- Positive non-vacuity witness for `IsLuneStarlike`. -/
theorem exists_isLuneStarlike : ∃ f : ℂ → ℂ, IsLuneStarlike f := ⟨id, isLuneStarlike_id⟩
/-- Negative non-tautology witness for `IsLuneStarlike`. -/
theorem exists_not_isLuneStarlike : ∃ f : ℂ → ℂ, ¬ IsLuneStarlike f :=
  ⟨fun _ ↦ 0, not_isLuneStarlike_const 0⟩

/-- Explicit ODE realization of a lune-starlike function associated to a Schwarz map `ω`. -/
noncomputable def luneStarlikeRealize (ω : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * Complex.exp (diskIntegralZero (dslope (fun t ↦ luneDomFun (ω t) - 1) 0) z)
/-- Definitional formula for `luneStarlikeRealize`. -/
theorem luneStarlikeRealize_def (ω : ℂ → ℂ) (z : ℂ) : luneStarlikeRealize ω z =
    z * Complex.exp (diskIntegralZero (dslope (fun t ↦ luneDomFun (ω t) - 1) 0) z) := by rfl
/-- `luneStarlikeRealize ω` vanishes at `0`. -/
@[simp] theorem luneStarlikeRealize_zero (ω : ℂ → ℂ) : luneStarlikeRealize ω 0 = 0 := by
  simp [luneStarlikeRealize]

private lemma hasDerivAt_exp_luneIntegral {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let ψ : ℂ → ℂ := dslope (fun t ↦ luneDomFun (ω t) - 1) 0
    let E : ℂ → ℂ := fun ζ ↦ Complex.exp (diskIntegralZero ψ ζ)
    HasDerivAt E (E z * ψ z) z := by
  intro ψ E
  have hu_diff : DifferentiableOn ℂ (fun t ↦ luneDomFun (ω t) - 1) (Metric.ball 0 1) :=
    (differentiableOn_luneDomFun.comp hω.differentiableOn hω.mapsTo).sub (differentiableOn_const 1)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hu_diff
  exact (hasDerivAt_diskIntegralZero hψ_diff hz).cexp

/-- The normalized logarithmic derivative of `luneStarlikeRealize ω` equals `luneDomFun ∘ ω`. -/
theorem logDerivNormalized_luneStarlikeRealize {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.logDerivNormalized (luneStarlikeRealize ω) z = luneDomFun (ω z) := by
  let u : ℂ → ℂ := fun t ↦ luneDomFun (ω t) - 1
  let ψ : ℂ → ℂ := dslope u 0
  let E : ℂ → ℂ := fun ζ ↦ Complex.exp (diskIntegralZero ψ ζ)
  have hdf0 : HasDerivAt (luneStarlikeRealize ω) (1 * E 0 + 0 * (E 0 * ψ 0)) 0 :=
    (hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_exp_luneIntegral hω (mem_ball_self one_pos))
  have hdslope : dslope (luneStarlikeRealize ω) 0 = E := funext fun w ↦ by
    by_cases hw0 : w = 0
    · subst hw0; rw [dslope_same, hdf0.deriv]; simp [E]
    · rw [dslope_of_ne _ hw0, slope_def_field, luneStarlikeRealize_zero, sub_zero, sub_zero,
        luneStarlikeRealize_def, mul_div_cancel_left₀ _ hw0]
  have hu0 : u 0 = 0 := by simp [u, hω.map_zero]
  have hmul_ψ : z * ψ z = u z := by
    have h := sub_smul_dslope u 0 z; rwa [sub_zero, smul_eq_mul, hu0, sub_zero] at h
  rw [Complex.logDerivNormalized_def, hdslope, (hasDerivAt_exp_luneIntegral hω hz).deriv,
    ← mul_assoc, mul_comm z (E z), mul_assoc, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _),
    hmul_ψ]; simp [u]

/-- For every Schwarz map `ω`, `luneStarlikeRealize ω` belongs to `IsLuneStarlike`. -/
theorem isLuneStarlike_luneStarlikeRealize {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    IsLuneStarlike (luneStarlikeRealize ω) := by
  let ψ : ℂ → ℂ := dslope (fun t ↦ luneDomFun (ω t) - 1) 0
  let E : ℂ → ℂ := fun ζ ↦ Complex.exp (diskIntegralZero ψ ζ)
  have hdf : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (luneStarlikeRealize ω) (1 * E z + z * (E z * ψ z)) z :=
    fun z hz ↦ (hasDerivAt_id' z).mul (hasDerivAt_exp_luneIntegral hω hz)
  have hnorm : Complex.IsNormalizedAnalytic (luneStarlikeRealize ω) :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hdf z hz).differentiableAt.differentiableWithinAt,
        luneStarlikeRealize_zero ω, by rw [(hdf 0 (mem_ball_self one_pos)).deriv]; simp [E]⟩
  have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (luneStarlikeRealize ω) 0 z ≠ 0 :=
    fun z _ ↦ by
      by_cases hz0 : z = 0
      · subst hz0; rw [hnorm.dslope_zero]; exact one_ne_zero
      · rw [hnorm.dslope_eq_div hz0, luneStarlikeRealize_def, mul_div_cancel_left₀ _ hz0]
        exact Complex.exp_ne_zero _
  exact isLuneStarlike_iff_isMaMindaStarlike.mpr (Complex.isMaMindaStarlike_iff.mpr
    ⟨hnorm, hdslope_ne, Complex.isSubordinate_iff.mpr
      ⟨ω, hω, fun _ hz ↦ logDerivNormalized_luneStarlikeRealize hω hz⟩⟩)

/-- The Raina–Sokół lune-convex class $\mathcal{C}_{\leftmoon}$. -/
def IsLuneConvex (f : ℂ → ℂ) : Prop :=
  Complex.IsSchlicht f ∧
    Complex.IsSubordinate (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) luneDomFun
/-- Definitional formula for `IsLuneConvex`. -/
theorem isLuneConvex_def (f : ℂ → ℂ) : IsLuneConvex f ↔ Complex.IsSchlicht f ∧
    Complex.IsSubordinate (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) luneDomFun := by rfl
/-- Definitional characterization of `IsLuneConvex`. -/
@[simp, grind =] theorem isLuneConvex_iff {f : ℂ → ℂ} : IsLuneConvex f ↔ Complex.IsSchlicht f ∧
    Complex.IsSubordinate (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) luneDomFun := by rfl
/-- Every lune-convex function belongs to `Complex.IsSchlicht`. -/
theorem IsLuneConvex.isSchlicht {f : ℂ → ℂ} (hf : IsLuneConvex f) : Complex.IsSchlicht f := hf.1
/-- Every lune-convex function has `z ↦ 1 + z * f''(z) / f'(z)` subordinate to `luneDomFun`. -/
theorem IsLuneConvex.isSubordinate {f : ℂ → ℂ} (hf : IsLuneConvex f) :
    Complex.IsSubordinate (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) luneDomFun := hf.2
/-- Every lune-convex function belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsLuneConvex.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsLuneConvex f) :
    Complex.IsNormalizedAnalytic f := hf.1.isNormalizedAnalytic
/-- Every lune-convex function has nonvanishing derivative on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLuneConvex.deriv_ne_zero {f : ℂ → ℂ} (hf : IsLuneConvex f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hf.1.differentiableOn isOpen_ball hf.1.injOn hz

/-- Equivalence between `IsLuneConvex` and `Complex.IsMaMindaConvex luneDomFun`. -/
theorem isLuneConvex_iff_isMaMindaConvex {f : ℂ → ℂ} :
    IsLuneConvex f ↔ Complex.IsMaMindaConvex luneDomFun f :=
  ⟨fun hf ↦ Complex.isMaMindaConvex_iff.mpr
      ⟨hf.isNormalizedAnalytic, fun _ hz ↦ hf.deriv_ne_zero hz, hf.2⟩,
    fun hm ↦ ⟨hm.isSchlicht isNormalizedCaratheodory_luneDomFun, hm.isSubordinate⟩⟩

/-- Membership in `IsLuneConvex` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLuneConvex.congr {f₁ f₂ : ℂ → ℂ} (hf : IsLuneConvex f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsLuneConvex f₂ :=
  isLuneConvex_iff_isMaMindaConvex.mpr ((isLuneConvex_iff_isMaMindaConvex.mp hf).congr heq)

/-- Every function in `IsLuneConvex` maps `Metric.ball (0 : ℂ) 1` onto a real-convex domain. -/
theorem IsLuneConvex.convex_image_ball {f : ℂ → ℂ} (hf : IsLuneConvex f) :
    Convex ℝ (f '' Metric.ball 0 1) :=
  (isLuneConvex_iff_isMaMindaConvex.mp hf).convex_image_ball isNormalizedCaratheodory_luneDomFun

private lemma dslope_mul_deriv_eqOn {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.IsNormalizedAnalytic (fun z ↦ z * deriv f z) ∧
      Set.EqOn (dslope (fun z ↦ z * deriv f z) 0) (deriv f) (Metric.ball 0 1) := by
  have hF_d : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w ↦ w * deriv f w) (1 * deriv f z + z * deriv (deriv f) z) z :=
    fun z hz ↦ (hasDerivAt_id' z).mul (((hf.differentiableOn.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt)
  have hF_norm : Complex.IsNormalizedAnalytic (fun z ↦ z * deriv f z) :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hF_d z hz).differentiableAt.differentiableWithinAt,
        by simp, by rw [(hF_d 0 (mem_ball_self one_pos)).deriv]; simp [hf.deriv_zero]⟩
  refine ⟨hF_norm, fun z _ ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; rw [hF_norm.dslope_zero, hf.deriv_zero]
  · rw [hF_norm.dslope_eq_div hz0, mul_div_cancel_left₀ _ hz0]

/-- Alexander duality between `IsLuneConvex` and `IsLuneStarlike`. -/
theorem isLuneConvex_iff_isLuneStarlike_mul_deriv {f : ℂ → ℂ} :
    IsLuneConvex f ↔
      Complex.IsNormalizedAnalytic f ∧ IsLuneStarlike (fun z ↦ z * deriv f z) := by
  rw [isLuneConvex_iff_isMaMindaConvex, isLuneStarlike_iff_isMaMindaStarlike,
    Complex.isMaMindaConvex_iff, Complex.isMaMindaStarlike_iff]
  refine ⟨fun ⟨hf, hne, hsub⟩ ↦ ?_, fun ⟨hf, _, hne, hsub⟩ ↦ ?_⟩
  · obtain ⟨hF_norm, hdslope⟩ := dslope_mul_deriv_eqOn hf
    refine ⟨hf, hF_norm, fun z hz ↦ by rw [hdslope hz]; exact hne z hz,
      hsub.congr_left fun z hz ↦ ?_⟩
    rw [Complex.logDerivNormalized_def, hdslope hz,
      (hdslope.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
  · obtain ⟨_, hdslope⟩ := dslope_mul_deriv_eqOn hf
    refine ⟨hf, fun z hz ↦ by rw [← hdslope hz]; exact hne z hz, hsub.congr_left fun z hz ↦ ?_⟩
    rw [Complex.logDerivNormalized_def, hdslope hz,
      (hdslope.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]

/-- Rotational invariance of `IsLuneConvex` under `z ↦ u⁻¹ * f (u * z)` (`‖u‖ = 1`). -/
theorem IsLuneConvex.comp_rot {f : ℂ → ℂ} (hf : IsLuneConvex f) {u : ℂ} (hu : ‖u‖ = 1) :
    IsLuneConvex (fun z ↦ u⁻¹ * f (u * z)) := by
  refine ⟨isSchlicht_comp_rot hf.1 hu,
    (isSubordinate_comp_mul_of_norm_eq_one hf.2 hu).congr_left fun z hz ↦ ?_⟩
  dsimp only
  rw [deriv_comp_rot hf.1.differentiableOn hu hz, deriv_two_comp_rot hf.1.differentiableOn hu hz]
  ring

/-- Positive witness: the identity map belongs to `IsLuneConvex`. -/
theorem isLuneConvex_id : IsLuneConvex id :=
  isLuneConvex_iff_isMaMindaConvex.mpr
    (Complex.isMaMindaConvex_id_of_map_zero_eq_one luneDomFun_zero)
/-- Negative witness: no constant function belongs to `IsLuneConvex`. -/
theorem not_isLuneConvex_const (c : ℂ) : ¬ IsLuneConvex (fun _ ↦ c) :=
  fun hf ↦ Complex.not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic
/-- Positive non-vacuity witness for `IsLuneConvex`. -/
theorem exists_isLuneConvex : ∃ f : ℂ → ℂ, IsLuneConvex f := ⟨id, isLuneConvex_id⟩
/-- Negative non-tautology witness for `IsLuneConvex`. -/
theorem exists_not_isLuneConvex : ∃ f : ℂ → ℂ, ¬ IsLuneConvex f :=
  ⟨fun _ ↦ 0, not_isLuneConvex_const 0⟩

/-- Explicit two-stage integral realization of a lune-convex function associated to `ω`. -/
noncomputable def luneConvexRealize (ω : ℂ → ℂ) : ℂ → ℂ :=
  diskIntegralZero
    (fun ζ ↦ Complex.exp (diskIntegralZero (dslope (fun t ↦ luneDomFun (ω t) - 1) 0) ζ))
/-- Definitional formula for `luneConvexRealize`. -/
theorem luneConvexRealize_def (ω : ℂ → ℂ) : luneConvexRealize ω =
    diskIntegralZero (fun ζ ↦
      Complex.exp (diskIntegralZero (dslope (fun t ↦ luneDomFun (ω t) - 1) 0) ζ)) := by rfl
/-- `luneConvexRealize ω` vanishes at `0`. -/
@[simp] theorem luneConvexRealize_zero (ω : ℂ → ℂ) : luneConvexRealize ω 0 = 0 :=
  diskIntegralZero_zero _

/-- First derivative of `luneConvexRealize ω` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_luneConvexRealize {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (luneConvexRealize ω) z =
      Complex.exp (diskIntegralZero (dslope (fun t ↦ luneDomFun (ω t) - 1) 0) z) := by
  have hE_diff : DifferentiableOn ℂ
      (fun ζ ↦ Complex.exp (diskIntegralZero (dslope (fun t ↦ luneDomFun (ω t) - 1) 0) ζ))
      (Metric.ball 0 1) :=
    fun _ hζ ↦ (hasDerivAt_exp_luneIntegral hω hζ).differentiableAt.differentiableWithinAt
  exact deriv_diskIntegralZero hE_diff hz

/-- Second-order differential identity for `luneConvexRealize ω` on `Metric.ball (0 : ℂ) 1`. -/
theorem one_add_mul_deriv_div_luneConvexRealize {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv (luneConvexRealize ω)) z / deriv (luneConvexRealize ω) z =
      luneDomFun (ω z) := by
  let u : ℂ → ℂ := fun t ↦ luneDomFun (ω t) - 1
  let ψ : ℂ → ℂ := dslope u 0
  let E : ℂ → ℂ := fun ζ ↦ Complex.exp (diskIntegralZero ψ ζ)
  have hev : deriv (luneConvexRealize ω) =ᶠ[𝓝 z] E :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦ deriv_luneConvexRealize hω hw
  have hu0 : u 0 = 0 := by simp [u, hω.map_zero]
  have hmul_ψ : z * ψ z = u z := by
    have h := sub_smul_dslope u 0 z; rwa [sub_zero, smul_eq_mul, hu0, sub_zero] at h
  rw [deriv_luneConvexRealize hω hz, hev.deriv_eq, (hasDerivAt_exp_luneIntegral hω hz).deriv,
    ← mul_assoc, mul_comm z (E z), mul_assoc, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _),
    hmul_ψ]; simp [u]

/-- For every Schwarz map `ω`, `luneConvexRealize ω` belongs to `IsLuneConvex`. -/
theorem isLuneConvex_luneConvexRealize {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    IsLuneConvex (luneConvexRealize ω) := by
  have hE_diff : DifferentiableOn ℂ
      (fun ζ ↦ Complex.exp (diskIntegralZero (dslope (fun t ↦ luneDomFun (ω t) - 1) 0) ζ))
      (Metric.ball 0 1) :=
    fun _ hζ ↦ (hasDerivAt_exp_luneIntegral hω hζ).differentiableAt.differentiableWithinAt
  have hnorm : Complex.IsNormalizedAnalytic (luneConvexRealize ω) :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨differentiableOn_diskIntegralZero hE_diff, luneConvexRealize_zero ω, by
        rw [deriv_luneConvexRealize hω (mem_ball_self one_pos)]; simp⟩
  refine isLuneConvex_iff_isLuneStarlike_mul_deriv.mpr ⟨hnorm, ?_⟩
  exact (isLuneStarlike_luneStarlikeRealize hω).congr fun z hz ↦ by
    dsimp only [luneStarlikeRealize]; rw [deriv_luneConvexRealize hω hz]

end LuneClasses

/-! ### Bean kernel and bean bounded-turning function class -/

section BeanClass

private lemma cos_ge_deg_six (t : ℝ) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  suffices h_nonneg : ∀ x : ℝ, 0 ≤ x →
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x by
    rcases le_total 0 t with ht | ht
    · exact h_nonneg t ht
    · have h := h_nonneg (-t) (neg_nonneg.mpr ht); rw [Real.cos_neg] at h
      linarith [show (-t) ^ 2 = t ^ 2 by ring, show (-t) ^ 4 = t ^ 4 by ring,
        show (-t) ^ 6 = t ^ 6 by ring, h]
  intro x hx
  have step : ∀ {g g' : ℝ → ℝ}, (∀ s : ℝ, HasDerivAt g (g' s) s) → g 0 = 0 →
      (∀ s : ℝ, 0 ≤ s → 0 ≤ g' s) → ∀ s : ℝ, 0 ≤ s → 0 ≤ g s := by
    intro g g' hd hg0 hpos s hs
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Ici] at hu; rw [(hd u).deriv]; exact hpos u hu.le)
    exact hg0 ▸ hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs hs
  have h3 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hpos
    · simp
    · linarith [Real.sin_gt_sub_cube hpos]
  have h4 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s :=
    step (fun s ↦ ((((hasDerivAt_const s (1 : ℝ)).fun_sub
      (((hasDerivAt_id' s).pow 2).div_const 2)).fun_add
        (((hasDerivAt_id' s).pow 4).div_const 24)).fun_sub
          (Real.hasDerivAt_cos s)).congr_deriv (by ring)) (by simp) h3
  have h5 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s :=
    step (fun s ↦ ((((hasDerivAt_id' s).fun_sub
      (((hasDerivAt_id' s).pow 3).div_const 6)).fun_add
        (((hasDerivAt_id' s).pow 5).div_const 120)).fun_sub
          (Real.hasDerivAt_sin s)).congr_deriv (by ring)) (by simp) h4
  have h6 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) :=
    step (fun s ↦ ((Real.hasDerivAt_cos s).fun_sub
      ((((hasDerivAt_const s (1 : ℝ)).fun_sub
        (((hasDerivAt_id' s).pow 2).div_const 2)).fun_add
          (((hasDerivAt_id' s).pow 4).div_const 24)).fun_sub
            (((hasDerivAt_id' s).pow 6).div_const 720))).congr_deriv (by ring)) (by simp) h5
  linarith [h6 x hx]

private lemma exp_ge_deg_three (s : ℝ) : 1 + s + s ^ 2 / 2 + s ^ 3 / 6 ≤ Real.exp s := by
  let g₂ : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2)
  have hg₂_d : ∀ u : ℝ, HasDerivAt g₂ (Real.exp u - (1 + u)) u := fun u ↦
    ((Real.hasDerivAt_exp u).fun_sub
      (((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).fun_add
        (((hasDerivAt_id' u).pow 2).div_const 2))).congr_deriv (by ring)
  have hg₂_mono : Monotone g₂ := monotone_of_deriv_nonneg (fun u ↦ (hg₂_d u).differentiableAt)
    (fun u ↦ by rw [(hg₂_d u).deriv]; linarith [Real.add_one_le_exp u])
  have hg₂0 : g₂ 0 = 0 := by simp [g₂]
  let g₃ : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)
  have hg₃_d : ∀ u : ℝ, HasDerivAt g₃ (g₂ u) u := fun u ↦
    ((Real.hasDerivAt_exp u).fun_sub
      ((((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).fun_add
        (((hasDerivAt_id' u).pow 2).div_const 2)).fun_add
          (((hasDerivAt_id' u).pow 3).div_const 6))).congr_deriv (by dsimp [g₂]; ring)
  have hg₃_cont : Continuous g₃ := continuous_iff_continuousAt.mpr fun u ↦ (hg₃_d u).continuousAt
  have hg₃0 : g₃ 0 = 0 := by simp [g₃]
  rcases le_total 0 s with hs | hs
  · have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hg₃_cont.continuousOn
      (fun u _ ↦ (hg₃_d u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Ici] at hu; rw [(hg₃_d u).deriv]; exact hg₂0 ▸ hg₂_mono hu.le)
    have h := hg₃0 ▸ hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs hs; dsimp [g₃] at h; linarith
  · have hanti := antitoneOn_of_deriv_nonpos (convex_Iic 0) hg₃_cont.continuousOn
      (fun u _ ↦ (hg₃_d u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Iic] at hu; rw [(hg₃_d u).deriv]; exact hg₂0 ▸ hg₂_mono hu.le)
    have h := hg₃0 ▸ hanti hs (show (0 : ℝ) ∈ Iic 0 from le_rfl) hs; dsimp [g₃] at h; linarith

/-- The Nandhini–Sruthakeerthi bean domain kernel $\mathfrak{B}(z) = \sqrt{1 + \tanh z}$. -/
noncomputable def beanDomFun (z : ℂ) : ℂ := Complex.sqrt (1 + Complex.tanh z)
/-- Function-level unfolding of `beanDomFun`. -/
theorem beanDomFun_def : beanDomFun = fun z ↦ Complex.sqrt (1 + Complex.tanh z) := by rfl
/-- Pointwise evaluation of `beanDomFun`. -/
@[simp, grind =] theorem beanDomFun_apply (z : ℂ) :
    beanDomFun z = Complex.sqrt (1 + Complex.tanh z) := by rfl
/-- Normalization at the origin: `beanDomFun 0 = 1`. -/
theorem beanDomFun_zero : beanDomFun 0 = 1 := by simp [beanDomFun, Complex.sqrt]

/-- For every `z ∈ Metric.ball (0 : ℂ) 1`, `1 + Complex.exp (-2 * z)` has positive real part. -/
theorem re_one_add_exp_neg_two_mul_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + Complex.exp (-2 * z)).re := by
  have hz_norm : z.re ^ 2 + z.im ^ 2 < 1 := by
    have hns := Complex.normSq_eq_norm_sq z; rw [Complex.normSq_apply] at hns
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hy_le : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.re]
  have hcos := cos_ge_deg_six (2 * z.im)
  have hcos' : 1 - 2 * z.im ^ 2 + (26 / 45 : ℝ) * z.im ^ 4 ≤ Real.cos (2 * z.im) := by
    have hy6 : z.im ^ 6 ≤ z.im ^ 4 := by nlinarith [sq_nonneg (z.im ^ 2)]
    linarith
  have hQ_gt : 1 - 2 * (1 - z.re ^ 2) + (26 / 45 : ℝ) * (1 - z.re ^ 2) ^ 2 <
      1 - 2 * z.im ^ 2 + (26 / 45 : ℝ) * z.im ^ 4 := by
    have hdiff : (1 - 2 * z.im ^ 2 + (26 / 45 : ℝ) * z.im ^ 4) -
        (1 - 2 * (1 - z.re ^ 2) + (26 / 45 : ℝ) * (1 - z.re ^ 2) ^ 2) =
        ((1 - z.re ^ 2) - z.im ^ 2) * (2 - (26 / 45 : ℝ) * ((1 - z.re ^ 2) + z.im ^ 2)) := by ring
    nlinarith [sq_nonneg z.re]
  have hexp := exp_ge_deg_three (2 * z.re)
  have hsum_pos : 0 < Real.exp (2 * z.re) + Real.cos (2 * z.im) := by
    have hpoly : 0 < (1 + (2 * z.re) + (2 * z.re) ^ 2 / 2 + (2 * z.re) ^ 3 / 6) +
        (1 - 2 * (1 - z.re ^ 2) + (26 / 45 : ℝ) * (1 - z.re ^ 2) ^ 2) := by
      nlinarith [sq_nonneg (5 * z.re ^ 2 + 6 * z.re + 3), sq_nonneg (62 * z.re + 27),
        sq_nonneg (z.re ^ 2)]
    linarith
  have hre : (1 + Complex.exp (-2 * z)).re =
      Real.exp (-2 * z.re) * (Real.exp (2 * z.re) + Real.cos (2 * z.im)) := by
    rw [Complex.add_re, Complex.one_re, Complex.exp_re]
    have hre_neg : (-2 * z).re = -2 * z.re := by simp
    have him_neg : (-2 * z).im = -(2 * z.im) := by simp
    rw [hre_neg, him_neg, Real.cos_neg, mul_add, ← Real.exp_add,
      show -2 * z.re + 2 * z.re = 0 by ring, Real.exp_zero]
  rw [hre]; exact mul_pos (Real.exp_pos _) hsum_pos

/-- `1 + Complex.exp (-2 * z)` is nonvanishing on `Metric.ball (0 : ℂ) 1`. -/
theorem one_add_exp_neg_two_mul_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + Complex.exp (-2 * z) ≠ 0 :=
  fun h0 ↦ (re_one_add_exp_neg_two_mul_pos hz).ne' (by rw [h0, Complex.zero_re])

/-- `Complex.cosh z` is nonvanishing throughout `Metric.ball (0 : ℂ) 1`. -/
theorem cosh_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.cosh z ≠ 0 := by
  have h2cosh : 2 * Complex.cosh z = Complex.exp z * (1 + Complex.exp (-2 * z)) := by
    rw [Complex.two_cosh, mul_add, mul_one, ← Complex.exp_add]; congr 2; ring
  intro hc0
  have hmul : Complex.exp z * (1 + Complex.exp (-2 * z)) = 0 := by rw [← h2cosh, hc0, mul_zero]
  exact one_add_exp_neg_two_mul_ne_zero hz
    ((mul_eq_zero.mp hmul).resolve_left (Complex.exp_ne_zero z))

/-- Exponential rational form `1 + Complex.tanh z = 2 / (1 + Complex.exp (-2 * z))` on `ball 0 1`.
-/
theorem one_add_tanh_eq_two_div {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + Complex.tanh z = 2 / (1 + Complex.exp (-2 * z)) := by
  have hcosh := cosh_ne_zero_of_mem_ball hz
  have h1e := one_add_exp_neg_two_mul_ne_zero hz
  have h2cosh : 2 * Complex.cosh z = Complex.exp z * (1 + Complex.exp (-2 * z)) := by
    rw [Complex.two_cosh, mul_add, mul_one, ← Complex.exp_add]; congr 2; ring
  have hcs : Complex.cosh z + Complex.sinh z = Complex.exp z := Complex.cosh_add_sinh z
  set u : ℂ := Complex.exp (-2 * z)
  rw [Complex.tanh_eq_sinh_div_cosh]; field_simp [hcosh, h1e]
  linear_combination (1 + u) * hcs - h2cosh

/-- For every `z ∈ Metric.ball (0 : ℂ) 1`, `1 + Complex.tanh z` has strictly positive real part. -/
theorem re_one_add_tanh_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + Complex.tanh z).re := by
  rw [one_add_tanh_eq_two_div hz]
  set w : ℂ := 1 + Complex.exp (-2 * z)
  have hw_re : 0 < w.re := re_one_add_exp_neg_two_mul_pos hz
  have hw_ns : 0 < Complex.normSq w := Complex.normSq_pos.mpr (one_add_exp_neg_two_mul_ne_zero hz)
  rw [show (2 : ℂ) / w = ((2 : ℝ) : ℂ) / w by norm_num, Complex.div_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos zero_lt_two hw_re) hw_ns

/-- For every `z ∈ Metric.ball (0 : ℂ) 1`, `1 + Complex.tanh z` belongs to `Complex.slitPlane`. -/
theorem one_add_tanh_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + Complex.tanh z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_one_add_tanh_pos hz))

private lemma differentiableAt_one_add_tanh {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (fun w ↦ 1 + Complex.tanh w) z := by
  have heq : (fun w ↦ 1 + Complex.tanh w) = fun w ↦ 1 + Complex.sinh w / Complex.cosh w :=
    funext fun w ↦ by rw [Complex.tanh_eq_sinh_div_cosh]
  rw [heq]
  exact (differentiableAt_const (1 : ℂ)).add
    ((Complex.differentiable_sinh z).div (Complex.differentiable_cosh z)
      (cosh_ne_zero_of_mem_ball hz))

/-- `beanDomFun` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_beanDomFun : DifferentiableOn ℂ beanDomFun (Metric.ball 0 1) :=
  fun z hz ↦ ((Complex.differentiableAt_sqrt (one_add_tanh_mem_slitPlane hz)).comp z
    (differentiableAt_one_add_tanh hz)).differentiableWithinAt

/-- `beanDomFun` maps `Metric.ball (0 : ℂ) 1` into `{w : ℂ | 0 < w.re}`. -/
theorem re_beanDomFun_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (beanDomFun z).re :=
  (Complex.sqrt_re_pos_iff (1 + Complex.tanh z)).mpr (one_add_tanh_mem_slitPlane hz)

/-- `beanDomFun` is nonvanishing throughout `Metric.ball (0 : ℂ) 1`. -/
theorem beanDomFun_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : beanDomFun z ≠ 0 :=
  fun h0 ↦ (re_beanDomFun_pos hz).ne' (by rw [h0, Complex.zero_re])

/-- `beanDomFun` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_beanDomFun : Complex.IsNormalizedCaratheodory beanDomFun :=
  Complex.isNormalizedCaratheodory_iff.mpr ⟨Complex.isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_beanDomFun, fun _ hz ↦ (re_beanDomFun_pos hz).le⟩, beanDomFun_zero⟩

/-- `beanDomFun` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_beanDomFun : Set.InjOn beanDomFun (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hsq : beanDomFun z₁ ^ 2 = beanDomFun z₂ ^ 2 := congrArg (· ^ 2) heq
  rw [beanDomFun_apply, beanDomFun_apply, Complex.sq_sqrt, Complex.sq_sqrt,
    one_add_tanh_eq_two_div hz₁, one_add_tanh_eq_two_div hz₂] at hsq
  have h1 := one_add_exp_neg_two_mul_ne_zero hz₁; have h2 := one_add_exp_neg_two_mul_ne_zero hz₂
  have hexp_eq : Complex.exp (-2 * z₁) = Complex.exp (-2 * z₂) := by
    rw [div_eq_div_iff h1 h2] at hsq; linear_combination -hsq / 2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have hdiff : z₂ - z₁ = (k : ℂ) * (Real.pi * Complex.I) := by linear_combination hk / 2
  have hnorm_lt : |(k : ℝ)| * Real.pi < 2 := by
    have hn : ‖(k : ℂ) * (Real.pi * Complex.I)‖ = |(k : ℝ)| * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg Real.pi_pos.le]
    have htri := norm_sub_le z₂ z₁
    have hz₁_lt := mem_ball_zero_iff.mp hz₁
    have hz₂_lt := mem_ball_zero_iff.mp hz₂
    rw [← hn, ← hdiff]; linarith
  have hk_abs : |(k : ℝ)| < 1 := by nlinarith [Real.two_le_pi, abs_nonneg (k : ℝ)]
  have hk0 : k = 0 := by
    have hi1 : k < 1 := by exact_mod_cast (abs_lt.mp hk_abs).2
    have hi2 : -1 < k := by exact_mod_cast (abs_lt.mp hk_abs).1
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hdiff
  exact (sub_eq_zero.mp hdiff).symm

/-- Lower modulus bound `2 / (1 + Real.exp 2) < ‖beanDomFun z‖ ^ 2` on `Metric.ball (0 : ℂ) 1`. -/
theorem two_div_one_add_exp_two_lt_norm_beanDomFun_sq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    2 / (1 + Real.exp 2) < ‖beanDomFun z‖ ^ 2 := by
  rw [← norm_pow, beanDomFun_apply, Complex.sq_sqrt, one_add_tanh_eq_two_div hz, norm_div,
    Complex.norm_ofNat]
  have hden_pos : 0 < ‖1 + Complex.exp (-2 * z)‖ :=
    norm_pos_iff.mpr (one_add_exp_neg_two_mul_ne_zero hz)
  have hre_lt : (-2 * z).re < 2 := by
    have hle : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z)
    have hre : (-2 * z).re = 2 * (-z.re) := by simp
    linarith [mem_ball_zero_iff.mp hz]
  have hden_lt : ‖1 + Complex.exp (-2 * z)‖ < 1 + Real.exp 2 := by
    have htri := norm_add_le (1 : ℂ) (Complex.exp (-2 * z))
    rw [norm_one, Complex.norm_exp] at htri; linarith [Real.exp_lt_exp.mpr hre_lt]
  exact div_lt_div_of_pos_left zero_lt_two hden_pos hden_lt

private lemma two_mul_deriv_beanDomFun_eq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    2 * deriv beanDomFun z = 2 * beanDomFun z - beanDomFun z ^ 3 := by
  let g : ℂ → ℂ := fun w ↦ 1 + Complex.tanh w
  let u : ℂ → ℂ := fun w ↦ Complex.exp (-2 * w)
  have hg_eq : (fun w ↦ 2 * (1 + u w)⁻¹) =ᶠ[𝓝 z] g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
      dsimp only [g, u]; rw [one_add_tanh_eq_two_div hw, div_eq_mul_inv]
  have hu_d : HasDerivAt (fun w : ℂ ↦ 1 + u w) (0 + u z * (-2 * 1)) z :=
    (hasDerivAt_const z (1 : ℂ)).fun_add (((hasDerivAt_id' z).const_mul (-2 : ℂ)).cexp)
  have h1e_ne : 1 + u z ≠ 0 := one_add_exp_neg_two_mul_ne_zero hz
  have hg_d : HasDerivAt g (g z * (2 - g z)) z := by
    refine (((hu_d.inv h1e_ne).const_mul (2 : ℂ)).congr_of_eventuallyEq hg_eq.symm).congr_deriv ?_
    have hgz : g z = 2 / (1 + u z) := one_add_tanh_eq_two_div hz
    rw [hgz]; field_simp [h1e_ne]; ring
  have hB_d : HasDerivAt beanDomFun (deriv beanDomFun z) z :=
    (differentiableOn_beanDomFun.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hB2_d : HasDerivAt (fun w ↦ beanDomFun w ^ 2)
      (2 * beanDomFun z ^ (2 - 1) * deriv beanDomFun z) z := hB_d.pow 2
  have hEq := (hB2_d.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ (Complex.sq_sqrt (1 + Complex.tanh w)).symm)).unique hg_d
  have hgz : g z = beanDomFun z ^ 2 := (Complex.sq_sqrt (1 + Complex.tanh z)).symm
  rw [hgz, pow_one] at hEq
  have hmul : beanDomFun z *
      (2 * deriv beanDomFun z - (2 * beanDomFun z - beanDomFun z ^ 3)) = 0 := by
    linear_combination hEq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (beanDomFun_ne_zero hz))

private lemma iteratedDeriv_beanDomFun_zero :
    deriv beanDomFun 0 = 1 / 2 ∧
      iteratedDeriv 2 beanDomFun 0 = -1 / 4 ∧
      iteratedDeriv 3 beanDomFun 0 = -5 / 8 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hB_an := differentiableOn_beanDomFun.analyticAt (isOpen_ball.mem_nhds h0)
  have hev1 : (fun z ↦ 2 * deriv beanDomFun z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 2 * beanDomFun z - beanDomFun z ^ 3 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun _ hz ↦ two_mul_deriv_beanDomFun_eq hz
  have hb1 : deriv beanDomFun 0 = 1 / 2 := by
    have h := hev1.self_of_nhds; dsimp only at h; rw [beanDomFun_zero] at h
    linear_combination h / 2
  have hev2 : (fun z ↦ 2 * deriv (deriv beanDomFun) z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (2 - 3 * beanDomFun z ^ 2) * deriv beanDomFun z := by
    filter_upwards [hB_an.eventually_analyticAt, hev1.eventuallyEq_nhds] with z hBz hevz
    have hL := (hBz.deriv.differentiableAt.hasDerivAt.const_mul (2 : ℂ)).deriv
    have hR := ((hBz.differentiableAt.hasDerivAt.const_mul (2 : ℂ)).fun_sub
      (hBz.differentiableAt.hasDerivAt.pow 3)).deriv
    linear_combination hL.symm.trans (hevz.deriv_eq.trans hR)
  have hb2 : deriv (deriv beanDomFun) 0 = -1 / 4 := by
    have h := hev2.self_of_nhds; dsimp only at h; rw [beanDomFun_zero, hb1] at h
    linear_combination h / 2
  have hd3L : HasDerivAt (fun z ↦ 2 * deriv (deriv beanDomFun) z)
      (2 * deriv (deriv (deriv beanDomFun)) 0) 0 :=
    hB_an.deriv.deriv.differentiableAt.hasDerivAt.const_mul (2 : ℂ)
  have hd3R : HasDerivAt (fun z ↦ (2 - 3 * beanDomFun z ^ 2) * deriv beanDomFun z)
      ((0 - 3 * (2 * beanDomFun 0 ^ (2 - 1) * deriv beanDomFun 0)) * deriv beanDomFun 0 +
        (2 - 3 * beanDomFun 0 ^ 2) * deriv (deriv beanDomFun) 0) 0 :=
    ((hasDerivAt_const (0 : ℂ) (2 : ℂ)).fun_sub
      ((hB_an.differentiableAt.hasDerivAt.pow 2).const_mul (3 : ℂ))).mul
        hB_an.deriv.differentiableAt.hasDerivAt
  have hb3 : deriv (deriv (deriv beanDomFun)) 0 = -5 / 8 := by
    have hEq := hd3L.deriv.symm.trans (hev2.deriv_eq.trans hd3R.deriv)
    rw [beanDomFun_zero, hb1, hb2] at hEq; linear_combination hEq / 2
  refine ⟨hb1, ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hb2]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hb3]

/-- Zeroth Maclaurin coefficient of `beanDomFun`: `1`. -/
theorem taylorCoeffZero_beanDomFun_zero : Complex.taylorCoeffZero beanDomFun 0 = 1 := by
  rw [Complex.taylorCoeffZero_zero, beanDomFun_zero]
/-- First Maclaurin coefficient of `beanDomFun`: `1 / 2`. -/
theorem taylorCoeffZero_beanDomFun_one : Complex.taylorCoeffZero beanDomFun 1 = 1 / 2 := by
  rw [Complex.taylorCoeffZero_one, iteratedDeriv_beanDomFun_zero.1]
/-- Second Maclaurin coefficient of `beanDomFun`: `-1 / 8`. -/
theorem taylorCoeffZero_beanDomFun_two : Complex.taylorCoeffZero beanDomFun 2 = -1 / 8 := by
  rw [Complex.taylorCoeffZero_two, iteratedDeriv_beanDomFun_zero.2.1]; norm_num
/-- Third Maclaurin coefficient of `beanDomFun`: `-5 / 48`. -/
theorem taylorCoeffZero_beanDomFun_three : Complex.taylorCoeffZero beanDomFun 3 = -5 / 48 := by
  rw [Complex.taylorCoeffZero_three, iteratedDeriv_beanDomFun_zero.2.2]; norm_num

/-- The Nandhini–Sruthakeerthi bean bounded-turning class $\mathcal{BT}_{\mathfrak{B}}$. -/
def IsBeanBoundedTurning (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧ Complex.IsSubordinate (deriv f) beanDomFun
/-- Definitional formula for `IsBeanBoundedTurning`. -/
theorem isBeanBoundedTurning_def (f : ℂ → ℂ) : IsBeanBoundedTurning f ↔
    Complex.IsNormalizedAnalytic f ∧ Complex.IsSubordinate (deriv f) beanDomFun := by rfl
/-- Definitional characterization of `IsBeanBoundedTurning`. -/
@[simp, grind =] theorem isBeanBoundedTurning_iff {f : ℂ → ℂ} : IsBeanBoundedTurning f ↔
    Complex.IsNormalizedAnalytic f ∧ Complex.IsSubordinate (deriv f) beanDomFun := by rfl
/-- Every function in `IsBeanBoundedTurning` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsBeanBoundedTurning.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    Complex.IsNormalizedAnalytic f := hf.1
/-- Every function in `IsBeanBoundedTurning` satisfies `deriv f ≺ beanDomFun`. -/
theorem IsBeanBoundedTurning.isSubordinate {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    Complex.IsSubordinate (deriv f) beanDomFun := hf.2

/-- Membership in `IsBeanBoundedTurning` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBeanBoundedTurning.congr {f₁ f₂ : ℂ → ℂ} (hf : IsBeanBoundedTurning f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsBeanBoundedTurning f₂ :=
  ⟨hf.1.congr heq,
    hf.2.congr_left fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq⟩

/-- Every function in `IsBeanBoundedTurning` belongs to `Complex.IsNoshiroWarschawski`. -/
theorem IsBeanBoundedTurning.isNoshiroWarschawski {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    Complex.IsNoshiroWarschawski f := by
  obtain ⟨ω, hω, hsub⟩ := Complex.isSubordinate_iff.mp hf.2
  refine Complex.isNoshiroWarschawski_iff_deriv_re_pos.mpr ⟨hf.1, fun z hz ↦ ?_⟩
  rw [hsub hz, Function.comp_apply]; exact re_beanDomFun_pos (hω.mapsTo hz)

/-- Every function in `IsBeanBoundedTurning` is univalent (`Complex.IsSchlicht`). -/
theorem IsBeanBoundedTurning.isSchlicht {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    Complex.IsSchlicht f := hf.isNoshiroWarschawski.isSchlicht
/-- Every function in `IsBeanBoundedTurning` has nonvanishing derivative on `ball 0 1`. -/
theorem IsBeanBoundedTurning.deriv_ne_zero {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hf.1.differentiableOn isOpen_ball hf.isSchlicht.injOn hz

/-- Rotational invariance of `IsBeanBoundedTurning` under `z ↦ u⁻¹ * f (u * z)` (`‖u‖ = 1`). -/
theorem IsBeanBoundedTurning.comp_rot {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) {u : ℂ}
    (hu : ‖u‖ = 1) : IsBeanBoundedTurning (fun z ↦ u⁻¹ * f (u * z)) :=
  ⟨isNormalizedAnalytic_comp_rot hf.1 hu,
    (isSubordinate_comp_mul_of_norm_eq_one hf.2 hu).congr_left
      fun _ hz ↦ (deriv_comp_rot hf.1.differentiableOn hu hz).symm⟩

/-- Positive witness: the identity map belongs to `IsBeanBoundedTurning`. -/
theorem isBeanBoundedTurning_id : IsBeanBoundedTurning id :=
  ⟨Complex.isNormalizedAnalytic_id, Complex.isSubordinate_iff.mpr
    ⟨fun _ ↦ 0, Complex.isSchwarzMap_zero, fun _ _ ↦ by simp⟩⟩
/-- Negative witness: no constant function belongs to `IsBeanBoundedTurning`. -/
theorem not_isBeanBoundedTurning_const (c : ℂ) : ¬ IsBeanBoundedTurning (fun _ ↦ c) :=
  fun hf ↦ Complex.not_isNormalizedAnalytic_const c hf.1
/-- Positive non-vacuity witness for `IsBeanBoundedTurning`. -/
theorem exists_isBeanBoundedTurning : ∃ f : ℂ → ℂ, IsBeanBoundedTurning f :=
  ⟨id, isBeanBoundedTurning_id⟩
/-- Negative non-tautology witness for `IsBeanBoundedTurning`. -/
theorem exists_not_isBeanBoundedTurning : ∃ f : ℂ → ℂ, ¬ IsBeanBoundedTurning f :=
  ⟨fun _ ↦ 0, not_isBeanBoundedTurning_const 0⟩

/-- Explicit integral realization of a bean bounded-turning function associated to `ω`. -/
noncomputable def beanRealize (ω : ℂ → ℂ) : ℂ → ℂ := diskIntegralZero (beanDomFun ∘ ω)
/-- Definitional formula for `beanRealize`. -/
theorem beanRealize_def (ω : ℂ → ℂ) : beanRealize ω = diskIntegralZero (beanDomFun ∘ ω) := by rfl
/-- `beanRealize ω` vanishes at `0`. -/
@[simp] theorem beanRealize_zero (ω : ℂ → ℂ) : beanRealize ω 0 = 0 := diskIntegralZero_zero _

/-- Complex derivative of `beanRealize ω` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_beanRealize {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (beanRealize ω) z = beanDomFun (ω z) :=
  deriv_diskIntegralZero (differentiableOn_beanDomFun.comp hω.differentiableOn hω.mapsTo) hz

/-- For every Schwarz map `ω`, `beanRealize ω` belongs to `IsBeanBoundedTurning`. -/
theorem isBeanBoundedTurning_beanRealize {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    IsBeanBoundedTurning (beanRealize ω) := by
  have hg_diff : DifferentiableOn ℂ (beanDomFun ∘ ω) (Metric.ball 0 1) :=
    differentiableOn_beanDomFun.comp hω.differentiableOn hω.mapsTo
  refine ⟨Complex.isNormalizedAnalytic_iff.mpr
      ⟨differentiableOn_diskIntegralZero hg_diff, beanRealize_zero ω, ?_⟩,
    Complex.isSubordinate_iff.mpr ⟨ω, hω, fun _ hz ↦ deriv_beanRealize hω hz⟩⟩
  rw [deriv_beanRealize hω (mem_ball_self one_pos), hω.map_zero, beanDomFun_zero]

end BeanClass

end Papers.arxiv_2608_06667
