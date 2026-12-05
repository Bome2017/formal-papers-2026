module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berthold-Georg Englert, "Thomas-Fermi
   equation revisited: A variation on a theme by Majorana", arXiv:2603.29482 (v2),
   https://arxiv.org/abs/2603.29482v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29482.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Majorana's First-Order Reduction for Neutral Atoms (Case (i))

Reduction of the second-order Thomas--Fermi differential equation for neutral atoms to Majorana's
first-order differential equation in scale-invariant variables, boundary slope at $t = 1$,
parametric quadrature reconstruction of $(x, F(x), F'(x))$, and the asymptotic amplitude formula
for $\beta$ via the regularized integral $\overline{U}$.

## Main declarations

- `Papers.arxiv_2603_29482.homR_div_homP_deriv`,
  `Papers.arxiv_2603_29482.homR_of_homP_hasDerivAt`: first-order differential equation for
  $R(P)$.
- `Papers.arxiv_2603_29482.homPQR_tendsto_atTop_neutral`: asymptotic $x \to \infty$ limits of
  $P, Q, R$ on neutral Thomas--Fermi solutions.
- `Papers.arxiv_2603_29482.majoranaCase1ODE`,
  `Papers.arxiv_2603_29482.IsMajoranaCase1Solution`,
  `Papers.arxiv_2603_29482.tf_to_majoranaCase1`,
  `Papers.arxiv_2603_29482.majoranaCase1_deriv_at_one`: Majorana's first-order differential
  equation and endpoint slope $u'(1) = -2(1-\gamma) = -(9-\sqrt{73})$.
- `Papers.arxiv_2603_29482.majoranaU`, `Papers.arxiv_2603_29482.reconstructX1`,
  `Papers.arxiv_2603_29482.reconstructF1`,
  `Papers.arxiv_2603_29482.reconstructNegF1Deriv`,
  `Papers.arxiv_2603_29482.reconstruct_solves_tf`: quadrature reconstruction of $x$, $F(x)$,
  and $-F'(x)$ (`\label{eq:M5c}`--`\label{eq:M5d2}`).
- `Papers.arxiv_2603_29482.majoranaUBar`,
  `Papers.arxiv_2603_29482.reconstruct_beta_formula`,
  `Papers.arxiv_2603_29482.log_beta_eq_two_gamma_UBar`,
  `Papers.arxiv_2603_29482.oa4_prefactor_eq`: asymptotic coefficient
  $\beta = 6 \cdot 12^{2\gamma/3} e^{-2\gamma \overline{U}}$ and exponential prefactor identities.

## Source correspondence

- Compiled source `TFM-arXiv-v2.tex` (`arXiv:2603.29482v2`),
  Section 4 (`\label{sec:majo1}`, `\label{eq:M3}`--`\label{eq:M5f}`).

## Formalization Notes

- None in Section 4.
-/

public section

namespace Papers.arxiv_2603_29482

open Filter Topology MeasureTheory

/-! ### Differential Equation for $R(P)$ -/

private lemma homR_div_homP_algebra {P R : ℝ} (hP : 0 < P) :
    ((4 / 3 : ℝ) * R ^ 2 * P ^ ((2 / 3 : ℝ)) - P ^ ((1 / 3 : ℝ))) /
        ((3 / 2 : ℝ) * P - (1 / 2 : ℝ) * P ^ ((5 / 3 : ℝ)) * R) =
      -(2 / 3 : ℝ) * P ^ (-(2 / 3 : ℝ)) * (3 - 4 * P ^ ((1 / 3 : ℝ)) * R ^ 2) /
        (3 - P ^ ((2 / 3 : ℝ)) * R) := by
  have hP23_eq : P ^ ((2 / 3 : ℝ)) = P ^ ((1 / 3 : ℝ)) * P ^ ((1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hP]; norm_num
  have hP53_eq : P ^ ((5 / 3 : ℝ)) = P * P ^ ((2 / 3 : ℝ)) := by
    calc
      P ^ ((5 / 3 : ℝ)) = P ^ ((1 : ℝ) + (2 / 3 : ℝ)) := by norm_num
      _ = P ^ (1 : ℝ) * P ^ ((2 / 3 : ℝ)) := Real.rpow_add hP _ _
      _ = P * P ^ ((2 / 3 : ℝ)) := by simp
  have hPneg23_eq : P ^ ((1 / 3 : ℝ)) / P = P ^ (-(2 / 3 : ℝ)) := by
    calc
      P ^ ((1 / 3 : ℝ)) / P = P ^ ((1 / 3 : ℝ)) * P ^ (-(1 : ℝ)) := by
        rw [div_eq_mul_inv, Real.rpow_neg_one]
      _ = P ^ ((1 / 3 : ℝ) + -(1 : ℝ)) := (Real.rpow_add hP _ _).symm
      _ = P ^ (-(2 / 3 : ℝ)) := by norm_num
  have hnum :
      (4 / 3 : ℝ) * R ^ 2 * P ^ ((2 / 3 : ℝ)) - P ^ ((1 / 3 : ℝ)) =
        -(1 / 3 : ℝ) * P ^ ((1 / 3 : ℝ)) * (3 - 4 * P ^ ((1 / 3 : ℝ)) * R ^ 2) := by
    rw [hP23_eq]; ring
  have hden_eq :
      (3 / 2 : ℝ) * P - (1 / 2 : ℝ) * P ^ ((5 / 3 : ℝ)) * R =
        (1 / 2 : ℝ) * P * (3 - P ^ ((2 / 3 : ℝ)) * R) := by
    rw [hP53_eq]; ring
  rw [hnum, hden_eq]
  have hPne : P ≠ 0 := hP.ne'
  calc
    (-(1 / 3 : ℝ) * P ^ ((1 / 3 : ℝ)) * (3 - 4 * P ^ ((1 / 3 : ℝ)) * R ^ 2)) /
        ((1 / 2 : ℝ) * P * (3 - P ^ ((2 / 3 : ℝ)) * R))
      = -(2 / 3 : ℝ) * (P ^ ((1 / 3 : ℝ)) / P) * (3 - 4 * P ^ ((1 / 3 : ℝ)) * R ^ 2) /
          (3 - P ^ ((2 / 3 : ℝ)) * R) := by
        field_simp [hPne]
    _ = -(2 / 3 : ℝ) * P ^ (-(2 / 3 : ℝ)) * (3 - 4 * P ^ ((1 / 3 : ℝ)) * R ^ 2) /
          (3 - P ^ ((2 / 3 : ℝ)) * R) := by
        rw [hPneg23_eq]

/-- Quotient of derivatives $R'(x)/P'(x)$ along a positive Thomas--Fermi solution.
-/
theorem homR_div_homP_deriv {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hf : IsTFOn f (Set.Ioi 0)) :
    deriv (homR f) x / deriv (homP f) x =
      -(2 / 3 : ℝ) * homP f x ^ (-(2 / 3 : ℝ)) *
        (3 - 4 * homP f x ^ ((1 / 3 : ℝ)) * homR f x ^ 2) /
        (3 - homP f x ^ ((2 / 3 : ℝ)) * homR f x) := by
  have hdP := (homP_log_deriv_R hx hpos hf).deriv
  have hdR := (homR_log_deriv_P hx hpos hf).deriv
  rw [hdR, hdP, mul_div_mul_left _ _ (inv_ne_zero hx.ne')]
  exact homR_div_homP_algebra (homP_pos hx hpos)

/-- Differential equation
$\frac{dR}{dP} = -\frac{2}{3} P^{-2/3} \frac{3 - 4 P^{1/3} R^2}{3 - P^{2/3} R}$
when $R(x) = R_{\mathrm{of}\,P}(P(x))$ near $x$. -/
theorem homR_of_homP_hasDerivAt {f R_of_P : ℝ → ℝ} {x R' : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hf : IsTFOn f (Set.Ioi 0))
    (hden : 3 - homP f x ^ ((2 / 3 : ℝ)) * homR f x ≠ 0)
    (hrel : ∀ᶠ y in nhds x, R_of_P (homP f y) = homR f y)
    (hR' : HasDerivAt R_of_P R' (homP f x)) :
    R' =
      -(2 / 3 : ℝ) * homP f x ^ (-(2 / 3 : ℝ)) *
        (3 - 4 * homP f x ^ ((1 / 3 : ℝ)) * homR f x ^ 2) /
        (3 - homP f x ^ ((2 / 3 : ℝ)) * homR f x) := by
  have hdP := homP_log_deriv_R hx hpos hf
  have hcomp : HasDerivAt (R_of_P ∘ homP f) (R' * deriv (homP f) x) x := by
    simpa [hdP.deriv] using hR'.comp x hdP
  have hrel' : (R_of_P ∘ homP f) =ᶠ[nhds x] homR f := hrel
  have hcomp_eq : R' * deriv (homP f) x = deriv (homR f) x :=
    (hcomp.congr_of_eventuallyEq hrel'.symm).deriv.symm
  have hP := homP_pos hx hpos
  have hP53_eq : homP f x ^ ((5 / 3 : ℝ)) = homP f x * homP f x ^ ((2 / 3 : ℝ)) := by
    calc
      homP f x ^ ((5 / 3 : ℝ)) = homP f x ^ ((1 : ℝ) + (2 / 3 : ℝ)) := by norm_num
      _ = homP f x ^ (1 : ℝ) * homP f x ^ ((2 / 3 : ℝ)) := Real.rpow_add hP _ _
      _ = homP f x * homP f x ^ ((2 / 3 : ℝ)) := by simp
  have hdP_ne : deriv (homP f) x ≠ 0 := by
    rw [hdP.deriv]
    have hfac :
        x⁻¹ * ((3 / 2 : ℝ) * homP f x - (1 / 2 : ℝ) * homP f x ^ ((5 / 3 : ℝ)) * homR f x) =
          x⁻¹ * ((1 / 2 : ℝ) * homP f x * (3 - homP f x ^ ((2 / 3 : ℝ)) * homR f x)) := by
      rw [hP53_eq]; ring
    rw [hfac]
    exact mul_ne_zero (inv_ne_zero hx.ne')
      (mul_ne_zero (mul_ne_zero (by norm_num) hP.ne') hden)
  calc
    R' = deriv (homR f) x / deriv (homP f) x := eq_div_of_mul_eq hdP_ne hcomp_eq
    _ = -(2 / 3 : ℝ) * homP f x ^ (-(2 / 3 : ℝ)) *
          (3 - 4 * homP f x ^ ((1 / 3 : ℝ)) * homR f x ^ 2) /
          (3 - homP f x ^ ((2 / 3 : ℝ)) * homR f x) :=
        homR_div_homP_deriv hx hpos hf

/-! ### Majorana's First-Order Equation -/

/-- Right-hand side of Majorana's first-order differential equation for Case (i):
$\frac{du}{dt} = -8 \frac{1 - t u^2}{1 - t^2 u}$. -/
@[expose] noncomputable def majoranaCase1ODE (t u : ℝ) : ℝ :=
  -8 * (1 - t * u ^ 2) / (1 - t ^ 2 * u)

lemma majoranaCase1ODE_def :
    majoranaCase1ODE = fun t u => -8 * (1 - t * u ^ 2) / (1 - t ^ 2 * u) := rfl

@[simp]
lemma majoranaCase1ODE_apply (t u : ℝ) :
    majoranaCase1ODE t u = -8 * (1 - t * u ^ 2) / (1 - t ^ 2 * u) := rfl

/-- Boundary value problem on $[0, 1]$ for Majorana's function $u(t)$ in Case (i) with initial
slope parameter $B$ (`\label{eq:M5a}`--`\label{eq:M5b}`). -/
@[expose] def IsMajoranaCase1Solution (u : ℝ → ℝ) (B : ℝ) : Prop :=
  DifferentiableOn ℝ u (Set.Ioo 0 1) ∧
  ContinuousOn u (Set.Icc 0 1) ∧
  u 1 = 1 ∧
  u 0 = (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B ∧
  (∀ t ∈ Set.Icc 0 1, 0 < u t) ∧
  (∀ t ∈ Set.Ico 0 1, 0 < 1 - t ^ 2 * u t) ∧
  ∀ t ∈ Set.Ioo 0 1, HasDerivAt u (majoranaCase1ODE t (u t)) t

lemma isMajoranaCase1Solution_def (u : ℝ → ℝ) (B : ℝ) :
    IsMajoranaCase1Solution u B ↔
      DifferentiableOn ℝ u (Set.Ioo 0 1) ∧
      ContinuousOn u (Set.Icc 0 1) ∧
      u 1 = 1 ∧
      u 0 = (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B ∧
      (∀ t ∈ Set.Icc 0 1, 0 < u t) ∧
      (∀ t ∈ Set.Ico 0 1, 0 < 1 - t ^ 2 * u t) ∧
      ∀ t ∈ Set.Ioo 0 1, HasDerivAt u (majoranaCase1ODE t (u t)) t := Iff.rfl

lemma IsMajoranaCase1Solution.differentiableOn {u : ℝ → ℝ} {B : ℝ}
    (hu : IsMajoranaCase1Solution u B) : DifferentiableOn ℝ u (Set.Ioo 0 1) := hu.1

lemma IsMajoranaCase1Solution.continuousOn {u : ℝ → ℝ} {B : ℝ}
    (hu : IsMajoranaCase1Solution u B) : ContinuousOn u (Set.Icc 0 1) := hu.2.1

lemma IsMajoranaCase1Solution.at_one {u : ℝ → ℝ} {B : ℝ}
    (hu : IsMajoranaCase1Solution u B) : u 1 = 1 := hu.2.2.1

lemma IsMajoranaCase1Solution.at_zero {u : ℝ → ℝ} {B : ℝ}
    (hu : IsMajoranaCase1Solution u B) : u 0 = (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B := hu.2.2.2.1

lemma IsMajoranaCase1Solution.pos {u : ℝ → ℝ} {B : ℝ}
    (hu : IsMajoranaCase1Solution u B) {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 0 < u t :=
  hu.2.2.2.2.1 t ht

lemma IsMajoranaCase1Solution.denom_pos {u : ℝ → ℝ} {B : ℝ}
    (hu : IsMajoranaCase1Solution u B) {t : ℝ} (ht : t ∈ Set.Ico 0 1) : 0 < 1 - t ^ 2 * u t :=
  hu.2.2.2.2.2.1 t ht

lemma IsMajoranaCase1Solution.hasDerivAt {u : ℝ → ℝ} {B : ℝ}
    (hu : IsMajoranaCase1Solution u B) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt u (majoranaCase1ODE t (u t)) t :=
  hu.2.2.2.2.2.2 t ht

private lemma rpow_twelve_five_thirds_mul :
    (12 : ℝ) ^ ((5 / 3 : ℝ)) * ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) = 36 := by
  have h12 : (0 : ℝ) ≤ 12 := by norm_num
  have h316 : (0 : ℝ) ≤ 3 / 16 := by norm_num
  have hpow :
      ((12 : ℝ) ^ ((5 / 3 : ℝ)) * ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))) ^ (3 : ℝ) = 36 ^ (3 : ℝ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg h12 _) (Real.rpow_nonneg h316 _),
      ← Real.rpow_mul h12, ← Real.rpow_mul h316]
    norm_num
  have hnonneg : 0 ≤ (12 : ℝ) ^ ((5 / 3 : ℝ)) * ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) := by positivity
  calc
    (12 : ℝ) ^ ((5 / 3 : ℝ)) * ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))
      = (((12 : ℝ) ^ ((5 / 3 : ℝ)) * ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))) ^ (3 : ℝ)) ^
          ((1 / 3 : ℝ)) := by
        rw [← Real.rpow_mul hnonneg]; norm_num
    _ = (36 ^ (3 : ℝ)) ^ ((1 / 3 : ℝ)) := by rw [hpow]
    _ = 36 := by rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 36)]; norm_num

private lemma rpow_three_sixteenths_coeff :
    (4 / 3 : ℝ) * (((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))) ^ 2 * (12 : ℝ) ^ ((2 / 3 : ℝ)) =
      (12 : ℝ) ^ ((1 / 3 : ℝ)) := by
  have h316 : (0 : ℝ) ≤ 3 / 16 := by norm_num
  have h12 : (0 : ℝ) ≤ 12 := by norm_num
  have hpow :
      ((4 / 3 : ℝ) * (((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))) ^ 2 * (12 : ℝ) ^ ((2 / 3 : ℝ))) ^ (3 : ℝ) =
        ((12 : ℝ) ^ ((1 / 3 : ℝ))) ^ (3 : ℝ) := by
    rw [← Real.rpow_natCast (((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))) 2, ← Real.rpow_mul h316,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg h12 _),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg h316 _),
      ← Real.rpow_mul h316, ← Real.rpow_mul h12, ← Real.rpow_mul h12]
    norm_num
  have hnonneg :
      0 ≤ (4 / 3 : ℝ) * (((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))) ^ 2 * (12 : ℝ) ^ ((2 / 3 : ℝ)) := by
    positivity
  calc
    (4 / 3 : ℝ) * (((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))) ^ 2 * (12 : ℝ) ^ ((2 / 3 : ℝ))
      = (((4 / 3 : ℝ) * (((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))) ^ 2 * (12 : ℝ) ^ ((2 / 3 : ℝ))) ^
          (3 : ℝ)) ^ ((1 / 3 : ℝ)) := by
        rw [← Real.rpow_mul hnonneg]; norm_num
    _ = (((12 : ℝ) ^ ((1 / 3 : ℝ))) ^ (3 : ℝ)) ^ ((1 / 3 : ℝ)) := by rw [hpow]
    _ = (12 : ℝ) ^ ((1 / 3 : ℝ)) := by
        rw [← Real.rpow_mul (Real.rpow_nonneg h12 _)]; norm_num

private lemma rpow_twelve_div_three_sixteenths :
    (12 : ℝ) ^ ((1 / 3 : ℝ)) / ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) = 4 := by
  have h316 : (0 : ℝ) < 3 / 16 := by norm_num
  have h316_ne : ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h316 _).ne'
  have hmul : 4 * ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) = (12 : ℝ) ^ ((1 / 3 : ℝ)) := by
    have hpow : (4 * ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))) ^ (3 : ℝ) = 12 := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg h316.le _),
        ← Real.rpow_mul h316.le]
      norm_num
    calc
      4 * ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))
        = ((4 * ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))) ^ (3 : ℝ)) ^ ((1 / 3 : ℝ)) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ = (12 : ℝ) ^ ((1 / 3 : ℝ)) := by rw [hpow]
  exact div_eq_of_eq_mul h316_ne hmul.symm

/-- Reduction of the Thomas--Fermi equation to Majorana's first-order equation under the
parametrization $P(x(t)) = 12 t^3$, $R(x(t)) = (3/16)^{1/3} u(t)$. -/
theorem tf_to_majoranaCase1 {f x u : ℝ → ℝ} {t x' u' : ℝ}
    (ht : 0 < t) (hx : 0 < x t) (hfpos : 0 < f (x t)) (hf : IsTFOn f (Set.Ioi 0))
    (hdx : HasDerivAt x x' t) (hdu : HasDerivAt u u' t)
    (hP_rel : ∀ᶠ s in nhds t, homP f (x s) = 12 * s ^ 3)
    (hR_rel : ∀ᶠ s in nhds t, homR f (x s) = (3 / 16 : ℝ) ^ ((1 / 3 : ℝ)) * u s) :
    1 - t ^ 2 * u t ≠ 0 ∧
    x' / x t = 2 / (t * (1 - t ^ 2 * u t)) ∧
    HasDerivAt u (majoranaCase1ODE t (u t)) t := by
  have hPt : homP f (x t) = 12 * t ^ 3 := hP_rel.self_of_nhds
  have hRt : homR f (x t) = (3 / 16 : ℝ) ^ ((1 / 3 : ℝ)) * u t := hR_rel.self_of_nhds
  have hdP := (homP_log_deriv_R hx hfpos hf).comp t hdx
  have hdP_rhs : HasDerivAt (fun s => 12 * s ^ 3) (36 * t ^ 2) t := by
    have h := (hasDerivAt_pow 3 t).const_mul (12 : ℝ)
    refine h.congr_deriv ?_
    ring
  have hP_rel' : (homP f ∘ x) =ᶠ[nhds t] fun s => 12 * s ^ 3 := hP_rel
  have hP_eq :
      (x t)⁻¹ * ((3 / 2 : ℝ) * homP f (x t) -
        (1 / 2 : ℝ) * homP f (x t) ^ ((5 / 3 : ℝ)) * homR f (x t)) * x' = 36 * t ^ 2 :=
    (hdP.congr_of_eventuallyEq hP_rel'.symm).unique hdP_rhs
  have hP53 : homP f (x t) ^ ((5 / 3 : ℝ)) = (12 : ℝ) ^ ((5 / 3 : ℝ)) * t ^ 5 := by
    rw [hPt, Real.mul_rpow (by norm_num) (pow_nonneg ht.le 3),
      ← Real.rpow_natCast t 3, ← Real.rpow_mul ht.le]
    norm_num
  rw [hP53, hPt, hRt] at hP_eq
  have hP_alg :
      (x t)⁻¹ * ((3 / 2 : ℝ) * (12 * t ^ 3) -
        (1 / 2 : ℝ) * ((12 : ℝ) ^ ((5 / 3 : ℝ)) * t ^ 5) *
          (((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) * u t)) * x' =
      (x' / x t) * (18 * t ^ 3 * (1 - t ^ 2 * u t)) := by
    have hcoeff :
        (1 / 2 : ℝ) * ((12 : ℝ) ^ ((5 / 3 : ℝ)) * t ^ 5) *
            (((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) * u t) =
          (1 / 2 : ℝ) * ((12 : ℝ) ^ ((5 / 3 : ℝ)) * ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))) *
            t ^ 5 * u t := by ring
    rw [hcoeff, rpow_twelve_five_thirds_mul, div_eq_mul_inv]
    ring
  rw [hP_alg] at hP_eq
  have hden_ne : 1 - t ^ 2 * u t ≠ 0 := by
    intro h0
    rw [h0] at hP_eq
    have h36 : (36 : ℝ) * t ^ 2 = 0 := by linarith
    have ht2 : (0 : ℝ) < 36 * t ^ 2 := by positivity
    linarith
  have hx_ratio : x' / x t = 2 / (t * (1 - t ^ 2 * u t)) := by
    have hmul : (x' / x t) * (18 * t ^ 3 * (1 - t ^ 2 * u t)) = 36 * t ^ 2 := hP_eq
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp [ht_ne, hden_ne] at hmul ⊢
    linarith
  refine ⟨hden_ne, hx_ratio, ?_⟩
  have hdR := (homR_log_deriv_P hx hfpos hf).comp t hdx
  have hdR_rhs : HasDerivAt (fun s => (3 / 16 : ℝ) ^ ((1 / 3 : ℝ)) * u s)
      ((3 / 16 : ℝ) ^ ((1 / 3 : ℝ)) * u') t := hdu.const_mul _
  have hR_rel' : (homR f ∘ x) =ᶠ[nhds t] fun s => (3 / 16 : ℝ) ^ ((1 / 3 : ℝ)) * u s := hR_rel
  have hR_eq :
      (x t)⁻¹ * ((4 / 3 : ℝ) * homR f (x t) ^ 2 * homP f (x t) ^ ((2 / 3 : ℝ)) -
        homP f (x t) ^ ((1 / 3 : ℝ))) * x' =
      (3 / 16 : ℝ) ^ ((1 / 3 : ℝ)) * u' :=
    (hdR.congr_of_eventuallyEq hR_rel'.symm).unique hdR_rhs
  have hP23 : homP f (x t) ^ ((2 / 3 : ℝ)) = (12 : ℝ) ^ ((2 / 3 : ℝ)) * t ^ 2 := by
    rw [hPt, Real.mul_rpow (by norm_num) (pow_nonneg ht.le 3),
      ← Real.rpow_natCast t 3, ← Real.rpow_mul ht.le]
    norm_num
  have hP13 : homP f (x t) ^ ((1 / 3 : ℝ)) = (12 : ℝ) ^ ((1 / 3 : ℝ)) * t := by
    rw [hPt, Real.mul_rpow (by norm_num) (pow_nonneg ht.le 3),
      ← Real.rpow_natCast t 3, ← Real.rpow_mul ht.le]
    norm_num
  rw [hP23, hP13, hRt] at hR_eq
  have hR_alg :
      (x t)⁻¹ * ((4 / 3 : ℝ) * (((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) * u t) ^ 2 *
        ((12 : ℝ) ^ ((2 / 3 : ℝ)) * t ^ 2) - (12 : ℝ) ^ ((1 / 3 : ℝ)) * t) * x' =
      (x' / x t) * (-(12 : ℝ) ^ ((1 / 3 : ℝ)) * t * (1 - t * u t ^ 2)) := by
    have h1 :
        (4 / 3 : ℝ) * (((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) * u t) ^ 2 *
          ((12 : ℝ) ^ ((2 / 3 : ℝ)) * t ^ 2) =
        ((4 / 3 : ℝ) * (((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))) ^ 2 * (12 : ℝ) ^ ((2 / 3 : ℝ))) *
          t ^ 2 * u t ^ 2 := by ring
    rw [h1, rpow_three_sixteenths_coeff, div_eq_mul_inv]
    ring
  rw [hR_alg, hx_ratio] at hR_eq
  have hu'_eq : u' = majoranaCase1ODE t (u t) := by
    have h316_ne : ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hdiv :
        u' = (2 / (t * (1 - t ^ 2 * u t))) *
          (-(12 : ℝ) ^ ((1 / 3 : ℝ)) * t * (1 - t * u t ^ 2)) /
          ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) :=
      eq_div_of_mul_eq h316_ne (by linarith [hR_eq])
    rw [hdiv, majoranaCase1ODE_apply]
    have ht_ne : t ≠ 0 := ht.ne'
    calc
      2 / (t * (1 - t ^ 2 * u t)) * (-(12 : ℝ) ^ ((1 / 3 : ℝ)) * t * (1 - t * u t ^ 2)) /
          ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))
        = -2 * ((12 : ℝ) ^ ((1 / 3 : ℝ)) / ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ))) *
            (1 - t * u t ^ 2) / (1 - t ^ 2 * u t) := by
          field_simp [ht_ne, hden_ne, h316_ne]
      _ = -8 * (1 - t * u t ^ 2) / (1 - t ^ 2 * u t) := by
          rw [rpow_twelve_div_three_sixteenths]
          ring
  rwa [hu'_eq] at hdu

/-- Quadratic equation $(u'(1))^2 + 18 u'(1) + 8 = 0$ and sign condition $u'(1) \ge -2$ for the
endpoint slope of Majorana's function at $t = 1$. -/
theorem majoranaCase1_deriv_at_one_quad {u : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hu1 : u 1 = 1)
    (h1 : HasDerivAt u (deriv u 1) 1)
    (h2 : ContinuousAt (deriv u) 1)
    (hode : ∀ t ∈ Set.Ioo (1 - δ) 1,
      (1 - t ^ 2 * u t) * deriv u t = -8 * (1 - t * u t ^ 2))
    (hden : ∀ t ∈ Set.Ioo (1 - δ) 1, 0 < 1 - t ^ 2 * u t) :
    deriv u 1 ^ 2 + 18 * deriv u 1 + 8 = 0 ∧ -2 ≤ deriv u 1 := by
  have hslope_left : Tendsto (fun t => (u t - 1) / (t - 1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (deriv u 1)) := by
    have hslope : Tendsto (slope u 1) (nhdsWithin 1 {1}ᶜ) (nhds (deriv u 1)) :=
      hasDerivAt_iff_tendsto_slope.mp h1
    have hsub : Set.Iio (1 : ℝ) ⊆ {1}ᶜ := fun t ht => ne_of_lt ht
    have hleft := hslope.mono_left (nhdsWithin_mono 1 hsub)
    refine hleft.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope_def_field, hu1]
  have hu_left : Tendsto u (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have hc : Tendsto u (nhdsWithin 1 (Set.Iio 1)) (nhds (u 1)) :=
      h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hu1] at hc
  have hden_lim : Tendsto (fun t => (1 - t ^ 2 * u t) / (1 - t))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (2 + deriv u 1)) := by
    have hlim : Tendsto (fun t => (1 + t) + t ^ 2 * ((u t - 1) / (t - 1)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 + 1) + 1 ^ 2 * deriv u 1)) := by
      have hid : Tendsto (fun t : ℝ => t) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact (tendsto_const_nhds.add hid).add ((hid.pow 2).mul hslope_left)
    have hval : (1 + (1 : ℝ)) + (1 : ℝ) ^ 2 * deriv u 1 = 2 + deriv u 1 := by ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.ne
    field_simp [h1t, ht1]
    ring
  have hnum_lim : Tendsto (fun t => (1 - t * u t ^ 2) / (1 - t))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 + 2 * deriv u 1)) := by
    have hlim : Tendsto (fun t => 1 + t * ((u t - 1) / (t - 1)) * (u t + 1))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (1 + 1 * deriv u 1 * (1 + 1))) := by
      have hid : Tendsto (fun t : ℝ => t) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.add ((hid.mul hslope_left).mul (hu_left.add tendsto_const_nhds))
    have hval : 1 + (1 : ℝ) * deriv u 1 * (1 + 1) = 1 + 2 * deriv u 1 := by ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.ne
    field_simp [h1t, ht1]
    ring
  have hge : -2 ≤ deriv u 1 := by
    have hev_nonneg : ∀ᶠ t in nhdsWithin 1 (Set.Iio 1), 0 ≤ (1 - t ^ 2 * u t) / (1 - t) := by
      have hgt : ∀ᶠ t in nhds 1, 1 - δ < t := eventually_gt_nhds (by linarith)
      filter_upwards [nhdsWithin_le_nhds hgt, self_mem_nhdsWithin] with t ht1 ht2
      exact div_nonneg (hden t ⟨ht1, ht2⟩).le (sub_pos.mpr ht2).le
    have h0 : 0 ≤ 2 + deriv u 1 := ge_of_tendsto hden_lim hev_nonneg
    linarith
  have hdu_lim : Tendsto (deriv u) (nhdsWithin 1 (Set.Iio 1)) (nhds (deriv u 1)) :=
    h2.tendsto.mono_left nhdsWithin_le_nhds
  have hlhs := hden_lim.mul hdu_lim
  have hrhs := hnum_lim.const_mul (-8 : ℝ)
  have hev_eq : ∀ᶠ t in nhdsWithin 1 (Set.Iio 1),
      ((1 - t ^ 2 * u t) / (1 - t)) * deriv u t = -8 * ((1 - t * u t ^ 2) / (1 - t)) := by
    have hgt : ∀ᶠ t in nhds 1, 1 - δ < t := eventually_gt_nhds (by linarith)
    filter_upwards [nhdsWithin_le_nhds hgt, self_mem_nhdsWithin] with t ht1 ht2
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht2)
    have hode_t := hode t ⟨ht1, ht2⟩
    field_simp [h1t] at hode_t ⊢
    linarith
  have hquad : (2 + deriv u 1) * deriv u 1 = -8 * (1 + 2 * deriv u 1) :=
    tendsto_nhds_unique (hlhs.congr' hev_eq) hrhs
  refine ⟨by linarith, hge⟩

/-- Exact endpoint slope $u'(1) = -2(1 - \gamma) = -(9 - \sqrt{73})$ of Majorana's function. -/
theorem majoranaCase1_deriv_at_one {u : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hu1 : u 1 = 1)
    (h1 : HasDerivAt u (deriv u 1) 1)
    (h2 : ContinuousAt (deriv u) 1)
    (hode : ∀ t ∈ Set.Ioo (1 - δ) 1,
      (1 - t ^ 2 * u t) * deriv u t = -8 * (1 - t * u t ^ 2))
    (hden : ∀ t ∈ Set.Ioo (1 - δ) 1, 0 < 1 - t ^ 2 * u t) :
    deriv u 1 = -2 * (1 - gamma) ∧ deriv u 1 = -(9 - sqrt73) := by
  obtain ⟨hquad, hge⟩ := majoranaCase1_deriv_at_one_quad hδ hu1 h1 h2 hode hden
  have hfac : (deriv u 1 + 9 - sqrt73) * (deriv u 1 + 9 + sqrt73) = 0 := by
    calc
      (deriv u 1 + 9 - sqrt73) * (deriv u 1 + 9 + sqrt73)
        = (deriv u 1 ^ 2 + 18 * deriv u 1 + 8) + (73 - sqrt73 ^ 2) := by ring
      _ = 0 := by rw [hquad, sqrt73_sq]; ring
  have hroot2_ne : deriv u 1 + 9 + sqrt73 ≠ 0 := by
    have h8 := sqrt73_gt_eight
    linarith
  have hroot1 : deriv u 1 + 9 - sqrt73 = 0 :=
    (mul_eq_zero.mp hfac).resolve_right hroot2_ne
  have hval : deriv u 1 = -(9 - sqrt73) := by linarith
  refine ⟨?_, hval⟩
  rw [hval, gamma_def]
  ring

/-! ### Parametric Reconstruction of $x$, $F(x)$, and $-F'(x)$
(`\label{eq:M5c}`--`\label{eq:M5d2}`) -/

/-- Auxiliary quadrature $U(t) = \int_0^t \frac{t' u(t')}{1 - t'^2 u(t')}\,dt'$. -/
@[expose] noncomputable def majoranaU (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ t' in (0 : ℝ)..t, t' * u t' / (1 - t' ^ 2 * u t')

/-- Parametric coordinate $x(t) = \lambda t^2 e^{2 U(t)}$ with $\lambda = 144^{1/3}$. -/
@[expose] noncomputable def reconstructX1 (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  majoranaScale * t ^ 2 * Real.exp (2 * majoranaU u t)

/-- Parametric neutral Thomas--Fermi profile $F(x(t)) = \frac{144}{\lambda^3} e^{-6 U(t)}$. -/
@[expose] noncomputable def reconstructF1 (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (144 / majoranaScale ^ 3) * Real.exp (-6 * majoranaU u t)

/-- Parametric negative slope $-F'(x(t)) = \frac{432}{\lambda^4} u(t) e^{-8 U(t)}$. -/
@[expose] noncomputable def reconstructNegF1Deriv (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (432 / majoranaScale ^ 4) * u t * Real.exp (-8 * majoranaU u t)

lemma majoranaU_def :
    majoranaU = fun u t => ∫ t' in (0 : ℝ)..t, t' * u t' / (1 - t' ^ 2 * u t') := rfl

lemma reconstructX1_def :
    reconstructX1 = fun u t => majoranaScale * t ^ 2 * Real.exp (2 * majoranaU u t) := rfl

lemma reconstructF1_def :
    reconstructF1 = fun u t => (144 / majoranaScale ^ 3) * Real.exp (-6 * majoranaU u t) := rfl

lemma reconstructNegF1Deriv_def :
    reconstructNegF1Deriv =
      fun u t => (432 / majoranaScale ^ 4) * u t * Real.exp (-8 * majoranaU u t) := rfl

@[simp]
lemma majoranaU_apply (u : ℝ → ℝ) (t : ℝ) :
    majoranaU u t = ∫ t' in (0 : ℝ)..t, t' * u t' / (1 - t' ^ 2 * u t') := rfl

@[simp]
lemma reconstructX1_apply (u : ℝ → ℝ) (t : ℝ) :
    reconstructX1 u t = majoranaScale * t ^ 2 * Real.exp (2 * majoranaU u t) := rfl

@[simp]
lemma reconstructF1_apply (u : ℝ → ℝ) (t : ℝ) :
    reconstructF1 u t = (144 / majoranaScale ^ 3) * Real.exp (-6 * majoranaU u t) := rfl

@[simp]
lemma reconstructNegF1Deriv_apply (u : ℝ → ℝ) (t : ℝ) :
    reconstructNegF1Deriv u t =
      (432 / majoranaScale ^ 4) * u t * Real.exp (-8 * majoranaU u t) := rfl

lemma majoranaU_zero (u : ℝ → ℝ) : majoranaU u 0 = 0 := by
  simp [majoranaU_apply]

lemma reconstructX1_zero (u : ℝ → ℝ) : reconstructX1 u 0 = 0 := by
  simp [reconstructX1_apply]

lemma reconstructF1_eq_exp (u : ℝ → ℝ) (t : ℝ) :
    reconstructF1 u t = Real.exp (-6 * majoranaU u t) := by
  rw [reconstructF1_apply, majoranaScale_pow_three]
  norm_num

lemma reconstructF1_zero (u : ℝ → ℝ) : reconstructF1 u 0 = 1 := by
  rw [reconstructF1_eq_exp]
  simp

lemma reconstructX1_pos (u : ℝ → ℝ) {t : ℝ} (ht : 0 < t) : 0 < reconstructX1 u t := by
  rw [reconstructX1_apply]
  exact mul_pos (mul_pos majoranaScale_pos (pow_pos ht 2)) (Real.exp_pos _)

lemma reconstructF1_pos (u : ℝ → ℝ) (t : ℝ) : 0 < reconstructF1 u t := by
  rw [reconstructF1_eq_exp]
  exact Real.exp_pos _

lemma reconstructNegF1Deriv_pos {u : ℝ → ℝ} {t : ℝ} (hu : 0 < u t) :
    0 < reconstructNegF1Deriv u t := by
  rw [reconstructNegF1Deriv_apply]
  exact mul_pos (mul_pos (div_pos (by norm_num) (pow_pos majoranaScale_pos 4)) hu) (Real.exp_pos _)

private lemma majoranaU_integrand_continuousOn {u : ℝ → ℝ} {b : ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1)) (hb : b < 1)
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s) :
    ContinuousOn (fun s => s * u s / (1 - s ^ 2 * u s)) (Set.Icc 0 b) := by
  have hsub : Set.Icc 0 b ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right hb.le
  refine ((continuousOn_id.mul (hcont.mono hsub)).div
    (continuousOn_const.sub ((continuousOn_id.pow 2).mul (hcont.mono hsub))) ?_)
  intro s hs
  exact (hden s ⟨hs.1, lt_of_le_of_lt hs.2 hb⟩).ne'

/-- Fundamental theorem of calculus derivative $U'(t) = \frac{t u(t)}{1 - t^2 u(t)}$ for
$t \in (0, 1)$. -/
theorem majoranaU_hasDerivAt {u : ℝ → ℝ} {t : ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (majoranaU u) (t * u t / (1 - t ^ 2 * u t)) t := by
  obtain ⟨b, htb, hb1⟩ := exists_between ht.2
  have hcb := majoranaU_integrand_continuousOn hcont hb1 hden
  have hint : IntervalIntegrable (fun s => s * u s / (1 - s ^ 2 * u s)) volume 0 t :=
    (hcb.mono (Set.Icc_subset_Icc_right htb.le)).intervalIntegrable_of_Icc ht.1.le
  have hcat : ContinuousAt (fun s => s * u s / (1 - s ^ 2 * u s)) t :=
    hcb.continuousAt (Icc_mem_nhds ht.1 htb)
  simpa [majoranaU_def] using
    intervalIntegral.integral_hasDerivAt_right hint
      ((hcb.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht.1, htb⟩)
      hcat

/-- Differential relation $\frac{dx}{dt} = \frac{2 x(t)}{t (1 - t^2 u(t))}$. -/
theorem reconstructX1_hasDerivAt {u : ℝ → ℝ} {t : ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (reconstructX1 u) (2 * reconstructX1 u t / (t * (1 - t ^ 2 * u t))) t := by
  have hdU := majoranaU_hasDerivAt hcont hden ht
  have hdexp : HasDerivAt (fun s => Real.exp (2 * majoranaU u s))
      (Real.exp (2 * majoranaU u t) * (2 * (t * u t / (1 - t ^ 2 * u t)))) t :=
    (hdU.const_mul 2).exp
  have hdt2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hprod := (hdt2.mul hdexp).const_mul majoranaScale
  dsimp only [Pi.mul_apply] at hprod
  have heq : (fun s => majoranaScale * (s ^ 2 * Real.exp (2 * majoranaU u s))) =
      reconstructX1 u := by
    ext s; simp [reconstructX1_apply, mul_assoc]
  rw [heq] at hprod
  refine hprod.congr_deriv ?_
  rw [reconstructX1_apply]
  have ht_ne : t ≠ 0 := ht.1.ne'
  have hden_ne : 1 - t ^ 2 * u t ≠ 0 := (hden t ⟨ht.1.le, ht.2⟩).ne'
  field_simp [ht_ne, hden_ne]
  ring

/-- Strict monotonicity $x'(t) > 0$ on $(0, 1)$. -/
lemma reconstructX1_deriv_pos {u : ℝ → ℝ} {t : ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (ht : t ∈ Set.Ioo 0 1) :
    0 < deriv (reconstructX1 u) t := by
  rw [(reconstructX1_hasDerivAt hcont hden ht).deriv]
  exact div_pos (mul_pos (by norm_num) (reconstructX1_pos u ht.1))
    (mul_pos ht.1 (hden t ⟨ht.1.le, ht.2⟩))

/-- First chain-rule derivative identity $\frac{d}{dt} F(x(t)) = -(-F'(x(t))) \frac{dx}{dt}$
along the parametric curve. -/
theorem reconstructF1_hasDerivAt {u : ℝ → ℝ} {t : ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (reconstructF1 u) (-reconstructNegF1Deriv u t * deriv (reconstructX1 u) t) t := by
  have hdU := majoranaU_hasDerivAt hcont hden ht
  have hdF : HasDerivAt (reconstructF1 u)
      ((144 / majoranaScale ^ 3) *
        (Real.exp (-6 * majoranaU u t) * (-6 * (t * u t / (1 - t ^ 2 * u t))))) t := by
    have h := ((hdU.const_mul (-6 : ℝ)).exp).const_mul (144 / majoranaScale ^ 3)
    have heq : (fun s => (144 / majoranaScale ^ 3) * Real.exp (-6 * majoranaU u s)) =
        reconstructF1 u := by
      ext s; simp [reconstructF1_apply]
    rwa [heq] at h
  refine hdF.congr_deriv ?_
  rw [(reconstructX1_hasDerivAt hcont hden ht).deriv, reconstructX1_apply,
    reconstructNegF1Deriv_apply]
  have ht_ne : t ≠ 0 := ht.1.ne'
  have hden_ne : 1 - t ^ 2 * u t ≠ 0 := (hden t ⟨ht.1.le, ht.2⟩).ne'
  have hlam_ne : majoranaScale ≠ 0 := majoranaScale_pos.ne'
  have hexp : Real.exp (-8 * majoranaU u t) * Real.exp (2 * majoranaU u t) =
      Real.exp (-6 * majoranaU u t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    144 / majoranaScale ^ 3 *
        (Real.exp (-6 * majoranaU u t) * (-6 * (t * u t / (1 - t ^ 2 * u t))))
      = -(432 / majoranaScale ^ 4 * u t *
            (Real.exp (-8 * majoranaU u t) * Real.exp (2 * majoranaU u t))) *
          (2 * (majoranaScale * t ^ 2) / (t * (1 - t ^ 2 * u t))) := by
        rw [hexp]
        field_simp [ht_ne, hden_ne, hlam_ne]
        ring
    _ = -(432 / majoranaScale ^ 4 * u t * Real.exp (-8 * majoranaU u t)) *
          (2 * (majoranaScale * t ^ 2 * Real.exp (2 * majoranaU u t)) /
            (t * (1 - t ^ 2 * u t))) := by
        ring

private lemma majoranaScale_rpow_identity :
    3456 / majoranaScale ^ 4 = 2 * majoranaScale ^ (-(1 / 2 : ℝ)) * majoranaScale := by
  have hlam : 0 < majoranaScale := majoranaScale_pos
  have hlam_ne : majoranaScale ≠ 0 := hlam.ne'
  have h3 := majoranaScale_pow_three
  have hpow :
      (2 * majoranaScale ^ (-(1 / 2 : ℝ)) * majoranaScale) ^ 2 =
        (3456 / majoranaScale ^ 4) ^ 2 := by
    rw [← Real.rpow_two (2 * majoranaScale ^ (-(1 / 2 : ℝ)) * majoranaScale),
      Real.mul_rpow (by positivity) hlam.le,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hlam.le _),
      ← Real.rpow_mul hlam.le]
    have hexp : -(1 / 2 : ℝ) * 2 = -(1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg_one, Real.rpow_two]
    have hlam9 : majoranaScale ^ 9 = 144 ^ 3 := by
      calc
        majoranaScale ^ 9 = (majoranaScale ^ 3) ^ 3 := by ring
        _ = 144 ^ 3 := by rw [h3]
    field_simp [hlam_ne]
    calc
      2 ^ 2 * majoranaScale ^ 7 * majoranaScale ^ (2 : ℝ)
        = 4 * majoranaScale ^ 9 := by rw [Real.rpow_two]; ring
      _ = 4 * 144 ^ 3 := by rw [hlam9]
      _ = 3456 ^ 2 := by norm_num
  have hnonneg1 : 0 ≤ 2 * majoranaScale ^ (-(1 / 2 : ℝ)) * majoranaScale := by positivity
  have hnonneg2 : 0 ≤ 3456 / majoranaScale ^ 4 := by positivity
  calc
    3456 / majoranaScale ^ 4
      = ((3456 / majoranaScale ^ 4) ^ (2 : ℝ)) ^ ((1 / 2 : ℝ)) := by
        rw [← Real.rpow_mul hnonneg2]; norm_num
    _ = ((2 * majoranaScale ^ (-(1 / 2 : ℝ)) * majoranaScale) ^ (2 : ℝ)) ^ ((1 / 2 : ℝ)) := by
        rw [Real.rpow_two, Real.rpow_two, hpow]
    _ = 2 * majoranaScale ^ (-(1 / 2 : ℝ)) * majoranaScale := by
        rw [← Real.rpow_mul hnonneg1]; norm_num

/-- Second chain-rule derivative identity
$\frac{d}{dt}(-(-F'(x(t)))) = x(t)^{-1/2} F(x(t))^{3/2} \frac{dx}{dt}$ along a solution $u(t)$
of Majorana's equation. -/
theorem reconstructNegF1Deriv_hasDerivAt {u : ℝ → ℝ} {t : ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (hode : HasDerivAt u (majoranaCase1ODE t (u t)) t)
    (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (fun s => -reconstructNegF1Deriv u s)
      ((reconstructX1 u t) ^ (-(1 / 2 : ℝ)) * (reconstructF1 u t) ^ ((3 / 2 : ℝ)) *
        deriv (reconstructX1 u) t) t := by
  have hdU := majoranaU_hasDerivAt hcont hden ht
  have hdexp : HasDerivAt (fun s => Real.exp (-8 * majoranaU u s))
      (Real.exp (-8 * majoranaU u t) * (-8 * (t * u t / (1 - t ^ 2 * u t)))) t :=
    (hdU.const_mul (-8 : ℝ)).exp
  have hdprod := (hode.mul hdexp).const_mul (-(432 / majoranaScale ^ 4))
  dsimp only [Pi.mul_apply] at hdprod
  have heq : (fun s => -(432 / majoranaScale ^ 4) * (u s * Real.exp (-8 * majoranaU u s))) =
      fun s => -reconstructNegF1Deriv u s := by
    ext s; simp [reconstructNegF1Deriv_apply]; ring
  rw [heq] at hdprod
  refine hdprod.congr_deriv ?_
  rw [(reconstructX1_hasDerivAt hcont hden ht).deriv, reconstructX1_apply,
    reconstructF1_eq_exp, majoranaCase1ODE_apply]
  have ht_ne : t ≠ 0 := ht.1.ne'
  have hden_ne : 1 - t ^ 2 * u t ≠ 0 := (hden t ⟨ht.1.le, ht.2⟩).ne'
  have hlam_pos : 0 < majoranaScale := majoranaScale_pos
  have hx_rpow :
      (majoranaScale * t ^ 2 * Real.exp (2 * majoranaU u t)) ^ (-(1 / 2 : ℝ)) =
        majoranaScale ^ (-(1 / 2 : ℝ)) * t⁻¹ * Real.exp (-majoranaU u t) := by
    rw [Real.mul_rpow (mul_nonneg hlam_pos.le (sq_nonneg t)) (Real.exp_nonneg _),
      Real.mul_rpow hlam_pos.le (sq_nonneg t),
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le, ← Real.exp_mul]
    have h1 : ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -(1 : ℝ) := by norm_num
    have h2 : 2 * majoranaU u t * -(1 / 2 : ℝ) = -majoranaU u t := by ring
    rw [h1, Real.rpow_neg_one, h2]
  have hF_rpow :
      (Real.exp (-6 * majoranaU u t)) ^ ((3 / 2 : ℝ)) = Real.exp (-9 * majoranaU u t) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hexp_comb :
      Real.exp (-majoranaU u t) * Real.exp (-9 * majoranaU u t) * Real.exp (2 * majoranaU u t) =
        Real.exp (-8 * majoranaU u t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hx_rpow, hF_rpow]
  calc
    -(432 / majoranaScale ^ 4) *
        (-8 * (1 - t * u t ^ 2) / (1 - t ^ 2 * u t) * Real.exp (-8 * majoranaU u t) +
          u t * (Real.exp (-8 * majoranaU u t) * (-8 * (t * u t / (1 - t ^ 2 * u t)))))
      = (3456 / majoranaScale ^ 4) * Real.exp (-8 * majoranaU u t) / (1 - t ^ 2 * u t) := by
        field_simp [hden_ne]
        ring
    _ = (2 * majoranaScale ^ (-(1 / 2 : ℝ)) * majoranaScale) *
          (Real.exp (-majoranaU u t) * Real.exp (-9 * majoranaU u t) *
            Real.exp (2 * majoranaU u t)) / (1 - t ^ 2 * u t) := by
        rw [majoranaScale_rpow_identity, hexp_comb]
    _ = majoranaScale ^ (-(1 / 2 : ℝ)) * t⁻¹ * Real.exp (-majoranaU u t) *
          Real.exp (-9 * majoranaU u t) *
          (2 * (majoranaScale * t ^ 2 * Real.exp (2 * majoranaU u t)) /
            (t * (1 - t ^ 2 * u t))) := by
        field_simp [ht_ne, hden_ne]

private lemma homP_reconstruct_eq (u : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    homP (fun _ => reconstructF1 u t) (reconstructX1 u t) = 12 * t ^ 3 := by
  rw [homP_apply_of_pos (f := fun _ => reconstructF1 u t) (x := reconstructX1 u t)
      (reconstructF1_pos u t), reconstructX1_apply, reconstructF1_eq_exp]
  have hlam : 0 < majoranaScale := majoranaScale_pos
  have hx_rpow :
      (majoranaScale * t ^ 2 * Real.exp (2 * majoranaU u t)) ^ ((3 / 2 : ℝ)) =
        majoranaScale ^ ((3 / 2 : ℝ)) * t ^ 3 * Real.exp (3 * majoranaU u t) := by
    rw [Real.mul_rpow (mul_nonneg hlam.le (sq_nonneg t)) (Real.exp_nonneg _),
      Real.mul_rpow hlam.le (sq_nonneg t),
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, ← Real.exp_mul, ← Real.rpow_natCast t 3]
    have h1 : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    have h2 : 2 * majoranaU u t * (3 / 2 : ℝ) = 3 * majoranaU u t := by ring
    rw [h1, h2]
  have hF_rpow :
      (Real.exp (-6 * majoranaU u t)) ^ ((1 / 2 : ℝ)) = Real.exp (-3 * majoranaU u t) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hlam32 : majoranaScale ^ ((3 / 2 : ℝ)) = 12 := by
    have hpow : (majoranaScale ^ ((3 / 2 : ℝ))) ^ (2 : ℝ) = 12 ^ (2 : ℝ) := by
      rw [← Real.rpow_mul hlam.le]
      have hexp : (3 / 2 : ℝ) * 2 = ((3 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast majoranaScale 3, majoranaScale_pow_three]
      norm_num
    calc
      majoranaScale ^ ((3 / 2 : ℝ))
        = ((majoranaScale ^ ((3 / 2 : ℝ))) ^ (2 : ℝ)) ^ ((1 / 2 : ℝ)) := by
          rw [← Real.rpow_mul (Real.rpow_nonneg hlam.le _)]; norm_num
      _ = (12 ^ (2 : ℝ)) ^ ((1 / 2 : ℝ)) := by rw [hpow]
      _ = 12 := by rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]; norm_num
  have hexp : Real.exp (3 * majoranaU u t) * Real.exp (-3 * majoranaU u t) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hx_rpow, hF_rpow, hlam32]
  calc
    12 * t ^ 3 * Real.exp (3 * majoranaU u t) * Real.exp (-3 * majoranaU u t)
      = 12 * t ^ 3 * (Real.exp (3 * majoranaU u t) * Real.exp (-3 * majoranaU u t)) := by ring
    _ = 12 * t ^ 3 := by rw [hexp]; ring

private lemma four_thirty_two_div_majoranaScale_four :
    432 / majoranaScale ^ 4 = ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) := by
  have hpow : (432 / majoranaScale ^ 4) ^ (3 : ℝ) = 3 / 16 := by
    have hnat : (432 / majoranaScale ^ 4) ^ (3 : ℕ) = 3 / 16 := by
      have hlam12 : (majoranaScale ^ 4) ^ 3 = 144 ^ 4 := by
        calc
          (majoranaScale ^ 4) ^ 3 = (majoranaScale ^ 3) ^ 4 := by ring
          _ = 144 ^ 4 := by rw [majoranaScale_pow_three]
      rw [div_pow, hlam12]
      norm_num
    rw [← Real.rpow_natCast (432 / majoranaScale ^ 4) 3] at hnat
    exact hnat
  have hnonneg : 0 ≤ 432 / majoranaScale ^ 4 := by positivity
  calc
    432 / majoranaScale ^ 4
      = ((432 / majoranaScale ^ 4) ^ (3 : ℝ)) ^ ((1 / 3 : ℝ)) := by
        rw [← Real.rpow_mul hnonneg]; norm_num
    _ = ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) := by rw [hpow]

private lemma reconstructX1_deriv_continuousOn' {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s) :
    ContinuousOn (fun s => 2 * reconstructX1 u s / (s * (1 - s ^ 2 * u s))) (Set.Ioo 0 1) := by
  have hX_cont : ContinuousOn (reconstructX1 u) (Set.Ioo 0 1) := fun _s hs =>
    (reconstructX1_hasDerivAt hcont hden hs).continuousAt.continuousWithinAt
  have hu_sub : ContinuousOn u (Set.Ioo 0 1) := hcont.mono Set.Ioo_subset_Icc_self
  refine (continuousOn_const.mul hX_cont).div
    (continuousOn_id.mul (continuousOn_const.sub ((continuousOn_id.pow 2).mul hu_sub))) ?_
  intro s hs
  exact mul_ne_zero hs.1.ne' (hden s ⟨hs.1.le, hs.2⟩).ne'

/-- First derivative $F'(x(t)) = -\mathrm{reconstructNegF1Deriv}(u, t)$ recovered via the local
inverse of $x(t)$. -/
theorem reconstructX1_sol_hasDerivAt {u F : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (hF_eq : ∀ s ∈ Set.Ioo 0 1, F (reconstructX1 u s) = reconstructF1 u s)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt F (-reconstructNegF1Deriv u t) (reconstructX1 u t) := by
  let x' : ℝ → ℝ := fun s => 2 * reconstructX1 u s / (s * (1 - s ^ 2 * u s))
  have hx'_cont := reconstructX1_deriv_continuousOn' hcont hden
  have hx_strict : HasStrictDerivAt (reconstructX1 u) (x' t) t := by
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt ?_
      (hx'_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2))
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact reconstructX1_hasDerivAt hcont hden hs
  have hx'_ne : x' t ≠ 0 := by
    have h0 := reconstructX1_deriv_pos hcont hden ht
    rw [(reconstructX1_hasDerivAt hcont hden ht).deriv] at h0
    exact h0.ne'
  let τ : ℝ → ℝ := hx_strict.localInverse (reconstructX1 u) (x' t) t hx'_ne
  have hτ_deriv : HasStrictDerivAt τ (x' t)⁻¹ (reconstructX1 u t) :=
    hx_strict.to_localInverse hx'_ne
  have hτ_at : τ (reconstructX1 u t) = t :=
    (hx_strict.eventually_left_inverse hx'_ne).self_of_nhds
  have hτ_mem : ∀ᶠ y in nhds (reconstructX1 u t), τ y ∈ Set.Ioo 0 1 := by
    refine hτ_deriv.hasDerivAt.continuousAt.preimage_mem_nhds ?_
    rw [hτ_at]; exact Ioo_mem_nhds ht.1 ht.2
  have hF_local : F =ᶠ[nhds (reconstructX1 u t)] fun y => reconstructF1 u (τ y) := by
    filter_upwards [hτ_mem, hx_strict.eventually_right_inverse hx'_ne] with y hy_mem hy_right
    calc
      F y = F (reconstructX1 u (τ y)) := by rw [hy_right]
      _ = reconstructF1 u (τ y) := hF_eq (τ y) hy_mem
  have hF1_t :
      HasDerivAt (reconstructF1 u)
        (-reconstructNegF1Deriv u (τ (reconstructX1 u t)) *
          deriv (reconstructX1 u) (τ (reconstructX1 u t)))
        (τ (reconstructX1 u t)) := by
    rw [hτ_at]
    exact reconstructF1_hasDerivAt hcont hden ht
  have hcomp := hF1_t.comp (reconstructX1 u t) hτ_deriv.hasDerivAt
  refine (hcomp.congr_of_eventuallyEq hF_local).congr_deriv ?_
  have hdx : deriv (reconstructX1 u) t = x' t := (reconstructX1_hasDerivAt hcont hden ht).deriv
  rw [hτ_at, hdx]
  field_simp [hx'_ne]

/-- Solving Majorana's first-order differential equation `\label{eq:M5a}` and reconstructing
$F(x(t)) = \frac{144}{\lambda^3} e^{-6 U(t)}$ yields a positive solution of the second-order
Thomas--Fermi differential equation `\label{eq:TF1}` with $P(x(t)) = 12 t^3$ and
$R(x(t)) = (3/16)^{1/3} u(t)$. -/
theorem reconstruct_solves_tf {u F : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (hode : ∀ s ∈ Set.Ioo 0 1, HasDerivAt u (majoranaCase1ODE s (u s)) s)
    (hF_eq : ∀ s ∈ Set.Ioo 0 1, F (reconstructX1 u s) = reconstructF1 u s)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    0 < reconstructX1 u t ∧
    0 < F (reconstructX1 u t) ∧
    HasDerivAt F (-reconstructNegF1Deriv u t) (reconstructX1 u t) ∧
    HasDerivAt F (deriv F (reconstructX1 u t)) (reconstructX1 u t) ∧
    HasDerivAt (deriv F)
      (tfRhs (reconstructX1 u t) (F (reconstructX1 u t))) (reconstructX1 u t) ∧
    homP F (reconstructX1 u t) = 12 * t ^ 3 ∧
    homR F (reconstructX1 u t) = (3 / 16 : ℝ) ^ ((1 / 3 : ℝ)) * u t := by
  let x' : ℝ → ℝ := fun s => 2 * reconstructX1 u s / (s * (1 - s ^ 2 * u s))
  have hx'_cont := reconstructX1_deriv_continuousOn' hcont hden
  have hx_strict : HasStrictDerivAt (reconstructX1 u) (x' t) t := by
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt ?_
      (hx'_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2))
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact reconstructX1_hasDerivAt hcont hden hs
  have hx'_ne : x' t ≠ 0 := by
    have h0 := reconstructX1_deriv_pos hcont hden ht
    rw [(reconstructX1_hasDerivAt hcont hden ht).deriv] at h0
    exact h0.ne'
  let τ : ℝ → ℝ := hx_strict.localInverse (reconstructX1 u) (x' t) t hx'_ne
  have hτ_deriv : HasStrictDerivAt τ (x' t)⁻¹ (reconstructX1 u t) :=
    hx_strict.to_localInverse hx'_ne
  have hτ_at : τ (reconstructX1 u t) = t :=
    (hx_strict.eventually_left_inverse hx'_ne).self_of_nhds
  have hτ_mem : ∀ᶠ y in nhds (reconstructX1 u t), τ y ∈ Set.Ioo 0 1 := by
    refine hτ_deriv.hasDerivAt.continuousAt.preimage_mem_nhds ?_
    rw [hτ_at]; exact Ioo_mem_nhds ht.1 ht.2
  have hdF_at : HasDerivAt F (-reconstructNegF1Deriv u t) (reconstructX1 u t) :=
    reconstructX1_sol_hasDerivAt hcont hden hF_eq ht
  have hdF_ev_eq :
      deriv F =ᶠ[nhds (reconstructX1 u t)] fun y => -reconstructNegF1Deriv u (τ y) := by
    filter_upwards [hτ_mem, hx_strict.eventually_right_inverse hx'_ne] with y hy_mem hy_right
    calc
      deriv F y = deriv F (reconstructX1 u (τ y)) := by rw [hy_right]
      _ = -reconstructNegF1Deriv u (τ y) :=
        (reconstructX1_sol_hasDerivAt hcont hden hF_eq hy_mem).deriv
  have hd2_s :
      HasDerivAt (fun s => -reconstructNegF1Deriv u s)
        ((reconstructX1 u (τ (reconstructX1 u t))) ^ (-(1 / 2 : ℝ)) *
          (reconstructF1 u (τ (reconstructX1 u t))) ^ ((3 / 2 : ℝ)) *
          deriv (reconstructX1 u) (τ (reconstructX1 u t)))
        (τ (reconstructX1 u t)) := by
    rw [hτ_at]
    exact reconstructNegF1Deriv_hasDerivAt hcont hden (hode t ht) ht
  have hd2_comp := hd2_s.comp (reconstructX1 u t) hτ_deriv.hasDerivAt
  have hd2_at : HasDerivAt (deriv F)
      ((reconstructX1 u t) ^ (-(1 / 2 : ℝ)) * (reconstructF1 u t) ^ ((3 / 2 : ℝ)))
      (reconstructX1 u t) := by
    refine (hd2_comp.congr_of_eventuallyEq hdF_ev_eq).congr_deriv ?_
    rw [hτ_at]
    have hdx_eq : deriv (reconstructX1 u) t = x' t :=
      (reconstructX1_hasDerivAt hcont hden ht).deriv
    rw [hdx_eq]
    field_simp [hx'_ne]
  have hFx_eq : F (reconstructX1 u t) = reconstructF1 u t := hF_eq t ht
  have hFx_pos : 0 < F (reconstructX1 u t) := by
    rw [hFx_eq]; exact reconstructF1_pos u t
  refine ⟨reconstructX1_pos u ht.1, hFx_pos, hdF_at,
    hdF_at.congr_deriv hdF_at.deriv.symm, ?_, ?_, ?_⟩
  · rw [tfRhs_of_nonneg hFx_pos.le, hFx_eq]
    exact hd2_at
  · rw [homP_apply_of_pos hFx_pos, hFx_eq]
    exact (homP_apply_of_pos (f := fun _ => reconstructF1 u t) (x := reconstructX1 u t)
      (reconstructF1_pos u t)).symm.trans (homP_reconstruct_eq u ht.1)
  · rw [homR_apply_of_pos hFx_pos, hFx_eq, hdF_at.deriv,
      reconstructF1_eq_exp, reconstructNegF1Deriv_apply]
    have hexp1 :
        (Real.exp (-6 * majoranaU u t)) ^ (-(4 / 3 : ℝ)) = Real.exp (8 * majoranaU u t) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    have hexp2 : Real.exp (8 * majoranaU u t) * Real.exp (-8 * majoranaU u t) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [hexp1, four_thirty_two_div_majoranaScale_four]
    calc
      -Real.exp (8 * majoranaU u t) *
          (-(((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) * u t * Real.exp (-8 * majoranaU u t)))
        = (Real.exp (8 * majoranaU u t) * Real.exp (-8 * majoranaU u t)) *
            (((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) * u t) := by ring
      _ = ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) * u t := by rw [hexp2]; ring

/-! ### Asymptotic Coefficient $\beta$ and Regularized Integral $\overline{U}$ -/

/-- Regularized integral
$\overline{U} = \int_0^1 \left(\frac{1}{2\gamma(1 - t)} - \frac{t u(t)}{1 - t^2 u(t)}\right) dt$
determining the neutral-atom asymptotic coefficient $\beta$. -/
@[expose] noncomputable def majoranaUBar (u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t))

lemma majoranaUBar_def :
    majoranaUBar = fun u =>
      ∫ t in (0 : ℝ)..1, (1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) := rfl

/-- Partial integral relation on $[0, t]$ ($0 < t < 1$) splitting the logarithmic singularity at
$t = 1$ from $U(t)$ (`\label{eq:M5e}`--`\label{eq:M5f}`). -/
theorem majoranaUBar_partial_integral {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (∫ t' in (0 : ℝ)..t, (1 / (2 * gamma * (1 - t')) - t' * u t' / (1 - t' ^ 2 * u t'))) =
      -(1 / (2 * gamma)) * Real.log (1 - t) - majoranaU u t := by
  have hg_pos : 0 < gamma := gamma_pos
  have hint1 : IntervalIntegrable (fun s => 1 / (2 * gamma * (1 - s))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht.1.le ?_
    refine continuousOn_const.div
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) ?_
    intro s hs
    exact mul_ne_zero (mul_ne_zero (by norm_num) hg_pos.ne')
      (sub_pos.mpr (lt_of_le_of_lt hs.2 ht.2)).ne'
  have hint2 : IntervalIntegrable (fun s => s * u s / (1 - s ^ 2 * u s)) volume 0 t :=
    (majoranaU_integrand_continuousOn hcont ht.2 hden).intervalIntegrable_of_Icc ht.1.le
  rw [intervalIntegral.integral_sub hint1 hint2]
  congr 1
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => -(1 / (2 * gamma)) * Real.log (1 - s))
      (fun s hs => by
        rw [Set.uIcc_of_le ht.1.le] at hs
        have hs1 : 1 - s ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt hs.2 ht.2)).ne'
        have hd1 : HasDerivAt (fun r : ℝ => 1 - r) (-1) s :=
          (hasDerivAt_id s).const_sub (1 : ℝ)
        have hd2 := (Real.hasDerivAt_log hs1).comp s hd1
        refine (hd2.const_mul (-(1 / (2 * gamma)))).congr_deriv ?_
        have hg_ne : gamma ≠ 0 := hg_pos.ne'
        field_simp [hg_ne, hs1])
      hint1
  rw [hftc]
  simp

/-- Exact algebraic factorization of $(1 - t^6) x(t)^\gamma$ for $t \in (0, 1)$. -/
theorem reconstructX1_asymptotic_factor {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (1 - t ^ 6) * (reconstructX1 u t) ^ gamma =
      (1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5) * majoranaScale ^ gamma * t ^ (2 * gamma) *
        Real.exp (-2 * gamma *
          ∫ t' in (0 : ℝ)..t, (1 / (2 * gamma * (1 - t')) - t' * u t' / (1 - t' ^ 2 * u t'))) := by
  rw [majoranaUBar_partial_integral hcont hden ht, reconstructX1_apply]
  have hlam : 0 < majoranaScale := majoranaScale_pos
  have hx_rpow :
      (majoranaScale * t ^ 2 * Real.exp (2 * majoranaU u t)) ^ gamma =
        majoranaScale ^ gamma * t ^ (2 * gamma) * Real.exp (2 * gamma * majoranaU u t) := by
    rw [Real.mul_rpow (mul_nonneg hlam.le (sq_nonneg t)) (Real.exp_nonneg _),
      Real.mul_rpow hlam.le (sq_nonneg t),
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le, ← Real.exp_mul]
    have h1 : ((2 : ℕ) : ℝ) * gamma = 2 * gamma := by norm_num
    have h2 : 2 * majoranaU u t * gamma = 2 * gamma * majoranaU u t := by ring
    rw [h1, h2]
  have hexp_split :
      Real.exp (-2 * gamma * (-(1 / (2 * gamma)) * Real.log (1 - t) - majoranaU u t)) =
        (1 - t) * Real.exp (2 * gamma * majoranaU u t) := by
    have hg_ne : gamma ≠ 0 := gamma_pos.ne'
    have harg :
        -2 * gamma * (-(1 / (2 * gamma)) * Real.log (1 - t) - majoranaU u t) =
          Real.log (1 - t) + 2 * gamma * majoranaU u t := by
      field_simp [hg_ne]
      ring
    rw [harg, Real.exp_add, Real.exp_log (sub_pos.mpr ht.2)]
  have hpoly : 1 - t ^ 6 = (1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5) * (1 - t) := by ring
  rw [hx_rpow, hexp_split, hpoly]
  ring

private lemma majoranaScale_rpow_gamma :
    majoranaScale ^ gamma = (12 : ℝ) ^ (2 * gamma / 3) := by
  have h12 : (0 : ℝ) ≤ 12 := by norm_num
  have hlam_eq : majoranaScale = (12 : ℝ) ^ ((2 / 3 : ℝ)) := by
    rw [majoranaScale_def]
    have h144 : (144 : ℝ) = (12 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h144, ← Real.rpow_mul h12]
    norm_num
  rw [hlam_eq, ← Real.rpow_mul h12]
  congr 1
  ring

/-- Neutral-atom asymptotic coefficient formula
$\beta = \lim_{t \to 1^-} (1 - t^6) x(t)^\gamma = 6 \cdot 12^{2\gamma/3} e^{-2\gamma
\overline{U}}$. -/
theorem reconstruct_beta_formula {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (hint : IntervalIntegrable
      (fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) volume 0 1) :
    Tendsto (fun t => (1 - t ^ 6) * (reconstructX1 u t) ^ gamma)
      (nhdsWithin 1 (Set.Ioo 0 1))
      (nhds (6 * (12 : ℝ) ^ (2 * gamma / 3) * Real.exp (-2 * gamma * majoranaUBar u))) := by
  let g : ℝ → ℝ := fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)
  have hid : Tendsto (fun t : ℝ => t) (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 1) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpoly : Tendsto (fun t : ℝ => 1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 6) := by
    have hc1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 1) :=
      tendsto_const_nhds
    have h := ((((hc1.add hid).add (hid.pow 2)).add (hid.pow 3)).add
      (hid.pow 4)).add (hid.pow 5)
    have h6 : (1 : ℝ) + 1 + 1 ^ 2 + 1 ^ 3 + 1 ^ 4 + 1 ^ 5 = 6 := by norm_num
    rwa [h6] at h
  have hrpow : Tendsto (fun t : ℝ => t ^ (2 * gamma)) (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 1) := by
    have hc : ContinuousAt (fun t : ℝ => t ^ (2 * gamma)) 1 :=
      Real.continuousAt_rpow_const 1 (2 * gamma) (Or.inl one_ne_zero)
    have h : Tendsto (fun t : ℝ => t ^ (2 * gamma))
        (nhdsWithin 1 (Set.Ioo 0 1)) (nhds ((1 : ℝ) ^ (2 * gamma))) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [Real.one_rpow] at h
  have hint_cont : Tendsto (fun t => ∫ t' in (0 : ℝ)..t, g t')
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (majoranaUBar u)) := by
    have hprim : ContinuousOn (fun t => ∫ t' in (0 : ℝ)..t, g t') (Set.uIcc 0 1) :=
      intervalIntegral.continuousOn_primitive_interval' hint
        (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
    rw [Set.uIcc_of_le zero_le_one] at hprim
    have ht1 : Tendsto (fun t => ∫ t' in (0 : ℝ)..t, g t')
        (nhdsWithin 1 (Set.Icc 0 1)) (nhds (∫ t' in (0 : ℝ)..1, g t')) :=
      (hprim 1 ⟨zero_le_one, le_rfl⟩).tendsto
    simpa [majoranaUBar, g] using ht1.mono_left (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
  have hexp : Tendsto (fun t => Real.exp (-2 * gamma * ∫ t' in (0 : ℝ)..t, g t'))
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (Real.exp (-2 * gamma * majoranaUBar u))) :=
    (Real.continuous_exp.tendsto _).comp (hint_cont.const_mul (-2 * gamma))
  have hprod := ((hpoly.mul_const (majoranaScale ^ gamma)).mul hrpow).mul hexp
  have hlim_eq :
      6 * majoranaScale ^ gamma * 1 * Real.exp (-2 * gamma * majoranaUBar u) =
        6 * (12 : ℝ) ^ (2 * gamma / 3) * Real.exp (-2 * gamma * majoranaUBar u) := by
    rw [majoranaScale_rpow_gamma]
    ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (reconstructX1_asymptotic_factor hcont hden ht).symm

/-- Partial-fractions splitting in `\label{eq:M5c}`:
$\frac{2}{t(1 - t^2 u)} = \frac{2}{t} + \frac{2 t u}{1 - t^2 u}$. -/
theorem majoranaCase1_dx_split {t u : ℝ} (ht : t ≠ 0) (hden : 1 - t ^ 2 * u ≠ 0) :
    2 / (t * (1 - t ^ 2 * u)) = 2 / t + 2 * (t * u / (1 - t ^ 2 * u)) := by
  field_simp [ht, hden]
  ring

/-- Logarithmic form $\log\bigl(6 \cdot 12^{2\gamma/3} / \beta\bigr) = 2\gamma\overline{U}$
of `\label{eq:M5e}` and `\label{eq:SA3b}`. -/
theorem log_beta_eq_two_gamma_UBar {u : ℝ → ℝ} {beta : ℝ}
    (hbeta : beta = 6 * (12 : ℝ) ^ (2 * gamma / 3) * Real.exp (-2 * gamma * majoranaUBar u)) :
    Real.log (6 * (12 : ℝ) ^ (2 * gamma / 3) / beta) = 2 * gamma * majoranaUBar u := by
  have h12 : (0 : ℝ) < (12 : ℝ) ^ (2 * gamma / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hexp : 0 < Real.exp (-2 * gamma * majoranaUBar u) := Real.exp_pos _
  rw [hbeta]
  have hdiv :
      6 * (12 : ℝ) ^ (2 * gamma / 3) /
          (6 * (12 : ℝ) ^ (2 * gamma / 3) * Real.exp (-2 * gamma * majoranaUBar u)) =
        Real.exp (2 * gamma * majoranaUBar u) := by
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) h12.ne') hexp.ne')]
    calc
      6 * (12 : ℝ) ^ (2 * gamma / 3)
        = 6 * (12 : ℝ) ^ (2 * gamma / 3) * 1 := (mul_one _).symm
      _ = 6 * (12 : ℝ) ^ (2 * gamma / 3) *
            (Real.exp (2 * gamma * majoranaUBar u) * Real.exp (-2 * gamma * majoranaUBar u)) := by
          rw [← Real.exp_add, show 2 * gamma * majoranaUBar u + -2 * gamma * majoranaUBar u = 0 by
            ring, Real.exp_zero]
      _ = Real.exp (2 * gamma * majoranaUBar u) *
            (6 * (12 : ℝ) ^ (2 * gamma / 3) * Real.exp (-2 * gamma * majoranaUBar u)) := by ring
  rw [hdiv, Real.log_exp]

/-- Exponential prefactor identity $e^{2\kappa\overline{U}} = (6/\beta)^{\kappa/\gamma}
12^{2\kappa/3}$ entering `\label{eq:OA4}`. -/
theorem oa4_prefactor_eq {u : ℝ → ℝ} {beta : ℝ} (kappa : ℝ)
    (hbeta : beta = 6 * (12 : ℝ) ^ (2 * gamma / 3) * Real.exp (-2 * gamma * majoranaUBar u)) :
    Real.exp (2 * kappa * majoranaUBar u) =
      (6 / beta) ^ (kappa / gamma) * (12 : ℝ) ^ (2 * kappa / 3) := by
  have hg : gamma ≠ 0 := gamma_pos.ne'
  have h12 : (0 : ℝ) < (12 : ℝ) ^ (2 * gamma / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hexp : 0 < Real.exp (-2 * gamma * majoranaUBar u) := Real.exp_pos _
  have hratio : 6 / beta =
      (12 : ℝ) ^ (-(2 * gamma / 3)) * Real.exp (2 * gamma * majoranaUBar u) := by
    rw [hbeta, div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) h12.ne') hexp.ne')]
    have hc : (12 : ℝ) ^ (-(2 * gamma / 3)) * (12 : ℝ) ^ (2 * gamma / 3) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 12), neg_add_cancel, Real.rpow_zero]
    have he :
        Real.exp (2 * gamma * majoranaUBar u) * Real.exp (-2 * gamma * majoranaUBar u) = 1 := by
      rw [← Real.exp_add, show 2 * gamma * majoranaUBar u + -2 * gamma * majoranaUBar u = 0 by ring,
        Real.exp_zero]
    calc
      (6 : ℝ) = 6 * 1 * 1 := by ring
      _ = 6 * ((12 : ℝ) ^ (-(2 * gamma / 3)) * (12 : ℝ) ^ (2 * gamma / 3)) *
            (Real.exp (2 * gamma * majoranaUBar u) * Real.exp (-2 * gamma * majoranaUBar u)) := by
          rw [hc, he]
      _ = (12 : ℝ) ^ (-(2 * gamma / 3)) * Real.exp (2 * gamma * majoranaUBar u) *
            (6 * (12 : ℝ) ^ (2 * gamma / 3) * Real.exp (-2 * gamma * majoranaUBar u)) := by ring
  rw [hratio, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.exp_pos _).le,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12), ← Real.exp_mul]
  have h1 : -(2 * gamma / 3) * (kappa / gamma) = -(2 * kappa / 3) := by
    field_simp [hg]
  have h2 : 2 * gamma * majoranaUBar u * (kappa / gamma) = 2 * kappa * majoranaUBar u := by
    field_simp [hg]
  rw [h1, h2, mul_comm ((12 : ℝ) ^ (-(2 * kappa / 3))) (Real.exp (2 * kappa * majoranaUBar u)),
    mul_assoc (Real.exp (2 * kappa * majoranaUBar u))]
  have h12_cancel : (12 : ℝ) ^ (-(2 * kappa / 3)) * (12 : ℝ) ^ (2 * kappa / 3) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 12), neg_add_cancel, Real.rpow_zero]
  rw [h12_cancel, mul_one]

/-- Case (i) $x \to \infty$ endpoint limits $P(x) \to 12$, $Q(x) \to 432$, and
$R(x) \to (3/16)^{1/3}$ along any neutral Thomas--Fermi solution. -/
theorem homPQR_tendsto_atTop_neutral {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) :
    Tendsto (homP F) atTop (nhds 12) ∧
    Tendsto (homQ F) atTop (nhds 432) ∧
    Tendsto (homR F) atTop (nhds ((3 / 16 : ℝ) ^ ((1 / 3 : ℝ)))) := by
  have hx3F : Tendsto (fun x : ℝ => x ^ 3 * F x) atTop (nhds 144) := by
    have h1 : Tendsto (fun x : ℝ => 1 - x ^ 3 * F x / 144) atTop (nhds 0) := by
      have hprod := hF.asymptotic_beta.mul (tendsto_rpow_neg_atTop gamma_pos)
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, mul_one]
    have hmul := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (144 : ℝ)
    rw [sub_zero, mul_one] at hmul
    exact hmul.congr (fun x => by ring)
  have hP : Tendsto (homP F) atTop (nhds 12) := by
    have hc := (Real.continuousAt_rpow_const 144 (1 / 2) (Or.inl (by norm_num))).tendsto.comp hx3F
    have h144 : (144 : ℝ) ^ ((1 / 2 : ℝ)) = 12 := by
      rw [show (144 : ℝ) = (12 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    rw [h144] at hc
    refine hc.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp]
    rw [homP_apply_of_pos (hF.pos hx.le), Real.mul_rpow (pow_nonneg hx.le 3) (hF.pos hx.le).le,
      ← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le]
    norm_num
  have hderiv_mono : MonotoneOn (deriv F) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hF.isTFOn.hasDerivAt_deriv_deriv hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ioi] at hx
        exact (hF.isTFOn.hasDerivAt_deriv_deriv hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ioi] at hx
        rw [(hF.isTFOn.second_deriv_of_pos hx (hF.pos hx.le)).deriv]
        exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (hF.pos hx.le).le _))
  have hQ : Tendsto (homQ F) atTop (nhds 432) := by
    rw [Metric.tendsto_atTop]
    intro eps heps
    have hc_lim : Tendsto (fun c : ℝ => 144 * (c ^ (-(3 : ℝ)) - 1) / (1 - c))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 432) := by
      have hpoly : Tendsto (fun c : ℝ => 144 * (1 + c + c ^ 2) / c ^ 3)
          (nhdsWithin 1 (Set.Iio 1)) (nhds 432) := by
        have hid : Tendsto (fun c : ℝ => c) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
          continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have ht := ((tendsto_const_nhds (x := (144 : ℝ))).mul
          (((tendsto_const_nhds (x := (1 : ℝ))).add hid).add (hid.pow 2))).div
          (hid.pow 3) (by norm_num)
        norm_num at ht
        exact ht
      refine hpoly.congr' ?_
      filter_upwards [(eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with c hc0 (hc1 : c < 1)
      have hc0_ne : c ≠ 0 := hc0.ne'
      have h1c_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.ne'
      rw [show c ^ (-(3 : ℝ)) = (c ^ 3)⁻¹ by
        rw [← Real.rpow_natCast c 3, Real.rpow_neg hc0.le]; rfl]
      field_simp [hc0_ne, h1c_ne]
      ring
    have hd_lim : Tendsto (fun d : ℝ => 144 * (1 - d ^ (-(3 : ℝ))) / (d - 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 432) := by
      have hpoly : Tendsto (fun d : ℝ => 144 * (1 + d + d ^ 2) / d ^ 3)
          (nhdsWithin 1 (Set.Ioi 1)) (nhds 432) := by
        have hid : Tendsto (fun d : ℝ => d) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
          continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have ht := ((tendsto_const_nhds (x := (144 : ℝ))).mul
          (((tendsto_const_nhds (x := (1 : ℝ))).add hid).add (hid.pow 2))).div
          (hid.pow 3) (by norm_num)
        norm_num at ht
        exact ht
      refine hpoly.congr' ?_
      filter_upwards [(eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with d hd0 (hd1 : 1 < d)
      have hd0_ne : d ≠ 0 := hd0.ne'
      have hd1_ne : d - 1 ≠ 0 := sub_ne_zero.mpr hd1.ne'
      rw [show d ^ (-(3 : ℝ)) = (d ^ 3)⁻¹ by
        rw [← Real.rpow_natCast d 3, Real.rpow_neg hd0.le]; rfl]
      field_simp [hd0_ne, hd1_ne]
      ring
    have hc_ev : ∀ᶠ c in nhdsWithin (1 : ℝ) (Set.Iio 1),
        144 * (c ^ (-(3 : ℝ)) - 1) / (1 - c) ∈ Metric.ball 432 (eps / 2) ∧
          ((1 / 2 : ℝ) < c ∧ c < 1) :=
      (hc_lim.eventually (Metric.ball_mem_nhds 432 (by linarith))).and
        (((eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)).filter_mono
          nhdsWithin_le_nhds).and self_mem_nhdsWithin)
    obtain ⟨c, hc_mem, hc_lo, hc_lt1⟩ := hc_ev.exists
    have hc_pos : 0 < c := by linarith
    have hd_ev : ∀ᶠ d in nhdsWithin (1 : ℝ) (Set.Ioi 1),
        144 * (1 - d ^ (-(3 : ℝ))) / (d - 1) ∈ Metric.ball 432 (eps / 2) ∧ 1 < d :=
      (hd_lim.eventually (Metric.ball_mem_nhds 432 (by linarith))).and self_mem_nhdsWithin
    obtain ⟨d, hd_mem, hd_gt1⟩ := hd_ev.exists
    have hd_pos : 0 < d := by linarith
    have hlo_lim : Tendsto (fun x : ℝ => (c ^ (-(3 : ℝ)) * ((c * x) ^ 3 * F (c * x)) -
        x ^ 3 * F x) / (1 - c)) atTop
        (nhds (144 * (c ^ (-(3 : ℝ)) - 1) / (1 - c))) := by
      have hcx : Tendsto (fun x : ℝ => (c * x) ^ 3 * F (c * x)) atTop (nhds 144) :=
        hx3F.comp (tendsto_id.const_mul_atTop hc_pos)
      have hlim := (((hcx.const_mul (c ^ (-(3 : ℝ)))).sub hx3F).div_const (1 - c))
      rw [show (c ^ (-(3 : ℝ)) * 144 - 144) / (1 - c) = 144 * (c ^ (-(3 : ℝ)) - 1) / (1 - c)
        by ring] at hlim
      exact hlim
    have hhi_lim : Tendsto (fun x : ℝ => (x ^ 3 * F x -
        d ^ (-(3 : ℝ)) * ((d * x) ^ 3 * F (d * x))) / (d - 1)) atTop
        (nhds (144 * (1 - d ^ (-(3 : ℝ))) / (d - 1))) := by
      have hdx : Tendsto (fun x : ℝ => (d * x) ^ 3 * F (d * x)) atTop (nhds 144) :=
        hx3F.comp (tendsto_id.const_mul_atTop hd_pos)
      have hlim := ((hx3F.sub (hdx.const_mul (d ^ (-(3 : ℝ))))).div_const (d - 1))
      rw [show (144 - d ^ (-(3 : ℝ)) * 144) / (d - 1) = 144 * (1 - d ^ (-(3 : ℝ))) / (d - 1)
        by ring] at hlim
      exact hlim
    have hc_ub : 144 * (c ^ (-(3 : ℝ)) - 1) / (1 - c) < 432 + eps / 2 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hc_mem
      linarith
    have hd_lb : 432 - eps / 2 < 144 * (1 - d ^ (-(3 : ℝ))) / (d - 1) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hd_mem
      linarith
    obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hlo_lim.eventually (eventually_lt_nhds hc_ub))
    obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hhi_lim.eventually (eventually_gt_nhds hd_lb))
    refine ⟨max 1 (max N1 N2), fun x hx => ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hx)
    have hx1 : N1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hx2 : N2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    have hcx_lt : c * x < x := mul_lt_of_lt_one_left hx_pos hc_lt1
    have hxd_lt : x < d * x := lt_mul_of_one_lt_left hx_pos hd_gt1
    have hcx_pos : 0 < c * x := mul_pos hc_pos hx_pos
    obtain ⟨xi1, hxi1, hsl1⟩ := exists_hasDerivAt_eq_slope F (deriv F) hcx_lt
      (fun y hy =>
        (hF.isTFOn.hasDerivAt_first (lt_of_lt_of_le hcx_pos hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hF.isTFOn.hasDerivAt_first (lt_trans hcx_pos hy.1))
    obtain ⟨xi2, hxi2, hsl2⟩ := exists_hasDerivAt_eq_slope F (deriv F) hxd_lt
      (fun y hy =>
        (hF.isTFOn.hasDerivAt_first (lt_of_lt_of_le hx_pos hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hF.isTFOn.hasDerivAt_first (lt_trans hx_pos hy.1))
    have hd_lo : deriv F xi1 ≤ deriv F x := hderiv_mono (lt_trans hcx_pos hxi1.1) hx_pos hxi1.2.le
    have hd_hi : deriv F x ≤ deriv F xi2 := hderiv_mono hx_pos (lt_trans hx_pos hxi2.1) hxi2.1.le
    have hQ_hi : homQ F x ≤
        (c ^ (-(3 : ℝ)) * ((c * x) ^ 3 * F (c * x)) - x ^ 3 * F x) / (1 - c) := by
      have h1 : (F x - F (c * x)) / (x - c * x) ≤ deriv F x := hsl1.symm ▸ hd_lo
      have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx_pos.le 4
      have hmul := mul_le_mul_of_nonneg_left h1 hx4
      have hc0_ne : c ≠ 0 := hc_pos.ne'
      have h1c_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc_lt1.ne'
      have hx_ne : x ≠ 0 := hx_pos.ne'
      rw [homQ_apply, show c ^ (-(3 : ℝ)) = (c ^ 3)⁻¹ by
        rw [← Real.rpow_natCast c 3, Real.rpow_neg hc_pos.le]; rfl]
      have halg : (c ^ 3)⁻¹ * ((c * x) ^ 3 * F (c * x)) - x ^ 3 * F x =
          -x ^ 3 * (F x - F (c * x)) := by field_simp [hc0_ne]; ring
      have halg2 : -x ^ 3 * (F x - F (c * x)) / (1 - c) =
          -(x ^ 4 * ((F x - F (c * x)) / (x - c * x))) := by
        field_simp [h1c_ne, hx_ne]
      rw [halg, halg2, show -x ^ 4 * deriv F x = -(x ^ 4 * deriv F x) by ring]
      exact neg_le_neg hmul
    have hQ_lo : (x ^ 3 * F x - d ^ (-(3 : ℝ)) * ((d * x) ^ 3 * F (d * x))) / (d - 1) ≤
        homQ F x := by
      have h1 : deriv F x ≤ (F (d * x) - F x) / (d * x - x) := hsl2.symm ▸ hd_hi
      have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx_pos.le 4
      have hmul := mul_le_mul_of_nonneg_left h1 hx4
      have hd0_ne : d ≠ 0 := hd_pos.ne'
      have hd1_ne : d - 1 ≠ 0 := sub_ne_zero.mpr hd_gt1.ne'
      have hx_ne : x ≠ 0 := hx_pos.ne'
      rw [homQ_apply, show d ^ (-(3 : ℝ)) = (d ^ 3)⁻¹ by
        rw [← Real.rpow_natCast d 3, Real.rpow_neg hd_pos.le]; rfl]
      have halg : x ^ 3 * F x - (d ^ 3)⁻¹ * ((d * x) ^ 3 * F (d * x)) =
          -x ^ 3 * (F (d * x) - F x) := by field_simp [hd0_ne]; ring
      have halg2 : -x ^ 3 * (F (d * x) - F x) / (d - 1) =
          -(x ^ 4 * ((F (d * x) - F x) / (d * x - x))) := by
        field_simp [hd1_ne, hx_ne]
      rw [halg, halg2, show -x ^ 4 * deriv F x = -(x ^ 4 * deriv F x) by ring]
      exact neg_le_neg hmul
    have h_hi : homQ F x < 432 + eps := by linarith [hN1 x hx1]
    have h_lo : 432 - eps < homQ F x := by linarith [hN2 x hx2]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hP, hQ, ?_⟩
  have hP_pos : (0 : ℝ) < 12 := by norm_num
  have hc_pow : Tendsto (fun x => homP F x ^ (-(8 / 3 : ℝ))) atTop
      (nhds ((12 : ℝ) ^ (-(8 / 3 : ℝ)))) :=
    (Real.continuousAt_rpow_const 12 (-(8 / 3)) (Or.inl hP_pos.ne')).tendsto.comp hP
  have hmul := hQ.mul hc_pow
  have hval : 432 * (12 : ℝ) ^ (-(8 / 3 : ℝ)) = (3 / 16 : ℝ) ^ ((1 / 3 : ℝ)) := by
    have hpow : (432 * (12 : ℝ) ^ (-(8 / 3 : ℝ))) ^ (3 : ℝ) = 3 / 16 := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
      have hexp : -(8 / 3 : ℝ) * 3 = ((-8 : ℤ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_intCast, zpow_neg]
      norm_num
    calc
      432 * (12 : ℝ) ^ (-(8 / 3 : ℝ))
        = ((432 * (12 : ℝ) ^ (-(8 / 3 : ℝ))) ^ (3 : ℝ)) ^ ((1 / 3 : ℝ)) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ = (3 / 16 : ℝ) ^ ((1 / 3 : ℝ)) := by rw [hpow]
  rw [hval] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hFpos := hF.pos hx.le
  rw [homQ_apply, homP_apply_of_pos hFpos, homR_apply_of_pos hFpos,
    Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hFpos.le _),
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hFpos.le, ← Real.rpow_natCast x 4]
  have hx0 : x ^ (4 : ℝ) * x ^ ((3 / 2 : ℝ) * -(8 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hx]
    norm_num
  calc
    (-x ^ (4 : ℝ) * deriv F x) *
        (x ^ ((3 / 2 : ℝ) * -(8 / 3 : ℝ)) * F x ^ ((1 / 2 : ℝ) * -(8 / 3 : ℝ)))
      = -(x ^ (4 : ℝ) * x ^ ((3 / 2 : ℝ) * -(8 / 3 : ℝ))) *
          F x ^ (-(4 / 3 : ℝ)) * deriv F x := by
          rw [show (1 / 2 : ℝ) * -(8 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num]
          ring
    _ = -F x ^ (-(4 / 3 : ℝ)) * deriv F x := by rw [hx0]; ring

end Papers.arxiv_2603_29482
