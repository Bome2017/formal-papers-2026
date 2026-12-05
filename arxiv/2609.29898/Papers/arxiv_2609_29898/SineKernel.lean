module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aiken Kazin and Shirali Kadyrov,
"Infinitely Many Off-Critical-Line Zeros of the Tempered Xi Function: A Disproof of Yang's
Conjecture", arXiv:2609.29898 (v1), https://arxiv.org/abs/2609.29898v1. Original paper copyright
(c) 2026 Aiken Kazin and Shirali Kadyrov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Tempered Xi Function, Sine-Transform Kernel, and Endpoint Asymptotic

This module formalizes the analytic kernel, integral representations, symmetries, and real-axis
endpoint asymptotic from Aiken Kazin and Shirali Kadyrov, *"Infinitely Many Off-Critical-Line Zeros
of the Tempered Xi Function: A Disproof of Yang's Conjecture"* (`arXiv:2609.29898v1`).

## Main declarations

- `Real.temperedThetaMode`, `Real.temperedXiProfile`, `Real.temperedSineKernel`: the positive-mode
  theta exponents $a_n = \pi n^2$, the differential theta profile
  $M(x) = x^{-1/4} \frac{d}{dx}(x^{3/2} \Phi'(x))$ (built on `Real.riemannPsi`), and the doubly
  exponentially decaying kernel $K(t) = 8 e^{2t} M(e^{2t})$.
- `Real.contDiff_temperedSineKernel`, `Real.temperedSineKernel_pos`,
  `Real.exists_abs_iteratedDeriv_temperedSineKernel_le`,
  `Real.integrableOn_iteratedDeriv_temperedSineKernel`,
  `Real.tendsto_iteratedDeriv_temperedSineKernel_atTop`: smoothness, strict positivity on
  $[0, \infty)$, and super-exponential derivative bounds for $K^{(j)}$.
- `Complex.half_mul_zetaEntireCompletion_eq_integral_cosh`: the classical folded hyperbolic-cosine
  integral representation of the Riemann $\xi$ function (`(1 / 2) * zetaEntireCompletion s`).
- `Complex.temperedXi`, `Complex.temperedSineTransform`, `Complex.temperedXi_half_add`,
  `Complex.temperedXi_half_add_I_mul`, `Complex.temperedXi_eq_neg_one_sub`,
  `Complex.conj_temperedXi`: Yang's tempered $\widehat\xi(s)$, the Fourier sine transform $S(z)$,
  the critical-line transport identity $\widehat\xi(1/2 + i z) = i S(z)$, and functional/conjugation
  symmetries.
- `Complex.temperedSineTransform_ofReal_eq_div_sub`,
  `Complex.isBigO_temperedSineTransform_sub_div_cocompact`,
  `Complex.tendsto_temperedSineTransform_ofReal_atTop`,
  `Complex.tendsto_temperedSineTransform_ofReal_atBot`: two-fold integration-by-parts identity and
  $S(y) = K(0)/y + O(|y|^{-2})$ asymptotic as $|y| \to \infty$.

## Source correspondence

- `disproof.tex` (`arXiv:2609.29898v1`):
  - Section 1 (`\label{sec:intro}`):
    - Theta tail $\Phi = \psi$ and profile $M(x)$: `Real.riemannPsi_eq_tsum_pnat`,
      `Real.temperedXiProfile`, `Real.temperedXiProfile_def`, `Real.temperedXiProfile_eq_add`
    - Equation (`\label{eq:xi-classical}`): `Complex.integrableOn_temperedXiProfile_mul_cosh`,
      `Complex.half_mul_zetaEntireCompletion_eq_integral_cosh`
    - Equation (`\label{eq:def}`): `Complex.temperedXi`, `Complex.temperedXi_def`,
      `Complex.integrableOn_temperedXiProfile_mul_sinh`, `Complex.temperedXi_half`
  - Section 2 (`\label{sec:kernel}`):
    - Equation (`\label{eq:Mseries}`): `Real.temperedThetaMode`, `Real.temperedXiProfile_eq_tsum`,
      `Real.temperedXiProfile_pos`
    - Equation (`\label{eq:K}`): `Real.temperedSineKernel`, `Real.temperedSineKernel_def`,
      `Real.temperedSineKernel_eq_tsum`
    - Equation (`\label{eq:xihatK}`): `Complex.integrableOn_temperedSineKernel_mul_sinh`,
      `Complex.temperedXi_half_add`
    - Equation (`\label{eq:S}`): `Complex.temperedSineTransform`,
      `Complex.temperedSineTransform_def`, `Complex.integrableOn_temperedSineKernel_mul_sin`,
      `Complex.temperedSineTransform_ofReal_eq`
    - Equation (`\label{eq:transport}`): `Complex.temperedXi_half_add_I_mul`,
      `Complex.temperedXi_eq_I_mul_temperedSineTransform`
    - Lemma 1 (`\label{lem:kernel}`, `\label{eq:decay}`): `Real.contDiff_temperedSineKernel`,
      `Real.contDiffOn_temperedSineKernel_Ici`, `Real.temperedSineKernel_pos`,
      `Real.exists_abs_iteratedDeriv_temperedSineKernel_le`,
      `Real.integrableOn_iteratedDeriv_temperedSineKernel`,
      `Real.integrableOn_iteratedDeriv_temperedSineKernel_Ici`,
      `Real.tendsto_iteratedDeriv_temperedSineKernel_atTop`
  - Section 3 (`\label{sec:realzeros}`):
    - Lemma 3 (`\label{lem:asymptotic}`, `\label{eq:ibp}`, `\label{eq:K0}`, `\label{eq:asy}`):
      `Real.temperedSineKernel_zero_eq_tsum`, `Real.temperedSineKernel_zero_pos`,
      `Complex.temperedSineTransform_ofReal_eq_div_sub`,
      `Complex.temperedSineTransform_ofReal_re_eq_div_sub`,
      `Complex.isBigO_temperedSineTransform_sub_div_cocompact`,
      `Complex.tendsto_temperedSineTransform_ofReal_atTop`,
      `Complex.tendsto_temperedSineTransform_ofReal_atBot`
  - Section 5 (`\label{sec:numerics}`, symmetries):
    - Functional negation and conjugation symmetries: `Complex.temperedXi_one_sub`,
      `Complex.temperedXi_eq_neg_one_sub`, `Complex.conj_temperedXi`,
      `Complex.conj_temperedSineTransform`

-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2609_29898

namespace Real

/-! ### Positive-Integer Theta Modes and Profile $M(x)$ -/

/-- Reindexing of `Real.riemannPsi` over `ℕ+`:
$\Phi(x) = \sum_{n \in \mathbb{N}_+} e^{-\pi n^2 x}$. -/
theorem riemannPsi_eq_tsum_pnat (x : ℝ) :
    Real.riemannPsi x = ∑' n : ℕ+, Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) := by
  rw [Real.riemannPsi_def, ← Equiv.pnatEquivNat.symm.tsum_eq]
  exact tsum_congr fun n ↦ by simp

/-- The $n$-th Jacobi theta mode $a_n = \pi n^2$ for $n \in \mathbb{N}_+$. -/
def temperedThetaMode (n : ℕ+) : ℝ :=
  Real.pi * (n : ℝ) ^ 2

/-- Definitional unfolding of `Real.temperedThetaMode`. -/
lemma temperedThetaMode_def (n : ℕ+) : temperedThetaMode n = Real.pi * (n : ℝ) ^ 2 := rfl

/-- Strict positivity $a_n > 0$ for every $n \in \mathbb{N}_+$. -/
theorem temperedThetaMode_pos (n : ℕ+) : 0 < temperedThetaMode n := by
  rw [temperedThetaMode_def]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  positivity

/-- Lower bound $\pi \le a_n$ for every $n \in \mathbb{N}_+$. -/
theorem pi_le_temperedThetaMode (n : ℕ+) : Real.pi ≤ temperedThetaMode n := by
  rw [temperedThetaMode_def]
  have hn : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  nlinarith [Real.pi_pos]

/-- Strict lower bound $3 / 2 < a_n$ for every $n \in \mathbb{N}_+$. -/
theorem three_div_two_lt_temperedThetaMode (n : ℕ+) : (3 / 2 : ℝ) < temperedThetaMode n := by
  linarith [Real.pi_gt_three, pi_le_temperedThetaMode n]

private lemma summable_pow_mul_exp_neg_temperedThetaMode (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ+ ↦ (n : ℝ) ^ k * Real.exp (-temperedThetaMode n * x) := by
  rw [← Equiv.pnatEquivNat.symm.summable_iff]
  refine (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat k hx).congr fun n ↦ ?_
  simp [temperedThetaMode_def, neg_mul]

private lemma summable_mode_pow_mul_exp_neg_temperedThetaMode (p : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ+ ↦ temperedThetaMode n ^ p * Real.exp (-temperedThetaMode n * x) := by
  have h := (summable_pow_mul_exp_neg_temperedThetaMode (2 * p) hx).mul_left (Real.pi ^ p)
  refine h.congr fun n ↦ ?_
  rw [temperedThetaMode_def, mul_pow, ← pow_mul, mul_comm 2 p]
  ring

/-- The differential theta profile
$M(x) = x^{-1/4} \frac{d}{dx}\bigl(x^{3/2} \Phi'(x)\bigr)$ appearing in the classical Riemann $\xi$
and tempered $\widehat\xi$ integral representations. -/
def temperedXiProfile (x : ℝ) : ℝ :=
  x ^ (-(1 / 4 : ℝ)) * deriv (fun y : ℝ ↦ y ^ (3 / 2 : ℝ) * deriv Real.riemannPsi y) x

/-- Definitional unfolding of `Real.temperedXiProfile`. -/
lemma temperedXiProfile_def (x : ℝ) :
    temperedXiProfile x =
      x ^ (-(1 / 4 : ℝ)) * deriv (fun y : ℝ ↦ y ^ (3 / 2 : ℝ) * deriv Real.riemannPsi y) x :=
  rfl

/-- Expanded derivative formula $M(x) = x^{5/4}\Phi''(x) + \frac{3}{2} x^{1/4}\Phi'(x)$ for
$x > 0$. -/
theorem temperedXiProfile_eq_add {x : ℝ} (hx : 0 < x) :
    temperedXiProfile x =
      x ^ (5 / 4 : ℝ) * deriv (deriv Real.riemannPsi) x +
        (3 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * deriv Real.riemannPsi x := by
  rw [temperedXiProfile_def]
  have hp : HasDerivAt (fun y : ℝ ↦ y ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd : HasDerivAt (deriv Real.riemannPsi) (deriv (deriv Real.riemannPsi) x) x :=
    (Real.hasDerivAt_deriv_riemannPsi hx).differentiableAt.hasDerivAt
  rw [(hp.fun_mul hd).deriv, mul_add]
  have h1 : x ^ (-(1 / 4 : ℝ)) * (x ^ (3 / 2 : ℝ) * deriv (deriv Real.riemannPsi) x) =
      x ^ (5 / 4 : ℝ) * deriv (deriv Real.riemannPsi) x := by
    rw [← mul_assoc, ← Real.rpow_add hx]; norm_num
  have h2 : x ^ (-(1 / 4 : ℝ)) * ((3 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) - 1) * deriv Real.riemannPsi x) =
      (3 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * deriv Real.riemannPsi x := by
    rw [show x ^ (-(1 / 4 : ℝ)) * ((3 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) - 1) * deriv Real.riemannPsi x) =
      (3 / 2 : ℝ) * (x ^ (-(1 / 4 : ℝ)) * x ^ ((3 / 2 : ℝ) - 1)) * deriv Real.riemannPsi x by ring,
      ← Real.rpow_add hx]
    norm_num
  rw [h1, h2, add_comm]

/-- Smoothness of `Real.temperedXiProfile` on $(0, \infty)$. -/
theorem contDiffOn_temperedXiProfile : ContDiffOn ℝ ⊤ temperedXiProfile (Set.Ioi 0) := by
  have hd1 : ContDiffOn ℝ ⊤ (deriv Real.riemannPsi) (Ioi 0) :=
    Real.contDiffOn_riemannPsi.deriv_of_isOpen isOpen_Ioi le_top
  have hd2 : ContDiffOn ℝ ⊤ (deriv (deriv Real.riemannPsi)) (Ioi 0) :=
    hd1.deriv_of_isOpen isOpen_Ioi le_top
  have hr1 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ x ^ (5 / 4 : ℝ)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun x hx ↦ hx.out.ne'
  have hr2 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun x hx ↦ hx.out.ne'
  refine ((hr1.mul hd2).add (((contDiffOn_const (c := (3 / 2 : ℝ))).mul hr2).mul hd1)).congr
    fun x hx ↦ temperedXiProfile_eq_add hx

/-- Series expansion $M(x) = \sum_{n=1}^\infty (a_n^2 x^{5/4} - \frac{3}{2} a_n x^{1/4}) e^{-a_n x}$
for $x > 0$. -/
theorem temperedXiProfile_eq_tsum {x : ℝ} (hx : 0 < x) :
    temperedXiProfile x =
      ∑' n : ℕ+,
        (temperedThetaMode n ^ 2 * x ^ (5 / 4 : ℝ) -
            (3 / 2 : ℝ) * temperedThetaMode n * x ^ (1 / 4 : ℝ)) *
          Real.exp (-temperedThetaMode n * x) := by
  rw [temperedXiProfile_eq_add hx, Real.deriv_deriv_riemannPsi_eq_tsum hx,
    Real.deriv_riemannPsi_eq_tsum hx]
  have hs (k : ℕ) :
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) =
        ∑' n : ℕ+, (n : ℝ) ^ k * Real.exp (-temperedThetaMode n * x) := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    exact tsum_congr fun n ↦ by simp [temperedThetaMode_def, neg_mul]
  rw [hs 4, hs 2, ← mul_assoc, ← tsum_mul_left, ← mul_assoc, ← tsum_mul_left]
  have hsum1 := (summable_pow_mul_exp_neg_temperedThetaMode 4 hx).mul_left
    (x ^ (5 / 4 : ℝ) * Real.pi ^ 2)
  have hsum2 := (summable_pow_mul_exp_neg_temperedThetaMode 2 hx).mul_left
    ((3 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * (-Real.pi))
  rw [← hsum1.tsum_add hsum2]
  refine tsum_congr fun n ↦ ?_
  simp only [temperedThetaMode_def]; ring

/-- Strict positivity $M(x) > 0$ for every $x \ge 1$. -/
theorem temperedXiProfile_pos {x : ℝ} (hx : 1 ≤ x) : 0 < temperedXiProfile x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [temperedXiProfile_eq_tsum hx0]
  have hsum : Summable fun n : ℕ+ ↦
      (temperedThetaMode n ^ 2 * x ^ (5 / 4 : ℝ) -
          (3 / 2 : ℝ) * temperedThetaMode n * x ^ (1 / 4 : ℝ)) *
        Real.exp (-temperedThetaMode n * x) := by
    refine (((summable_mode_pow_mul_exp_neg_temperedThetaMode 2 hx0).mul_left (x ^ (5 / 4 : ℝ))).sub
      ((summable_mode_pow_mul_exp_neg_temperedThetaMode 1 hx0).mul_left
        ((3 / 2 : ℝ) * x ^ (1 / 4 : ℝ)))).congr fun n ↦ ?_
    simp only [pow_one]; ring
  have hterm_pos (n : ℕ+) :
      0 < (temperedThetaMode n ^ 2 * x ^ (5 / 4 : ℝ) -
          (3 / 2 : ℝ) * temperedThetaMode n * x ^ (1 / 4 : ℝ)) *
        Real.exp (-temperedThetaMode n * x) := by
    have hpow54 : x ^ (5 / 4 : ℝ) = x ^ (1 / 4 : ℝ) * x := by
      rw [show (5 / 4 : ℝ) = (1 / 4 : ℝ) + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
    rw [show temperedThetaMode n ^ 2 * x ^ (5 / 4 : ℝ) -
        (3 / 2 : ℝ) * temperedThetaMode n * x ^ (1 / 4 : ℝ) =
      temperedThetaMode n * x ^ (1 / 4 : ℝ) * (temperedThetaMode n * x - 3 / 2) by
        rw [hpow54]; ring]
    have ha_pos := temperedThetaMode_pos n
    have ha_gt := three_div_two_lt_temperedThetaMode n
    have hsub : 0 < temperedThetaMode n * x - 3 / 2 := by nlinarith
    have hrpow : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
    positivity
  exact hsum.tsum_pos (fun n ↦ (hterm_pos n).le) 1 (hterm_pos 1)

/-! ### Sine-Transform Kernel $K(t)$ and Doubly Exponential Decay -/

/-- The sine-transform kernel $K(t) = 8 e^{2t} M(e^{2t})$ obtained under $x = e^{2t}$. -/
def temperedSineKernel (t : ℝ) : ℝ :=
  8 * Real.exp (2 * t) * temperedXiProfile (Real.exp (2 * t))

/-- Definitional unfolding of `Real.temperedSineKernel`. -/
lemma temperedSineKernel_def (t : ℝ) :
    temperedSineKernel t = 8 * Real.exp (2 * t) * temperedXiProfile (Real.exp (2 * t)) := rfl

/-- Series expansion
$K(t) = 8 \sum_{n=1}^\infty (a_n^2 e^{9t/2} - \frac{3}{2} a_n e^{5t/2}) e^{-a_n e^{2t}}$ for all
$t \in \mathbb{R}$. -/
theorem temperedSineKernel_eq_tsum (t : ℝ) :
    temperedSineKernel t =
      8 * ∑' n : ℕ+,
        (temperedThetaMode n ^ 2 * Real.exp (9 * t / 2) -
            (3 / 2 : ℝ) * temperedThetaMode n * Real.exp (5 * t / 2)) *
          Real.exp (-temperedThetaMode n * Real.exp (2 * t)) := by
  rw [temperedSineKernel_def, temperedXiProfile_eq_tsum (Real.exp_pos (2 * t)), mul_assoc,
    ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hexp (q r : ℝ) (hqr : 2 * t + 2 * t * q = r) :
      Real.exp (2 * t) * Real.exp (2 * t) ^ q = Real.exp r := by
    rw [← Real.exp_mul, ← Real.exp_add, hqr]
  rw [show Real.exp (2 * t) *
      ((temperedThetaMode n ^ 2 * Real.exp (2 * t) ^ (5 / 4 : ℝ) -
          (3 / 2 : ℝ) * temperedThetaMode n * Real.exp (2 * t) ^ (1 / 4 : ℝ)) *
        Real.exp (-temperedThetaMode n * Real.exp (2 * t))) =
    (temperedThetaMode n ^ 2 * (Real.exp (2 * t) * Real.exp (2 * t) ^ (5 / 4 : ℝ)) -
        (3 / 2 : ℝ) * temperedThetaMode n * (Real.exp (2 * t) * Real.exp (2 * t) ^ (1 / 4 : ℝ))) *
      Real.exp (-temperedThetaMode n * Real.exp (2 * t)) by ring,
    hexp (5 / 4) (9 * t / 2) (by ring), hexp (1 / 4) (5 * t / 2) (by ring)]

/-- Explicit endpoint series
$K(0) = 8 \sum_{n=1}^\infty (\pi^2 n^4 - \frac{3}{2} \pi n^2) e^{-\pi n^2}$. -/
theorem temperedSineKernel_zero_eq_tsum :
    temperedSineKernel 0 =
      8 * ∑' n : ℕ+,
        (Real.pi ^ 2 * (n : ℝ) ^ 4 - (3 / 2 : ℝ) * Real.pi * (n : ℝ) ^ 2) *
          Real.exp (-Real.pi * (n : ℝ) ^ 2) := by
  rw [temperedSineKernel_eq_tsum 0]
  congr 1
  refine tsum_congr fun n ↦ ?_
  simp only [temperedThetaMode_def, mul_zero, zero_div, Real.exp_zero, mul_one, neg_mul]; ring

/-- Strict positivity $K(t) > 0$ for every $t \ge 0$. -/
theorem temperedSineKernel_pos {t : ℝ} (ht : 0 ≤ t) : 0 < temperedSineKernel t := by
  rw [temperedSineKernel_def]
  have hM := temperedXiProfile_pos (Real.one_le_exp (by linarith) : 1 ≤ Real.exp (2 * t))
  positivity

/-- Strict positivity of the endpoint value $K(0) > 0$. -/
theorem temperedSineKernel_zero_pos : 0 < temperedSineKernel 0 :=
  temperedSineKernel_pos le_rfl

/-- Smoothness ($C^\infty$) of `Real.temperedSineKernel` on $\mathbb{R}$. -/
theorem contDiff_temperedSineKernel : ContDiff ℝ ⊤ temperedSineKernel := by
  have hexp : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (2 * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  exact (contDiff_const.mul hexp).mul
    (contDiffOn_temperedXiProfile.comp_contDiff hexp fun t ↦ Real.exp_pos (2 * t))

/-- Smoothness ($C^\infty$) of `Real.temperedSineKernel` on $[0, \infty)$. -/
theorem contDiffOn_temperedSineKernel_Ici : ContDiffOn ℝ ⊤ temperedSineKernel (Set.Ici 0) :=
  contDiff_temperedSineKernel.contDiffOn

private def modeExpSeries (α : ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ+, temperedThetaMode n ^ p * Real.exp (α * t - temperedThetaMode n * Real.exp (2 * t))

private lemma summable_modeExpSeries (α : ℝ) (p : ℕ) (t : ℝ) :
    Summable fun n : ℕ+ ↦
      temperedThetaMode n ^ p * Real.exp (α * t - temperedThetaMode n * Real.exp (2 * t)) := by
  refine ((summable_mode_pow_mul_exp_neg_temperedThetaMode p (Real.exp_pos (2 * t))).mul_left
    (Real.exp (α * t))).congr fun n ↦ ?_
  rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]; ring

private lemma temperedSineKernel_eq_modeExpSeries (t : ℝ) :
    temperedSineKernel t =
      8 * modeExpSeries (9 / 2) 2 t + (-12) * modeExpSeries (5 / 2) 1 t := by
  rw [temperedSineKernel_eq_tsum, modeExpSeries, modeExpSeries]
  have hs1 := summable_modeExpSeries (9 / 2) 2 t
  have hs2 := (summable_modeExpSeries (5 / 2) 1 t).mul_left (3 / 2 : ℝ)
  have hsub :
      (∑' n : ℕ+,
          (temperedThetaMode n ^ 2 * Real.exp (9 * t / 2) -
              (3 / 2 : ℝ) * temperedThetaMode n * Real.exp (5 * t / 2)) *
            Real.exp (-temperedThetaMode n * Real.exp (2 * t))) =
        (∑' n : ℕ+, temperedThetaMode n ^ 2 *
            Real.exp ((9 / 2 : ℝ) * t - temperedThetaMode n * Real.exp (2 * t))) -
          (3 / 2 : ℝ) * ∑' n : ℕ+, temperedThetaMode n ^ 1 *
            Real.exp ((5 / 2 : ℝ) * t - temperedThetaMode n * Real.exp (2 * t)) := by
    rw [← tsum_mul_left, ← hs1.tsum_sub hs2]
    refine tsum_congr fun n ↦ ?_
    have e1 : 9 * t / 2 + -temperedThetaMode n * Real.exp (2 * t) =
        (9 / 2 : ℝ) * t - temperedThetaMode n * Real.exp (2 * t) := by ring
    have e2 : 5 * t / 2 + -temperedThetaMode n * Real.exp (2 * t) =
        (5 / 2 : ℝ) * t - temperedThetaMode n * Real.exp (2 * t) := by ring
    simp only [pow_one, sub_mul, mul_assoc, ← Real.exp_add, e1, e2]
  rw [hsub]; ring

private lemma modeExp_bound_on_Ioo (β t₀ : ℝ) {t : ℝ} (ht : t ∈ Ioo (t₀ - 1) (t₀ + 1)) (n : ℕ+) :
    Real.exp (β * t - temperedThetaMode n * Real.exp (2 * t)) ≤
      Real.exp (|β| * (|t₀| + 1)) *
        Real.exp (-temperedThetaMode n * Real.exp (2 * (t₀ - 1))) := by
  have ht_abs : |t| ≤ |t₀| + 1 :=
    abs_le.mpr ⟨by linarith [neg_le_abs t₀, ht.1], by linarith [le_abs_self t₀, ht.2]⟩
  have hx_le : Real.exp (2 * (t₀ - 1)) ≤ Real.exp (2 * t) :=
    Real.exp_le_exp.mpr (by linarith [ht.1])
  have ha_nonneg := (temperedThetaMode_pos n).le
  have hβt : β * t ≤ |β| * (|t₀| + 1) :=
    (le_abs_self _).trans ((abs_mul β t).le.trans
      (mul_le_mul_of_nonneg_left ht_abs (abs_nonneg β)))
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma hasDerivAt_modeExpSeries (α : ℝ) (p : ℕ) (t₀ : ℝ) :
    HasDerivAt (modeExpSeries α p)
      (α * modeExpSeries α p t₀ + (-2) * modeExpSeries (α + 2) (p + 1) t₀) t₀ := by
  let U : Set ℝ := Ioo (t₀ - 1) (t₀ + 1)
  let x₀ : ℝ := Real.exp (2 * (t₀ - 1))
  have hx₀ : 0 < x₀ := Real.exp_pos _
  let g : ℕ+ → ℝ → ℝ := fun n t ↦
    temperedThetaMode n ^ p * Real.exp (α * t - temperedThetaMode n * Real.exp (2 * t))
  let g' : ℕ+ → ℝ → ℝ := fun n t ↦
    α * (temperedThetaMode n ^ p * Real.exp (α * t - temperedThetaMode n * Real.exp (2 * t))) -
      2 * (temperedThetaMode n ^ (p + 1) *
        Real.exp ((α + 2) * t - temperedThetaMode n * Real.exp (2 * t)))
  let u : ℕ+ → ℝ := fun n ↦
    |α| * Real.exp (|α| * (|t₀| + 1)) *
        (temperedThetaMode n ^ p * Real.exp (-temperedThetaMode n * x₀)) +
      2 * Real.exp (|α + 2| * (|t₀| + 1)) *
        (temperedThetaMode n ^ (p + 1) * Real.exp (-temperedThetaMode n * x₀))
  have hu : Summable u :=
    ((summable_mode_pow_mul_exp_neg_temperedThetaMode p hx₀).mul_left _).add
      ((summable_mode_pow_mul_exp_neg_temperedThetaMode (p + 1) hx₀).mul_left _)
  have hg : ∀ n : ℕ+, ∀ t ∈ U, HasDerivAt (g n) (g' n t) t := by
    intro n t _
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul α
    have harg := h1.fun_sub (hlin.exp.const_mul (temperedThetaMode n))
    refine (harg.exp.const_mul (temperedThetaMode n ^ p)).congr_deriv ?_
    simp only [g', pow_succ]
    rw [show Real.exp ((α + 2) * t - temperedThetaMode n * Real.exp (2 * t)) =
      Real.exp (α * t - temperedThetaMode n * Real.exp (2 * t)) * Real.exp (2 * t) by
        rw [← Real.exp_add]; congr 1; ring]
    ring
  have hg' : ∀ n : ℕ+, ∀ t ∈ U, ‖g' n t‖ ≤ u n := by
    intro n t ht
    have ha0 := (temperedThetaMode_pos n).le
    have hp0 : 0 ≤ temperedThetaMode n ^ p := pow_nonneg ha0 p
    have hp1 : 0 ≤ temperedThetaMode n ^ (p + 1) := pow_nonneg ha0 (p + 1)
    have he1 := modeExp_bound_on_Ioo α t₀ ht n
    have he2 := modeExp_bound_on_Ioo (α + 2) t₀ ht n
    refine (norm_sub_le _ _).trans ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hp1,
      abs_of_pos (Real.exp_pos _), abs_of_pos (zero_lt_two' ℝ), u, x₀]
    have b1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he1 hp0) (abs_nonneg α)
    have b2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he2 hp1) (zero_le_two (α := ℝ))
    linarith
  have ht₀_mem : t₀ ∈ U := ⟨by linarith, by linarith⟩
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ+, g n t) (∑' n : ℕ+, g' n t₀) t₀ :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' ht₀_mem
      (summable_modeExpSeries α p t₀) ht₀_mem
  have hval : (∑' n : ℕ+, g' n t₀) =
      α * modeExpSeries α p t₀ + (-2) * modeExpSeries (α + 2) (p + 1) t₀ := by
    dsimp only [g', modeExpSeries]
    rw [((summable_modeExpSeries α p t₀).mul_left α).tsum_sub
      ((summable_modeExpSeries (α + 2) (p + 1) t₀).mul_left 2), tsum_mul_left, tsum_mul_left]
    ring
  rw [← hval]
  exact hsum

private lemma deriv_modeExpSeries (α : ℝ) (p : ℕ) :
    deriv (modeExpSeries α p) =
      fun t : ℝ ↦ α * modeExpSeries α p t + (-2) * modeExpSeries (α + 2) (p + 1) t :=
  funext fun t ↦ (hasDerivAt_modeExpSeries α p t).deriv

private lemma contDiff_nat_modeExpSeries :
    ∀ m : ℕ, ∀ (α : ℝ) (p : ℕ), ContDiff ℝ m (modeExpSeries α p)
  | 0, α, p => contDiff_zero.mpr <|
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_modeExpSeries α p t).continuousAt
  | m + 1, α, p => by
      push_cast
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hasDerivAt_modeExpSeries α p t).differentiableAt, by simp, ?_⟩
      rw [deriv_modeExpSeries]
      exact (contDiff_const.mul (contDiff_nat_modeExpSeries m α p)).add
        (contDiff_const.mul (contDiff_nat_modeExpSeries m (α + 2) (p + 1)))

private lemma exists_abs_modeExpSeries_le (α : ℝ) (p : ℕ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      |modeExpSeries α p t| ≤ C * Real.exp (α * t - Real.pi * Real.exp (2 * t)) := by
  have hs := summable_mode_pow_mul_exp_neg_temperedThetaMode p zero_lt_one
  have hs_pos : 0 < ∑' n : ℕ+, temperedThetaMode n ^ p * Real.exp (-temperedThetaMode n * 1) :=
    hs.tsum_pos (fun n ↦ by have := temperedThetaMode_pos n; positivity) 1
      (by have := temperedThetaMode_pos 1; positivity)
  refine ⟨Real.exp Real.pi *
      ∑' n : ℕ+, temperedThetaMode n ^ p * Real.exp (-temperedThetaMode n * 1),
    by positivity, fun t ht ↦ ?_⟩
  have hnonneg : 0 ≤ modeExpSeries α p t :=
    tsum_nonneg fun n ↦ by have := temperedThetaMode_pos n; positivity
  rw [abs_of_nonneg hnonneg, modeExpSeries, mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
  refine (summable_modeExpSeries α p t).tsum_le_tsum (fun n ↦ ?_) ((hs.mul_right _).mul_left _)
  have hu : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have ha := pi_le_temperedThetaMode n
  have ha0 := (temperedThetaMode_pos n).le
  rw [mul_one, show Real.exp Real.pi *
      (temperedThetaMode n ^ p * Real.exp (-temperedThetaMode n) *
        Real.exp (α * t - Real.pi * Real.exp (2 * t))) =
    temperedThetaMode n ^ p *
      Real.exp (Real.pi - temperedThetaMode n + α * t - Real.pi * Real.exp (2 * t)) by
      rw [show Real.exp Real.pi * (temperedThetaMode n ^ p * Real.exp (-temperedThetaMode n) *
          Real.exp (α * t - Real.pi * Real.exp (2 * t))) =
        temperedThetaMode n ^ p * (Real.exp Real.pi * Real.exp (-temperedThetaMode n) *
          Real.exp (α * t - Real.pi * Real.exp (2 * t))) by ring, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg ha0 p)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu)]

private lemma exists_abs_iteratedDeriv_modeExpSeries_le :
    ∀ (j : ℕ) (α : ℝ) (p : ℕ), ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      |iteratedDeriv j (modeExpSeries α p) t| ≤
        C * Real.exp ((α + 2 * (j : ℝ)) * t - Real.pi * Real.exp (2 * t))
  | 0, α, p => by
      obtain ⟨C, hC, hb⟩ := exists_abs_modeExpSeries_le α p
      exact ⟨C, hC, fun t ht ↦ by
        simpa only [iteratedDeriv_zero, Nat.cast_zero, mul_zero, add_zero] using hb t ht⟩
  | j + 1, α, p => by
      obtain ⟨C₁, hC₁, hb₁⟩ := exists_abs_iteratedDeriv_modeExpSeries_le j α p
      obtain ⟨C₂, hC₂, hb₂⟩ := exists_abs_iteratedDeriv_modeExpSeries_le j (α + 2) (p + 1)
      refine ⟨|α| * C₁ + 2 * C₂ + 1, by positivity, fun t ht ↦ ?_⟩
      have hcd₁ : ContDiff ℝ j (fun s : ℝ ↦ α * modeExpSeries α p s) :=
        contDiff_const.mul (contDiff_nat_modeExpSeries j α p)
      have hcd₂ : ContDiff ℝ j (fun s : ℝ ↦ (-2 : ℝ) * modeExpSeries (α + 2) (p + 1) s) :=
        contDiff_const.mul (contDiff_nat_modeExpSeries j (α + 2) (p + 1))
      rw [iteratedDeriv_succ', deriv_modeExpSeries,
        iteratedDeriv_fun_add hcd₁.contDiffAt hcd₂.contDiffAt,
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
        show α * iteratedDeriv j (modeExpSeries α p) t +
          -2 * iteratedDeriv j (modeExpSeries (α + 2) (p + 1)) t =
          α * iteratedDeriv j (modeExpSeries α p) t -
            2 * iteratedDeriv j (modeExpSeries (α + 2) (p + 1)) t by ring]
      have he₁ : Real.exp ((α + 2 * (j : ℝ)) * t - Real.pi * Real.exp (2 * t)) ≤
          Real.exp ((α + 2 * ((j + 1 : ℕ) : ℝ)) * t - Real.pi * Real.exp (2 * t)) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith)
      have he₂ : Real.exp ((α + 2 + 2 * (j : ℝ)) * t - Real.pi * Real.exp (2 * t)) =
          Real.exp ((α + 2 * ((j + 1 : ℕ) : ℝ)) * t - Real.pi * Real.exp (2 * t)) := by
        congr 1; push_cast; ring
      have h1 := mul_le_mul_of_nonneg_left ((hb₁ t ht).trans
        (mul_le_mul_of_nonneg_left he₁ hC₁.le)) (abs_nonneg α)
      have h2 := mul_le_mul_of_nonneg_left (he₂ ▸ hb₂ t ht) (zero_le_two (α := ℝ))
      have hexp_pos :=
        Real.exp_pos ((α + 2 * ((j + 1 : ℕ) : ℝ)) * t - Real.pi * Real.exp (2 * t))
      have habs : |α * iteratedDeriv j (modeExpSeries α p) t -
          2 * iteratedDeriv j (modeExpSeries (α + 2) (p + 1)) t| ≤
          |α| * |iteratedDeriv j (modeExpSeries α p) t| +
            2 * |iteratedDeriv j (modeExpSeries (α + 2) (p + 1)) t| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
      linarith

/-- Uniform super-exponential bound on every derivative $K^{(j)}(t)$ for $t \ge 0$:
$|K^{(j)}(t)| \le C_j \exp\bigl((9/2 + 2j)t - \pi e^{2t}\bigr)$. -/
theorem exists_abs_iteratedDeriv_temperedSineKernel_le (j : ℕ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      |iteratedDeriv j temperedSineKernel t| ≤
        C * Real.exp ((9 / 2 + 2 * (j : ℝ)) * t - Real.pi * Real.exp (2 * t)) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_abs_iteratedDeriv_modeExpSeries_le j (9 / 2) 2
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_abs_iteratedDeriv_modeExpSeries_le j (5 / 2) 1
  refine ⟨8 * C₁ + 12 * C₂, by positivity, fun t ht ↦ ?_⟩
  have hcd₁ : ContDiff ℝ j (fun s : ℝ ↦ 8 * modeExpSeries (9 / 2) 2 s) :=
    contDiff_const.mul (contDiff_nat_modeExpSeries j (9 / 2) 2)
  have hcd₂ : ContDiff ℝ j (fun s : ℝ ↦ (-12 : ℝ) * modeExpSeries (5 / 2) 1 s) :=
    contDiff_const.mul (contDiff_nat_modeExpSeries j (5 / 2) 1)
  rw [funext temperedSineKernel_eq_modeExpSeries,
    iteratedDeriv_fun_add hcd₁.contDiffAt hcd₂.contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have he : Real.exp ((5 / 2 + 2 * (j : ℝ)) * t - Real.pi * Real.exp (2 * t)) ≤
      Real.exp ((9 / 2 + 2 * (j : ℝ)) * t - Real.pi * Real.exp (2 * t)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have habs : |8 * iteratedDeriv j (modeExpSeries (9 / 2) 2) t +
      -12 * iteratedDeriv j (modeExpSeries (5 / 2) 1) t| ≤
      8 * |iteratedDeriv j (modeExpSeries (9 / 2) 2) t| +
        12 * |iteratedDeriv j (modeExpSeries (5 / 2) 1) t| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]; norm_num
  have b1 := hb₁ t ht
  have b2 := (hb₂ t ht).trans (mul_le_mul_of_nonneg_left he hC₂.le)
  linarith

private lemma exp_mul_sub_pi_exp_two_le (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (a * t - Real.pi * Real.exp (2 * t)) ≤
      Real.exp ((a + 1) ^ 2 / (4 * Real.pi)) * Real.exp (-t) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq_exp : t ^ 2 ≤ Real.exp (2 * t) := by
    calc
      t ^ 2 ≤ Real.exp t ^ 2 := pow_le_pow_left₀ ht (by linarith [Real.add_one_le_exp t]) 2
      _ = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; norm_num
  have hquad : (a + 1) * t - Real.pi * t ^ 2 ≤ (a + 1) ^ 2 / (4 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * Real.pi * t - (a + 1))]
  nlinarith [Real.pi_pos]

/-- Integrability of the doubly exponential majorant $t \mapsto \exp(a t - \pi e^{2t})$ on
$(0, \infty)$ for every $a \in \mathbb{R}$. -/
theorem integrableOn_exp_mul_sub_pi_exp_two (a : ℝ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Real.exp (a * t - Real.pi * Real.exp (2 * t))) (Set.Ioi 0) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (a * t - Real.pi * Real.exp (2 * t))) := by
    fun_prop
  refine ((integrableOn_exp_neg_Ioi 0).const_mul
    (Real.exp ((a + 1) ^ 2 / (4 * Real.pi)))).mono' hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_mul_sub_pi_exp_two_le a (le_of_lt ht)

/-- Integrability of every derivative $K^{(j)}$ on $(0, \infty)$. -/
theorem integrableOn_iteratedDeriv_temperedSineKernel (j : ℕ) :
    MeasureTheory.IntegrableOn (iteratedDeriv j temperedSineKernel) (Set.Ioi 0) := by
  obtain ⟨C, _, hb⟩ := exists_abs_iteratedDeriv_temperedSineKernel_le j
  refine ((integrableOn_exp_mul_sub_pi_exp_two (9 / 2 + 2 * (j : ℝ))).const_mul C).mono'
    (contDiff_temperedSineKernel.continuous_iteratedDeriv j le_top).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t ht
  simpa only [Real.norm_eq_abs] using hb t (le_of_lt ht)

/-- Integrability of every derivative $K^{(j)}$ on $[0, \infty)$. -/
theorem integrableOn_iteratedDeriv_temperedSineKernel_Ici (j : ℕ) :
    MeasureTheory.IntegrableOn (iteratedDeriv j temperedSineKernel) (Set.Ici 0) :=
  Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_iteratedDeriv_temperedSineKernel j)

/-- Every derivative $K^{(j)}(t)$ tends to $0$ as $t \to +\infty$. -/
theorem tendsto_iteratedDeriv_temperedSineKernel_atTop (j : ℕ) :
    Filter.Tendsto (iteratedDeriv j temperedSineKernel) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_iteratedDeriv_temperedSineKernel_le j
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ ↦
      C * (Real.exp (((9 / 2 + 2 * (j : ℝ)) + 1) ^ 2 / (4 * Real.pi)) * Real.exp (-t)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul _).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]
  exact (hb t ht).trans (mul_le_mul_of_nonneg_left (exp_mul_sub_pi_exp_two_le _ ht) hC.le)

/-- Integrability of $t \mapsto t^k K(t) e^{r t}$ on $(0, \infty)$ for all $k \in \mathbb{N}$ and
$r \in \mathbb{R}$. -/
theorem integrableOn_pow_mul_temperedSineKernel_mul_exp (k : ℕ) (r : ℝ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ k * temperedSineKernel t * Real.exp (r * t)) (Set.Ioi 0) := by
  obtain ⟨C, _, hb⟩ := exists_abs_iteratedDeriv_temperedSineKernel_le 0
  have hcont : Continuous (fun t : ℝ ↦ t ^ k * temperedSineKernel t * Real.exp (r * t)) :=
    ((continuous_pow k).mul contDiff_temperedSineKernel.continuous).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine ((integrableOn_exp_mul_sub_pi_exp_two ((k : ℝ) + 9 / 2 + r)).const_mul C).mono'
    hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t ht
  have ht0 := le_of_lt ht
  have hpow : t ^ k ≤ Real.exp ((k : ℝ) * t) :=
    (pow_le_pow_left₀ ht0 (by linarith [Real.add_one_le_exp t]) k).trans_eq
      (Real.exp_nat_mul t k).symm
  have hK : |temperedSineKernel t| ≤ C * Real.exp (9 / 2 * t - Real.pi * Real.exp (2 * t)) := by
    simpa only [iteratedDeriv_zero, Nat.cast_zero, mul_zero, add_zero] using hb t ht0
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0 k),
    abs_of_pos (Real.exp_pos _)]
  calc
    t ^ k * |temperedSineKernel t| * Real.exp (r * t)
      ≤ Real.exp ((k : ℝ) * t) *
          (C * Real.exp (9 / 2 * t - Real.pi * Real.exp (2 * t))) * Real.exp (r * t) := by gcongr
    _ = C * Real.exp (((k : ℝ) + 9 / 2 + r) * t - Real.pi * Real.exp (2 * t)) := by
        rw [show Real.exp ((k : ℝ) * t) * (C * Real.exp (9 / 2 * t - Real.pi * Real.exp (2 * t))) *
            Real.exp (r * t) = C * (Real.exp ((k : ℝ) * t) *
            Real.exp (9 / 2 * t - Real.pi * Real.exp (2 * t)) * Real.exp (r * t)) by ring,
          ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

/-- Integrability of $t \mapsto K^{(j)}(t) \sin(y t)$ on $(0, \infty)$ for all $j \in \mathbb{N}$
and $y \in \mathbb{R}$. -/
theorem integrableOn_iteratedDeriv_temperedSineKernel_mul_sin (j : ℕ) (y : ℝ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ iteratedDeriv j temperedSineKernel t * Real.sin (y * t)) (Set.Ioi 0) := by
  have hcont : Continuous (fun t : ℝ ↦ iteratedDeriv j temperedSineKernel t * Real.sin (y * t)) :=
    (contDiff_temperedSineKernel.continuous_iteratedDeriv j le_top).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  refine (integrableOn_iteratedDeriv_temperedSineKernel j).norm.mono' hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

end Real

namespace Complex

/-! ### Change-of-Variables Helpers $x = e^{2t}$ and Hyperbolic Bounds -/

private lemma image_exp_two_mul_Ioi_zero :
    (fun t : ℝ ↦ Real.exp (2 * t)) '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
  ext x
  simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨t, ht, hx⟩ ↦ hx ▸ Real.one_lt_exp_iff.mpr (by linarith), fun hx ↦ ?_⟩
  refine ⟨Real.log x / 2, by linarith [Real.log_pos hx], ?_⟩
  rw [show 2 * (Real.log x / 2) = Real.log x by ring, Real.exp_log (zero_lt_one.trans hx)]

private lemma hasDerivWithinAt_exp_two_mul {t : ℝ} :
    HasDerivWithinAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) (Ioi 0) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (2 : ℝ)
  exact hlin.exp.hasDerivWithinAt

private lemma integrableOn_Ioi_one_iff_comp_exp_two (g : ℝ → ℂ) :
    IntegrableOn g (Ioi 1) ↔
      IntegrableOn (fun t : ℝ ↦ ((2 * Real.exp (2 * t) : ℝ) : ℂ) * g (Real.exp (2 * t)))
        (Ioi 0) := by
  rw [← image_exp_two_mul_Ioi_zero,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun _ _ ↦ hasDerivWithinAt_exp_two_mul)
      (fun _ _ _ _ h ↦ by linarith [Real.exp_injective h])]
  refine integrableOn_congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [abs_of_pos (by positivity), Complex.real_smul, mul_comm (Real.exp (2 * t)) 2]

private lemma integral_Ioi_one_eq_comp_exp_two (g : ℝ → ℂ) :
    ∫ x in Ioi (1 : ℝ), g x =
      ∫ t in Ioi (0 : ℝ), ((2 * Real.exp (2 * t) : ℝ) : ℂ) * g (Real.exp (2 * t)) := by
  rw [← image_exp_two_mul_Ioi_zero,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun _ _ ↦ hasDerivWithinAt_exp_two_mul)
      (fun _ _ _ _ h ↦ by linarith [Real.exp_injective h])]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [abs_of_pos (by positivity), Complex.real_smul, mul_comm (Real.exp (2 * t)) 2]

private lemma norm_exp_mul_ofReal_le (w : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (w * (t : ℂ))‖ ≤ Real.exp (‖w‖ * t) := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr
    ((Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_of_nonneg ht]))

private lemma integrableOn_temperedSineKernel_mul_of_le {Φ : ℂ → ℂ} (hΦ : Continuous Φ)
    (hb : ∀ w : ℂ, ∀ {t : ℝ}, 0 ≤ t → ‖Φ (w * (t : ℂ))‖ ≤ Real.exp (‖w‖ * t)) (w : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (Real.temperedSineKernel t : ℂ) * Φ (w * (t : ℂ))) (Ioi 0) := by
  have hcont : Continuous (fun t : ℝ ↦ (Real.temperedSineKernel t : ℂ) * Φ (w * (t : ℂ))) :=
    (Complex.continuous_ofReal.comp Real.contDiff_temperedSineKernel.continuous).mul
      (hΦ.comp (continuous_const.mul Complex.continuous_ofReal))
  refine (Real.integrableOn_pow_mul_temperedSineKernel_mul_exp 0 ‖w‖).mono'
    hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t ht
  have ht0 := le_of_lt ht
  have hK := (Real.temperedSineKernel_pos ht0).le
  rw [norm_mul, Complex.norm_of_nonneg hK, pow_zero, one_mul]
  exact mul_le_mul_of_nonneg_left (hb w ht0) hK

private lemma integrableOn_temperedXiProfile_mul_of_kernel {Φ : ℂ → ℂ}
    (hker : ∀ w : ℂ,
      IntegrableOn (fun t : ℝ ↦ (Real.temperedSineKernel t : ℂ) * Φ (w * (t : ℂ))) (Ioi 0))
    (s : ℂ) :
    IntegrableOn
      (fun x : ℝ ↦
        (Real.temperedXiProfile x : ℂ) * Φ ((1 / 2 : ℂ) * (s - 1 / 2) * (Real.log x : ℂ)))
      (Ioi 1) := by
  have h4 : IntegrableOn
      (fun x : ℝ ↦
        (4 : ℂ) * ((Real.temperedXiProfile x : ℂ) *
          Φ ((1 / 2 : ℂ) * (s - 1 / 2) * (Real.log x : ℂ))))
      (Ioi 1) := by
    rw [integrableOn_Ioi_one_iff_comp_exp_two]
    refine (hker (s - 1 / 2)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Real.temperedSineKernel_def, Real.log_exp]
    rw [show (1 / 2 : ℂ) * (s - 1 / 2) * ((2 * t : ℝ) : ℂ) = (s - 1 / 2) * (t : ℂ) by
      push_cast; ring]
    push_cast; ring
  have hdiv : IntegrableOn
      (fun x : ℝ ↦
        ((4 : ℂ) * ((Real.temperedXiProfile x : ℂ) *
          Φ ((1 / 2 : ℂ) * (s - 1 / 2) * (Real.log x : ℂ)))) / 4)
      (Ioi 1) := h4.div_const (4 : ℂ)
  exact hdiv.congr_fun (fun _ _ ↦ by dsimp only; ring) measurableSet_Ioi

/-! ### Classical Riemann $\xi$ Integral Representation -/

/-- Integrability of $x \mapsto M(x) \cosh\bigl(\frac{1}{2}(s - \frac{1}{2})\log x\bigr)$ on
$(1, \infty)$ for all $s \in \mathbb{C}$. -/
theorem integrableOn_temperedXiProfile_mul_cosh (s : ℂ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦
        (Real.temperedXiProfile x : ℂ) *
          Complex.cosh ((1 / 2 : ℂ) * (s - 1 / 2) * (Real.log x : ℂ)))
      (Set.Ioi 1) := by
  refine integrableOn_temperedXiProfile_mul_of_kernel
    (integrableOn_temperedSineKernel_mul_of_le Complex.continuous_cosh fun w {t} ht ↦ ?_) s
  rw [Complex.cosh, norm_div, Complex.norm_ofNat]
  have h1 := norm_exp_mul_ofReal_le w ht
  have h2 : ‖Complex.exp (-(w * (t : ℂ)))‖ ≤ Real.exp (‖w‖ * t) := by
    simpa only [neg_mul, norm_neg] using norm_exp_mul_ofReal_le (-w) ht
  linarith [norm_add_le (Complex.exp (w * (t : ℂ))) (Complex.exp (-(w * (t : ℂ))))]

private lemma hasDerivAt_ofReal_cpow_pos {x : ℝ} (hx : 0 < x) (r : ℂ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ r) (r * (x : ℂ) ^ (r - 1)) x := by
  have h := (hasDerivAt_id (x : ℂ)).cpow_const (c := r) (Complex.ofReal_mem_slitPlane.mpr hx)
  rw [mul_one] at h
  exact h.comp_ofReal

private lemma tendsto_rpow_mul_exp_neg_pi_atTop (a : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ a * Real.exp (-Real.pi * x)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_ge a
  have hlim : Tendsto (fun x : ℝ ↦ x ^ N * Real.exp (-Real.pi * x)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
    have hcomp : Tendsto (fun x : ℝ ↦ Real.pi * x) atTop atTop :=
      Tendsto.const_mul_atTop Real.pi_pos tendsto_id
    have h2 : Tendsto (fun x : ℝ ↦ ((Real.pi * x) ^ N * Real.exp (-(Real.pi * x))) / Real.pi ^ N)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_div] using (h1.comp hcomp).div_const (Real.pi ^ N)
    refine h2.congr' ?_
    filter_upwards with x
    have hpi : Real.pi ^ N ≠ 0 := pow_ne_zero N Real.pi_ne_zero
    field_simp [hpi]
    ring
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    positivity
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_natCast x N ▸ Real.rpow_le_rpow_of_exponent_le hx hN) (Real.exp_pos _).le

private def zetaAntideriv (s : ℂ) (x : ℝ) : ℂ :=
  2 * ((x : ℂ) ^ (s / 2 - 1 / 2) + (x : ℂ) ^ (-s / 2)) *
      ((x ^ (3 / 2 : ℝ) * deriv Real.riemannPsi x : ℝ) : ℂ) -
    ((s - 1) * (x : ℂ) ^ (s / 2) - s * (x : ℂ) ^ ((1 - s) / 2)) * (Real.riemannPsi x : ℂ)

private lemma hasDerivAt_zetaAntideriv (s : ℂ) {x : ℝ} (hx : x ∈ Ici (1 : ℝ)) :
    HasDerivAt (zetaAntideriv s)
      (4 * ((Real.temperedXiProfile x : ℂ) *
          Complex.cosh ((1 / 2 : ℂ) * (s - 1 / 2) * (Real.log x : ℂ))) -
        (s * (s - 1) / 2) *
          (((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)) * (Real.riemannPsi x : ℂ)))
      x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  let dPsi : ℝ → ℝ := deriv Real.riemannPsi
  have hA := ((hasDerivAt_ofReal_cpow_pos hx0 (s / 2 - 1 / 2)).fun_add
    (hasDerivAt_ofReal_cpow_pos hx0 (-s / 2))).const_mul 2
  have hB_real : HasDerivAt (fun y : ℝ ↦ y ^ (3 / 2 : ℝ) * dPsi y)
      (x ^ (1 / 4 : ℝ) * Real.temperedXiProfile x) x := by
    have hp := Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hx0.ne')
    have hd : HasDerivAt dPsi (deriv dPsi x) x :=
      (Real.hasDerivAt_deriv_riemannPsi hx0).differentiableAt.hasDerivAt
    refine (hp.fun_mul hd).congr_deriv ?_
    rw [Real.temperedXiProfile_eq_add hx0, mul_add]
    have h1 : x ^ (1 / 4 : ℝ) * (x ^ (5 / 4 : ℝ) * deriv dPsi x) =
        x ^ (3 / 2 : ℝ) * deriv dPsi x := by
      rw [← mul_assoc, ← Real.rpow_add hx0]; norm_num
    have h2 : x ^ (1 / 4 : ℝ) * ((3 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * dPsi x) =
        (3 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) - 1) * dPsi x := by
      rw [show x ^ (1 / 4 : ℝ) * ((3 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * dPsi x) =
        (3 / 2 : ℝ) * (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) * dPsi x by ring, ← Real.rpow_add hx0]
      norm_num
    dsimp only [dPsi] at h1 h2 ⊢
    rw [h1, h2, add_comm]
  have hC := ((hasDerivAt_ofReal_cpow_pos hx0 (s / 2)).const_mul (s - 1)).fun_sub
    ((hasDerivAt_ofReal_cpow_pos hx0 ((1 - s) / 2)).const_mul s)
  have hPsi : HasDerivAt (fun y : ℝ ↦ (Real.riemannPsi y : ℂ)) ((dPsi x : ℝ) : ℂ) x :=
    (Real.hasDerivAt_riemannPsi hx0).differentiableAt.hasDerivAt.ofReal_comp
  refine ((hA.fun_mul hB_real.ofReal_comp).fun_sub (hC.fun_mul hPsi)).congr_deriv ?_
  have hc32 : ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ ((3 / 2 : ℂ)) := by
    rw [Complex.ofReal_cpow hx0.le]; push_cast; rfl
  have hc14 : ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ ((1 / 4 : ℂ)) := by
    rw [Complex.ofReal_cpow hx0.le]; push_cast; rfl
  have hp1 : (x : ℂ) ^ (s / 2 - 1 / 2 - 1) * (x : ℂ) ^ ((3 / 2 : ℂ)) = (x : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ hx_ne]; congr 1; ring
  have hp2 : (x : ℂ) ^ (-s / 2 - 1) * (x : ℂ) ^ ((3 / 2 : ℂ)) = (x : ℂ) ^ ((1 - s) / 2) := by
    rw [← Complex.cpow_add _ _ hx_ne]; congr 1; ring
  have hp3 : (x : ℂ) ^ (s / 2 - 1 / 2) * (x : ℂ) ^ ((1 / 4 : ℂ)) =
      Complex.exp ((1 / 2 : ℂ) * (s - 1 / 2) * (Real.log x : ℂ)) := by
    rw [← Complex.cpow_add _ _ hx_ne, Complex.cpow_def_of_ne_zero hx_ne,
      ← Complex.ofReal_log hx0.le]
    congr 1; ring
  have hp4 : (x : ℂ) ^ (-s / 2) * (x : ℂ) ^ ((1 / 4 : ℂ)) =
      Complex.exp (-((1 / 2 : ℂ) * (s - 1 / 2) * (Real.log x : ℂ))) := by
    rw [← Complex.cpow_add _ _ hx_ne, Complex.cpow_def_of_ne_zero hx_ne,
      ← Complex.ofReal_log hx0.le]
    congr 1; ring
  rw [Complex.cosh, Complex.ofReal_mul, Complex.ofReal_mul, hc32, hc14]
  linear_combination
    ((s - 1) * (dPsi x : ℂ)) * hp1 - (s * (dPsi x : ℂ)) * hp2 +
      (2 * (Real.temperedXiProfile x : ℂ)) * hp3 + (2 * (Real.temperedXiProfile x : ℂ)) * hp4

private lemma tendsto_zetaAntideriv_atTop (s : ℂ) : Tendsto (zetaAntideriv s) atTop (𝓝 0) := by
  obtain ⟨C₀, _, hb₀⟩ := Real.exists_riemannPsi_le_mul_exp zero_lt_one
  obtain ⟨C₁, _, hb₁⟩ := Real.exists_abs_deriv_riemannPsi_le_mul_exp zero_lt_one
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let g : ℝ → ℝ := fun x ↦
    2 * C₁ * (x ^ ((s / 2 - 1 / 2).re + 3 / 2) * Real.exp (-Real.pi * x)) +
      2 * C₁ * (x ^ ((-s / 2).re + 3 / 2) * Real.exp (-Real.pi * x)) +
      ‖s - 1‖ * C₀ * (x ^ (s / 2).re * Real.exp (-Real.pi * x)) +
      ‖s‖ * C₀ * (x ^ ((1 - s) / 2).re * Real.exp (-Real.pi * x))
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((((tendsto_rpow_mul_exp_neg_pi_atTop _).const_mul (2 * C₁)).add
        ((tendsto_rpow_mul_exp_neg_pi_atTop _).const_mul (2 * C₁))).add
        ((tendsto_rpow_mul_exp_neg_pi_atTop _).const_mul (‖s - 1‖ * C₀))).add
        ((tendsto_rpow_mul_exp_neg_pi_atTop _).const_mul (‖s‖ * C₀))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hg
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  let dPsi : ℝ → ℝ := deriv Real.riemannPsi
  have hnormA : ‖(2 : ℂ) * ((x : ℂ) ^ (s / 2 - 1 / 2) + (x : ℂ) ^ (-s / 2))‖ ≤
      2 * (x ^ (s / 2 - 1 / 2).re + x ^ (-s / 2).re) := by
    rw [norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_cpow_eq_rpow_re_of_pos hx0]))
      (by positivity)
  have hnormB : ‖((x ^ (3 / 2 : ℝ) * dPsi x : ℝ) : ℂ)‖ ≤
      x ^ (3 / 2 : ℝ) * (C₁ * Real.exp (-Real.pi * x)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    exact mul_le_mul_of_nonneg_left (hb₁ x hx) (Real.rpow_pos_of_pos hx0 _).le
  have hnormC : ‖(s - 1) * (x : ℂ) ^ (s / 2) - s * (x : ℂ) ^ ((1 - s) / 2)‖ ≤
      ‖s - 1‖ * x ^ (s / 2).re + ‖s‖ * x ^ ((1 - s) / 2).re :=
    (norm_sub_le _ _).trans (by
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0])
  have hnormPsi : ‖(Real.riemannPsi x : ℂ)‖ ≤ C₀ * Real.exp (-Real.pi * x) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.riemannPsi_pos hx0)]
    exact hb₀ x hx
  calc
    ‖zetaAntideriv s x‖
      ≤ (2 * (x ^ (s / 2 - 1 / 2).re + x ^ (-s / 2).re)) *
            (x ^ (3 / 2 : ℝ) * (C₁ * Real.exp (-Real.pi * x))) +
          (‖s - 1‖ * x ^ (s / 2).re + ‖s‖ * x ^ ((1 - s) / 2).re) *
            (C₀ * Real.exp (-Real.pi * x)) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul,
          norm_mul (a := (s - 1) * (x : ℂ) ^ (s / 2) - s * (x : ℂ) ^ ((1 - s) / 2))]
        exact add_le_add (mul_le_mul hnormA hnormB (norm_nonneg _) (by positivity))
          (mul_le_mul hnormC hnormPsi (norm_nonneg _) (by positivity))
    _ = g x := by
        dsimp only [g]
        linear_combination
          (2 * C₁ * Real.exp (-Real.pi * x)) * (Real.rpow_add hx0 (s / 2 - 1 / 2).re (3 / 2)).symm +
            (2 * C₁ * Real.exp (-Real.pi * x)) * (Real.rpow_add hx0 (-s / 2).re (3 / 2)).symm

/-- Classical folded hyperbolic-cosine integral representation of Riemann's $\xi$ function:
$\frac{1}{2}\,\mathrm{zetaEntireCompletion}(s)
= 4 \int_1^\infty M(x) \cosh\bigl(\frac{1}{2}(s - \frac{1}{2})\log x\bigr)\,dx$
for all $s \in \mathbb{C}$. -/
theorem half_mul_zetaEntireCompletion_eq_integral_cosh (s : ℂ) :
    (1 / 2 : ℂ) * TauCeti.LFunctions.zetaEntireCompletion s =
      4 * ∫ x in Set.Ioi (1 : ℝ),
        (Real.temperedXiProfile x : ℂ) *
          Complex.cosh ((1 / 2 : ℂ) * (s - 1 / 2) * (Real.log x : ℂ)) := by
  have hint₁ := (integrableOn_temperedXiProfile_mul_cosh s).const_mul 4
  have hint₂ := (Real.integrableOn_add_cpow_mul_riemannPsi_Ioi_one s).const_mul (s * (s - 1) / 2)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx ↦ hasDerivAt_zetaAntideriv s hx) (hint₁.sub hint₂) (tendsto_zetaAntideriv_atTop s)
  have hF1 : zetaAntideriv s 1 = -(1 / 2 : ℂ) := by
    let dPsi : ℝ → ℝ := deriv Real.riemannPsi
    have hpsi1 := Real.deriv_riemannPsi_inv zero_lt_one
    simp only [div_one, one_pow, Real.sqrt_one, one_mul] at hpsi1
    have hrel : 4 * dPsi 1 + Real.riemannPsi 1 = -(1 / 2 : ℝ) := by dsimp only [dPsi]; linarith
    simp only [zetaAntideriv, Complex.ofReal_one, Complex.one_cpow, Real.one_rpow, one_mul, mul_one]
    have hcast : (2 : ℂ) * (1 + 1) * (dPsi 1 : ℂ) - (s - 1 - s) * (Real.riemannPsi 1 : ℂ) =
        ((4 * dPsi 1 + Real.riemannPsi 1 : ℝ) : ℂ) := by push_cast; ring
    dsimp only [dPsi] at hcast
    rw [hcast, hrel]; push_cast; ring
  rw [integral_sub hint₁ hint₂, integral_const_mul, integral_const_mul,
    ← Real.completedRiemannZeta₀_eq_integral_Ioi_one, hF1, sub_neg_eq_add, zero_add] at hftc
  rw [TauCeti.LFunctions.zetaEntireCompletion_def]
  linear_combination -hftc

/-! ### Yang's Tempered $\widehat\xi(s)$, Sine Transform $S(z)$, and Symmetries -/

/-- Yang's tempered xi function
$\widehat\xi(s) = 4 \int_1^\infty M(x) \sinh\bigl(\frac{1}{2}(s - \frac{1}{2})\log x\bigr)\,dx$. -/
def temperedXi (s : ℂ) : ℂ :=
  4 * ∫ x in Set.Ioi (1 : ℝ),
    (Real.temperedXiProfile x : ℂ) *
      Complex.sinh ((1 / 2 : ℂ) * (s - 1 / 2) * (Real.log x : ℂ))

/-- Definitional unfolding of `Complex.temperedXi`. -/
lemma temperedXi_def (s : ℂ) :
    temperedXi s =
      4 * ∫ x in Set.Ioi (1 : ℝ),
        (Real.temperedXiProfile x : ℂ) *
          Complex.sinh ((1 / 2 : ℂ) * (s - 1 / 2) * (Real.log x : ℂ)) :=
  rfl

/-- Integrability of $t \mapsto K(t) \sinh(w t)$ on $(0, \infty)$ for all $w \in \mathbb{C}$. -/
theorem integrableOn_temperedSineKernel_mul_sinh (w : ℂ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (Real.temperedSineKernel t : ℂ) * Complex.sinh (w * (t : ℂ))) (Set.Ioi 0) := by
  refine integrableOn_temperedSineKernel_mul_of_le Complex.continuous_sinh (fun u {t} ht ↦ ?_) w
  rw [Complex.sinh, norm_div, Complex.norm_ofNat]
  have h1 := norm_exp_mul_ofReal_le u ht
  have h2 : ‖Complex.exp (-(u * (t : ℂ)))‖ ≤ Real.exp (‖u‖ * t) := by
    simpa only [neg_mul, norm_neg] using norm_exp_mul_ofReal_le (-u) ht
  linarith [norm_sub_le (Complex.exp (u * (t : ℂ))) (Complex.exp (-(u * (t : ℂ))))]

/-- Integrability of $x \mapsto M(x) \sinh\bigl(\frac{1}{2}(s - \frac{1}{2})\log x\bigr)$ on
$(1, \infty)$ for all $s \in \mathbb{C}$. -/
theorem integrableOn_temperedXiProfile_mul_sinh (s : ℂ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦
        (Real.temperedXiProfile x : ℂ) *
          Complex.sinh ((1 / 2 : ℂ) * (s - 1 / 2) * (Real.log x : ℂ)))
      (Set.Ioi 1) :=
  integrableOn_temperedXiProfile_mul_of_kernel integrableOn_temperedSineKernel_mul_sinh s

/-- Central vanishing $\widehat\xi(2^{-1}) = 0$ in `simp`-normal form. -/
@[simp, grind =]
theorem temperedXi_inv_two : temperedXi 2⁻¹ = 0 := by
  simp [temperedXi_def]

/-- Central vanishing $\widehat\xi(1/2) = 0$. -/
theorem temperedXi_half : temperedXi (1 / 2) = 0 := by
  simp

/-- Hyperbolic-sine representation $\widehat\xi(1/2 + w) = \int_0^\infty K(t) \sinh(w t)\,dt$ for
all $w \in \mathbb{C}$. -/
theorem temperedXi_half_add (w : ℂ) :
    temperedXi (1 / 2 + w) =
      ∫ t in Set.Ioi (0 : ℝ), (Real.temperedSineKernel t : ℂ) * Complex.sinh (w * (t : ℂ)) := by
  rw [temperedXi_def, ← integral_const_mul, integral_Ioi_one_eq_comp_exp_two]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Real.temperedSineKernel_def, Real.log_exp, add_sub_cancel_left]
  rw [show (1 / 2 : ℂ) * w * ((2 * t : ℝ) : ℂ) = w * (t : ℂ) by push_cast; ring]
  push_cast; ring

/-- The Fourier sine transform $S(z) = \int_0^\infty K(t) \sin(z t)\,dt$. -/
def temperedSineTransform (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (Real.temperedSineKernel t : ℂ) * Complex.sin (z * (t : ℂ))

/-- Definitional unfolding of `Complex.temperedSineTransform`. -/
lemma temperedSineTransform_def (z : ℂ) :
    temperedSineTransform z =
      ∫ t in Set.Ioi (0 : ℝ), (Real.temperedSineKernel t : ℂ) * Complex.sin (z * (t : ℂ)) :=
  rfl

/-- Integrability of $t \mapsto K(t) \sin(z t)$ on $(0, \infty)$ for all $z \in \mathbb{C}$. -/
theorem integrableOn_temperedSineKernel_mul_sin (z : ℂ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (Real.temperedSineKernel t : ℂ) * Complex.sin (z * (t : ℂ))) (Set.Ioi 0) := by
  have h : IntegrableOn
      (fun t : ℝ ↦
        (-Complex.I) * ((Real.temperedSineKernel t : ℂ) * Complex.sinh (Complex.I * z * (t : ℂ))))
      (Ioi 0) :=
    (integrableOn_temperedSineKernel_mul_sinh (Complex.I * z)).const_mul (-Complex.I)
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  have hsin : Complex.sinh (Complex.I * z * (t : ℂ)) = Complex.sin (z * (t : ℂ)) * Complex.I := by
    rw [show Complex.I * z * (t : ℂ) = z * (t : ℂ) * Complex.I by ring, Complex.sinh_mul_I]
  dsimp only
  rw [hsin]
  linear_combination -((Real.temperedSineKernel t : ℂ) * Complex.sin (z * (t : ℂ))) * Complex.I_sq

/-- Central vanishing $S(0) = 0$. -/
@[simp, grind =]
theorem temperedSineTransform_zero : temperedSineTransform 0 = 0 := by
  simp [temperedSineTransform_def]

/-- Oddness $S(-z) = -S(z)$ for all $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem temperedSineTransform_neg (z : ℂ) :
    temperedSineTransform (-z) = -temperedSineTransform z := by
  simp [temperedSineTransform_def, integral_neg]

/-- Schwarz reflection symmetry $\overline{S(z)} = S(\overline{z})$ for all $z \in \mathbb{C}$. -/
theorem conj_temperedSineTransform (z : ℂ) :
    starRingEnd ℂ (temperedSineTransform z) = temperedSineTransform (starRingEnd ℂ z) := by
  rw [temperedSineTransform_def, temperedSineTransform_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.sin_conj, map_mul, Complex.conj_ofReal]

/-- Real-axis integral formula $S(y) = \int_0^\infty K(t) \sin(y t)\,dt$ for $y \in \mathbb{R}$. -/
theorem temperedSineTransform_ofReal_eq (y : ℝ) :
    temperedSineTransform (y : ℂ) =
      ((∫ t in Set.Ioi (0 : ℝ), Real.temperedSineKernel t * Real.sin (y * t) : ℝ) : ℂ) := by
  rw [temperedSineTransform_def]
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans integral_complex_ofReal
  rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_mul]

@[simp]
theorem temperedSineTransform_ofReal_im (y : ℝ) : (temperedSineTransform (y : ℂ)).im = 0 := by
  rw [temperedSineTransform_ofReal_eq, Complex.ofReal_im]

/-- Critical-line transport identity $\widehat\xi(1/2 + i z) = i S(z)$ for all $z \in \mathbb{C}$.
-/
theorem temperedXi_half_add_I_mul (z : ℂ) :
    temperedXi (1 / 2 + Complex.I * z) = Complex.I * temperedSineTransform z := by
  rw [temperedXi_half_add, temperedSineTransform_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [show Complex.I * z * (t : ℂ) = z * (t : ℂ) * Complex.I by ring, Complex.sinh_mul_I]
  ring

/-- Global transport identity $\widehat\xi(s) = i S(-i (s - 1/2))$ for all $s \in \mathbb{C}$. -/
theorem temperedXi_eq_I_mul_temperedSineTransform (s : ℂ) :
    temperedXi s = Complex.I * temperedSineTransform (-Complex.I * (s - 1 / 2)) := by
  have hs : s = 1 / 2 + Complex.I * (-Complex.I * (s - 1 / 2)) := by
    linear_combination (s - 1 / 2) * Complex.I_sq
  conv_lhs => rw [hs]
  exact temperedXi_half_add_I_mul _

/-- Odd functional equation $\widehat\xi(1 - s) = -\widehat\xi(s)$ across $s = 1 / 2$. -/
@[simp]
theorem temperedXi_one_sub (s : ℂ) : temperedXi (1 - s) = -temperedXi s := by
  rw [temperedXi_eq_I_mul_temperedSineTransform (1 - s),
    temperedXi_eq_I_mul_temperedSineTransform s,
    show -Complex.I * (1 - s - 1 / 2) = -(-Complex.I * (s - 1 / 2)) by ring,
    temperedSineTransform_neg, mul_neg]

/-- Odd functional symmetry $\widehat\xi(s) = -\widehat\xi(1 - s)$ for all $s \in \mathbb{C}$. -/
theorem temperedXi_eq_neg_one_sub (s : ℂ) : temperedXi s = -temperedXi (1 - s) := by
  rw [temperedXi_one_sub, neg_neg]

/-- Schwarz reflection symmetry $\overline{\widehat\xi(s)} = \widehat\xi(\overline{s})$ for all
$s \in \mathbb{C}$. -/
theorem conj_temperedXi (s : ℂ) :
    starRingEnd ℂ (temperedXi s) = temperedXi (starRingEnd ℂ s) := by
  rw [temperedXi_eq_I_mul_temperedSineTransform s,
    temperedXi_eq_I_mul_temperedSineTransform (starRingEnd ℂ s), map_mul, Complex.conj_I,
    conj_temperedSineTransform]
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by simpa using Complex.conj_ofReal (1 / 2 : ℝ)
  rw [show starRingEnd ℂ (-Complex.I * (s - 1 / 2)) =
      -(-Complex.I * (starRingEnd ℂ s - 1 / 2)) by
    rw [map_mul, map_neg, map_sub, Complex.conj_I, hhalf]; ring, temperedSineTransform_neg]
  ring

/-! ### Endpoint Asymptotic on the Real Axis -/

/-- Two-fold integration-by-parts identity on the real axis for $y \ne 0$:
$S(y) = \frac{K(0)}{y} - \frac{1}{y^2} \int_0^\infty K''(t) \sin(y t)\,dt$. -/
theorem temperedSineTransform_ofReal_eq_div_sub {y : ℝ} (hy : y ≠ 0) :
    temperedSineTransform (y : ℂ) =
      ((Real.temperedSineKernel 0 / y -
          (1 / y ^ 2) *
            ∫ t in Set.Ioi (0 : ℝ),
              iteratedDeriv 2 Real.temperedSineKernel t * Real.sin (y * t) : ℝ) : ℂ) := by
  rw [temperedSineTransform_ofReal_eq]
  congr 1
  let K := Real.temperedSineKernel
  let F : ℝ → ℝ := fun t ↦
    -(K t * Real.cos (y * t)) / y + (deriv K t * Real.sin (y * t)) / y ^ 2
  let g₁ : ℝ → ℝ := fun t ↦ K t * Real.sin (y * t)
  let g₂ : ℝ → ℝ := fun t ↦ (1 / y ^ 2) * (iteratedDeriv 2 K t * Real.sin (y * t))
  have hK_diff := Real.contDiff_temperedSineKernel
  have hdK_diff : ContDiff ℝ ⊤ (deriv K) :=
    contDiffOn_univ.mp ((contDiffOn_univ.mpr hK_diff).deriv_of_isOpen isOpen_univ le_top)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (g₁ t + g₂ t) t := by
    intro t _
    have hK' : HasDerivAt K (deriv K t) t := (hK_diff.differentiable (by simp) t).hasDerivAt
    have hK'' : HasDerivAt (deriv K) (iteratedDeriv 2 K t) t := by
      refine (hdK_diff.differentiable (by simp) t).hasDerivAt.congr_deriv ?_
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hlin : HasDerivAt (fun s : ℝ ↦ y * s) y t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul y
    refine ((((hK'.mul hlin.cos).neg).div_const y).add
      ((hK''.mul hlin.sin).div_const (y ^ 2))).congr_deriv ?_
    dsimp only [g₁, g₂]; field_simp [hy]; ring
  have hint₁ : IntegrableOn g₁ (Ioi 0) := by
    simpa only [g₁, K, iteratedDeriv_zero] using
      Real.integrableOn_iteratedDeriv_temperedSineKernel_mul_sin 0 y
  have hint₂ : IntegrableOn g₂ (Ioi 0) :=
    (Real.integrableOn_iteratedDeriv_temperedSineKernel_mul_sin 2 y).const_mul (1 / y ^ 2)
  have htop : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have tk0 : Tendsto (fun t : ℝ ↦ |K t|) atTop (𝓝 0) := by
      simpa only [iteratedDeriv_zero, abs_zero] using
        (Real.tendsto_iteratedDeriv_temperedSineKernel_atTop 0).abs
    have tk1 : Tendsto (fun t : ℝ ↦ |deriv K t|) atTop (𝓝 0) := by
      simpa only [iteratedDeriv_one, abs_zero] using
        (Real.tendsto_iteratedDeriv_temperedSineKernel_atTop 1).abs
    have h0 : Tendsto (fun t : ℝ ↦ |K t| / |y| + |deriv K t| / y ^ 2) atTop (𝓝 0) := by
      simpa only [zero_div, add_zero] using (tk0.div_const |y|).add (tk1.div_const (y ^ 2))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards with t
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_neg, abs_mul, abs_div, abs_mul, abs_of_pos (sq_pos_of_ne_zero hy)]
    exact add_le_add (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (abs_nonneg y))
      (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (sq_nonneg y))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint₁.add hint₂) htop
  have hF0 : F 0 = -K 0 / y := by simp [F, mul_zero, Real.cos_zero, Real.sin_zero, neg_div]
  rw [integral_add hint₁ hint₂, integral_const_mul, hF0, zero_sub, neg_div, neg_neg] at hftc
  linarith

/-- Real-part version of the endpoint integration-by-parts identity for $y \ne 0$. -/
theorem temperedSineTransform_ofReal_re_eq_div_sub {y : ℝ} (hy : y ≠ 0) :
    (temperedSineTransform (y : ℂ)).re =
      Real.temperedSineKernel 0 / y -
        (1 / y ^ 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            iteratedDeriv 2 Real.temperedSineKernel t * Real.sin (y * t) := by
  rw [temperedSineTransform_ofReal_eq_div_sub hy, Complex.ofReal_re]

/-- Asymptotic expansion $S(y) - K(0)/y = O(|y|^{-2})$ as $|y| \to \infty$ along
`Filter.cocompact ℝ`. -/
theorem isBigO_temperedSineTransform_sub_div_cocompact :
    (fun y : ℝ ↦ temperedSineTransform (y : ℂ) - ((Real.temperedSineKernel 0 / y : ℝ) : ℂ)) =O[
        Filter.cocompact ℝ]
      (fun y : ℝ ↦ |y| ^ (-2 : ℝ)) := by
  let B : ℝ := ∫ t in Ioi (0 : ℝ), ‖iteratedDeriv 2 Real.temperedSineKernel t‖
  refine IsBigO.of_bound B ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with y hy
  have hy0 : y ≠ 0 := mem_compl_singleton_iff.mp hy
  have habs : 0 < |y| := abs_pos.mpr hy0
  rw [temperedSineTransform_ofReal_eq_div_sub hy0, ← Complex.ofReal_sub]
  have hsub :
      (Real.temperedSineKernel 0 / y -
          1 / y ^ 2 *
            (∫ t in Ioi (0 : ℝ),
              iteratedDeriv 2 Real.temperedSineKernel t * Real.sin (y * t))) -
          Real.temperedSineKernel 0 / y =
        -(1 / y ^ 2 *
          (∫ t in Ioi (0 : ℝ),
            iteratedDeriv 2 Real.temperedSineKernel t * Real.sin (y * t))) := by ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
    abs_of_pos (one_div_pos.mpr (sq_pos_of_ne_zero hy0))]
  have hint_le :
      |∫ t in Ioi (0 : ℝ), iteratedDeriv 2 Real.temperedSineKernel t * Real.sin (y * t)| ≤ B := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (Real.integrableOn_iteratedDeriv_temperedSineKernel_mul_sin 2 y).norm
      (Real.integrableOn_iteratedDeriv_temperedSineKernel 2).norm measurableSet_Ioi fun t _ ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hrpow : ‖|y| ^ (-2 : ℝ)‖ = 1 / y ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos habs _),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg habs.le, Real.rpow_natCast,
      sq_abs, one_div]
  rw [hrpow, mul_comm B]
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

private lemma tendsto_temperedSineTransform_ofReal_cocompact :
    Tendsto (fun y : ℝ ↦ temperedSineTransform (y : ℂ)) (Filter.cocompact ℝ) (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦
      temperedSineTransform (y : ℂ) - ((Real.temperedSineKernel 0 / y : ℝ) : ℂ))
      (Filter.cocompact ℝ) (𝓝 0) := by
    refine isBigO_temperedSineTransform_sub_div_cocompact.trans_tendsto ?_
    have hnorm : Tendsto (fun y : ℝ ↦ |y|) (Filter.cocompact ℝ) atTop :=
      tendsto_norm_cocompact_atTop.congr Real.norm_eq_abs
    simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hnorm
  have h2 : Tendsto (fun y : ℝ ↦ ((Real.temperedSineKernel 0 / y : ℝ) : ℂ))
      (Filter.cocompact ℝ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hinv : Tendsto (fun y : ℝ ↦ |Real.temperedSineKernel 0| * ‖y‖⁻¹)
        (Filter.cocompact ℝ) (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop).const_mul
          |Real.temperedSineKernel 0|
    refine hinv.congr fun y ↦ ?_
    symm
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, Real.norm_eq_abs, div_eq_mul_inv]
  simpa only [sub_add_cancel, add_zero] using h1.add h2

/-- Real-axis decay $\lim_{y \to +\infty} S(y) = 0$. -/
theorem tendsto_temperedSineTransform_ofReal_atTop :
    Filter.Tendsto (fun y : ℝ ↦ temperedSineTransform (y : ℂ)) Filter.atTop (nhds 0) :=
  tendsto_temperedSineTransform_ofReal_cocompact.mono_left atTop_le_cocompact

/-- Real-axis decay $\lim_{y \to -\infty} S(y) = 0$. -/
theorem tendsto_temperedSineTransform_ofReal_atBot :
    Filter.Tendsto (fun y : ℝ ↦ temperedSineTransform (y : ℂ)) Filter.atBot (nhds 0) :=
  tendsto_temperedSineTransform_ofReal_cocompact.mono_left atBot_le_cocompact

end Complex

end Papers.arxiv_2609_29898

end
