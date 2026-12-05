module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Ting Chiu, Siu Wun Cheung, Ulisses
   Braga-Neto, Chak Shing Lee, Rui Peng Li, "Free-RBF-KAN: Kolmogorov-Arnold Networks with
   Adaptive Radial Basis Functions for Efficient Function Learning", arXiv:2601.07760 (v3),
   https://arxiv.org/abs/2601.07760. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-!
# Gaussian and Matérn ($\nu = 5/2$) Radial Basis Kernels

This module defines the radial basis kernels studied in Section 4 of Chiu et al.
(`arXiv:2601.07760v3`, `arxiv.tex:181-196`, Eq. (3) `\label{eq:gaussian}`, and
`\label{cor:rbf-kan}`) and proves their positivity, radial symmetry (evenness), boundedness,
differentiability ($C^\infty$ for Gaussian, $C^3$ for Matérn $\nu = 5/2$), global Lipschitz /
uniform continuity, and non-polynomiality under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07760.gaussianKernel`: standard decaying Gaussian kernel
  $K(u) = \exp(-u^2)$.
* `Papers.arxiv_2601_07760.genGaussianKernel`: generalized Gaussian kernel family
  $K_a(u) = \exp(a u^2)$, covering both $a = -1$ and the printed sign $a = 1$ in Eq. (3).
* `Papers.arxiv_2601_07760.matern52Kernel`: Matérn radial basis kernel of smoothness order
  $\nu = 5/2$, $K(u) = (1 + \sqrt{5}|u| + \frac{5}{3}u^2)\exp(-\sqrt{5}|u|)$.
* `Papers.arxiv_2601_07760.contDiff_gaussianKernel`,
  `Papers.arxiv_2601_07760.contDiff_genGaussianKernel`,
  `Papers.arxiv_2601_07760.contDiff_matern52Kernel`: $C^n$ smoothness of the Gaussian kernels
  and $C^3$ smoothness of `matern52Kernel` (`arxiv.tex:195`).
* `Papers.arxiv_2601_07760.uniformContinuous_gaussianKernel`,
  `Papers.arxiv_2601_07760.uniformContinuous_matern52Kernel`: global uniform continuity of
  `gaussianKernel` and `matern52Kernel` on $\mathbb{R}$ (`arxiv.tex:181-182`).
* `Papers.arxiv_2601_07760.not_exists_polynomial_eq_genGaussianKernel`,
  `Papers.arxiv_2601_07760.not_exists_polynomial_eq_gaussianKernel`,
  `Papers.arxiv_2601_07760.not_exists_polynomial_eq_matern52Kernel`: non-polynomiality of all
  three radial basis kernels.

## Formalization notes

See `Papers/arxiv_2601_07760/README.md` (`## Formalization Notes`, Item 1) for the sign/exponent
discrepancy in Section 4 Eq. (3) (`arxiv.tex:181-189`) and the
compiling counterexamples `not_uniformContinuous_genGaussianKernel_of_pos`,
`not_uniformContinuous_genGaussianKernel_one`, and `not_uniformContinuous_printedGaussian`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2601_07760

/-! ### 1. Gaussian and Generalized Gaussian Radial Basis Kernels -/

/-- Standard normalized decaying Gaussian RBF kernel $K(u) = \exp(-u^2)$. -/
noncomputable def gaussianKernel (u : ℝ) : ℝ :=
  Real.exp (-u ^ 2)

lemma gaussianKernel_def : gaussianKernel = fun u ↦ Real.exp (-u ^ 2) := by
  rfl

@[grind =]
lemma gaussianKernel_apply (u : ℝ) : gaussianKernel u = Real.exp (-u ^ 2) := by
  rfl

/-- Parameterized Gaussian RBF kernel family $K_a(u) = \exp(a u^2)$, covering both the decaying
Gaussian kernel at $a = -1$ and the unnegated sign convention $\exp(u^2)$ printed in Eq. (3) at
$a = 1$. -/
noncomputable def genGaussianKernel (a u : ℝ) : ℝ :=
  Real.exp (a * u ^ 2)

lemma genGaussianKernel_def (a : ℝ) : genGaussianKernel a = fun u ↦ Real.exp (a * u ^ 2) := by
  rfl

@[grind =]
lemma genGaussianKernel_apply (a u : ℝ) : genGaussianKernel a u = Real.exp (a * u ^ 2) := by
  rfl

@[simp, grind =]
lemma genGaussianKernel_neg_one (u : ℝ) : genGaussianKernel (-1) u = gaussianKernel u := by
  simp [genGaussianKernel_apply, gaussianKernel_apply]

@[simp, grind =]
lemma gaussianKernel_zero : gaussianKernel 0 = 1 := by
  simp [gaussianKernel_apply]

@[simp, grind =]
lemma genGaussianKernel_zero (a : ℝ) : genGaussianKernel a 0 = 1 := by
  simp [genGaussianKernel_apply]

/-- The Gaussian kernel is strictly positive everywhere on $\mathbb{R}$. -/
theorem gaussianKernel_pos (u : ℝ) : 0 < gaussianKernel u := by
  rw [gaussianKernel_apply]
  exact Real.exp_pos _

theorem gaussianKernel_nonneg (u : ℝ) : 0 ≤ gaussianKernel u :=
  (gaussianKernel_pos u).le

/-- The generalized Gaussian kernel is strictly positive everywhere on $\mathbb{R}$. -/
theorem genGaussianKernel_pos (a u : ℝ) : 0 < genGaussianKernel a u := by
  rw [genGaussianKernel_apply]
  exact Real.exp_pos _

/-- The Gaussian kernel is an even function on $\mathbb{R}$. -/
@[simp, grind =]
theorem gaussianKernel_even (u : ℝ) : gaussianKernel (-u) = gaussianKernel u := by
  simp [gaussianKernel_apply]

/-- The generalized Gaussian kernel is an even function on $\mathbb{R}$. -/
@[simp, grind =]
theorem genGaussianKernel_even (a u : ℝ) : genGaussianKernel a (-u) = genGaussianKernel a u := by
  simp [genGaussianKernel_apply]

/-- The standard decaying Gaussian kernel satisfies $K(u) \le 1$ for all $u \in \mathbb{R}$. -/
theorem gaussianKernel_le_one (u : ℝ) : gaussianKernel u ≤ 1 := by
  rw [gaussianKernel_apply, Real.exp_le_one_iff, Left.neg_nonpos_iff]
  exact sq_nonneg u

/-- The generalized Gaussian kernel `genGaussianKernel a` is $C^n$ for all $n$. -/
theorem contDiff_genGaussianKernel {n : WithTop ℕ∞} (a : ℝ) :
    ContDiff ℝ n (genGaussianKernel a) := by
  rw [genGaussianKernel_def]
  exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))

/-- The standard Gaussian kernel is $C^n$ (and in particular $C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_gaussianKernel {n : WithTop ℕ∞} : ContDiff ℝ n gaussianKernel := by
  rw [gaussianKernel_def]
  exact Real.contDiff_exp.comp (contDiff_id.pow 2).neg

/-- The generalized Gaussian kernel `genGaussianKernel a` is continuous on $\mathbb{R}$. -/
theorem continuous_genGaussianKernel (a : ℝ) : Continuous (genGaussianKernel a) :=
  (contDiff_genGaussianKernel (n := 0) a).continuous

/-- The standard Gaussian kernel is continuous on $\mathbb{R}$. -/
theorem continuous_gaussianKernel : Continuous gaussianKernel :=
  (contDiff_gaussianKernel (n := 0)).continuous

/-- First derivative of `gaussianKernel`: $K'(u) = -2 u \exp(-u^2)$. -/
theorem hasDerivAt_gaussianKernel (u : ℝ) :
    HasDerivAt gaussianKernel (-2 * u * Real.exp (-u ^ 2)) u := by
  rw [gaussianKernel_def]
  have hpow : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * u ^ (2 - 1) * 1)) u :=
    ((hasDerivAt_id u).pow 2).neg
  convert hpow.exp using 1
  ring

/-- The standard Gaussian kernel is globally $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_gaussianKernel : LipschitzWith 1 gaussianKernel := by
  refine lipschitzWith_of_nnNorm_deriv_le (contDiff_gaussianKernel (n := 1)).differentiable_one
    fun u ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, (hasDerivAt_gaussianKernel u).deriv,
    Real.norm_eq_abs]
  have h1 : 2 * |u| ≤ 1 + u ^ 2 := by
    nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  have h2 : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by
    linarith [Real.add_one_le_exp (u ^ 2)]
  have hpos : 0 < Real.exp (-u ^ 2) := Real.exp_pos _
  have habs : |-2 * u * Real.exp (-u ^ 2)| = (2 * |u|) * Real.exp (-u ^ 2) := by
    rw [show -2 * u * Real.exp (-u ^ 2) = -(2 * u * Real.exp (-u ^ 2)) by ring, abs_neg,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpos]
  rw [habs]
  calc
    (2 * |u|) * Real.exp (-u ^ 2)
      ≤ Real.exp (u ^ 2) * Real.exp (-u ^ 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hpos.le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The standard Gaussian kernel is uniformly continuous on $\mathbb{R}$ (`arxiv.tex:181-182`). -/
theorem uniformContinuous_gaussianKernel : UniformContinuous gaussianKernel :=
  lipschitzWith_gaussianKernel.uniformContinuous

/-- **Counterexample for printed Eq. (3) (`arxiv.tex:181-188`)**:
for every $a > 0$, the unnegated Gaussian formula $u \mapsto \exp(a u^2)$ is not uniformly
continuous on $\mathbb{R}$. -/
theorem not_uniformContinuous_genGaussianKernel_of_pos {a : ℝ} (ha : 0 < a) :
    ¬ UniformContinuous (genGaussianKernel a) := by
  rw [Metric.uniformContinuous_iff]
  push Not
  refine ⟨1, one_pos, fun δ hδ ↦ ?_⟩
  let h : ℝ := min (δ / 2) 1
  have hh_pos : 0 < h := lt_min (half_pos hδ) one_pos
  let M : ℝ := max 1 ((2 * a * h)⁻¹)
  refine ⟨M + h, M, ?_, ?_⟩
  · rw [Real.dist_eq, show M + h - M = h by ring, abs_of_pos hh_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hM_ge : (2 * a * h)⁻¹ ≤ M := le_max_right _ _
    have hpow : 1 ≤ a * ((M + h) ^ 2 - M ^ 2) := by
      have h2ah : 1 ≤ M * (2 * a * h) := by
        have hm := mul_le_mul_of_nonneg_right hM_ge (by positivity : 0 ≤ 2 * a * h)
        rwa [inv_mul_cancel₀ (by positivity)] at hm
      nlinarith [sq_nonneg h, mul_pos ha (sq_pos_of_pos hh_pos)]
    have hdiff_ge : 1 ≤ a * (M + h) ^ 2 - a * M ^ 2 := by linarith
    have hexp_ge : 1 ≤ Real.exp (a * (M + h) ^ 2 - a * M ^ 2) - 1 := by
      linarith [Real.add_one_le_exp (a * (M + h) ^ 2 - a * M ^ 2)]
    have hpos_M : 1 ≤ Real.exp (a * M ^ 2) :=
      Real.one_le_exp (mul_nonneg ha.le (sq_nonneg M))
    have hsub_ge : 1 ≤ Real.exp (a * (M + h) ^ 2) - Real.exp (a * M ^ 2) := by
      have hfac : Real.exp (a * (M + h) ^ 2) - Real.exp (a * M ^ 2) =
          Real.exp (a * M ^ 2) * (Real.exp (a * (M + h) ^ 2 - a * M ^ 2) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        ring_nf
      rw [hfac]
      nlinarith
    rw [Real.dist_eq, genGaussianKernel_apply, genGaussianKernel_apply]
    exact hsub_ge.trans (le_abs_self _)

/-- At $a = 1$, `genGaussianKernel 1` ($u \mapsto \exp(u^2)$) is not uniformly continuous on
$\mathbb{R}$, refuting the literal Eq. (3) formula against the standing
assumption at `arxiv.tex:181-188`. -/
theorem not_uniformContinuous_genGaussianKernel_one :
    ¬ UniformContinuous (genGaussianKernel 1) :=
  not_uniformContinuous_genGaussianKernel_of_pos one_pos

/-- **Literal printed Eq. (3) counterexample (`arxiv.tex:181-188`)**:
for every center $c \in \mathbb{R}$ and smoothness parameter $\sigma > 0$, the literal printed
formula $x \mapsto \exp((x - c)^2 / \sigma)$ (missing both the minus sign and the square on
$\sigma$) is not uniformly continuous on $\mathbb{R}$. -/
theorem not_uniformContinuous_printedGaussian {c σ : ℝ} (hσ : 0 < σ) :
    ¬ UniformContinuous (fun x : ℝ ↦ Real.exp ((x - c) ^ 2 / σ)) := by
  intro huc
  have hcomp : UniformContinuous (fun u : ℝ ↦ Real.exp (((u + c) - c) ^ 2 / σ)) :=
    huc.comp (uniformContinuous_id.add uniformContinuous_const)
  have heq : (fun u : ℝ ↦ Real.exp (((u + c) - c) ^ 2 / σ)) = genGaussianKernel σ⁻¹ := by
    ext u
    rw [genGaussianKernel_apply]
    congr 1
    ring
  rw [heq] at hcomp
  exact not_uniformContinuous_genGaussianKernel_of_pos (inv_pos.mpr hσ) hcomp

/-- For any nonzero scale $a \neq 0$, the generalized Gaussian kernel $u \mapsto \exp(a u^2)$ is
not equal to any real polynomial on $\mathbb{R}$. -/
theorem not_exists_polynomial_eq_genGaussianKernel {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ P : Polynomial ℝ, ∀ u : ℝ, genGaussianKernel a u = P.eval u := by
  rintro ⟨P, hP⟩
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · have hbdd : IsBoundedUnder (· ≤ ·) atTop fun x ↦ |P.eval x| := by
      refine ⟨1, eventually_map.mpr (Eventually.of_forall fun x ↦ ?_)⟩
      dsimp only
      rw [← hP x, genGaussianKernel_apply, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg x)
    have hdeg : P.degree ≤ 0 := Polynomial.isBoundedUnder_abs_atTop_iff.mp hbdd
    have hPconst : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_degree_le_zero hdeg
    have h01 : P.eval 0 = P.eval 1 := by
      rw [hPconst, Polynomial.eval_C, Polynomial.eval_C]
    have hexp : Real.exp a = Real.exp 0 := by
      have h0 := hP 0
      have h1 := hP 1
      simp only [genGaussianKernel_apply, sq, mul_zero, Real.exp_zero, mul_one] at h0 h1
      rw [Real.exp_zero]
      linarith
    exact ha (Real.exp_injective hexp)
  · exact ha rfl
  · have htend : Tendsto (fun x ↦ P.eval x / Real.exp x) atTop (𝓝 0) :=
      P.tendsto_div_exp_atTop
    have hge : ∀ᶠ x : ℝ in atTop, 1 ≤ P.eval x / Real.exp x := by
      filter_upwards [eventually_ge_atTop (max 1 a⁻¹)] with x hx
      have hx1 : 1 ≤ x := le_trans (le_max_left 1 a⁻¹) hx
      have hxa : a⁻¹ ≤ x := le_trans (le_max_right 1 a⁻¹) hx
      have hx0 : 0 ≤ x := le_trans zero_le_one hx1
      have hax : 1 ≤ a * x := (div_le_iff₀' hpos).mp (by simpa [one_div] using hxa)
      have hsq : x ≤ a * x ^ 2 := by
        calc
          x = 1 * x := (one_mul x).symm
          _ ≤ (a * x) * x := mul_le_mul_of_nonneg_right hax hx0
          _ = a * x ^ 2 := by ring
      rw [← hP x, genGaussianKernel_apply, one_le_div (Real.exp_pos x)]
      exact Real.exp_le_exp.mpr hsq
    have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend hge
    linarith

/-- The standard Gaussian RBF kernel $u \mapsto \exp(-u^2)$ is not a polynomial on $\mathbb{R}$. -/
theorem not_exists_polynomial_eq_gaussianKernel :
    ¬ ∃ P : Polynomial ℝ, ∀ u : ℝ, gaussianKernel u = P.eval u := by
  intro h
  refine not_exists_polynomial_eq_genGaussianKernel (a := -1) (by norm_num) ?_
  rcases h with ⟨P, hP⟩
  exact ⟨P, fun u ↦ by simpa using hP u⟩

/-! ### 2. Matérn ($\nu = 5/2$) Radial Basis Kernel and $C^3$ Regularity -/

/-- The Matérn radial basis kernel of smoothness order $\nu = 5/2$:
$K(u) = (1 + \sqrt{5}|u| + \frac{5}{3}u^2)\exp(-\sqrt{5}|u|)$ (Section 4). -/
noncomputable def matern52Kernel (u : ℝ) : ℝ :=
  (1 + Real.sqrt 5 * |u| + 5 / 3 * u ^ 2) * Real.exp (-Real.sqrt 5 * |u|)

lemma matern52Kernel_def :
    matern52Kernel =
      fun u ↦ (1 + Real.sqrt 5 * |u| + 5 / 3 * u ^ 2) * Real.exp (-Real.sqrt 5 * |u|) := by
  rfl

@[grind =]
lemma matern52Kernel_apply (u : ℝ) :
    matern52Kernel u =
      (1 + Real.sqrt 5 * |u| + 5 / 3 * u ^ 2) * Real.exp (-Real.sqrt 5 * |u|) := by
  rfl

@[simp, grind =]
lemma matern52Kernel_zero : matern52Kernel 0 = 1 := by
  simp [matern52Kernel_apply]

/-- The Matérn $\nu = 5/2$ kernel is strictly positive everywhere on $\mathbb{R}$. -/
theorem matern52Kernel_pos (u : ℝ) : 0 < matern52Kernel u := by
  rw [matern52Kernel_apply]
  refine mul_pos ?_ (Real.exp_pos _)
  have h1 : 0 ≤ Real.sqrt 5 * |u| := by positivity
  have h2 : 0 ≤ 5 / 3 * u ^ 2 := by positivity
  linarith

theorem matern52Kernel_nonneg (u : ℝ) : 0 ≤ matern52Kernel u :=
  (matern52Kernel_pos u).le

/-- The Matérn $\nu = 5/2$ kernel is bounded above by $1$ on $\mathbb{R}$. -/
theorem matern52Kernel_le_one (u : ℝ) : matern52Kernel u ≤ 1 := by
  rw [matern52Kernel_apply]
  set t : ℝ := Real.sqrt 5 * |u|
  have ht : 0 ≤ t := by positivity
  have ht2 : 5 / 3 * u ^ 2 = t ^ 2 / 3 := by
    dsimp [t]
    rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]
    ring
  rw [ht2, show -Real.sqrt 5 * |u| = -t by ring]
  have hpoly_le : 1 + t + t ^ 2 / 3 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hsum
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [hfac2] at hsum
    linarith [sq_nonneg t]
  calc
    (1 + t + t ^ 2 / 3) * Real.exp (-t)
      ≤ Real.exp t * Real.exp (-t) := mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The Matérn $\nu = 5/2$ kernel is an even function on $\mathbb{R}$. -/
@[simp, grind =]
theorem matern52Kernel_even (u : ℝ) : matern52Kernel (-u) = matern52Kernel u := by
  simp [matern52Kernel_apply]

/-- The Matérn $\nu = 5/2$ kernel is continuous on $\mathbb{R}$. -/
theorem continuous_matern52Kernel : Continuous matern52Kernel := by
  rw [matern52Kernel_def]
  refine Continuous.mul ?_ ?_
  · refine Continuous.add ?_ (continuous_const.mul (continuous_id.pow 2))
    exact continuous_const.add (continuous_const.mul continuous_abs)
  · exact Real.continuous_exp.comp (continuous_const.mul continuous_abs)

private noncomputable def matern52D1 (u : ℝ) : ℝ :=
  -(5 / 3 : ℝ) * u * (1 + Real.sqrt 5 * |u|) * Real.exp (-Real.sqrt 5 * |u|)

private noncomputable def matern52D2 (u : ℝ) : ℝ :=
  -(5 / 3 : ℝ) * (1 + Real.sqrt 5 * |u| - 5 * u ^ 2) * Real.exp (-Real.sqrt 5 * |u|)

private noncomputable def matern52D3 (u : ℝ) : ℝ :=
  (25 / 3 : ℝ) * u * (3 - Real.sqrt 5 * |u|) * Real.exp (-Real.sqrt 5 * |u|)

private lemma hasDerivAt_matern52Kernel_of_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt matern52Kernel (matern52D1 u) u := by
  set s : ℝ := Real.sqrt 5
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have heq : matern52Kernel =ᶠ[𝓝 u]
      fun x ↦ (1 + s * x + 5 / 3 * x ^ 2) * Real.exp (-s * x) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    simp [matern52Kernel_apply, s, abs_of_pos hx]
  have hp : HasDerivAt (fun x : ℝ ↦ 1 + s * x + 5 / 3 * x ^ 2) (s + 10 / 3 * u) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + s * x) (0 + s * 1) u :=
      (hasDerivAt_const u 1).add ((hasDerivAt_id u).const_mul s)
    have h2 : HasDerivAt (fun x : ℝ ↦ (5 / 3 : ℝ) * x ^ 2)
        ((5 / 3 : ℝ) * (2 * u ^ (2 - 1) * 1)) u :=
      ((hasDerivAt_id u).pow 2).const_mul (5 / 3 : ℝ)
    convert h1.add h2 using 1
    ring
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x)) (Real.exp (-s * u) * (-s)) u := by
    simpa using ((hasDerivAt_id' u).const_mul (-s)).exp
  refine (hp.mul he).congr_of_eventuallyEq heq |>.congr_deriv ?_
  simp only [matern52D1, abs_of_pos hu, s]
  calc
    (s + 10 / 3 * u) * Real.exp (-s * u) +
        (1 + s * u + 5 / 3 * u ^ 2) * (Real.exp (-s * u) * -s)
      = ((10 / 3 - s ^ 2) * u - 5 / 3 * s * u ^ 2) * Real.exp (-s * u) := by ring
    _ = -(5 / 3) * u * (1 + s * u) * Real.exp (-s * u) := by
        rw [hs2]
        ring

private lemma hasDerivAt_matern52Kernel (u : ℝ) :
    HasDerivAt matern52Kernel (matern52D1 u) u := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hpos' : 0 < -u := neg_pos.mpr hneg
    have hcomp := (hasDerivAt_matern52Kernel_of_pos hpos').comp u (hasDerivAt_neg u)
    have hfun : (matern52Kernel ∘ Neg.neg) = matern52Kernel :=
      funext fun x ↦ matern52Kernel_even x
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [matern52D1, abs_neg]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : matern52D1 0 = 0 := by simp [matern52D1]
    rw [h0]
    set s : ℝ := Real.sqrt 5
    have hbound : Tendsto (fun t : ℝ ↦ (2 / 3 : ℝ) * s ^ 2 * |t| + (1 / 3 : ℝ) * s ^ 3 * t ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (2 / 3 : ℝ) * s ^ 2 * |t| + (1 / 3 : ℝ) * s ^ 3 * t ^ 2) :=
        by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, matern52Kernel_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    set w : ℝ := s * |t|
    have hw : 0 ≤ w := by positivity
    have hle1 : matern52Kernel t ≤ 1 := matern52Kernel_le_one t
    have hexp_ge : 1 - w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
    have hw2 : 5 / 3 * t ^ 2 = w ^ 2 / 3 := by
      dsimp [w, s]
      rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]
      ring
    have hge1 : 1 - 2 / 3 * w ^ 2 - 1 / 3 * w ^ 3 ≤ matern52Kernel t := by
      have hw_neg : -Real.sqrt 5 * |t| = -w := by dsimp [w, s]; ring
      rw [matern52Kernel_apply, hw2, hw_neg]
      have hnn : 0 ≤ 1 + w + w ^ 2 / 3 := by positivity
      calc
        1 - 2 / 3 * w ^ 2 - 1 / 3 * w ^ 3
          = (1 + w + w ^ 2 / 3) * (1 - w) := by ring
        _ ≤ (1 + w + w ^ 2 / 3) * Real.exp (-w) := mul_le_mul_of_nonneg_left hexp_ge hnn
    have habs_num : |matern52Kernel t - 1| ≤ 2 / 3 * w ^ 2 + 1 / 3 * w ^ 3 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    calc
      |t|⁻¹ * |matern52Kernel t - 1|
        ≤ |t|⁻¹ * (2 / 3 * w ^ 2 + 1 / 3 * w ^ 3) :=
          mul_le_mul_of_nonneg_left habs_num (inv_nonneg.mpr ht_pos.le)
      _ = (2 / 3 : ℝ) * s ^ 2 * |t| + (1 / 3 : ℝ) * s ^ 3 * t ^ 2 := by
          have hfact : 2 / 3 * w ^ 2 + 1 / 3 * w ^ 3 =
              |t| * ((2 / 3 : ℝ) * s ^ 2 * |t| + (1 / 3 : ℝ) * s ^ 3 * t ^ 2) := by
            calc
              2 / 3 * w ^ 2 + 1 / 3 * w ^ 3
                = |t| * ((2 / 3 : ℝ) * s ^ 2 * |t| + (1 / 3 : ℝ) * s ^ 3 * |t| ^ 2) := by
                    dsimp [w]; ring
              _ = |t| * ((2 / 3 : ℝ) * s ^ 2 * |t| + (1 / 3 : ℝ) * s ^ 3 * t ^ 2) := by
                    rw [sq_abs]
          rw [hfact, inv_mul_cancel_left₀ ht_pos.ne']
  · exact hasDerivAt_matern52Kernel_of_pos hpos

private lemma hasDerivAt_matern52D1_of_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt matern52D1 (matern52D2 u) u := by
  set s : ℝ := Real.sqrt 5
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have heq : matern52D1 =ᶠ[𝓝 u]
      fun x ↦ (-(5 / 3 : ℝ) * x - 5 / 3 * s * x ^ 2) * Real.exp (-s * x) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    simp only [matern52D1, abs_of_pos hx, s]
    ring
  have hp : HasDerivAt (fun x : ℝ ↦ -(5 / 3 : ℝ) * x - 5 / 3 * s * x ^ 2)
      (-(5 / 3 : ℝ) - 10 / 3 * s * u) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(5 / 3 : ℝ) * x) (-(5 / 3 : ℝ) * 1) u :=
      (hasDerivAt_id u).const_mul (-(5 / 3 : ℝ))
    have h2 : HasDerivAt (fun x : ℝ ↦ (5 / 3 * s) * x ^ 2)
        ((5 / 3 * s) * (2 * u ^ (2 - 1) * 1)) u :=
      ((hasDerivAt_id u).pow 2).const_mul (5 / 3 * s)
    convert h1.sub h2 using 1
    ring
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x)) (Real.exp (-s * u) * (-s)) u := by
    simpa using ((hasDerivAt_id' u).const_mul (-s)).exp
  refine (hp.mul he).congr_of_eventuallyEq heq |>.congr_deriv ?_
  simp only [matern52D2, abs_of_pos hu, s]
  calc
    (-(5 / 3) - 10 / 3 * s * u) * Real.exp (-s * u) +
        (-(5 / 3) * u - 5 / 3 * s * u ^ 2) * (Real.exp (-s * u) * -s)
      = -(5 / 3) * (1 + s * u - s ^ 2 * u ^ 2) * Real.exp (-s * u) := by ring
    _ = -(5 / 3) * (1 + s * u - 5 * u ^ 2) * Real.exp (-s * u) := by rw [hs2]

private lemma hasDerivAt_matern52D1 (u : ℝ) :
    HasDerivAt matern52D1 (matern52D2 u) u := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hpos' : 0 < -u := neg_pos.mpr hneg
    have hcomp := ((hasDerivAt_matern52D1_of_pos hpos').comp u (hasDerivAt_neg u)).neg
    have hfun : (-matern52D1 ∘ Neg.neg) = matern52D1 := by
      ext x
      simp only [Function.comp_apply, Pi.neg_apply, matern52D1, abs_neg]
      ring
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [matern52D2, abs_neg]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous (fun t : ℝ ↦
        -(5 / 3 : ℝ) * (1 + Real.sqrt 5 * |t|) * Real.exp (-Real.sqrt 5 * |t|)) := by fun_prop
    have htend : Tendsto (fun t : ℝ ↦
        -(5 / 3 : ℝ) * (1 + Real.sqrt 5 * |t|) * Real.exp (-Real.sqrt 5 * |t|))
        (𝓝[≠] 0) (𝓝 (matern52D2 0)) := by
      have h0 : -(5 / 3 : ℝ) * (1 + Real.sqrt 5 * |(0 : ℝ)|) *
          Real.exp (-Real.sqrt 5 * |(0 : ℝ)|) = matern52D2 0 := by simp [matern52D2]
      rw [← h0]
      exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [zero_add, matern52D1, mul_zero, zero_mul, sub_zero, smul_eq_mul]
    field_simp [ht0]
  · exact hasDerivAt_matern52D1_of_pos hpos

private lemma hasDerivAt_matern52D2_of_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt matern52D2 (matern52D3 u) u := by
  set s : ℝ := Real.sqrt 5
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have heq : matern52D2 =ᶠ[𝓝 u]
      fun x ↦ (-(5 / 3 : ℝ) * (1 + s * x - 5 * x ^ 2)) * Real.exp (-s * x) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    simp [matern52D2, abs_of_pos hx, s]
  have hp : HasDerivAt (fun x : ℝ ↦ -(5 / 3 : ℝ) * (1 + s * x - 5 * x ^ 2))
      (-(5 / 3 : ℝ) * (s - 10 * u)) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + s * x) (0 + s * 1) u :=
      (hasDerivAt_const u 1).add ((hasDerivAt_id u).const_mul s)
    have h2 : HasDerivAt (fun x : ℝ ↦ (5 : ℝ) * x ^ 2) ((5 : ℝ) * (2 * u ^ (2 - 1) * 1)) u :=
      ((hasDerivAt_id u).pow 2).const_mul 5
    convert (h1.sub h2).const_mul (-(5 / 3 : ℝ)) using 1
    ring
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x)) (Real.exp (-s * u) * (-s)) u := by
    simpa using ((hasDerivAt_id' u).const_mul (-s)).exp
  refine (hp.mul he).congr_of_eventuallyEq heq |>.congr_deriv ?_
  simp only [matern52D3, abs_of_pos hu, s]
  calc
    -(5 / 3) * (s - 10 * u) * Real.exp (-s * u) +
        -(5 / 3) * (1 + s * u - 5 * u ^ 2) * (Real.exp (-s * u) * -s)
      = (5 / 3 * u * (10 + s ^ 2) - 25 / 3 * s * u ^ 2) * Real.exp (-s * u) := by ring
    _ = 25 / 3 * u * (3 - s * u) * Real.exp (-s * u) := by
        rw [hs2]
        ring

private lemma hasDerivAt_matern52D2 (u : ℝ) :
    HasDerivAt matern52D2 (matern52D3 u) u := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hpos' : 0 < -u := neg_pos.mpr hneg
    have hcomp := (hasDerivAt_matern52D2_of_pos hpos').comp u (hasDerivAt_neg u)
    have hfun : (matern52D2 ∘ Neg.neg) = matern52D2 := by
      ext x
      simp [matern52D2]
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [matern52D3, abs_neg]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : matern52D3 0 = 0 := by simp [matern52D3]
    rw [h0]
    set s : ℝ := Real.sqrt 5
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have hbound : Tendsto (fun t : ℝ ↦ (10 / 3 : ℝ) * s ^ 2 * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (10 / 3 : ℝ) * s ^ 2 * |t|) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hbound
    have hball : Metric.ball (0 : ℝ) s⁻¹ ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (inv_pos.mpr hs_pos))
    filter_upwards [self_mem_nhdsWithin, hball] with t ht ht_ball
    rw [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    have ht_lt : |t| < s⁻¹ := by simpa [Real.dist_eq] using ht_ball
    set w : ℝ := s * |t|
    have hw : 0 ≤ w := by positivity
    have hw_lt : w < 1 := by
      dsimp [w]
      calc
        s * |t| < s * s⁻¹ := mul_lt_mul_of_pos_left ht_lt hs_pos
        _ = 1 := mul_inv_cancel₀ hs_pos.ne'
    have hw2 : 5 * t ^ 2 = w ^ 2 := by
      dsimp [w, s]
      rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]
    have h1w : 0 ≤ 1 + w - w ^ 2 := by nlinarith
    have hup : (1 + w - w ^ 2) * Real.exp (-w) ≤ 1 := by
      have h1 : 1 + w - w ^ 2 ≤ Real.exp w := by linarith [Real.add_one_le_exp w, sq_nonneg w]
      calc
        (1 + w - w ^ 2) * Real.exp (-w)
          ≤ Real.exp w * Real.exp (-w) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hlow : 1 - 2 * w ^ 2 ≤ (1 + w - w ^ 2) * Real.exp (-w) := by
      have hexp_ge : 1 - w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
      have hprod : (1 + w - w ^ 2) * (1 - w) ≤ (1 + w - w ^ 2) * Real.exp (-w) :=
        mul_le_mul_of_nonneg_left hexp_ge h1w
      have hcube : 0 ≤ w ^ 3 := pow_nonneg hw 3
      nlinarith
    have hdiff_eq : matern52D2 t - matern52D2 0 =
        -(5 / 3 : ℝ) * ((1 + w - w ^ 2) * Real.exp (-w) - 1) := by
      simp only [matern52D2, abs_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero, Real.exp_zero, mul_one, hw2]
      have hw_neg : -Real.sqrt 5 * |t| = -w := by dsimp [w, s]; ring
      rw [hw_neg]
      ring
    have habs_diff : |matern52D2 t - matern52D2 0| ≤ (10 / 3 : ℝ) * w ^ 2 := by
      rw [hdiff_eq, abs_mul, abs_of_neg (by norm_num : -(5 / 3 : ℝ) < 0)]
      have hinner : |(1 + w - w ^ 2) * Real.exp (-w) - 1| ≤ 2 * w ^ 2 :=
        abs_le.mpr ⟨by linarith, by linarith [sq_nonneg w]⟩
      linarith
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    calc
      |t|⁻¹ * |matern52D2 t - matern52D2 0|
        ≤ |t|⁻¹ * ((10 / 3 : ℝ) * w ^ 2) :=
          mul_le_mul_of_nonneg_left habs_diff (inv_nonneg.mpr ht_pos.le)
      _ = (10 / 3 : ℝ) * s ^ 2 * |t| := by
          dsimp [w]
          field_simp [ht_pos.ne']
  · exact hasDerivAt_matern52D2_of_pos hpos

/-- The Matérn $\nu = 5/2$ kernel belongs to $C^3(\mathbb{R})$ (`arxiv.tex:195`). -/
theorem contDiff_matern52Kernel : ContDiff ℝ 3 matern52Kernel := by
  have hd0 : deriv matern52Kernel = matern52D1 :=
    funext fun u ↦ (hasDerivAt_matern52Kernel u).deriv
  have hd1 : deriv matern52D1 = matern52D2 :=
    funext fun u ↦ (hasDerivAt_matern52D1 u).deriv
  have hd2 : deriv matern52D2 = matern52D3 :=
    funext fun u ↦ (hasDerivAt_matern52D2 u).deriv
  have hcd3 : ContDiff ℝ 0 matern52D3 :=
    contDiff_zero.mpr (by unfold matern52D3; fun_prop)
  have hcd2 : ContDiff ℝ (0 + 1) matern52D2 :=
    contDiff_succ_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_matern52D2 u).differentiableAt,
      by simp, hd2 ▸ hcd3⟩
  have hcd1 : ContDiff ℝ (1 + 1) matern52D1 :=
    contDiff_succ_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_matern52D1 u).differentiableAt,
      by simp, hd1 ▸ hcd2⟩
  exact contDiff_succ_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_matern52Kernel u).differentiableAt,
    by simp, hd0 ▸ hcd1⟩

/-- The Matérn $\nu = 5/2$ kernel is globally $2$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_matern52Kernel : LipschitzWith 2 matern52Kernel := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hasDerivAt_matern52Kernel u).differentiableAt) fun u ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_ofNat, coe_nnNorm,
    (hasDerivAt_matern52Kernel u).deriv, Real.norm_eq_abs]
  set s : ℝ := Real.sqrt 5
  have hs_gt : (2 : ℝ) < s := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_pos : 0 < s := by linarith
  set w : ℝ := s * |u|
  have hw : 0 ≤ w := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hw 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hsum
  have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  rw [hfac2] at hsum
  have hw_exp : w * (1 + w) * Real.exp (-w) ≤ 2 := by
    have h1 : w * (1 + w) ≤ 2 * Real.exp w := by linarith
    calc
      w * (1 + w) * Real.exp (-w)
        ≤ (2 * Real.exp w) * Real.exp (-w) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have habs : |matern52D1 u| = (5 / (3 * s)) * (w * (1 + w) * Real.exp (-w)) := by
    have hexp_pos : 0 < Real.exp (-w) := Real.exp_pos _
    have h1w_pos : 0 < 1 + w := by linarith
    have heq : matern52D1 u = -((5 / 3 : ℝ) * u * ((1 + w) * Real.exp (-w))) := by
      simp only [matern52D1, w, s]
      ring
    rw [heq, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3),
      abs_of_pos (mul_pos h1w_pos hexp_pos)]
    dsimp [w]
    field_simp [hs_pos.ne']
  rw [habs]
  have hcoef : 5 / (3 * s) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  nlinarith [mul_nonneg hw (by positivity : 0 ≤ (1 + w) * Real.exp (-w))]

/-- The Matérn $\nu = 5/2$ kernel is uniformly continuous on $\mathbb{R}$
(`arxiv.tex:181-182`). -/
theorem uniformContinuous_matern52Kernel : UniformContinuous matern52Kernel :=
  lipschitzWith_matern52Kernel.uniformContinuous

/-- The Matérn $\nu = 5/2$ kernel is not equal to any real polynomial on $\mathbb{R}$. -/
theorem not_exists_polynomial_eq_matern52Kernel :
    ¬ ∃ P : Polynomial ℝ, ∀ u : ℝ, matern52Kernel u = P.eval u := by
  rintro ⟨P, hP⟩
  have hbdd : IsBoundedUnder (· ≤ ·) atTop fun x ↦ |P.eval x| := by
    refine ⟨1, eventually_map.mpr (Eventually.of_forall fun x ↦ ?_)⟩
    dsimp only
    rw [← hP x, abs_of_pos (matern52Kernel_pos x)]
    exact matern52Kernel_le_one x
  have hdeg : P.degree ≤ 0 := Polynomial.isBoundedUnder_abs_atTop_iff.mp hbdd
  have hPconst : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_degree_le_zero hdeg
  have h01 : matern52Kernel 0 = matern52Kernel 1 := by
    rw [hP 0, hP 1, hPconst, Polynomial.eval_C, Polynomial.eval_C]
  have hlt : matern52Kernel 1 < 1 := by
    rw [matern52Kernel_apply]
    simp only [abs_one, mul_one, one_pow]
    set s : ℝ := Real.sqrt 5
    have hs : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have hs0 : 0 ≤ s := hs.le
    have hsum := Real.sum_le_exp_of_nonneg hs0 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hsum
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hfac2, hfac3] at hsum
    have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs3 : 0 < s ^ 3 / 6 := by positivity
    have hlt_exp : 1 + s + 5 / 3 < Real.exp s := by linarith
    calc
      (1 + s + 5 / 3) * Real.exp (-s)
        < Real.exp s * Real.exp (-s) := mul_lt_mul_of_pos_right hlt_exp (Real.exp_pos (-s))
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [matern52Kernel_zero] at h01
  linarith

end Papers.arxiv_2601_07760
