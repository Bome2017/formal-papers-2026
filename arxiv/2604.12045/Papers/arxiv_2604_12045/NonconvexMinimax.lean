module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinzenz Thoma, Zebang Shen, Niao He, "On
   the Connectedness of Sublevel Sets in Invex Optimization", arXiv:2604.12045v1,
   https://arxiv.org/abs/2604.12045. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2604_12045.MinimaxGames

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonconvex-Nonconcave Two-Sided PL Minimax Example

Formalization of the nonconvex-nonconcave two-sided Polyak–Łojasiewicz minimax example and its
complete analytic verification from Vinzenz Thoma, Zebang Shen, and Niao He, *On the Connectedness
of Sublevel Sets in Invex Optimization* (`arXiv:2604.12045v1`), on canonical
`EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)` carriers under standard Lean axioms.

For $p = (x, y)$ with $a = \max(|x_0| - 1, 0)$ and $b = \max(|y_0| - 1, 0)$, the objective is
$$f(x, y) = a^2 + 3 \sin^2(b) \sin^2(a) - 4 b^2 - 10 \sin^2(b).$$
We establish $C^1$ regularity, closed-form partial gradients, global $28$-Lipschitz continuity of
the partial gradient maps, explicit bounded best-response sets $[-1, 1]$, the elementary
trigonometric bounds $\sin t \ge -t / 4$ ($t \ge 0$) and $3 u + c \sin u \ge 0$ ($u \ge 0$,
$0 \le c \le 10$), global two-sided PL constants $(\mu_1, \mu_2) = (1/32, 1/7)$, slicewise
nonconvexity in $x$ and nonconcavity in $y$, and the identity and connectedness of the saddle,
minimax, and maximin sets $E = \underline{M} = \overline{M} = [-1, 1] \times [-1, 1]$.

## Main declarations

- `Papers.arxiv_2604_12045.sineTwoSidedPLFn`: the nonconvex-nonconcave minimax payoff function
  on `EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`.
- `Papers.arxiv_2604_12045.contDiff_sineTwoSidedPLFn`,
  `Papers.arxiv_2604_12045.gradX_sineTwoSidedPLFn_coord`,
  `Papers.arxiv_2604_12045.gradY_sineTwoSidedPLFn_coord`,
  `Papers.arxiv_2604_12045.gradX_sineTwoSidedPLFn`,
  `Papers.arxiv_2604_12045.gradY_sineTwoSidedPLFn`: joint $C^1$ smoothness and exact partial
  gradient formulas.
- `Papers.arxiv_2604_12045.lipschitzWith_gradY_sineTwoSidedPLFn_left`,
  `Papers.arxiv_2604_12045.lipschitzWith_gradX_sineTwoSidedPLFn_right`,
  `Papers.arxiv_2604_12045.lipschitzWith_gradX_sineTwoSidedPLFn_left`,
  `Papers.arxiv_2604_12045.lipschitzWith_gradY_sineTwoSidedPLFn_right`: global $28$-Lipschitz
  continuity of all coordinate-slice partial gradient maps.
- `Papers.arxiv_2604_12045.bestResponseX_sineTwoSidedPLFn`,
  `Papers.arxiv_2604_12045.bestResponseY_sineTwoSidedPLFn`,
  `Papers.arxiv_2604_12045.isBounded_bestResponseX_sineTwoSidedPLFn`,
  `Papers.arxiv_2604_12045.isBounded_bestResponseY_sineTwoSidedPLFn`: exact best-response
  intervals $[-1, 1]$ and boundedness.
- `Papers.arxiv_2604_12045.neg_div_four_le_sin`,
  `Papers.arxiv_2604_12045.three_mul_add_mul_sin_nonneg`,
  `Papers.arxiv_2604_12045.satisfiesTwoSidedPL_sineTwoSidedPLFn`: trigonometric lower bounds and
  verification of `SatisfiesTwoSidedPL sineTwoSidedPLFn (1 / 32) (1 / 7)`.
- `Papers.arxiv_2604_12045.exists_not_convexOn_sineTwoSidedPLFn_fst`,
  `Papers.arxiv_2604_12045.exists_not_concaveOn_sineTwoSidedPLFn_snd`,
  `Papers.arxiv_2604_12045.saddleSet_eq_minimaxSet_eq_maximinSet_sineTwoSidedPLFn`,
  `Papers.arxiv_2604_12045.saddleSet_sineTwoSidedPLFn_eq`,
  `Papers.arxiv_2604_12045.isConnected_saddleSet_sineTwoSidedPLFn`: slicewise nonconvexity and
  nonconcavity, equality $E = \underline{M} = \overline{M} = [-1, 1] \times [-1, 1]$, and
  connectedness of the saddle set.
- `Papers.arxiv_2604_12045.sineTwoSidedPLFn_gradY_formula_discrepancy`,
  `Papers.arxiv_2604_12045.sineTwoSidedPLFn_hessianXX_formula_discrepancy`: formalization notes
  witnessing the intermediate derivative formula typos in the appendix calculation while confirming
  the true derivatives satisfy every bound claimed in the text.

## Source correspondence

- `\label{fig:3d_plot_sine}` (`chapters/games.tex:134-141`):
  `sineTwoSidedPLFn`, `exists_not_convexOn_sineTwoSidedPLFn_fst`,
  `exists_not_concaveOn_sineTwoSidedPLFn_snd`,
  `saddleSet_eq_minimaxSet_eq_maximinSet_sineTwoSidedPLFn`, `saddleSet_sineTwoSidedPLFn_eq`,
  `isConnected_saddleSet_sineTwoSidedPLFn`.
- `\label{sec:proof:ex:2PLfunction}`
  (`chapters/appendix.tex:102-168`):
  `bestResponseX_sineTwoSidedPLFn`, `bestResponseY_sineTwoSidedPLFn`,
  `contDiff_sineTwoSidedPLFn`, `gradX_sineTwoSidedPLFn`, `gradY_sineTwoSidedPLFn`,
  `lipschitzWith_gradY_sineTwoSidedPLFn_left`, `lipschitzWith_gradX_sineTwoSidedPLFn_right`,
  `neg_div_four_le_sin`, `three_mul_add_mul_sin_nonneg`, `satisfiesTwoSidedPL_sineTwoSidedPLFn`.

## Formalization Notes

In `chapters/appendix.tex:116`, the displayed expression for $\nabla_y f(x, y)$ writes
$3 \sin^2(a) \cos(2b)$ in place of the true derivative term $3 \sin^2(a) \sin(2b)$ (and
`appendix.tex:162` writes $+ 3 \sin^2(a) \cos(2b) + 10 \sin(2b)$ inside $\|\nabla_y f(x, y)\|^2$,
with $\mu_1$ written for $\mu_2$ in `appendix.tex:164, 166` and $\max_x$ for $\max_y$ in
`appendix.tex:166`). Similarly, `appendix.tex:120` writes $|2 + 6 \sin(2a) \sin^2(b)|$ for
$|\nabla_{xx} f(x, y)|$ on $|x| > 1$ in place of $|2 + 6 \cos(2a) \sin^2(b)|$ (whereas
`appendix.tex:121-122` display the exact second derivatives for $\nabla_{yy} f$ and
$\nabla_{xy} f$ obtained from the true $\nabla_y f$). None of these display typos affect the main
claims: the true derivatives remain bounded by $28$ outside $|x| = 1$ or $|y| = 1$ and satisfy
$\|\nabla_y f(x, y)\|^2 \ge 4 b^2$ and two-sided PL with $(\mu_1, \mu_2) = (1/32, 1/7)$. Both
discrepancies are witnessed in `sineTwoSidedPLFn_gradY_formula_discrepancy` and
`sineTwoSidedPLFn_hessianXX_formula_discrepancy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_12045

open Filter Set Topology
open scoped NNReal

/-! ### Objective definition and 1D coordinate helpers -/

/-- The nonconvex-nonconcave two-sided PL minimax payoff on
`EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`: for $a = \max(|x_0| - 1, 0)$ and
$b = \max(|y_0| - 1, 0)$,
$$f(x, y) = a^2 + 3 \sin^2(b) \sin^2(a) - 4 b^2 - 10 \sin^2(b).$$ -/
def sineTwoSidedPLFn (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  let a := max (|p.1 0| - 1) 0
  let b := max (|p.2 0| - 1) 0
  a ^ 2 + 3 * Real.sin b ^ 2 * Real.sin a ^ 2 - 4 * b ^ 2 - 10 * Real.sin b ^ 2

/-- Definitional equality for `sineTwoSidedPLFn`. -/
theorem sineTwoSidedPLFn_def :
    sineTwoSidedPLFn = fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      let a := max (|p.1 0| - 1) 0
      let b := max (|p.2 0| - 1) 0
      a ^ 2 + 3 * Real.sin b ^ 2 * Real.sin a ^ 2 - 4 * b ^ 2 - 10 * Real.sin b ^ 2 := by rfl

@[simp]
theorem sineTwoSidedPLFn_apply (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    sineTwoSidedPLFn p =
      (max (|p.1 0| - 1) 0) ^ 2 +
        3 * Real.sin (max (|p.2 0| - 1) 0) ^ 2 * Real.sin (max (|p.1 0| - 1) 0) ^ 2 -
        4 * (max (|p.2 0| - 1) 0) ^ 2 - 10 * Real.sin (max (|p.2 0| - 1) 0) ^ 2 := by rfl

private def vec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma vec1_apply (t : ℝ) (i : Fin 1) : vec1 t i = t := rfl

private lemma norm_fin1_eq (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma dist_fin1_eq (z w : EuclideanSpace ℝ (Fin 1)) : dist z w = |z 0 - w 0| := by
  rw [dist_eq_norm, norm_fin1_eq]; rfl

private lemma hasGradientAt_fin1 {g : ℝ → ℝ} {g' : ℝ} {z : EuclideanSpace ℝ (Fin 1)}
    (hg : HasDerivAt g g' (z 0)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w 0)) (vec1 g') z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hfn : (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w 0)) = g ∘ p0 := rfl
  rw [hfn]; refine (hg.hasFDerivAt.comp z p0.hasFDerivAt).congr_fderiv ?_
  ext u; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp [vec1, p0, mul_comm]

/-! ### Soft-thresholding calculus and $C^1$ partial gradients -/

private def softThresh (t : ℝ) : ℝ := max (t - 1) 0 - max (-t - 1) 0

private lemma continuous_softThresh : Continuous softThresh :=
  ((continuous_id.sub continuous_const).max continuous_const).sub
    ((continuous_id.neg.sub continuous_const).max continuous_const)

private lemma softThresh_eq_mul_sign (t : ℝ) :
    softThresh t = max (|t| - 1) 0 * Real.sign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, abs_of_neg ht, softThresh,
      max_eq_right (show t - 1 ≤ 0 by linarith)]; ring
  · simp [softThresh]
  · rw [Real.sign_of_pos ht, abs_of_pos ht, softThresh,
      max_eq_right (show -t - 1 ≤ 0 by linarith)]; ring

private lemma sin_two_mul_softThresh (t : ℝ) :
    Real.sin (2 * softThresh t) = Real.sin (2 * max (|t| - 1) 0) * Real.sign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [softThresh_eq_mul_sign, Real.sign_of_neg ht]
    have heq : 2 * (max (|t| - 1) 0 * -1) = -(2 * max (|t| - 1) 0) := by ring
    rw [heq, Real.sin_neg]; ring
  · simp [softThresh]
  · rw [softThresh_eq_mul_sign, Real.sign_of_pos ht, mul_one, mul_one]

private lemma sin_softThresh_sq (t : ℝ) :
    Real.sin (softThresh t) ^ 2 = Real.sin (max (|t| - 1) 0) ^ 2 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [softThresh_eq_mul_sign, Real.sign_of_neg ht, mul_neg_one, Real.sin_neg, neg_sq]
  · simp [softThresh]
  · rw [softThresh_eq_mul_sign, Real.sign_of_pos ht, mul_one]

private lemma comp_posPartAbsSubOne_eq {h : ℝ → ℝ} (hh0 : h 0 = 0) (t : ℝ) :
    h (max (|t| - 1) 0) = h (max (t - 1) 0) + h (max (-t - 1) 0) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, max_eq_right (show -t - 1 ≤ 0 by linarith), hh0, add_zero]
  · rw [abs_of_nonpos ht, max_eq_right (show t - 1 ≤ 0 by linarith), hh0, zero_add]

private lemma hasDerivAt_comp_posPart {h h' : ℝ → ℝ} (hh0 : h 0 = 0) (hh'0 : h' 0 = 0)
    (hd : ∀ u, HasDerivAt h (h' u) u) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ h (max s 0)) (h' (max t 0)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, hh'0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds ht] with s hs; simp [max_eq_right hs.le, hh0])
  · rw [max_self, hh'0, hasDerivAt_iff_tendsto_slope_zero]
    have hd0 := hasDerivAt_iff_tendsto_slope_zero.mp (hh'0 ▸ hd 0)
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd0 ε hε
    refine ⟨δ, hδ, fun s hs0 hsδ ↦ ?_⟩
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hs0) with hsn | hsp
    · simp [max_eq_right hsn.le, hh0, hε]
    · simpa [max_eq_left hsp.le] using hball hs0 hsδ
  · rw [max_eq_left ht.le]
    exact (hd t).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht] with s hs; simp [max_eq_left hs.le])

private lemma hasDerivAt_comp_posPartAbsSubOne {h h' : ℝ → ℝ} (hh0 : h 0 = 0) (hh'0 : h' 0 = 0)
    (hd : ∀ u, HasDerivAt h (h' u) u) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ h (max (|s| - 1) 0)) (h' (max (|t| - 1) 0) * Real.sign t) t := by
  have heq : (fun s : ℝ ↦ h (max (|s| - 1) 0)) =
      fun s : ℝ ↦ h (max (s - 1) 0) + h (max (-s - 1) 0) :=
    funext (comp_posPartAbsSubOne_eq hh0)
  have h1 : HasDerivAt (fun s : ℝ ↦ h (max (s - 1) 0)) (h' (max (t - 1) 0)) t := by
    simpa [Function.comp_def] using HasDerivAt.comp (h := fun s : ℝ ↦ s - 1) t
      (hasDerivAt_comp_posPart hh0 hh'0 hd (t - 1)) ((hasDerivAt_id t).sub_const 1)
  have h2 : HasDerivAt (fun s : ℝ ↦ h (max (-s - 1) 0)) (-(h' (max (-t - 1) 0))) t := by
    simpa [Function.comp_def, mul_neg, mul_one] using HasDerivAt.comp (h := fun s : ℝ ↦ -s - 1) t
      (hasDerivAt_comp_posPart hh0 hh'0 hd (-t - 1)) ((hasDerivAt_id t).neg.sub_const 1)
  rw [heq]; refine (h1.add h2).congr_deriv ?_
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, abs_of_neg ht, max_eq_right (show t - 1 ≤ 0 by linarith), hh'0]; ring
  · simp [hh'0]
  · rw [Real.sign_of_pos ht, abs_of_pos ht, max_eq_right (show -t - 1 ≤ 0 by linarith), hh'0]; ring

/-- Derivative of $s \mapsto \max(|s| - 1, 0)^2$ on `ℝ`, vanishing across $[-1, 1]$. -/
theorem hasDerivAt_posPartAbsSubOne_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max (|s| - 1) 0) ^ 2) (2 * max (|t| - 1) 0 * Real.sign t) t :=
  hasDerivAt_comp_posPartAbsSubOne (h := fun u ↦ u ^ 2) (h' := fun u ↦ 2 * u)
    (by norm_num) (by norm_num) (fun u ↦ by simpa using hasDerivAt_pow 2 u) t

/-- Derivative of $s \mapsto \sin^2(\max(|s| - 1, 0))$ on `ℝ`, vanishing across $[-1, 1]$. -/
theorem hasDerivAt_sin_posPartAbsSubOne_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (max (|s| - 1) 0) ^ 2)
      (Real.sin (2 * max (|t| - 1) 0) * Real.sign t) t :=
  hasDerivAt_comp_posPartAbsSubOne (h := fun u ↦ Real.sin u ^ 2) (h' := fun u ↦ Real.sin (2 * u))
    (by norm_num [Real.sin_zero]) (by norm_num [Real.sin_zero])
    (fun u ↦ ((Real.hasDerivAt_sin u).pow 2).congr_deriv
      (by rw [Real.sin_two_mul]; push_cast; ring)) t

private lemma contDiff_posPartAbsSubOne_sq :
    ContDiff ℝ 1 (fun s : ℝ ↦ (max (|s| - 1) 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPartAbsSubOne_sq t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s : ℝ ↦ (max (|s| - 1) 0) ^ 2) = fun t ↦ 2 * softThresh t := by
    ext t; rw [(hasDerivAt_posPartAbsSubOne_sq t).deriv, softThresh_eq_mul_sign]; ring
  rw [hderiv]; exact continuous_const.mul continuous_softThresh

private lemma contDiff_sin_posPartAbsSubOne_sq :
    ContDiff ℝ 1 (fun s : ℝ ↦ Real.sin (max (|s| - 1) 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_sin_posPartAbsSubOne_sq t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s : ℝ ↦ Real.sin (max (|s| - 1) 0) ^ 2) =
      fun t ↦ Real.sin (2 * softThresh t) := by
    ext t; rw [(hasDerivAt_sin_posPartAbsSubOne_sq t).deriv, sin_two_mul_softThresh]
  rw [hderiv]; exact Real.continuous_sin.comp (continuous_const.mul continuous_softThresh)

/-- Joint $C^1$ regularity of `sineTwoSidedPLFn`. -/
theorem contDiff_sineTwoSidedPLFn : ContDiff ℝ 1 sineTwoSidedPLFn := by
  let P := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hx : ContDiff ℝ 1 (fun p : P ↦ p.1 0) := p0.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ 1 (fun p : P ↦ p.2 0) := p0.contDiff.comp contDiff_snd
  have ha2 : ContDiff ℝ 1 (fun p : P ↦ (max (|p.1 0| - 1) 0) ^ 2) :=
    contDiff_posPartAbsSubOne_sq.comp hx
  have hb2 : ContDiff ℝ 1 (fun p : P ↦ (max (|p.2 0| - 1) 0) ^ 2) :=
    contDiff_posPartAbsSubOne_sq.comp hy
  have hsa : ContDiff ℝ 1 (fun p : P ↦ Real.sin (max (|p.1 0| - 1) 0) ^ 2) :=
    contDiff_sin_posPartAbsSubOne_sq.comp hx
  have hsb : ContDiff ℝ 1 (fun p : P ↦ Real.sin (max (|p.2 0| - 1) 0) ^ 2) :=
    contDiff_sin_posPartAbsSubOne_sq.comp hy
  exact ((ha2.add ((contDiff_const.mul hsb).mul hsa)).sub
    (contDiff_const.mul hb2)).sub (contDiff_const.mul hsb)

/-- Exact partial gradient `gradX sineTwoSidedPLFn x y` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem gradX_sineTwoSidedPLFn (x y : EuclideanSpace ℝ (Fin 1)) :
    gradX sineTwoSidedPLFn x y = WithLp.toLp 2 (fun _ : Fin 1 ↦
      (2 * max (|x 0| - 1) 0 +
        3 * Real.sin (2 * max (|x 0| - 1) 0) * Real.sin (max (|y 0| - 1) 0) ^ 2) *
        Real.sign (x 0)) := by
  let b := max (|y 0| - 1) 0
  have hd : HasDerivAt (fun s : ℝ ↦ (max (|s| - 1) 0) ^ 2 +
      3 * Real.sin b ^ 2 * Real.sin (max (|s| - 1) 0) ^ 2 - 4 * b ^ 2 - 10 * Real.sin b ^ 2)
      ((2 * max (|x 0| - 1) 0 + 3 * Real.sin (2 * max (|x 0| - 1) 0) * Real.sin b ^ 2) *
        Real.sign (x 0)) (x 0) :=
    ((((hasDerivAt_posPartAbsSubOne_sq (x 0)).add
      ((hasDerivAt_sin_posPartAbsSubOne_sq (x 0)).const_mul (3 * Real.sin b ^ 2))).sub_const
      (4 * b ^ 2)).sub_const (10 * Real.sin b ^ 2)).congr_deriv (by ring)
  rw [gradX_apply]; exact (hasGradientAt_fin1 hd).gradient

/-- Coordinate formula for `gradX sineTwoSidedPLFn x y`. -/
theorem gradX_sineTwoSidedPLFn_coord (x y : EuclideanSpace ℝ (Fin 1)) :
    (gradX sineTwoSidedPLFn x y) 0 =
      (2 * max (|x 0| - 1) 0 +
        3 * Real.sin (2 * max (|x 0| - 1) 0) * Real.sin (max (|y 0| - 1) 0) ^ 2) *
        Real.sign (x 0) := by
  rw [gradX_sineTwoSidedPLFn]

/-- Exact partial gradient `gradY sineTwoSidedPLFn x y` on `EuclideanSpace ℝ (Fin 1)`:
`(-8 b + 3 sin^2(a) sin(2b) - 10 sin(2b)) sign(y_0)`. -/
theorem gradY_sineTwoSidedPLFn (x y : EuclideanSpace ℝ (Fin 1)) :
    gradY sineTwoSidedPLFn x y = WithLp.toLp 2 (fun _ : Fin 1 ↦
      (-8 * max (|y 0| - 1) 0 +
        3 * Real.sin (max (|x 0| - 1) 0) ^ 2 * Real.sin (2 * max (|y 0| - 1) 0) -
        10 * Real.sin (2 * max (|y 0| - 1) 0)) * Real.sign (y 0)) := by
  let a := max (|x 0| - 1) 0
  have hd : HasDerivAt (fun s : ℝ ↦ a ^ 2 +
      3 * Real.sin (max (|s| - 1) 0) ^ 2 * Real.sin a ^ 2 -
      4 * (max (|s| - 1) 0) ^ 2 - 10 * Real.sin (max (|s| - 1) 0) ^ 2)
      ((-8 * max (|y 0| - 1) 0 + 3 * Real.sin a ^ 2 * Real.sin (2 * max (|y 0| - 1) 0) -
        10 * Real.sin (2 * max (|y 0| - 1) 0)) * Real.sign (y 0)) (y 0) :=
    ((((hasDerivAt_const (y 0) (a ^ 2)).add
      (((hasDerivAt_sin_posPartAbsSubOne_sq (y 0)).const_mul 3).mul_const
        (Real.sin a ^ 2))).sub
      ((hasDerivAt_posPartAbsSubOne_sq (y 0)).const_mul 4)).sub
      ((hasDerivAt_sin_posPartAbsSubOne_sq (y 0)).const_mul 10)).congr_deriv (by ring)
  rw [gradY_apply]; exact (hasGradientAt_fin1 hd).gradient

/-- Coordinate formula for `gradY sineTwoSidedPLFn x y`. -/
theorem gradY_sineTwoSidedPLFn_coord (x y : EuclideanSpace ℝ (Fin 1)) :
    (gradY sineTwoSidedPLFn x y) 0 =
      (-8 * max (|y 0| - 1) 0 +
        3 * Real.sin (max (|x 0| - 1) 0) ^ 2 * Real.sin (2 * max (|y 0| - 1) 0) -
        10 * Real.sin (2 * max (|y 0| - 1) 0)) * Real.sign (y 0) := by
  rw [gradY_sineTwoSidedPLFn]

/-- Squared norm of `gradX sineTwoSidedPLFn x y` (`(2a + 3 sin(2a) sin^2(b))^2`). -/
theorem norm_gradX_sineTwoSidedPLFn_sq (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖gradX sineTwoSidedPLFn x y‖ ^ 2 =
      (2 * max (|x 0| - 1) 0 +
        3 * Real.sin (2 * max (|x 0| - 1) 0) * Real.sin (max (|y 0| - 1) 0) ^ 2) ^ 2 := by
  rw [norm_fin1_eq, sq_abs, gradX_sineTwoSidedPLFn_coord]
  rcases eq_or_ne (x 0) 0 with hx0 | hx0
  · simp [hx0]
  · rcases Real.sign_apply_eq_of_ne_zero (x 0) hx0 with hs | hs <;> rw [hs] <;> ring

/-- Squared norm of `gradY sineTwoSidedPLFn x y`
(`(-8b + 3 sin^2(a) sin(2b) - 10 sin(2b))^2`). -/
theorem norm_gradY_sineTwoSidedPLFn_sq (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖gradY sineTwoSidedPLFn x y‖ ^ 2 =
      (-8 * max (|y 0| - 1) 0 +
        3 * Real.sin (max (|x 0| - 1) 0) ^ 2 * Real.sin (2 * max (|y 0| - 1) 0) -
        10 * Real.sin (2 * max (|y 0| - 1) 0)) ^ 2 := by
  rw [norm_fin1_eq, sq_abs, gradY_sineTwoSidedPLFn_coord]
  rcases eq_or_ne (y 0) 0 with hy0 | hy0
  · simp [hy0]
  · rcases Real.sign_apply_eq_of_ne_zero (y 0) hy0 with hs | hs <;> rw [hs] <;> ring

/-! ### Global Lipschitz continuity of partial gradients (`L = 28`) -/

private lemma abs_softThresh_sub_le (s t : ℝ) : |softThresh s - softThresh t| ≤ |s - t| := by
  have hclamp : ∀ u : ℝ, softThresh u = u - max (-1) (min 1 u) := fun u ↦ by
    rcases lt_trichotomy u (-1) with hu | rfl | hu
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), softThresh,
        max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · norm_num [softThresh]
    · rcases le_total u 1 with hu1 | hu1
      · rw [min_eq_right hu1, max_eq_right hu.le, softThresh,
          max_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [min_eq_left hu1, max_eq_right (by norm_num), softThresh,
          max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hmono : ∀ u v : ℝ, u ≤ v → 0 ≤ softThresh v - softThresh u ∧
      softThresh v - softThresh u ≤ v - u := fun u v huv ↦ by
    constructor
    · have h1 : max (u - 1) 0 ≤ max (v - 1) 0 := max_le_max_right 0 (by linarith)
      have h2 : max (-v - 1) 0 ≤ max (-u - 1) 0 := max_le_max_right 0 (by linarith)
      dsimp only [softThresh]; linarith
    · have hc : max (-1) (min 1 u) ≤ max (-1) (min 1 v) :=
        max_le_max_left (-1) (min_le_min_left 1 huv)
      rw [hclamp u, hclamp v]; linarith
  rcases le_total s t with hst | hts
  · rw [← abs_neg, neg_sub, abs_of_nonneg (hmono s t hst).1,
       ← abs_neg (s - t), neg_sub, abs_of_nonneg (by linarith)]
    exact (hmono s t hst).2
  · rw [abs_of_nonneg (hmono t s hts).1, abs_of_nonneg (by linarith)]
    exact (hmono t s hts).2

private lemma abs_sin_sq_sub_le (u v : ℝ) : |Real.sin u ^ 2 - Real.sin v ^ 2| ≤ |u - v| := by
  have hcos := lipschitzWith_iff_dist_le_mul.mp Real.lipschitzWith_cos (2 * v) (2 * u)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hcos
  rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub,
    show (1 / 2 - Real.cos (2 * u) / 2) - (1 / 2 - Real.cos (2 * v) / 2) =
      (Real.cos (2 * v) - Real.cos (2 * u)) / 2 by ring,
    abs_div, abs_two]
  have h2 : |2 * v - 2 * u| = 2 * |u - v| := by
    rw [show 2 * v - 2 * u = -(2 * (u - v)) by ring, abs_neg, abs_mul, abs_two]
  linarith

private lemma abs_sin_two_mul_sub_le (u v : ℝ) :
    |Real.sin (2 * u) - Real.sin (2 * v)| ≤ 2 * |u - v| := by
  have hsin := lipschitzWith_iff_dist_le_mul.mp Real.lipschitzWith_sin (2 * u) (2 * v)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hsin
  rwa [show 2 * u - 2 * v = 2 * (u - v) by ring, abs_mul, abs_two] at hsin

private lemma gradX_coord_eq_softThresh (x y : EuclideanSpace ℝ (Fin 1)) :
    (gradX sineTwoSidedPLFn x y) 0 =
      2 * softThresh (x 0) +
        3 * Real.sin (2 * softThresh (x 0)) * Real.sin (softThresh (y 0)) ^ 2 := by
  rw [gradX_sineTwoSidedPLFn_coord, sin_softThresh_sq, sin_two_mul_softThresh,
    softThresh_eq_mul_sign]; ring

private lemma gradY_coord_eq_softThresh (x y : EuclideanSpace ℝ (Fin 1)) :
    (gradY sineTwoSidedPLFn x y) 0 =
      -8 * softThresh (y 0) +
        (3 * Real.sin (softThresh (x 0)) ^ 2 - 10) * Real.sin (2 * softThresh (y 0)) := by
  rw [gradY_sineTwoSidedPLFn_coord, sin_softThresh_sq, sin_two_mul_softThresh,
    softThresh_eq_mul_sign]; ring

/-- Global $28$-Lipschitz continuity of $x \mapsto \nabla_y f(x, y)$ for `sineTwoSidedPLFn`. -/
theorem lipschitzWith_gradY_sineTwoSidedPLFn_left (y : EuclideanSpace ℝ (Fin 1)) :
    LipschitzWith 28 (fun x ↦ gradY sineTwoSidedPLFn x y) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x₁ x₂
  rw [dist_fin1_eq, dist_fin1_eq, gradY_coord_eq_softThresh, gradY_coord_eq_softThresh,
    NNReal.coe_ofNat]
  have hdiff : (-8 * softThresh (y 0) +
      (3 * Real.sin (softThresh (x₁ 0)) ^ 2 - 10) * Real.sin (2 * softThresh (y 0))) -
      (-8 * softThresh (y 0) +
        (3 * Real.sin (softThresh (x₂ 0)) ^ 2 - 10) * Real.sin (2 * softThresh (y 0))) =
      3 * (Real.sin (softThresh (x₁ 0)) ^ 2 - Real.sin (softThresh (x₂ 0)) ^ 2) *
        Real.sin (2 * softThresh (y 0)) := by ring
  rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h1 := abs_sin_sq_sub_le (softThresh (x₁ 0)) (softThresh (x₂ 0))
  have h2 := abs_softThresh_sub_le (x₁ 0) (x₂ 0)
  have h3 := Real.abs_sin_le_one (2 * softThresh (y 0))
  have hprod : |Real.sin (softThresh (x₁ 0)) ^ 2 - Real.sin (softThresh (x₂ 0)) ^ 2| *
      |Real.sin (2 * softThresh (y 0))| ≤ |x₁ 0 - x₂ 0| :=
    (mul_le_mul h1 h3 (abs_nonneg _) (abs_nonneg _)).trans (by linarith)
  linarith [abs_nonneg (x₁ 0 - x₂ 0)]

/-- Global $28$-Lipschitz continuity of $y \mapsto \nabla_x f(x, y)$ for `sineTwoSidedPLFn`. -/
theorem lipschitzWith_gradX_sineTwoSidedPLFn_right (x : EuclideanSpace ℝ (Fin 1)) :
    LipschitzWith 28 (fun y ↦ gradX sineTwoSidedPLFn x y) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro y₁ y₂
  rw [dist_fin1_eq, dist_fin1_eq, gradX_coord_eq_softThresh, gradX_coord_eq_softThresh,
    NNReal.coe_ofNat]
  have hdiff : (2 * softThresh (x 0) +
      3 * Real.sin (2 * softThresh (x 0)) * Real.sin (softThresh (y₁ 0)) ^ 2) -
      (2 * softThresh (x 0) +
        3 * Real.sin (2 * softThresh (x 0)) * Real.sin (softThresh (y₂ 0)) ^ 2) =
      3 * Real.sin (2 * softThresh (x 0)) *
        (Real.sin (softThresh (y₁ 0)) ^ 2 - Real.sin (softThresh (y₂ 0)) ^ 2) := by ring
  rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h1 := abs_sin_sq_sub_le (softThresh (y₁ 0)) (softThresh (y₂ 0))
  have h2 := abs_softThresh_sub_le (y₁ 0) (y₂ 0)
  have h3 := Real.abs_sin_le_one (2 * softThresh (x 0))
  have hprod : |Real.sin (2 * softThresh (x 0))| *
      |Real.sin (softThresh (y₁ 0)) ^ 2 - Real.sin (softThresh (y₂ 0)) ^ 2| ≤ |y₁ 0 - y₂ 0| :=
    (mul_le_mul h3 h1 (abs_nonneg _) zero_le_one).trans (by linarith)
  linarith [abs_nonneg (y₁ 0 - y₂ 0)]

/-- Global $28$-Lipschitz continuity of $x \mapsto \nabla_x f(x, y)$ for `sineTwoSidedPLFn`. -/
theorem lipschitzWith_gradX_sineTwoSidedPLFn_left (y : EuclideanSpace ℝ (Fin 1)) :
    LipschitzWith 28 (fun x ↦ gradX sineTwoSidedPLFn x y) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x₁ x₂
  rw [dist_fin1_eq, dist_fin1_eq, gradX_coord_eq_softThresh, gradX_coord_eq_softThresh,
    NNReal.coe_ofNat]
  have htri : |(2 * softThresh (x₁ 0) +
      3 * Real.sin (2 * softThresh (x₁ 0)) * Real.sin (softThresh (y 0)) ^ 2) -
      (2 * softThresh (x₂ 0) +
        3 * Real.sin (2 * softThresh (x₂ 0)) * Real.sin (softThresh (y 0)) ^ 2)| ≤
      2 * |softThresh (x₁ 0) - softThresh (x₂ 0)| +
        3 * |Real.sin (2 * softThresh (x₁ 0)) - Real.sin (2 * softThresh (x₂ 0))| *
          |Real.sin (softThresh (y 0)) ^ 2| := by
    have heq : (2 * softThresh (x₁ 0) +
        3 * Real.sin (2 * softThresh (x₁ 0)) * Real.sin (softThresh (y 0)) ^ 2) -
        (2 * softThresh (x₂ 0) +
          3 * Real.sin (2 * softThresh (x₂ 0)) * Real.sin (softThresh (y 0)) ^ 2) =
        2 * (softThresh (x₁ 0) - softThresh (x₂ 0)) +
          3 * (Real.sin (2 * softThresh (x₁ 0)) - Real.sin (2 * softThresh (x₂ 0))) *
            Real.sin (softThresh (y 0)) ^ 2 := by ring
    rw [heq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos zero_lt_two, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h1 := abs_softThresh_sub_le (x₁ 0) (x₂ 0)
  have h2 := abs_sin_two_mul_sub_le (softThresh (x₁ 0)) (softThresh (x₂ 0))
  have h3 : |Real.sin (softThresh (y 0)) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _
  have hprod : |Real.sin (2 * softThresh (x₁ 0)) - Real.sin (2 * softThresh (x₂ 0))| *
      |Real.sin (softThresh (y 0)) ^ 2| ≤ 2 * |x₁ 0 - x₂ 0| :=
    (mul_le_mul h2 h3 (abs_nonneg _) (by positivity)).trans (by linarith)
  linarith [abs_nonneg (x₁ 0 - x₂ 0)]

/-- Global $28$-Lipschitz continuity of $y \mapsto \nabla_y f(x, y)$ for `sineTwoSidedPLFn`
(matching the sharp constant $8 + 20 = 28$). -/
theorem lipschitzWith_gradY_sineTwoSidedPLFn_right (x : EuclideanSpace ℝ (Fin 1)) :
    LipschitzWith 28 (fun y ↦ gradY sineTwoSidedPLFn x y) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro y₁ y₂
  rw [dist_fin1_eq, dist_fin1_eq, gradY_coord_eq_softThresh, gradY_coord_eq_softThresh,
    NNReal.coe_ofNat]
  have htri : |(-8 * softThresh (y₁ 0) +
      (3 * Real.sin (softThresh (x 0)) ^ 2 - 10) * Real.sin (2 * softThresh (y₁ 0))) -
      (-8 * softThresh (y₂ 0) +
        (3 * Real.sin (softThresh (x 0)) ^ 2 - 10) * Real.sin (2 * softThresh (y₂ 0)))| ≤
      8 * |softThresh (y₁ 0) - softThresh (y₂ 0)| +
        |3 * Real.sin (softThresh (x 0)) ^ 2 - 10| *
          |Real.sin (2 * softThresh (y₁ 0)) - Real.sin (2 * softThresh (y₂ 0))| := by
    have heq : (-8 * softThresh (y₁ 0) +
        (3 * Real.sin (softThresh (x 0)) ^ 2 - 10) * Real.sin (2 * softThresh (y₁ 0))) -
        (-8 * softThresh (y₂ 0) +
          (3 * Real.sin (softThresh (x 0)) ^ 2 - 10) * Real.sin (2 * softThresh (y₂ 0))) =
        -(8 * (softThresh (y₁ 0) - softThresh (y₂ 0))) +
          (3 * Real.sin (softThresh (x 0)) ^ 2 - 10) *
            (Real.sin (2 * softThresh (y₁ 0)) - Real.sin (2 * softThresh (y₂ 0))) := by ring
    rw [heq]; refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_mul]
  have hc : |3 * Real.sin (softThresh (x 0)) ^ 2 - 10| ≤ 10 :=
    abs_le.mpr ⟨by linarith [sq_nonneg (Real.sin (softThresh (x 0)))],
      by linarith [Real.sin_sq_le_one (softThresh (x 0))]⟩
  have h1 := abs_softThresh_sub_le (y₁ 0) (y₂ 0)
  have h2 := abs_sin_two_mul_sub_le (softThresh (y₁ 0)) (softThresh (y₂ 0))
  have hprod : |3 * Real.sin (softThresh (x 0)) ^ 2 - 10| *
      |Real.sin (2 * softThresh (y₁ 0)) - Real.sin (2 * softThresh (y₂ 0))| ≤
      20 * |y₁ 0 - y₂ 0| :=
    (mul_le_mul hc h2 (abs_nonneg _) (by norm_num)).trans (by linarith)
  linarith

/-! ### Exact best-response sets, primal/dual objectives, and boundedness -/

/-- For every `y`, the minimizing best-response set of `sineTwoSidedPLFn` is $[-1, 1]$. -/
theorem bestResponseX_sineTwoSidedPLFn (y : EuclideanSpace ℝ (Fin 1)) :
    bestResponseX sineTwoSidedPLFn y = {x | x 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  ext x; rw [mem_bestResponseX_iff, Set.mem_ofPred_eq, Set.mem_Icc, ← abs_le]
  let b := max (|y 0| - 1) 0
  refine ⟨fun hx ↦ by_contra fun hgt ↦ ?_, fun hx z _ ↦ ?_⟩
  · have ha_pos : 0 < max (|x 0| - 1) 0 := lt_max_of_lt_left (by linarith [not_le.mp hgt])
    have hle := hx (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
    simp only [Set.mem_ofPred_eq, sineTwoSidedPLFn_apply, PiLp.zero_apply, abs_zero] at hle
    rw [max_eq_right (by norm_num : (0 : ℝ) - 1 ≤ 0), zero_pow two_ne_zero, Real.sin_zero,
      zero_pow two_ne_zero] at hle
    have hnn : 0 ≤ 3 * Real.sin b ^ 2 * Real.sin (max (|x 0| - 1) 0) ^ 2 := by positivity
    nlinarith [sq_pos_of_pos ha_pos]
  · simp only [Set.mem_ofPred_eq, sineTwoSidedPLFn_apply]
    rw [max_eq_right (show |x 0| - 1 ≤ 0 by linarith), zero_pow two_ne_zero, Real.sin_zero,
      zero_pow two_ne_zero, mul_zero, add_zero]
    have hnn1 : 0 ≤ (max (|z 0| - 1) 0) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ 3 * Real.sin b ^ 2 * Real.sin (max (|z 0| - 1) 0) ^ 2 := by positivity
    linarith

/-- For every `x`, the maximizing best-response set of `sineTwoSidedPLFn` is $[-1, 1]$. -/
theorem bestResponseY_sineTwoSidedPLFn (x : EuclideanSpace ℝ (Fin 1)) :
    bestResponseY sineTwoSidedPLFn x = {y | y 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  ext y; rw [mem_bestResponseY_iff, Set.mem_ofPred_eq, Set.mem_Icc, ← abs_le]
  let a := max (|x 0| - 1) 0
  have hc_pos : 0 ≤ 10 - 3 * Real.sin a ^ 2 := by linarith [Real.sin_sq_le_one a]
  refine ⟨fun hy ↦ by_contra fun hgt ↦ ?_, fun hy z _ ↦ ?_⟩
  · have hb_pos : 0 < max (|y 0| - 1) 0 := lt_max_of_lt_left (by linarith [not_le.mp hgt])
    have hle := hy (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
    simp only [Set.mem_ofPred_eq, sineTwoSidedPLFn_apply, PiLp.zero_apply, abs_zero] at hle
    rw [max_eq_right (by norm_num : (0 : ℝ) - 1 ≤ 0), zero_pow two_ne_zero, Real.sin_zero,
      zero_pow two_ne_zero] at hle
    have hnn : 0 ≤ (10 - 3 * Real.sin a ^ 2) * Real.sin (max (|y 0| - 1) 0) ^ 2 :=
      mul_nonneg hc_pos (sq_nonneg _)
    nlinarith [sq_pos_of_pos hb_pos]
  · simp only [Set.mem_ofPred_eq, sineTwoSidedPLFn_apply]
    rw [max_eq_right (show |y 0| - 1 ≤ 0 by linarith), zero_pow two_ne_zero, Real.sin_zero,
      zero_pow two_ne_zero]
    have hnn1 : 0 ≤ 4 * (max (|z 0| - 1) 0) ^ 2 := by positivity
    have hnn2 : 0 ≤ (10 - 3 * Real.sin a ^ 2) * Real.sin (max (|z 0| - 1) 0) ^ 2 :=
      mul_nonneg hc_pos (sq_nonneg _)
    linarith

/-- Closed-form dual objective `dualObj sineTwoSidedPLFn y = -4 b^2 - 10 sin^2(b)`. -/
theorem dualObj_sineTwoSidedPLFn (y : EuclideanSpace ℝ (Fin 1)) :
    dualObj sineTwoSidedPLFn y =
      -4 * (max (|y 0| - 1) 0) ^ 2 - 10 * Real.sin (max (|y 0| - 1) 0) ^ 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ bestResponseX sineTwoSidedPLFn y := by
    rw [bestResponseX_sineTwoSidedPLFn]; simp
  rw [dualObj_eq_of_mem_bestResponseX h0, sineTwoSidedPLFn_apply]; simp

/-- Closed-form primal objective `primalObj sineTwoSidedPLFn x = a^2`. -/
theorem primalObj_sineTwoSidedPLFn (x : EuclideanSpace ℝ (Fin 1)) :
    primalObj sineTwoSidedPLFn x = (max (|x 0| - 1) 0) ^ 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ bestResponseY sineTwoSidedPLFn x := by
    rw [bestResponseY_sineTwoSidedPLFn]; simp
  rw [primalObj_eq_of_mem_bestResponseY h0, sineTwoSidedPLFn_apply]; simp

/-- Boundedness of `bestResponseX sineTwoSidedPLFn y` for every `y`. -/
theorem isBounded_bestResponseX_sineTwoSidedPLFn (y : EuclideanSpace ℝ (Fin 1)) :
    Bornology.IsBounded (bestResponseX sineTwoSidedPLFn y) := by
  rw [bestResponseX_sineTwoSidedPLFn]
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset
    fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq, abs_le]; exact hz

/-- Boundedness of `bestResponseY sineTwoSidedPLFn x` for every `x`. -/
theorem isBounded_bestResponseY_sineTwoSidedPLFn (x : EuclideanSpace ℝ (Fin 1)) :
    Bornology.IsBounded (bestResponseY sineTwoSidedPLFn x) := by
  rw [bestResponseY_sineTwoSidedPLFn]
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset
    fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq, abs_le]; exact hz

/-! ### Trigonometric inequalities and two-sided PL verification -/

/-- Elementary trigonometric lower bound $\sin t \ge -t / 4$ for all $t \ge 0$. -/
theorem neg_div_four_le_sin {t : ℝ} (ht : 0 ≤ t) : -t / 4 ≤ Real.sin t := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rcases le_total t Real.pi with h1 | h1
  · linarith [Real.sin_nonneg_of_mem_Icc ⟨ht, h1⟩]
  · rcases le_total t (7 * Real.pi / 6) with h2 | h2
    · have hsin : Real.sin (t - Real.pi) ≤ 1 / 2 := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have heq : Real.sin t = -Real.sin (t - Real.pi) := by
        rw [← Real.sin_add_pi (t - Real.pi), sub_add_cancel]
      linarith
    · rcases le_total t 4 with h3 | h3
      · have hsqrt3 : Real.sqrt 3 / 2 ≤ 13 / 15 := by
          have hsq : Real.sqrt 3 ≤ 26 / 15 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 26 / 15)]
            exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        have hsin : Real.sin (t - Real.pi) ≤ Real.sqrt 3 / 2 := by
          rw [← Real.sin_pi_div_three]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        have heq : Real.sin t = -Real.sin (t - Real.pi) := by
          rw [← Real.sin_add_pi (t - Real.pi), sub_add_cancel]
        linarith
      · linarith [Real.neg_one_le_sin t]

/-- Elementary trigonometric lower bound $3 u + c \sin u \ge 0$ for all $u \ge 0$ and
$0 \le c \le 10$, underlying the $\nabla_y f$ Polyak–Łojasiewicz estimate. -/
theorem three_mul_add_mul_sin_nonneg {u c : ℝ} (hu : 0 ≤ u) (hc0 : 0 ≤ c) (hc10 : c ≤ 10) :
    0 ≤ 3 * u + c * Real.sin u := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rcases le_total u Real.pi with h1 | h1
  · exact add_nonneg (by positivity) (mul_nonneg hc0 (Real.sin_nonneg_of_mem_Icc ⟨hu, h1⟩))
  · rcases le_total u (7 * Real.pi / 6) with h2 | h2
    · have hsin : Real.sin (u - Real.pi) ≤ 1 / 2 := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have heq : Real.sin u = -Real.sin (u - Real.pi) := by
        rw [← Real.sin_add_pi (u - Real.pi), sub_add_cancel]
      have hcsin : -5 ≤ c * Real.sin u := by nlinarith
      linarith
    · have hcsin : -10 ≤ c * Real.sin u := by nlinarith [Real.neg_one_le_sin u]
      linarith

/-- Lower bound $2 a + 3 \sin(2 a) \sin^2(b) \ge a / 2$ for all $a \ge 0$ and $b \in \mathbb{R}$. -/
theorem half_le_two_mul_add_three_sin_two_mul {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    a / 2 ≤ 2 * a + 3 * Real.sin (2 * a) * Real.sin b ^ 2 := by
  have hsin := neg_div_four_le_sin (mul_nonneg zero_le_two ha)
  have h1 : 0 ≤ Real.sin (2 * a) + a / 2 := by linarith
  have h2 : 0 ≤ 1 - Real.sin b ^ 2 := by linarith [Real.sin_sq_le_one b]
  have hid : (2 * a + 3 * Real.sin (2 * a) * Real.sin b ^ 2) - a / 2 =
      3 * (Real.sin (2 * a) + a / 2) * Real.sin b ^ 2 + (3 * a / 2) * (1 - Real.sin b ^ 2) := by
    ring
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) h1) (sq_nonneg (Real.sin b)),
    mul_nonneg (by positivity : 0 ≤ 3 * a / 2) h2]

/-- Lower bound $\|\nabla_y f(x, y)\|^2 \ge 4 b^2$ for `sineTwoSidedPLFn` with the exact partial
gradient. -/
theorem four_mul_sq_le_norm_gradY_sineTwoSidedPLFn_sq (x y : EuclideanSpace ℝ (Fin 1)) :
    4 * (max (|y 0| - 1) 0) ^ 2 ≤ ‖gradY sineTwoSidedPLFn x y‖ ^ 2 := by
  let a := max (|x 0| - 1) 0
  let b := max (|y 0| - 1) 0
  have hb : 0 ≤ b := le_max_right _ _
  have htrig := three_mul_add_mul_sin_nonneg (u := 2 * b) (c := 10 - 3 * Real.sin a ^ 2)
    (mul_nonneg zero_le_two hb) (by linarith [Real.sin_sq_le_one a])
    (by linarith [sq_nonneg (Real.sin a)])
  have hlin : 2 * b ≤ 8 * b + (10 - 3 * Real.sin a ^ 2) * Real.sin (2 * b) := by linarith
  rw [norm_gradY_sineTwoSidedPLFn_sq]
  change 4 * b ^ 2 ≤ (-8 * b + 3 * Real.sin a ^ 2 * Real.sin (2 * b) - 10 * Real.sin (2 * b)) ^ 2
  nlinarith

/-- `sineTwoSidedPLFn` satisfies the global two-sided Polyak–Łojasiewicz condition with constants
$\mu_1 = 1 / 32$ and $\mu_2 = 1 / 7$. -/
theorem satisfiesTwoSidedPL_sineTwoSidedPLFn :
    SatisfiesTwoSidedPL sineTwoSidedPLFn (1 / 32) (1 / 7) := by
  rw [satisfiesTwoSidedPL_iff_grad]
  refine ⟨contDiff_sineTwoSidedPLFn, by norm_num, by norm_num, fun y ↦ ⟨?_, fun x ↦ ?_⟩,
    fun x ↦ ⟨?_, fun y ↦ ?_⟩⟩
  · exact ⟨0, by rw [bestResponseX_sineTwoSidedPLFn]; simp⟩
  · let a := max (|x 0| - 1) 0
    let b := max (|y 0| - 1) 0
    have ha : 0 ≤ a := le_max_right _ _
    have hsina_sq : Real.sin a ^ 2 ≤ a ^ 2 := by
      have habs := Real.abs_sin_le_abs (x := a)
      rw [abs_of_nonneg ha] at habs
      nlinarith [abs_nonneg (Real.sin a), sq_abs (Real.sin a)]
    have hval : sineTwoSidedPLFn (x, y) - dualObj sineTwoSidedPLFn y ≤ 4 * a ^ 2 := by
      rw [sineTwoSidedPLFn_apply, dualObj_sineTwoSidedPLFn]
      change (a ^ 2 + 3 * Real.sin b ^ 2 * Real.sin a ^ 2 - 4 * b ^ 2 - 10 * Real.sin b ^ 2) -
        (-4 * b ^ 2 - 10 * Real.sin b ^ 2) ≤ 4 * a ^ 2
      have hprod : Real.sin b ^ 2 * Real.sin a ^ 2 ≤ a ^ 2 :=
        (mul_le_mul (Real.sin_sq_le_one b) hsina_sq (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith
    have hgrad : a ^ 2 / 4 ≤ ‖gradX sineTwoSidedPLFn x y‖ ^ 2 := by
      rw [norm_gradX_sineTwoSidedPLFn_sq]
      have hlb := half_le_two_mul_add_three_sin_two_mul ha b
      nlinarith
    linarith
  · exact ⟨0, by rw [bestResponseY_sineTwoSidedPLFn]; simp⟩
  · let a := max (|x 0| - 1) 0
    let b := max (|y 0| - 1) 0
    have hb : 0 ≤ b := le_max_right _ _
    have hsinb_sq : Real.sin b ^ 2 ≤ b ^ 2 := by
      have habs := Real.abs_sin_le_abs (x := b)
      rw [abs_of_nonneg hb] at habs
      nlinarith [abs_nonneg (Real.sin b), sq_abs (Real.sin b)]
    have hval : primalObj sineTwoSidedPLFn x - sineTwoSidedPLFn (x, y) ≤ 14 * b ^ 2 := by
      rw [primalObj_sineTwoSidedPLFn, sineTwoSidedPLFn_apply]
      change a ^ 2 - (a ^ 2 + 3 * Real.sin b ^ 2 * Real.sin a ^ 2 - 4 * b ^ 2 -
        10 * Real.sin b ^ 2) ≤ 14 * b ^ 2
      have hnn : 0 ≤ 3 * Real.sin b ^ 2 * Real.sin a ^ 2 := by positivity
      linarith
    have hgrad := four_mul_sq_le_norm_gradY_sineTwoSidedPLFn_sq x y
    change 2 * (1 / 7) * (primalObj sineTwoSidedPLFn x - sineTwoSidedPLFn (x, y)) ≤
      ‖gradY sineTwoSidedPLFn x y‖ ^ 2
    linarith

/-! ### Nonconvexity, nonconcavity, and connected saddle/minimax/maximin sets -/

/-- `sineTwoSidedPLFn` is not slicewise convex in `x`. -/
theorem exists_not_convexOn_sineTwoSidedPLFn_fst :
    ∃ y : EuclideanSpace ℝ (Fin 1), ¬ ConvexOn ℝ Set.univ (fun x ↦ sineTwoSidedPLFn (x, y)) := by
  let y : EuclideanSpace ℝ (Fin 1) := vec1 (1 + Real.pi / 2)
  refine ⟨y, fun hconv ↦ ?_⟩
  let x₁ : EuclideanSpace ℝ (Fin 1) := vec1 1
  let x₂ : EuclideanSpace ℝ (Fin 1) := vec1 (1 + Real.pi)
  have hmid := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hmid_eq : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = vec1 (1 + Real.pi / 2) := by
    ext i; fin_cases i; simp [x₁, x₂, vec1]; ring
  have hb : max (|y 0| - 1) 0 = Real.pi / 2 := by
    change max (|1 + Real.pi / 2| - 1) 0 = Real.pi / 2
    rw [abs_of_pos (by linarith), add_sub_cancel_left, max_eq_left (by linarith)]
  have ha1 : max (|x₁ 0| - 1) 0 = 0 := by
    change max (|(1 : ℝ)| - 1) 0 = 0; norm_num
  have ha2 : max (|x₂ 0| - 1) 0 = Real.pi := by
    change max (|1 + Real.pi| - 1) 0 = Real.pi
    rw [abs_of_pos (by linarith), add_sub_cancel_left, max_eq_left hpi_pos.le]
  have ham : max (|(vec1 (1 + Real.pi / 2)) 0| - 1) 0 = Real.pi / 2 := hb
  rw [hmid_eq] at hmid
  simp only [smul_eq_mul, sineTwoSidedPLFn_apply, hb, ha1, ha2, ham, Real.sin_zero, Real.sin_pi,
    Real.sin_pi_div_two] at hmid
  nlinarith

/-- `sineTwoSidedPLFn` is not slicewise concave in `y`. -/
theorem exists_not_concaveOn_sineTwoSidedPLFn_snd :
    ∃ x : EuclideanSpace ℝ (Fin 1), ¬ ConcaveOn ℝ Set.univ (fun y ↦ sineTwoSidedPLFn (x, y)) := by
  refine ⟨0, fun hconc ↦ ?_⟩
  let y₁ : EuclideanSpace ℝ (Fin 1) := vec1 1
  let y₂ : EuclideanSpace ℝ (Fin 1) := vec1 (1 + Real.pi)
  have hmid := hconc.2 (Set.mem_univ y₁) (Set.mem_univ y₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hmid_eq : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ = vec1 (1 + Real.pi / 2) := by
    ext i; fin_cases i; simp [y₁, y₂, vec1]; ring
  have ha0 : max (|(0 : EuclideanSpace ℝ (Fin 1)) 0| - 1) 0 = 0 := by simp
  have hb1 : max (|y₁ 0| - 1) 0 = 0 := by
    change max (|(1 : ℝ)| - 1) 0 = 0; norm_num
  have hb2 : max (|y₂ 0| - 1) 0 = Real.pi := by
    change max (|1 + Real.pi| - 1) 0 = Real.pi
    rw [abs_of_pos (by linarith), add_sub_cancel_left, max_eq_left hpi_pos.le]
  have hbm : max (|(vec1 (1 + Real.pi / 2)) 0| - 1) 0 = Real.pi / 2 := by
    change max (|1 + Real.pi / 2| - 1) 0 = Real.pi / 2
    rw [abs_of_pos (by linarith), add_sub_cancel_left, max_eq_left (by linarith)]
  rw [hmid_eq] at hmid
  simp only [smul_eq_mul, sineTwoSidedPLFn_apply, ha0, hb1, hb2, hbm, Real.sin_zero, Real.sin_pi,
    Real.sin_pi_div_two] at hmid
  nlinarith

/-- `sineTwoSidedPLFn` satisfies the standing invex-incave minimax assumption. -/
theorem invexIncaveMinimax_sineTwoSidedPLFn : InvexIncaveMinimax sineTwoSidedPLFn :=
  satisfiesTwoSidedPL_sineTwoSidedPLFn.invexIncaveMinimax
    isBounded_bestResponseX_sineTwoSidedPLFn isBounded_bestResponseY_sineTwoSidedPLFn

/-- Primal optimal set $X = [-1, 1]$ for `sineTwoSidedPLFn`. -/
theorem primalOptSet_sineTwoSidedPLFn :
    primalOptSet sineTwoSidedPLFn = {x | x 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  ext x; rw [mem_primalOptSet_iff, Set.mem_ofPred_eq, Set.mem_Icc, ← abs_le]
  refine ⟨fun hx ↦ by_contra fun hgt ↦ ?_, fun hx z _ ↦ ?_⟩
  · have ha_pos : 0 < max (|x 0| - 1) 0 := lt_max_of_lt_left (by linarith [not_le.mp hgt])
    have hle := hx (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
    simp only [Set.mem_ofPred_eq, primalObj_sineTwoSidedPLFn, PiLp.zero_apply, abs_zero] at hle
    rw [max_eq_right (by norm_num : (0 : ℝ) - 1 ≤ 0)] at hle
    nlinarith [sq_pos_of_pos ha_pos]
  · simp only [Set.mem_ofPred_eq, primalObj_sineTwoSidedPLFn]
    rw [max_eq_right (show |x 0| - 1 ≤ 0 by linarith), zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Dual optimal set $Y = [-1, 1]$ for `sineTwoSidedPLFn`. -/
theorem dualOptSet_sineTwoSidedPLFn :
    dualOptSet sineTwoSidedPLFn = {y | y 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  ext y; rw [mem_dualOptSet_iff, Set.mem_ofPred_eq, Set.mem_Icc, ← abs_le]
  refine ⟨fun hy ↦ by_contra fun hgt ↦ ?_, fun hy z _ ↦ ?_⟩
  · have hb_pos : 0 < max (|y 0| - 1) 0 := lt_max_of_lt_left (by linarith [not_le.mp hgt])
    have hle := hy (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
    simp only [Set.mem_ofPred_eq, dualObj_sineTwoSidedPLFn, PiLp.zero_apply, abs_zero] at hle
    rw [max_eq_right (by norm_num : (0 : ℝ) - 1 ≤ 0), zero_pow two_ne_zero, Real.sin_zero,
      zero_pow two_ne_zero] at hle
    nlinarith [sq_pos_of_pos hb_pos, sq_nonneg (Real.sin (max (|y 0| - 1) 0))]
  · simp only [Set.mem_ofPred_eq, dualObj_sineTwoSidedPLFn]
    rw [max_eq_right (show |y 0| - 1 ≤ 0 by linarith), zero_pow two_ne_zero, Real.sin_zero,
      zero_pow two_ne_zero]
    nlinarith [sq_nonneg (max (|z 0| - 1) 0), sq_nonneg (Real.sin (max (|z 0| - 1) 0))]

/-- Application of `eq_and_isConnected_of_satisfiesTwoSidedPL` to `sineTwoSidedPLFn`:
$E = \underline{M} = \overline{M}$ and the saddle set $E$ is connected. -/
theorem saddleSet_eq_minimaxSet_eq_maximinSet_sineTwoSidedPLFn :
    saddleSet sineTwoSidedPLFn = minimaxSet sineTwoSidedPLFn ∧
      saddleSet sineTwoSidedPLFn = maximinSet sineTwoSidedPLFn ∧
      IsConnected (saddleSet sineTwoSidedPLFn) :=
  eq_and_isConnected_of_satisfiesTwoSidedPL satisfiesTwoSidedPL_sineTwoSidedPLFn
    isBounded_bestResponseX_sineTwoSidedPLFn isBounded_bestResponseY_sineTwoSidedPLFn
    (fun p _ ↦ ⟨28, Set.univ, Filter.univ_mem,
      (lipschitzWith_gradY_sineTwoSidedPLFn_left p.2).lipschitzOnWith⟩)
    (fun p _ ↦ ⟨28, Set.univ, Filter.univ_mem,
      (lipschitzWith_gradX_sineTwoSidedPLFn_right p.1).lipschitzOnWith⟩)

/-- Explicit characterization $E = [-1, 1] \times [-1, 1]$ of the saddle set of
`sineTwoSidedPLFn`. -/
theorem saddleSet_sineTwoSidedPLFn_eq :
    saddleSet sineTwoSidedPLFn =
      {p | p.1 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  rw [saddleSet_eq_minimaxSet_eq_maximinSet_sineTwoSidedPLFn.1]
  ext p
  rw [mem_minimaxSet_iff, isMinimaxPoint_iff, bestResponseY_sineTwoSidedPLFn,
    primalOptSet_sineTwoSidedPLFn]
  exact and_comm

/-- Explicit characterization $\underline{M} = [-1, 1] \times [-1, 1]$ of the minimax set of
`sineTwoSidedPLFn`. -/
theorem minimaxSet_sineTwoSidedPLFn_eq :
    minimaxSet sineTwoSidedPLFn =
      {p | p.1 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 0 ∈ Set.Icc (-1 : ℝ) 1} :=
  saddleSet_eq_minimaxSet_eq_maximinSet_sineTwoSidedPLFn.1 ▸ saddleSet_sineTwoSidedPLFn_eq

/-- Explicit characterization $\overline{M} = [-1, 1] \times [-1, 1]$ of the maximin set of
`sineTwoSidedPLFn`. -/
theorem maximinSet_sineTwoSidedPLFn_eq :
    maximinSet sineTwoSidedPLFn =
      {p | p.1 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 0 ∈ Set.Icc (-1 : ℝ) 1} :=
  saddleSet_eq_minimaxSet_eq_maximinSet_sineTwoSidedPLFn.2.1 ▸ saddleSet_sineTwoSidedPLFn_eq

/-- Connectedness of `saddleSet sineTwoSidedPLFn`. -/
theorem isConnected_saddleSet_sineTwoSidedPLFn : IsConnected (saddleSet sineTwoSidedPLFn) :=
  saddleSet_eq_minimaxSet_eq_maximinSet_sineTwoSidedPLFn.2.2

/-! ### Formalization notes on intermediate derivative formulas -/

/-- Discrepancy witness for alternative $\nabla_y f$ candidate expressions:
at $x_0 = 1 + \pi / 2$ and $y_0 = 2$ ($a = \pi / 2$, $b = 1$), the true partial derivative
`(gradY sineTwoSidedPLFn x y) 0` differs from `(-8b + 3 sin^2(a) cos(2b) - 10 sin(2b)) sign(y_0)`,
and at $x_0 = 0$, $y_0 = 1 + \pi / 4$ ($a = 0$, $b = \pi / 4$), the true squared norm
`‖gradY sineTwoSidedPLFn x' y'‖ ^ 2` differs from `(-8b + 3 sin^2(a) cos(2b) + 10 sin(2b)) ^ 2`. -/
theorem sineTwoSidedPLFn_gradY_formula_discrepancy :
    (let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 + Real.pi / 2)
     let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
     let a := max (|x 0| - 1) 0
     let b := max (|y 0| - 1) 0
     (gradY sineTwoSidedPLFn x y) 0 ≠
       (-8 * b + 3 * Real.sin a ^ 2 * Real.cos (2 * b) - 10 * Real.sin (2 * b)) *
         Real.sign (y 0)) ∧
    (let x' : EuclideanSpace ℝ (Fin 1) := 0
     let y' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 + Real.pi / 4)
     let a' := max (|x' 0| - 1) 0
     let b' := max (|y' 0| - 1) 0
     ‖gradY sineTwoSidedPLFn x' y'‖ ^ 2 ≠
       (-8 * b' + 3 * Real.sin a' ^ 2 * Real.cos (2 * b') + 10 * Real.sin (2 * b')) ^ 2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  constructor
  · dsimp only
    rw [gradY_sineTwoSidedPLFn_coord]
    have ha : max (|1 + Real.pi / 2| - 1) 0 = Real.pi / 2 := by
      rw [abs_of_pos (by linarith), add_sub_cancel_left, max_eq_left (by linarith)]
    have hb : max (|(2 : ℝ)| - 1) 0 = 1 := by norm_num
    have hs : Real.sign (2 : ℝ) = 1 := Real.sign_of_pos zero_lt_two
    change (-8 * max (|(2 : ℝ)| - 1) 0 +
        3 * Real.sin (max (|1 + Real.pi / 2| - 1) 0) ^ 2 * Real.sin (2 * max (|(2 : ℝ)| - 1) 0) -
        10 * Real.sin (2 * max (|(2 : ℝ)| - 1) 0)) * Real.sign (2 : ℝ) ≠
      (-8 * max (|(2 : ℝ)| - 1) 0 +
        3 * Real.sin (max (|1 + Real.pi / 2| - 1) 0) ^ 2 * Real.cos (2 * max (|(2 : ℝ)| - 1) 0) -
        10 * Real.sin (2 * max (|(2 : ℝ)| - 1) 0)) * Real.sign (2 : ℝ)
    rw [ha, hb, hs, Real.sin_pi_div_two]
    intro heq
    norm_num at heq
    have hsc : Real.sin 2 = Real.cos 2 := by linarith
    have hsin2 : 0 < Real.sin 2 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_two (by linarith [Real.pi_gt_three])
    linarith [Real.cos_two_neg]
  · dsimp only
    rw [norm_gradY_sineTwoSidedPLFn_sq]
    have ha' : max (|(0 : EuclideanSpace ℝ (Fin 1)) 0| - 1) 0 = 0 := by simp
    have hb' : max (|1 + Real.pi / 4| - 1) 0 = Real.pi / 4 := by
      rw [abs_of_pos (by linarith), add_sub_cancel_left, max_eq_left (by linarith)]
    change (-8 * max (|1 + Real.pi / 4| - 1) 0 +
        3 * Real.sin (max (|(0 : EuclideanSpace ℝ (Fin 1)) 0| - 1) 0) ^ 2 *
          Real.sin (2 * max (|1 + Real.pi / 4| - 1) 0) -
        10 * Real.sin (2 * max (|1 + Real.pi / 4| - 1) 0)) ^ 2 ≠
      (-8 * max (|1 + Real.pi / 4| - 1) 0 +
        3 * Real.sin (max (|(0 : EuclideanSpace ℝ (Fin 1)) 0| - 1) 0) ^ 2 *
          Real.cos (2 * max (|1 + Real.pi / 4| - 1) 0) +
        10 * Real.sin (2 * max (|1 + Real.pi / 4| - 1) 0)) ^ 2
    rw [ha', hb', Real.sin_zero, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
    intro heq
    nlinarith

/-- On $(1, \infty)$, the second partial derivative in `x` of `sineTwoSidedPLFn` equals
$2 + 6 \cos(2 a) \sin^2(b)$ (bounded in magnitude by $8 \le 28$), differing in magnitude from
$|2 + 6 \sin(2 a) \sin^2(b)|$ at $x_0 = 1 + \pi / 4$, $y_0 = 1 + \pi / 2$. -/
theorem sineTwoSidedPLFn_hessianXX_formula_discrepancy :
    (∀ t : ℝ, 1 < t → ∀ y : EuclideanSpace ℝ (Fin 1),
      HasDerivAt
        (fun s : ℝ ↦ (gradX sineTwoSidedPLFn (WithLp.toLp 2 (fun _ : Fin 1 ↦ s)) y) 0)
        (2 + 6 * Real.cos (2 * max (|t| - 1) 0) * Real.sin (max (|y 0| - 1) 0) ^ 2) t) ∧
    (let t : ℝ := 1 + Real.pi / 4
     let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 + Real.pi / 2)
     let a := max (|t| - 1) 0
     let b := max (|y 0| - 1) 0
     |deriv (fun s : ℝ ↦ (gradX sineTwoSidedPLFn (WithLp.toLp 2 (fun _ : Fin 1 ↦ s)) y) 0) t| ≠
       |2 + 6 * Real.sin (2 * a) * Real.sin b ^ 2|) := by
  have hhd : ∀ t : ℝ, 1 < t → ∀ y : EuclideanSpace ℝ (Fin 1),
      HasDerivAt
        (fun s : ℝ ↦ (gradX sineTwoSidedPLFn (WithLp.toLp 2 (fun _ : Fin 1 ↦ s)) y) 0)
        (2 + 6 * Real.cos (2 * max (|t| - 1) 0) * Real.sin (max (|y 0| - 1) 0) ^ 2) t := by
    intro t ht y
    let b := max (|y 0| - 1) 0
    have ha_t : max (|t| - 1) 0 = t - 1 := by
      rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * (s - 1) +
        3 * Real.sin (2 * (s - 1)) * Real.sin b ^ 2)
        (2 + 6 * Real.cos (2 * (t - 1)) * Real.sin b ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (s - 1)) 2 t := by
        simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * (s - 1))) (2 * Real.cos (2 * (t - 1))) t := by
        simpa [Function.comp_def, mul_comm] using
          HasDerivAt.comp (h := fun s : ℝ ↦ 2 * (s - 1)) t (Real.hasDerivAt_sin (2 * (t - 1)))
            (by simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2)
      exact (h1.add ((h2.const_mul 3).mul_const (Real.sin b ^ 2))).congr_deriv (by ring)
    rw [ha_t]
    refine hd_lin.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs_pos : 0 < s := by linarith [Set.mem_Ioi.mp hs]
    change (gradX sineTwoSidedPLFn (vec1 s) y) 0 =
      2 * (s - 1) + 3 * Real.sin (2 * (s - 1)) * Real.sin b ^ 2
    rw [gradX_sineTwoSidedPLFn_coord, vec1_apply, abs_of_pos hs_pos,
      max_eq_left (by linarith [Set.mem_Ioi.mp hs]), Real.sign_of_pos hs_pos, mul_one]
  refine ⟨hhd, ?_⟩
  dsimp only
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have ht1 : 1 < 1 + Real.pi / 4 := by linarith
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 + Real.pi / 2)
  rw [(hhd (1 + Real.pi / 4) ht1 y).deriv]
  have ha : max (|1 + Real.pi / 4| - 1) 0 = Real.pi / 4 := by
    rw [abs_of_pos (by linarith), add_sub_cancel_left, max_eq_left (by linarith)]
  have hb : max (|y 0| - 1) 0 = Real.pi / 2 := by
    change max (|1 + Real.pi / 2| - 1) 0 = Real.pi / 2
    rw [abs_of_pos (by linarith), add_sub_cancel_left, max_eq_left (by linarith)]
  rw [ha, hb, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  norm_num

end Papers.arxiv_2604_12045

end
