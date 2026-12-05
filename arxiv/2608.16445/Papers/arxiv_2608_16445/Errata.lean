module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanna Horbaczewska, Radosław Opoka,
   Łukasz Pawelec, "Dimension of the accumulation set of any hair for the exponential map",
   arXiv:2608.16445, https://arxiv.org/abs/2608.16445. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16445.EscapeSets
public import Papers.arxiv_2608_16445.EtaFourStep
public import Papers.arxiv_2608_16445.LeftToRightAndDistortion

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exposition Discrepancies and Counterexamples for `arXiv:2608.16445`

This module formalizes compiling counterexamples on genuine carriers for three exposition
discrepancies in `final.tex` (`arXiv:2608.16445`) together with
the properties of the repaired definitions:

1. **Connected-component sign partition (`final.tex`, Definition 3, lines 291--303)**:
   Definition 3 defines $E_k^{a_0, \ldots, a_{k-1}}(+)$ (resp. $(-)$) as the union of connected
   components $C$ of $E_k^{a_0, \ldots, a_{k-1}}(M)$ such that $\exp^{[p]}(C)$ lies in
   $\{\mathrm{Im}(w) \ge 0\}$ (resp. $\{\mathrm{Im}(w) < 0\}$), and asserts that their union is
   all of $E_k^{a_0, \ldots, a_{k-1}}(M)$. For $M = \exp^{[4]}(0)$, $k = 5$, and
   $\mathbf{a} = \mathbf{0}$, the point $-1$ lies in the interior of $E_5^{0,0,0,0,0}(M)$, so its
   connected component contains an open disk around $-1$ meeting both $\{\mathrm{Im}(w) > 0\}$ and
   $\{\mathrm{Im}(w) < 0\}$; hence `-1` lies in neither component-based half
   (`escapeBlockSignConnected`) and `escapeBlockSignConnected_union_ne` holds. Partitioning
   directly by the sign of $\mathrm{Im}(\exp^{[p]}(z))$ (`escapeBlockSign`) restores the partition
   (`escapeBlockSign_union`, `escapeBlockSign_disjoint`).

2. **Principal-logarithm branch cut on unbisected strip rectangles $R_l^0$
   (`final.tex`, lines 96, 155, and `\eqref{eq:R_diam_estimate}` at line 797)**:
   Because $P_0 = \{w \in \mathbb{C} : -\pi < \mathrm{Im}(w) \le \pi\}$ contains the negative real
   axis in its interior, an unbisected rectangle $R_l^0$ with $l < 0$ straddles the branch cut
   $(-\infty, 0)$ of the principal inverse branch `expBranch 0`. Points
   $w_{\pm} = -1/2 \pm (\pi - \varepsilon)i \in R_{-1}^0$ ($\varepsilon \in (0, \pi)$) have
   $\|w_+ - w_-\| = 2(\pi - \varepsilon) \to 0$ as $\varepsilon \to \pi^-$, while
   $\|\mathrm{expBranch}\,0\,w_+ - \mathrm{expBranch}\,0\,w_-\| > \pi$, so `expBranch 0` is
   neither continuous nor Lipschitz on $R_{-1}^0$. Bisecting $R_l^0$ along $\mathrm{Im}(w) = 0$
   into `halfStripRect l 0 upper` avoids $(-\infty, 0)$ and satisfies the lower-Lipschitz
   bound `norm_sub_le_of_mem_halfStripRect`.

3. **Half-plane containment clause in Lemma `\label{lem:eta^k}`
   (`final.tex`, lines 421--424)**:
   Lemma `\label{lem:eta^k}` asserts that for every $z \in \mathbb{C}$ with
   $-e^M \le \mathrm{Re}(z) < M$, there exists $j \in \{0, 1, 2\}$ satisfying both
   $|(\exp^{[\tau_M(z)+j]})'(z)| \ge \eta^{\tau_M(z)+j}$ and
   $\mathrm{Re}(\exp^{[\tau_M(z)+j]}(z)) \ge M$. For every $N_M \ge 12$ and
   $M = \exp^{[N_M]}(0)$, taking $z_0 = f_{0,\ldots,0}^{-(N_M+1)}(M + 1/10 + \pi i)$ gives
   an escaping orbit $z_0 \in \Lambda_{\mathbf{0}}^{\infty} \cap H_M^{\mathrm{mid}}$ with
   $\tau_M(z_0) = N_M + 1$, $|(\exp^{[\tau_M(z_0)]})'(z_0)| < \eta^{\tau_M(z_0)}$, and
   $\mathrm{Re}(\exp^{[\tau_M(z_0)+1]}(z_0)) < 0 <
   \mathrm{Re}(\exp^{[\tau_M(z_0)+2]}(z_0)) < 1 < M$,
   refuting the combined conclusion (`not_lem_eta_pow_literal`). In `EtaExpansion.lean`,
   `exists_norm_deriv_iterExp_ge_eta_pow` proves the derivative inequality for some $j \le 2$,
   and downstream coverings handle the overshoot case directly.
-/

public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology

/-! ### 1. Connected-Component Sign Partition (`final.tex`, Definition 3, lines 291--303) -/

private lemma ofReal_neg_mem_escapeBlockSet_five {x : ℝ} (hx : x < 0) :
    (x : ℂ) ∈ escapeBlockSet (iterRealExp 4 0) 5 zeroItinerary := by
  rw [mem_escapeBlockSet_iff, mem_openLeftHalfPlane_iff, Complex.ofReal_re]
  have hM_pos : 0 < iterRealExp 4 0 := iterRealExp_zero_pos 3
  refine ⟨by linarith, fun j hj ↦ ?_, ?_⟩
  · rw [zeroItinerary_apply, iterExp_ofReal, Set.mem_inter_iff, mem_strip_iff,
      mem_openLeftHalfPlane_iff, Complex.ofReal_im, Complex.ofReal_re]
    push_cast
    refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    cases j with
    | zero =>
      rw [iterRealExp_zero]
      linarith
    | succ m =>
      have hm_le : m + 1 ≤ 4 := by omega
      have h1 : Real.exp x < iterRealExp 1 0 := by
        rw [iterRealExp_succ, iterRealExp_zero]
        exact Real.exp_strictMono hx
      have h2 : iterRealExp (m + 1) x < iterRealExp (m + 1) 0 := by
        have hstep : iterRealExp m (Real.exp x) < iterRealExp m (iterRealExp 1 0) :=
          iterRealExp_strictMono m h1
        have heq1 : iterRealExp (m + 1) x = iterRealExp m (Real.exp x) := by
          rw [iterRealExp_add, iterRealExp_succ, iterRealExp_zero]
        have heq2 : iterRealExp (m + 1) 0 = iterRealExp m (iterRealExp 1 0) := by
          rw [iterRealExp_add]
        linarith
      have h3 : iterRealExp (m + 1) 0 ≤ iterRealExp 4 0 :=
        iterRealExp_zero_strictMono.monotone hm_le
      linarith
  · rw [iterExp_ofReal, mem_closedRightHalfPlane_iff, Complex.ofReal_re]
    have hgt : iterRealExp 4 0 < iterRealExp 4 (Real.exp x) :=
      iterRealExp_strictMono 4 (Real.exp_pos x)
    have h1 : iterRealExp 1 x = Real.exp x := by
      rw [iterRealExp_succ, iterRealExp_zero]
    have heq : iterRealExp 5 x = iterRealExp 4 (Real.exp x) := by
      rw [show (5 : ℕ) = 4 + 1 by norm_num, iterRealExp_add, h1]
    linarith

/-- For $M = \exp^{[4]}(0)$, $k = 5$, and $\mathbf{a} = \mathbf{0}$, the point $-1$ lies in
$E_5^{0,0,0,0,0}(M)$. -/
theorem neg_one_mem_escapeBlockSet_five :
    (-1 : ℂ) ∈ escapeBlockSet (iterRealExp 4 0) 5 zeroItinerary := by
  simpa using ofReal_neg_mem_escapeBlockSet_five (x := -1) (by norm_num)

/-- For $M = \exp^{[4]}(0)$, $k = 5$, and $\mathbf{a} = \mathbf{0}$, the point $-1$ lies in the
interior of $E_5^{0,0,0,0,0}(M)$. -/
theorem neg_one_mem_interior_escapeBlockSet_five :
    (-1 : ℂ) ∈ interior (escapeBlockSet (iterRealExp 4 0) 5 zeroItinerary) := by
  have hseg := escapeBlockSet_inter_negReal_segment
    (M := iterRealExp 4 0) (N_M := 4) rfl 5 zeroItinerary
    ⟨-1, neg_one_mem_escapeBlockSet_five, by simp, by norm_num⟩
  have h1 : ((-3 / 2 : ℝ) : ℂ) ∈ escapeBlockSet (iterRealExp 4 0) 5 zeroItinerary :=
    ofReal_neg_mem_escapeBlockSet_five (by norm_num)
  have h3 : ((-1 / 2 : ℝ) : ℂ) ∈ escapeBlockSet (iterRealExp 4 0) 5 zeroItinerary :=
    ofReal_neg_mem_escapeBlockSet_five (by norm_num)
  simpa using hseg.2.2 (-3 / 2) (-1) (-1 / 2) (by norm_num) (by norm_num) (by norm_num) h1 h3

/-- The point $-1$ belongs to neither $E_5^{0,0,0,0,0}(+)$ nor $E_5^{0,0,0,0,0}(-)$ under the
connected-component formula `escapeBlockSignConnected`. -/
theorem neg_one_not_mem_escapeBlockSignConnected (upper : Bool) :
    (-1 : ℂ) ∉ escapeBlockSignConnected (iterRealExp 4 0) 5 zeroItinerary upper := by
  intro hmem
  rw [escapeBlockSignConnected_def] at hmem
  have hex : ∃ p < 5, ∃ z ∈ escapeBlockSet (iterRealExp 4 0) 5 zeroItinerary,
      (iterExp p z).im = 0 ∧ (iterExp p z).re < 0 :=
    ⟨0, by norm_num, -1, neg_one_mem_escapeBlockSet_five, by simp, by norm_num⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)] at hmem
  simp only [Set.mem_ofPred_eq] at hmem
  have hp0 : hex.choose = 0 :=
    escapeBlockSet_inter_negReal_at_most_once (M := iterRealExp 4 0) (N_M := 4) rfl 5
      zeroItinerary hex.choose (by omega) 0 (by omega) hex.choose_spec.2
      ⟨-1, neg_one_mem_escapeBlockSet_five, by simp, by norm_num⟩
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (-1 : ℂ)
    neg_one_mem_interior_escapeBlockSet_five
  have hball_sub : Metric.ball (-1 : ℂ) r ⊆
      connectedComponentIn (escapeBlockSet (iterRealExp 4 0) 5 zeroItinerary) (-1) :=
    (convex_ball (-1 : ℂ) r).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hr) (hr_sub.trans interior_subset)
  let wPlus : ℂ := (-1 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I
  let wMinus : ℂ := (-1 : ℂ) - ((r / 2 : ℝ) : ℂ) * Complex.I
  have hwPlus_ball : wPlus ∈ Metric.ball (-1 : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : wPlus - (-1 : ℂ) = ((r / 2 : ℝ) : ℂ) * Complex.I := by ring
    rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hwMinus_ball : wMinus ∈ Metric.ball (-1 : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : wMinus - (-1 : ℂ) = -(((r / 2 : ℝ) : ℂ) * Complex.I) := by ring
    rw [hdiff, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  cases upper
  · have hsub := hmem.2 (hball_sub hwPlus_ball)
    simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, hp0, iterExp_zero] at hsub
    have him : wPlus.im = r / 2 := by simp [wPlus]
    linarith
  · have hsub := hmem.2 (hball_sub hwMinus_ball)
    simp only [↓reduceIte, Set.mem_ofPred_eq, hp0, iterExp_zero] at hsub
    have him : wMinus.im = -(r / 2) := by simp [wMinus]
    linarith

/-- **Counterexample to Definition 3 (`final.tex`, lines 291--303)**: for $M = \exp^{[4]}(0)$,
$k = 5$, and $\mathbf{a} = \mathbf{0}$, the union of the connected-component sign sets
$E_5^{0,0,0,0,0}(+) \cup E_5^{0,0,0,0,0}(-)$ does not equal $E_5^{0,0,0,0,0}$ because the
connected component of $-1$ crosses the negative real axis. -/
theorem escapeBlockSignConnected_union_ne :
    let M := iterRealExp 4 0
    escapeBlockSignConnected M 5 zeroItinerary true ∪
      escapeBlockSignConnected M 5 zeroItinerary false ≠
      escapeBlockSet M 5 zeroItinerary := by
  intro M h_eq
  have hmem : (-1 : ℂ) ∈ escapeBlockSignConnected M 5 zeroItinerary true ∪
      escapeBlockSignConnected M 5 zeroItinerary false := by
    rw [h_eq]
    exact neg_one_mem_escapeBlockSet_five
  rcases hmem with htrue | hfalse
  · exact neg_one_not_mem_escapeBlockSignConnected true htrue
  · exact neg_one_not_mem_escapeBlockSignConnected false hfalse

/-! ### 2. Branch-Cut Discontinuity on Unbisected Rectangles $R_l^0$ (`final.tex`, line 797) -/

/-- For every $l \in \mathbb{Z}$ and $\varepsilon \in (0, \pi)$, the symmetric points
$w_{\pm} = (l + 1/2) \pm (\pi - \varepsilon)i$ both lie in the unbisected rectangle $R_l^0$
(`stripRect l 0`) at distance $\|w_+ - w_-\| = 2(\pi - \varepsilon)$. -/
theorem mem_stripRect_zero_and_dist (l : ℤ) {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi) :
    let wPlus : ℂ := (((l : ℝ) + 1 / 2 : ℝ) : ℂ) + ((Real.pi - ε : ℝ) : ℂ) * Complex.I
    let wMinus : ℂ := (((l : ℝ) + 1 / 2 : ℝ) : ℂ) + ((-Real.pi + ε : ℝ) : ℂ) * Complex.I
    wPlus ∈ stripRect l 0 ∧ wMinus ∈ stripRect l 0 ∧
      ‖wPlus - wMinus‖ = 2 * (Real.pi - ε) := by
  intro wPlus wMinus
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mem_strip_iff]
    have him : wPlus.im = Real.pi - ε := by simp [wPlus]
    rw [him]
    push_cast
    constructor <;> linarith
  · have hre : wPlus.re = (l : ℝ) + 1 / 2 := by simp [wPlus]
    linarith
  · have hre : wPlus.re = (l : ℝ) + 1 / 2 := by simp [wPlus]
    linarith
  · rw [mem_strip_iff]
    have him : wMinus.im = -Real.pi + ε := by simp [wMinus]
    rw [him]
    push_cast
    constructor <;> linarith
  · have hre : wMinus.re = (l : ℝ) + 1 / 2 := by simp [wMinus]
    linarith
  · have hre : wMinus.re = (l : ℝ) + 1 / 2 := by simp [wMinus]
    linarith
  · have hdiff : wPlus - wMinus = ((2 * (Real.pi - ε) : ℝ) : ℂ) * Complex.I := by
      dsimp [wPlus, wMinus]
      push_cast
      ring
    rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by linarith)]

private lemma half_pi_lt_log_im_neg_half_plus {y : ℝ} (hy : 0 < y) :
    Real.pi / 2 < (Complex.log ((-1 / 2 : ℂ) + (y : ℂ) * Complex.I)).im ∧
      (Complex.log ((-1 / 2 : ℂ) + (y : ℂ) * Complex.I)).im < Real.pi := by
  set w : ℂ := (-1 / 2 : ℂ) + (y : ℂ) * Complex.I
  set θ : ℝ := (Complex.log w).im
  have hw_ne : w ≠ 0 := by
    intro h0
    have hre : w.re = 0 := congrArg Complex.re h0
    have hre' : w.re = -1 / 2 := by simp [w]
    linarith
  have hexp : Complex.exp (Complex.log w) = w := Complex.exp_log hw_ne
  have hre_eq : Real.exp (Complex.log w).re * Real.cos θ = -1 / 2 := by
    have h1 := congrArg Complex.re hexp
    rw [Complex.exp_re] at h1
    have h2 : w.re = -1 / 2 := by simp [w]
    linarith
  have him_eq : Real.exp (Complex.log w).re * Real.sin θ = y := by
    have h1 := congrArg Complex.im hexp
    rw [Complex.exp_im] at h1
    have h2 : w.im = y := by simp [w]
    linarith
  have hexp_pos : 0 < Real.exp (Complex.log w).re := Real.exp_pos _
  have hsin_pos : 0 < Real.sin θ := by
    by_contra hle
    push Not at hle
    have hprod : Real.exp (Complex.log w).re * Real.sin θ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hle
    linarith
  have hcos_neg : Real.cos θ < 0 := by
    by_contra hge
    push Not at hge
    have hprod : 0 ≤ Real.exp (Complex.log w).re * Real.cos θ :=
      mul_nonneg hexp_pos.le hge
    linarith
  have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_log_im w
  have hθ_le : θ ≤ Real.pi := Complex.log_im_le_pi w
  have hθ_lt_pi : θ < Real.pi := by
    refine lt_of_le_of_ne hθ_le fun heq ↦ ?_
    rw [heq, Real.sin_pi] at hsin_pos
    exact lt_irrefl 0 hsin_pos
  have hθ_pos : 0 < θ := by
    by_contra hle
    push Not at hle
    have hneg_sin : 0 ≤ Real.sin (-θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hneg_sin
    linarith
  have hpi2_lt : Real.pi / 2 < θ := by
    by_contra hle
    push Not at hle
    have hcos_nonneg : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
    linarith
  exact ⟨hpi2_lt, hθ_lt_pi⟩

private lemma log_im_lt_neg_half_pi_neg_half_sub {y : ℝ} (hy : 0 < y) :
    -Real.pi < (Complex.log ((-1 / 2 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)).im ∧
      (Complex.log ((-1 / 2 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)).im < -Real.pi / 2 := by
  set w : ℂ := (-1 / 2 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I
  set θ : ℝ := (Complex.log w).im
  have hw_ne : w ≠ 0 := by
    intro h0
    have hre : w.re = 0 := congrArg Complex.re h0
    have hre' : w.re = -1 / 2 := by simp [w]
    linarith
  have hexp : Complex.exp (Complex.log w) = w := Complex.exp_log hw_ne
  have hre_eq : Real.exp (Complex.log w).re * Real.cos θ = -1 / 2 := by
    have h1 := congrArg Complex.re hexp
    rw [Complex.exp_re] at h1
    have h2 : w.re = -1 / 2 := by simp [w]
    linarith
  have him_eq : Real.exp (Complex.log w).re * Real.sin θ = -y := by
    have h1 := congrArg Complex.im hexp
    rw [Complex.exp_im] at h1
    have h2 : w.im = -y := by simp [w]
    linarith
  have hexp_pos : 0 < Real.exp (Complex.log w).re := Real.exp_pos _
  have hsin_neg : Real.sin θ < 0 := by
    by_contra hge
    push Not at hge
    have hprod : 0 ≤ Real.exp (Complex.log w).re * Real.sin θ :=
      mul_nonneg hexp_pos.le hge
    linarith
  have hcos_neg : Real.cos θ < 0 := by
    by_contra hge
    push Not at hge
    have hprod : 0 ≤ Real.exp (Complex.log w).re * Real.cos θ :=
      mul_nonneg hexp_pos.le hge
    linarith
  have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_log_im w
  have hθ_le : θ ≤ Real.pi := Complex.log_im_le_pi w
  have hθ_neg : θ < 0 := by
    by_contra hge
    push Not at hge
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hge hθ_le
    linarith
  have hθ_lt_neg_pi2 : θ < -Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hcos_nonneg : 0 ≤ Real.cos (-θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [Real.cos_neg] at hcos_nonneg
    linarith
  exact ⟨hθ_gt, hθ_lt_neg_pi2⟩

/-- **Branch-cut jump across $R_{-1}^0$ (`final.tex`, lines 96, 155, 797)**: for every
$\varepsilon \in (0, \pi)$, the points $w_{\pm} = -1/2 \pm (\pi - \varepsilon)i \in R_{-1}^0$
satisfy $\|w_+ - w_-\| = 2(\pi - \varepsilon)$ (tending to $0$ as $\varepsilon \to \pi^-$),
whereas `(Complex.log w₊).im - (Complex.log w₋).im > Real.pi` and
`‖expBranch 0 w₊ - expBranch 0 w₋‖ > Real.pi`. -/
theorem branch_cut_jump_on_stripRect_neg_one {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi) :
    let wPlus : ℂ := (-1 / 2 : ℂ) + ((Real.pi - ε : ℝ) : ℂ) * Complex.I
    let wMinus : ℂ := (-1 / 2 : ℂ) + ((-Real.pi + ε : ℝ) : ℂ) * Complex.I
    wPlus ∈ stripRect (-1) 0 ∧ wMinus ∈ stripRect (-1) 0 ∧
      ‖wPlus - wMinus‖ = 2 * (Real.pi - ε) ∧
      Real.pi < (Complex.log wPlus).im - (Complex.log wMinus).im ∧
      Real.pi < ‖expBranch 0 wPlus - expBranch 0 wMinus‖ := by
  intro wPlus wMinus
  have hrect := mem_stripRect_zero_and_dist (-1) hε0 hεpi
  have hwPlus_eq :
      ((((-1 : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) + ((Real.pi - ε : ℝ) : ℂ) * Complex.I = wPlus := by
    dsimp [wPlus]
    norm_num
  have hwMinus_eq :
      ((((-1 : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) + ((-Real.pi + ε : ℝ) : ℂ) * Complex.I = wMinus := by
    dsimp [wMinus]
    norm_num
  rw [hwPlus_eq, hwMinus_eq] at hrect
  have hy : 0 < Real.pi - ε := sub_pos.mpr hεpi
  have hlog_plus : Real.pi / 2 < (Complex.log wPlus).im ∧ (Complex.log wPlus).im < Real.pi :=
    half_pi_lt_log_im_neg_half_plus hy
  have hlog_minus := log_im_lt_neg_half_pi_neg_half_sub hy
  have hwMinus_neg :
      (-1 / 2 : ℂ) + ((-(Real.pi - ε) : ℝ) : ℂ) * Complex.I = wMinus := by
    dsimp [wMinus]
    ring_nf
  rw [hwMinus_neg] at hlog_minus
  have him_gap : Real.pi < (Complex.log wPlus).im - (Complex.log wMinus).im := by
    linarith [hlog_plus.1, hlog_minus.2]
  have hnorm_gap : Real.pi < ‖expBranch 0 wPlus - expBranch 0 wMinus‖ := by
    have him_eq : (expBranch 0 wPlus - expBranch 0 wMinus).im =
        (Complex.log wPlus).im - (Complex.log wMinus).im := by
      simp [expBranch_def]
    have hle : (expBranch 0 wPlus - expBranch 0 wMinus).im ≤
        ‖expBranch 0 wPlus - expBranch 0 wMinus‖ :=
      Complex.im_le_norm _
    linarith
  exact ⟨hrect.1, hrect.2.1, hrect.2.2, him_gap, hnorm_gap⟩

/-- Consequently, `expBranch 0` admits no Lipschitz constant on the unbisected rectangle
$R_{-1}^0$ (`stripRect (-1) 0`), whereas bisecting into `halfStripRect` avoids the branch cut
and yields `norm_sub_le_of_mem_halfStripRect`. -/
theorem not_lipschitz_expBranch_zero_on_stripRect_neg_one (L : ℝ) :
    ∃ z₁ ∈ stripRect (-1) 0, ∃ z₂ ∈ stripRect (-1) 0,
      L * ‖z₁ - z₂‖ < ‖expBranch 0 z₁ - expBranch 0 z₂‖ := by
  let δ : ℝ := min (Real.pi / 2) (Real.pi / (2 * (max L 1)))
  have hL1 : 1 ≤ max L 1 := le_max_right L 1
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_pi : δ < Real.pi := by
    have h1 : δ ≤ Real.pi / 2 := min_le_left _ _
    linarith [Real.pi_pos]
  let ε : ℝ := Real.pi - δ
  have hε0 : 0 < ε := sub_pos.mpr hδ_lt_pi
  have hεpi : ε < Real.pi := by linarith
  have hj := branch_cut_jump_on_stripRect_neg_one hε0 hεpi
  refine ⟨_, hj.1, _, hj.2.1, ?_⟩
  have hdist : ‖((-1 / 2 : ℂ) + ((Real.pi - ε : ℝ) : ℂ) * Complex.I) -
      ((-1 / 2 : ℂ) + ((-Real.pi + ε : ℝ) : ℂ) * Complex.I)‖ = 2 * δ := by
    rw [hj.2.2.1]
    dsimp [ε]
    ring
  rw [hdist]
  have hL_le : L ≤ max L 1 := le_max_left L 1
  have hδ_le : δ ≤ Real.pi / (2 * max L 1) := min_le_right _ _
  have hmul : max L 1 * (2 * δ) ≤ Real.pi := by
    have hpos : 0 < 2 * max L 1 := by positivity
    have h1 : δ * (2 * max L 1) ≤ Real.pi := (le_div_iff₀ hpos).mp hδ_le
    linarith
  have hL_mul : L * (2 * δ) ≤ max L 1 * (2 * δ) :=
    mul_le_mul_of_nonneg_right hL_le (by positivity)
  linarith [hj.2.2.2.2]

/-- Contrast with the bisected half-rectangles `halfStripRect l 0 upper`: the lower half
`halfStripRect l 0 false` lies entirely inside `Complex.slitPlane` (avoiding $(-\infty, 0]$),
the upper half `halfStripRect l 0 true` stays in the closed upper half-plane
$\{z \in \mathbb{C} : 0 \le \mathrm{Im}(z)\}$, and every `halfStripRect l p upper` satisfies the
inverse-Lipschitz bound `norm_sub_le_of_mem_halfStripRect`. -/
theorem halfStripRect_zero_avoids_branch_cut (l : ℤ) :
    halfStripRect l 0 false ⊆ Complex.slitPlane ∧
      halfStripRect l 0 true ⊆ {z : ℂ | 0 ≤ z.im} := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mem_halfStripRect_iff] at hz
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero, zero_mul] at hz
    exact Complex.mem_slitPlane_iff.mpr (Or.inr hz.2.ne)
  · rw [mem_halfStripRect_iff] at hz
    simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul] at hz
    exact hz.2

/-! ### 3. Half-Plane Containment Clause in Lemma `\label{lem:eta^k}` (`final.tex`, line 421) -/

private lemma iterInvBranch_zero_succ_eq (n : ℕ) (w : ℂ) :
    iterInvBranch zeroItinerary (n + 1) w = expBranch 0 (iterInvBranch zeroItinerary n w) := by
  rfl

private lemma log_im_pos_lt_half_pi {ζ : ℂ} (hre : 0 < ζ.re) (him : 0 < ζ.im) :
    0 < (Complex.log ζ).im ∧ (Complex.log ζ).im < Real.pi / 2 := by
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0] at hre; simp at hre
  have hexp : Complex.exp (Complex.log ζ) = ζ := Complex.exp_log hζ_ne
  set θ : ℝ := (Complex.log ζ).im
  have hre_eq : Real.exp (Complex.log ζ).re * Real.cos θ = ζ.re := by
    have h1 := congrArg Complex.re hexp; rw [Complex.exp_re] at h1; exact h1
  have him_eq : Real.exp (Complex.log ζ).re * Real.sin θ = ζ.im := by
    have h1 := congrArg Complex.im hexp; rw [Complex.exp_im] at h1; exact h1
  have hexp_pos : 0 < Real.exp (Complex.log ζ).re := Real.exp_pos _
  have hcos_pos : 0 < Real.cos θ := by
    by_contra hle; push Not at hle
    exact absurd (mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hle) (by linarith)
  have hsin_pos : 0 < Real.sin θ := by
    by_contra hle; push Not at hle
    exact absurd (mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hle) (by linarith)
  have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_log_im ζ
  have hθ_le : θ ≤ Real.pi := Complex.log_im_le_pi ζ
  have hθ_pos : 0 < θ := by
    by_contra hle; push Not at hle
    have hsin_nonneg := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle) (by linarith)
    rw [Real.sin_neg] at hsin_nonneg; linarith
  have hθ_lt : θ < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hcos_le : Real.cos θ ≤ 0 := by
      rw [← Real.sin_pi_div_two_sub]
      have h1 : 0 ≤ Real.sin (θ - Real.pi / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi / 2) (by linarith) (by linarith)
      rw [show θ - Real.pi / 2 = -(Real.pi / 2 - θ) by ring, Real.sin_neg] at h1
      linarith
    linarith
  exact ⟨hθ_pos, hθ_lt⟩

private lemma iterRealExp_zero_nonneg : ∀ m : ℕ, 0 ≤ iterRealExp m 0
  | 0 => by simp
  | m + 1 => (iterRealExp_zero_pos m).le

private lemma iterRealExp_zero_pos_of_pos {m : ℕ} (hm : 1 ≤ m) : 0 < iterRealExp m 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact iterRealExp_zero_pos k

private lemma natCast_le_iterRealExp : ∀ k : ℕ, (k : ℝ) ≤ iterRealExp k 0
  | 0 => by simp
  | k + 1 => by
    rw [iterRealExp_succ]
    push_cast
    linarith [natCast_le_iterRealExp k, Real.add_one_le_exp (iterRealExp k 0)]

private lemma two_pow_pred_le_iterRealExp : ∀ r : ℕ, 1 ≤ r → (2 : ℝ) ^ (r - 1) ≤ iterRealExp r 0
  | 0, h => by omega
  | 1, _ => by simp [iterRealExp_succ, iterRealExp_zero]
  | 2, _ => by
    rw [show 2 - 1 = 1 by rfl, pow_one, iterRealExp_succ, iterRealExp_succ, iterRealExp_zero,
      Real.exp_zero]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  | 3, _ => by
    rw [show 3 - 1 = 2 by rfl]
    exact (by norm_num : (2 : ℝ) ^ 2 ≤ 15).trans fifteen_le_iterRealExp_three
  | r + 4, _ => by
    have ih := two_pow_pred_le_iterRealExp (r + 3) (by omega)
    rw [show r + 4 - 1 = (r + 3 - 1) + 1 by omega, pow_succ', iterRealExp_succ]
    have h15 : (15 : ℝ) ≤ iterRealExp (r + 3) 0 :=
      fifteen_le_iterRealExp_three.trans (iterRealExp_zero_strictMono.monotone (by omega))
    have hdecomp : Real.exp (iterRealExp (r + 3) 0) =
        Real.exp (iterRealExp (r + 3) 0 - 1) * Real.exp 1 := by rw [← Real.exp_add, sub_add_cancel]
    have hlin := Real.add_one_le_exp (iterRealExp (r + 3) 0 - 1)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [hdecomp]; nlinarith

private lemma revIterProd_pos {N_M d : ℕ} (hd : d ≤ N_M) :
    0 < ∏ j ∈ Finset.range d, iterRealExp (N_M - j) 0 := by
  refine Finset.prod_pos fun j hj ↦ ?_
  have hj_lt : j < d := Finset.mem_range.mp hj
  exact iterRealExp_zero_pos_of_pos (by omega)

private lemma norm_exp_pi_bound_33 :
    ‖((1 / 10 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I‖ ≤ 33 / 10 := by
  have hpi : Real.pi < 315 / 100 := by have := Real.pi_lt_d2; norm_num at this; linarith
  have hsq : ‖((1 / 10 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I‖ ^ 2 ≤ (33 / 10 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
      Complex.mul_im]
    nlinarith [Real.pi_pos]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by norm_num))

private lemma exp_small_le_one_add_twice {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + 2 * y := by
  have h := Real.abs_exp_sub_one_le (x := y) (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [abs_of_nonneg hy0] at h
  linarith [(abs_le.mp h).2]

/-- **Literal disproof of Lemma `\label{lem:eta^k}` (`final.tex`, lines 421--424)**: for every
$N_M \ge 12$ and $M = \exp^{[N_M]}(0)$, there exists a point $z_0 \in \Lambda_{\mathbf{0}}^{\infty}
\cap H_M^{\mathrm{mid}}$ (hence $-e^M \le \mathrm{Re}(z_0) < M$) with $\tau_M(z_0) = N_M + 1$ such
that $|(\exp^{[\tau_M(z_0)]})'(z_0)| < \eta^{\tau_M(z_0)}$ and for $j \in \{1, 2\}$,
$\mathrm{Re}(\exp^{[\tau_M(z_0)+j]}(z_0)) < M$, refuting the literal claim that some
$j \in \{0, 1, 2\}$ satisfies both $|(\exp^{[\tau_M(z)+j]})'(z)| \ge \eta^{\tau_M(z)+j}$ and
$\mathrm{Re}(\exp^{[\tau_M(z)+j]}(z)) \ge M$. -/
theorem not_lem_eta_pow_literal {N_M : ℕ} (hN_M : 12 ≤ N_M) :
    let M : ℝ := iterRealExp N_M 0
    ∃ z₀ ∈ itineraryEscapingSet zeroItinerary ∩ midStrip M,
      -Real.exp M ≤ z₀.re ∧ z₀.re < M ∧ escapeTime M z₀ = N_M + 1 ∧
      ¬ ∃ j : ℕ, j ≤ 2 ∧
        etaConst ^ (escapeTime M z₀ + j) ≤ ‖deriv (iterExp (escapeTime M z₀ + j)) z₀‖ ∧
        M ≤ (iterExp (escapeTime M z₀ + j) z₀).re := by
  intro M
  have hM_ge4 : iterRealExp 4 0 ≤ M := iterRealExp_zero_strictMono.monotone (by omega)
  have hM_big : (100000000 : ℝ) ≤ M := by
    have h4 : (10000 : ℝ) ≤ iterRealExp 4 0 := ten_thousand_le_iterRealExp_four
    have h5 : (100000000 : ℝ) ≤ iterRealExp 5 0 := by
      have hsq := sq_le_exp_of_one_le (by linarith : (1 : ℝ) ≤ iterRealExp 4 0)
      rw [← iterRealExp_succ] at hsq
      nlinarith
    exact h5.trans (iterRealExp_zero_strictMono.monotone (by omega))
  have hNM_pos : 0 < M := iterRealExp_zero_pos_of_pos (by omega)
  let w : ℂ := ((M + 1 / 10 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I
  have hw_slit : w ∈ slitPlaneAt (iterRealExp N_M 0) :=
    Or.inr (by simp [w, M])
  let z₀ : ℂ := iterInvBranch zeroItinerary (N_M + 1) w
  let u : ℕ → ℂ := fun r ↦ iterExp r z₀
  have hu_inv : ∀ r : ℕ, r ≤ N_M + 1 → u r = iterInvBranch zeroItinerary (N_M + 1 - r) w := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      have hr' : r ≤ N_M := by omega
      have hsub : N_M + 1 - r = (N_M - r) + 1 := by omega
      have hnext : N_M + 1 - (r + 1) = N_M - r := by omega
      have hslit_prev : iterInvBranch zeroItinerary (N_M - r) w ∈ Complex.slitPlane := by
        cases hnr : N_M - r with
        | zero => exact slitPlaneAt_subset_slitPlane hNM_pos.le hw_slit
        | succ m =>
          have hw_m : w ∈ slitPlaneAt (iterRealExp (m + 1) 0) :=
            slitPlaneAt_antitone (iterRealExp_zero_strictMono.monotone (by omega)) hw_slit
          exact iterInvBranch_mapsTo_slitPlane zeroItinerary (m + 1) hw_m
      have hsucc_eq : u (r + 1) = Complex.exp (u r) := iterExp_succ r z₀
      rw [hsucc_eq, ih (by omega), hsub, hnext, iterInvBranch_zero_succ_eq]
      simp only [expBranch_def, Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
      exact Complex.exp_log (Complex.slitPlane_ne_zero hslit_prev)
  have hu_log : ∀ r : ℕ, r ≤ N_M →
      u r = Complex.log (u (r + 1)) ∧ u (r + 1) ∈ Complex.slitPlane := by
    intro r hr
    have hsub : N_M + 1 - r = (N_M + 1 - (r + 1)) + 1 := by omega
    have hu_eq : u r = Complex.log (u (r + 1)) := by
      rw [hu_inv r (by omega), hu_inv (r + 1) (by omega), hsub, iterInvBranch_zero_succ_eq]
      simp [expBranch_def]
    refine ⟨hu_eq, ?_⟩
    cases hnr : N_M + 1 - (r + 1) with
    | zero =>
      rw [hu_inv (r + 1) (by omega), hnr, iterInvBranch_zero, id]
      exact slitPlaneAt_subset_slitPlane hNM_pos.le hw_slit
    | succ m =>
      rw [hu_inv (r + 1) (by omega), hnr]
      exact iterInvBranch_mapsTo_slitPlane zeroItinerary (m + 1)
        (slitPlaneAt_antitone (iterRealExp_zero_strictMono.monotone (by omega)) hw_slit)
  have hu_strip : ∀ r : ℕ, r ≤ N_M → u r ∈ strip 0 := by
    intro r hr
    have hs := expBranch_mem_strip (k := 0) (hu_log r hr).2
    simp only [expBranch_def, Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
      at hs
    rwa [← (hu_log r hr).1] at hs
  have hu_bounds : ∀ d : ℕ, d ≤ N_M - 1 →
      let r := N_M - d
      iterRealExp (r - 1) 0 < (u r).re ∧ 0 < (u r).im ∧ (u r).im < Real.pi / 2 := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hlog := (hu_log N_M le_rfl).1
      have hu_w : u (N_M + 1) = w := by rw [hu_inv (N_M + 1) le_rfl, Nat.sub_self]; rfl
      rw [hu_w] at hlog
      have hw_re : iterRealExp N_M 0 < w.re := by simp [w, M]
      have hw_im : 0 < w.im := by
        simp only [w, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
        exact Real.pi_pos
      have hw_norm : iterRealExp N_M 0 < ‖w‖ := by
        have hsq : w.re ^ 2 < ‖w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_pos_of_pos hw_im]
        nlinarith [hNM_pos, norm_nonneg w]
      have hre_gt : iterRealExp (N_M - 1) 0 < (u N_M).re := by
        rw [hlog, Complex.log_re]
        have h1 : N_M = (N_M - 1) + 1 := by omega
        rw [← Real.exp_lt_exp, Real.exp_log (lt_trans hNM_pos hw_norm)]
        have hlhs : Real.exp (iterRealExp (N_M - 1) 0) = iterRealExp N_M 0 := by
          conv_rhs => rw [h1, iterRealExp_succ]
        rw [hlhs]
        exact hw_norm
      have him := log_im_pos_lt_half_pi (lt_trans (by positivity) hw_re) hw_im
      rw [← hlog] at him
      exact ⟨hre_gt, him⟩
    | succ d ih =>
      intro hd
      obtain ⟨ih_re, ih_im0, _⟩ := ih (by omega)
      have hlog := (hu_log (N_M - (d + 1)) (by omega)).1
      rw [show N_M - (d + 1) + 1 = N_M - d by omega] at hlog
      have hpos_r : 0 ≤ iterRealExp (N_M - d - 1) 0 := iterRealExp_zero_nonneg _
      have hnorm : iterRealExp (N_M - d - 1) 0 < ‖u (N_M - d)‖ := by
        have hsq : (u (N_M - d)).re ^ 2 < ‖u (N_M - d)‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_pos_of_pos ih_im0]
        nlinarith [norm_nonneg (u (N_M - d))]
      have hre_gt : iterRealExp (N_M - (d + 1) - 1) 0 < (u (N_M - (d + 1))).re := by
        rw [hlog, Complex.log_re]
        have h1 : N_M - d - 1 = (N_M - (d + 1) - 1) + 1 := by omega
        have hpos_d1 : 0 < iterRealExp (N_M - d - 1) 0 :=
          iterRealExp_zero_pos_of_pos (by omega)
        rw [← Real.exp_lt_exp, Real.exp_log (lt_trans hpos_d1 hnorm)]
        have hlhs : Real.exp (iterRealExp (N_M - (d + 1) - 1) 0) =
            iterRealExp (N_M - d - 1) 0 := by
          conv_rhs => rw [h1, iterRealExp_succ]
        rw [hlhs]
        exact hnorm
      have hpos_re : 0 < (u (N_M - d)).re := by linarith
      have him := log_im_pos_lt_half_pi hpos_re ih_im0
      rw [← hlog] at him
      exact ⟨hre_gt, him⟩
  have hu_err : ∀ d : ℕ, d ≤ N_M →
      ‖u (N_M + 1 - d) - (iterRealExp (N_M - d) 0 : ℂ)‖ ≤
        (33 / 10 : ℝ) / ∏ j ∈ Finset.range d, iterRealExp (N_M - j) 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      have hu_w : u (N_M + 1) = w := by rw [hu_inv (N_M + 1) le_rfl, Nat.sub_self]; rfl
      simp only [Nat.sub_zero, Finset.range_zero, Finset.prod_empty, div_one, hu_w]
      have hsub : w - (M : ℂ) = ((1 / 10 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
        dsimp [w]; push_cast; ring
      rw [show (iterRealExp N_M 0 : ℂ) = (M : ℂ) from rfl, hsub]
      exact norm_exp_pi_bound_33
    | succ d ih =>
      intro hd
      have ih_d := ih (by omega)
      let k := N_M - d
      have hk1 : 1 ≤ k := by omega
      have hlog := (hu_log k (by omega)).1
      rw [show k + 1 = N_M + 1 - d by omega] at hlog
      have hlog_real : (iterRealExp (N_M - (d + 1)) 0 : ℂ) =
          Complex.log (iterRealExp k 0 : ℂ) := by
        have hk_eq : k = (N_M - (d + 1)) + 1 := by omega
        have hpos_r : 0 ≤ iterRealExp (N_M - (d + 1)) 0 := iterRealExp_zero_nonneg _
        rw [hk_eq, iterRealExp_succ, Complex.ofReal_exp, Complex.log_exp]
        · simp only [Complex.ofReal_im, Left.neg_neg_iff]; exact Real.pi_pos
        · simp only [Complex.ofReal_im]; exact Real.pi_pos.le
      have hu_re_ge : iterRealExp k 0 ≤ (u (N_M + 1 - d)).re := by
        rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
        · have hu_w : u (N_M + 1) = w := by rw [hu_inv (N_M + 1) le_rfl, Nat.sub_self]; rfl
          simp only [Nat.sub_zero] at ⊢; rw [hu_w]; simp [w, M, k]
        · have hbd' := hu_bounds (d - 1) (by omega)
          dsimp only at hbd'
          rw [show N_M - (d - 1) - 1 = k by omega, show N_M - (d - 1) = N_M + 1 - d by omega]
            at hbd'
          exact hbd'.1.le
      let S : Set ℂ := {ζ : ℂ | iterRealExp k 0 ≤ ζ.re}
      have hS_conv : Convex ℝ S := convex_halfSpace_ge Complex.reLm.isLinear _
      have hk_pos : 0 < iterRealExp k 0 := iterRealExp_zero_pos_of_pos hk1
      have hS_diff : ∀ ζ ∈ S, DifferentiableAt ℂ Complex.log ζ := fun ζ hζ ↦ by
        change iterRealExp k 0 ≤ ζ.re at hζ
        exact Complex.differentiableAt_log
          (Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le hk_pos hζ)))
      have hS_deriv : ∀ ζ ∈ S, ‖deriv Complex.log ζ‖ ≤ (iterRealExp k 0)⁻¹ := fun ζ hζ ↦ by
        change iterRealExp k 0 ≤ ζ.re at hζ
        have hsl : ζ ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le hk_pos hζ))
        rw [Complex.deriv_log hsl, norm_inv]
        exact inv_anti₀ hk_pos (hζ.trans (Complex.re_le_norm ζ))
      have hmvt := hS_conv.norm_image_sub_le_of_norm_deriv_le hS_diff hS_deriv
        (show ((iterRealExp k 0 : ℝ) : ℂ) ∈ S from by simp [S]) hu_re_ge
      rw [← hlog, ← hlog_real] at hmvt
      have hprod_eq : ∏ j ∈ Finset.range (d + 1), iterRealExp (N_M - j) 0 =
          (∏ j ∈ Finset.range d, iterRealExp (N_M - j) 0) * iterRealExp k 0 :=
        Finset.prod_range_succ _ d
      rw [show N_M + 1 - (d + 1) = k by omega, hprod_eq, div_mul_eq_div_mul_one_div,
        mul_comm _ (1 / iterRealExp k 0), one_div]
      exact hmvt.trans (mul_le_mul_of_nonneg_left ih_d (inv_nonneg.mpr hk_pos.le))
  have hD_ge_M : M ≤ ∏ j ∈ Finset.range N_M, iterRealExp (N_M - j) 0 := by
    have h1 : ∀ j ∈ Finset.range N_M, (1 : ℝ) ≤ iterRealExp (N_M - j) 0 := fun j hj ↦ by
      have hj_lt : j < N_M := Finset.mem_range.mp hj
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N_M - j ≠ 0)
      rw [hm, iterRealExp_succ]; exact Real.one_le_exp (self_le_iterRealExp 0 m)
    have hprod_eq : ∏ j ∈ Finset.range N_M, iterRealExp (N_M - j) 0 =
        (∏ j ∈ Finset.range (N_M - 1), iterRealExp (N_M - (j + 1)) 0) * M := by
      conv_lhs => arg 1; rw [show N_M = (N_M - 1) + 1 by omega]
      rw [Finset.prod_range_succ']
      simp only [Nat.sub_zero]; rfl
    rw [hprod_eq]
    have hprod_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.range (N_M - 1), iterRealExp (N_M - (j + 1)) 0 :=
      Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x) (fun a b ha hb ↦ by nlinarith) le_rfl
        fun j hj ↦ h1 (j + 1) (Finset.mem_range.mpr
          (by have hj_lt := Finset.mem_range.mp hj; omega))
    exact le_mul_of_one_le_left hNM_pos.le hprod_ge1
  have hu1_norm : ‖u 1‖ ≤ (33 / 10 : ℝ) / ∏ j ∈ Finset.range N_M, iterRealExp (N_M - j) 0 := by
    simpa [Nat.sub_self, iterRealExp_zero] using hu_err N_M le_rfl
  have hu1_lt : ‖u 1‖ < 1 / 10 := by
    have h1 : (33 / 10 : ℝ) / M < 1 / 10 := by rw [div_lt_iff₀ hNM_pos]; linarith
    exact hu1_norm.trans_lt ((div_le_div_of_nonneg_left (by norm_num) hNM_pos hD_ge_M).trans_lt h1)
  have hu1_ne : u 1 ≠ 0 := by
    intro h0; dsimp [u] at h0; rw [iterExp_succ, iterExp_zero] at h0
    exact Complex.exp_ne_zero z₀ h0
  have hz₀_neg : z₀.re < 0 := by
    have hexp_norm : Real.exp z₀.re = ‖u 1‖ := by rw [← Complex.norm_exp]; rfl
    rw [← Real.exp_lt_exp, hexp_norm, Real.exp_zero]; linarith
  have hprod_rev : ∏ j ∈ Finset.range N_M, iterRealExp (N_M - j) 0 =
      ∏ r ∈ Finset.range N_M, iterRealExp (r + 1) 0 := by
    have h := Finset.prod_range_reflect (fun r ↦ iterRealExp (r + 1) 0) N_M
    rw [← h]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_lt : j < N_M := Finset.mem_range.mp hj
    rw [show N_M - 1 - j + 1 = N_M - j by omega]
  have hgeom_half : ∀ m : ℕ, ∑ r ∈ Finset.range m, (1 / 2 : ℝ) ^ r ≤ 2 := fun m ↦ by
    have hsum := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) m
    rw [hsum, show ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m by ring]
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith
  have hstep_ratio : ∀ r ∈ Finset.range (N_M - 1),
      ‖u (r + 2)‖ / iterRealExp (r + 1) 0 ≤ Real.exp ((33 / 10 : ℝ) / (2 ^ r * M)) := by
    intro r hr
    have hr_lt : r < N_M - 1 := Finset.mem_range.mp hr
    have herr := hu_err (N_M - (r + 1)) (by omega)
    rw [show N_M + 1 - (N_M - (r + 1)) = r + 2 by omega,
      show N_M - (N_M - (r + 1)) = r + 1 by omega] at herr
    have hprod_ge_M : M ≤ ∏ j ∈ Finset.range (N_M - (r + 1)), iterRealExp (N_M - j) 0 := by
      have h1 : ∀ j ∈ Finset.range (N_M - (r + 1) - 1),
          (1 : ℝ) ≤ iterRealExp (N_M - (j + 1)) 0 := by
        intro j hj
        have hj_lt : j < N_M - (r + 1) - 1 := Finset.mem_range.mp hj
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N_M - (j + 1) ≠ 0)
        rw [hm, iterRealExp_succ]; exact Real.one_le_exp (self_le_iterRealExp 0 m)
      rw [show N_M - (r + 1) = (N_M - (r + 1) - 1) + 1 by omega, Finset.prod_range_succ']
      simp only [Nat.sub_zero]
      exact le_mul_of_one_le_left hNM_pos.le
        (Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x) (fun a b ha hb ↦ by nlinarith) le_rfl h1)
    have herr_M : ‖u (r + 2) - (iterRealExp (r + 1) 0 : ℂ)‖ ≤ (33 / 10 : ℝ) / M :=
      herr.trans (div_le_div_of_nonneg_left (by norm_num) hNM_pos hprod_ge_M)
    have hr_pos : 0 < iterRealExp (r + 1) 0 := iterRealExp_zero_pos r
    have h2r : (2 : ℝ) ^ r ≤ iterRealExp (r + 1) 0 := by
      simpa using two_pow_pred_le_iterRealExp (r + 1) (by omega)
    have htri : ‖u (r + 2)‖ ≤ iterRealExp (r + 1) 0 + (33 / 10 : ℝ) / M := by
      have h1 := norm_le_norm_add_norm_sub' (u (r + 2)) (iterRealExp (r + 1) 0 : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h1
      linarith
    have hdiv : ‖u (r + 2)‖ / iterRealExp (r + 1) 0 ≤
        1 + (33 / 10 : ℝ) / (2 ^ r * M) := by
      rw [div_le_iff₀ hr_pos]
      have h1 : ((33 / 10 : ℝ) / M) ≤ ((33 / 10 : ℝ) / (2 ^ r * M)) * iterRealExp (r + 1) 0 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have hmul : (33 / 10 : ℝ) * 2 ^ r ≤ (33 / 10 : ℝ) * iterRealExp (r + 1) 0 :=
          mul_le_mul_of_nonneg_left h2r (by norm_num)
        calc (33 / 10 : ℝ) / M * (2 ^ r * M) = (33 / 10 : ℝ) * 2 ^ r := by
              field_simp [hNM_pos.ne']
          _ ≤ (33 / 10 : ℝ) * iterRealExp (r + 1) 0 := hmul
      nlinarith
    exact hdiv.trans ((add_comm 1 _).le.trans (Real.add_one_le_exp _))
  have hprod_ratio : (∏ r ∈ Finset.range (N_M - 1), ‖u (r + 2)‖ / iterRealExp (r + 1) 0) ≤
      1 + 66 / (5 * M) := by
    have hprod_le : (∏ r ∈ Finset.range (N_M - 1), ‖u (r + 2)‖ / iterRealExp (r + 1) 0) ≤
        Real.exp (∑ r ∈ Finset.range (N_M - 1), (33 / 10 : ℝ) / (2 ^ r * M)) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀
        (fun r _ ↦ div_nonneg (norm_nonneg _) (iterRealExp_zero_pos r).le) hstep_ratio
    have hsum_le : ∑ r ∈ Finset.range (N_M - 1), (33 / 10 : ℝ) / (2 ^ r * M) ≤ 33 / (5 * M) := by
      have hrew : ∀ r : ℕ, (33 / 10 : ℝ) / (2 ^ r * M) = ((33 / 10 : ℝ) / M) * (1 / 2 : ℝ) ^ r := by
        intro r; simp only [div_eq_mul_inv, mul_inv, ← inv_pow]; ring
      simp_rw [hrew, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hgeom_half (N_M - 1)) (by positivity)).trans_eq (by ring)
    have hexp_le := exp_small_le_one_add_twice (y := 33 / (5 * M)) (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; linarith)
    exact hprod_le.trans ((Real.exp_le_exp.mpr hsum_le).trans (hexp_le.trans_eq (by ring)))
  have hw_ratio : ‖w‖ / M ≤ 1 + 33 / (10 * M) := by
    have h1 : ‖w‖ ≤ M + 33 / 10 := by
      have htri := norm_add_le (M : ℂ) (((1 / 10 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I)
      have hw_eq : w = (M : ℂ) + (((1 / 10 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I) := by
        dsimp [w]; push_cast; ring
      rw [← hw_eq, Complex.norm_real, Real.norm_of_nonneg hNM_pos.le] at htri
      linarith [norm_exp_pi_bound_33]
    rw [div_le_iff₀ hNM_pos]
    have : (33 / (10 * M)) * M = 33 / 10 := by field_simp [hNM_pos.ne']
    linarith
  have hderiv_lt : ‖deriv (iterExp (N_M + 1)) z₀‖ < etaConst ^ (N_M + 1) := by
    have hu_w : u (N_M + 1) = w := by rw [hu_inv (N_M + 1) le_rfl, Nat.sub_self]; rfl
    have hprod_split : ‖deriv (iterExp (N_M + 1)) z₀‖ =
        (‖u 1‖ * ∏ r ∈ Finset.range N_M, iterRealExp (r + 1) 0) *
          (∏ r ∈ Finset.range (N_M - 1), (‖u (r + 2)‖ / iterRealExp (r + 1) 0)) * (‖w‖ / M) := by
      rw [norm_deriv_iterExp_eq_prod]
      change ∏ r ∈ Finset.range (N_M + 1), ‖u (r + 1)‖ = _
      rw [Finset.prod_range_succ, hu_w]
      have hsplit_u : ∏ r ∈ Finset.range N_M, ‖u (r + 1)‖ =
          ‖u 1‖ * ∏ r ∈ Finset.range (N_M - 1), ‖u (r + 2)‖ := by
        conv_lhs => rw [show N_M = (N_M - 1) + 1 by omega, Finset.prod_range_succ']
        simp only [zero_add]
        rw [mul_comm]
      have hprod_N : ∏ r ∈ Finset.range N_M, iterRealExp (r + 1) 0 =
          (∏ r ∈ Finset.range (N_M - 1), iterRealExp (r + 1) 0) * M := by
        conv_lhs => rw [show N_M = (N_M - 1) + 1 by omega, Finset.prod_range_succ,
          show N_M - 1 + 1 = N_M by omega]
      have hdiv_prod : ∏ r ∈ Finset.range (N_M - 1), (‖u (r + 2)‖ / iterRealExp (r + 1) 0) =
          (∏ r ∈ Finset.range (N_M - 1), ‖u (r + 2)‖) /
            ∏ r ∈ Finset.range (N_M - 1), iterRealExp (r + 1) 0 :=
        Finset.prod_div_distrib (f := fun r ↦ ‖u (r + 2)‖) (g := fun r ↦ iterRealExp (r + 1) 0)
      have hden_ne : (∏ r ∈ Finset.range (N_M - 1), iterRealExp (r + 1) 0) ≠ 0 :=
        (Finset.prod_pos fun r _ ↦ iterRealExp_zero_pos r).ne'
      rw [hsplit_u, hprod_N, hdiv_prod]
      field_simp [hden_ne, hNM_pos.ne']
    rw [hprod_split]
    have hfirst : ‖u 1‖ * ∏ r ∈ Finset.range N_M, iterRealExp (r + 1) 0 ≤ 33 / 10 := by
      rw [← hprod_rev]
      exact (le_div_iff₀ (revIterProd_pos le_rfl)).mp hu1_norm
    have hsecond : (∏ r ∈ Finset.range (N_M - 1), ‖u (r + 2)‖ / iterRealExp (r + 1) 0) ≤
        1001 / 1000 := by
      have : 66 / (5 * M) ≤ 1 / 1000 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith [hprod_ratio]
    have hthird : ‖w‖ / M ≤ 1001 / 1000 := by
      have : 33 / (10 * M) ≤ 1 / 1000 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith [hw_ratio]
    have hp_pos2 : 0 ≤ ∏ r ∈ Finset.range (N_M - 1), ‖u (r + 2)‖ / iterRealExp (r + 1) 0 :=
      Finset.prod_nonneg fun r _ ↦ div_nonneg (norm_nonneg _) (iterRealExp_zero_pos r).le
    have hp_pos3 : 0 ≤ ‖w‖ / M := div_nonneg (norm_nonneg _) hNM_pos.le
    have hcomb : (‖u 1‖ * ∏ r ∈ Finset.range N_M, iterRealExp (r + 1) 0) *
        (∏ r ∈ Finset.range (N_M - 1), ‖u (r + 2)‖ / iterRealExp (r + 1) 0) * (‖w‖ / M) ≤
        (33 / 10 : ℝ) * (1001 / 1000) * (1001 / 1000) :=
      mul_le_mul (mul_le_mul hfirst hsecond hp_pos2 (by norm_num)) hthird hp_pos3 (by norm_num)
    have heta13 : (33 / 10 : ℝ) * (1001 / 1000) * (1001 / 1000) < etaConst ^ 13 := by
      rw [etaConst_def]; norm_num
    have heta_mono : etaConst ^ 13 ≤ etaConst ^ (N_M + 1) :=
      pow_le_pow_right₀ one_lt_etaConst.le (by omega)
    linarith
  have hlower_u1 : Real.exp (-M) < ‖u 1‖ := by
    have hgrow : ∀ d : ℕ, d ≤ N_M →
        ‖u (d + 1) - (iterRealExp d 0 : ℂ)‖ ≤
          (2 ^ d * ∏ j ∈ Finset.range d, iterRealExp (j + 1) 0) * ‖u 1‖ := by
      intro d
      induction d with
      | zero => simp [iterRealExp_zero]
      | succ d ih =>
        intro hd
        have ih_d := ih (by omega)
        have hsmall : ‖u (d + 1) - (iterRealExp d 0 : ℂ)‖ ≤ 1 / 10 := by
          rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
          · simpa [iterRealExp_zero] using hu1_lt.le
          · have herr_d0 := hu_err (N_M - d) (by omega)
            rw [show N_M + 1 - (N_M - d) = d + 1 by omega,
              show N_M - (N_M - d) = d by omega] at herr_d0
            have hM1 : M ≤ ∏ j ∈ Finset.range (N_M - d), iterRealExp (N_M - j) 0 := by
              have h1 : ∀ j ∈ Finset.range (N_M - d - 1),
                  (1 : ℝ) ≤ iterRealExp (N_M - (j + 1)) 0 := by
                intro j hj
                have hj_lt : j < N_M - d - 1 := Finset.mem_range.mp hj
                obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N_M - (j + 1) ≠ 0)
                rw [hm, iterRealExp_succ]; exact Real.one_le_exp (self_le_iterRealExp 0 m)
              rw [show N_M - d = (N_M - d - 1) + 1 by omega, Finset.prod_range_succ']
              simp only [Nat.sub_zero]
              exact le_mul_of_one_le_left hNM_pos.le
                (Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x) (fun a b ha hb ↦ by nlinarith) le_rfl
                  h1)
            have hdiv10 : (33 / 10 : ℝ) / M ≤ 1 / 10 := by rw [div_le_iff₀ hNM_pos]; linarith
            exact herr_d0.trans ((div_le_div_of_nonneg_left (by norm_num) hNM_pos hM1).trans hdiv10)
        have hdecomp : u (d + 2) - (iterRealExp (d + 1) 0 : ℂ) =
            ((iterRealExp (d + 1) 0 : ℝ) : ℂ) *
              (Complex.exp (u (d + 1) - (iterRealExp d 0 : ℂ)) - 1) := by
          have h1 : u (d + 2) = Complex.exp (u (d + 1)) := iterExp_succ (d + 1) z₀
          have h2 : ((iterRealExp (d + 1) 0 : ℝ) : ℂ) = Complex.exp (iterRealExp d 0 : ℂ) := by
            rw [iterRealExp_succ, Complex.ofReal_exp]
          rw [h1, h2, mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
        have hlip := norm_exp_sub_one_le_of_norm_le (by norm_num) hsmall
        have hexp_lt2 : Real.exp (1 / 10 : ℝ) ≤ 2 := by
          linarith [exp_small_le_one_add_twice (y := 1 / 10) (by norm_num) (by norm_num)]
        rw [hdecomp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (iterRealExp_zero_pos d).le]
        calc iterRealExp (d + 1) 0 * ‖Complex.exp (u (d + 1) - (iterRealExp d 0 : ℂ)) - 1‖
            ≤ iterRealExp (d + 1) 0 * (2 * ‖u (d + 1) - (iterRealExp d 0 : ℂ)‖) :=
              mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_right hexp_lt2
                (norm_nonneg _))) (iterRealExp_zero_pos d).le
          _ ≤ iterRealExp (d + 1) 0 *
                (2 * ((2 ^ d * ∏ j ∈ Finset.range d, iterRealExp (j + 1) 0) * ‖u 1‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih_d (by norm_num))
                (iterRealExp_zero_pos d).le
          _ = (2 ^ (d + 1) * ∏ j ∈ Finset.range (d + 1), iterRealExp (j + 1) 0) * ‖u 1‖ := by
              rw [Finset.prod_range_succ, pow_succ']; ring
    have hgN := hgrow N_M le_rfl
    have hu_w : u (N_M + 1) = w := by rw [hu_inv (N_M + 1) le_rfl, Nat.sub_self]; rfl
    rw [hu_w] at hgN
    have hpi_le_wm : Real.pi ≤ ‖w - (M : ℂ)‖ := by
      have h1 : (w - (M : ℂ)).im = Real.pi := by simp [w]
      exact h1 ▸ Complex.im_le_norm _
    have hprod_sq : (∏ j ∈ Finset.range N_M, iterRealExp (j + 1) 0) ≤ M ^ 2 :=
      prod_iterRealExp_le_sq (by omega)
    have h2_lt_M : (2 : ℝ) ^ N_M ≤ M := by
      have h1 : (2 : ℝ) ^ N_M ≤ Real.exp (N_M : ℝ) := by
        have hbase : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow := pow_le_pow_left₀ (by norm_num) hbase N_M
        rwa [← Real.exp_nat_mul, mul_one] at hpow
      exact h1.trans (exp_lt_iterRealExp_of_four_le (by omega)).le
    have hM3_lt_exp : M ^ 3 ≤ Real.exp M := by
      have hM4 : (M / 4 : ℝ) ≤ Real.exp (M / 4) := by linarith [Real.add_one_le_exp (M / 4)]
      have hpow4 := pow_le_pow_left₀ (by positivity) hM4 4
      have hexp4' : Real.exp (M / 4) ^ 4 = Real.exp M := by rw [← Real.exp_nat_mul]; ring_nf
      rw [hexp4'] at hpow4
      have hM34 : M ^ 3 ≤ (M / 4) ^ 4 := by
        have h1 : (M / 4) ^ 4 - M ^ 3 = M ^ 3 * (M - 256) / 256 := by ring
        have hM256 : 0 ≤ M - 256 := by linarith
        have hdiff_nn : 0 ≤ M ^ 3 * (M - 256) / 256 := by positivity
        linarith
      exact hM34.trans hpow4
    have hcoeff_lt : 2 ^ N_M * ∏ j ∈ Finset.range N_M, iterRealExp (j + 1) 0 ≤ Real.exp M := by
      have h1 : 2 ^ N_M * ∏ j ∈ Finset.range N_M, iterRealExp (j + 1) 0 ≤ M * M ^ 2 :=
        mul_le_mul h2_lt_M hprod_sq (Finset.prod_nonneg fun j _ ↦ (iterRealExp_zero_pos j).le)
          hNM_pos.le
      exact h1.trans (by linarith [show M * M ^ 2 = M ^ 3 by ring])
    have h3_lt_prod : 3 < Real.exp M * ‖u 1‖ := by
      have hpi3 := Real.pi_gt_three
      have hmul := mul_le_mul_of_nonneg_right hcoeff_lt (norm_nonneg (u 1))
      linarith
    rw [Real.exp_neg]
    exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos M)).mpr (by linarith)
  have hz₀_lo : -Real.exp M ≤ z₀.re := by
    have h1 : -M < z₀.re := by
      rw [← Real.exp_lt_exp]
      have hexp_norm : Real.exp z₀.re = ‖u 1‖ := by rw [← Complex.norm_exp]; rfl
      rwa [hexp_norm]
    have hM_exp : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
    linarith
  have hz₀_mid : z₀ ∈ midStrip M := by
    rw [mem_midStrip_iff, abs_lt]
    have h1 : -M < z₀.re := by
      rw [← Real.exp_lt_exp]
      have hexp_norm : Real.exp z₀.re = ‖u 1‖ := by rw [← Complex.norm_exp]; rfl
      rwa [hexp_norm]
    exact ⟨h1, by linarith⟩
  have htau_eq : escapeTime M z₀ = N_M + 1 := by
    have hu_w : u (N_M + 1) = w := by rw [hu_inv (N_M + 1) le_rfl, Nat.sub_self]; rfl
    have hmem_succ : iterExp (N_M + 1) z₀ ∈ closedRightHalfPlane M := by
      change (u (N_M + 1)).re ≥ M; rw [hu_w]; simp [w, M]
    refine le_antisymm (Nat.sInf_le hmem_succ) (le_csInf ⟨N_M + 1, hmem_succ⟩ fun m hm ↦ ?_)
    by_contra hlt; push Not at hlt
    change M ≤ (u m).re at hm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have : z₀.re < M := by linarith
      change M ≤ z₀.re at hm; linarith
    · have herr_m := hu_err (N_M + 1 - m) (by omega)
      rw [show N_M + 1 - (N_M + 1 - m) = m by omega,
        show N_M - (N_M + 1 - m) = m - 1 by omega] at herr_m
      have hden1 : (1 : ℝ) ≤ ∏ j ∈ Finset.range (N_M + 1 - m), iterRealExp (N_M - j) 0 := by
        refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x) (fun a b ha hb ↦ by nlinarith) le_rfl
          fun j hj ↦ ?_
        have hj_lt : j < N_M + 1 - m := Finset.mem_range.mp hj
        obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N_M - j ≠ 0)
        rw [hq, iterRealExp_succ]; exact Real.one_le_exp (self_le_iterRealExp 0 q)
      have hm_le : (u m).re ≤ iterRealExp (m - 1) 0 + 33 / 10 := by
        have h1 := (Complex.re_le_norm (u m - (iterRealExp (m - 1) 0 : ℂ))).trans
          (herr_m.trans (div_le_self (by norm_num) hden1))
        simp only [Complex.sub_re, Complex.ofReal_re] at h1
        linarith
      have hf_prev : iterRealExp (m - 1) 0 ≤ iterRealExp (N_M - 1) 0 := by
        rcases eq_or_lt_of_le (by omega : m - 1 ≤ N_M - 1) with heq | hlt'
        · rw [heq]
        · exact (iterRealExp_zero_strictMono hlt').le
      have hM_gap : iterRealExp (N_M - 1) 0 + 10 ≤ M := by
        have hNM_eq : N_M = (N_M - 1) + 1 := by omega
        have hge : (10000 : ℝ) ≤ iterRealExp (N_M - 1) 0 :=
          ten_thousand_le_iterRealExp_four.trans (iterRealExp_zero_strictMono.monotone (by omega))
        have hsq := sq_le_exp_of_one_le (by linarith : (1 : ℝ) ≤ iterRealExp (N_M - 1) 0)
        have hM_sq : (iterRealExp (N_M - 1) 0) ^ 2 ≤ M := by
          conv_rhs => rw [show M = iterRealExp N_M 0 from rfl, hNM_eq, iterRealExp_succ]
          exact hsq
        nlinarith
      linarith
  have hu_after1 : u (N_M + 2) = ((-Real.exp (M + 1 / 10) : ℝ) : ℂ) := by
    have hu_w : u (N_M + 1) = w := by rw [hu_inv (N_M + 1) le_rfl, Nat.sub_self]; rfl
    dsimp [u]
    rw [iterExp_succ]
    change Complex.exp (u (N_M + 1)) = _
    rw [hu_w]; dsimp [w]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_mul_I]
    push_cast; ring
  let x₂ : ℝ := Real.exp (-Real.exp (M + 1 / 10))
  have hx₂_pos : 0 < x₂ := Real.exp_pos _
  have hx₂_lt1 : x₂ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))
  have hu_after : ∀ k : ℕ, u (N_M + 3 + k) = ((iterRealExp k x₂ : ℝ) : ℂ) := by
    intro k
    induction k with
    | zero =>
      rw [add_zero, show N_M + 3 = (N_M + 2) + 1 by omega]
      dsimp [u]
      rw [iterExp_succ]
      change Complex.exp (u (N_M + 2)) = _
      rw [hu_after1, ← Complex.ofReal_exp]
    | succ k ih =>
      rw [show N_M + 3 + (k + 1) = (N_M + 3 + k) + 1 by omega]
      dsimp [u]
      rw [iterExp_succ]
      change Complex.exp (u (N_M + 3 + k)) = _
      rw [ih, ← Complex.ofReal_exp, iterRealExp_succ]
  have hz₀_it : z₀ ∈ itineraryEscapingSet zeroItinerary := by
    refine ⟨fun n ↦ ?_, ?_⟩
    · rw [zeroItinerary_apply]
      rcases le_or_gt n N_M with hn | hn
      · exact hu_strip n hn
      · rcases eq_or_lt_of_le (by omega : N_M + 1 ≤ n) with rfl | hn2
        · have hu_w : u (N_M + 1) = w := by rw [hu_inv (N_M + 1) le_rfl, Nat.sub_self]; rfl
          change u (N_M + 1) ∈ strip 0
          rw [hu_w, mem_strip_iff]; simp [w, Real.pi_pos]
        · rcases eq_or_lt_of_le (by omega : N_M + 2 ≤ n) with rfl | hn3
          · change u (N_M + 2) ∈ strip 0
            rw [hu_after1, mem_strip_iff, Complex.ofReal_im]; push_cast
            constructor <;> linarith [Real.pi_pos]
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : N_M + 3 ≤ n)
            rw [add_comm k (N_M + 3)]
            change u (N_M + 3 + k) ∈ strip 0
            rw [hu_after k, mem_strip_iff, Complex.ofReal_im]; push_cast
            constructor <;> linarith [Real.pi_pos]
    · have hmono_tail : ∀ k : ℕ, iterRealExp k 0 ≤ ‖iterExp (k + (N_M + 3)) z₀‖ := by
        intro k
        rw [add_comm k (N_M + 3)]
        change iterRealExp k 0 ≤ ‖u (N_M + 3 + k)‖
        rw [hu_after k, Complex.norm_real, Real.norm_of_nonneg
          ((iterRealExp_mono k hx₂_pos.le).trans' (iterRealExp_zero_nonneg k))]
        exact iterRealExp_mono k hx₂_pos.le
      have htend : Filter.Tendsto (fun k : ℕ ↦ iterRealExp k 0) Filter.atTop Filter.atTop :=
        tendsto_atTop_mono natCast_le_iterRealExp tendsto_natCast_atTop_atTop
      rw [← Filter.tendsto_add_atTop_iff_nat (N_M + 3)]
      exact tendsto_atTop_mono hmono_tail htend
  refine ⟨z₀, ⟨hz₀_it, hz₀_mid⟩, hz₀_lo, (abs_lt.mp hz₀_mid).2, htau_eq, ?_⟩
  rintro ⟨j, hj2, hderiv_j, hre_j⟩
  rw [htau_eq] at hderiv_j hre_j
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · linarith
  · have hcases : j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl
    · rw [show N_M + 1 + 1 = N_M + 2 by omega] at hre_j
      change M ≤ (u (N_M + 2)).re at hre_j
      rw [hu_after1, Complex.ofReal_re] at hre_j
      linarith [Real.exp_pos (M + 1 / 10)]
    · rw [show N_M + 1 + 2 = N_M + 3 + 0 by omega] at hre_j
      change M ≤ (u (N_M + 3 + 0)).re at hre_j
      rw [hu_after 0, iterRealExp_zero, Complex.ofReal_re] at hre_j
      linarith

end Papers.arxiv_2608_16445
