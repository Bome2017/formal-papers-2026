module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chu-hee Cho, Jin Bong Lee, Chan Woo Yang,
   "Sharp $L^2$ Estimates for $(2+1)$-dimensional oscillatory integral operators with
   homogeneous binomial phases", arXiv:2608.08683, https://arxiv.org/abs/2608.08683. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.PhongStein.Basic
public import Papers.arxiv_2608_08683.DyadicLocalization

import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Oscillatory Dyadic Bound via One-Dimensional Phong--Stein Slicing

This module splits each dyadically localized cutoff $\varphi_j$ into its smooth positive and
negative half-line pieces $\varphi_j^+$, $\varphi_j^-$, proves Fubini/$L^2$ slicing reductions from
$(2+1)$-dimensional binomial oscillatory integral operators to $(1+1)$-dimensional Phong--Stein
operators, verifies all hypotheses of `MeasureTheory.phongStein_L2_bound` on each quadrant
rectangle, and establishes Lemma 3 (`\label{lem:osc}`):
\[
  \|T_\lambda^{\ell,m,n}\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)}
  \le C\,\min\{B_{\ell,m,n},\,C_{\ell,m,n}\}.
\]

## Main declarations

* `Papers.arxiv_2608_08683.dyadicPhiPos`, `Papers.arxiv_2608_08683.dyadicPhiNeg`: smooth
  sign-split Littlewood--Paley cutoffs supported in $[2^{j-1}, 2^{j+1}]$ and
  $[-2^{j+1}, -2^{j-1}]$, respectively.
* `Papers.arxiv_2608_08683.dyadicPhi_eq_add_pos_neg`,
  `Papers.arxiv_2608_08683.contDiff_dyadicPhiPos`,
  `Papers.arxiv_2608_08683.contDiff_dyadicPhiNeg`,
  `Papers.arxiv_2608_08683.tsupport_dyadicPhiPos_subset`,
  `Papers.arxiv_2608_08683.tsupport_dyadicPhiNeg_subset`,
  `Papers.arxiv_2608_08683.exists_norm_iteratedDeriv_dyadicPhiPos_le`,
  `Papers.arxiv_2608_08683.exists_norm_iteratedDeriv_dyadicPhiNeg_le`: smoothness,
  half-line support, and uniform derivative bounds for $\varphi_j^\pm$.
* `Papers.arxiv_2608_08683.norm_binomialOscOp_le_of_slice_y`,
  `Papers.arxiv_2608_08683.norm_binomialOscOp_le_of_slice_x`: Fubini slicing bounds reducing
  $L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)$ operator norms to uniform $(1+1)$-dimensional
  `MeasureTheory.phongSteinOp` slice bounds.
* `Papers.arxiv_2608_08683.deriv_deriv_binomialPhase_xt`,
  `Papers.arxiv_2608_08683.deriv_deriv_binomialPhase_yt`: exact mixed partial derivatives
  $\partial_{xt}^2 \Phi$ and $\partial_{yt}^2 \Phi$.
* `Papers.arxiv_2608_08683.norm_dyadicOscOp_le_dyadicB`,
  `Papers.arxiv_2608_08683.norm_dyadicOscOp_le_dyadicC`,
  `Papers.arxiv_2608_08683.norm_dyadicOscOp_le_osc`: Lemma 3 (`\label{lem:osc}`)
  oscillatory estimate $\|T_\lambda^{\ell,m,n}\| \le C \min\{B_{\ell,m,n}, C_{\ell,m,n}\}$.

## Source correspondence

* `L2-estimate.tex`:
  * Mixed partial derivatives and non-degeneracy `\label{eq:mu}` (lines 604--623):
    `deriv_deriv_binomialPhase_xt`, `deriv_deriv_binomialPhase_yt`.
  * Lemma 3 `\label{lem:osc}`, `\label{eq:osc}`, `\label{eq:T_y_def}`,
    `\label{eq:fixed_y_bound}` (lines 625--765):
    `norm_binomialOscOp_le_of_slice_y`, `norm_binomialOscOp_le_of_slice_x`,
    `norm_dyadicOscOp_le_dyadicB`, `norm_dyadicOscOp_le_dyadicC`, `norm_dyadicOscOp_le_osc`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped ContDiff ENNReal NNReal Polynomial Topology

namespace Papers.arxiv_2608_08683

/-! ### Smooth Positive and Negative Half-Line Split of $\varphi_j$ -/

section SignSplit

/-- Positive half-line dyadic cutoff $\varphi_j^+(s) = \mathbf{1}_{s > 0}\,\varphi_j(s)$. -/
def dyadicPhiPos (j : ℤ) (s : ℝ) : ℝ :=
  if 0 < s then dyadicPhi j s else 0

lemma dyadicPhiPos_def (j : ℤ) (s : ℝ) :
    dyadicPhiPos j s = if 0 < s then dyadicPhi j s else 0 := by
  rw [dyadicPhiPos]

/-- Negative half-line dyadic cutoff $\varphi_j^-(s) = \mathbf{1}_{s < 0}\,\varphi_j(s)$. -/
def dyadicPhiNeg (j : ℤ) (s : ℝ) : ℝ :=
  if s < 0 then dyadicPhi j s else 0

lemma dyadicPhiNeg_def (j : ℤ) (s : ℝ) :
    dyadicPhiNeg j s = if s < 0 then dyadicPhi j s else 0 := by
  rw [dyadicPhiNeg]

/-- Pointwise sign decomposition $\varphi_j(s) = \varphi_j^+(s) + \varphi_j^-(s)$. -/
theorem dyadicPhi_eq_add_pos_neg (j : ℤ) (s : ℝ) :
    dyadicPhi j s = dyadicPhiPos j s + dyadicPhiNeg j s := by
  rw [dyadicPhiPos_def, dyadicPhiNeg_def]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · simp [hs, not_lt.mpr hs.le]
  · simp only [lt_irrefl, ↓reduceIte, add_zero]
    apply dyadicPhi_eq_zero_of_abs_le
    rw [abs_zero]
    positivity
  · simp [hs, not_lt.mpr hs.le]

private lemma eventuallyEq_dyadicPhiPos_or_zero (j : ℤ) (s : ℝ) :
    dyadicPhiPos j =ᶠ[𝓝 s] dyadicPhi j ∨ dyadicPhiPos j =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
  rcases lt_or_ge 0 s with hs | hs
  · left
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    have ht' : 0 < t := ht
    simp [dyadicPhiPos_def, ht']
  · right
    have hlt : s < (2 : ℝ) ^ (j - 1) := hs.trans_lt (by positivity)
    filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
    rw [dyadicPhiPos_def]
    split_ifs with ht0
    · apply dyadicPhi_eq_zero_of_abs_le
      rw [abs_of_pos ht0]
      exact ht.le
    · rfl

private lemma eventuallyEq_dyadicPhiNeg_or_zero (j : ℤ) (s : ℝ) :
    dyadicPhiNeg j =ᶠ[𝓝 s] dyadicPhi j ∨ dyadicPhiNeg j =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
  rcases lt_or_ge s 0 with hs | hs
  · left
    filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
    have ht' : t < 0 := ht
    simp [dyadicPhiNeg_def, ht']
  · right
    have hgt : -((2 : ℝ) ^ (j - 1)) < s := (neg_lt_zero.mpr (by positivity)).trans_le hs
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
    have ht' : -((2 : ℝ) ^ (j - 1)) < t := ht
    rw [dyadicPhiNeg_def]
    split_ifs with ht0
    · apply dyadicPhi_eq_zero_of_abs_le
      rw [abs_of_neg ht0]
      linarith
    · rfl

/-- Smoothness of the positive half-line cutoff $\varphi_j^+$. -/
theorem contDiff_dyadicPhiPos (j : ℤ) {n : ℕ∞} : ContDiff ℝ n (dyadicPhiPos j) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases eventuallyEq_dyadicPhiPos_or_zero j s with h | h
  · exact (contDiff_dyadicPhi j).contDiffAt.congr_of_eventuallyEq h
  · exact contDiffAt_const.congr_of_eventuallyEq h

/-- Smoothness of the negative half-line cutoff $\varphi_j^-$. -/
theorem contDiff_dyadicPhiNeg (j : ℤ) {n : ℕ∞} : ContDiff ℝ n (dyadicPhiNeg j) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases eventuallyEq_dyadicPhiNeg_or_zero j s with h | h
  · exact (contDiff_dyadicPhi j).contDiffAt.congr_of_eventuallyEq h
  · exact contDiffAt_const.congr_of_eventuallyEq h

/-- Support containment $\mathrm{supp}\,\varphi_j^+ \subseteq [2^{j-1}, 2^{j+1}]$. -/
theorem tsupport_dyadicPhiPos_subset (j : ℤ) :
    tsupport (dyadicPhiPos j) ⊆ Set.Icc ((2 : ℝ) ^ (j - 1)) ((2 : ℝ) ^ (j + 1)) := by
  refine closure_minimal (fun s hs ↦ ?_) isClosed_Icc
  rw [Function.mem_support, dyadicPhiPos_def] at hs
  split_ifs at hs with hs0
  · rcases tsupport_dyadicPhi_subset j (subset_tsupport _ hs) with ⟨h1, h2⟩
    rw [abs_of_pos hs0] at h1 h2
    exact ⟨h1, h2⟩
  · exact False.elim (hs rfl)

/-- Support containment $\mathrm{supp}\,\varphi_j^- \subseteq [-2^{j+1}, -2^{j-1}]$. -/
theorem tsupport_dyadicPhiNeg_subset (j : ℤ) :
    tsupport (dyadicPhiNeg j) ⊆ Set.Icc (-((2 : ℝ) ^ (j + 1))) (-((2 : ℝ) ^ (j - 1))) := by
  refine closure_minimal (fun s hs ↦ ?_) isClosed_Icc
  rw [Function.mem_support, dyadicPhiNeg_def] at hs
  split_ifs at hs with hs0
  · rcases tsupport_dyadicPhi_subset j (subset_tsupport _ hs) with ⟨h1, h2⟩
    rw [abs_of_neg hs0] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · exact False.elim (hs rfl)

/-- Pointwise bound $|\varphi_j^+(s)| \le 1$. -/
theorem abs_dyadicPhiPos_le_one (j : ℤ) (s : ℝ) : |dyadicPhiPos j s| ≤ 1 := by
  rw [dyadicPhiPos_def]
  split_ifs
  · exact abs_dyadicPhi_le_one j s
  · simp

/-- Pointwise bound $|\varphi_j^-(s)| \le 1$. -/
theorem abs_dyadicPhiNeg_le_one (j : ℤ) (s : ℝ) : |dyadicPhiNeg j s| ≤ 1 := by
  rw [dyadicPhiNeg_def]
  split_ifs
  · exact abs_dyadicPhi_le_one j s
  · simp

private lemma norm_iteratedDeriv_dyadicPhiPos_le (N : ℕ) (j : ℤ) (s : ℝ) :
    ‖iteratedDeriv N (dyadicPhiPos j) s‖ ≤ ‖iteratedDeriv N (dyadicPhi j) s‖ := by
  rcases eventuallyEq_dyadicPhiPos_or_zero j s with h | h
  · rw [h.iteratedDeriv_eq N]
  · rw [h.iteratedDeriv_eq N]
    have h0 : iteratedDeriv N (fun _ : ℝ ↦ (0 : ℝ)) s = 0 := by
      cases N with
      | zero => simp
      | succ k => simp
    rw [h0, norm_zero]
    exact norm_nonneg _

private lemma norm_iteratedDeriv_dyadicPhiNeg_le (N : ℕ) (j : ℤ) (s : ℝ) :
    ‖iteratedDeriv N (dyadicPhiNeg j) s‖ ≤ ‖iteratedDeriv N (dyadicPhi j) s‖ := by
  rcases eventuallyEq_dyadicPhiNeg_or_zero j s with h | h
  · rw [h.iteratedDeriv_eq N]
  · rw [h.iteratedDeriv_eq N]
    have h0 : iteratedDeriv N (fun _ : ℝ ↦ (0 : ℝ)) s = 0 := by
      cases N with
      | zero => simp
      | succ k => simp
    rw [h0, norm_zero]
    exact norm_nonneg _

/-- Uniform scale-invariant derivative bounds for $\varphi_j^+$. -/
theorem exists_norm_iteratedDeriv_dyadicPhiPos_le (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℤ) (s : ℝ),
      ‖iteratedDeriv N (dyadicPhiPos j) s‖ ≤ B / ((2 : ℝ) ^ j) ^ N := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedDeriv_dyadicPhi_le N
  exact ⟨B, hB0, fun j s ↦ (norm_iteratedDeriv_dyadicPhiPos_le N j s).trans (hB j s)⟩

/-- Uniform scale-invariant derivative bounds for $\varphi_j^-$. -/
theorem exists_norm_iteratedDeriv_dyadicPhiNeg_le (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℤ) (s : ℝ),
      ‖iteratedDeriv N (dyadicPhiNeg j) s‖ ≤ B / ((2 : ℝ) ^ j) ^ N := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedDeriv_dyadicPhi_le N
  exact ⟨B, hB0, fun j s ↦ (norm_iteratedDeriv_dyadicPhiNeg_le N j s).trans (hB j s)⟩

/-- Sign-indexed dyadic cutoff $\varphi_j^\sigma$ for $\sigma \in \mathrm{Bool}$
(`true` = positive half-line, `false` = negative half-line). -/
private def dyadicPhiSign (σ : Bool) (j : ℤ) (s : ℝ) : ℝ :=
  if σ then dyadicPhiPos j s else dyadicPhiNeg j s

private lemma contDiff_dyadicPhiSign (σ : Bool) (j : ℤ) {n : ℕ∞} :
    ContDiff ℝ n (dyadicPhiSign σ j) := by
  cases σ <;> [exact contDiff_dyadicPhiNeg j; exact contDiff_dyadicPhiPos j]

private lemma abs_dyadicPhiSign_le_one (σ : Bool) (j : ℤ) (s : ℝ) :
    |dyadicPhiSign σ j s| ≤ 1 := by
  cases σ <;> [exact abs_dyadicPhiNeg_le_one j s; exact abs_dyadicPhiPos_le_one j s]

private lemma norm_iteratedDeriv_dyadicPhiSign_le (σ : Bool) (N : ℕ) (j : ℤ) (s : ℝ) :
    ‖iteratedDeriv N (dyadicPhiSign σ j) s‖ ≤ ‖iteratedDeriv N (dyadicPhi j) s‖ := by
  cases σ <;> [exact norm_iteratedDeriv_dyadicPhiNeg_le N j s;
    exact norm_iteratedDeriv_dyadicPhiPos_le N j s]

private def signLeft (σ : Bool) (j : ℤ) : ℝ :=
  if σ then (2 : ℝ) ^ (j - 1) else -((2 : ℝ) ^ (j + 1))

private def signRight (σ : Bool) (j : ℤ) : ℝ :=
  if σ then (2 : ℝ) ^ (j + 1) else -((2 : ℝ) ^ (j - 1))

private lemma signLeft_le_signRight (σ : Bool) (j : ℤ) :
    signLeft σ j ≤ signRight σ j := by
  have hle : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ (j + 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  cases σ <;> simp only [signLeft, signRight, Bool.false_eq_true, ↓reduceIte] <;> linarith

private lemma signRight_sub_signLeft_le (σ : Bool) (j : ℤ) :
    signRight σ j - signLeft σ j ≤ (2 : ℝ) ^ (j + 1) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := by positivity
  cases σ <;> simp only [signLeft, signRight, Bool.false_eq_true, ↓reduceIte] <;> linarith

private lemma tsupport_dyadicPhiSign_subset (σ : Bool) (j : ℤ) :
    tsupport (dyadicPhiSign σ j) ⊆ Set.Icc (signLeft σ j) (signRight σ j) := by
  cases σ
  · exact tsupport_dyadicPhiNeg_subset j
  · exact tsupport_dyadicPhiPos_subset j

private lemma abs_mem_of_mem_signIcc (σ : Bool) (j : ℤ) {s : ℝ}
    (hs : s ∈ Set.Icc (signLeft σ j) (signRight σ j)) :
    (2 : ℝ) ^ (j - 1) ≤ |s| ∧ |s| ≤ (2 : ℝ) ^ (j + 1) := by
  cases σ
  · simp only [signLeft, signRight, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] at hs
    have hs_neg : s < 0 := lt_of_le_of_lt hs.2 (neg_lt_zero.mpr (by positivity))
    rw [abs_of_neg hs_neg]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · simp only [signLeft, signRight, ↓reduceIte, Set.mem_Icc] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
    rw [abs_of_pos hs_pos]
    exact hs

private lemma dyadicPhiSign_eq_zero_of_abs_gt (σ : Bool) (j : ℤ) {s : ℝ}
    (hs : (2 : ℝ) ^ (j + 1) < |s|) : dyadicPhiSign σ j s = 0 := by
  by_contra hne
  have hmem :=
    abs_mem_of_mem_signIcc σ j (tsupport_dyadicPhiSign_subset σ j (subset_tsupport _ hne))
  linarith [hmem.2]

end SignSplit

/-! ### Fubini Slicing Reductions to One-Dimensional Phong--Stein Operators -/

section Slicing

/-- Compact support of the $(x, t)$-slice $(x, t) \mapsto b(x, y, t)$ at fixed $y$. -/
lemma hasCompactSupport_slice_y {b : ℝ × ℝ × ℝ → ℂ} (hb : HasCompactSupport b) (y : ℝ) :
    HasCompactSupport (Function.uncurry fun x t ↦ b (x, y, t)) := by
  obtain ⟨R, hR⟩ := hb.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
  have hsub : Function.support (Function.uncurry fun x t ↦ b (x, y, t)) ⊆
      Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    intro p hp
    have hmem : (p.1, y, p.2) ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R :=
      hR (subset_tsupport b hp)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h1 : |p.1| ≤ R := by
      simpa [Real.norm_eq_abs] using (norm_fst_le (p.1, y, p.2)).trans hmem
    have h2 : |p.2| ≤ R := by
      have h23 : ‖(y, p.2)‖ ≤ R := (norm_snd_le (p.1, y, p.2)).trans hmem
      simpa [Real.norm_eq_abs] using (norm_snd_le (y, p.2)).trans h23
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  exact HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -R) (b := R) |>.prod (isCompact_Icc (a := -R) (b := R))) hsub

/-- Compact support of the $(y, t)$-slice $(y, t) \mapsto b(x, y, t)$ at fixed $x$. -/
lemma hasCompactSupport_slice_x {b : ℝ × ℝ × ℝ → ℂ} (hb : HasCompactSupport b) (x : ℝ) :
    HasCompactSupport (Function.uncurry fun y t ↦ b (x, y, t)) := by
  obtain ⟨R, hR⟩ := hb.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
  have hsub : Function.support (Function.uncurry fun y t ↦ b (x, y, t)) ⊆
      Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    intro p hp
    have hmem : (x, p.1, p.2) ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R :=
      hR (subset_tsupport b hp)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h23 : ‖(p.1, p.2)‖ ≤ R := (norm_snd_le (x, p.1, p.2)).trans hmem
    have h1 : |p.1| ≤ R := by
      simpa [Real.norm_eq_abs] using (norm_fst_le (p.1, p.2)).trans h23
    have h2 : |p.2| ≤ R := by
      simpa [Real.norm_eq_abs] using (norm_snd_le (p.1, p.2)).trans h23
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  exact HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -R) (b := R) |>.prod (isCompact_Icc (a := -R) (b := R))) hsub

/-- **Fubini slicing bound in $y$**: if a continuous compactly supported amplitude $b$ vanishes
for $y \notin [y_1, y_2]$ and every $(x, t)$-slice operator `phongSteinOp` for $y \in [y_1, y_2]$
has operator norm at most $M$, then
$\|T_\lambda[b]\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)} \le M \sqrt{y_2 - y_1}$. -/
theorem norm_binomialOscOp_le_of_slice_y (k kP kQ : ℕ) {b : ℝ × ℝ × ℝ → ℂ} (lam : ℝ)
    (hb : Continuous b) (hsupp : HasCompactSupport b)
    {y₁ y₂ M : ℝ} (hy : y₁ ≤ y₂) (hM : 0 ≤ M)
    (hy_zero : ∀ x y t : ℝ, y ∉ Set.Icc y₁ y₂ → b (x, y, t) = 0)
    (hslice : ∀ y ∈ Set.Icc y₁ y₂,
      ‖phongSteinOp (fun x t ↦ binomialPhase k kP kQ x y t) (fun x t ↦ b (x, y, t)) lam
        (contDiff_binomialPhase_xy k kP kQ y).continuous
        (hb.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
        (hasCompactSupport_slice_y hsupp y)‖ ≤ M) :
    ‖binomialOscOp k kP kQ b lam hb hsupp‖ ≤ M * Real.sqrt (y₂ - y₁) := by
  have hC_nn : 0 ≤ M * Real.sqrt (y₂ - y₁) := mul_nonneg hM (Real.sqrt_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun f ↦ ?_
  set Tf := binomialOscOp k kP kQ b lam hb hsupp f
  have hTf_ae : (Tf : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ × ℝ ↦ binomialOscIntegral k kP kQ b lam f p.1 p.2 :=
    coeFn_binomialOscOp k kP kQ b lam hb hsupp f
  have hTf_swap_meas : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ binomialOscIntegral k kP kQ b lam f q.2 q.1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have h1 : AEStronglyMeasurable (Tf : ℝ × ℝ → ℂ)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      exact Lp.aestronglyMeasurable Tf
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ binomialOscIntegral k kP kQ b lam f p.1 p.2)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      refine h1.congr ?_
      rw [← Measure.volume_eq_prod]
      exact hTf_ae
    exact h2.comp_measurePreserving (Measure.measurePreserving_swap (μ := volume) (ν := volume))
  have hTf_eLp_eq : eLpNorm (Tf : ℝ × ℝ → ℂ) 2 (volume : Measure (ℝ × ℝ)) =
      eLpNorm (fun y : ℝ ↦
        eLpNorm (fun x : ℝ ↦ binomialOscIntegral k kP kQ b lam f x y) 2 (volume : Measure ℝ))
        2 (volume : Measure ℝ) := by
    rw [eLpNorm_congr_ae hTf_ae, Measure.volume_eq_prod,
      ← eLpNorm_comp_measurePreserving (f := Prod.swap)
        (g := fun p : ℝ × ℝ ↦ binomialOscIntegral k kP kQ b lam f p.1 p.2)
        (by
          have h1 : AEStronglyMeasurable (Tf : ℝ × ℝ → ℂ)
              ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
            rw [← Measure.volume_eq_prod]; exact Lp.aestronglyMeasurable Tf
          exact h1.congr (by rw [← Measure.volume_eq_prod]; exact hTf_ae))
        (Measure.measurePreserving_swap (μ := volume) (ν := volume))]
    exact TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hTf_swap_meas
  have hslice_enorm : ∀ y : ℝ,
      eLpNorm (fun x : ℝ ↦ binomialOscIntegral k kP kQ b lam f x y) 2 (volume : Measure ℝ) ≤
        ((Set.Icc y₁ y₂).indicator (fun _ ↦ ENNReal.ofReal (M * ‖f‖))) y := by
    intro y
    by_cases hyI : y ∈ Set.Icc y₁ y₂
    · rw [Set.indicator_of_mem hyI]
      set Ty := phongSteinOp (fun x t ↦ binomialPhase k kP kQ x y t) (fun x t ↦ b (x, y, t)) lam
        (contDiff_binomialPhase_xy k kP kQ y).continuous
        (hb.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
        (hasCompactSupport_slice_y hsupp y)
      have hae_y : (Ty f : ℝ → ℂ) =ᵐ[volume]
          fun x ↦ binomialOscIntegral k kP kQ b lam f x y := by
        filter_upwards [coeFn_phongSteinOp (fun x t ↦ binomialPhase k kP kQ x y t)
          (fun x t ↦ b (x, y, t)) lam
          (contDiff_binomialPhase_xy k kP kQ y).continuous
          (hb.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
          (hasCompactSupport_slice_y hsupp y) f] with x hx
        dsimp only [Ty]
        rw [hx, oscillatoryIntegral1D_def, binomialOscIntegral_def]
      rw [← eLpNorm_congr_ae hae_y]
      have hnorm_y : ‖Ty f‖ ≤ M * ‖f‖ :=
        (ContinuousLinearMap.le_opNorm Ty f).trans
          (mul_le_mul_of_nonneg_right (hslice y hyI) (norm_nonneg f))
      rw [Lp.norm_def] at hnorm_y
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (Ty f))]
      exact ENNReal.ofReal_le_ofReal hnorm_y
    · rw [Set.indicator_of_notMem hyI]
      have hzero : (fun x : ℝ ↦ binomialOscIntegral k kP kQ b lam f x y) = 0 := by
        ext x
        rw [Pi.zero_apply, binomialOscIntegral_def]
        simp [hy_zero x y _ hyI]
      rw [hzero, eLpNorm_zero]
  have houter_meas : AEStronglyMeasurable
      (fun y : ℝ ↦
        eLpNorm (fun x : ℝ ↦ binomialOscIntegral k kP kQ b lam f x y) 2 (volume : Measure ℝ))
      (volume : Measure ℝ) :=
    hTf_swap_meas.eLpNorm_prod_right
  have heLp_Tf : eLpNorm (Tf : ℝ × ℝ → ℂ) 2 (volume : Measure (ℝ × ℝ)) ≤
      ENNReal.ofReal (M * Real.sqrt (y₂ - y₁) * ‖f‖) := by
    rw [hTf_eLp_eq]
    calc eLpNorm (fun y : ℝ ↦
            eLpNorm (fun x : ℝ ↦ binomialOscIntegral k kP kQ b lam f x y) 2 (volume : Measure ℝ))
            2 (volume : Measure ℝ)
        ≤ eLpNorm ((Set.Icc y₁ y₂).indicator (fun _ ↦ ENNReal.ofReal (M * ‖f‖)))
            2 (volume : Measure ℝ) :=
          eLpNorm_mono_eNorm houter_meas fun y ↦ by
            simpa only [eNorm_eq_self] using hslice_enorm y
      _ ≤ ‖ENNReal.ofReal (M * ‖f‖)‖ₑ *
            (volume (Set.Icc y₁ y₂)) ^ (1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_indicator_const_le (ENNReal.ofReal (M * ‖f‖)) 2
            isClosed_Icc.measurableSet.nullMeasurableSet
      _ = ENNReal.ofReal (M * Real.sqrt (y₂ - y₁) * ‖f‖) := by
          rw [eNorm_eq_self, Real.volume_Icc]
          simp only [ENNReal.toReal_ofNat]
          rw [ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hy) (by positivity),
            ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (mul_nonneg hM (norm_nonneg f))]
          congr 1
          ring
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC_nn (norm_nonneg f)) heLp_Tf

/-- **Fubini slicing bound in $x$**: if a continuous compactly supported amplitude $b$ vanishes
for $x \notin [x_1, x_2]$ and every $(y, t)$-slice operator `phongSteinOp` for $x \in [x_1, x_2]$
has operator norm at most $M$, then
$\|T_\lambda[b]\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)} \le M \sqrt{x_2 - x_1}$. -/
theorem norm_binomialOscOp_le_of_slice_x (k kP kQ : ℕ) {b : ℝ × ℝ × ℝ → ℂ} (lam : ℝ)
    (hb : Continuous b) (hsupp : HasCompactSupport b)
    {x₁ x₂ M : ℝ} (hx : x₁ ≤ x₂) (hM : 0 ≤ M)
    (hx_zero : ∀ x y t : ℝ, x ∉ Set.Icc x₁ x₂ → b (x, y, t) = 0)
    (hslice : ∀ x ∈ Set.Icc x₁ x₂,
      ‖phongSteinOp (fun y t ↦ binomialPhase k kP kQ x y t) (fun y t ↦ b (x, y, t)) lam
        (contDiff_binomialPhase_yx k kP kQ x).continuous
        (hb.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
        (hasCompactSupport_slice_x hsupp x)‖ ≤ M) :
    ‖binomialOscOp k kP kQ b lam hb hsupp‖ ≤ M * Real.sqrt (x₂ - x₁) := by
  have hC_nn : 0 ≤ M * Real.sqrt (x₂ - x₁) := mul_nonneg hM (Real.sqrt_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun f ↦ ?_
  set Tf := binomialOscOp k kP kQ b lam hb hsupp f
  have hTf_ae : (Tf : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ × ℝ ↦ binomialOscIntegral k kP kQ b lam f p.1 p.2 :=
    coeFn_binomialOscOp k kP kQ b lam hb hsupp f
  have hTf_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ binomialOscIntegral k kP kQ b lam f p.1 p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have h1 : AEStronglyMeasurable (Tf : ℝ × ℝ → ℂ)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      exact Lp.aestronglyMeasurable Tf
    exact h1.congr (by rw [← Measure.volume_eq_prod]; exact hTf_ae)
  have hTf_eLp_eq : eLpNorm (Tf : ℝ × ℝ → ℂ) 2 (volume : Measure (ℝ × ℝ)) =
      eLpNorm (fun x : ℝ ↦
        eLpNorm (fun y : ℝ ↦ binomialOscIntegral k kP kQ b lam f x y) 2 (volume : Measure ℝ))
        2 (volume : Measure ℝ) := by
    rw [eLpNorm_congr_ae hTf_ae, Measure.volume_eq_prod]
    exact TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hTf_meas
  have hslice_enorm : ∀ x : ℝ,
      eLpNorm (fun y : ℝ ↦ binomialOscIntegral k kP kQ b lam f x y) 2 (volume : Measure ℝ) ≤
        ((Set.Icc x₁ x₂).indicator (fun _ ↦ ENNReal.ofReal (M * ‖f‖))) x := by
    intro x
    by_cases hxI : x ∈ Set.Icc x₁ x₂
    · rw [Set.indicator_of_mem hxI]
      set Tx := phongSteinOp (fun y t ↦ binomialPhase k kP kQ x y t) (fun y t ↦ b (x, y, t)) lam
        (contDiff_binomialPhase_yx k kP kQ x).continuous
        (hb.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
        (hasCompactSupport_slice_x hsupp x)
      have hae_x : (Tx f : ℝ → ℂ) =ᵐ[volume]
          fun y ↦ binomialOscIntegral k kP kQ b lam f x y := by
        filter_upwards [coeFn_phongSteinOp (fun y t ↦ binomialPhase k kP kQ x y t)
          (fun y t ↦ b (x, y, t)) lam
          (contDiff_binomialPhase_yx k kP kQ x).continuous
          (hb.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
          (hasCompactSupport_slice_x hsupp x) f] with y hy
        dsimp only [Tx]
        rw [hy, oscillatoryIntegral1D_def, binomialOscIntegral_def]
      rw [← eLpNorm_congr_ae hae_x]
      have hnorm_x : ‖Tx f‖ ≤ M * ‖f‖ :=
        (ContinuousLinearMap.le_opNorm Tx f).trans
          (mul_le_mul_of_nonneg_right (hslice x hxI) (norm_nonneg f))
      rw [Lp.norm_def] at hnorm_x
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (Tx f))]
      exact ENNReal.ofReal_le_ofReal hnorm_x
    · rw [Set.indicator_of_notMem hxI]
      have hzero : (fun y : ℝ ↦ binomialOscIntegral k kP kQ b lam f x y) = 0 := by
        ext y
        rw [Pi.zero_apply, binomialOscIntegral_def]
        simp [hx_zero x y _ hxI]
      rw [hzero, eLpNorm_zero]
  have houter_meas : AEStronglyMeasurable
      (fun x : ℝ ↦
        eLpNorm (fun y : ℝ ↦ binomialOscIntegral k kP kQ b lam f x y) 2 (volume : Measure ℝ))
      (volume : Measure ℝ) :=
    hTf_meas.eLpNorm_prod_right
  have heLp_Tf : eLpNorm (Tf : ℝ × ℝ → ℂ) 2 (volume : Measure (ℝ × ℝ)) ≤
      ENNReal.ofReal (M * Real.sqrt (x₂ - x₁) * ‖f‖) := by
    rw [hTf_eLp_eq]
    calc eLpNorm (fun x : ℝ ↦
            eLpNorm (fun y : ℝ ↦ binomialOscIntegral k kP kQ b lam f x y) 2 (volume : Measure ℝ))
            2 (volume : Measure ℝ)
        ≤ eLpNorm ((Set.Icc x₁ x₂).indicator (fun _ ↦ ENNReal.ofReal (M * ‖f‖)))
            2 (volume : Measure ℝ) :=
          eLpNorm_mono_eNorm houter_meas fun x ↦ by
            simpa only [eNorm_eq_self] using hslice_enorm x
      _ ≤ ‖ENNReal.ofReal (M * ‖f‖)‖ₑ *
            (volume (Set.Icc x₁ x₂)) ^ (1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_indicator_const_le (ENNReal.ofReal (M * ‖f‖)) 2
            isClosed_Icc.measurableSet.nullMeasurableSet
      _ = ENNReal.ofReal (M * Real.sqrt (x₂ - x₁) * ‖f‖) := by
          rw [eNorm_eq_self, Real.volume_Icc]
          simp only [ENNReal.toReal_ofNat]
          rw [ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hx) (by positivity),
            ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (mul_nonneg hM (norm_nonneg f))]
          congr 1
          ring
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC_nn (norm_nonneg f)) heLp_Tf

end Slicing

/-! ### Phase Derivatives, Polynomial Degree, and Mixed Hessian Bounds -/

section PhaseDerivatives

/-- Exact mixed partial derivative
$\partial_{xt}^2 \Phi(x, y, t) = (k - k_P) k_P\, x^{k - k_P - 1} t^{k_P - 1}$. -/
theorem deriv_deriv_binomialPhase_xt (k kP kQ : ℕ) (x y t : ℝ) :
    deriv (fun z ↦ deriv (fun s ↦ binomialPhase k kP kQ z y s) t) x =
      ((k - kP : ℕ) : ℝ) * (kP : ℝ) * x ^ (k - kP - 1) * t ^ (kP - 1) := by
  have ht_deriv : ∀ z : ℝ, deriv (fun s ↦ binomialPhase k kP kQ z y s) t =
      z ^ (k - kP) * ((kP : ℝ) * t ^ (kP - 1)) + y ^ (k - kQ) * ((kQ : ℝ) * t ^ (kQ - 1)) := by
    intro z
    have hfun : (fun s ↦ binomialPhase k kP kQ z y s) =
        fun s ↦ z ^ (k - kP) * s ^ kP + y ^ (k - kQ) * s ^ kQ := by
      ext s; exact binomialPhase_def k kP kQ z y s
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ ↦ z ^ (k - kP) * s ^ kP)
        (z ^ (k - kP) * ((kP : ℝ) * t ^ (kP - 1))) t :=
      (hasDerivAt_pow kP t).const_mul (z ^ (k - kP))
    have h2 : HasDerivAt (fun s : ℝ ↦ y ^ (k - kQ) * s ^ kQ)
        (y ^ (k - kQ) * ((kQ : ℝ) * t ^ (kQ - 1))) t :=
      (hasDerivAt_pow kQ t).const_mul (y ^ (k - kQ))
    exact (h1.add h2).deriv
  simp_rw [ht_deriv]
  have hx1 : HasDerivAt (fun z : ℝ ↦ z ^ (k - kP) * ((kP : ℝ) * t ^ (kP - 1)))
      ((((k - kP : ℕ) : ℝ) * x ^ (k - kP - 1)) * ((kP : ℝ) * t ^ (kP - 1))) x :=
    (hasDerivAt_pow (k - kP) x).mul_const ((kP : ℝ) * t ^ (kP - 1))
  rw [(hx1.add_const (y ^ (k - kQ) * ((kQ : ℝ) * t ^ (kQ - 1)))).deriv]
  ring

/-- Exact mixed partial derivative
$\partial_{yt}^2 \Phi(x, y, t) = (k - k_Q) k_Q\, y^{k - k_Q - 1} t^{k_Q - 1}$. -/
theorem deriv_deriv_binomialPhase_yt (k kP kQ : ℕ) (x y t : ℝ) :
    deriv (fun z ↦ deriv (fun s ↦ binomialPhase k kP kQ x z s) t) y =
      ((k - kQ : ℕ) : ℝ) * (kQ : ℝ) * y ^ (k - kQ - 1) * t ^ (kQ - 1) := by
  have ht_deriv : ∀ z : ℝ, deriv (fun s ↦ binomialPhase k kP kQ x z s) t =
      x ^ (k - kP) * ((kP : ℝ) * t ^ (kP - 1)) + z ^ (k - kQ) * ((kQ : ℝ) * t ^ (kQ - 1)) := by
    intro z
    have hfun : (fun s ↦ binomialPhase k kP kQ x z s) =
        fun s ↦ x ^ (k - kP) * s ^ kP + z ^ (k - kQ) * s ^ kQ := by
      ext s; exact binomialPhase_def k kP kQ x z s
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ ↦ x ^ (k - kP) * s ^ kP)
        (x ^ (k - kP) * ((kP : ℝ) * t ^ (kP - 1))) t :=
      (hasDerivAt_pow kP t).const_mul (x ^ (k - kP))
    have h2 : HasDerivAt (fun s : ℝ ↦ z ^ (k - kQ) * s ^ kQ)
        (z ^ (k - kQ) * ((kQ : ℝ) * t ^ (kQ - 1))) t :=
      (hasDerivAt_pow kQ t).const_mul (z ^ (k - kQ))
    exact (h1.add h2).deriv
  simp_rw [ht_deriv]
  have hy2 : HasDerivAt (fun z : ℝ ↦ z ^ (k - kQ) * ((kQ : ℝ) * t ^ (kQ - 1)))
      ((((k - kQ : ℕ) : ℝ) * y ^ (k - kQ - 1)) * ((kQ : ℝ) * t ^ (kQ - 1))) y :=
    (hasDerivAt_pow (k - kQ) y).mul_const ((kQ : ℝ) * t ^ (kQ - 1))
  rw [(hy2.const_add (x ^ (k - kP) * ((kP : ℝ) * t ^ (kP - 1)))).deriv]
  ring

private lemma exists_poly_binomialPhase {k kP kQ : ℕ} (hPQ : kP < kQ) (hQk : kQ < k) (x y : ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ k ∧ ∀ t : ℝ, binomialPhase k kP kQ x y t = P.eval t := by
  refine ⟨C (x ^ (k - kP)) * X ^ kP + C (y ^ (k - kQ)) * X ^ kQ, ?_, fun t ↦ ?_⟩
  · refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hPQ.trans hQk).le
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hQk.le
  · rw [binomialPhase_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]

private lemma norm_pow_bounds_of_dyadic {r : ℕ} {j : ℤ} {s : ℝ}
    (h1 : (2 : ℝ) ^ (j - 1) ≤ |s|) (h2 : |s| ≤ (2 : ℝ) ^ (j + 1)) :
    ((2 : ℝ) ^ (j - 1)) ^ r ≤ |s| ^ r ∧ |s| ^ r ≤ ((2 : ℝ) ^ (j + 1)) ^ r :=
  ⟨pow_le_pow_left₀ (by positivity) h1 r, pow_le_pow_left₀ (abs_nonneg s) h2 r⟩

private lemma zpow_sub_one_pow_mul_four_pow (j : ℤ) (r : ℕ) :
    ((2 : ℝ) ^ (j + 1)) ^ r = (4 : ℝ) ^ r * ((2 : ℝ) ^ (j - 1)) ^ r := by
  rw [← mul_pow]
  congr 1
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
  rw [h4, ← zpow_add₀ h2]
  congr 1
  omega

private lemma rpow_eq_zpow_pow (j : ℤ) (r : ℕ) :
    (2 : ℝ) ^ ((r : ℝ) * (j : ℝ)) = ((2 : ℝ) ^ j) ^ r := by
  rw [← Real.rpow_intCast (2 : ℝ) j, ← Real.rpow_natCast _ r, ← Real.rpow_mul (by positivity),
    mul_comm]

private lemma zpow_sub_one_pow_eq (j : ℤ) (r : ℕ) :
    ((2 : ℝ) ^ (j - 1)) ^ r = ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ r := by
  rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow, inv_pow, mul_comm]

end PhaseDerivatives

/-! ### Quadrant Decomposition and Proof of Lemma 3 (`\label{lem:osc}`) -/

section OscillatoryBound

private def quadAmpX (a : ℝ × ℝ × ℝ → ℂ) (σx σt : Bool) (ℓ m n : ℤ) (q : ℝ × ℝ × ℝ) : ℂ :=
  a q * (dyadicPhiSign σx ℓ q.1 : ℂ) * (dyadicPhi m q.2.1 : ℂ) * (dyadicPhiSign σt n q.2.2 : ℂ)

private def quadAmpY (a : ℝ × ℝ × ℝ → ℂ) (σy σt : Bool) (ℓ m n : ℤ) (q : ℝ × ℝ × ℝ) : ℂ :=
  a q * (dyadicPhi ℓ q.1 : ℂ) * (dyadicPhiSign σy m q.2.1 : ℂ) * (dyadicPhiSign σt n q.2.2 : ℂ)

private lemma continuous_quadAmpX {a : ℝ × ℝ × ℝ → ℂ} (ha : Continuous a)
    (σx σt : Bool) (ℓ m n : ℤ) : Continuous (quadAmpX a σx σt ℓ m n) := by
  refine (((ha.mul ?_).mul ?_).mul ?_)
  · exact Complex.continuous_ofReal.comp
      ((contDiff_dyadicPhiSign σx ℓ (n := (⊤ : ℕ∞))).continuous.comp continuous_fst)
  · exact Complex.continuous_ofReal.comp
      ((continuous_dyadicPhi m).comp (continuous_fst.comp continuous_snd))
  · exact Complex.continuous_ofReal.comp
      ((contDiff_dyadicPhiSign σt n (n := (⊤ : ℕ∞))).continuous.comp
        (continuous_snd.comp continuous_snd))

private lemma continuous_quadAmpY {a : ℝ × ℝ × ℝ → ℂ} (ha : Continuous a)
    (σy σt : Bool) (ℓ m n : ℤ) : Continuous (quadAmpY a σy σt ℓ m n) := by
  refine (((ha.mul ?_).mul ?_).mul ?_)
  · exact Complex.continuous_ofReal.comp ((continuous_dyadicPhi ℓ).comp continuous_fst)
  · exact Complex.continuous_ofReal.comp
      ((contDiff_dyadicPhiSign σy m (n := (⊤ : ℕ∞))).continuous.comp
        (continuous_fst.comp continuous_snd))
  · exact Complex.continuous_ofReal.comp
      ((contDiff_dyadicPhiSign σt n (n := (⊤ : ℕ∞))).continuous.comp
        (continuous_snd.comp continuous_snd))

private lemma hasCompactSupport_quadAmpX (a : ℝ × ℝ × ℝ → ℂ) (σx σt : Bool) (ℓ m n : ℤ) :
    HasCompactSupport (quadAmpX a σx σt ℓ m n) := by
  have hsub : Function.support (quadAmpX a σx σt ℓ m n) ⊆
      Set.Icc (signLeft σx ℓ) (signRight σx ℓ) ×ˢ
        (Set.Icc (-(2 : ℝ) ^ (m + 1)) ((2 : ℝ) ^ (m + 1)) ×ˢ
          Set.Icc (signLeft σt n) (signRight σt n)) := by
    intro q hq
    rw [Function.mem_support, quadAmpX] at hq
    have h123 : a q * (dyadicPhiSign σx ℓ q.1 : ℂ) * (dyadicPhi m q.2.1 : ℂ) ≠ 0 :=
      left_ne_zero_of_mul hq
    have h12 : a q * (dyadicPhiSign σx ℓ q.1 : ℂ) ≠ 0 := left_ne_zero_of_mul h123
    have hx : dyadicPhiSign σx ℓ q.1 ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h12
    have hy : dyadicPhi m q.2.1 ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h123
    have ht : dyadicPhiSign σt n q.2.2 ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hq
    exact ⟨tsupport_dyadicPhiSign_subset σx ℓ (subset_tsupport _ hx),
      tsupport_dyadicPhi_subset_Icc m (subset_tsupport _ hy),
      tsupport_dyadicPhiSign_subset σt n (subset_tsupport _ ht)⟩
  exact HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := signLeft σx ℓ) (b := signRight σx ℓ)).prod
      ((isCompact_Icc (a := -(2 : ℝ) ^ (m + 1)) (b := (2 : ℝ) ^ (m + 1))).prod
        (isCompact_Icc (a := signLeft σt n) (b := signRight σt n)))) hsub

private lemma hasCompactSupport_quadAmpY (a : ℝ × ℝ × ℝ → ℂ) (σy σt : Bool) (ℓ m n : ℤ) :
    HasCompactSupport (quadAmpY a σy σt ℓ m n) := by
  have hsub : Function.support (quadAmpY a σy σt ℓ m n) ⊆
      Set.Icc (-(2 : ℝ) ^ (ℓ + 1)) ((2 : ℝ) ^ (ℓ + 1)) ×ˢ
        (Set.Icc (signLeft σy m) (signRight σy m) ×ˢ
          Set.Icc (signLeft σt n) (signRight σt n)) := by
    intro q hq
    rw [Function.mem_support, quadAmpY] at hq
    have h123 : a q * (dyadicPhi ℓ q.1 : ℂ) * (dyadicPhiSign σy m q.2.1 : ℂ) ≠ 0 :=
      left_ne_zero_of_mul hq
    have h12 : a q * (dyadicPhi ℓ q.1 : ℂ) ≠ 0 := left_ne_zero_of_mul h123
    have hx : dyadicPhi ℓ q.1 ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h12
    have hy : dyadicPhiSign σy m q.2.1 ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h123
    have ht : dyadicPhiSign σt n q.2.2 ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hq
    exact ⟨tsupport_dyadicPhi_subset_Icc ℓ (subset_tsupport _ hx),
      tsupport_dyadicPhiSign_subset σy m (subset_tsupport _ hy),
      tsupport_dyadicPhiSign_subset σt n (subset_tsupport _ ht)⟩
  exact HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -(2 : ℝ) ^ (ℓ + 1)) (b := (2 : ℝ) ^ (ℓ + 1))).prod
      ((isCompact_Icc (a := signLeft σy m) (b := signRight σy m)).prod
        (isCompact_Icc (a := signLeft σt n) (b := signRight σt n)))) hsub

private lemma dyadicAmp_eq_sum_quadAmpX (a : ℝ × ℝ × ℝ → ℂ) (ℓ m n : ℤ) :
    dyadicAmp a ℓ m n =
      (quadAmpX a true true ℓ m n + quadAmpX a true false ℓ m n) +
      (quadAmpX a false true ℓ m n + quadAmpX a false false ℓ m n) := by
  ext q
  simp only [Pi.add_apply, dyadicAmp_def, quadAmpX, dyadicPhiSign, ↓reduceIte, Bool.false_eq_true]
  rw [dyadicPhi_eq_add_pos_neg ℓ q.1, dyadicPhi_eq_add_pos_neg n q.2.2]
  push_cast
  ring

private lemma dyadicAmp_eq_sum_quadAmpY (a : ℝ × ℝ × ℝ → ℂ) (ℓ m n : ℤ) :
    dyadicAmp a ℓ m n =
      (quadAmpY a true true ℓ m n + quadAmpY a true false ℓ m n) +
      (quadAmpY a false true ℓ m n + quadAmpY a false false ℓ m n) := by
  ext q
  simp only [Pi.add_apply, dyadicAmp_def, quadAmpY, dyadicPhiSign, ↓reduceIte, Bool.false_eq_true]
  rw [dyadicPhi_eq_add_pos_neg m q.2.1, dyadicPhi_eq_add_pos_neg n q.2.2]
  push_cast
  ring

private lemma exists_norm_iteratedDeriv_quad_t_le {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ 2 a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ : Bool) {ℓ m n : ℤ}, ℓ ≤ 1 → m ≤ 1 → n ≤ 1 →
        ∀ (c : ℂ), ‖c‖ ≤ 1 →
        ∀ (x y t : ℝ), |x| ≤ 4 → |y| ≤ 4 →
        ∀ (N : ℕ), N ≤ 2 →
          ‖iteratedDeriv N (fun s ↦ c * (a (x, y, s) * (dyadicPhiSign σ n s : ℂ))) t‖ ≤
            C * ((2 : ℝ) ^ (n + 1))⁻¹ ^ N := by
  obtain ⟨M, hM0, hMa⟩ := exists_norm_iteratedDeriv_t_le_on_cube4 ha
  obtain ⟨B₀, hB₀0, hB₀⟩ := exists_norm_iteratedDeriv_dyadicPhi_le 0
  obtain ⟨B₁, _, hB₁⟩ := exists_norm_iteratedDeriv_dyadicPhi_le 1
  obtain ⟨B₂, _, hB₂⟩ := exists_norm_iteratedDeriv_dyadicPhi_le 2
  set C₀ := 16 * M * max B₀ (max B₁ B₂)
  have hC₀0 : 0 ≤ C₀ := by
    have : 0 ≤ max B₀ (max B₁ B₂) := hB₀0.trans (le_max_left _ _)
    positivity
  refine ⟨4 * C₀, by positivity, fun σ {ℓ m n} _ _ hn c hc x y t hx4 hy4 N hN ↦ ?_⟩
  have hrhs_nn : 0 ≤ 4 * C₀ * ((2 : ℝ) ^ (n + 1))⁻¹ ^ N := by positivity
  by_cases ht4 : |t| ≤ 4
  · have h1 := norm_iteratedDeriv_mul_cutoff_le ha hM0 hB₀0 hx4 hy4 ht4 hMa hc
      (contDiff_dyadicPhiSign σ n) hn
      ((norm_iteratedDeriv_dyadicPhiSign_le σ 0 n t).trans (hB₀ n t))
      ((norm_iteratedDeriv_dyadicPhiSign_le σ 1 n t).trans (hB₁ n t))
      ((norm_iteratedDeriv_dyadicPhiSign_le σ 2 n t).trans (hB₂ n t)) hN
    have hpow : ((2 : ℝ) ^ n)⁻¹ ^ N ≤ 4 * ((2 : ℝ) ^ (n + 1))⁻¹ ^ N := by
      have h2 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := zpow_add_one₀ (by norm_num) n
      rw [h2, mul_inv, mul_pow]
      have h2N : (1 : ℝ) ≤ 4 * (2⁻¹ : ℝ) ^ N := by
        interval_cases N <;> norm_num
      calc ((2 : ℝ) ^ n)⁻¹ ^ N
          = ((2 : ℝ) ^ n)⁻¹ ^ N * 1 := (mul_one _).symm
        _ ≤ ((2 : ℝ) ^ n)⁻¹ ^ N * (4 * (2⁻¹ : ℝ) ^ N) :=
            mul_le_mul_of_nonneg_left h2N (by positivity)
        _ = 4 * (((2 : ℝ) ^ n)⁻¹ ^ N * (2⁻¹ : ℝ) ^ N) := by ring
    calc ‖iteratedDeriv N (fun s ↦ c * (a (x, y, s) * (dyadicPhiSign σ n s : ℂ))) t‖
        ≤ C₀ * ((2 : ℝ) ^ n)⁻¹ ^ N := h1
      _ ≤ C₀ * (4 * ((2 : ℝ) ^ (n + 1))⁻¹ ^ N) := mul_le_mul_of_nonneg_left hpow hC₀0
      _ = 4 * C₀ * ((2 : ℝ) ^ (n + 1))⁻¹ ^ N := by ring
  · have ht4' : 4 < |t| := lt_of_not_ge ht4
    have hopen : IsOpen {s : ℝ | (2 : ℝ) ^ (n + 1) < |s|} :=
      isOpen_lt continuous_const continuous_abs
    have ht_mem : t ∈ {s : ℝ | (2 : ℝ) ^ (n + 1) < |s|} := by
      have hle : (2 : ℝ) ^ (n + 1) ≤ 4 := by
        calc (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = 4 := by norm_num
      exact hle.trans_lt ht4'
    have hev : (fun s ↦ c * (a (x, y, s) * (dyadicPhiSign σ n s : ℂ))) =ᶠ[𝓝 t]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds ht_mem] with s hs
      rw [dyadicPhiSign_eq_zero_of_abs_gt σ n hs]
      simp
    rw [hev.iteratedDeriv_eq N]
    have h0 : iteratedDeriv N (fun _ : ℝ ↦ (0 : ℂ)) t = 0 := by
      interval_cases N <;> simp
    rw [h0, norm_zero]
    exact hrhs_nn

private lemma norm_quadAmpX_op_le {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k)
    {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ 2 a) {C_d : ℝ} (hC_d0 : 0 ≤ C_d)
    (hC_d : ∀ (σ : Bool) {ℓ m n : ℤ}, ℓ ≤ 1 → m ≤ 1 → n ≤ 1 →
      ∀ (c : ℂ), ‖c‖ ≤ 1 → ∀ (x y t : ℝ), |x| ≤ 4 → |y| ≤ 4 → ∀ (N : ℕ), N ≤ 2 →
        ‖iteratedDeriv N (fun s ↦ c * (a (x, y, s) * (dyadicPhiSign σ n s : ℂ))) t‖ ≤
          C_d * ((2 : ℝ) ^ (n + 1))⁻¹ ^ N)
    {lam : ℝ} (hlam : 0 < lam) {ℓ m n : ℤ} (hℓ : ℓ ≤ 1) (hm : m ≤ 1) (hn : n ≤ 1)
    (σx σt : Bool) :
    ‖binomialOscOp k kP kQ (quadAmpX a σx σt ℓ m n) lam
        (continuous_quadAmpX ha.continuous σx σt ℓ m n)
        (hasCompactSupport_quadAmpX a σx σt ℓ m n)‖ ≤
      phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d * (2 : ℝ) ^ ((k : ℝ) / 2) *
        dyadicB k kP lam ℓ m n := by
  set y₁ : ℝ := -(2 : ℝ) ^ (m + 1)
  set y₂ : ℝ := (2 : ℝ) ^ (m + 1)
  set x₁ : ℝ := signLeft σx ℓ
  set x₂ : ℝ := signRight σx ℓ
  set t₁ : ℝ := signLeft σt n
  set t₂ : ℝ := signRight σt n
  set μ : ℝ := ((k - kP : ℕ) : ℝ) * (kP : ℝ) *
    ((2 : ℝ) ^ (ℓ - 1)) ^ (k - kP - 1) * ((2 : ℝ) ^ (n - 1)) ^ (kP - 1)
  have hksub_pos : 0 < k - kP := Nat.sub_pos_of_lt (hPQ.trans hQk)
  have hμ_pos : 0 < μ := by
    have h1 : (0 : ℝ) < (k - kP : ℕ) := by exact_mod_cast hksub_pos
    have h2 : (0 : ℝ) < (kP : ℕ) := by exact_mod_cast hkP
    positivity
  set M_slice : ℝ := phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d * (lam * μ) ^ (-(1 / 2 : ℝ))
  have hM_slice_nn : 0 ≤ M_slice :=
    mul_nonneg (phongSteinConst_nonneg _ _ _) (Real.rpow_nonneg (mul_pos hlam hμ_pos).le _)
  have hslice_op :
      ‖binomialOscOp k kP kQ (quadAmpX a σx σt ℓ m n) lam
          (continuous_quadAmpX ha.continuous σx σt ℓ m n)
          (hasCompactSupport_quadAmpX a σx σt ℓ m n)‖ ≤
        M_slice * Real.sqrt (y₂ - y₁) := by
    refine norm_binomialOscOp_le_of_slice_y k kP kQ lam
      (continuous_quadAmpX ha.continuous σx σt ℓ m n)
      (hasCompactSupport_quadAmpX a σx σt ℓ m n)
      (by dsimp only [y₁, y₂]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (m + 1) by positivity])
      hM_slice_nn ?_ ?_
    · intro x y t hy_out
      have hy0 : dyadicPhi m y = 0 := by
        by_contra hne
        exact hy_out (tsupport_dyadicPhi_subset_Icc m (subset_tsupport _ hne))
      simp [quadAmpX, hy0]
    · intro y hyI
      have hy4 : |y| ≤ 4 := by
        have h1 : |y| ≤ (2 : ℝ) ^ (m + 1) := abs_le.mpr hyI
        have h2 : (2 : ℝ) ^ (m + 1) ≤ 4 := by
          calc (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 4 := by norm_num
        exact h1.trans h2
      have hψ_cd : ContDiff ℝ 2 (Function.uncurry fun x t ↦ quadAmpX a σx σt ℓ m n (x, y, t)) := by
        have hfun : (Function.uncurry fun x t ↦ quadAmpX a σx σt ℓ m n (x, y, t)) =
            fun p : ℝ × ℝ ↦ a (p.1, y, p.2) * (dyadicPhiSign σx ℓ p.1 : ℂ) *
              (dyadicPhi m y : ℂ) * (dyadicPhiSign σt n p.2 : ℂ) := rfl
        rw [hfun]
        refine (((ha.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).mul ?_).mul
          contDiff_const).mul ?_
        · exact (Complex.ofRealCLM.contDiff.comp (contDiff_dyadicPhiSign σx ℓ (n := 2))).comp
            contDiff_fst
        · exact (Complex.ofRealCLM.contDiff.comp (contDiff_dyadicPhiSign σt n (n := 2))).comp
            contDiff_snd
      have hsupp_slice :
          tsupport (Function.uncurry fun x t ↦ quadAmpX a σx σt ℓ m n (x, y, t)) ⊆
            Set.Icc x₁ x₂ ×ˢ Set.Icc t₁ t₂ := by
        refine closure_minimal (fun p hp ↦ ?_) (isClosed_Icc.prod isClosed_Icc)
        rw [Function.mem_support, Function.uncurry_apply_pair, quadAmpX] at hp
        have h123 := left_ne_zero_of_mul hp
        have h12 := left_ne_zero_of_mul h123
        have hxne : dyadicPhiSign σx ℓ p.1 ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h12
        have htne : dyadicPhiSign σt n p.2 ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hp
        exact ⟨tsupport_dyadicPhiSign_subset σx ℓ (subset_tsupport _ hxne),
          tsupport_dyadicPhiSign_subset σt n (subset_tsupport _ htne)⟩
      have hderiv_slice : ∀ (x t : ℝ) (N : ℕ), N ≤ 2 →
          ‖iteratedDeriv N (fun s ↦ quadAmpX a σx σt ℓ m n (x, y, s)) t‖ ≤
            C_d * ((2 : ℝ) ^ (n + 1))⁻¹ ^ N := by
        intro x t N hN
        by_cases hx4 : |x| ≤ 4
        · have heq : (fun s ↦ quadAmpX a σx σt ℓ m n (x, y, s)) =
              fun s ↦ ((dyadicPhiSign σx ℓ x : ℂ) * (dyadicPhi m y : ℂ)) *
                (a (x, y, s) * (dyadicPhiSign σt n s : ℂ)) := by
            ext s; simp only [quadAmpX]; ring
          have hc : ‖(dyadicPhiSign σx ℓ x : ℂ) * (dyadicPhi m y : ℂ)‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            nlinarith [abs_dyadicPhiSign_le_one σx ℓ x, abs_dyadicPhi_le_one m y,
              abs_nonneg (dyadicPhiSign σx ℓ x), abs_nonneg (dyadicPhi m y)]
          rw [heq]
          exact hC_d σt hℓ hm hn _ hc x y t hx4 hy4 N hN
        · have hx4' : 4 < |x| := lt_of_not_ge hx4
          have hxgt : (2 : ℝ) ^ (ℓ + 1) < |x| := by
            calc (2 : ℝ) ^ (ℓ + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
                  zpow_le_zpow_right₀ (by norm_num) (by omega)
              _ = 4 := by norm_num
              _ < |x| := hx4'
          have h0 : (fun s ↦ quadAmpX a σx σt ℓ m n (x, y, s)) = fun _ ↦ (0 : ℂ) := by
            ext s; simp [quadAmpX, dyadicPhiSign_eq_zero_of_abs_gt σx ℓ hxgt]
          rw [h0]
          have hd0 : iteratedDeriv N (fun _ : ℝ ↦ (0 : ℂ)) t = 0 := by
            interval_cases N <;> simp
          rw [hd0, norm_zero]
          exact mul_nonneg hC_d0 (by positivity)
      have hpoly_slice : ∀ x ∈ Set.Icc x₁ x₂, ∃ P : ℝ[X], P.natDegree ≤ k ∧
          ∀ t ∈ Set.Icc t₁ t₂, binomialPhase k kP kQ x y t = P.eval t := fun x _ ↦ by
        obtain ⟨P, hdeg, heval⟩ := exists_poly_binomialPhase hPQ hQk x y
        exact ⟨P, hdeg, fun t _ ↦ heval t⟩
      have hmix_slice : ∀ x ∈ Set.Icc x₁ x₂, ∀ t ∈ Set.Icc t₁ t₂,
          μ ≤ ‖deriv (fun z ↦ deriv (fun s ↦ binomialPhase k kP kQ z y s) t) x‖ ∧
          ‖deriv (fun z ↦ deriv (fun s ↦ binomialPhase k kP kQ z y s) t) x‖ ≤
            (4 : ℝ) ^ (k - 2) * μ := by
        intro x hx t ht
        rw [deriv_deriv_binomialPhase_xt, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
          abs_pow, abs_pow]
        have hx_abs := abs_mem_of_mem_signIcc σx ℓ hx
        have ht_abs := abs_mem_of_mem_signIcc σt n ht
        have hpx := norm_pow_bounds_of_dyadic (r := k - kP - 1) hx_abs.1 hx_abs.2
        have hpt := norm_pow_bounds_of_dyadic (r := kP - 1) ht_abs.1 ht_abs.2
        have hcoef_nn : (0 : ℝ) ≤ ((k - kP : ℕ) : ℝ) * (kP : ℝ) := by positivity
        constructor
        · dsimp only [μ]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpx.1 hcoef_nn) hpt.1
            (by positivity) (by positivity)
        · calc ((k - kP : ℕ) : ℝ) * (kP : ℝ) * |x| ^ (k - kP - 1) * |t| ^ (kP - 1)
              ≤ ((k - kP : ℕ) : ℝ) * (kP : ℝ) * ((2 : ℝ) ^ (ℓ + 1)) ^ (k - kP - 1) *
                  ((2 : ℝ) ^ (n + 1)) ^ (kP - 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpx.2 hcoef_nn) hpt.2
                  (by positivity) (by positivity)
            _ = (4 : ℝ) ^ (k - 2) * μ := by
                rw [zpow_sub_one_pow_mul_four_pow ℓ (k - kP - 1),
                  zpow_sub_one_pow_mul_four_pow n (kP - 1)]
                have hsum_exp : (k - kP - 1) + (kP - 1) = k - 2 := by omega
                have h4eq : (4 : ℝ) ^ (k - kP - 1) * (4 : ℝ) ^ (kP - 1) = (4 : ℝ) ^ (k - 2) := by
                  rw [← pow_add, hsum_exp]
                dsimp only [μ]
                linear_combination
                  (((k - kP : ℕ) : ℝ) * (kP : ℝ) * ((2 : ℝ) ^ (ℓ - 1)) ^ (k - kP - 1) *
                    ((2 : ℝ) ^ (n - 1)) ^ (kP - 1)) * h4eq
      have hps := phongStein_L2_bound (S := fun x t ↦ binomialPhase k kP kQ x y t)
        (contDiff_binomialPhase_xy k kP kQ y) hψ_cd
        (signLeft_le_signRight σt n) (signRight_sub_signLeft_le σt n) hμ_pos
        hsupp_slice hderiv_slice hpoly_slice hmix_slice hlam
      simpa only [phongSteinOp_proof_irrel] using hps
  refine hslice_op.trans ?_
  have hμ_ge :
      ((2 : ℝ) ^ (k - 2))⁻¹ *
        ((2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n)) ≤ μ := by
    have hksub1 : (1 : ℝ) ≤ ((k - kP : ℕ) : ℝ) := by exact_mod_cast hksub_pos
    have hkP1 : (1 : ℝ) ≤ (kP : ℝ) := by exact_mod_cast hkP
    have hcoef1 : (1 : ℝ) ≤ ((k - kP : ℕ) : ℝ) * (kP : ℝ) := by nlinarith
    have hcast1 : ((k - kP - 1 : ℕ) : ℝ) = (k : ℝ) - kP - 1 := by
      have : kP + 1 ≤ k := by omega
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    have hcast2 : ((kP - 1 : ℕ) : ℝ) = (kP : ℝ) - 1 := by
      rw [Nat.cast_sub hkP]; norm_num
    have hprod_eq :
        ((2 : ℝ) ^ (ℓ - 1)) ^ (k - kP - 1) * ((2 : ℝ) ^ (n - 1)) ^ (kP - 1) =
          ((2 : ℝ) ^ (k - 2))⁻¹ *
            ((2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n)) := by
      rw [zpow_sub_one_pow_eq ℓ (k - kP - 1), zpow_sub_one_pow_eq n (kP - 1),
        ← rpow_eq_zpow_pow ℓ (k - kP - 1), ← rpow_eq_zpow_pow n (kP - 1), hcast1, hcast2]
      have h2exp : ((2 : ℝ) ^ (k - kP - 1))⁻¹ * ((2 : ℝ) ^ (kP - 1))⁻¹ =
          ((2 : ℝ) ^ (k - 2))⁻¹ := by
        rw [← mul_inv, ← pow_add, show (k - kP - 1) + (kP - 1) = k - 2 by omega]
      linear_combination
        ((2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n)) * h2exp
    dsimp only [μ]
    calc ((2 : ℝ) ^ (k - 2))⁻¹ *
            ((2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n))
        = 1 * (((2 : ℝ) ^ (ℓ - 1)) ^ (k - kP - 1) * ((2 : ℝ) ^ (n - 1)) ^ (kP - 1)) := by
            rw [one_mul, hprod_eq]
      _ ≤ (((k - kP : ℕ) : ℝ) * (kP : ℝ)) *
            (((2 : ℝ) ^ (ℓ - 1)) ^ (k - kP - 1) * ((2 : ℝ) ^ (n - 1)) ^ (kP - 1)) :=
            mul_le_mul_of_nonneg_right hcoef1 (by positivity)
      _ = ((k - kP : ℕ) : ℝ) * (kP : ℝ) * ((2 : ℝ) ^ (ℓ - 1)) ^ (k - kP - 1) *
            ((2 : ℝ) ^ (n - 1)) ^ (kP - 1) := by ring
  have hlamμ_le : (lam * μ) ^ (-(1 / 2 : ℝ)) ≤
      (2 : ℝ) ^ (((k : ℝ) - 2) / 2) *
        (lam * (2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n)) ^
          (-(1 / 2 : ℝ)) := by
    have hmul_le : ((2 : ℝ) ^ (k - 2))⁻¹ *
        (lam * (2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n)) ≤
        lam * μ := by
      calc ((2 : ℝ) ^ (k - 2))⁻¹ *
              (lam * (2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n))
          = lam * (((2 : ℝ) ^ (k - 2))⁻¹ *
              ((2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n))) := by ring
        _ ≤ lam * μ := mul_le_mul_of_nonneg_left hμ_ge hlam.le
    calc (lam * μ) ^ (-(1 / 2 : ℝ))
        ≤ (((2 : ℝ) ^ (k - 2))⁻¹ *
            (lam * (2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n))) ^
            (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hmul_le (by norm_num)
      _ = (((2 : ℝ) ^ (k - 2))⁻¹) ^ (-(1 / 2 : ℝ)) *
            (lam * (2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n)) ^
              (-(1 / 2 : ℝ)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (((k : ℝ) - 2) / 2) *
            (lam * (2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n)) ^
              (-(1 / 2 : ℝ)) := by
          congr 1
          rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
            ← Real.rpow_natCast (2 : ℝ) (k - 2), ← Real.rpow_mul (by positivity)]
          congr 1
          have hk2 : 2 ≤ k := by omega
          rw [Nat.cast_sub hk2]; norm_num; ring
  have hsqrt_y : Real.sqrt (y₂ - y₁) = 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
    have hsub : y₂ - y₁ = (2 : ℝ) ^ (m + 2) := by
      dsimp only [y₁, y₂]
      rw [show m + 2 = (m + 1) + 1 by omega, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) (m + 1)]
      ring
    rw [hsub, Real.sqrt_eq_rpow, ← Real.rpow_intCast (2 : ℝ) (m + 2),
      ← Real.rpow_mul (by positivity)]
    have hexp : ((m + 2 : ℤ) : ℝ) * (1 / 2 : ℝ) = 1 + (m : ℝ) / 2 := by push_cast; ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have h2pow_eq : (2 : ℝ) ^ (((k : ℝ) - 2) / 2) * 2 = (2 : ℝ) ^ ((k : ℝ) / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  dsimp only [M_slice]
  rw [hsqrt_y, dyadicB_def]
  calc phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d * (lam * μ) ^ (-(1 / 2 : ℝ)) *
          (2 * (2 : ℝ) ^ ((m : ℝ) / 2))
      ≤ phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d *
          ((2 : ℝ) ^ (((k : ℝ) - 2) / 2) *
            (lam * (2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n)) ^
              (-(1 / 2 : ℝ))) *
          (2 * (2 : ℝ) ^ ((m : ℝ) / 2)) := by
        gcongr
        exact phongSteinConst_nonneg _ _ _
    _ = phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d * ((2 : ℝ) ^ (((k : ℝ) - 2) / 2) * 2) *
          ((lam * (2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n)) ^
            (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((m : ℝ) / 2)) := by ring
    _ = phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d * (2 : ℝ) ^ ((k : ℝ) / 2) *
          ((lam * (2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n)) ^
            (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((m : ℝ) / 2)) := by rw [h2pow_eq]

private lemma norm_quadAmpY_op_le {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k)
    {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ 2 a) {C_d : ℝ} (hC_d0 : 0 ≤ C_d)
    (hC_d : ∀ (σ : Bool) {ℓ m n : ℤ}, ℓ ≤ 1 → m ≤ 1 → n ≤ 1 →
      ∀ (c : ℂ), ‖c‖ ≤ 1 → ∀ (x y t : ℝ), |x| ≤ 4 → |y| ≤ 4 → ∀ (N : ℕ), N ≤ 2 →
        ‖iteratedDeriv N (fun s ↦ c * (a (x, y, s) * (dyadicPhiSign σ n s : ℂ))) t‖ ≤
          C_d * ((2 : ℝ) ^ (n + 1))⁻¹ ^ N)
    {lam : ℝ} (hlam : 0 < lam) {ℓ m n : ℤ} (hℓ : ℓ ≤ 1) (hm : m ≤ 1) (hn : n ≤ 1)
    (σy σt : Bool) :
    ‖binomialOscOp k kP kQ (quadAmpY a σy σt ℓ m n) lam
        (continuous_quadAmpY ha.continuous σy σt ℓ m n)
        (hasCompactSupport_quadAmpY a σy σt ℓ m n)‖ ≤
      phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d * (2 : ℝ) ^ ((k : ℝ) / 2) *
        dyadicC k kQ lam ℓ m n := by
  set x₁ : ℝ := -(2 : ℝ) ^ (ℓ + 1)
  set x₂ : ℝ := (2 : ℝ) ^ (ℓ + 1)
  set y₁ : ℝ := signLeft σy m
  set y₂ : ℝ := signRight σy m
  set t₁ : ℝ := signLeft σt n
  set t₂ : ℝ := signRight σt n
  set μ : ℝ := ((k - kQ : ℕ) : ℝ) * (kQ : ℝ) *
    ((2 : ℝ) ^ (m - 1)) ^ (k - kQ - 1) * ((2 : ℝ) ^ (n - 1)) ^ (kQ - 1)
  have hksub_pos : 0 < k - kQ := Nat.sub_pos_of_lt hQk
  have hkQ_pos : 1 ≤ kQ := by omega
  have hμ_pos : 0 < μ := by
    have h1 : (0 : ℝ) < (k - kQ : ℕ) := by exact_mod_cast hksub_pos
    have h2 : (0 : ℝ) < (kQ : ℕ) := by exact_mod_cast hkQ_pos
    positivity
  set M_slice : ℝ := phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d * (lam * μ) ^ (-(1 / 2 : ℝ))
  have hM_slice_nn : 0 ≤ M_slice :=
    mul_nonneg (phongSteinConst_nonneg _ _ _) (Real.rpow_nonneg (mul_pos hlam hμ_pos).le _)
  have hslice_op :
      ‖binomialOscOp k kP kQ (quadAmpY a σy σt ℓ m n) lam
          (continuous_quadAmpY ha.continuous σy σt ℓ m n)
          (hasCompactSupport_quadAmpY a σy σt ℓ m n)‖ ≤
        M_slice * Real.sqrt (x₂ - x₁) := by
    refine norm_binomialOscOp_le_of_slice_x k kP kQ lam
      (continuous_quadAmpY ha.continuous σy σt ℓ m n)
      (hasCompactSupport_quadAmpY a σy σt ℓ m n)
      (by dsimp only [x₁, x₂]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (ℓ + 1) by positivity])
      hM_slice_nn ?_ ?_
    · intro x y t hx_out
      have hx0 : dyadicPhi ℓ x = 0 := by
        by_contra hne
        exact hx_out (tsupport_dyadicPhi_subset_Icc ℓ (subset_tsupport _ hne))
      simp [quadAmpY, hx0]
    · intro x hxI
      have hx4 : |x| ≤ 4 := by
        have h1 : |x| ≤ (2 : ℝ) ^ (ℓ + 1) := abs_le.mpr hxI
        have h2 : (2 : ℝ) ^ (ℓ + 1) ≤ 4 := by
          calc (2 : ℝ) ^ (ℓ + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 4 := by norm_num
        exact h1.trans h2
      have hψ_cd : ContDiff ℝ 2 (Function.uncurry fun y t ↦ quadAmpY a σy σt ℓ m n (x, y, t)) := by
        have hfun : (Function.uncurry fun y t ↦ quadAmpY a σy σt ℓ m n (x, y, t)) =
            fun p : ℝ × ℝ ↦ a (x, p.1, p.2) * (dyadicPhi ℓ x : ℂ) *
              (dyadicPhiSign σy m p.1 : ℂ) * (dyadicPhiSign σt n p.2 : ℂ) := rfl
        rw [hfun]
        refine (((ha.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))).mul
          contDiff_const).mul ?_).mul ?_
        · exact (Complex.ofRealCLM.contDiff.comp (contDiff_dyadicPhiSign σy m (n := 2))).comp
            contDiff_fst
        · exact (Complex.ofRealCLM.contDiff.comp (contDiff_dyadicPhiSign σt n (n := 2))).comp
            contDiff_snd
      have hsupp_slice :
          tsupport (Function.uncurry fun y t ↦ quadAmpY a σy σt ℓ m n (x, y, t)) ⊆
            Set.Icc y₁ y₂ ×ˢ Set.Icc t₁ t₂ := by
        refine closure_minimal (fun p hp ↦ ?_) (isClosed_Icc.prod isClosed_Icc)
        rw [Function.mem_support, Function.uncurry_apply_pair, quadAmpY] at hp
        have h123 := left_ne_zero_of_mul hp
        have hyne : dyadicPhiSign σy m p.1 ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h123
        have htne : dyadicPhiSign σt n p.2 ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hp
        exact ⟨tsupport_dyadicPhiSign_subset σy m (subset_tsupport _ hyne),
          tsupport_dyadicPhiSign_subset σt n (subset_tsupport _ htne)⟩
      have hderiv_slice : ∀ (y t : ℝ) (N : ℕ), N ≤ 2 →
          ‖iteratedDeriv N (fun s ↦ quadAmpY a σy σt ℓ m n (x, y, s)) t‖ ≤
            C_d * ((2 : ℝ) ^ (n + 1))⁻¹ ^ N := by
        intro y t N hN
        by_cases hy4 : |y| ≤ 4
        · have heq : (fun s ↦ quadAmpY a σy σt ℓ m n (x, y, s)) =
              fun s ↦ ((dyadicPhi ℓ x : ℂ) * (dyadicPhiSign σy m y : ℂ)) *
                (a (x, y, s) * (dyadicPhiSign σt n s : ℂ)) := by
            ext s; simp only [quadAmpY]; ring
          have hc : ‖(dyadicPhi ℓ x : ℂ) * (dyadicPhiSign σy m y : ℂ)‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            nlinarith [abs_dyadicPhi_le_one ℓ x, abs_dyadicPhiSign_le_one σy m y,
              abs_nonneg (dyadicPhi ℓ x), abs_nonneg (dyadicPhiSign σy m y)]
          rw [heq]
          exact hC_d σt hℓ hm hn _ hc x y t hx4 hy4 N hN
        · have hy4' : 4 < |y| := lt_of_not_ge hy4
          have hygt : (2 : ℝ) ^ (m + 1) < |y| := by
            calc (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
                  zpow_le_zpow_right₀ (by norm_num) (by omega)
              _ = 4 := by norm_num
              _ < |y| := hy4'
          have h0 : (fun s ↦ quadAmpY a σy σt ℓ m n (x, y, s)) = fun _ ↦ (0 : ℂ) := by
            ext s; simp [quadAmpY, dyadicPhiSign_eq_zero_of_abs_gt σy m hygt]
          rw [h0]
          have hd0 : iteratedDeriv N (fun _ : ℝ ↦ (0 : ℂ)) t = 0 := by
            interval_cases N <;> simp
          rw [hd0, norm_zero]
          exact mul_nonneg hC_d0 (by positivity)
      have hpoly_slice : ∀ y ∈ Set.Icc y₁ y₂, ∃ P : ℝ[X], P.natDegree ≤ k ∧
          ∀ t ∈ Set.Icc t₁ t₂, binomialPhase k kP kQ x y t = P.eval t := fun y _ ↦ by
        obtain ⟨P, hdeg, heval⟩ := exists_poly_binomialPhase hPQ hQk x y
        exact ⟨P, hdeg, fun t _ ↦ heval t⟩
      have hmix_slice : ∀ y ∈ Set.Icc y₁ y₂, ∀ t ∈ Set.Icc t₁ t₂,
          μ ≤ ‖deriv (fun z ↦ deriv (fun s ↦ binomialPhase k kP kQ x z s) t) y‖ ∧
          ‖deriv (fun z ↦ deriv (fun s ↦ binomialPhase k kP kQ x z s) t) y‖ ≤
            (4 : ℝ) ^ (k - 2) * μ := by
        intro y hy t ht
        rw [deriv_deriv_binomialPhase_yt, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
          abs_pow, abs_pow]
        have hy_abs := abs_mem_of_mem_signIcc σy m hy
        have ht_abs := abs_mem_of_mem_signIcc σt n ht
        have hpy := norm_pow_bounds_of_dyadic (r := k - kQ - 1) hy_abs.1 hy_abs.2
        have hpt := norm_pow_bounds_of_dyadic (r := kQ - 1) ht_abs.1 ht_abs.2
        have hcoef_nn : (0 : ℝ) ≤ ((k - kQ : ℕ) : ℝ) * (kQ : ℝ) := by positivity
        constructor
        · dsimp only [μ]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpy.1 hcoef_nn) hpt.1
            (by positivity) (by positivity)
        · calc ((k - kQ : ℕ) : ℝ) * (kQ : ℝ) * |y| ^ (k - kQ - 1) * |t| ^ (kQ - 1)
              ≤ ((k - kQ : ℕ) : ℝ) * (kQ : ℝ) * ((2 : ℝ) ^ (m + 1)) ^ (k - kQ - 1) *
                  ((2 : ℝ) ^ (n + 1)) ^ (kQ - 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpy.2 hcoef_nn) hpt.2
                  (by positivity) (by positivity)
            _ = (4 : ℝ) ^ (k - 2) * μ := by
                rw [zpow_sub_one_pow_mul_four_pow m (k - kQ - 1),
                  zpow_sub_one_pow_mul_four_pow n (kQ - 1)]
                have hsum_exp : (k - kQ - 1) + (kQ - 1) = k - 2 := by omega
                have h4eq : (4 : ℝ) ^ (k - kQ - 1) * (4 : ℝ) ^ (kQ - 1) = (4 : ℝ) ^ (k - 2) := by
                  rw [← pow_add, hsum_exp]
                dsimp only [μ]
                linear_combination
                  (((k - kQ : ℕ) : ℝ) * (kQ : ℝ) * ((2 : ℝ) ^ (m - 1)) ^ (k - kQ - 1) *
                    ((2 : ℝ) ^ (n - 1)) ^ (kQ - 1)) * h4eq
      have hps := phongStein_L2_bound (S := fun y t ↦ binomialPhase k kP kQ x y t)
        (contDiff_binomialPhase_yx k kP kQ x) hψ_cd
        (signLeft_le_signRight σt n) (signRight_sub_signLeft_le σt n) hμ_pos
        hsupp_slice hderiv_slice hpoly_slice hmix_slice hlam
      simpa only [phongSteinOp_proof_irrel] using hps
  refine hslice_op.trans ?_
  have hμ_ge :
      ((2 : ℝ) ^ (k - 2))⁻¹ *
        ((2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n)) ≤ μ := by
    have hksub1 : (1 : ℝ) ≤ ((k - kQ : ℕ) : ℝ) := by exact_mod_cast hksub_pos
    have hkQ1 : (1 : ℝ) ≤ (kQ : ℝ) := by exact_mod_cast hkQ_pos
    have hcoef1 : (1 : ℝ) ≤ ((k - kQ : ℕ) : ℝ) * (kQ : ℝ) := by nlinarith
    have hcast1 : ((k - kQ - 1 : ℕ) : ℝ) = (k : ℝ) - kQ - 1 := by
      have : kQ + 1 ≤ k := by omega
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    have hcast2 : ((kQ - 1 : ℕ) : ℝ) = (kQ : ℝ) - 1 := by
      rw [Nat.cast_sub hkQ_pos]; norm_num
    have hprod_eq :
        ((2 : ℝ) ^ (m - 1)) ^ (k - kQ - 1) * ((2 : ℝ) ^ (n - 1)) ^ (kQ - 1) =
          ((2 : ℝ) ^ (k - 2))⁻¹ *
            ((2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n)) := by
      rw [zpow_sub_one_pow_eq m (k - kQ - 1), zpow_sub_one_pow_eq n (kQ - 1),
        ← rpow_eq_zpow_pow m (k - kQ - 1), ← rpow_eq_zpow_pow n (kQ - 1), hcast1, hcast2]
      have h2exp : ((2 : ℝ) ^ (k - kQ - 1))⁻¹ * ((2 : ℝ) ^ (kQ - 1))⁻¹ =
          ((2 : ℝ) ^ (k - 2))⁻¹ := by
        rw [← mul_inv, ← pow_add, show (k - kQ - 1) + (kQ - 1) = k - 2 by omega]
      linear_combination
        ((2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n)) * h2exp
    dsimp only [μ]
    calc ((2 : ℝ) ^ (k - 2))⁻¹ *
            ((2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n))
        = 1 * (((2 : ℝ) ^ (m - 1)) ^ (k - kQ - 1) * ((2 : ℝ) ^ (n - 1)) ^ (kQ - 1)) := by
            rw [one_mul, hprod_eq]
      _ ≤ (((k - kQ : ℕ) : ℝ) * (kQ : ℝ)) *
            (((2 : ℝ) ^ (m - 1)) ^ (k - kQ - 1) * ((2 : ℝ) ^ (n - 1)) ^ (kQ - 1)) :=
            mul_le_mul_of_nonneg_right hcoef1 (by positivity)
      _ = ((k - kQ : ℕ) : ℝ) * (kQ : ℝ) * ((2 : ℝ) ^ (m - 1)) ^ (k - kQ - 1) *
            ((2 : ℝ) ^ (n - 1)) ^ (kQ - 1) := by ring
  have hlamμ_le : (lam * μ) ^ (-(1 / 2 : ℝ)) ≤
      (2 : ℝ) ^ (((k : ℝ) - 2) / 2) *
        (lam * (2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n)) ^
          (-(1 / 2 : ℝ)) := by
    have hmul_le : ((2 : ℝ) ^ (k - 2))⁻¹ *
        (lam * (2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n)) ≤
        lam * μ := by
      calc ((2 : ℝ) ^ (k - 2))⁻¹ *
              (lam * (2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n))
          = lam * (((2 : ℝ) ^ (k - 2))⁻¹ *
              ((2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n))) := by ring
        _ ≤ lam * μ := mul_le_mul_of_nonneg_left hμ_ge hlam.le
    calc (lam * μ) ^ (-(1 / 2 : ℝ))
        ≤ (((2 : ℝ) ^ (k - 2))⁻¹ *
            (lam * (2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n))) ^
            (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hmul_le (by norm_num)
      _ = (((2 : ℝ) ^ (k - 2))⁻¹) ^ (-(1 / 2 : ℝ)) *
            (lam * (2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n)) ^
              (-(1 / 2 : ℝ)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (((k : ℝ) - 2) / 2) *
            (lam * (2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n)) ^
              (-(1 / 2 : ℝ)) := by
          congr 1
          rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
            ← Real.rpow_natCast (2 : ℝ) (k - 2), ← Real.rpow_mul (by positivity)]
          congr 1
          have hk2 : 2 ≤ k := by omega
          rw [Nat.cast_sub hk2]; norm_num; ring
  have hsqrt_x : Real.sqrt (x₂ - x₁) = 2 * (2 : ℝ) ^ ((ℓ : ℝ) / 2) := by
    have hsub : x₂ - x₁ = (2 : ℝ) ^ (ℓ + 2) := by
      dsimp only [x₁, x₂]
      rw [show ℓ + 2 = (ℓ + 1) + 1 by omega, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) (ℓ + 1)]
      ring
    rw [hsub, Real.sqrt_eq_rpow, ← Real.rpow_intCast (2 : ℝ) (ℓ + 2),
      ← Real.rpow_mul (by positivity)]
    have hexp : ((ℓ + 2 : ℤ) : ℝ) * (1 / 2 : ℝ) = 1 + (ℓ : ℝ) / 2 := by push_cast; ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have h2pow_eq : (2 : ℝ) ^ (((k : ℝ) - 2) / 2) * 2 = (2 : ℝ) ^ ((k : ℝ) / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  dsimp only [M_slice]
  rw [hsqrt_x, dyadicC_def]
  calc phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d * (lam * μ) ^ (-(1 / 2 : ℝ)) *
          (2 * (2 : ℝ) ^ ((ℓ : ℝ) / 2))
      ≤ phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d *
          ((2 : ℝ) ^ (((k : ℝ) - 2) / 2) *
            (lam * (2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n)) ^
              (-(1 / 2 : ℝ))) *
          (2 * (2 : ℝ) ^ ((ℓ : ℝ) / 2)) := by
        gcongr
        exact phongSteinConst_nonneg _ _ _
    _ = phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d * ((2 : ℝ) ^ (((k : ℝ) - 2) / 2) * 2) *
          ((lam * (2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n)) ^
            (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((ℓ : ℝ) / 2)) := by ring
    _ = phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d * (2 : ℝ) ^ ((k : ℝ) / 2) *
          ((lam * (2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n)) ^
            (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((ℓ : ℝ) / 2)) := by rw [h2pow_eq]

/-- First oscillatory bound $\|T_\lambda^{\ell,m,n}\| \le C B_{\ell,m,n}$ obtained by freezing
$y$ and applying `MeasureTheory.phongStein_L2_bound` in $(x, t)$. -/
theorem norm_dyadicOscOp_le_dyadicB {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k)
    {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ 2 a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam →
      ∀ {ℓ m n : ℤ}, ℓ ≤ 1 → m ≤ 1 → n ≤ 1 →
        ‖dyadicOscOp k kP kQ a lam ha.continuous ℓ m n‖ ≤ C * dyadicB k kP lam ℓ m n := by
  obtain ⟨C_d, hC_d0, hC_d⟩ := exists_norm_iteratedDeriv_quad_t_le ha
  set K := phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d * (2 : ℝ) ^ ((k : ℝ) / 2)
  have hK0 : 0 ≤ K := mul_nonneg (phongSteinConst_nonneg _ _ _) (by positivity)
  refine ⟨4 * K + 1, by positivity, fun {lam} hlam {ℓ m n} hℓ hm hn ↦ ?_⟩
  have hsplit : dyadicOscOp k kP kQ a lam ha.continuous ℓ m n =
      (binomialOscOp k kP kQ (quadAmpX a true true ℓ m n) lam
          (continuous_quadAmpX ha.continuous true true ℓ m n)
          (hasCompactSupport_quadAmpX a true true ℓ m n) +
        binomialOscOp k kP kQ (quadAmpX a true false ℓ m n) lam
          (continuous_quadAmpX ha.continuous true false ℓ m n)
          (hasCompactSupport_quadAmpX a true false ℓ m n)) +
      (binomialOscOp k kP kQ (quadAmpX a false true ℓ m n) lam
          (continuous_quadAmpX ha.continuous false true ℓ m n)
          (hasCompactSupport_quadAmpX a false true ℓ m n) +
        binomialOscOp k kP kQ (quadAmpX a false false ℓ m n) lam
          (continuous_quadAmpX ha.continuous false false ℓ m n)
          (hasCompactSupport_quadAmpX a false false ℓ m n)) := by
    rw [dyadicOscOp_def, ← binomialOscOp_add_amp, ← binomialOscOp_add_amp,
      ← binomialOscOp_add_amp]
    exact binomialOscOp_congr_amp k kP kQ _ _ lam _ _ _ _ fun x y t _ _ _ ↦ by
      rw [dyadicAmp_eq_sum_quadAmpX a ℓ m n]
  rw [hsplit]
  have h1 := norm_quadAmpX_op_le hkP hPQ hQk ha hC_d0 hC_d hlam hℓ hm hn true true
  have h2 := norm_quadAmpX_op_le hkP hPQ hQk ha hC_d0 hC_d hlam hℓ hm hn true false
  have h3 := norm_quadAmpX_op_le hkP hPQ hQk ha hC_d0 hC_d hlam hℓ hm hn false true
  have h4 := norm_quadAmpX_op_le hkP hPQ hQk ha hC_d0 hC_d hlam hℓ hm hn false false
  have hBpos : 0 < dyadicB k kP lam ℓ m n := dyadicB_pos k kP hlam ℓ m n
  calc ‖(_ + _) + (_ + _)‖
      ≤ ‖_ + _‖ + ‖_ + _‖ := norm_add_le _ _
    _ ≤ (‖_‖ + ‖_‖) + (‖_‖ + ‖_‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ (K * dyadicB k kP lam ℓ m n + K * dyadicB k kP lam ℓ m n) +
          (K * dyadicB k kP lam ℓ m n + K * dyadicB k kP lam ℓ m n) :=
        add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
    _ = 4 * K * dyadicB k kP lam ℓ m n := by ring
    _ ≤ (4 * K + 1) * dyadicB k kP lam ℓ m n :=
        mul_le_mul_of_nonneg_right (by linarith) hBpos.le

/-- Second oscillatory bound $\|T_\lambda^{\ell,m,n}\| \le C C_{\ell,m,n}$ obtained by freezing
$x$ and applying `MeasureTheory.phongStein_L2_bound` in $(y, t)$. -/
theorem norm_dyadicOscOp_le_dyadicC {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k)
    {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ 2 a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam →
      ∀ {ℓ m n : ℤ}, ℓ ≤ 1 → m ≤ 1 → n ≤ 1 →
        ‖dyadicOscOp k kP kQ a lam ha.continuous ℓ m n‖ ≤ C * dyadicC k kQ lam ℓ m n := by
  obtain ⟨C_d, hC_d0, hC_d⟩ := exists_norm_iteratedDeriv_quad_t_le ha
  set K := phongSteinConst k ((4 : ℝ) ^ (k - 2)) C_d * (2 : ℝ) ^ ((k : ℝ) / 2)
  have hK0 : 0 ≤ K := mul_nonneg (phongSteinConst_nonneg _ _ _) (by positivity)
  refine ⟨4 * K + 1, by positivity, fun {lam} hlam {ℓ m n} hℓ hm hn ↦ ?_⟩
  have hsplit : dyadicOscOp k kP kQ a lam ha.continuous ℓ m n =
      (binomialOscOp k kP kQ (quadAmpY a true true ℓ m n) lam
          (continuous_quadAmpY ha.continuous true true ℓ m n)
          (hasCompactSupport_quadAmpY a true true ℓ m n) +
        binomialOscOp k kP kQ (quadAmpY a true false ℓ m n) lam
          (continuous_quadAmpY ha.continuous true false ℓ m n)
          (hasCompactSupport_quadAmpY a true false ℓ m n)) +
      (binomialOscOp k kP kQ (quadAmpY a false true ℓ m n) lam
          (continuous_quadAmpY ha.continuous false true ℓ m n)
          (hasCompactSupport_quadAmpY a false true ℓ m n) +
        binomialOscOp k kP kQ (quadAmpY a false false ℓ m n) lam
          (continuous_quadAmpY ha.continuous false false ℓ m n)
          (hasCompactSupport_quadAmpY a false false ℓ m n)) := by
    rw [dyadicOscOp_def, ← binomialOscOp_add_amp, ← binomialOscOp_add_amp,
      ← binomialOscOp_add_amp]
    exact binomialOscOp_congr_amp k kP kQ _ _ lam _ _ _ _ fun x y t _ _ _ ↦ by
      rw [dyadicAmp_eq_sum_quadAmpY a ℓ m n]
  rw [hsplit]
  have h1 := norm_quadAmpY_op_le hkP hPQ hQk ha hC_d0 hC_d hlam hℓ hm hn true true
  have h2 := norm_quadAmpY_op_le hkP hPQ hQk ha hC_d0 hC_d hlam hℓ hm hn true false
  have h3 := norm_quadAmpY_op_le hkP hPQ hQk ha hC_d0 hC_d hlam hℓ hm hn false true
  have h4 := norm_quadAmpY_op_le hkP hPQ hQk ha hC_d0 hC_d hlam hℓ hm hn false false
  have hCpos : 0 < dyadicC k kQ lam ℓ m n := dyadicC_pos k kQ hlam ℓ m n
  calc ‖(_ + _) + (_ + _)‖
      ≤ ‖_ + _‖ + ‖_ + _‖ := norm_add_le _ _
    _ ≤ (‖_‖ + ‖_‖) + (‖_‖ + ‖_‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ (K * dyadicC k kQ lam ℓ m n + K * dyadicC k kQ lam ℓ m n) +
          (K * dyadicC k kQ lam ℓ m n + K * dyadicC k kQ lam ℓ m n) :=
        add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
    _ = 4 * K * dyadicC k kQ lam ℓ m n := by ring
    _ ≤ (4 * K + 1) * dyadicC k kQ lam ℓ m n :=
        mul_le_mul_of_nonneg_right (by linarith) hCpos.le

/-- Oscillatory dyadic bound
$\|T_\lambda^{\ell,m,n}\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)} \le
C\,\min\{B_{\ell,m,n},\,C_{\ell,m,n}\}$ uniformly in $\lambda > 0$ and
$\ell, m, n \le 1$. -/
theorem norm_dyadicOscOp_le_osc {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ)
    (hQk : kQ < k) {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ 2 a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam →
      ∀ {ℓ m n : ℤ}, ℓ ≤ 1 → m ≤ 1 → n ≤ 1 →
        ‖dyadicOscOp k kP kQ a lam ha.continuous ℓ m n‖ ≤
          C * min (dyadicB k kP lam ℓ m n) (dyadicC k kQ lam ℓ m n) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := norm_dyadicOscOp_le_dyadicB hkP hPQ hQk ha
  obtain ⟨C₂, hC₂0, hC₂⟩ := norm_dyadicOscOp_le_dyadicC hkP hPQ hQk ha
  set C := max C₁ C₂
  have hC0 : 0 < C := lt_max_of_lt_left hC₁0
  refine ⟨C, hC0, fun {lam} hlam {ℓ m n} hℓ hm hn ↦ ?_⟩
  rw [mul_min_of_nonneg _ _ hC0.le]
  refine le_min ?_ ?_
  · exact (hC₁ hlam hℓ hm hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (dyadicB_pos k kP hlam ℓ m n).le)
  · exact (hC₂ hlam hℓ hm hn).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (dyadicC_pos k kQ hlam ℓ m n).le)

end OscillatoryBound

end Papers.arxiv_2608_08683
