module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Pinball Loss and Subgradient Optimality for C-SymmPI

This module formalizes the quantile regression pinball loss, empirical quantile characterization
for constant thresholds, convex directional-differentiability regularizer assumptions, and
bidirectional first-order subgradient optimality conditions for regularized weighted pinball loss
minimization from `arXiv:2605.17934v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_17934.pinballLoss`: the quantile regression pinball loss
  $\ell_\alpha(t, s) = \alpha \max(t - s, 0) + (1 - \alpha) \max(s - t, 0)$, together with its
  non-negativity, convexity, 1-Lipschitz continuity, and exact Fenchel-dual subgradient
  characterization (`mul_sub_le_pinballLoss`, `mul_sub_eq_pinballLoss_iff`).
* `Papers.arxiv_2605_17934.isMin_sum_pinballLoss_const_iff` and
  `Papers.arxiv_2605_17934.isMin_avg_pinballLoss_const_iff`: Koenker–Bassett characterization of
  constant-threshold minimizers of weighted and orbit-averaged empirical pinball loss as empirical
  $(1 - \alpha)$-quantiles.
* `Papers.arxiv_2605_17934.HasDirectionalDeriv`, `Papers.arxiv_2605_17934.dirDeriv`, and
  `Papers.arxiv_2605_17934.IsConvexDirDiff`: convexity and directional differentiability
  assumptions on the regularizer functional $\mathcal{R} : (\mathcal{O} \to \mathbb{R}) \to
  \mathbb{R}$, instantiated on the zero regularizer and weighted squared $L^2$ regularizers, along
  with the convex difference-quotient subgradient inequality
  `HasDirectionalDeriv.le_sub_of_convexOn`.
* `Papers.arxiv_2605_17934.convexOn_weightedPinballObj`,
  `Papers.arxiv_2605_17934.isMin_iff_forall_line_perturbation`,
  `Papers.arxiv_2605_17934.isMin_iff_nonneg_rightDeriv`, and
  `Papers.arxiv_2605_17934.isMin_weightedPinballObj_iff_subgrad`: convexity of the regularized
  weighted pinball objective and the full equivalence between global optimality, line-perturbation
  optimality, non-negative right-hand directional derivatives, and the first-order subgradient
  optimality equation.
* `Papers.arxiv_2605_17934.exists_subgrad_pinball_optimality` and
  `Papers.arxiv_2605_17934.abs_sum_pinball_first_order_add_dirDeriv_le`: first-order subgradient
  optimality witness and interpolation residual bound.

## Source correspondence

* Section 3.1 (`\label{sec:prediction_region}`, `method.tex:10-18`) -> `pinballLoss`,
  `isMin_sum_pinballLoss_const_iff`,
  `isMin_avg_pinballLoss_const_iff`, `IsConvexDirDiff`, `isConvexDirDiff_zero`,
  `isConvexDirDiff_weightedSqNorm`
* Appendix G.2 (`\label{sec:proof_coverage}`, `appendix.tex:518-538`) ->
  `convexOn_weightedPinballObj`,
  `isMin_iff_forall_line_perturbation`, `isMin_iff_nonneg_rightDeriv`,
  `isMin_weightedPinballObj_iff_subgrad`, `exists_subgrad_pinball_optimality`,
  `abs_sum_pinball_first_order_add_dirDeriv_le`
-/

public section

namespace Papers.arxiv_2605_17934

open scoped BigOperators

/-! ### Section 1: Pinball Loss, Subgradient Inequality, and Scalar Empirical Quantiles -/

/-- The quantile regression pinball loss
$\ell_\alpha(t, s) = \alpha \max(t - s, 0) + (1 - \alpha) \max(s - t, 0)$. -/
def pinballLoss (α t s : ℝ) : ℝ := α * max (t - s) 0 + (1 - α) * max (s - t) 0

theorem pinballLoss_def (α t s : ℝ) :
    pinballLoss α t s = α * max (t - s) 0 + (1 - α) * max (s - t) 0 := by
  rw [pinballLoss]

/-- The pinball loss is non-negative whenever $0 \le \alpha \le 1$. -/
theorem pinballLoss_nonneg {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (t s : ℝ) :
    0 ≤ pinballLoss α t s := by
  rw [pinballLoss_def]
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  positivity

/-- When $t \le s$, the pinball loss simplifies to $(1 - \alpha)(s - t)$. -/
theorem pinballLoss_eq_of_le (α t s : ℝ) (h : t ≤ s) :
    pinballLoss α t s = (1 - α) * (s - t) := by
  rw [pinballLoss_def, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
  ring

/-- When $s \le t$, the pinball loss simplifies to $\alpha (t - s)$. -/
theorem pinballLoss_eq_of_ge (α t s : ℝ) (h : s ≤ t) :
    pinballLoss α t s = α * (t - s) := by
  rw [pinballLoss_def, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
  ring

/-- At $t = s$, the pinball loss vanishes. -/
@[simp, grind =]
theorem pinballLoss_self (α s : ℝ) : pinballLoss α s s = 0 := by simp [pinballLoss_def]

/-- Algebraic decomposition $\ell_\alpha(t, s) = \alpha(t - s) + \max(s - t, 0)$. -/
theorem pinballLoss_eq_add_max (α t s : ℝ) :
    pinballLoss α t s = α * (t - s) + max (s - t) 0 := by
  rcases le_total t s with h | h
  · rw [pinballLoss_eq_of_le α t s h, max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [pinballLoss_eq_of_ge α t s h, max_eq_right (sub_nonpos.mpr h)]; ring

/-- Fenchel-dual inequality for the pinball loss: for any multiplier
$\lambda \in [-\alpha, 1 - \alpha]$ and any $t, s \in \mathbb{R}$,
$\lambda (s - t) \le \ell_\alpha(t, s)$. -/
theorem mul_sub_le_pinballLoss {α lam : ℝ} (hlam : lam ∈ Set.Icc (-α) (1 - α)) (t s : ℝ) :
    lam * (s - t) ≤ pinballLoss α t s := by
  rcases le_total t s with h | h
  · rw [pinballLoss_eq_of_le α t s h]
    exact mul_le_mul_of_nonneg_right hlam.2 (sub_nonneg.mpr h)
  · rw [pinballLoss_eq_of_ge α t s h]
    have h1 : (-α) * (s - t) = α * (t - s) := by ring
    rw [← h1]
    exact mul_le_mul_of_nonpos_right hlam.1 (sub_nonpos.mpr h)

/-- Complementary slackness characterization of equality in the pinball dual inequality: for
any $\lambda \in \mathbb{R}$, $\lambda(s - t) = \ell_\alpha(t, s)$ holds if and only if
$(s < t \Rightarrow \lambda = -\alpha)$ and $(t < s \Rightarrow \lambda = 1 - \alpha)$. -/
theorem mul_sub_eq_pinballLoss_iff (α lam t s : ℝ) :
    lam * (s - t) = pinballLoss α t s ↔ (s < t → lam = -α) ∧ (t < s → lam = 1 - α) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [pinballLoss_eq_of_ge α t s hst.le]
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hst.ne
    refine ⟨fun heq ↦ ⟨fun _ ↦ mul_right_cancel₀ hne (by linarith),
      fun hts ↦ (lt_asymm hst hts).elim⟩, fun ⟨h1, _⟩ ↦ by rw [h1 hst]; ring⟩
  · simp
  · rw [pinballLoss_eq_of_le α t s hts.le]
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hts.ne'
    refine ⟨fun heq ↦ ⟨fun hst ↦ (lt_asymm hts hst).elim,
      fun _ ↦ mul_right_cancel₀ hne (by linarith)⟩, fun ⟨_, h2⟩ ↦ by rw [h2 hts]⟩

/-- Witness multiplier $\lambda \in [-\alpha, 1 - \alpha]$ achieving $\lambda(s - t) =
\ell_\alpha(t, s)$. -/
private theorem exists_mem_Icc_mul_sub_eq_pinballLoss (α t s : ℝ) :
    ∃ lam ∈ Set.Icc (-α) (1 - α), lam * (s - t) = pinballLoss α t s := by
  rcases le_total s t with h | h
  · refine ⟨-α, ⟨le_rfl, by linarith⟩, by rw [pinballLoss_eq_of_ge α t s h]; ring⟩
  · refine ⟨1 - α, ⟨by linarith, le_rfl⟩, by rw [pinballLoss_eq_of_le α t s h]⟩

/-- The pinball loss $t \mapsto \ell_\alpha(t, s)$ is convex on $\mathbb{R}$ for
$0 \le \alpha \le 1$. -/
theorem convexOn_pinballLoss {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (s : ℝ) :
    ConvexOn ℝ Set.univ (fun t ↦ pinballLoss α t s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, pinballLoss_def]
  have h1 : max (a * x + b * y - s) 0 ≤ a * max (x - s) 0 + b * max (y - s) 0 := by
    have hsplit : a * x + b * y - s = a * (x - s) + b * (y - s) := by
      calc a * x + b * y - s = a * x + b * y - (a + b) * s := by rw [hab, one_mul]
        _ = a * (x - s) + b * (y - s) := by ring
    rw [hsplit]
    refine max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have h2 : max (s - (a * x + b * y)) 0 ≤ a * max (s - x) 0 + b * max (s - y) 0 := by
    have hsplit : s - (a * x + b * y) = a * (s - x) + b * (s - y) := by
      calc s - (a * x + b * y) = (a + b) * s - (a * x + b * y) := by rw [hab, one_mul]
        _ = a * (s - x) + b * (s - y) := by ring
    rw [hsplit]
    refine max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have hm1 := mul_le_mul_of_nonneg_left h1 hα₀
  have hm2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hα₁)
  linarith

/-- The pinball loss is 1-Lipschitz in its first argument when $0 \le \alpha \le 1$. -/
theorem abs_pinballLoss_sub_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (t₁ t₂ s : ℝ) :
    |pinballLoss α t₁ s - pinballLoss α t₂ s| ≤ |t₁ - t₂| := by
  have hbound : ∀ u v : ℝ, pinballLoss α u s - pinballLoss α v s ≤ |u - v| := by
    intro u v
    obtain ⟨lam, hlam, heq⟩ := exists_mem_Icc_mul_sub_eq_pinballLoss α u s
    have hv := mul_sub_le_pinballLoss hlam v s
    have hdiff : pinballLoss α u s - pinballLoss α v s ≤ (-lam) * (u - v) := by linarith
    have hlam_abs : |-lam| ≤ 1 := abs_le.mpr ⟨by linarith [hlam.2], by linarith [hlam.1]⟩
    calc pinballLoss α u s - pinballLoss α v s ≤ (-lam) * (u - v) := hdiff
      _ ≤ |(-lam) * (u - v)| := le_abs_self _
      _ = |-lam| * |u - v| := abs_mul (-lam) (u - v)
      _ ≤ 1 * |u - v| := mul_le_mul_of_nonneg_right hlam_abs (abs_nonneg _)
      _ = |u - v| := one_mul _
  rw [abs_le]
  have h2 := hbound t₂ t₁
  rw [abs_sub_comm] at h2
  exact ⟨by linarith, hbound t₁ t₂⟩

/-- `LipschitzWith 1` formulation of 1-Lipschitz continuity of the pinball loss in $t$. -/
theorem lipschitzWith_pinballLoss {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (s : ℝ) :
    LipschitzWith 1 (fun t ↦ pinballLoss α t s) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    simpa [Real.dist_eq] using abs_pinballLoss_sub_le hα₀ hα₁ t₁ t₂ s

/-- Right-hand directional derivative of $t \mapsto \ell_\alpha(t, s)$ in direction $v$:
$v(\alpha - \mathbf{1}\{t < s\}) + \mathbf{1}\{s = t\} \max(-v, 0)$. -/
noncomputable def pinballRightDeriv (α t s v : ℝ) : ℝ :=
  v * (α - if t < s then 1 else 0) + (if s = t then max (-v) 0 else 0)

theorem pinballRightDeriv_def (α t s v : ℝ) :
    pinballRightDeriv α t s v =
      v * (α - if t < s then 1 else 0) + (if s = t then max (-v) 0 else 0) := by
  rw [pinballRightDeriv]

/-- As $\varepsilon \to 0^+$, the difference quotient
$\frac{\ell_\alpha(t + \varepsilon v, s) - \ell_\alpha(t, s)}{\varepsilon}$ converges to
`pinballRightDeriv α t s v`. -/
theorem tendsto_pinballLoss_rightDeriv (α t s v : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ (pinballLoss α (t + ε * v) s - pinballLoss α t s) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (pinballRightDeriv α t s v)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hδ : 0 < (t - s) / (|v| + 1) := div_pos (sub_pos.mpr hst) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt hε.1
    have hle : s ≤ t + ε * v := by
      have h1' : ε * (|v| + 1) < t - s := (lt_div_iff₀ (by positivity)).mp hε.2
      have h2 : -(ε * |v|) ≤ ε * v := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le v) hε.1.le
      have h3 : 0 < ε := hε.1
      linarith
    rw [pinballLoss_eq_of_ge α (t + ε * v) s hle, pinballLoss_eq_of_ge α t s hst.le]
    have hnotlt : ¬ (t < s) := not_lt_of_ge hst.le
    simp only [pinballRightDeriv_def, hnotlt, ↓reduceIte, sub_zero, hst.ne, add_zero]
    have hring : α * (t + ε * v - s) - α * (t - s) = ε * (v * α) := by ring
    rw [hring, mul_div_cancel_left₀ _ hε0]
  · filter_upwards [self_mem_nhdsWithin] with ε (hεpos : 0 < ε)
    have hε0 : ε ≠ 0 := ne_of_gt hεpos
    rw [pinballLoss_self, sub_zero, pinballLoss_eq_add_max]
    have hmax : max (s - (s + ε * v)) 0 = ε * max (-v) 0 := by
      have hsub : s - (s + ε * v) = ε * (-v) := by ring
      rw [hsub]
      rcases le_total (-v) 0 with hv | hv
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hεpos.le hv), max_eq_right hv, mul_zero]
      · rw [max_eq_left (mul_nonneg hεpos.le hv), max_eq_left hv]
    rw [hmax]
    simp only [pinballRightDeriv_def, lt_self_iff_false, ↓reduceIte, sub_zero]
    have hring : α * (s + ε * v - s) + ε * max (-v) 0 = ε * (v * α + max (-v) 0) := by ring
    rw [hring, mul_div_cancel_left₀ _ hε0]
  · have hδ : 0 < (s - t) / (|v| + 1) := div_pos (sub_pos.mpr hts) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt hε.1
    have hle : t + ε * v ≤ s := by
      have h1' : ε * (|v| + 1) < s - t := (lt_div_iff₀ (by positivity)).mp hε.2
      have h2 : ε * v ≤ ε * |v| := mul_le_mul_of_nonneg_left (le_abs_self v) hε.1.le
      have h3 : 0 < ε := hε.1
      linarith
    rw [pinballLoss_eq_of_le α (t + ε * v) s hle, pinballLoss_eq_of_le α t s hts.le]
    simp only [pinballRightDeriv_def, hts, ↓reduceIte, hts.ne', add_zero]
    have hring : (1 - α) * (s - (t + ε * v)) - (1 - α) * (s - t) = ε * (v * (α - 1)) := by ring
    rw [hring, mul_div_cancel_left₀ _ hε0]

private theorem tendsto_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    {l : Filter ℝ} (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Koenker–Bassett empirical quantile characterization for constant thresholds: for non-negative
weights $w_i \ge 0$ and scores $s_i \in \mathbb{R}$, a constant threshold $\hat{t} \in \mathbb{R}$
minimizes $t \mapsto \sum_i w_i \ell_\alpha(t, s_i)$ over $\mathbb{R}$ if and only if
$\sum_{i : s_i < \hat{t}} w_i \le (1 - \alpha) \sum_i w_i \le \sum_{i : s_i \le \hat{t}} w_i$. -/
theorem isMin_sum_pinballLoss_const_iff {ι : Type*} [Fintype ι] (α : ℝ)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (s : ι → ℝ) (t_hat : ℝ) :
    (∀ t : ℝ, ∑ i : ι, w i * pinballLoss α t_hat (s i) ≤
        ∑ i : ι, w i * pinballLoss α t (s i)) ↔
      (∑ i : ι, if s i < t_hat then w i else 0) ≤ (1 - α) * (∑ i : ι, w i) ∧
        (1 - α) * (∑ i : ι, w i) ≤ ∑ i : ι, if s i ≤ t_hat then w i else 0 := by
  constructor
  · intro hmin
    have hderiv_nonneg : ∀ v : ℝ, 0 ≤ ∑ i : ι, w i * pinballRightDeriv α t_hat (s i) v := by
      intro v
      have hlim : Filter.Tendsto
          (fun ε : ℝ ↦ ∑ i : ι, w i *
            ((pinballLoss α (t_hat + ε * v) (s i) - pinballLoss α t_hat (s i)) / ε))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∑ i : ι, w i * pinballRightDeriv α t_hat (s i) v)) :=
        tendsto_sum_real Finset.univ fun i _ ↦
          (tendsto_pinballLoss_rightDeriv α t_hat (s i) v).const_mul (w i)
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have heq : (∑ i : ι, w i *
          ((pinballLoss α (t_hat + ε * v) (s i) - pinballLoss α t_hat (s i)) / ε)) =
          ((∑ i : ι, w i * pinballLoss α (t_hat + ε * v) (s i)) -
            (∑ i : ι, w i * pinballLoss α t_hat (s i))) / ε := by
        rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_sub, mul_assoc, ← div_eq_mul_inv]
      rw [heq]
      exact div_nonneg (sub_nonneg.mpr (hmin (t_hat + ε * v))) hε.le
    have hpos := hderiv_nonneg 1
    have hneg := hderiv_nonneg (-1)
    have hpos_eq :
        (∑ i : ι, w i * pinballRightDeriv α t_hat (s i) 1) =
          (∑ i : ι, if s i ≤ t_hat then w i else 0) - (1 - α) * (∑ i : ι, w i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pinballRightDeriv_def]
      have hmax0 : max (-1 : ℝ) 0 = 0 := max_eq_right (by norm_num)
      rw [hmax0]
      rcases le_or_gt (s i) t_hat with hle | hgt
      · have hnotlt : ¬ (t_hat < s i) := not_lt_of_ge hle
        simp only [hle, hnotlt, ↓reduceIte, ite_self]; ring
      · have hnotle : ¬ (s i ≤ t_hat) := not_le_of_gt hgt
        simp only [hgt, hnotle, ↓reduceIte, ite_self]; ring
    have hneg_eq :
        (∑ i : ι, w i * pinballRightDeriv α t_hat (s i) (-1)) =
          (1 - α) * (∑ i : ι, w i) - (∑ i : ι, if s i < t_hat then w i else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pinballRightDeriv_def]
      have hmax1 : max (-(-1 : ℝ)) 0 = 1 := by norm_num
      rw [hmax1]
      rcases lt_trichotomy (s i) t_hat with hlt | heq | hgt
      · have hnotgt : ¬ (t_hat < s i) := not_lt_of_ge hlt.le
        simp only [hlt, hnotgt, hlt.ne, ↓reduceIte]; ring
      · simp only [heq, lt_self_iff_false, ↓reduceIte]; ring
      · have hnotlt : ¬ (s i < t_hat) := not_lt_of_ge hgt.le
        simp only [hgt, hnotlt, hgt.ne', ↓reduceIte]; ring
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlow, hhigh⟩ t
    rcases le_total t_hat t with ht | ht
    · set lam : ι → ℝ := fun i ↦ if s i ≤ t_hat then -α else 1 - α
      have hterm : ∀ i : ι,
          ((if s i ≤ t_hat then w i else 0) - (1 - α) * w i) * (t - t_hat) ≤
            w i * pinballLoss α t (s i) - w i * pinballLoss α t_hat (s i) := by
        intro i
        have hlam_mem : lam i ∈ Set.Icc (-α) (1 - α) := by
          dsimp [lam]; split_ifs <;> exact ⟨by linarith, by linarith⟩
        have heq_hat : lam i * (s i - t_hat) = pinballLoss α t_hat (s i) := by
          dsimp [lam]; split_ifs with hle
          · rw [pinballLoss_eq_of_ge α t_hat (s i) hle]; ring
          · rw [pinballLoss_eq_of_le α t_hat (s i) (not_le.mp hle).le]
        have hle_t := mul_sub_le_pinballLoss hlam_mem t (s i)
        have hmul := mul_le_mul_of_nonneg_left (sub_le_sub hle_t heq_hat.symm.le) (hw i)
        rw [mul_sub, mul_sub] at hmul
        have hcoef : w i * (-lam i) = (if s i ≤ t_hat then w i else 0) - (1 - α) * w i := by
          dsimp [lam]; split_ifs <;> ring
        have hid : ((if s i ≤ t_hat then w i else 0) - (1 - α) * w i) * (t - t_hat) =
            w i * (lam i * (s i - t)) - w i * (lam i * (s i - t_hat)) := by
          rw [← hcoef]; ring
        linarith
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib] at hsum
      have hnonneg : 0 ≤ ((∑ i : ι, if s i ≤ t_hat then w i else 0) -
          (1 - α) * (∑ i : ι, w i)) * (t - t_hat) :=
        mul_nonneg (sub_nonneg.mpr hhigh) (sub_nonneg.mpr ht)
      linarith
    · set lam : ι → ℝ := fun i ↦ if s i < t_hat then -α else 1 - α
      have hterm : ∀ i : ι,
          ((1 - α) * w i - (if s i < t_hat then w i else 0)) * (t_hat - t) ≤
            w i * pinballLoss α t (s i) - w i * pinballLoss α t_hat (s i) := by
        intro i
        have hlam_mem : lam i ∈ Set.Icc (-α) (1 - α) := by
          dsimp [lam]; split_ifs <;> exact ⟨by linarith, by linarith⟩
        have heq_hat : lam i * (s i - t_hat) = pinballLoss α t_hat (s i) := by
          dsimp [lam]; split_ifs with hlt
          · rw [pinballLoss_eq_of_ge α t_hat (s i) hlt.le]; ring
          · rw [pinballLoss_eq_of_le α t_hat (s i) (not_lt.mp hlt)]
        have hle_t := mul_sub_le_pinballLoss hlam_mem t (s i)
        have hmul := mul_le_mul_of_nonneg_left (sub_le_sub hle_t heq_hat.symm.le) (hw i)
        rw [mul_sub, mul_sub] at hmul
        have hcoef : w i * lam i = (1 - α) * w i - (if s i < t_hat then w i else 0) := by
          dsimp [lam]; split_ifs <;> ring
        have hid : ((1 - α) * w i - (if s i < t_hat then w i else 0)) * (t_hat - t) =
            w i * (lam i * (s i - t)) - w i * (lam i * (s i - t_hat)) := by
          rw [← hcoef]; ring
        linarith
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib] at hsum
      have hnonneg : 0 ≤ ((1 - α) * (∑ i : ι, w i) -
          (∑ i : ι, if s i < t_hat then w i else 0)) * (t_hat - t) :=
        mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr ht)
      linarith

/-- Uniform-weight empirical quantile characterization along a finite orbit: for a non-empty
finite index type $G$, $\hat{t} \in \mathbb{R}$ minimizes the orbit average
$\frac{1}{|G|} \sum_{g \in G} \ell_\alpha(t, s_g)$ over $t \in \mathbb{R}$ if and only if the
empirical fraction of strictly smaller scores is at most $1 - \alpha$ and the empirical fraction
of scores at most $\hat{t}$ is at least $1 - \alpha$. -/
theorem isMin_avg_pinballLoss_const_iff {G : Type*} [Fintype G] [Nonempty G] (α : ℝ)
    (s : G → ℝ) (t_hat : ℝ) :
    (∀ t : ℝ, (1 / (Fintype.card G : ℝ)) * (∑ g : G, pinballLoss α t_hat (s g)) ≤
        (1 / (Fintype.card G : ℝ)) * (∑ g : G, pinballLoss α t (s g))) ↔
      (∑ g : G, if s g < t_hat then (1 / (Fintype.card G : ℝ)) else 0) ≤ 1 - α ∧
        1 - α ≤ ∑ g : G, if s g ≤ t_hat then (1 / (Fintype.card G : ℝ)) else 0 := by
  set c : ℝ := 1 / (Fintype.card G : ℝ)
  have hc_nonneg : ∀ _ : G, 0 ≤ c := fun _ ↦ by positivity
  have hsum_c : (∑ _ : G, c) = 1 := by
    have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hcard
  have hiff := isMin_sum_pinballLoss_const_iff α hc_nonneg s t_hat
  rw [hsum_c, mul_one] at hiff
  refine Iff.trans ?_ hiff
  refine forall_congr' fun t ↦ ?_
  simp only [Finset.mul_sum]

/-! ### Section 2: Convex Regularizers and Bidirectional Subgradient Optimality -/

/-- Directional derivative predicate $D_f \mathcal{R}(t) = d$: the difference quotient
$\frac{\mathcal{R}(t + \varepsilon f) - \mathcal{R}(t)}{\varepsilon}$ converges to $d$ as
$\varepsilon \to 0$ with $\varepsilon \ne 0$. -/
def HasDirectionalDeriv {O : Type*} (R : (O → ℝ) → ℝ) (t f : O → ℝ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun ε : ℝ ↦ (R (t + ε • f) - R t) / ε) (nhdsWithin 0 {0}ᶜ) (nhds d)

theorem HasDirectionalDeriv_def {O : Type*} (R : (O → ℝ) → ℝ) (t f : O → ℝ) (d : ℝ) :
    HasDirectionalDeriv R t f d ↔
      Filter.Tendsto (fun ε : ℝ ↦ (R (t + ε • f) - R t) / ε) (nhdsWithin 0 {0}ᶜ) (nhds d) :=
  Iff.rfl

/-- The directional derivative $D_f \mathcal{R}(t) =
\lim_{\varepsilon \to 0} \frac{\mathcal{R}(t + \varepsilon f) - \mathcal{R}(t)}{\varepsilon}$ of a
regularizer functional $\mathcal{R} : (\mathcal{O} \to \mathbb{R}) \to \mathbb{R}$. -/
noncomputable def dirDeriv {O : Type*} (R : (O → ℝ) → ℝ) (t f : O → ℝ) : ℝ :=
  Filter.limUnder (nhdsWithin 0 {0}ᶜ) (fun ε : ℝ ↦ (R (t + ε • f) - R t) / ε)

theorem dirDeriv_def {O : Type*} (R : (O → ℝ) → ℝ) (t f : O → ℝ) :
    dirDeriv R t f =
      Filter.limUnder (nhdsWithin 0 {0}ᶜ) (fun ε : ℝ ↦ (R (t + ε • f) - R t) / ε) := by
  rw [dirDeriv]

/-- If $\mathcal{R}$ has directional derivative $d$ at $t$ in direction $f$, then
`dirDeriv R t f = d`. -/
theorem HasDirectionalDeriv.dirDeriv_eq {O : Type*} {R : (O → ℝ) → ℝ} {t f : O → ℝ} {d : ℝ}
    (h : HasDirectionalDeriv R t f d) : dirDeriv R t f = d := h.limUnder_eq

/-- Convexity and directional differentiability condition on a regularizer
$\mathcal{R} : (\mathcal{O} \to \mathbb{R}) \to \mathbb{R}$:
(i) $\mathcal{R}$ is convex on $\mathcal{O} \to \mathbb{R}$, and
(ii) for all $t, f : \mathcal{O} \to \mathbb{R}$, the two-sided directional derivative
$D_f \mathcal{R}(t) = \lim_{\varepsilon \to 0} \frac{\mathcal{R}(t + \varepsilon f) -
\mathcal{R}(t)}{\varepsilon}$ exists. -/
def IsConvexDirDiff {O : Type*} (R : (O → ℝ) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ R ∧ ∀ t f : O → ℝ, ∃ d : ℝ, HasDirectionalDeriv R t f d

theorem IsConvexDirDiff_def {O : Type*} (R : (O → ℝ) → ℝ) :
    IsConvexDirDiff R ↔
      ConvexOn ℝ Set.univ R ∧ ∀ t f : O → ℝ, ∃ d : ℝ, HasDirectionalDeriv R t f d := Iff.rfl

/-- Every regularizer satisfying `IsConvexDirDiff` has directional derivative `dirDeriv R t f` at
every $t$ in every direction $f$. -/
theorem IsConvexDirDiff.hasDirectionalDeriv {O : Type*} {R : (O → ℝ) → ℝ}
    (hR : IsConvexDirDiff R) (t f : O → ℝ) :
    HasDirectionalDeriv R t f (dirDeriv R t f) := by
  obtain ⟨d, hd⟩ := hR.2 t f
  rwa [hd.dirDeriv_eq]

/-- The zero regularizer $\mathcal{R} \equiv 0$ has directional derivative $0$ in every
direction. -/
theorem hasDirectionalDeriv_zero {O : Type*} (t f : O → ℝ) :
    HasDirectionalDeriv (fun _ : O → ℝ ↦ (0 : ℝ)) t f 0 := by simp [HasDirectionalDeriv_def]

/-- The zero regularizer $\mathcal{R} \equiv 0$ satisfies `IsConvexDirDiff`. -/
theorem isConvexDirDiff_zero {O : Type*} :
    IsConvexDirDiff (fun _ : O → ℝ ↦ (0 : ℝ)) :=
  ⟨convexOn_const 0 convex_univ, fun t f ↦ ⟨0, hasDirectionalDeriv_zero t f⟩⟩

/-- A discrete weighted squared $L^2$ regularizer
$\mathcal{R}(t) = \sum_{i \in \iota} \mu_i t(o_i)^2$ has directional derivative
$D_f \mathcal{R}(t) = \sum_{i \in \iota} 2 \mu_i t(o_i) f(o_i)$. -/
theorem hasDirectionalDeriv_weightedSqNorm {O ι : Type*} [Fintype ι] (μ : ι → ℝ) (o : ι → O)
    (t f : O → ℝ) :
    HasDirectionalDeriv (fun g : O → ℝ ↦ ∑ i : ι, μ i * (g (o i)) ^ 2) t f
      (∑ i : ι, 2 * μ i * t (o i) * f (o i)) := by
  rw [HasDirectionalDeriv_def]
  have hcont : Continuous (fun ε : ℝ ↦ (∑ i : ι, 2 * μ i * t (o i) * f (o i)) +
      ε * (∑ i : ι, μ i * (f (o i)) ^ 2)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hlin : Filter.Tendsto
      (fun ε : ℝ ↦ (∑ i : ι, 2 * μ i * t (o i) * f (o i)) +
        ε * (∑ i : ι, μ i * (f (o i)) ^ 2))
      (nhdsWithin 0 {0}ᶜ) (nhds (∑ i : ι, 2 * μ i * t (o i) * f (o i))) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := Set.mem_compl_singleton_iff.mp hε
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum :
      (∑ i : ι, μ i * (t (o i) + ε * f (o i)) ^ 2) - (∑ i : ι, μ i * t (o i) ^ 2) =
        ε * ((∑ i : ι, 2 * μ i * t (o i) * f (o i)) + ε * (∑ i : ι, μ i * (f (o i)) ^ 2)) := by
    rw [← Finset.sum_sub_distrib, mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, mul_div_cancel_left₀ _ hε0]

/-- A discrete weighted squared $L^2$ regularizer
$\mathcal{R}(t) = \sum_{i \in \iota} \mu_i t(o_i)^2$ with non-negative weights $\mu_i \ge 0$
satisfies `IsConvexDirDiff`. -/
theorem isConvexDirDiff_weightedSqNorm {O ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (o : ι → O) :
    IsConvexDirDiff (fun g : O → ℝ ↦ ∑ i : ι, μ i * (g (o i)) ^ 2) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    fun t f ↦ ⟨_, hasDirectionalDeriv_weightedSqNorm μ o t f⟩⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : (a * x (o i) + b * y (o i)) ^ 2 ≤ a * x (o i) ^ 2 + b * y (o i) ^ 2 := by
    have hdiff : (a * x (o i) ^ 2 + b * y (o i) ^ 2) - (a * x (o i) + b * y (o i)) ^ 2 =
        a * b * (x (o i) - y (o i)) ^ 2 := by
      calc (a * x (o i) ^ 2 + b * y (o i) ^ 2) - (a * x (o i) + b * y (o i)) ^ 2
          = (a + b) * (a * x (o i) ^ 2 + b * y (o i) ^ 2) -
              (a * x (o i) + b * y (o i)) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x (o i) - y (o i)) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (x (o i) - y (o i)) ^ 2 := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsq (hμ i)
  linarith

/-- Difference-quotient upper bound for any convex functional $G : (\mathcal{O} \to \mathbb{R}) \to
\mathbb{R}$: for $\varepsilon \in (0, 1]$,
$\frac{G(\hat{t} + \varepsilon f) - G(\hat{t})}{\varepsilon} \le G(\hat{t} + f) - G(\hat{t})$. -/
private theorem div_sub_le_of_convexOn {O : Type*} {G : (O → ℝ) → ℝ}
    (hG : ConvexOn ℝ Set.univ G) (t_hat f : O → ℝ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (G (t_hat + ε • f) - G t_hat) / ε ≤ G (t_hat + f) - G t_hat := by
  have hcomb : (1 - ε) • t_hat + ε • (t_hat + f) = t_hat + ε • f := by
    ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hconv := hG.2 (Set.mem_univ t_hat) (Set.mem_univ (t_hat + f))
    (sub_nonneg.mpr hε₁) hε₀.le (sub_add_cancel 1 ε)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
  exact (div_le_iff₀ hε₀).mpr (by linarith)

/-- First-order subgradient inequality for convex directionally differentiable functionals: if
$\mathcal{R}$ is convex on $\mathcal{O} \to \mathbb{R}$ and $D_f \mathcal{R}(\hat{t}) = d$, then
$d \le \mathcal{R}(\hat{t} + f) - \mathcal{R}(\hat{t})$. -/
theorem HasDirectionalDeriv.le_sub_of_convexOn {O : Type*} {R : (O → ℝ) → ℝ} {t_hat f : O → ℝ}
    {d : ℝ} (hd : HasDirectionalDeriv R t_hat f d) (hconv : ConvexOn ℝ Set.univ R) :
    d ≤ R (t_hat + f) - R t_hat := by
  have hpos : Filter.Tendsto (fun ε : ℝ ↦ (R (t_hat + ε • f) - R t_hat) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d) :=
    hd.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ne_of_gt hx)
  refine le_of_tendsto hpos ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  exact div_sub_le_of_convexOn hconv t_hat f hε.1 hε.2.le

/-- Convexity of the regularized weighted pinball objective
$t \mapsto \sum_{i \in \iota} w_i \ell_\alpha(t(o_i), s_i) + \mathcal{R}(t)$ on
$\mathcal{O} \to \mathbb{R}$ when $0 \le \alpha \le 1$, $w_i \ge 0$, and $\mathcal{R}$ is convex. -/
theorem convexOn_weightedPinballObj {O ι : Type*} [Fintype ι] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (o : ι → O) (s : ι → ℝ)
    {R : (O → ℝ) → ℝ} (hR : ConvexOn ℝ Set.univ R) :
    ConvexOn ℝ Set.univ
      (fun t : O → ℝ ↦ (∑ i : ι, w i * pinballLoss α (t (o i)) (s i)) + R t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : ι, w i * pinballLoss α (a * x (o i) + b * y (o i)) (s i) ≤
      a * (∑ i : ι, w i * pinballLoss α (x (o i)) (s i)) +
        b * (∑ i : ι, w i * pinballLoss α (y (o i)) (s i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpin := (convexOn_pinballLoss hα₀ hα₁ (s i)).2
      (Set.mem_univ (x (o i))) (Set.mem_univ (y (o i))) ha hb hab
    simp only [smul_eq_mul] at hpin
    have hmul := mul_le_mul_of_nonneg_left hpin (hw i)
    linarith
  have hR_le := hR.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hR_le
  linarith

/-- Global minimization over all $t : \mathcal{O} \to \mathbb{R}$ is equivalent to optimality along
every line perturbation $\hat{t} + \varepsilon f$. -/
theorem isMin_iff_forall_line_perturbation {O : Type*} (Obj : (O → ℝ) → ℝ) (t_hat : O → ℝ) :
    (∀ t : O → ℝ, Obj t_hat ≤ Obj t) ↔
      ∀ f : O → ℝ, ∀ ε : ℝ, Obj t_hat ≤ Obj (t_hat + ε • f) :=
  ⟨fun h f ε ↦ h (t_hat + ε • f), fun h t ↦ by simpa using h (t - t_hat) 1⟩

/-- For the convex regularized weighted pinball objective under `IsConvexDirDiff R`, $0 \le \alpha
\le 1$, and $w_i \ge 0$, $\hat{t}$ is a global minimizer over $\mathcal{O} \to \mathbb{R}$ if and
only if the right-hand directional derivative is non-negative in every direction $f : \mathcal{O}
\to \mathbb{R}$. -/
theorem isMin_iff_nonneg_rightDeriv {O ι : Type*} [Fintype ι] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (o : ι → O) (s : ι → ℝ)
    {R : (O → ℝ) → ℝ} (hR : IsConvexDirDiff R) (t_hat : O → ℝ) :
    (∀ t : O → ℝ,
        (∑ i : ι, w i * pinballLoss α (t_hat (o i)) (s i)) + R t_hat ≤
          (∑ i : ι, w i * pinballLoss α (t (o i)) (s i)) + R t) ↔
      ∀ f : O → ℝ,
        0 ≤ (∑ i : ι, w i * pinballRightDeriv α (t_hat (o i)) (s i) (f (o i))) +
          dirDeriv R t_hat f := by
  set Obj : (O → ℝ) → ℝ := fun t ↦ (∑ i : ι, w i * pinballLoss α (t (o i)) (s i)) + R t
  have hconv : ConvexOn ℝ Set.univ Obj := convexOn_weightedPinballObj hα₀ hα₁ hw o s hR.1
  have hlim : ∀ f : O → ℝ,
      Filter.Tendsto (fun ε : ℝ ↦ (Obj (t_hat + ε • f) - Obj t_hat) / ε)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((∑ i : ι, w i * pinballRightDeriv α (t_hat (o i)) (s i) (f (o i))) +
          dirDeriv R t_hat f)) := by
    intro f
    have hR_pos : Filter.Tendsto (fun ε : ℝ ↦ (R (t_hat + ε • f) - R t_hat) / ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (dirDeriv R t_hat f)) :=
      (hR.hasDirectionalDeriv t_hat f).mono_left
        (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ne_of_gt hx)
    have hsum_pos := (tendsto_sum_real Finset.univ fun i _ ↦
      (tendsto_pinballLoss_rightDeriv α (t_hat (o i)) (s i) (f (o i))).const_mul (w i)).add hR_pos
    refine hsum_pos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    dsimp only [Obj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_sub_add_comm, add_div, ← Finset.sum_sub_distrib]
    congr 1
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, mul_assoc, ← div_eq_mul_inv]
  constructor
  · intro hmin f
    refine ge_of_tendsto (hlim f) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact div_nonneg (sub_nonneg.mpr (hmin (t_hat + ε • f))) hε.le
  · intro hderiv t
    set f : O → ℝ := t - t_hat
    have hle : (∑ i : ι, w i * pinballRightDeriv α (t_hat (o i)) (s i) (f (o i))) +
        dirDeriv R t_hat f ≤ Obj (t_hat + f) - Obj t_hat := by
      refine le_of_tendsto (hlim f) ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      exact div_sub_le_of_convexOn hconv t_hat f hε.1 hε.2.le
    have hadd : t_hat + f = t := add_sub_cancel t_hat t
    rw [hadd] at hle
    exact sub_nonneg.mp ((hderiv f).trans hle)

/-- One-sided directional derivative lower and upper bounds at a minimizer of a regularized
weighted sum of pinball losses. -/
private theorem sum_pinball_first_order_bounds {O ι : Type*} [Fintype ι] {α : ℝ}
    {w : ι → ℝ} {o : ι → O} {s : ι → ℝ} {R : (O → ℝ) → ℝ} {t_hat f : O → ℝ} {d : ℝ}
    (hR : HasDirectionalDeriv R t_hat f d)
    (hopt : ∀ ε : ℝ,
      (∑ i : ι, w i * pinballLoss α (t_hat (o i)) (s i)) + R t_hat ≤
        (∑ i : ι, w i * pinballLoss α (t_hat (o i) + ε * f (o i)) (s i)) + R (t_hat + ε • f)) :
    -(∑ i : ι, if s i = t_hat (o i) then w i * max (-f (o i)) 0 else 0) ≤
        (∑ i : ι, w i * (f (o i) * (α - if t_hat (o i) < s i then 1 else 0))) + d ∧
      (∑ i : ι, w i * (f (o i) * (α - if t_hat (o i) < s i then 1 else 0))) + d ≤
        ∑ i : ι, if s i = t_hat (o i) then w i * max (f (o i)) 0 else 0 := by
  have hpos_lim : Filter.Tendsto (fun ε : ℝ ↦ (R (t_hat + ε • f) - R t_hat) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d) :=
    hR.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ne_of_gt hx)
  have hneg_map : Filter.Tendsto (fun ε : ℝ ↦ -ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (ne_of_gt hε))
  have hneg_lim : Filter.Tendsto (fun ε : ℝ ↦ -((R (t_hat + (-ε) • f) - R t_hat) / (-ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-d)) := Filter.Tendsto.neg (hR.comp hneg_map)
  have hsum_pos : Filter.Tendsto
      (fun ε : ℝ ↦ (∑ i : ι, w i * ((pinballLoss α (t_hat (o i) + ε * f (o i)) (s i) -
        pinballLoss α (t_hat (o i)) (s i)) / ε)) + (R (t_hat + ε • f) - R t_hat) / ε)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∑ i : ι, w i * pinballRightDeriv α (t_hat (o i)) (s i) (f (o i))) + d)) :=
    (tendsto_sum_real Finset.univ fun i _ ↦
      (tendsto_pinballLoss_rightDeriv α (t_hat (o i)) (s i) (f (o i))).const_mul (w i)).add hpos_lim
  have hsum_neg : Filter.Tendsto
      (fun ε : ℝ ↦ (∑ i : ι, w i * ((pinballLoss α (t_hat (o i) + ε * (-f (o i))) (s i) -
        pinballLoss α (t_hat (o i)) (s i)) / ε)) + -((R (t_hat + (-ε) • f) - R t_hat) / (-ε)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∑ i : ι, w i * pinballRightDeriv α (t_hat (o i)) (s i) (-f (o i))) + (-d))) :=
    (tendsto_sum_real Finset.univ fun i _ ↦
      (tendsto_pinballLoss_rightDeriv α (t_hat (o i)) (s i) (-f (o i))).const_mul (w i)).add
      hneg_lim
  have hineq_pos : 0 ≤ (∑ i : ι, w i * pinballRightDeriv α (t_hat (o i)) (s i) (f (o i))) + d := by
    refine ge_of_tendsto hsum_pos ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h2 : ((∑ i : ι, w i * pinballLoss α (t_hat (o i) + ε * f (o i)) (s i) +
        R (t_hat + ε • f)) - (∑ i : ι, w i * pinballLoss α (t_hat (o i)) (s i) + R t_hat)) / ε =
        (∑ i : ι, w i * ((pinballLoss α (t_hat (o i) + ε * f (o i)) (s i) -
          pinballLoss α (t_hat (o i)) (s i)) / ε)) + (R (t_hat + ε • f) - R t_hat) / ε := by
      rw [add_sub_add_comm, add_div, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_sub, mul_assoc, ← div_eq_mul_inv]
    rw [← h2]; exact div_nonneg (sub_nonneg.mpr (hopt ε)) hε.le
  have hineq_neg :
      0 ≤ (∑ i : ι, w i * pinballRightDeriv α (t_hat (o i)) (s i) (-f (o i))) + (-d) := by
    refine ge_of_tendsto hsum_neg ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h2 : ((∑ i : ι, w i * pinballLoss α (t_hat (o i) + (-ε) * f (o i)) (s i) +
        R (t_hat + (-ε) • f)) - (∑ i : ι, w i * pinballLoss α (t_hat (o i)) (s i) + R t_hat)) / ε =
        (∑ i : ι, w i * ((pinballLoss α (t_hat (o i) + ε * (-f (o i))) (s i) -
          pinballLoss α (t_hat (o i)) (s i)) / ε)) +
        -((R (t_hat + (-ε) • f) - R t_hat) / (-ε)) := by
      rw [add_sub_add_comm, add_div, ← Finset.sum_sub_distrib, div_neg, neg_neg,
        div_eq_mul_inv, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmul : (-ε) * f (o i) = ε * (-f (o i)) := by ring
      rw [hmul, ← mul_sub, mul_assoc, ← div_eq_mul_inv]
    rw [← h2]; exact div_nonneg (sub_nonneg.mpr (hopt (-ε))) hε.le
  have hexpand_pos :
      (∑ i : ι, w i * pinballRightDeriv α (t_hat (o i)) (s i) (f (o i))) =
        (∑ i : ι, w i * (f (o i) * (α - if t_hat (o i) < s i then 1 else 0))) +
        (∑ i : ι, if s i = t_hat (o i) then w i * max (-f (o i)) 0 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [pinballRightDeriv_def, mul_add, mul_ite, mul_zero]
  have hexpand_neg :
      (∑ i : ι, w i * pinballRightDeriv α (t_hat (o i)) (s i) (-f (o i))) =
        -(∑ i : ι, w i * (f (o i) * (α - if t_hat (o i) < s i then 1 else 0))) +
        (∑ i : ι, if s i = t_hat (o i) then w i * max (f (o i)) 0 else 0) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [pinballRightDeriv_def, neg_neg, mul_add, mul_ite, mul_zero, neg_mul, mul_neg]
  constructor <;> linarith

/-- First-order subgradient optimality equation for regularized weighted pinball loss: at any
minimizer $\hat{t}$ of $\sum_{i} w_i \ell_\alpha(t(o_i), s_i) + \mathcal{R}(t)$ with
$w_i \ge 0$ and $D_f \mathcal{R}(\hat{t}) = d$, there exist subgradient coefficients
$s_i^* \in [\alpha - 1, \alpha]$ such that
$\sum_{i} w_i f(o_i)(\alpha - \mathbf{1}\{\hat{t}(o_i) < s_i\}) = -d +
\sum_{i : s_i = \hat{t}(o_i)} w_i (\alpha - s_i^*) f(o_i)$. -/
theorem exists_subgrad_pinball_optimality {O ι : Type*} [Fintype ι] {α : ℝ}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (o : ι → O) (s : ι → ℝ)
    {R : (O → ℝ) → ℝ} {t_hat f : O → ℝ} {d : ℝ} (hR : HasDirectionalDeriv R t_hat f d)
    (hopt : ∀ ε : ℝ,
      (∑ i : ι, w i * pinballLoss α (t_hat (o i)) (s i)) + R t_hat ≤
        (∑ i : ι, w i * pinballLoss α (t_hat (o i) + ε * f (o i)) (s i)) + R (t_hat + ε • f)) :
    ∃ s_star : ι → ℝ, (∀ i, s_star i ∈ Set.Icc (α - 1) α) ∧
      ∑ i : ι, w i * (f (o i) * (α - if t_hat (o i) < s i then 1 else 0)) =
        -d + ∑ i : ι, if s i = t_hat (o i) then w i * (α - s_star i) * f (o i) else 0 := by
  have ⟨hlow, hhigh⟩ := sum_pinball_first_order_bounds hR hopt
  set L := ∑ i : ι, w i * (f (o i) * (α - if t_hat (o i) < s i then 1 else 0))
  set B_pos := ∑ i : ι, if s i = t_hat (o i) then w i * max (f (o i)) 0 else 0
  set B_neg := ∑ i : ι, if s i = t_hat (o i) then w i * max (-f (o i)) 0 else 0
  have hB_pos : 0 ≤ B_pos := Finset.sum_nonneg fun i _ ↦ by
    split_ifs <;> [exact mul_nonneg (hw i) (le_max_right _ _); exact le_rfl]
  have hB_neg : 0 ≤ B_neg := Finset.sum_nonneg fun i _ ↦ by
    split_ifs <;> [exact mul_nonneg (hw i) (le_max_right _ _); exact le_rfl]
  set θ : ℝ := if B_pos + B_neg = 0 then 0 else (L + d + B_neg) / (B_pos + B_neg)
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [θ]; split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < B_pos + B_neg := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  set u : ι → ℝ := fun i ↦ if 0 ≤ f (o i) then θ else 1 - θ
  refine ⟨fun i ↦ α - u i, fun i ↦ ?_, ?_⟩
  · have hu : u i ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [u]; split_ifs
      · exact hθ
      · exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · have hsum_u :
        (∑ i : ι, if s i = t_hat (o i) then w i * (α - (α - u i)) * f (o i) else 0) =
          θ * B_pos - (1 - θ) * B_neg := by
      dsimp [B_pos, B_neg]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hs
      · dsimp [u]; split_ifs with hf
        · rw [max_eq_left hf, max_eq_right (neg_nonpos.mpr hf)]; ring
        · have hlt : f (o i) < 0 := not_le.mp hf
          rw [max_eq_right hlt.le, max_eq_left (neg_nonneg.mpr hlt.le)]; ring
      · ring
    rw [hsum_u]; dsimp [θ]; split_ifs with h0
    · linarith
    · have hcalc :
          (L + d + B_neg) / (B_pos + B_neg) * B_pos -
            (1 - (L + d + B_neg) / (B_pos + B_neg)) * B_neg =
          (L + d + B_neg) / (B_pos + B_neg) * (B_pos + B_neg) - B_neg := by ring
      rw [hcalc, div_mul_cancel₀ _ h0]; linarith

/-- Complete subgradient optimality characterization for unconstrained convex regularized quantile
regression: under `IsConvexDirDiff R`, $0 \le \alpha \le 1$, and $w_i \ge 0$, $\hat{t}$ is a global
minimizer of $t \mapsto \sum_i w_i \ell_\alpha(t(o_i), s_i) + \mathcal{R}(t)$ over $\mathcal{O} \to
\mathbb{R}$ if and only if for every direction $f : \mathcal{O} \to \mathbb{R}$, there exist
subgradient coefficients $s_i^* \in [\alpha - 1, \alpha]$ satisfying the first-order stationarity
equation. -/
theorem isMin_weightedPinballObj_iff_subgrad {O ι : Type*} [Fintype ι] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (o : ι → O) (s : ι → ℝ)
    {R : (O → ℝ) → ℝ} (hR : IsConvexDirDiff R) (t_hat : O → ℝ) :
    (∀ t : O → ℝ,
        (∑ i : ι, w i * pinballLoss α (t_hat (o i)) (s i)) + R t_hat ≤
          (∑ i : ι, w i * pinballLoss α (t (o i)) (s i)) + R t) ↔
      ∀ f : O → ℝ, ∃ s_star : ι → ℝ, (∀ i, s_star i ∈ Set.Icc (α - 1) α) ∧
        ∑ i : ι, w i * (f (o i) * (α - if t_hat (o i) < s i then 1 else 0)) =
          -dirDeriv R t_hat f +
            ∑ i : ι, if s i = t_hat (o i) then w i * (α - s_star i) * f (o i) else 0 := by
  constructor
  · intro hmin f
    have hline := (isMin_iff_forall_line_perturbation
      (fun t : O → ℝ ↦ (∑ i : ι, w i * pinballLoss α (t (o i)) (s i)) + R t) t_hat).mp hmin f
    exact exists_subgrad_pinball_optimality hw o s (hR.hasDirectionalDeriv t_hat f) fun ε ↦ by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hline ε
  · intro hsub
    rw [isMin_iff_nonneg_rightDeriv hα₀ hα₁ hw o s hR t_hat]
    intro f
    obtain ⟨s_star, hs_star, heq⟩ := hsub f
    have hexpand :
        (∑ i : ι, w i * pinballRightDeriv α (t_hat (o i)) (s i) (f (o i))) +
          dirDeriv R t_hat f =
        ∑ i : ι, if s i = t_hat (o i) then
          w i * ((α - s_star i) * f (o i) + max (-f (o i)) 0) else 0 := by
      have hsplit :
          (∑ i : ι, w i * pinballRightDeriv α (t_hat (o i)) (s i) (f (o i))) =
            (∑ i : ι, w i * (f (o i) * (α - if t_hat (o i) < s i then 1 else 0))) +
              (∑ i : ι, if s i = t_hat (o i) then w i * max (-f (o i)) 0 else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [pinballRightDeriv_def, mul_add, mul_ite, mul_zero]
      have hcomb :
          (∑ i : ι, if s i = t_hat (o i) then w i * (α - s_star i) * f (o i) else 0) +
            (∑ i : ι, if s i = t_hat (o i) then w i * max (-f (o i)) 0 else 0) =
          ∑ i : ι, if s i = t_hat (o i) then
            w i * ((α - s_star i) * f (o i) + max (-f (o i)) 0) else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      linarith
    rw [hexpand]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs
    · refine mul_nonneg (hw i) ?_
      have h0 : 0 ≤ α - s_star i := sub_nonneg.mpr (hs_star i).2
      have h1 : α - s_star i ≤ 1 := by linarith [(hs_star i).1]
      rcases le_total 0 (f (o i)) with hf | hf
      · rw [max_eq_right (neg_nonpos.mpr hf), add_zero]
        exact mul_nonneg h0 hf
      · rw [max_eq_left (neg_nonneg.mpr hf)]
        have hid : (α - s_star i) * f (o i) + -f (o i) = (1 - (α - s_star i)) * (-f (o i)) := by
          ring
        rw [hid]
        exact mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr hf)
    · exact le_rfl

/-- First-order interpolation bound at any minimizer $\hat{t}$ of the regularized weighted pinball
loss:
$\left|\sum_{i} w_i f(o_i)(\alpha - \mathbf{1}\{\hat{t}(o_i) < s_i\}) + d\right| \le
\sum_{i} w_i \mathbf{1}\{s_i = \hat{t}(o_i)\} |f(o_i)|$. -/
theorem abs_sum_pinball_first_order_add_dirDeriv_le {O ι : Type*} [Fintype ι] {α : ℝ}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (o : ι → O) (s : ι → ℝ)
    {R : (O → ℝ) → ℝ} {t_hat f : O → ℝ} {d : ℝ} (hR : HasDirectionalDeriv R t_hat f d)
    (hopt : ∀ ε : ℝ,
      (∑ i : ι, w i * pinballLoss α (t_hat (o i)) (s i)) + R t_hat ≤
        (∑ i : ι, w i * pinballLoss α (t_hat (o i) + ε * f (o i)) (s i)) + R (t_hat + ε • f)) :
    |(∑ i : ι, w i * (f (o i) * (α - if t_hat (o i) < s i then 1 else 0))) + d| ≤
      ∑ i : ι, w i * (if s i = t_hat (o i) then |f (o i)| else 0) := by
  obtain ⟨s_star, hs_star, heq⟩ := exists_subgrad_pinball_optimality hw o s hR hopt
  have hadd :
      (∑ i : ι, w i * (f (o i) * (α - if t_hat (o i) < s i then 1 else 0))) + d =
        ∑ i : ι, if s i = t_hat (o i) then w i * (α - s_star i) * f (o i) else 0 := by linarith
  rw [hadd]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs with h
  · rw [abs_mul, abs_mul, abs_of_nonneg (hw i), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    have h1 : |α - s_star i| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hs_star i).2], by linarith [(hs_star i).1]⟩
    calc |α - s_star i| * |f (o i)| ≤ 1 * |f (o i)| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |f (o i)| := one_mul _
  · simp

end Papers.arxiv_2605_17934
