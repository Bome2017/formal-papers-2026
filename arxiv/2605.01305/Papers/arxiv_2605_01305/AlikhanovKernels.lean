module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Kumar Dwivedi, Matthias Ehrhardt,
   Rajeev, "Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs
   on Nonuniform Meshes", arXiv:2605.01305, https://arxiv.org/abs/2605.01305. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_01305.NonuniformMesh

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonuniform Alikhanov Discrete Fractional Kernels and Coefficient Bounds

Formalization of the Riemann–Liouville fractional kernel, shifted Alikhanov kernel, discrete
Alikhanov weights, discrete Caputo operator, and integration-by-parts coefficient bounds from
Section 2.2.2 of Himanshu Kumar Dwivedi, Matthias Ehrhardt, and Rajeev, *Alikhanov-XfPINNs:
Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs on Nonuniform Meshes*
(`arXiv:2605.01305`, <https://arxiv.org/abs/2605.01305>).

## Main declarations

* `Papers.«arxiv-2605.01305».rlKernel`, `Papers.«arxiv-2605.01305».shiftedKernel`, and
  `Papers.«arxiv-2605.01305».shiftedKernelDeriv`: canonical Riemann–Liouville kernel
  $\omega_\beta(s) = s^{\beta - 1} / \Gamma(\beta)$ and shifted kernel
  $g(s) = \omega_{1-\alpha}(t_{k-\theta} - s)$, with positivity, derivative formula, strict
  monotonicity, strict convexity, and exact integration `integral_shiftedKernel`.
* `Papers.«arxiv-2605.01305».alikhanovA`, `Papers.«arxiv-2605.01305».alikhanovB`,
  `Papers.«arxiv-2605.01305».alikhanovKernel`, and
  `Papers.«arxiv-2605.01305».alikhanovDiscreteCaputo`: discrete Alikhanov coefficients
  $\mathbf{a}^{(k-n,k)}$, $\mathbf{b}^{(k-n,k)}$, discrete convolution kernels
  $\mathcal{D}^{(k-n,k)}$, discrete Caputo operator
  $({}_0^{\mathcal{C}}\partial_t^\alpha v)^{k-\theta}$,
  and exact interpolant-integral equivalence `alikhanovDiscreteCaputo_eq_interpolant_integral`.
* Integration-by-parts and upper-bound estimates: `alikhanovA_pos`, `alikhanovA_zero_eq`,
  `shiftedKernel_at_pred_eq`, `alikhanovB_eq_integral_deriv`, `alikhanovB_pos`,
  `alikhanovB_le_stepRatio_mul`, `alikhanovB_le_deriv`, `alikhanovB_le_deriv_of_M1`,
  `alikhanovB_le_shiftedKernel`, `alikhanovB_last_le_alikhanovA_zero`, `alikhanovB_last_le`,
  `alikhanovB_mid_step_bound`, and `alikhanovA_sub_alikhanovB_ge`.

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.2 (`\eqref{eq3.1_P4}`–
  `\eqref{eq3.5_P4}`).
-/

namespace Papers.arxiv_2605_01305

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### 1. Canonical Riemann–Liouville Kernel and Shifted Kernel -/

section Kernels

private lemma hasDerivAt_const_sub_rpow {c x p : ℝ} (hcx : 0 < c - x) :
    HasDerivAt (fun s : ℝ ↦ (c - s) ^ p) (-p * (c - x) ^ (p - 1)) x := by
  simpa [mul_comm, mul_neg] using
    ((hasDerivAt_id x).const_sub c).rpow_const (Or.inl hcx.ne')

/-- Canonical Riemann–Liouville kernel $\omega_\beta(s) = s^{\beta - 1} / \Gamma(\beta)$. -/
noncomputable def rlKernel (β s : ℝ) : ℝ :=
  s ^ (β - 1) / Real.Gamma β

/-- Definitional unfolding of `rlKernel`. -/
theorem rlKernel_def (β s : ℝ) :
    rlKernel β s = s ^ (β - 1) / Real.Gamma β :=
  rfl

/-- Division form of `rlKernel`. -/
theorem rlKernel_eq_div (β s : ℝ) :
    rlKernel β s = s ^ (β - 1) / Real.Gamma β :=
  rfl

/-- Strict positivity of `rlKernel β s` for $\beta > 0$ and $s > 0$. -/
theorem rlKernel_pos {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    0 < rlKernel β s :=
  div_pos (Real.rpow_pos_of_pos hs _) (Real.Gamma_pos_of_pos hβ)

/-- Nonnegativity of `rlKernel β s` for $\beta \ge 0$ and $s \ge 0$. -/
theorem rlKernel_nonneg {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    0 ≤ rlKernel β s :=
  div_nonneg (Real.rpow_nonneg hs _) (Real.Gamma_nonneg_of_nonneg hβ)

private lemma hasDerivAt_neg_rpow_div_gamma {α c x : ℝ} (hα : α < 1) (hcx : 0 < c - x) :
    HasDerivAt (fun s : ℝ ↦ -((c - s) ^ (1 - α)) / Real.Gamma (2 - α))
      (rlKernel (1 - α) (c - x)) x := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hG : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    have h2α : (2 - α : ℝ) = (1 - α) + 1 := by ring
    rw [h2α, Real.Gamma_add_one h1α.ne']
  convert (hasDerivAt_const_sub_rpow hcx).neg.div_const (Real.Gamma (2 - α)) using 1
  rw [rlKernel_def, hG]
  field_simp [h1α.ne']

/-- Interval integrability of $s \mapsto \omega_{1-\alpha}(c - s)$ on $[a, b]$ for $\alpha < 1$
and $a \le b \le c$. -/
theorem intervalIntegrable_rlKernel_sub {α a b c : ℝ}
    (hα : α < 1) (hab : a ≤ b) (hbc : b ≤ c) :
    IntervalIntegrable (fun s ↦ rlKernel (1 - α) (c - s)) volume a b := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  let F : ℝ → ℝ := fun s ↦ -((c - s) ^ (1 - α)) / Real.Gamma (2 - α)
  have hcont : Continuous F :=
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr h1α.le).neg.div_const _
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont.continuousOn
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [min_eq_left hab, max_eq_right hab] at hx
    exact hasDerivAt_neg_rpow_div_gamma hα (sub_pos.mpr (hx.2.trans_le hbc))
  · rw [min_eq_left hab, max_eq_right hab] at hx
    exact rlKernel_nonneg h1α.le (sub_nonneg.mpr (hx.2.le.trans hbc))

/-- Exact primitive identity $\int_a^b \omega_{1-\alpha}(c - s)\,\mathrm{d}s =
\frac{(c - a)^{1-\alpha} - (c - b)^{1-\alpha}}{\Gamma(2 - \alpha)}$ for $\alpha < 1$ and
$a \le b \le c$. -/
theorem integral_rlKernel_sub {α a b c : ℝ} (hα : α < 1) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ s in a..b, rlKernel (1 - α) (c - s) =
      ((c - a) ^ (1 - α) - (c - b) ^ (1 - α)) / Real.Gamma (2 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  let F : ℝ → ℝ := fun s ↦ -((c - s) ^ (1 - α)) / Real.Gamma (2 - α)
  have hcont : Continuous F :=
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr h1α.le).neg.div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont.continuousOn
    (fun x hx ↦ hasDerivAt_neg_rpow_div_gamma hα (sub_pos.mpr (hx.2.trans_le hbc)))
    (intervalIntegrable_rlKernel_sub hα hab hbc)]
  simp only [F]
  ring

/-- Shifted Alikhanov kernel $g(s) = \omega_{1-\alpha}(t_{k-\theta} - s)$ for $1 \le k \le K$. -/
noncomputable def shiftedKernel {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (s : ℝ) : ℝ :=
  rlKernel (1 - α) (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - s)

/-- Definitional unfolding of `shiftedKernel`. -/
theorem shiftedKernel_def {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (s : ℝ) :
    shiftedKernel G α k hk1 hkK s =
      rlKernel (1 - α) (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - s) :=
  rfl

/-- Derivative of the shifted kernel $g'(s) = \frac{\alpha (t_{k-\theta} - s)^{-\alpha - 1}}
{\Gamma(1 - \alpha)}$. -/
noncomputable def shiftedKernelDeriv {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (s : ℝ) : ℝ :=
  α * (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - s) ^ (-α - 1) / Real.Gamma (1 - α)

/-- Definitional unfolding of `shiftedKernelDeriv`. -/
theorem shiftedKernelDeriv_def {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (s : ℝ) :
    shiftedKernelDeriv G α k hk1 hkK s =
      α * (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - s) ^ (-α - 1) / Real.Gamma (1 - α) :=
  rfl

/-- Strict positivity of `shiftedKernel` on $(-\infty, t_{k-\theta})$ for $\alpha < 1$. -/
theorem shiftedKernel_pos {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) {α : ℝ}
    (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {s : ℝ} (hs : s < G.shiftedTimeLevel (offsetParam α) k hk1 hkK) :
    0 < shiftedKernel G α k hk1 hkK s :=
  rlKernel_pos (sub_pos.mpr hα1) (sub_pos.mpr hs)

/-- Nonnegativity of `shiftedKernel` on $(-\infty, t_{k-\theta}]$ for $\alpha < 1$. -/
theorem shiftedKernel_nonneg {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) {α : ℝ}
    (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {s : ℝ} (hs : s ≤ G.shiftedTimeLevel (offsetParam α) k hk1 hkK) :
    0 ≤ shiftedKernel G α k hk1 hkK s :=
  rlKernel_nonneg (sub_nonneg.mpr hα1.le) (sub_nonneg.mpr hs)

/-- Derivative relation $g'(s) = \frac{\alpha}{t_{k-\theta} - s} g(s)$ for $s < t_{k-\theta}$. -/
theorem shiftedKernelDeriv_eq_mul_shiftedKernel {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {s : ℝ} (hs : s < G.shiftedTimeLevel (offsetParam α) k hk1 hkK) :
    shiftedKernelDeriv G α k hk1 hkK s =
      (α / (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - s)) *
        shiftedKernel G α k hk1 hkK s := by
  let tStar := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  have hpos : 0 < tStar - s := sub_pos.mpr hs
  rw [shiftedKernelDeriv_def, shiftedKernel_def, rlKernel_def]
  have hexp : (tStar - s) ^ (-α - 1) = (tStar - s) ^ ((1 - α) - 1) * (tStar - s)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]
    congr 1
    ring
  rw [hexp]
  ring

/-- Exact derivative `HasDerivAt` of `shiftedKernel` on $(-\infty, t_{k-\theta})$. -/
theorem hasDerivAt_shiftedKernel {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {s : ℝ} (hs : s < G.shiftedTimeLevel (offsetParam α) k hk1 hkK) :
    HasDerivAt (shiftedKernel G α k hk1 hkK) (shiftedKernelDeriv G α k hk1 hkK s) s := by
  let tStar := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  have hdiv := (hasDerivAt_const_sub_rpow (p := (1 - α) - 1) (sub_pos.mpr hs)).div_const
    (Real.Gamma (1 - α))
  have hfn : shiftedKernel G α k hk1 hkK =
      fun x : ℝ ↦ (tStar - x) ^ ((1 - α) - 1) / Real.Gamma (1 - α) := rfl
  rw [hfn]
  convert hdiv using 1
  rw [shiftedKernelDeriv_def]
  congr 1
  have hexp : (((1 - α) - 1) - 1 : ℝ) = -α - 1 := by ring
  rw [hexp]
  ring

/-- Strict positivity of `shiftedKernelDeriv` on $(-\infty, t_{k-\theta})$ for $0 < \alpha < 1$. -/
theorem shiftedKernelDeriv_pos {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {s : ℝ} (hs : s < G.shiftedTimeLevel (offsetParam α) k hk1 hkK) :
    0 < shiftedKernelDeriv G α k hk1 hkK s :=
  div_pos (mul_pos hα0 (Real.rpow_pos_of_pos (sub_pos.mpr hs) _))
    (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))

/-- Strict monotonicity of `shiftedKernelDeriv` on $(-\infty, t_{k-\theta})$ for $0 < \alpha < 1$.
-/
theorem shiftedKernelDeriv_strictMonoOn_Iio {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    StrictMonoOn (shiftedKernelDeriv G α k hk1 hkK)
      (Iio (G.shiftedTimeLevel (offsetParam α) k hk1 hkK)) := by
  let tStar := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  intro s₁ _ s₂ hs₂ hlt
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg (sub_pos.mpr hs₂) (sub_lt_sub_left hlt tStar) (by linarith)) hα0)
    (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))

/-- Strict monotonicity of `shiftedKernel` on $(-\infty, t_{k-\theta})$ for $0 < \alpha < 1$. -/
theorem shiftedKernel_strictMonoOn_Iio {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    StrictMonoOn (shiftedKernel G α k hk1 hkK)
      (Iio (G.shiftedTimeLevel (offsetParam α) k hk1 hkK)) := by
  let tStar := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  intro s₁ _ s₂ hs₂ hlt
  have hrpow : (tStar - s₁) ^ ((1 - α) - 1) < (tStar - s₂) ^ ((1 - α) - 1) :=
    Real.rpow_lt_rpow_of_neg (sub_pos.mpr hs₂) (sub_lt_sub_left hlt tStar) (by linarith)
  simp only [shiftedKernel_def, rlKernel_def]
  exact div_lt_div_of_pos_right hrpow (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))

/-- Strict monotonicity of `shiftedKernel` on $[0, t_{k-\theta})$ for $0 < \alpha < 1$. -/
theorem shiftedKernel_strictMonoOn {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    StrictMonoOn (shiftedKernel G α k hk1 hkK)
      (Ico 0 (G.shiftedTimeLevel (offsetParam α) k hk1 hkK)) :=
  (shiftedKernel_strictMonoOn_Iio G hα0 hα1 k hk1 hkK).mono Ico_subset_Iio_self

/-- Strict convexity of `shiftedKernel` on $(-\infty, t_{k-\theta})$ for $0 < \alpha < 1$. -/
theorem shiftedKernel_strictConvexOn_Iio {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    StrictConvexOn ℝ (Iio (G.shiftedTimeLevel (offsetParam α) k hk1 hkK))
      (shiftedKernel G α k hk1 hkK) := by
  let tStar := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  have hcont : ContinuousOn (shiftedKernel G α k hk1 hkK) (Iio tStar) :=
    fun s hs ↦ (hasDerivAt_shiftedKernel G α k hk1 hkK hs).continuousAt.continuousWithinAt
  have hderiv_mono : StrictMonoOn (deriv (shiftedKernel G α k hk1 hkK)) (interior (Iio tStar)) := by
    rw [interior_Iio]
    intro s₁ hs₁ s₂ hs₂ hlt
    rw [(hasDerivAt_shiftedKernel G α k hk1 hkK hs₁).deriv,
      (hasDerivAt_shiftedKernel G α k hk1 hkK hs₂).deriv]
    exact shiftedKernelDeriv_strictMonoOn_Iio G hα0 hα1 k hk1 hkK hs₁ hs₂ hlt
  exact hderiv_mono.strictConvexOn_of_deriv (convex_Iio tStar) hcont

/-- Strict convexity of `shiftedKernel` on $[0, t_{k-\theta})$ for $0 < \alpha < 1$. -/
theorem shiftedKernel_strictConvexOn {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    StrictConvexOn ℝ (Ico 0 (G.shiftedTimeLevel (offsetParam α) k hk1 hkK))
      (shiftedKernel G α k hk1 hkK) :=
  ⟨convex_Ico _ _, fun _ hx _ hy hxy _ _ ha hb hab ↦
    (shiftedKernel_strictConvexOn_Iio G hα0 hα1 k hk1 hkK).2 hx.2 hy.2 hxy ha hb hab⟩

/-- Exact integral of `shiftedKernel` over $[a, b] \subseteq (-\infty, t_{k-\theta}]$ for
$\alpha < 1$. -/
theorem integral_shiftedKernel {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) {α : ℝ}
    (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {a b : ℝ} (hab : a ≤ b) (hbt : b ≤ G.shiftedTimeLevel (offsetParam α) k hk1 hkK) :
    ∫ s in a..b, shiftedKernel G α k hk1 hkK s =
      ((G.shiftedTimeLevel (offsetParam α) k hk1 hkK - a) ^ (1 - α) -
        (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - b) ^ (1 - α)) /
        Real.Gamma (2 - α) :=
  integral_rlKernel_sub hα1 hab hbt

/-- Continuity of `shiftedKernelDeriv` on any closed interval
$[a, b] \subset (-\infty, t_{k-\theta})$. -/
theorem continuousOn_shiftedKernelDeriv {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) {a b : ℝ}
    (hbt : b < G.shiftedTimeLevel (offsetParam α) k hk1 hkK) :
    ContinuousOn (shiftedKernelDeriv G α k hk1 hkK) (Icc a b) := by
  refine ContinuousOn.div_const (ContinuousOn.const_mul ?_ _) _
  exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ hs ↦
    Or.inl (sub_pos.mpr (hs.2.trans_lt hbt)).ne'

/-- Continuity of `shiftedKernel` on any closed interval
$[a, b] \subset (-\infty, t_{k-\theta})$. -/
theorem continuousOn_shiftedKernel {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) {a b : ℝ}
    (hbt : b < G.shiftedTimeLevel (offsetParam α) k hk1 hkK) :
    ContinuousOn (shiftedKernel G α k hk1 hkK) (Icc a b) :=
  fun _ hs ↦
    (hasDerivAt_shiftedKernel G α k hk1 hkK (hs.2.trans_lt hbt)).continuousAt.continuousWithinAt

/-- Interval integrability of `shiftedKernel` on $[a, b] \subseteq (-\infty, t_{k-\theta}]$ for
$\alpha < 1$. -/
theorem intervalIntegrable_shiftedKernel {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {a b : ℝ} (hab : a ≤ b) (hbt : b ≤ G.shiftedTimeLevel (offsetParam α) k hk1 hkK) :
    IntervalIntegrable (shiftedKernel G α k hk1 hkK) volume a b :=
  intervalIntegrable_rlKernel_sub hα1 hab hbt

end Kernels

/-! ### 2. Discrete Alikhanov Coefficients and Discrete Caputo Operator -/

section DiscreteOperators

/-- Discrete Alikhanov coefficient
$\mathbf{a}^{(k-n,k)} = \frac{1}{\tau_n} \int_{t_{n-1}}^{\min\{t_n, t_{k-\theta}\}}
\omega_{1-\alpha}(t_{k-\theta} - s)\,\mathrm{d}s$ for $1 \le n \le k \le K$. -/
noncomputable def alikhanovA {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k) : ℝ :=
  (1 / G.localStep n hn1 (hnk.trans hkK)) *
    ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK)))..
      (min (G.timeLevel n (hnk.trans hkK)) (G.shiftedTimeLevel (offsetParam α) k hk1 hkK)),
      shiftedKernel G α k hk1 hkK s

/-- Definitional unfolding of `alikhanovA`. -/
theorem alikhanovA_def {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    alikhanovA G α k n hk1 hkK hn1 hnk =
      (1 / G.localStep n hn1 (hnk.trans hkK)) *
        ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK)))..
          (min (G.timeLevel n (hnk.trans hkK)) (G.shiftedTimeLevel (offsetParam α) k hk1 hkK)),
          shiftedKernel G α k hk1 hkK s :=
  rfl

/-- Discrete Alikhanov quadratic-correction coefficient
$\mathbf{b}^{(k-n,k)} = \frac{2}{\tau_n(\tau_n + \tau_{n+1})} \int_{t_{n-1}}^{t_n}
(s - t_{n-1/2}) \omega_{1-\alpha}(t_{k-\theta} - s)\,\mathrm{d}s$ for $1 \le n \le k - 1$. -/
noncomputable def alikhanovB {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) : ℝ :=
  (2 / (G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK) *
    (G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK) +
      G.localStep (n + 1) (Nat.le_add_left 1 n) (hnk.trans hkK)))) *
    ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)))..
      (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)),
      (s - (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)) +
        G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)) / 2) *
      shiftedKernel G α k hk1 hkK s

/-- Definitional unfolding of `alikhanovB`. -/
theorem alikhanovB_def {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    alikhanovB G α k n hk1 hkK hn1 hnk =
      (2 / (G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK) *
        (G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK) +
          G.localStep (n + 1) (Nat.le_add_left 1 n) (hnk.trans hkK)))) *
        ∫ s in (G.timeLevel (n - 1)
            ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)))..
          (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)),
          (s - (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)) +
            G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)) / 2) *
          shiftedKernel G α k hk1 hkK s :=
  rfl

/-- Discrete Alikhanov convolution kernel $\mathcal{D}^{(k-n,k)}$ for $1 \le n \le k \le K$. -/
noncomputable def alikhanovKernel {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k) : ℝ :=
  if hk_eq : k = 1 then
    alikhanovA G α k n hk1 hkK hn1 hnk
  else if hn_eq : n = 1 then
    alikhanovA G α k n hk1 hkK hn1 hnk - alikhanovB G α k n hk1 hkK hn1 (by omega)
  else if hnk_eq : n = k then
    alikhanovA G α k n hk1 hkK hn1 hnk +
      G.stepRatio (k - 1) (by omega) (by omega) *
        alikhanovB G α k (k - 1) hk1 hkK (by omega) (by omega)
  else
    alikhanovA G α k n hk1 hkK hn1 hnk +
      G.stepRatio (n - 1) (by omega) (by omega) *
        alikhanovB G α k (n - 1) hk1 hkK (by omega) (by omega) -
      alikhanovB G α k n hk1 hkK hn1 (by omega)

/-- Proof-irrelevance congruence for `alikhanovA`. -/
theorem alikhanovA_congr {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    {k k' n n' : ℕ} (hk : k = k') (hn : n = n')
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k)
    (hk1' : 1 ≤ k') (hkK' : k' ≤ K) (hn1' : 1 ≤ n') (hnk' : n' ≤ k') :
    alikhanovA G α k n hk1 hkK hn1 hnk = alikhanovA G α k' n' hk1' hkK' hn1' hnk' := by
  subst hk
  subst hn
  rfl

/-- Proof-irrelevance congruence for `alikhanovB`. -/
theorem alikhanovB_congr {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    {k k' n n' : ℕ} (hk : k = k') (hn : n = n')
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k)
    (hk1' : 1 ≤ k') (hkK' : k' ≤ K) (hn1' : 1 ≤ n') (hnk' : n' + 1 ≤ k') :
    alikhanovB G α k n hk1 hkK hn1 hnk = alikhanovB G α k' n' hk1' hkK' hn1' hnk' := by
  subst hk
  subst hn
  rfl

/-- Proof-irrelevance congruence for `alikhanovKernel`. -/
theorem alikhanovKernel_congr {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    {k k' n n' : ℕ} (hk : k = k') (hn : n = n')
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k)
    (hk1' : 1 ≤ k') (hkK' : k' ≤ K) (hn1' : 1 ≤ n') (hnk' : n' ≤ k') :
    alikhanovKernel G α k n hk1 hkK hn1 hnk =
      alikhanovKernel G α k' n' hk1' hkK' hn1' hnk' := by
  subst hk
  subst hn
  rfl

/-- Single-step formula $\mathcal{D}^{(0,1)} = \mathbf{a}^{(0,1)}$ when $k = 1$. -/
theorem alikhanovKernel_one {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (hk1 : 1 ≤ K) :
    alikhanovKernel G α 1 1 le_rfl hk1 le_rfl le_rfl =
      alikhanovA G α 1 1 le_rfl hk1 le_rfl le_rfl := by
  rw [alikhanovKernel]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Leading kernel formula $\mathcal{D}^{(0,k)} = \mathbf{a}^{(0,k)} +
\rho_{k-1} \mathbf{b}^{(1,k)}$ for $2 \le k \le K$. -/
theorem alikhanovKernel_diag {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k : ℕ) (hk2 : 2 ≤ k) (hkK : k ≤ K) :
    alikhanovKernel G α k k (by omega) hkK (by omega) le_rfl =
      alikhanovA G α k k (by omega) hkK (by omega) le_rfl +
        G.stepRatio (k - 1) (by omega) (by omega) *
          alikhanovB G α k (k - 1) (by omega) hkK (by omega) (by omega) := by
  rw [alikhanovKernel]
  split_ifs <;> first | rfl | omega

/-- First-step kernel formula $\mathcal{D}^{(k-1,k)} = \mathbf{a}^{(k-1,k)} - \mathbf{b}^{(k-1,k)}$
for $2 \le k \le K$. -/
theorem alikhanovKernel_first {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k : ℕ) (hk2 : 2 ≤ k) (hkK : k ≤ K) :
    alikhanovKernel G α k 1 (by omega) hkK le_rfl (by omega) =
      alikhanovA G α k 1 (by omega) hkK le_rfl (by omega) -
        alikhanovB G α k 1 (by omega) hkK le_rfl hk2 := by
  rw [alikhanovKernel]
  split_ifs <;> first | rfl | omega

/-- Interior kernel formula $\mathcal{D}^{(k-n,k)} = \mathbf{a}^{(k-n,k)} +
\rho_{n-1} \mathbf{b}^{(k-n+1,k)} - \mathbf{b}^{(k-n,k)}$ for $2 \le n \le k - 1$. -/
theorem alikhanovKernel_mid {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k n : ℕ) (hkK : k ≤ K) (hn2 : 2 ≤ n) (hnk : n + 1 ≤ k) :
    alikhanovKernel G α k n (by omega) hkK (by omega) (by omega) =
      alikhanovA G α k n (by omega) hkK (by omega) (by omega) +
        G.stepRatio (n - 1) (by omega) (by omega) *
          alikhanovB G α k (n - 1) (by omega) hkK (by omega) (by omega) -
        alikhanovB G α k n (by omega) hkK (by omega) hnk := by
  rw [alikhanovKernel]
  split_ifs <;> first | rfl | omega

/-- Nonuniform discrete Alikhanov Caputo operator
$({}_0^{\mathcal{C}}\partial_t^\alpha v)^{k-\theta} = \sum_{n=1}^k \mathcal{D}^{(k-n,k)}
\nabla_\tau v^n$ for $1 \le k \le K$. -/
noncomputable def alikhanovDiscreteCaputo {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α : ℝ) (v : ℕ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 k).attach,
    alikhanovKernel G α k n.1 hk1 hkK
      (Finset.mem_Icc.mp n.2).1 (Finset.mem_Icc.mp n.2).2 *
      backwardDiff v n.1

/-- Definitional unfolding of `alikhanovDiscreteCaputo`. -/
theorem alikhanovDiscreteCaputo_def {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α : ℝ) (v : ℕ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    alikhanovDiscreteCaputo G α v k hk1 hkK =
      ∑ n ∈ (Finset.Icc 1 k).attach,
        alikhanovKernel G α k n.1 hk1 hkK
          (Finset.mem_Icc.mp n.2).1 (Finset.mem_Icc.mp n.2).2 *
          backwardDiff v n.1 :=
  rfl

private lemma sum_alikhanov_rearrange (k : ℕ) (hk1 : 1 ≤ k)
    (A B R D W : ℕ → ℝ)
    (h1 : k = 1 → D 1 = A 1)
    (hfirst : 2 ≤ k → D 1 = A 1 - B 1)
    (hmid : ∀ n, 2 ≤ n → n + 1 ≤ k → D n = A n + R (n - 1) * B (n - 1) - B n)
    (hdiag : 2 ≤ k → D k = A k + R (k - 1) * B (k - 1)) :
    ∑ n ∈ Finset.Icc 1 k, D n * W n =
      A k * W k + ∑ n ∈ Finset.Icc 1 (k - 1), (A n * W n + B n * (R n * W (n + 1) - W n)) := by
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · simp [h1 rfl]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hdiag' : D (m + 1) = A (m + 1) + R m * B m := by simpa using hdiag hk2
  have hfirst' : D 1 = A 1 - B 1 := hfirst hk2
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), hdiag']
  simp only [Nat.add_sub_cancel]
  have hsplit : ∑ n ∈ Finset.Icc 1 m, (A n * W n + B n * (R n * W (n + 1) - W n)) =
      (∑ n ∈ Finset.Icc 1 m, A n * W n) +
      (∑ n ∈ Finset.Icc 1 m, R n * B n * W (n + 1)) -
      (∑ n ∈ Finset.Icc 1 m, B n * W n) := by
    simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcomm : (∑ x ∈ Finset.Icc 1 m, B x * (R x * W (x + 1))) =
        ∑ x ∈ Finset.Icc 1 m, R x * B x * W (x + 1) :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hcomm, add_sub_assoc]
  rw [hsplit]
  have hshift : ∑ n ∈ Finset.Icc 1 m, R n * B n * W (n + 1) =
      ∑ j ∈ Finset.Icc 2 (m + 1), R (j - 1) * B (j - 1) * W j := by
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      omega
    · intro a _ b _ hab
      exact Nat.succ.inj hab
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.sub_add_cancel (by omega)⟩
    · intro n _
      simp
  rw [hshift, Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1)]
  simp only [Nat.add_sub_cancel]
  have hIcc_lhs : ∑ n ∈ Finset.Icc 1 m, D n * W n =
      D 1 * W 1 + ∑ n ∈ Finset.Icc 2 m, D n * W n := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc hm1]
    rfl
  have hIcc_A : ∑ n ∈ Finset.Icc 1 m, A n * W n =
      A 1 * W 1 + ∑ n ∈ Finset.Icc 2 m, A n * W n := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc hm1]
    rfl
  have hIcc_B : ∑ n ∈ Finset.Icc 1 m, B n * W n =
      B 1 * W 1 + ∑ n ∈ Finset.Icc 2 m, B n * W n := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc hm1]
    rfl
  have hmid_sum : ∑ n ∈ Finset.Icc 2 m, D n * W n =
      (∑ n ∈ Finset.Icc 2 m, A n * W n) +
      (∑ n ∈ Finset.Icc 2 m, R (n - 1) * B (n - 1) * W n) -
      (∑ n ∈ Finset.Icc 2 m, B n * W n) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [hmid n hn.1 (by omega)]
    ring
  rw [hIcc_lhs, hIcc_A, hIcc_B, hmid_sum, hfirst']
  ring

/-- Algebraic rearrangement identity connecting `alikhanovDiscreteCaputo` with the
$\mathbf{a}^{(k-n,k)}, \mathbf{b}^{(k-n,k)}$ sum in `\eqref{eq3.1_P4}`. -/
theorem alikhanovDiscreteCaputo_eq_ab_sum {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α : ℝ) (v : ℕ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    alikhanovDiscreteCaputo G α v k hk1 hkK =
      alikhanovA G α k k hk1 hkK hk1 le_rfl * backwardDiff v k +
        ∑ n ∈ (Finset.Icc 1 (k - 1)).attach,
          (alikhanovA G α k n.1 hk1 hkK
              (Finset.mem_Icc.mp n.2).1 ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)) *
              backwardDiff v n.1 +
            alikhanovB G α k n.1 hk1 hkK
              (Finset.mem_Icc.mp n.2).1 (by have := (Finset.mem_Icc.mp n.2).2; omega) *
              (G.stepRatio n.1 (Finset.mem_Icc.mp n.2).1
                  ((by have := (Finset.mem_Icc.mp n.2).2; omega : n.1 + 1 ≤ k).trans hkK) *
                backwardDiff v (n.1 + 1) - backwardDiff v n.1)) := by
  classical
  let A : ℕ → ℝ := fun n ↦ if h : 1 ≤ n ∧ n ≤ k then alikhanovA G α k n hk1 hkK h.1 h.2 else 0
  let B : ℕ → ℝ := fun n ↦
    if h : 1 ≤ n ∧ n + 1 ≤ k then alikhanovB G α k n hk1 hkK h.1 h.2 else 0
  let R : ℕ → ℝ := fun n ↦
    if h : 1 ≤ n ∧ n + 1 ≤ k then G.stepRatio n h.1 (h.2.trans hkK) else 0
  let D : ℕ → ℝ := fun n ↦
    if h : 1 ≤ n ∧ n ≤ k then alikhanovKernel G α k n hk1 hkK h.1 h.2 else 0
  have hrearr := sum_alikhanov_rearrange k hk1 A B R D (backwardDiff v)
    (by rintro rfl; simp [D, A, alikhanovKernel_one G α hkK])
    (by intro hk2
        have h1lt : 1 < k := by omega
        simp [D, A, B, hk1, h1lt, alikhanovKernel_first G α k hk2 hkK])
    (by intro n hn2 hnk
        have hn1 : 1 ≤ n := by omega
        have hnk' : n ≤ k := by omega
        have hn_lt : n < k := by omega
        have hnm1_1 : 1 ≤ n - 1 := by omega
        have hnm1_lt : n - 1 < k := by omega
        simp [D, A, R, B, hn1, hnk', hn_lt, hnm1_1, hnm1_lt,
          alikhanovKernel_mid G α k n hkK hn2 hnk])
    (by intro hk2
        have hkm1_1 : 1 ≤ k - 1 := by omega
        have hkm1_lt : k - 1 < k := by omega
        simp [D, A, R, B, hk1, hkm1_1, hkm1_lt, alikhanovKernel_diag G α k hk2 hkK])
  rw [alikhanovDiscreteCaputo_def]
  have hlhs : (∑ n ∈ (Finset.Icc 1 k).attach,
      alikhanovKernel G α k n.1 hk1 hkK
        (Finset.mem_Icc.mp n.2).1 (Finset.mem_Icc.mp n.2).2 * backwardDiff v n.1) =
      ∑ n ∈ Finset.Icc 1 k, D n * backwardDiff v n := by
    rw [← Finset.sum_attach (Finset.Icc 1 k) (fun n ↦ D n * backwardDiff v n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn := Finset.mem_Icc.mp n.2
    simp [D, hn]
  have hrhs : (∑ n ∈ (Finset.Icc 1 (k - 1)).attach,
      (alikhanovA G α k n.1 hk1 hkK
          (Finset.mem_Icc.mp n.2).1 ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)) *
          backwardDiff v n.1 +
        alikhanovB G α k n.1 hk1 hkK
          (Finset.mem_Icc.mp n.2).1 (by have := (Finset.mem_Icc.mp n.2).2; omega) *
          (G.stepRatio n.1 (Finset.mem_Icc.mp n.2).1
              ((by have := (Finset.mem_Icc.mp n.2).2; omega : n.1 + 1 ≤ k).trans hkK) *
            backwardDiff v (n.1 + 1) - backwardDiff v n.1))) =
      ∑ n ∈ Finset.Icc 1 (k - 1),
        (A n * backwardDiff v n + B n * (R n * backwardDiff v (n + 1) - backwardDiff v n)) := by
    rw [← Finset.sum_attach (Finset.Icc 1 (k - 1))
      (fun n ↦ A n * backwardDiff v n + B n * (R n * backwardDiff v (n + 1) - backwardDiff v n))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn := Finset.mem_Icc.mp n.2
    have hn_le : n.1 ≤ k := hn.2.trans (Nat.sub_le k 1)
    have hn_lt : n.1 < k := by omega
    simp [A, B, R, hn.1, hn_le, hn_lt]
  rw [hlhs, hrhs, hrearr]
  simp [A, hk1]

/-- Exact equivalence `\eqref{eq3.1_P4}` between `alikhanovDiscreteCaputo` and the piecewise
linear/quadratic interpolant integral representation for $0 < \alpha < 1$. -/
theorem alikhanovDiscreteCaputo_eq_interpolant_integral {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (v : ℕ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    alikhanovDiscreteCaputo G α v k hk1 hkK =
      (∫ s in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..
          (G.shiftedTimeLevel (offsetParam α) k hk1 hkK),
          shiftedKernel G α k hk1 hkK s * (backwardDiff v k / G.localStep k hk1 hkK)) +
        ∑ n ∈ (Finset.Icc 1 (k - 1)).attach,
          ∫ s in (G.timeLevel (n.1 - 1)
              ((Nat.sub_le n.1 1).trans
                (((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
            (G.timeLevel n.1 (((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)).trans hkK)),
            shiftedKernel G α k hk1 hkK s *
              (backwardDiff v n.1 /
                  G.localStep n.1 (Finset.mem_Icc.mp n.2).1
                    (((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)).trans hkK) +
                (2 * (s - (G.timeLevel (n.1 - 1)
                      ((Nat.sub_le n.1 1).trans
                        (((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)).trans hkK)) +
                    G.timeLevel n.1
                      (((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)).trans hkK)) / 2) /
                  (G.localStep n.1 (Finset.mem_Icc.mp n.2).1
                      (((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)).trans hkK) *
                    (G.localStep n.1 (Finset.mem_Icc.mp n.2).1
                        (((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)).trans hkK) +
                      G.localStep (n.1 + 1) (Nat.le_add_left 1 n.1)
                        ((by have := (Finset.mem_Icc.mp n.2).2; omega :
                          n.1 + 1 ≤ k).trans hkK)))) *
                  (G.stepRatio n.1 (Finset.mem_Icc.mp n.2).1
                      ((by have := (Finset.mem_Icc.mp n.2).2; omega :
                        n.1 + 1 ≤ k).trans hkK) *
                    backwardDiff v (n.1 + 1) - backwardDiff v n.1)) := by
  rw [alikhanovDiscreteCaputo_eq_ab_sum]
  let tStar := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  have hmin_k : min (G.timeLevel k hkK) tStar = tStar :=
    min_eq_right
      (G.shiftedTimeLevel_lt_timeLevel (offsetParam α) k hk1 hkK (offsetParam_pos hα0)).le
  have hloc : alikhanovA G α k k hk1 hkK hk1 le_rfl * backwardDiff v k =
      ∫ s in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..tStar,
        shiftedKernel G α k hk1 hkK s * (backwardDiff v k / G.localStep k hk1 hkK) := by
    rw [alikhanovA_def, hmin_k, intervalIntegral.integral_mul_const]
    ring
  rw [hloc]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn := Finset.mem_Icc.mp n.2
  have hn1 : 1 ≤ n.1 := hn.1
  have hnk_lt : n.1 + 1 ≤ k := by omega
  have hnk : n.1 ≤ k := Nat.le_of_succ_le hnk_lt
  have hnK : n.1 ≤ K := hnk.trans hkK
  have hnm1K : n.1 - 1 ≤ K := (Nat.sub_le n.1 1).trans hnK
  have hn1K : n.1 + 1 ≤ K := hnk_lt.trans hkK
  let a := G.timeLevel (n.1 - 1) hnm1K
  let b := G.timeLevel n.1 hnK
  let τn := G.localStep n.1 hn1 hnK
  let τn1 := G.localStep (n.1 + 1) (Nat.le_add_left 1 n.1) hn1K
  let ρn := G.stepRatio n.1 hn1 hn1K
  let Δv := backwardDiff v n.1
  let Δv1 := backwardDiff v (n.1 + 1)
  have hab : a ≤ b := G.timeLevel_mono hnm1K hnK (Nat.sub_le n.1 1)
  have hbt : b ≤ tStar :=
    (G.timeLevel_mono hnK ((Nat.sub_le k 1).trans hkK) (by omega)).trans
      (G.timeLevel_pred_lt_shiftedTimeLevel (offsetParam α) k hk1 hkK
        (offsetParam_lt_one hα1)).le
  have hint_g := intervalIntegrable_shiftedKernel G hα1 k hk1 hkK hab hbt
  have hint_f1 : IntervalIntegrable (fun s ↦ shiftedKernel G α k hk1 hkK s * (Δv / τn))
      volume a b := hint_g.mul_const _
  have hint_f2 : IntervalIntegrable
      (fun s ↦ shiftedKernel G α k hk1 hkK s *
        ((2 * (s - (a + b) / 2) / (τn * (τn + τn1))) * (ρn * Δv1 - Δv))) volume a b :=
    hint_g.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have h_eq : (fun s ↦ shiftedKernel G α k hk1 hkK s *
      (Δv / τn + (2 * (s - (a + b) / 2) / (τn * (τn + τn1))) * (ρn * Δv1 - Δv))) =
      fun s ↦ shiftedKernel G α k hk1 hkK s * (Δv / τn) +
        shiftedKernel G α k hk1 hkK s *
          ((2 * (s - (a + b) / 2) / (τn * (τn + τn1))) * (ρn * Δv1 - Δv)) := by
    ext s
    ring
  rw [h_eq, intervalIntegral.integral_add hint_f1 hint_f2]
  have hterm1 : alikhanovA G α k n.1 hk1 hkK hn1 hnk * Δv =
      ∫ s in a..b, shiftedKernel G α k hk1 hkK s * (Δv / τn) := by
    rw [alikhanovA_def, min_eq_left hbt, intervalIntegral.integral_mul_const]
    ring
  have hterm2 : alikhanovB G α k n.1 hk1 hkK hn1 hnk_lt * (ρn * Δv1 - Δv) =
      ∫ s in a..b, shiftedKernel G α k hk1 hkK s *
        ((2 * (s - (a + b) / 2) / (τn * (τn + τn1))) * (ρn * Δv1 - Δv)) := by
    rw [alikhanovB_def]
    have h_eq2 : (fun s ↦ shiftedKernel G α k hk1 hkK s *
        ((2 * (s - (a + b) / 2) / (τn * (τn + τn1))) * (ρn * Δv1 - Δv))) =
        fun s ↦ (2 / (τn * (τn + τn1)) * (ρn * Δv1 - Δv)) *
          ((s - (a + b) / 2) * shiftedKernel G α k hk1 hkK s) := by
      ext s
      ring
    rw [h_eq2, intervalIntegral.integral_const_mul]
    ring
  rw [hterm1, hterm2]

end DiscreteOperators

/-! ### 3. Integration by Parts and Coefficient Estimates -/

section CoefficientBounds

/-- Closed-form expression for `alikhanovA`:
$\mathbf{a}^{(k-n,k)} = \frac{(t_{k-\theta} - t_{n-1})^{1-\alpha} -
(t_{k-\theta} - \min\{t_n, t_{k-\theta}\})^{1-\alpha}}{\tau_n \Gamma(2 - \alpha)}$. -/
theorem alikhanovA_eq {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) {α : ℝ} (hα1 : α < 1)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    alikhanovA G α k n hk1 hkK hn1 hnk =
      ((G.shiftedTimeLevel (offsetParam α) k hk1 hkK -
          G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK))) ^ (1 - α) -
        (G.shiftedTimeLevel (offsetParam α) k hk1 hkK -
          min (G.timeLevel n (hnk.trans hkK))
            (G.shiftedTimeLevel (offsetParam α) k hk1 hkK)) ^ (1 - α)) /
        (G.localStep n hn1 (hnk.trans hkK) * Real.Gamma (2 - α)) := by
  rw [alikhanovA_def]
  set tStar := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  set a := G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK))
  set b := min (G.timeLevel n (hnk.trans hkK)) tStar
  have hab : a ≤ b := by
    refine le_min (G.timeLevel_mono _ _ (Nat.sub_le n 1)) ?_
    exact (G.timeLevel_mono _ _ (Nat.sub_le_sub_right hnk 1)).trans
      (G.timeLevel_pred_lt_shiftedTimeLevel (offsetParam α) k hk1 hkK
        (offsetParam_lt_one hα1)).le
  rw [integral_shiftedKernel G hα1 k hk1 hkK hab (min_le_right _ _)]
  ring

/-- For $n < k \le K$ and $\alpha < 1$, the grid node $t_n$ is strictly less than the shifted
level $t_{k-\theta}$. -/
theorem timeLevel_lt_shiftedTimeLevel {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα1 : α < 1) {k n : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (hnk : n < k) :
    G.timeLevel n (hnk.le.trans hkK) < G.shiftedTimeLevel (offsetParam α) k hk1 hkK :=
  (G.timeLevel_mono (hnk.le.trans hkK) ((Nat.sub_le k 1).trans hkK)
      (Nat.le_sub_one_of_lt hnk)).trans_lt
    (G.timeLevel_pred_lt_shiftedTimeLevel (offsetParam α) k hk1 hkK (offsetParam_lt_one hα1))

/-- Integral formula for `alikhanovA` when $n < k$:
$\mathbf{a}^{(k-n,k)} = \frac{1}{\tau_n} \int_{t_{n-1}}^{t_n} \omega_{1-\alpha}(t_{k-\theta} - s)
\,\mathrm{d}s$. -/
theorem alikhanovA_eq_integral_of_lt {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n < k) :
    alikhanovA G α k n hk1 hkK hn1 hnk.le =
      (1 / G.localStep n hn1 (hnk.le.trans hkK)) *
        ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK)))..
          (G.timeLevel n (hnk.le.trans hkK)), shiftedKernel G α k hk1 hkK s := by
  rw [alikhanovA_def, min_eq_left (timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk).le]

/-- Exact formula for the leading coefficient
$\mathbf{a}^{(0,k)} = \frac{(1 - \alpha/2)^{1-\alpha} \tau_k^{-\alpha}}{\Gamma(2 - \alpha)}$. -/
theorem alikhanovA_zero_eq {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    alikhanovA G α k k hk1 hkK hk1 le_rfl =
      (1 - α / 2) ^ (1 - α) * (G.localStep k hk1 hkK) ^ (-α) / Real.Gamma (2 - α) := by
  rw [alikhanovA_eq G hα1 k k hk1 hkK hk1 le_rfl]
  have hmin : min (G.timeLevel k hkK) (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) =
      G.shiftedTimeLevel (offsetParam α) k hk1 hkK :=
    min_eq_right
      (G.shiftedTimeLevel_lt_timeLevel (offsetParam α) k hk1 hkK (offsetParam_pos hα0)).le
  rw [hmin, sub_self, Real.zero_rpow (sub_pos.mpr hα1).ne', sub_zero,
    G.shiftedTimeLevel_sub_eq, offsetParam_def]
  have hτ_pos := G.localStep_pos k hk1 hkK
  have hτ_pow : (G.localStep k hk1 hkK) ^ (1 - α) / G.localStep k hk1 hkK =
      (G.localStep k hk1 hkK) ^ (-α) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hτ_pos]
    congr 1; ring
  rw [Real.mul_rpow (by linarith) hτ_pos.le, ← div_div, mul_div_assoc, hτ_pow]

/-- Relation $g(t_{k-1}) = \frac{1 - 2\theta}{1 - \theta} \mathbf{a}^{(0,k)}$ for $0 < \alpha < 1$.
-/
theorem shiftedKernel_at_pred_eq {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    shiftedKernel G α k hk1 hkK (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) =
      ((1 - 2 * offsetParam α) / (1 - offsetParam α)) *
        alikhanovA G α k k hk1 hkK hk1 le_rfl := by
  rw [shiftedKernel_def, rlKernel_def, alikhanovA_zero_eq G hα0 hα1 k hk1 hkK,
    G.shiftedTimeLevel_sub_eq]
  have hτ_pos := G.localStep_pos k hk1 hkK
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1θ := one_sub_offsetParam_pos hα1
  have hG : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    have h2α : (2 - α : ℝ) = (1 - α) + 1 := by ring
    rw [h2α, Real.Gamma_add_one h1α.ne']
  have hpow : (1 - offsetParam α) ^ ((1 - α) - 1) =
      (1 - offsetParam α) ^ (1 - α) / (1 - offsetParam α) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h1θ]
    congr 1
  rw [Real.mul_rpow h1θ.le hτ_pos.le, hG, hpow, offsetParam_def]
  have hexp : ((1 - α) - 1 : ℝ) = -α := by ring
  have h1θ' : (0 : ℝ) < 1 - α / 2 := by linarith
  rw [hexp]
  field_simp [hτ_pos.ne', h1θ'.ne', h1α.ne', (Real.Gamma_pos_of_pos h1α).ne']

/-- Strict positivity of `alikhanovA` for $\alpha < 1$ and $1 \le n \le k \le K$. -/
theorem alikhanovA_pos {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    0 < alikhanovA G α k n hk1 hkK hn1 hnk := by
  rw [alikhanovA_eq G hα1 k n hk1 hkK hn1 hnk]
  let tStar := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  let a := G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK))
  let b := min (G.timeLevel n (hnk.trans hkK)) tStar
  have hab : a < b := lt_min (G.timeLevel_strictMono _ _ (Nat.sub_lt hn1 Nat.zero_lt_one))
    ((G.timeLevel_mono _ _ (Nat.sub_le_sub_right hnk 1)).trans_lt
      (G.timeLevel_pred_lt_shiftedTimeLevel (offsetParam α) k hk1 hkK (offsetParam_lt_one hα1)))
  have hrpow := Real.rpow_lt_rpow (sub_nonneg.mpr (min_le_right _ _))
    (sub_lt_sub_left hab tStar) (sub_pos.mpr hα1)
  exact div_pos (sub_pos.mpr hrpow)
    (mul_pos (G.localStep_pos n hn1 (hnk.trans hkK))
      (Real.Gamma_pos_of_pos (sub_pos.mpr (by linarith : α < 2))))

/-- Integration-by-parts identity for `alikhanovB` on $[t_{n-1}, t_n]$:
$\mathbf{b}^{(k-n,k)} = \frac{1}{\tau_n(\tau_n + \tau_{n+1})} \int_{t_{n-1}}^{t_n}
(t_n - s)(s - t_{n-1}) g'(s)\,\mathrm{d}s$. -/
theorem alikhanovB_eq_integral_deriv {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    alikhanovB G α k n hk1 hkK hn1 hnk =
      (1 / (G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK) *
        (G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK) +
          G.localStep (n + 1) (Nat.le_add_left 1 n) (hnk.trans hkK)))) *
        ∫ s in (G.timeLevel (n - 1)
            ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)))..
          (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)),
          (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK) - s) *
            (s - G.timeLevel (n - 1)
              ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK))) *
            shiftedKernelDeriv G α k hk1 hkK s := by
  have hnK : n ≤ K := (Nat.le_of_succ_le hnk).trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  let a := G.timeLevel (n - 1) hnm1K
  let b := G.timeLevel n hnK
  have hab : a ≤ b := G.timeLevel_mono hnm1K hnK (Nat.sub_le n 1)
  have hbt := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk
  let u : ℝ → ℝ := fun s ↦ (b - s) * (s - a)
  let u' : ℝ → ℝ := fun s ↦ -2 * (s - (a + b) / 2)
  have hu_deriv : ∀ s, HasDerivAt u (u' s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ ↦ b - x) (-1) s := by simpa using (hasDerivAt_id s).const_sub b
    have h2 : HasDerivAt (fun x : ℝ ↦ x - a) 1 s := by simpa using (hasDerivAt_id s).sub_const a
    convert h1.mul h2 using 1
    ring
  have hv_deriv : ∀ s ∈ uIcc a b,
      HasDerivAt (shiftedKernel G α k hk1 hkK) (shiftedKernelDeriv G α k hk1 hkK s) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact hasDerivAt_shiftedKernel G α k hk1 hkK (hs.2.trans_lt hbt)
  have hv'_cont : ContinuousOn (shiftedKernelDeriv G α k hk1 hkK) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_shiftedKernelDeriv G α k hk1 hkK hbt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (Continuous.continuousOn (by fun_prop))
    (HasDerivAt.continuousOn fun s hs ↦ hv_deriv s hs)
    (fun s _ ↦ hu_deriv s)
    (fun s hs ↦ hv_deriv s (mem_Icc_of_Ioo hs))
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    hv'_cont.intervalIntegrable
  have hua : u a = 0 := by simp [u]
  have hub : u b = 0 := by simp [u]
  rw [hua, hub, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  have hneg : -∫ s in a..b, u' s * shiftedKernel G α k hk1 hkK s =
      2 * ∫ s in a..b, (s - (a + b) / 2) * shiftedKernel G α k hk1 hkK s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1
    ext s
    simp only [u']
    ring
  rw [hneg] at hibp
  rw [alikhanovB_def]
  change (2 / (G.localStep n hn1 hnK *
      (G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) (hnk.trans hkK)))) *
      ∫ s in a..b, (s - (a + b) / 2) * shiftedKernel G α k hk1 hkK s =
    (1 / (G.localStep n hn1 hnK *
      (G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) (hnk.trans hkK)))) *
      ∫ s in a..b, u s * shiftedKernelDeriv G α k hk1 hkK s
  rw [hibp]
  ring

/-- Strict positivity of `alikhanovB` for $0 < \alpha < 1$ and $1 \le n \le k - 1$. -/
theorem alikhanovB_pos {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    0 < alikhanovB G α k n hk1 hkK hn1 hnk := by
  rw [alikhanovB_eq_integral_deriv G hα1 k n hk1 hkK hn1 hnk]
  have hbt := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk
  have hab : G.timeLevel (n - 1) ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)) <
      G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK) :=
    G.timeLevel_strictMono _ _ (Nat.sub_lt hn1 Nat.zero_lt_one)
  have hf_cont : ContinuousOn
      (fun s ↦ (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK) - s) *
        (s - G.timeLevel (n - 1) ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK))) *
        shiftedKernelDeriv G α k hk1 hkK s)
      (Icc (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)))
        (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK))) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuousOn_shiftedKernelDeriv G α k hk1 hkK hbt)
  refine mul_pos (one_div_pos.mpr (mul_pos (G.localStep_pos n hn1 _)
      (add_pos (G.localStep_pos n hn1 _) (G.localStep_pos (n + 1) (Nat.le_add_left 1 n) _)))) ?_
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hf_cont.intervalIntegrable_of_Icc hab.le)
    ?_ hab
  rintro s ⟨hsa, hsb⟩
  exact mul_pos (mul_pos (sub_pos.mpr hsb) (sub_pos.mpr hsa))
    (shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK (hsb.le.trans_lt hbt))

/-- Upper bound $\mathbf{b}^{(k-n,k)} \le \frac{\rho_n}{1 + \rho_n} \mathbf{a}^{(k-n,k)}$ for
$1 \le n \le k - 1$ and $\alpha < 1$. -/
theorem alikhanovB_le_stepRatio_mul {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    alikhanovB G α k n hk1 hkK hn1 hnk ≤
      (G.stepRatio n hn1 (hnk.trans hkK) / (1 + G.stepRatio n hn1 (hnk.trans hkK))) *
        alikhanovA G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) := by
  have hn1K : n + 1 ≤ K := hnk.trans hkK
  have hnK : n ≤ K := (Nat.le_of_succ_le hnk).trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  have hbt := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk
  let a := G.timeLevel (n - 1) hnm1K
  let b := G.timeLevel n hnK
  have hab : a ≤ b := G.timeLevel_mono hnm1K hnK (Nat.sub_le n 1)
  have hint_g := intervalIntegrable_shiftedKernel G hα1 k hk1 hkK hab hbt.le
  have hτn_eq : G.localStep n hn1 hnK = b - a := G.localStep_def n hn1 hnK
  have hmono : (∫ s in a..b, (s - (a + b) / 2) * shiftedKernel G α k hk1 hkK s) ≤
      ∫ s in a..b, (G.localStep n hn1 hnK / 2) * shiftedKernel G α k hk1 hkK s := by
    refine intervalIntegral.integral_mono_on hab
      (hint_g.continuousOn_mul (Continuous.continuousOn (by fun_prop))) (hint_g.const_mul _) ?_
    rintro s ⟨_, hsb⟩
    exact mul_le_mul_of_nonneg_right (by linarith)
      (shiftedKernel_nonneg G hα1 k hk1 hkK (hsb.trans hbt.le))
  rw [intervalIntegral.integral_const_mul] at hmono
  have hτn_pos := G.localStep_pos n hn1 hnK
  have hτn1_pos := G.localStep_pos (n + 1) (Nat.le_add_left 1 n) hn1K
  have hB_le : alikhanovB G α k n hk1 hkK hn1 hnk ≤
      (2 / (G.localStep n hn1 hnK *
        (G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K))) *
        (G.localStep n hn1 hnK / 2) * ∫ s in a..b, shiftedKernel G α k hk1 hkK s := by
    rw [alikhanovB_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  have hratio_eq : G.stepRatio n hn1 hn1K / (1 + G.stepRatio n hn1 hn1K) *
      (1 / G.localStep n hn1 hnK) =
      (2 / (G.localStep n hn1 hnK *
        (G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K))) *
        (G.localStep n hn1 hnK / 2) := by
    rw [G.stepRatio_def]
    field_simp [hτn_pos.ne', hτn1_pos.ne', (add_pos hτn_pos hτn1_pos).ne']
    ring
  rw [alikhanovA_eq_integral_of_lt G hα1 k n hk1 hkK hn1 hnk, ← mul_assoc, hratio_eq]
  exact hB_le

private lemma integral_sub_mul_sub_eq (a b : ℝ) :
    ∫ s in a..b, (b - s) * (s - a) = (b - a) ^ 3 / 6 := by
  let F : ℝ → ℝ := fun s ↦ -((s - a) ^ 3) / 3 + ((b - a) * (s - a) ^ 2) / 2
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt F ((b - s) * (s - a)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ -((x - a) ^ 3) / 3) (-(3 * (s - a) ^ 2) / 3) s := by
      simpa using (((hasDerivAt_id s).sub_const a).pow 3).neg.div_const 3
    have h2 : HasDerivAt (fun x : ℝ ↦ ((b - a) * (x - a) ^ 2) / 2)
        (((b - a) * (2 * (s - a))) / 2) s := by
      simpa using ((((hasDerivAt_id s).sub_const a).pow 2).const_mul (b - a)).div_const 2
    convert h1.add h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]
  simp only [F]
  ring

private lemma alikhanovB_le_of_mul_deriv_le {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) {φ : ℝ → ℝ}
    (hφ_int : IntervalIntegrable φ volume
      (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)))
      (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)))
    (hφ_le : ∀ s ∈ Icc
        (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)))
        (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)),
      (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK) - s) *
        (s - G.timeLevel (n - 1)
          ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK))) *
        shiftedKernelDeriv G α k hk1 hkK s ≤ φ s) :
    alikhanovB G α k n hk1 hkK hn1 hnk ≤
      (1 / (G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK) *
        (G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK) +
          G.localStep (n + 1) (Nat.le_add_left 1 n) (hnk.trans hkK)))) *
        ∫ s in (G.timeLevel (n - 1)
            ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)))..
          (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)), φ s := by
  rw [alikhanovB_eq_integral_deriv G hα1 k n hk1 hkK hn1 hnk]
  have hnK : n ≤ K := (Nat.le_of_succ_le hnk).trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  have hn1K : n + 1 ≤ K := hnk.trans hkK
  let a := G.timeLevel (n - 1) hnm1K
  let b := G.timeLevel n hnK
  have hab : a ≤ b := G.timeLevel_mono hnm1K hnK (Nat.sub_le n 1)
  have hbt := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk
  have hv'_int : IntervalIntegrable
      (fun s ↦ (b - s) * (s - a) * shiftedKernelDeriv G α k hk1 hkK s) volume a b :=
    ((continuousOn_shiftedKernelDeriv G α k hk1 hkK hbt).intervalIntegrable_of_Icc
      hab).continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hτn_pos := G.localStep_pos n hn1 hnK
  have hτn1_pos := G.localStep_pos (n + 1) (Nat.le_add_left 1 n) hn1K
  have hpre : 0 ≤ 1 / (G.localStep n hn1 hnK *
      (G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K)) := by positivity
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hab hv'_int hφ_int hφ_le) hpre

/-- Upper bound $\mathbf{b}^{(k-n,k)} \le \frac{\rho_n}{6(1 + \rho_n)} \tau_n g'(t_n)$ for
$1 \le n \le k - 1$ and $0 < \alpha < 1$. -/
theorem alikhanovB_le_deriv {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    alikhanovB G α k n hk1 hkK hn1 hnk ≤
      (G.stepRatio n hn1 (hnk.trans hkK) / (6 * (1 + G.stepRatio n hn1 (hnk.trans hkK)))) *
        G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK) *
        shiftedKernelDeriv G α k hk1 hkK
          (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)) := by
  have hnK : n ≤ K := (Nat.le_of_succ_le hnk).trans hkK
  let a := G.timeLevel (n - 1) ((Nat.sub_le n 1).trans hnK)
  let b := G.timeLevel n hnK
  have hbt := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk
  have hφ_int : IntervalIntegrable
      (fun s ↦ (b - s) * (s - a) * shiftedKernelDeriv G α k hk1 hkK b) volume a b :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have h_le := alikhanovB_le_of_mul_deriv_le G hα1 k n hk1 hkK hn1 hnk hφ_int
    (by rintro s ⟨hsa, hsb⟩
        exact mul_le_mul_of_nonneg_left
          ((shiftedKernelDeriv_strictMonoOn_Iio G hα0 hα1 k hk1 hkK).monotoneOn
            (hsb.trans_lt hbt) hbt hsb)
          (mul_nonneg (sub_nonneg.mpr hsb) (sub_nonneg.mpr hsa)))
  rw [intervalIntegral.integral_mul_const, integral_sub_mul_sub_eq] at h_le
  have hτn_pos := G.localStep_pos n hn1 hnK
  have hτn1_pos := G.localStep_pos (n + 1) (Nat.le_add_left 1 n) (hnk.trans hkK)
  have hcoeff : (1 / (G.localStep n hn1 hnK *
      (G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) (hnk.trans hkK)))) *
      ((b - a) ^ 3 / 6) =
      (G.stepRatio n hn1 (hnk.trans hkK) / (6 * (1 + G.stepRatio n hn1 (hnk.trans hkK)))) *
        G.localStep n hn1 hnK := by
    have hba : b - a = G.localStep n hn1 hnK := (G.localStep_def n hn1 hnK).symm
    rw [hba, G.stepRatio_def]
    field_simp [hτn_pos.ne', hτn1_pos.ne', (add_pos hτn_pos hτn1_pos).ne']
    ring
  rwa [← mul_assoc, hcoeff] at h_le

/-- Under **M1** ($\rho_n \le 3/2$), $\mathbf{b}^{(k-n,k)} \le \frac{1}{4(1 + \rho_n)} \tau_n
g'(t_n)$ for $1 \le n \le k - 1$ and $0 < \alpha < 1$. -/
theorem alikhanovB_le_deriv_of_M1 {T : ℝ} {K : ℕ} {G : NonuniformTimeGrid T K}
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    alikhanovB G α k n hk1 hkK hn1 hnk ≤
      (1 / (4 * (1 + G.stepRatio n hn1 (hnk.trans hkK)))) *
        G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK) *
        shiftedKernelDeriv G α k hk1 hkK
          (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)) := by
  have h1 := alikhanovB_le_deriv G hα0 hα1 k n hk1 hkK hn1 hnk
  have hρ_le := hM1 n hn1 (hnk.trans hkK)
  have hρ_pos := G.stepRatio_pos n hn1 (hnk.trans hkK)
  have hfrac : G.stepRatio n hn1 (hnk.trans hkK) /
      (6 * (1 + G.stepRatio n hn1 (hnk.trans hkK))) ≤
      1 / (4 * (1 + G.stepRatio n hn1 (hnk.trans hkK))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hb_lt := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfrac (G.localStep_pos _ _ _).le)
    (shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK hb_lt).le)

private lemma alikhanovB_le_diff_shiftedKernel {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    alikhanovB G α k n hk1 hkK hn1 hnk ≤
      (G.stepRatio n hn1 (hnk.trans hkK) / (4 * (1 + G.stepRatio n hn1 (hnk.trans hkK)))) *
        (shiftedKernel G α k hk1 hkK (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)) -
          shiftedKernel G α k hk1 hkK
            (G.timeLevel (n - 1)
              ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)))) := by
  have hnK : n ≤ K := (Nat.le_of_succ_le hnk).trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  let a := G.timeLevel (n - 1) hnm1K
  let b := G.timeLevel n hnK
  have hab : a ≤ b := G.timeLevel_mono hnm1K hnK (Nat.sub_le n 1)
  have hbt := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk
  have hv'_cont := continuousOn_shiftedKernelDeriv G α k hk1 hkK (a := a) hbt
  have hτn_eq : G.localStep n hn1 hnK = b - a := G.localStep_def n hn1 hnK
  have h_le := alikhanovB_le_of_mul_deriv_le G hα1 k n hk1 hkK hn1 hnk
    ((hv'_cont.intervalIntegrable_of_Icc hab).const_mul (G.localStep n hn1 hnK ^ 2 / 4))
    (by rintro s ⟨_, hsb⟩
        have hg' := (shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK (hsb.trans_lt hbt)).le
        have hquad : (b - s) * (s - a) ≤ G.localStep n hn1 hnK ^ 2 / 4 := by
          nlinarith [sq_nonneg (2 * s - a - b), hτn_eq]
        exact mul_le_mul_of_nonneg_right hquad hg')
  have hftc : ∫ s in a..b, shiftedKernelDeriv G α k hk1 hkK s =
      shiftedKernel G α k hk1 hkK b - shiftedKernel G α k hk1 hkK a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hasDerivAt_shiftedKernel G α k hk1 hkK
        (by rw [uIcc_of_le hab] at hs; exact hs.2.trans_lt hbt))
      (hv'_cont.intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_const_mul, hftc] at h_le
  have hτn_pos := G.localStep_pos n hn1 hnK
  have hτn1_pos := G.localStep_pos (n + 1) (Nat.le_add_left 1 n) (hnk.trans hkK)
  have hcoeff : (1 / (G.localStep n hn1 hnK *
      (G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) (hnk.trans hkK)))) *
      (G.localStep n hn1 hnK ^ 2 / 4) =
      G.stepRatio n hn1 (hnk.trans hkK) / (4 * (1 + G.stepRatio n hn1 (hnk.trans hkK))) := by
    rw [G.stepRatio_def]
    field_simp [hτn_pos.ne', hτn1_pos.ne', (add_pos hτn_pos hτn1_pos).ne']
    ring
  rwa [← mul_assoc, hcoeff] at h_le

/-- Upper bound $\mathbf{b}^{(k-n,k)} \le \frac{\rho_n}{4(1 + \rho_n)} g(t_n)$ for
$1 \le n \le k - 1$ and $0 < \alpha < 1$. -/
theorem alikhanovB_le_shiftedKernel {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    alikhanovB G α k n hk1 hkK hn1 hnk ≤
      (G.stepRatio n hn1 (hnk.trans hkK) / (4 * (1 + G.stepRatio n hn1 (hnk.trans hkK)))) *
        shiftedKernel G α k hk1 hkK
          (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)) := by
  have h := alikhanovB_le_diff_shiftedKernel G hα0 hα1 k n hk1 hkK hn1 hnk
  have hga := shiftedKernel_nonneg G hα1 k hk1 hkK
    (timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK (n := n - 1) (by omega)).le
  have hρ := G.stepRatio_pos n hn1 (hnk.trans hkK)
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- Boundary bound for $n = k - 1$:
$\mathbf{b}^{(1,k)} \le \frac{\rho_{k-1}}{4(1 + \rho_{k-1})} \frac{1 - 2\theta}{1 - \theta}
\mathbf{a}^{(0,k)}$ for $2 \le k \le K$ and $0 < \alpha < 1$. -/
theorem alikhanovB_last_le_alikhanovA_zero {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk2 : 2 ≤ k) (hkK : k ≤ K) :
    alikhanovB G α k (k - 1) (by omega) hkK (by omega) (by omega) ≤
      (G.stepRatio (k - 1) (by omega) (by omega) /
        (4 * (1 + G.stepRatio (k - 1) (by omega) (by omega)))) *
        ((1 - 2 * offsetParam α) / (1 - offsetParam α)) *
        alikhanovA G α k k (by omega) hkK (by omega) le_rfl := by
  have h := alikhanovB_le_shiftedKernel G hα0 hα1 k (k - 1) (by omega) hkK (by omega) (by omega)
  rw [shiftedKernel_at_pred_eq G hα0 hα1 k (by omega) hkK] at h
  simpa only [mul_assoc] using h

/-- Boundary bound $\mathbf{b}^{(1,k)} \le \frac{\rho_{k-1}}{4(1 + \rho_{k-1})} \mathbf{a}^{(0,k)}$
for $2 \le k \le K$ and $0 < \alpha < 1$. -/
theorem alikhanovB_last_le {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk2 : 2 ≤ k) (hkK : k ≤ K) :
    alikhanovB G α k (k - 1) (by omega) hkK (by omega) (by omega) ≤
      (G.stepRatio (k - 1) (by omega) (by omega) /
        (4 * (1 + G.stepRatio (k - 1) (by omega) (by omega)))) *
        alikhanovA G α k k (by omega) hkK (by omega) le_rfl := by
  have h := alikhanovB_last_le_alikhanovA_zero G hα0 hα1 k hk2 hkK
  have hθ_pos := offsetParam_pos hα0
  have h1θ_pos := one_sub_offsetParam_pos hα1
  have hfrac_le : (1 - 2 * offsetParam α) / (1 - offsetParam α) ≤ 1 := by
    rw [div_le_one h1θ_pos]
    linarith
  have hρ_pos := G.stepRatio_pos (k - 1) (by omega) (by omega)
  have hA_pos := alikhanovA_pos G hα1 k k (by omega) hkK (by omega) le_rfl
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hfrac_le (by positivity)) hA_pos.le |>.trans_eq (by rw [mul_one]))

private lemma alikhanovB_last_step_bound {T : ℝ} {K : ℕ} {G : NonuniformTimeGrid T K}
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk2 : 2 ≤ k) (hkK : k ≤ K) :
    alikhanovB G α k (k - 1) (by omega) hkK (by omega) (by omega) ≤
      (9 / 20 : ℝ) * alikhanovA G α k (k - 1) (by omega) hkK (by omega) (Nat.sub_le k 1) := by
  have hkm1_1 : 1 ≤ k - 1 := by omega
  have hkm1K : k - 1 ≤ K := (Nat.sub_le k 1).trans hkK
  have hkm2K : k - 2 ≤ K := (Nat.sub_le k 2).trans hkK
  let a := G.timeLevel (k - 2) hkm2K
  let b := G.timeLevel (k - 1) hkm1K
  let tStar := G.shiftedTimeLevel (offsetParam α) k (by omega) hkK
  have hab : a ≤ b := G.timeLevel_mono hkm2K hkm1K (by omega)
  have hbt := timeLevel_lt_shiftedTimeLevel G hα1 (by omega) hkK (by omega : k - 1 < k)
  have hint_g := intervalIntegrable_shiftedKernel G hα1 k (by omega) hkK hab hbt.le
  have hτ1_pos := G.localStep_pos (k - 1) hkm1_1 hkm1K
  have hτk_pos := G.localStep_pos k (by omega) hkK
  have h_le := alikhanovB_le_of_mul_deriv_le G hα1 k (k - 1) (by omega) hkK hkm1_1 (by omega)
    (hint_g.const_mul ((3 / 4 : ℝ) * G.localStep (k - 1) hkm1_1 hkm1K))
    (by rintro s ⟨hsa, hsb⟩
        have hcong : G.timeLevel (k - 1 - 1)
            ((Nat.sub_le (k - 1) 1).trans
              ((Nat.le_of_succ_le (by omega : k - 1 + 1 ≤ k)).trans hkK)) = a :=
          G.timeLevel_congr (by omega) _ _
        have hsa' : a ≤ s := hcong ▸ hsa
        have hts : 0 < tStar - s := sub_pos.mpr (hsb.trans_lt hbt)
        have hg := shiftedKernel_nonneg G hα1 k (by omega) hkK (hsb.trans hbt.le)
        rw [shiftedKernelDeriv_eq_mul_shiftedKernel G α k (by omega) hkK (hsb.trans_lt hbt)]
        have hτ1_eq : G.localStep (k - 1) hkm1_1 hkm1K = b - a := by
          rw [G.localStep_def]
          exact congrArg (b - ·) (G.timeLevel_congr (by omega) _ _)
        have hts_eq : tStar - b = (1 - α / 2) * G.localStep k (by omega) hkK := by
          rw [G.shiftedTimeLevel_sub_eq, offsetParam_def]
        have hρ := hM1 (k - 1) hkm1_1 (by omega)
        have hτk_eq : G.localStep (k - 1 + 1) (Nat.le_add_left 1 (k - 1)) (by omega) =
            G.localStep k (by omega) hkK := by
          simp only [NonuniformTimeGrid.localStep_def]
          exact congrArg₂ (· - ·) (G.timeLevel_congr (by omega) _ _)
            (G.timeLevel_congr (by omega) _ _)
        rw [G.stepRatio_def, hτk_eq, div_le_iff₀ hτk_pos] at hρ
        have h4bs : 4 * (b - s) ≤ 3 * (tStar - s) := by
          have h1 : (1 / 2 : ℝ) * G.localStep k (by omega) hkK ≤ tStar - b := by
            rw [hts_eq]
            exact mul_le_mul_of_nonneg_right (by linarith) hτk_pos.le
          have h2 : tStar - s = (tStar - b) + (b - s) := by ring
          nlinarith
        have hfrac : (b - s) * (s - a) * (α / (tStar - s)) ≤
            (3 / 4 : ℝ) * G.localStep (k - 1) hkm1_1 hkm1K := by
          have h1 : (b - s) / (tStar - s) ≤ 3 / 4 := (div_le_iff₀ hts).mpr (by linarith)
          have hba : 0 ≤ b - s := sub_nonneg.mpr hsb
          have hsa0 : 0 ≤ s - a := sub_nonneg.mpr hsa'
          calc (b - s) * (s - a) * (α / (tStar - s))
              = α * ((b - s) / (tStar - s)) * (s - a) := by ring
            _ ≤ 1 * (3 / 4) * G.localStep (k - 1) hkm1_1 hkm1K :=
                mul_le_mul (mul_le_mul hα1.le h1 (by positivity) zero_le_one)
                  (by linarith) hsa0 (by norm_num)
            _ = _ := by ring
        rw [hcong]
        calc (b - s) * (s - a) * ((α / (tStar - s)) * shiftedKernel G α k (by omega) hkK s)
            = ((b - s) * (s - a) * (α / (tStar - s))) *
                shiftedKernel G α k (by omega) hkK s := by ring
          _ ≤ (3 / 4 : ℝ) * G.localStep (k - 1) hkm1_1 hkm1K *
                shiftedKernel G α k (by omega) hkK s :=
              mul_le_mul_of_nonneg_right hfrac hg)
  rw [intervalIntegral.integral_const_mul] at h_le
  have hA_eq := alikhanovA_eq_integral_of_lt G hα1 k (k - 1) (by omega) hkK hkm1_1 (by omega)
  have hρ := hM1 (k - 1) hkm1_1 (by omega)
  have hτk_eq : G.localStep (k - 1 + 1) (Nat.le_add_left 1 (k - 1)) (by omega) =
      G.localStep k (by omega) hkK := by
    simp only [NonuniformTimeGrid.localStep_def]
    exact congrArg₂ (· - ·) (G.timeLevel_congr (by omega) _ _)
      (G.timeLevel_congr (by omega) _ _)
  rw [G.stepRatio_def, hτk_eq, div_le_iff₀ hτk_pos] at hρ
  rw [hτk_eq] at h_le
  have hcoeff : (1 / (G.localStep (k - 1) hkm1_1 hkm1K *
      (G.localStep (k - 1) hkm1_1 hkm1K + G.localStep k (by omega) hkK))) *
      ((3 / 4 : ℝ) * G.localStep (k - 1) hkm1_1 hkm1K) ≤
      (9 / 20 : ℝ) * (1 / G.localStep (k - 1) hkm1_1 hkm1K) := by
    have hsum_pos : 0 < G.localStep (k - 1) hkm1_1 hkm1K + G.localStep k (by omega) hkK :=
      add_pos hτ1_pos hτk_pos
    rw [show (1 / (G.localStep (k - 1) hkm1_1 hkm1K *
        (G.localStep (k - 1) hkm1_1 hkm1K + G.localStep k (by omega) hkK))) *
        ((3 / 4 : ℝ) * G.localStep (k - 1) hkm1_1 hkm1K) =
        (3 * G.localStep (k - 1) hkm1_1 hkm1K) /
        (4 * G.localStep (k - 1) hkm1_1 hkm1K *
          (G.localStep (k - 1) hkm1_1 hkm1K + G.localStep k (by omega) hkK)) by
        field_simp [hτ1_pos.ne', hsum_pos.ne'],
      show (9 / 20 : ℝ) * (1 / G.localStep (k - 1) hkm1_1 hkm1K) =
        9 / (20 * G.localStep (k - 1) hkm1_1 hkm1K) by field_simp [hτ1_pos.ne'],
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hint_nonneg : 0 ≤ ∫ s in a..b, shiftedKernel G α k (by omega) hkK s :=
    intervalIntegral.integral_nonneg hab fun s hs ↦
      shiftedKernel_nonneg G hα1 k (by omega) hkK (hs.2.trans hbt.le)
  have hcong_int : (∫ s in G.timeLevel (k - 1 - 1) (by omega)..G.timeLevel (k - 1) hkm1K,
      shiftedKernel G α k (by omega) hkK s) =
      ∫ s in a..b, shiftedKernel G α k (by omega) hkK s := by
    congr 1
  rw [hcong_int] at h_le hA_eq
  calc alikhanovB G α k (k - 1) (by omega) hkK hkm1_1 (by omega)
      ≤ ((1 / (G.localStep (k - 1) hkm1_1 hkm1K *
          (G.localStep (k - 1) hkm1_1 hkm1K + G.localStep k (by omega) hkK))) *
          ((3 / 4 : ℝ) * G.localStep (k - 1) hkm1_1 hkm1K)) *
          ∫ s in a..b, shiftedKernel G α k (by omega) hkK s := by
        simpa only [mul_assoc] using h_le
    _ ≤ (9 / 20 : ℝ) * (1 / G.localStep (k - 1) hkm1_1 hkm1K) *
          ∫ s in a..b, shiftedKernel G α k (by omega) hkK s :=
        mul_le_mul_of_nonneg_right hcoeff hint_nonneg
    _ = (9 / 20 : ℝ) * alikhanovA G α k (k - 1) (by omega) hkK hkm1_1 (Nat.sub_le k 1) := by
        rw [mul_assoc, ← hA_eq]

/-- Mid-step bound under **M1**: for $1 \le n \le k - 2$ and $0 < \alpha < 1$,
$\mathbf{b}^{(k-n,k)} \le \frac{9}{40} \alpha \mathbf{a}^{(k-n,k)}$. -/
theorem alikhanovB_mid_step_bound {T : ℝ} {K : ℕ} {G : NonuniformTimeGrid T K}
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k n : ℕ) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 2 ≤ k) :
    alikhanovB G α k n (by omega) hkK hn1 (by omega) ≤
      (9 / 40 : ℝ) * α * alikhanovA G α k n (by omega) hkK hn1 (by omega) := by
  have hnK : n ≤ K := (by omega : n ≤ k).trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  have hn1K : n + 1 ≤ K := (by omega : n + 1 ≤ k).trans hkK
  let a := G.timeLevel (n - 1) hnm1K
  let b := G.timeLevel n hnK
  let tStar := G.shiftedTimeLevel (offsetParam α) k (by omega) hkK
  have hab : a ≤ b := G.timeLevel_mono hnm1K hnK (Nat.sub_le n 1)
  have hbt := timeLevel_lt_shiftedTimeLevel G hα1 (by omega) hkK (by omega : n < k)
  have hn1t := timeLevel_lt_shiftedTimeLevel G hα1 (by omega) hkK (by omega : n + 1 < k)
  have hint_g := intervalIntegrable_shiftedKernel G hα1 k (by omega) hkK hab hbt.le
  have hτn_pos := G.localStep_pos n hn1 hnK
  have hτn1_pos := G.localStep_pos (n + 1) (Nat.le_add_left 1 n) hn1K
  have h_le := alikhanovB_le_of_mul_deriv_le G hα1 k n (by omega) hkK hn1 (by omega)
    (hint_g.const_mul (α * G.localStep n hn1 hnK ^ 2 /
      (4 * G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K)))
    (by rintro s ⟨hsa, hsb⟩
        have hts : 0 < tStar - s := sub_pos.mpr (hsb.trans_lt hbt)
        have hg := shiftedKernel_nonneg G hα1 k (by omega) hkK (hsb.trans hbt.le)
        rw [shiftedKernelDeriv_eq_mul_shiftedKernel G α k (by omega) hkK (hsb.trans_lt hbt)]
        have hτn_eq : G.localStep n hn1 hnK = b - a := G.localStep_def n hn1 hnK
        have hquad : (b - s) * (s - a) ≤ G.localStep n hn1 hnK ^ 2 / 4 := by
          nlinarith [sq_nonneg (2 * s - a - b), hτn_eq]
        have hτn1_eq : G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K =
            G.timeLevel (n + 1) hn1K - b := G.localStep_def (n + 1) (Nat.le_add_left 1 n) hn1K
        have hts_ge : G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K ≤ tStar - s := by
          linarith [hτn1_eq, hn1t.le, hsb]
        have hfrac : (b - s) * (s - a) * (α / (tStar - s)) ≤
            α * G.localStep n hn1 hnK ^ 2 /
              (4 * G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K) := by
          calc (b - s) * (s - a) * (α / (tStar - s))
              ≤ (G.localStep n hn1 hnK ^ 2 / 4) *
                  (α / G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K) :=
                mul_le_mul hquad (div_le_div_of_nonneg_left hα0.le hτn1_pos hts_ge)
                  (by positivity) (by positivity)
            _ = _ := by ring
        calc (b - s) * (s - a) * ((α / (tStar - s)) * shiftedKernel G α k (by omega) hkK s)
            = ((b - s) * (s - a) * (α / (tStar - s))) *
                shiftedKernel G α k (by omega) hkK s := by ring
          _ ≤ (α * G.localStep n hn1 hnK ^ 2 /
                (4 * G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K)) *
                shiftedKernel G α k (by omega) hkK s :=
              mul_le_mul_of_nonneg_right hfrac hg)
  rw [intervalIntegral.integral_const_mul] at h_le
  have hA_eq := alikhanovA_eq_integral_of_lt G hα1 k n (by omega) hkK hn1 (by omega)
  have hρ := hM1 n hn1 hn1K
  rw [G.stepRatio_def, div_le_iff₀ hτn1_pos] at hρ
  have hcoeff : (1 / (G.localStep n hn1 hnK *
      (G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K))) *
      (α * G.localStep n hn1 hnK ^ 2 / (4 * G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K)) ≤
      (9 / 40 : ℝ) * α * (1 / G.localStep n hn1 hnK) := by
    have hsum_pos : 0 < G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K :=
      add_pos hτn_pos hτn1_pos
    have h1 : (1 / (G.localStep n hn1 hnK *
        (G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K))) *
        (G.localStep n hn1 hnK ^ 2 / (4 * G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K)) ≤
        (9 / 40 : ℝ) * (1 / G.localStep n hn1 hnK) := by
      rw [show (1 / (G.localStep n hn1 hnK *
          (G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K))) *
          (G.localStep n hn1 hnK ^ 2 / (4 * G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K)) =
          G.localStep n hn1 hnK ^ 2 /
          (4 * G.localStep n hn1 hnK *
            (G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K) *
            G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K) by
          field_simp [hτn_pos.ne', hτn1_pos.ne', hsum_pos.ne'],
        show (9 / 40 : ℝ) * (1 / G.localStep n hn1 hnK) =
          9 / (40 * G.localStep n hn1 hnK) by field_simp [hτn_pos.ne'],
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hquad : 0 ≤ (3 * G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K -
          2 * G.localStep n hn1 hnK) *
          (5 * G.localStep n hn1 hnK + 3 * G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg hτn_pos.le hquad]
    calc _ = α * ((1 / (G.localStep n hn1 hnK *
              (G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K))) *
              (G.localStep n hn1 hnK ^ 2 /
                (4 * G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K))) := by ring
      _ ≤ α * ((9 / 40 : ℝ) * (1 / G.localStep n hn1 hnK)) :=
          mul_le_mul_of_nonneg_left h1 hα0.le
      _ = _ := by ring
  have hint_nonneg : 0 ≤ ∫ s in a..b, shiftedKernel G α k (by omega) hkK s :=
    intervalIntegral.integral_nonneg hab fun s hs ↦
      shiftedKernel_nonneg G hα1 k (by omega) hkK (hs.2.trans hbt.le)
  calc alikhanovB G α k n (by omega) hkK hn1 (by omega)
      ≤ ((1 / (G.localStep n hn1 hnK *
          (G.localStep n hn1 hnK + G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K))) *
          (α * G.localStep n hn1 hnK ^ 2 /
            (4 * G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K))) *
          ∫ s in a..b, shiftedKernel G α k (by omega) hkK s := by
        simpa only [mul_assoc] using h_le
    _ ≤ (9 / 40 : ℝ) * α * (1 / G.localStep n hn1 hnK) *
          ∫ s in a..b, shiftedKernel G α k (by omega) hkK s :=
        mul_le_mul_of_nonneg_right hcoeff hint_nonneg
    _ = (9 / 40 : ℝ) * α * alikhanovA G α k n (by omega) hkK hn1 (by omega) := by
        rw [mul_assoc, ← hA_eq]

/-- Coercivity lower bound under **M1**: for $1 \le n \le k - 1$ and $0 < \alpha < 1$,
$\frac{11}{20} \mathbf{a}^{(k-n,k)} \le \mathbf{a}^{(k-n,k)} - \mathbf{b}^{(k-n,k)}$. -/
theorem alikhanovA_sub_alikhanovB_ge {T : ℝ} {K : ℕ} {G : NonuniformTimeGrid T K}
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    (11 / 20 : ℝ) * alikhanovA G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) ≤
      alikhanovA G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) -
        alikhanovB G α k n hk1 hkK hn1 hnk := by
  have hA_pos := alikhanovA_pos G hα1 k n hk1 hkK hn1 (Nat.le_of_succ_le hnk)
  have hB_le : alikhanovB G α k n hk1 hkK hn1 hnk ≤
      (9 / 20 : ℝ) * alikhanovA G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) := by
    rcases eq_or_lt_of_le hnk with h_eq | h_lt
    · obtain rfl : n = k - 1 := by omega
      exact alikhanovB_last_step_bound hM1 hα0 hα1 k (by omega) hkK
    · have h1 := alikhanovB_mid_step_bound hM1 hα0 hα1 k n hkK hn1 h_lt
      nlinarith
  linarith

end CoefficientBounds

end

end Papers.arxiv_2605_01305
