module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Kounchev, H. Render, "On the
   log-concavity of the composite Bessel function $x^αJ_{ν}\left( βx^γ\right) $",
   arXiv:2609.11158, https://arxiv.org/abs/2609.11158v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11158.CylinderFunctions
public import Papers.arxiv_2609_11158.WeightedBessel

import Mathlib.Analysis.Convex.Deriv

/-!
# Global Positivity and Log-Concavity of Composite Bessel Functions

This module establishes under standard Lean axioms the main global positivity, weighted
monotonicity, and strict logarithmic concavity theorems for the composite cylinder function
$$F_{\alpha, \beta, \gamma, \nu}(x) = x^\alpha C_\nu(\beta x^\gamma)$$
and the composite Bessel function
$$J_{\alpha, \beta, \gamma, \nu}(x) = x^\alpha J_\nu(\beta x^\gamma)$$
on $(0, \infty)$ from `arXiv:2609.11158v1`.

By differentiating $x^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})(x)$ directly via the
first-order differential equation for $v(F_{\alpha, \beta, \gamma, \nu})$ rather than dividing by
$1 - 2\alpha$, all Section 5 results (`eqFalpha`, `ThmIncrease`, the partial converse for
monotonicity on $(0, \infty)$, `ThmMainIC`, and `ThmMainID`) are proved for every real parameter
$\alpha \in \mathbb{R}$, strictly generalizing the $\alpha \ne 1 / 2$ hypothesis in
`arXiv:2609.11158v1`.

## Main declarations

* `CompositeBessel.compositeCylinder_besselJ`,
  `CompositeBessel.laguerreDet_compositeBesselJ_pos_of_half_le`: identification of
  `compositeCylinder (Real.besselJ ν)` with `compositeBesselJ` and positivity
  $v(J_{\alpha, \beta, \gamma, \nu})(x) > 0$ on $(0, \infty)$ for $\nu \ge -\frac{1}{2\gamma}$ and
  $\alpha \ge \frac{1}{2}$.
* `CompositeBessel.hasDerivAt_rpow_mul_laguerreDet_compositeCylinder`,
  `CompositeBessel.deriv_rpow_mul_laguerreDet_compositeCylinder`,
  `CompositeBessel.rpow_mul_deriv_rpow_mul_laguerreDet_compositeCylinder`: the weighted derivative
  identity
  $$x^{2\alpha + 1} \frac{d}{dx}\bigl(x^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})(x)\bigr)
    = x^2 (F_{\alpha, \beta, \gamma, \nu}'(x))^2
      + \bigl(\gamma^2 \nu^2 - \alpha^2 + x^{2\gamma} \beta^2 \gamma^2 (2\gamma - 1)\bigr)
        F_{\alpha, \beta, \gamma, \nu}(x)^2$$
  for all $\alpha, \gamma, \nu \in \mathbb{R}$, $\beta > 0$, and $x > 0$.
* `CompositeBessel.compositeIncreaseBound`,
  `CompositeBessel.monotoneOn_rpow_mul_laguerreDet_compositeCylinder_of_half_le`,
  `CompositeBessel.monotoneOn_rpow_mul_laguerreDet_compositeCylinder_Ioc`,
  `CompositeBessel.monotoneOn_rpow_mul_laguerreDet_compositeCylinder_Ioo`: monotonicity of
  $x \mapsto x^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})(x)$ on $(0, \infty)$ when
  $\gamma \ge \frac{1}{2}$ and on $(0, x_2]$ and $(0, x_2)$ when $0 < \gamma < \frac{1}{2}$ under
  $\alpha^2 \le \gamma^2 \nu^2$.
* `CompositeBessel.half_le_of_monotoneOn_rpow_mul_laguerreDet_compositeCylinder`: partial converse
  showing that if $x \mapsto x^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})(x)$ is monotone
  increasing on $(0, \infty)$ for a nontrivial cylinder function $C$ of order $\nu$ with
  $\beta, \gamma > 0$, then $\gamma \ge \frac{1}{2}$.
* `CompositeBessel.laguerreDet_compositeBesselJ_pos_and_monotoneOn`,
  `CompositeBessel.laguerreDet_compositeBesselJ_pos_of_abs_le`,
  `CompositeBessel.monotoneOn_rpow_mul_laguerreDet_compositeBesselJ`: for $\beta > 0$,
  $\gamma \ge \frac{1}{2}$, and $|\alpha| \le \nu \gamma$, global positivity of
  $v(J_{\alpha, \beta, \gamma, \nu})$ and monotonicity of
  $x \mapsto x^{2 - 2\alpha} v(J_{\alpha, \beta, \gamma, \nu})(x)$ on $(0, \infty)$.
* `CompositeBessel.laguerreDet_weightedBesselJ_comp_pos`,
  `CompositeBessel.laguerreDet_besselJ_pos`: positivity of $v(\mathcal{J}_\nu(\beta x^\gamma))$ on
  $(0, \infty)$ for $\beta > 0$, $\gamma \ge \frac{1}{2}$, and $\nu \ge 0$, and positivity of
  $v(J_\nu)$ on $(0, \infty)$ for $\nu \ge 0$.
* `CompositeBessel.laguerreDet_compositeBesselJ_pos_of_lt_half`: global positivity of
  $v(J_{\alpha, \beta, \gamma, \nu})$ on $(0, \infty)$ in the regime $0 < \gamma < \frac{1}{2}$
  when $|\alpha| \le \nu \gamma$ and
  $\frac{1 - 2\gamma + 4\alpha(\alpha + 2\gamma - 1)}{8\gamma} \le \nu^2 \gamma^2$.
* `CompositeBessel.strictConcaveOn_log_abs_compositeBesselJ`,
  `CompositeBessel.laguerreDet_compositeBesselJ_zero_sqrt_pos`,
  `CompositeBessel.exists_laguerreDet_compositeBesselJ_zero_cbrt_neg_and_pos`,
  `CompositeBessel.laguerreDet_compositeBesselJ_half_sqrt_pos_and_antitoneOn`,
  `CompositeBessel.laguerreDet_compositeBesselJ_quarter_two_pos`: strict logarithmic concavity of
  $|J_{\alpha, \beta, \gamma, \nu}|$ on zero-free subintervals of $(0, \infty)$ and concrete
  benchmarks on $J_0(\sqrt{x})$, $J_0(x^{1/3})$, $\sqrt{x} J_0(\sqrt{x})$, and
  $x^{1/4} J_2(x^{1/4})$.

## Source correspondence

Corresponds to `ArticleKounchevRender2026Version___6__ARXIV.tex`
(`arXiv:2609.11158v1`, O. Kounchev and H. Render, *On the log-concavity of the composite Bessel
function $x^\alpha J_\nu(\beta x^\gamma)$*):

* Abstract and Section 1 (`eqvJnu`, Figures 1 and 2, lines 60--69, 143--149, and 222--284):
  `CompositeBessel.strictConcaveOn_log_abs_compositeBesselJ`,
  `CompositeBessel.laguerreDet_besselJ_pos`,
  `CompositeBessel.laguerreDet_compositeBesselJ_zero_sqrt_pos`,
  `CompositeBessel.exists_laguerreDet_compositeBesselJ_zero_cbrt_neg_and_pos`.
* Section 1 (`ThmMainIB`, lines 206--211) and Section 4 (Figure 3 and proof of `ThmMainIB`,
  lines 664--699 and 801--815):
  `CompositeBessel.compositeCylinder_besselJ`,
  `CompositeBessel.laguerreDet_compositeBesselJ_pos_of_half_le`,
  `CompositeBessel.laguerreDet_compositeBesselJ_half_sqrt_pos_and_antitoneOn`.
* Section 5 (`eqFalpha`, lines 1035--1076):
  `CompositeBessel.hasDerivAt_rpow_mul_laguerreDet_compositeCylinder`,
  `CompositeBessel.deriv_rpow_mul_laguerreDet_compositeCylinder`,
  `CompositeBessel.rpow_mul_deriv_rpow_mul_laguerreDet_compositeCylinder`.
* Section 5 (`ThmIncrease`, lines 1078--1102):
  `CompositeBessel.compositeIncreaseBound`,
  `CompositeBessel.monotoneOn_rpow_mul_laguerreDet_compositeCylinder_of_half_le`,
  `CompositeBessel.monotoneOn_rpow_mul_laguerreDet_compositeCylinder_Ioc`,
  `CompositeBessel.monotoneOn_rpow_mul_laguerreDet_compositeCylinder_Ioo`.
* Section 5 (partial converse theorem, lines 1106--1134):
  `CompositeBessel.half_le_of_monotoneOn_rpow_mul_laguerreDet_compositeCylinder`.
* Section 1 and Section 5 (`ThmMainIC`, lines 289--296 and 1139--1189):
  `CompositeBessel.laguerreDet_compositeBesselJ_pos_and_monotoneOn`,
  `CompositeBessel.laguerreDet_compositeBesselJ_pos_of_abs_le`,
  `CompositeBessel.monotoneOn_rpow_mul_laguerreDet_compositeBesselJ`.
* Section 5 (positivity for $\mathcal{J}_\nu(\beta x^\gamma)$, lines 1191--1205):
  `CompositeBessel.laguerreDet_weightedBesselJ_comp_pos`.
* Section 1 and Section 5 (`ThmMainID`, lines 300--310 and 1209--1260):
  `CompositeBessel.laguerreDet_compositeBesselJ_pos_of_lt_half`,
  `CompositeBessel.laguerreDet_compositeBesselJ_quarter_two_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace CompositeBessel

/-! ### 1. Bridge to `compositeBesselJ` and positivity for $\alpha \ge 1 / 2$ -/

@[simp, grind =]
theorem compositeCylinder_besselJ (α β γ ν : ℝ) :
    compositeCylinder (Real.besselJ ν) α β γ = compositeBesselJ α β γ ν := by
  ext x
  rw [compositeCylinder_def, compositeBesselJ_def]

/-- If $\beta > 0$, $\gamma > 0$, $\nu \ge -\frac{1}{2\gamma}$, and $\alpha \ge \frac{1}{2}$, then
$v(J_{\alpha, \beta, \gamma, \nu})(x) > 0$ for all $x > 0$. -/
theorem laguerreDet_compositeBesselJ_pos_of_half_le {α β γ ν : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hν : -1 / (2 * γ) ≤ ν) (hα : 1 / 2 ≤ α) :
    ∀ x > 0, 0 < laguerreDet (compositeBesselJ α β γ ν) x := by
  rw [← compositeCylinder_besselJ]
  have hsq_eq : (1 / (2 * γ)) ^ 2 = 1 / (4 * γ ^ 2) := by ring
  rcases le_or_gt ν (1 / (2 * γ)) with hν_le | hν_gt
  · have h1 : 0 ≤ 1 / (2 * γ) + ν := by
      have hneg : -1 / (2 * γ) = -(1 / (2 * γ)) := by ring
      linarith
    have hprod : 0 ≤ (1 / (2 * γ) - ν) * (1 / (2 * γ) + ν) :=
      mul_nonneg (sub_nonneg.mpr hν_le) h1
    have hν_sq : ν ^ 2 ≤ 1 / (4 * γ ^ 2) := by nlinarith [hsq_eq]
    exact laguerreDet_compositeCylinder_pos_of_sq_le
      (isCylinderFunction_besselJ ν) (exists_pos_besselJ_ne_zero ν) hβ hγ hν_sq hα
  · have hpos_bound : 0 < 1 / (2 * γ) := by positivity
    have hν_sq : 1 / (4 * γ ^ 2) < ν ^ 2 := by nlinarith [hsq_eq]
    have hlim : Tendsto (laguerreDet (compositeCylinder (Real.besselJ ν) (1 / 2) β γ))
        (𝓝[>] 0) (𝓝 0) := by
      rw [compositeCylinder_besselJ]
      exact tendsto_laguerreDet_compositeBesselJ_half_nhdsGT_zero hβ hγ hν_gt
    exact laguerreDet_compositeCylinder_pos_of_tendsto_half
      (isCylinderFunction_besselJ ν) (exists_pos_besselJ_ne_zero ν) hβ hγ hν_sq hα hlim

/-! ### 2. Weighted derivative identity for $x^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})$ -/

private lemma hasDerivAt_compositeCylinderP (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (compositeCylinderP α) (-(1 - 2 * α) / x ^ 2) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ (1 - 2 * α) / t)
      ((0 * x - (1 - 2 * α) * 1) / x ^ 2) x :=
    (hasDerivAt_const x (1 - 2 * α)).div (hasDerivAt_id' x) hx.ne'
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (compositeCylinderP_def α t).symm)).congr_deriv ?_
  ring

private lemma hasDerivAt_compositeCylinderQ (α β γ ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (compositeCylinderQ α β γ ν)
      (2 * (γ ^ 2 * ν ^ 2 - α ^ 2 + β ^ 2 * γ ^ 2 * (γ - 1) * x ^ (2 * γ)) / x ^ 3) x := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * γ)) (2 * γ * x ^ (2 * γ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hnum : HasDerivAt
      (fun t : ℝ ↦ β ^ 2 * γ ^ 2 * t ^ (2 * γ) + α ^ 2 - ν ^ 2 * γ ^ 2)
      (β ^ 2 * γ ^ 2 * (2 * γ * x ^ (2 * γ - 1))) x := by
    simpa using ((hrpow.const_mul (β ^ 2 * γ ^ 2)).add_const (α ^ 2)).sub_const (ν ^ 2 * γ ^ 2)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hquot := (hnum.div hden (pow_ne_zero 2 hx.ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (compositeCylinderQ_def α β γ ν t).symm)
  refine hquot.congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne' (2 * γ)]
  field_simp [hx.ne']
  ring

/-- Pointwise derivative of $t \mapsto t^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})(t)$ at
$x > 0$ for any cylinder function $C$ of order $\nu$, any $\alpha, \gamma \in \mathbb{R}$, and
$\beta > 0$. -/
theorem hasDerivAt_rpow_mul_laguerreDet_compositeCylinder {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {α β γ x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (fun t ↦ t ^ (2 - 2 * α) * laguerreDet (compositeCylinder C α β γ) t)
      (x ^ (-1 - 2 * α) *
        (x ^ 2 * deriv (compositeCylinder C α β γ) x ^ 2 +
          (γ ^ 2 * ν ^ 2 - α ^ 2 + x ^ (2 * γ) * β ^ 2 * γ ^ 2 * (2 * γ - 1)) *
            (compositeCylinder C α β γ x) ^ 2)) x := by
  have hsol := isLinearSecondOrderSolOn_compositeCylinder (α := α) (γ := γ) hC hβ
  have hp_c1 := contDiffOn_compositeCylinderP α
  have hq_c1 := contDiffOn_compositeCylinderQ α β γ ν
  have hv := hasDerivAt_laguerreDet_of_isLinearSecondOrderSolOn isOpen_Ioi hp_c1 hq_c1 hsol hx
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 - 2 * α))
      ((2 - 2 * α) * x ^ (2 - 2 * α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  refine (hrpow.mul hv).congr_deriv ?_
  rw [(hasDerivAt_compositeCylinderP α hx).deriv,
    (hasDerivAt_compositeCylinderQ α β γ ν hx).deriv,
    laguerreDet_eq_of_isLinearSecondOrderSolOn hsol hx,
    compositeCylinderP_def, compositeCylinderQ_def]
  have hp1 : x ^ (2 - 2 * α - 1) = x ^ (-1 - 2 * α) * x ^ 2 := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]
    ring_nf
  have hp2 : x ^ (2 - 2 * α) = x ^ (-1 - 2 * α) * x ^ 3 := by
    rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx]
    ring_nf
  rw [hp1, hp2]
  field_simp [hx.ne']
  ring

/-- Explicit `deriv` formula for $t \mapsto t^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})(t)$
at $x > 0$ for all $\alpha, \gamma, \nu \in \mathbb{R}$ and $\beta > 0$. -/
theorem deriv_rpow_mul_laguerreDet_compositeCylinder {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {α β γ x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    deriv (fun t ↦ t ^ (2 - 2 * α) * laguerreDet (compositeCylinder C α β γ) t) x =
      x ^ (-1 - 2 * α) *
        (x ^ 2 * deriv (compositeCylinder C α β γ) x ^ 2 +
          (γ ^ 2 * ν ^ 2 - α ^ 2 + x ^ (2 * γ) * β ^ 2 * γ ^ 2 * (2 * γ - 1)) *
            (compositeCylinder C α β γ x) ^ 2) :=
  (hasDerivAt_rpow_mul_laguerreDet_compositeCylinder hC hβ hx).deriv

/-- Weighted derivative identity
$$x^{2\alpha + 1} \frac{d}{dx}\bigl(x^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})(x)\bigr)
  = x^2 (F_{\alpha, \beta, \gamma, \nu}'(x))^2
    + \bigl(\gamma^2 \nu^2 - \alpha^2 + x^{2\gamma} \beta^2 \gamma^2 (2\gamma - 1)\bigr)
      F_{\alpha, \beta, \gamma, \nu}(x)^2$$
valid for every cylinder function $C$ of order $\nu$, all $\alpha, \gamma \in \mathbb{R}$,
$\beta > 0$, and $x > 0$. -/
theorem rpow_mul_deriv_rpow_mul_laguerreDet_compositeCylinder {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {α β γ x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    x ^ (2 * α + 1) *
        deriv (fun t ↦ t ^ (2 - 2 * α) * laguerreDet (compositeCylinder C α β γ) t) x =
      x ^ 2 * deriv (compositeCylinder C α β γ) x ^ 2 +
        (γ ^ 2 * ν ^ 2 - α ^ 2 + x ^ (2 * γ) * β ^ 2 * γ ^ 2 * (2 * γ - 1)) *
          (compositeCylinder C α β γ x) ^ 2 := by
  rw [deriv_rpow_mul_laguerreDet_compositeCylinder hC hβ hx, ← mul_assoc,
    ← Real.rpow_add hx, show 2 * α + 1 + (-1 - 2 * α) = 0 by ring, Real.rpow_zero, one_mul]

/-! ### 3. Monotonicity of $x^{2 - 2\alpha} v(F)$ and partial converse -/

/-- Upper endpoint
$x_2 = \bigl(\frac{\gamma^2 \nu^2 - \alpha^2}{\beta^2 \gamma^2 (1 - 2\gamma)}\bigr)^{1/(2\gamma)}$
governing the interval of increase of $x^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})(x)$ when
$0 < \gamma < \frac{1}{2}$ and $\alpha^2 \le \gamma^2 \nu^2$. -/
noncomputable def compositeIncreaseBound (α β γ ν : ℝ) : ℝ :=
  ((γ ^ 2 * ν ^ 2 - α ^ 2) / (β ^ 2 * γ ^ 2 * (1 - 2 * γ))) ^ (1 / (2 * γ))

/-- Definitional unfolding of `compositeIncreaseBound`. -/
lemma compositeIncreaseBound_def (α β γ ν : ℝ) :
    compositeIncreaseBound α β γ ν =
      ((γ ^ 2 * ν ^ 2 - α ^ 2) / (β ^ 2 * γ ^ 2 * (1 - 2 * γ))) ^ (1 / (2 * γ)) :=
  rfl

/-- If $C$ is a cylinder function of order $\nu$, $\beta > 0$, $\gamma \ge \frac{1}{2}$, and
$\alpha^2 \le \gamma^2 \nu^2$, then $x \mapsto x^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})(x)$
is monotone increasing on $(0, \infty)$. -/
theorem monotoneOn_rpow_mul_laguerreDet_compositeCylinder_of_half_le {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {α β γ : ℝ} (hβ : 0 < β) (hγ : 1 / 2 ≤ γ)
    (hαν : α ^ 2 ≤ γ ^ 2 * ν ^ 2) :
    MonotoneOn (fun x ↦ x ^ (2 - 2 * α) * laguerreDet (compositeCylinder C α β γ) x) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx ↦
      (hasDerivAt_rpow_mul_laguerreDet_compositeCylinder hC hβ hx).continuousAt.continuousWithinAt)
    (fun x hx ↦
      (hasDerivAt_rpow_mul_laguerreDet_compositeCylinder hC hβ
        (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  have hx0 : 0 < x := interior_subset hx
  rw [deriv_rpow_mul_laguerreDet_compositeCylinder hC hβ hx0]
  have h1 : 0 ≤ γ ^ 2 * ν ^ 2 - α ^ 2 := sub_nonneg.mpr hαν
  have h2 : 0 ≤ 2 * γ - 1 := by linarith
  have h3 : 0 ≤ x ^ (2 * γ) * β ^ 2 * γ ^ 2 * (2 * γ - 1) := by positivity
  refine mul_nonneg (Real.rpow_nonneg hx0.le _) ?_
  exact add_nonneg (by positivity) (mul_nonneg (by linarith) (sq_nonneg _))

/-- If $C$ is a cylinder function of order $\nu$, $\beta > 0$, $0 < \gamma < \frac{1}{2}$, and
$\alpha^2 \le \gamma^2 \nu^2$, then $x \mapsto x^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})(x)$
is monotone increasing on $(0, x_2]$ where $x_2 = \mathrm{compositeIncreaseBound}(\alpha, \beta,
\gamma, \nu)$. -/
theorem monotoneOn_rpow_mul_laguerreDet_compositeCylinder_Ioc {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {α β γ : ℝ} (hβ : 0 < β) (hγ0 : 0 < γ) (hγ : γ < 1 / 2)
    (hαν : α ^ 2 ≤ γ ^ 2 * ν ^ 2) :
    MonotoneOn (fun x ↦ x ^ (2 - 2 * α) * laguerreDet (compositeCylinder C α β γ) x)
      (Ioc 0 (compositeIncreaseBound α β γ ν)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (compositeIncreaseBound α β γ ν))
    (fun x hx ↦ (hasDerivAt_rpow_mul_laguerreDet_compositeCylinder hC hβ
      (Ioc_subset_Ioi_self hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_rpow_mul_laguerreDet_compositeCylinder hC hβ
      (Ioc_subset_Ioi_self (interior_subset hx))).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [deriv_rpow_mul_laguerreDet_compositeCylinder hC hβ hx.1]
  have hden : 0 < β ^ 2 * γ ^ 2 * (1 - 2 * γ) :=
    mul_pos (by positivity) (by linarith)
  have hr : 0 ≤ (γ ^ 2 * ν ^ 2 - α ^ 2) / (β ^ 2 * γ ^ 2 * (1 - 2 * γ)) :=
    div_nonneg (sub_nonneg.mpr hαν) hden.le
  have hlt : x ^ (2 * γ) < compositeIncreaseBound α β γ ν ^ (2 * γ) :=
    Real.rpow_lt_rpow hx.1.le hx.2 (by positivity)
  rw [compositeIncreaseBound_def, ← Real.rpow_mul hr,
    one_div_mul_cancel (by positivity), Real.rpow_one] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt hden
  rw [mul_div_cancel₀ _ hden.ne'] at hmul
  have hcoef : 0 ≤ γ ^ 2 * ν ^ 2 - α ^ 2 + x ^ (2 * γ) * β ^ 2 * γ ^ 2 * (2 * γ - 1) := by
    linarith
  refine mul_nonneg (Real.rpow_nonneg hx.1.le _) ?_
  exact add_nonneg (by positivity) (mul_nonneg hcoef (sq_nonneg _))

/-- If $C$ is a cylinder function of order $\nu$, $\beta > 0$, $0 < \gamma < \frac{1}{2}$, and
$\alpha^2 \le \gamma^2 \nu^2$, then $x \mapsto x^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})(x)$
is monotone increasing on $(0, x_2)$ where $x_2 = \mathrm{compositeIncreaseBound}(\alpha, \beta,
\gamma, \nu)$. -/
theorem monotoneOn_rpow_mul_laguerreDet_compositeCylinder_Ioo {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {α β γ : ℝ} (hβ : 0 < β) (hγ0 : 0 < γ) (hγ : γ < 1 / 2)
    (hαν : α ^ 2 ≤ γ ^ 2 * ν ^ 2) :
    MonotoneOn (fun x ↦ x ^ (2 - 2 * α) * laguerreDet (compositeCylinder C α β γ) x)
      (Ioo 0 (compositeIncreaseBound α β γ ν)) :=
  (monotoneOn_rpow_mul_laguerreDet_compositeCylinder_Ioc hC hβ hγ0 hγ hαν).mono
    Ioo_subset_Ioc_self

/-- Partial converse for weighted monotonicity: if $C$ is a nontrivial cylinder function of order
$\nu$, $\beta > 0$, $\gamma > 0$, and
$x \mapsto x^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})(x)$ is monotone increasing on
$(0, \infty)$, then $\gamma \ge \frac{1}{2}$. -/
theorem half_le_of_monotoneOn_rpow_mul_laguerreDet_compositeCylinder
    {ν : ℝ} {C : ℝ → ℝ} (hC_sol : IsCylinderFunction ν C) (hC : ∃ u > 0, C u ≠ 0)
    {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hmono : MonotoneOn (fun x ↦ x ^ (2 - 2 * α) * laguerreDet (compositeCylinder C α β γ) x)
      (Ioi 0)) :
    1 / 2 ≤ γ := by
  by_contra! hγ_lt
  let K : ℝ := β ^ 2 * γ ^ 2 * (1 - 2 * γ)
  have hK : 0 < K := mul_pos (by positivity) (by linarith)
  let M : ℝ := max 1 ((|γ ^ 2 * ν ^ 2 - α ^ 2| + 1) / K)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let R : ℝ := M ^ (1 / (2 * γ))
  have hR : 0 < R := Real.rpow_pos_of_pos hM _
  have hR_pow : R ^ (2 * γ) = M := by
    dsimp only [R]
    rw [← Real.rpow_mul hM.le, one_div_mul_cancel (by positivity), Real.rpow_one]
  have hβR : 0 < β * R ^ γ := mul_pos hβ (Real.rpow_pos_of_pos hR γ)
  obtain ⟨u₁, hu₁R, hu₁0⟩ := exists_gt_cylinder_eq_zero hC_sol hC (β * R ^ γ) hβR
  have hu₁ : 0 < u₁ := hβR.trans hu₁R
  obtain ⟨u₂, hu₁₂, hu₂0⟩ := exists_gt_cylinder_eq_zero hC_sol hC u₁ hu₁
  have hu₂ : 0 < u₂ := hu₁.trans hu₁₂
  let z₁ : ℝ := (u₁ / β) ^ (1 / γ)
  let z₂ : ℝ := (u₂ / β) ^ (1 / γ)
  have hRz₁ : R < z₁ := by
    have hR_eq : R = ((β * R ^ γ) / β) ^ (1 / γ) := by
      rw [mul_div_cancel_left₀ _ hβ.ne', ← Real.rpow_mul hR.le, mul_one_div_cancel hγ.ne',
        Real.rpow_one]
    rw [hR_eq]
    exact Real.rpow_lt_rpow (div_pos hβR hβ).le ((div_lt_div_iff_of_pos_right hβ).mpr hu₁R)
      (by positivity)
  have hz₁ : 0 < z₁ := hR.trans hRz₁
  have hz₁₂ : z₁ < z₂ :=
    Real.rpow_lt_rpow (div_pos hu₁ hβ).le ((div_lt_div_iff_of_pos_right hβ).mpr hu₁₂)
      (by positivity)
  have hFz₁ : compositeCylinder C α β γ z₁ = 0 := by
    rw [compositeCylinder_def]
    have harg : β * z₁ ^ γ = u₁ := by
      dsimp only [z₁]
      rw [← Real.rpow_mul (div_pos hu₁ hβ).le, one_div_mul_cancel hγ.ne', Real.rpow_one,
        mul_div_cancel₀ _ hβ.ne']
    rw [harg, hu₁0, mul_zero]
  have hFz₂ : compositeCylinder C α β γ z₂ = 0 := by
    rw [compositeCylinder_def]
    have harg : β * z₂ ^ γ = u₂ := by
      dsimp only [z₂]
      rw [← Real.rpow_mul (div_pos hu₂ hβ).le, one_div_mul_cancel hγ.ne', Real.rpow_one,
        mul_div_cancel₀ _ hβ.ne']
    rw [harg, hu₂0, mul_zero]
  have hsol := isLinearSecondOrderSolOn_compositeCylinder (α := α) (γ := γ) hC_sol hβ
  have hcont : ContinuousOn (compositeCylinder C α β γ) (Icc z₁ z₂) :=
    hsol.contDiffOn.continuousOn.mono fun t ht ↦ hz₁.trans_le ht.1
  obtain ⟨ξ, hξ, hdFξ⟩ := exists_deriv_eq_zero hz₁₂ hcont (hFz₁.trans hFz₂.symm)
  have hRξ : R < ξ := hRz₁.trans hξ.1
  have hξ_pos : 0 < ξ := hR.trans hRξ
  have hFξ_ne : compositeCylinder C α β γ ξ ≠ 0 := by
    intro hFξ0
    obtain ⟨x₀, hx₀, hFx₀⟩ := (exists_pos_compositeCylinder_ne_zero_iff hβ hγ).mpr hC
    exact hFx₀ (eq_zero_on_of_isLinearSecondOrderSolOn isOpen_Ioi (convex_Ioi 0)
      (contDiffOn_compositeCylinderP α).continuousOn
      (contDiffOn_compositeCylinderQ α β γ ν).continuousOn hsol hξ_pos hFξ0 hdFξ x₀ hx₀)
  have hd_nonneg : 0 ≤ deriv (fun t ↦ t ^ (2 - 2 * α) *
      laguerreDet (compositeCylinder C α β γ) t) ξ := by
    have hdw := hmono.derivWithin_nonneg (x := ξ)
    rwa [derivWithin_of_isOpen isOpen_Ioi hξ_pos] at hdw
  have hlhs : 0 ≤ ξ ^ (2 * α + 1) * deriv (fun t ↦ t ^ (2 - 2 * α) *
      laguerreDet (compositeCylinder C α β γ) t) ξ :=
    mul_nonneg (Real.rpow_nonneg hξ_pos.le _) hd_nonneg
  rw [rpow_mul_deriv_rpow_mul_laguerreDet_compositeCylinder hC_sol hβ hξ_pos, hdFξ] at hlhs
  have hMξ : M < ξ ^ (2 * γ) := by
    rw [← hR_pow]
    exact Real.rpow_lt_rpow hR.le hRξ (by positivity)
  have hKM : |γ ^ 2 * ν ^ 2 - α ^ 2| + 1 ≤ K * M := by
    have hle : (|γ ^ 2 * ν ^ 2 - α ^ 2| + 1) / K ≤ M := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hK.le
    rwa [mul_div_cancel₀ _ hK.ne'] at hmul
  have hKξ : |γ ^ 2 * ν ^ 2 - α ^ 2| + 1 < K * ξ ^ (2 * γ) :=
    lt_of_le_of_lt hKM (mul_lt_mul_of_pos_left hMξ hK)
  have hcoef_neg : γ ^ 2 * ν ^ 2 - α ^ 2 + ξ ^ (2 * γ) * β ^ 2 * γ ^ 2 * (2 * γ - 1) < 0 := by
    have habs : γ ^ 2 * ν ^ 2 - α ^ 2 ≤ |γ ^ 2 * ν ^ 2 - α ^ 2| := le_abs_self _
    have hK_def : K * ξ ^ (2 * γ) = -(ξ ^ (2 * γ) * β ^ 2 * γ ^ 2 * (2 * γ - 1)) := by
      dsimp only [K]
      ring
    linarith
  have hrhs_neg : ξ ^ 2 * 0 ^ 2 +
      (γ ^ 2 * ν ^ 2 - α ^ 2 + ξ ^ (2 * γ) * β ^ 2 * γ ^ 2 * (2 * γ - 1)) *
        (compositeCylinder C α β γ ξ) ^ 2 < 0 := by
    have hsq_pos : 0 < (compositeCylinder C α β γ ξ) ^ 2 := sq_pos_of_ne_zero hFξ_ne
    nlinarith
  linarith

/-! ### 4. Global positivity and weighted monotonicity of $v(J_{\alpha, \beta, \gamma, \nu})$ -/

private lemma eventually_laguerreDet_compositeBesselJ_pos_of_add_pos {α β γ ν : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) (hα : 0 < α + ν * γ) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < laguerreDet (compositeBesselJ α β γ ν) x := by
  have hG : 0 < Real.Gamma (ν + 1) ^ 2 := sq_pos_of_ne_zero (Real.Gamma_ne_zero hν)
  have hlim_pos : 0 < ((α + ν * γ) * β ^ (2 * ν)) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2) := by
    positivity
  have hev := (tendsto_rpow_neg_mul_laguerreDet_compositeBesselJ α hβ hγ hν).eventually
    (lt_mem_nhds hlim_pos)
  filter_upwards [self_mem_nhdsWithin, hev] with x (hx : 0 < x) hx_pos
  have hmul := mul_pos (Real.rpow_pos_of_pos hx (2 * α + 2 * ν * γ - 2)) hx_pos
  rwa [← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul] at hmul

private lemma eventually_laguerreDet_compositeBesselJ_pos_of_add_eq_zero_of_gt {α β γ ν : ℝ}
    (hβ : 0 < β) (hγ : 1 / 2 < γ) (hν_gt : -1 < ν) (hα : α + ν * γ = 0) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < laguerreDet (compositeBesselJ α β γ ν) x := by
  have hγ0 : 0 < γ := by linarith
  have hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ) := by
    intro k hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hG : 0 < Real.Gamma (ν + 1) ^ 2 := sq_pos_of_ne_zero (Real.Gamma_ne_zero hν)
  have h1 : 0 < (2 * γ - 1) / (ν + 1) := div_pos (by linarith) (by linarith)
  have h2 : 0 < (γ * β ^ (2 * ν + 2)) / (2 ^ (2 * ν + 1) * Real.Gamma (ν + 1) ^ 2) := by
    positivity
  have hev := (tendsto_rpow_neg_mul_laguerreDet_compositeBesselJ_of_add_eq_zero
    hβ hγ0 hν hα).eventually (lt_mem_nhds (mul_pos h1 h2))
  filter_upwards [self_mem_nhdsWithin, hev] with x (hx : 0 < x) hx_pos
  have hmul := mul_pos (Real.rpow_pos_of_pos hx (2 * γ - 2)) hx_pos
  rwa [← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul] at hmul

private lemma eventually_laguerreDet_compositeBesselJ_pos_of_add_eq_zero_of_half {α β γ ν : ℝ}
    (hβ : 0 < β) (hν_gt : -1 < ν) (hα : α + ν * γ = 0) (hγ_half : γ = 1 / 2) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < laguerreDet (compositeBesselJ α β γ ν) x := by
  have hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ) := by
    intro k hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hG : 0 < Real.Gamma (ν + 1) ^ 2 := sq_pos_of_ne_zero (Real.Gamma_ne_zero hν)
  have h1 : 0 < 1 / ((ν + 1) ^ 2 * (ν + 2)) :=
    div_pos zero_lt_one (mul_pos (sq_pos_of_pos (by linarith)) (by linarith))
  have h2 : 0 < β ^ (2 * ν + 4) / (2 ^ (2 * ν + 4) * Real.Gamma (ν + 1) ^ 2) := by positivity
  exact (tendsto_laguerreDet_compositeBesselJ_of_add_eq_zero_of_half hβ hν hα hγ_half).eventually
    (lt_mem_nhds (mul_pos h1 h2))

private lemma pos_on_Ioc_of_eventually_pos_of_monotoneOn {f : ℝ → ℝ} {α b : ℝ}
    (hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < laguerreDet f t)
    (hmono : MonotoneOn (fun x ↦ x ^ (2 - 2 * α) * laguerreDet f x) (Ioc 0 b)) :
    ∀ x ∈ Ioc 0 b, 0 < laguerreDet f x := by
  intro x hx
  obtain ⟨t, ht_pos, ht_mem⟩ := (hev.and (Ioo_mem_nhdsGT hx.1)).exists
  have hgt_pos : 0 < t ^ (2 - 2 * α) * laguerreDet f t :=
    mul_pos (Real.rpow_pos_of_pos ht_mem.1 _) ht_pos
  have hgx_pos : 0 < x ^ (2 - 2 * α) * laguerreDet f x :=
    hgt_pos.trans_le (hmono ⟨ht_mem.1, ht_mem.2.le.trans hx.2⟩ hx ht_mem.2.le)
  exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hx.1 _)).mp hgx_pos

/-- If $\beta > 0$, $\gamma \ge \frac{1}{2}$, and $|\alpha| \le \nu \gamma$, then
$v(J_{\alpha, \beta, \gamma, \nu})(x) > 0$ for all $x > 0$ and
$x \mapsto x^{2 - 2\alpha} v(J_{\alpha, \beta, \gamma, \nu})(x)$ is monotone increasing on
$(0, \infty)$. -/
theorem laguerreDet_compositeBesselJ_pos_and_monotoneOn {α β γ ν : ℝ}
    (hβ : 0 < β) (hγ : 1 / 2 ≤ γ) (hν : |α| ≤ ν * γ) :
    (∀ x > 0, 0 < laguerreDet (compositeBesselJ α β γ ν) x) ∧
      MonotoneOn (fun x ↦ x ^ (2 - 2 * α) * laguerreDet (compositeBesselJ α β γ ν) x) (Ioi 0) := by
  have hγ0 : 0 < γ := by linarith
  have hν_nonneg : 0 ≤ ν := by
    have hmul : 0 ≤ ν * γ := (abs_nonneg α).trans hν
    exact nonneg_of_mul_nonneg_left hmul hγ0
  have hν_gt : -1 < ν := by linarith
  have hν_nat : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ) := by
    intro k hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hα_sq : α ^ 2 ≤ γ ^ 2 * ν ^ 2 := by
    nlinarith [abs_nonneg α, sq_abs α]
  have hmono : MonotoneOn
      (fun x ↦ x ^ (2 - 2 * α) * laguerreDet (compositeBesselJ α β γ ν) x) (Ioi 0) := by
    rw [← compositeCylinder_besselJ]
    exact monotoneOn_rpow_mul_laguerreDet_compositeCylinder_of_half_le
      (isCylinderFunction_besselJ ν) hβ hγ hα_sq
  have hadd_nonneg : 0 ≤ α + ν * γ := by linarith [(abs_le.mp hν).1]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < laguerreDet (compositeBesselJ α β γ ν) t := by
    rcases hadd_nonneg.lt_or_eq with hadd_pos | hadd_zero
    · exact eventually_laguerreDet_compositeBesselJ_pos_of_add_pos hβ hγ0 hν_nat hadd_pos
    · rcases hγ.lt_or_eq with hγ_gt | hγ_eq
      · exact eventually_laguerreDet_compositeBesselJ_pos_of_add_eq_zero_of_gt
          hβ hγ_gt hν_gt hadd_zero.symm
      · exact eventually_laguerreDet_compositeBesselJ_pos_of_add_eq_zero_of_half
          hβ hν_gt hadd_zero.symm hγ_eq.symm
  refine ⟨fun x hx ↦ ?_, hmono⟩
  exact pos_on_Ioc_of_eventually_pos_of_monotoneOn hev
    (hmono.mono Ioc_subset_Ioi_self) x ⟨hx, le_rfl⟩

/-- If $\beta > 0$, $\gamma \ge \frac{1}{2}$, and $|\alpha| \le \nu \gamma$, then
$v(J_{\alpha, \beta, \gamma, \nu})(x) > 0$ for all $x > 0$. -/
theorem laguerreDet_compositeBesselJ_pos_of_abs_le {α β γ ν : ℝ}
    (hβ : 0 < β) (hγ : 1 / 2 ≤ γ) (hν : |α| ≤ ν * γ) :
    ∀ x > 0, 0 < laguerreDet (compositeBesselJ α β γ ν) x :=
  (laguerreDet_compositeBesselJ_pos_and_monotoneOn hβ hγ hν).1

/-- If $\beta > 0$, $\gamma \ge \frac{1}{2}$, and $|\alpha| \le \nu \gamma$, then
$x \mapsto x^{2 - 2\alpha} v(J_{\alpha, \beta, \gamma, \nu})(x)$ is monotone increasing on
$(0, \infty)$. -/
theorem monotoneOn_rpow_mul_laguerreDet_compositeBesselJ {α β γ ν : ℝ}
    (hβ : 0 < β) (hγ : 1 / 2 ≤ γ) (hν : |α| ≤ ν * γ) :
    MonotoneOn (fun x ↦ x ^ (2 - 2 * α) * laguerreDet (compositeBesselJ α β γ ν) x) (Ioi 0) :=
  (laguerreDet_compositeBesselJ_pos_and_monotoneOn hβ hγ hν).2

/-- If $\beta > 0$, $\gamma \ge \frac{1}{2}$, and $\nu \ge 0$, then
$v(\mathcal{J}_\nu(\beta t^\gamma))(x) > 0$ for all $x > 0$. -/
theorem laguerreDet_weightedBesselJ_comp_pos {β γ ν : ℝ}
    (hβ : 0 < β) (hγ : 1 / 2 ≤ γ) (hν : 0 ≤ ν) :
    ∀ x > 0, 0 < laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x := by
  intro x hx
  have hγ0 : 0 < γ := by linarith
  have hν_nat : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ) := by
    intro k hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have habs : |-ν * γ| ≤ ν * γ := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hν, abs_of_pos hγ0]
  have hpos := laguerreDet_compositeBesselJ_pos_of_abs_le hβ hγ habs x hx
  let c : ℝ := β ^ ν / (2 ^ ν * Real.Gamma (ν + 1))
  have hc_pos : 0 < c :=
    div_pos (Real.rpow_pos_of_pos hβ ν)
      (mul_pos (Real.rpow_pos_of_pos zero_lt_two ν) (Real.Gamma_pos_of_pos (by linarith)))
  have heq : EqOn (compositeBesselJ (-ν * γ) β γ ν)
      (fun t ↦ c * weightedBesselJ ν (β * t ^ γ)) (Ioi 0) := by
    intro t (ht : 0 < t)
    rw [compositeBesselJ_eq_mul_weightedBesselJ (-ν * γ) γ hβ ht hν_nat, neg_mul, neg_add_cancel,
      Real.rpow_zero, mul_one]
  rw [heq.laguerreDet_eq isOpen_Ioi hx, laguerreDet_const_mul] at hpos
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hc_pos)).mp hpos

/-- For every order $\nu \ge 0$ and every $x > 0$, the Bessel function of the first kind satisfies
$v(J_\nu)(x) > 0$. -/
theorem laguerreDet_besselJ_pos {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    0 < laguerreDet (Real.besselJ ν) x := by
  have hfun : Real.besselJ ν = compositeBesselJ 0 1 1 ν :=
    funext fun t ↦ (compositeBesselJ_zero_one_one ν t).symm
  rw [hfun]
  exact laguerreDet_compositeBesselJ_pos_of_abs_le (by norm_num) (by norm_num)
    (by simpa using hν) x hx

/-! ### 5. Global positivity for $0 < \gamma < 1 / 2$ -/

/-- If $\beta > 0$, $0 < \gamma < \frac{1}{2}$, $|\alpha| \le \nu \gamma$, and
$$\frac{1 - 2\gamma + 4\alpha(\alpha + 2\gamma - 1)}{8\gamma} \le \nu^2 \gamma^2,$$
then $v(J_{\alpha, \beta, \gamma, \nu})(x) > 0$ for all $x > 0$. -/
theorem laguerreDet_compositeBesselJ_pos_of_lt_half {α β γ ν : ℝ}
    (hβ : 0 < β) (hγ0 : 0 < γ) (hγ : γ < 1 / 2) (hν : |α| ≤ ν * γ)
    (hineq : (1 - 2 * γ + 4 * α * (α + 2 * γ - 1)) / (8 * γ) ≤ ν ^ 2 * γ ^ 2) :
    ∀ x > 0, 0 < laguerreDet (compositeBesselJ α β γ ν) x := by
  by_cases hα_half : α = 1 / 2
  · subst hα_half
    have hν_nonneg : 0 ≤ ν := by
      have hmul : 0 ≤ ν * γ := (abs_nonneg (1 / 2 : ℝ)).trans hν
      exact nonneg_of_mul_nonneg_left hmul hγ0
    have hν_ge : -1 / (2 * γ) ≤ ν :=
      le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) hν_nonneg
    exact laguerreDet_compositeBesselJ_pos_of_half_le hβ hγ0 hν_ge le_rfl
  · have h8γ : 0 < 8 * γ := by positivity
    have hineq' : 1 - 2 * γ + 4 * α * (α + 2 * γ - 1) ≤ (ν ^ 2 * γ ^ 2) * (8 * γ) :=
      (div_le_iff₀ h8γ).mp hineq
    have hνγ_nonneg : 0 ≤ ν * γ := (abs_nonneg α).trans hν
    have hα_le : α ^ 2 ≤ γ ^ 2 * ν ^ 2 := by nlinarith [abs_nonneg α, sq_abs α]
    have hα_lt : α ^ 2 < γ ^ 2 * ν ^ 2 := by
      refine lt_of_le_of_ne hα_le fun heq ↦ ?_
      have hfac : (α - ν * γ) * (α + ν * γ) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · have hα_eq : α = ν * γ := sub_eq_zero.mp hsub
        have h2α : (2 * α - 1) ^ 2 > 0 := sq_pos_of_ne_zero fun h0 ↦ hα_half (by linarith)
        have hid : (ν ^ 2 * γ ^ 2) * (8 * γ) - (1 - 2 * γ + 4 * α * (α + 2 * γ - 1)) =
            -(1 - 2 * γ) * (2 * α - 1) ^ 2 := by
          rw [hα_eq]
          ring
        have hneg : -(1 - 2 * γ) * (2 * α - 1) ^ 2 < 0 :=
          mul_neg_of_neg_of_pos (by linarith) h2α
        linarith
      · have hα_eq : α = -(ν * γ) := eq_neg_of_add_eq_zero_left hadd
        have h2u : (2 * (ν * γ) + 1) ^ 2 > 0 := sq_pos_of_pos (by linarith)
        have hid : (ν ^ 2 * γ ^ 2) * (8 * γ) - (1 - 2 * γ + 4 * α * (α + 2 * γ - 1)) =
            -(1 - 2 * γ) * (2 * (ν * γ) + 1) ^ 2 := by
          rw [hα_eq]
          ring
        have hneg : -(1 - 2 * γ) * (2 * (ν * γ) + 1) ^ 2 < 0 :=
          mul_neg_of_neg_of_pos (by linarith) h2u
        linarith
    have hνγ_pos : 0 < ν * γ := by nlinarith [sq_nonneg α]
    have hν_pos : 0 < ν := pos_of_mul_pos_left hνγ_pos hγ0.le
    have hν_nat : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ) := by
      intro k hk
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hadd_pos : 0 < α + ν * γ := by nlinarith [abs_le.mp hν]
    have hev := eventually_laguerreDet_compositeBesselJ_pos_of_add_pos hβ hγ0 hν_nat hadd_pos
    let x₂ : ℝ := compositeIncreaseBound α β γ ν
    have hmono : MonotoneOn
        (fun x ↦ x ^ (2 - 2 * α) * laguerreDet (compositeBesselJ α β γ ν) x) (Ioc 0 x₂) := by
      rw [← compositeCylinder_besselJ]
      exact monotoneOn_rpow_mul_laguerreDet_compositeCylinder_Ioc
        (isCylinderFunction_besselJ ν) hβ hγ0 hγ hα_lt.le
    intro x hx
    rcases le_or_gt x x₂ with hle | hgt
    · exact pos_on_Ioc_of_eventually_pos_of_monotoneOn hev hmono x ⟨hx, hle⟩
    · rw [← compositeCylinder_besselJ]
      by_cases hα_large : γ ^ 2 * ν ^ 2 + 1 / 4 ≤ α
      · exact laguerreDet_compositeCylinder_pos_of_le
          (isCylinderFunction_besselJ ν) (exists_pos_besselJ_ne_zero ν) hβ hγ0 hα_large x hx
      · push Not at hα_large
        have hb₀ : 0 < (1 / 4 + γ ^ 2 * ν ^ 2 - α) / (β ^ 2 * γ ^ 2) :=
          div_pos (by linarith) (by positivity)
        have hden₂ : 0 < β ^ 2 * γ ^ 2 * (1 - 2 * γ) :=
          mul_pos (by positivity) (by linarith)
        have hb_le : (1 / 4 + γ ^ 2 * ν ^ 2 - α) / (β ^ 2 * γ ^ 2) ≤
            (γ ^ 2 * ν ^ 2 - α ^ 2) / (β ^ 2 * γ ^ 2 * (1 - 2 * γ)) := by
          rw [div_le_div_iff₀ (by positivity) hden₂]
          have hdiff : 0 ≤ (γ ^ 2 * ν ^ 2 - α ^ 2) -
              (1 / 4 + γ ^ 2 * ν ^ 2 - α) * (1 - 2 * γ) := by
            have hid : 4 * ((γ ^ 2 * ν ^ 2 - α ^ 2) -
                (1 / 4 + γ ^ 2 * ν ^ 2 - α) * (1 - 2 * γ)) =
                (ν ^ 2 * γ ^ 2) * (8 * γ) -
                  (1 - 2 * γ + 4 * α * (α + 2 * γ - 1)) := by ring
            linarith [hineq']
          nlinarith [sq_nonneg β, sq_nonneg γ]
        have hx₀₂ : ((1 / 4 + γ ^ 2 * ν ^ 2 - α) / (β ^ 2 * γ ^ 2)) ^ (1 / (2 * γ)) ≤ x₂ := by
          dsimp only [x₂]
          rw [compositeIncreaseBound_def]
          exact Real.rpow_le_rpow hb₀.le hb_le (by positivity)
        exact laguerreDet_compositeCylinder_pos_of_gt
          (isCylinderFunction_besselJ ν) (exists_pos_besselJ_ne_zero ν) hβ hγ0 hα_large x
          (hx₀₂.trans_lt hgt)

/-! ### 6. Strict logarithmic concavity and concrete composite Bessel benchmarks -/

/-- If $\beta > 0$ and $v(J_{\alpha, \beta, \gamma, \nu})(x) > 0$ for all $x > 0$, then
$x \mapsto \log |J_{\alpha, \beta, \gamma, \nu}(x)|$ is strictly concave on every zero-free open
subinterval $(c, d)$ with $c \ge 0$. -/
theorem strictConcaveOn_log_abs_compositeBesselJ {α β γ ν c d : ℝ}
    (hβ : 0 < β)
    (hv : ∀ x > 0, 0 < laguerreDet (compositeBesselJ α β γ ν) x)
    (hc : 0 ≤ c)
    (hz : ∀ x ∈ Ioo c d, compositeBesselJ α β γ ν x ≠ 0) :
    StrictConcaveOn ℝ (Ioo c d) (fun x ↦ Real.log |compositeBesselJ α β γ ν x|) :=
  strictConcaveOn_log_abs_of_laguerreDet_pos (a := 0) (b := max c d + 1)
    (((contDiffOn_compositeBesselJ α γ ν hβ).of_le (by simp)).mono Ioo_subset_Ioi_self)
    (fun x hx ↦ hv x hx.1)
    (fun x hx ↦ ⟨hc.trans_lt hx.1, hx.2.trans (lt_of_le_of_lt (le_max_right c d) (by linarith))⟩)
    hz

/-- Global positivity $v(J_0(\sqrt{x})) > 0$ on $(0, \infty)$ for the square-root Bessel
composition $J_{0, 1, 1/2, 0}(x) = J_0(x^{1/2})$. -/
theorem laguerreDet_compositeBesselJ_zero_sqrt_pos :
    ∀ x > 0, 0 < laguerreDet (compositeBesselJ 0 1 (1 / 2) 0) x :=
  laguerreDet_compositeBesselJ_pos_of_abs_le (by norm_num) le_rfl (by norm_num)

/-- Sign change of $v(J_0(x^{1/3}))$ on $(0, \infty)$ for the cube-root Bessel composition
$J_{0, 1, 1/3, 0}(x) = J_0(x^{1/3})$: there exist $x > 0$ with $v(J_{0, 1, 1/3, 0})(x) < 0$ and
$y > 0$ with $v(J_{0, 1, 1/3, 0})(y) > 0$. -/
theorem exists_laguerreDet_compositeBesselJ_zero_cbrt_neg_and_pos :
    (∃ x > 0, laguerreDet (compositeBesselJ 0 1 (1 / 3) 0) x < 0) ∧
      (∃ y > 0, 0 < laguerreDet (compositeBesselJ 0 1 (1 / 3) 0) y) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hneg⟩ := exists_pos_laguerreDet_weightedBesselJ_neg
      (β := 1) (γ := 1 / 3) (ν := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hν0 : ∀ k : ℕ, (0 : ℝ) + 1 ≠ -(k : ℝ) := by
      intro k hk
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have heq : EqOn (compositeBesselJ 0 1 (1 / 3) 0)
        (fun t ↦ weightedBesselJ 0 (1 * t ^ (1 / 3 : ℝ))) (Ioi 0) := by
      intro t (ht : 0 < t)
      rw [compositeBesselJ_eq_mul_weightedBesselJ 0 (1 / 3) (by norm_num) ht hν0]
      simp [Real.Gamma_one]
    refine ⟨x, hx, ?_⟩
    rwa [heq.laguerreDet_eq isOpen_Ioi hx]
  · let x₀ : ℝ :=
      ((1 / 4 + (1 / 3 : ℝ) ^ 2 * (0 : ℝ) ^ 2 - 0) / (1 ^ 2 * (1 / 3 : ℝ) ^ 2)) ^
        (1 / (2 * (1 / 3 : ℝ)))
    have hx₀ : 0 < x₀ := by positivity
    refine ⟨x₀ + 1, by linarith, ?_⟩
    rw [← compositeCylinder_besselJ]
    exact laguerreDet_compositeCylinder_pos_of_gt
      (isCylinderFunction_besselJ 0) (exists_pos_besselJ_ne_zero 0)
      (by norm_num) (by norm_num) (by norm_num) (x₀ + 1) (by linarith)

/-- Global positivity and decreasing monotonicity on $(0, \infty)$ of $v(\sqrt{x} J_0(\sqrt{x}))$
for $J_{1/2, 1, 1/2, 0}(x) = x^{1/2} J_0(x^{1/2})$. -/
theorem laguerreDet_compositeBesselJ_half_sqrt_pos_and_antitoneOn :
    (∀ x > 0, 0 < laguerreDet (compositeBesselJ (1 / 2) 1 (1 / 2) 0) x) ∧
      AntitoneOn (laguerreDet (compositeBesselJ (1 / 2) 1 (1 / 2) 0)) (Ioi 0) := by
  refine ⟨laguerreDet_compositeBesselJ_pos_of_half_le
    (by norm_num) (by norm_num) (by norm_num) le_rfl, ?_⟩
  rw [← compositeCylinder_besselJ]
  exact antitoneOn_laguerreDet_compositeCylinder_half (isCylinderFunction_besselJ 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete non-vacuity benchmark for `laguerreDet_compositeBesselJ_pos_of_lt_half` at
$(\alpha, \beta, \gamma, \nu) = (1 / 4, 1, 1 / 4, 2)$, verifying simultaneous satisfiability of all
parameter hypotheses (including $\alpha \ne 1 / 2$) and global positivity of
$v(x^{1/4} J_2(x^{1/4}))$ on $(0, \infty)$. -/
theorem laguerreDet_compositeBesselJ_quarter_two_pos :
    (0 : ℝ) < 1 ∧
      (1 / 4 : ℝ) ∈ Ioo 0 (1 / 2) ∧
      (1 / 4 : ℝ) ≠ 1 / 2 ∧
      |(1 / 4 : ℝ)| ≤ 2 * (1 / 4) ∧
      (1 - 2 * (1 / 4 : ℝ) + 4 * (1 / 4) * (1 / 4 + 2 * (1 / 4) - 1)) /
          (8 * (1 / 4)) ≤ 2 ^ 2 * (1 / 4) ^ 2 ∧
      ∀ x > 0, 0 < laguerreDet (compositeBesselJ (1 / 4) 1 (1 / 4) 2) x :=
  ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num,
    laguerreDet_compositeBesselJ_pos_of_lt_half
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end CompositeBessel

end
