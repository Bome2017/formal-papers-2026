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

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2609_11158.OdeMonotonicity

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Composite Cylinder Functions and Log-Concavity of $x^\alpha C_\nu(\beta x^\gamma)$

This module formalizes under standard Lean axioms the theory of cylinder functions and composite
cylinder functions
$$F_{\alpha,\beta,\gamma,\nu}(x) = x^\alpha C_\nu(\beta x^\gamma)$$
for $\beta, \gamma > 0$ and $\alpha, \nu \in \mathbb{R}$, establishing Bessel's function
`Real.besselJ ν` as a nontrivial cylinder function for every real order $\nu$, unbounded positive
zeros via Sturm--Picone comparison, the second-order ODE for $F_{\alpha,\beta,\gamma,\nu}$,
positivity and monotonicity regimes for the Laguerre determinant $v(F_{\alpha,\beta,\gamma,\nu})$,
and the repaired boundary-limit corollary alongside a counterexample to the printed subscript typo.

## Main declarations

* `CompositeBessel.IsCylinderFunction`, `CompositeBessel.IsCylinderFunction_def`,
  `CompositeBessel.isCylinderFunction_iff`, `CompositeBessel.IsCylinderFunction.contDiffOn`,
  `CompositeBessel.IsCylinderFunction.deriv_deriv_eq`,
  `CompositeBessel.IsCylinderFunction.isLinearSecondOrderSolOn`: $C^2$ solutions on $(0, \infty)$ of
  Bessel's differential equation $f'' + \frac{1}{x} f' + \bigl(1 - \frac{\nu^2}{x^2}\bigr) f = 0$.
* `CompositeBessel.isCylinderFunction_besselJ`, `CompositeBessel.exists_pos_besselJ_ne_zero`,
  `CompositeBessel.exists_gt_cylinder_eq_zero_and_deriv_ne_zero`,
  `CompositeBessel.exists_gt_cylinder_eq_zero`: instantiation on `Real.besselJ ν` for all
  $\nu \in \mathbb{R}$, non-vanishing on $(0, \infty)$, and unbounded positive simple zeros of any
  nontrivial cylinder function.
* `CompositeBessel.compositeCylinder`, `CompositeBessel.compositeCylinderP`,
  `CompositeBessel.compositeCylinderP_half`, `CompositeBessel.compositeCylinderQ`,
  `CompositeBessel.contDiffOn_compositeCylinderP`, `CompositeBessel.contDiffOn_compositeCylinderQ`,
  `CompositeBessel.isLinearSecondOrderSolOn_compositeCylinder`,
  `CompositeBessel.exists_pos_compositeCylinder_ne_zero_iff`: the composite cylinder function
  $F_{\alpha,\beta,\gamma,\nu}(x) = x^\alpha C_\nu(\beta x^\gamma)$, its second-order ODE
  coefficients, and nontriviality equivalence.
* `CompositeBessel.laguerreDet_compositeCylinder_pos_of_le`,
  `CompositeBessel.laguerreDet_compositeCylinder_pos_of_gt`,
  `CompositeBessel.laguerreDet_compositeCylinder_pos_of_lt_sub_quarter`: positivity criteria on
  $(0, \infty)$ and $(x_0, \infty)$ for $v(F_{\alpha,\beta,\gamma,\nu})$.
* `CompositeBessel.laguerreDet_compositeCylinder_eq_of_half`,
  `CompositeBessel.laguerreDet_compositeCylinder_pos_of_sq_le`: the $\alpha = 1/2$ decomposition
  identity and positivity of $v(F_{\alpha,\beta,\gamma,\nu})$ on $(0, \infty)$ when
  $\nu^2 \le \frac{1}{4\gamma^2}$ and $\alpha \ge \frac{1}{2}$.
* `CompositeBessel.cylinderTurningPoint`,
  `CompositeBessel.monotoneOn_laguerreDet_compositeCylinder_half`,
  `CompositeBessel.antitoneOn_laguerreDet_compositeCylinder_half`,
  `CompositeBessel.antitoneOn_and_monotoneOn_laguerreDet_compositeCylinder_half`,
  `CompositeBessel.monotoneOn_laguerreDet_compositeCylinder_half_Ioc`,
  `CompositeBessel.antitoneOn_laguerreDet_compositeCylinder_half_Ici`,
  `CompositeBessel.monotoneOn_and_antitoneOn_laguerreDet_compositeCylinder_half`: complete
  monotonicity classification of $v(F_{1/2,\beta,\gamma,\nu})$ on $(0, \infty)$.
* `CompositeBessel.laguerreDet_compositeCylinder_pos_of_tendsto_half`,
  `CompositeBessel.counterexample_corollary_compositeCylinder_one`: repaired positivity corollary
  under $\lim_{x \to 0^+} v(F_{1/2,\beta,\gamma,\nu})(x) = 0$ and a genuine-carrier counterexample
  for the printed $\lim_{x \to 0^+} v(F_{1,\beta,\gamma,\nu})(x) = 0$ hypothesis.

## Source correspondence

Corresponds to Sections 1 and 4 of
`ArticleKounchevRender2026Version___6__ARXIV.tex`
(`arXiv:2609.11158v1`, O. Kounchev and H. Render, *On the log-concavity of the composite Bessel
function $x^\alpha J_\nu(\beta x^\gamma)$*):

* Section 1 and Section 4 setup: `CompositeBessel.IsCylinderFunction`,
  `CompositeBessel.isCylinderFunction_besselJ`, `CompositeBessel.exists_pos_besselJ_ne_zero`,
  `CompositeBessel.exists_gt_cylinder_eq_zero`, `CompositeBessel.compositeCylinder`.
* Equation `eqGdiff`: `CompositeBessel.compositeCylinderP`, `CompositeBessel.compositeCylinderQ`,
  `CompositeBessel.isLinearSecondOrderSolOn_compositeCylinder`.
* Theorem `ThmPositiveF`: `CompositeBessel.laguerreDet_compositeCylinder_pos_of_le`,
  `CompositeBessel.laguerreDet_compositeCylinder_pos_of_gt`,
  `CompositeBessel.laguerreDet_compositeCylinder_pos_of_lt_sub_quarter`.
* Equation `eqFABCD` and Theorem `ThmMainIA` / `ThmMainA`:
  `CompositeBessel.laguerreDet_compositeCylinder_eq_of_half`,
  `CompositeBessel.laguerreDet_compositeCylinder_pos_of_sq_le`.
* Theorem `ThmMain12` (`eqdefx1`): `CompositeBessel.cylinderTurningPoint`,
  `CompositeBessel.monotoneOn_laguerreDet_compositeCylinder_half`,
  `CompositeBessel.antitoneOn_laguerreDet_compositeCylinder_half`,
  `CompositeBessel.antitoneOn_and_monotoneOn_laguerreDet_compositeCylinder_half`,
  `CompositeBessel.monotoneOn_and_antitoneOn_laguerreDet_compositeCylinder_half`.
* Section 4 Corollary (lines 774--797):
  `CompositeBessel.laguerreDet_compositeCylinder_pos_of_tendsto_half`,
  `CompositeBessel.counterexample_corollary_compositeCylinder_one`.

## Formalization Notes

* In `arXiv:2609.11158v1`, Section 4, Corollary (lines 774--779), the boundary hypothesis is
  printed as $\lim_{x \to 0} v(F_{1,\beta,\gamma,\nu})(x) = 0$ (and the proof at lines 795--796
  prints $\lim_{x \to 0} F_{1,\beta,\gamma,\nu}(x) = 0$). This is a subscript discrepancy for
  $\lim_{x \to 0^+} v(F_{1/2,\beta,\gamma,\nu})(x) = 0$, as used in the monotonicity argument and in
  the subsequent proof of `ThmMainIB` (lines 809--813). Under the printed condition
  $\lim_{x \to 0^+} v(F_{1,\beta,\gamma,\nu})(x) = 0$, the conclusion can fail: taking
  $C = J_{-1/2}$, $\alpha = 1/2$, $\beta = 1$, $\gamma = 2$, and $\nu = -1/2$ satisfies all
  standing and printed hypotheses while $v(F_{1/2,1,2,-1/2})(1/4) < 0$
  (`CompositeBessel.counterexample_corollary_compositeCylinder_one`). The repaired statement with
  $\lim_{x \to 0^+} v(F_{1/2,\beta,\gamma,\nu})(x) = 0$ holds
  (`CompositeBessel.laguerreDet_compositeCylinder_pos_of_tendsto_half`).
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace CompositeBessel

/-! ### Cylinder functions, Bessel instantiation, and unbounded zeros -/

/-- A real-valued cylinder function of order $\nu \in \mathbb{R}$ is a $C^2$ solution on
$(0, \infty)$ of Bessel's differential equation
$f''(x) + \frac{1}{x} f'(x) + \bigl(1 - \frac{\nu^2}{x^2}\bigr) f(x) = 0$. -/
def IsCylinderFunction (ν : ℝ) (C : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 C (Ioi 0) ∧
    ∀ x > 0, deriv (deriv C) x + 1 / x * deriv C x + (1 - ν ^ 2 / x ^ 2) * C x = 0

/-- Definitional unfolding of `IsCylinderFunction`. -/
lemma IsCylinderFunction_def (ν : ℝ) (C : ℝ → ℝ) :
    IsCylinderFunction ν C ↔
      ContDiffOn ℝ 2 C (Ioi 0) ∧
        ∀ x > 0, deriv (deriv C) x + 1 / x * deriv C x + (1 - ν ^ 2 / x ^ 2) * C x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isCylinderFunction_iff {ν : ℝ} {C : ℝ → ℝ} :
    IsCylinderFunction ν C ↔
      ContDiffOn ℝ 2 C (Ioi 0) ∧
        ∀ x > 0, deriv (deriv C) x + 1 / x * deriv C x + (1 - ν ^ 2 / x ^ 2) * C x = 0 :=
  Iff.rfl

/-- Any cylinder function is $C^2$ on $(0, \infty)$. -/
theorem IsCylinderFunction.contDiffOn {ν : ℝ} {C : ℝ → ℝ} (hC : IsCylinderFunction ν C) :
    ContDiffOn ℝ 2 C (Ioi 0) :=
  hC.1

/-- Pointwise second-derivative identity for a cylinder function of order $\nu$ on $(0, \infty)$. -/
theorem IsCylinderFunction.deriv_deriv_eq {ν : ℝ} {C : ℝ → ℝ} (hC : IsCylinderFunction ν C)
    {x : ℝ} (hx : 0 < x) :
    deriv (deriv C) x = -(1 / x) * deriv C x - (1 - ν ^ 2 / x ^ 2) * C x := by
  linarith [hC.2 x hx]

/-- Every cylinder function of order $\nu$ satisfies `IsLinearSecondOrderSolOn` on $(0, \infty)$
with coefficients $p(x) = \frac{1}{x}$ and $q(x) = 1 - \frac{\nu^2}{x^2}$. -/
theorem IsCylinderFunction.isLinearSecondOrderSolOn {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) :
    IsLinearSecondOrderSolOn (fun x ↦ 1 / x) (fun x ↦ 1 - ν ^ 2 / x ^ 2) (Ioi 0) C :=
  isLinearSecondOrderSolOn_iff.mpr ⟨hC.1, fun x hx ↦ hC.2 x hx⟩

/-- For every real order $\nu$, the Bessel function of the first kind `Real.besselJ ν` is a
cylinder function of order $\nu$. -/
theorem isCylinderFunction_besselJ (ν : ℝ) : IsCylinderFunction ν (Real.besselJ ν) := by
  refine ⟨(Real.contDiffOn_besselJ ν).of_le (by decide), fun x hx ↦ ?_⟩
  have hode := Real.sq_mul_deriv_deriv_besselJ_add ν hx
  field_simp [hx.ne']
  linear_combination hode

private lemma exists_pos_besselJ_ne_zero_of_Gamma_ne_zero {μ : ℝ}
    (hΓ : Real.Gamma (μ + 1) ≠ 0) : ∃ x > 0, Real.besselJ μ x ≠ 0 := by
  have h0 : Real.besselJOrderReduced μ 0 ≠ 0 := by
    rw [Real.besselJOrderReduced_zero]
    exact inv_ne_zero hΓ
  have hcont : ContinuousAt (Real.besselJOrderReduced μ) 0 :=
    (Real.contDiff_besselJOrderReduced μ).continuous.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hcont.tendsto
    (|Real.besselJOrderReduced μ 0| / 2) (half_pos (abs_pos.mpr h0))
  let r : ℝ := Real.sqrt (δ / 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (half_pos hδ)
  have hr2 : r ^ 2 = δ / 2 := Real.sq_sqrt (half_pos hδ).le
  have hdist : dist (r ^ 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, hr2, abs_of_pos (half_pos hδ)]
    linarith
  have hred_ne : Real.besselJOrderReduced μ (r ^ 2) ≠ 0 := by
    have hlt := hball hdist
    rw [Real.dist_eq] at hlt
    intro hz
    rw [hz, zero_sub, abs_neg] at hlt
    linarith [abs_pos.mpr h0]
  refine ⟨r, hr, ?_⟩
  rw [Real.besselJ_eq_rpow_mul_besselJOrderReduced]
  exact mul_ne_zero (Real.rpow_pos_of_pos (half_pos hr) μ).ne' hred_ne

/-- For every real order $\nu$, `Real.besselJ ν` does not vanish identically on $(0, \infty)$. -/
theorem exists_pos_besselJ_ne_zero (ν : ℝ) : ∃ x > 0, Real.besselJ ν x ≠ 0 := by
  by_cases hneg : ∃ m : ℕ, ν + 1 = -(m : ℝ)
  · obtain ⟨m, hm⟩ := hneg
    have hν : ν = -((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hΓ : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    obtain ⟨x, hx, hne⟩ := exists_pos_besselJ_ne_zero_of_Gamma_ne_zero hΓ
    refine ⟨x, hx, ?_⟩
    have href := Real.besselJ_neg_int ((m + 1 : ℕ) : ℤ) x
    have hcast : ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) = ν := by
      rw [hν]
      push_cast
      ring
    rw [hcast] at href
    rw [href]
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (by simpa using hne)
  · exact exists_pos_besselJ_ne_zero_of_Gamma_ne_zero
      (mt (Real.Gamma_eq_zero_iff (ν + 1)).mp hneg)

private lemma hasDerivAt_of_contDiffOn_two {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (hx : x ∈ s) :
    HasDerivAt f (deriv f x) x :=
  ((hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiffOn_two {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (hx : x ∈ s) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  (((hf.deriv_of_isOpen hs (by decide)).contDiffAt (hs.mem_nhds hx)).differentiableAt
    one_ne_zero).hasDerivAt

private lemma exists_gt_cylinder_eq_zero_aux {ν : ℝ} {C : ℝ → ℝ}
    (hC_sol : IsCylinderFunction ν C) :
    ∀ R > 0, ∃ u > R, C u = 0 := by
  intro R hR
  let a : ℝ := max (R + 1) (|ν| * Real.sqrt 2 + 1)
  have haR : R < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ha : 0 < a := hR.trans haR
  have hνa : |ν| * Real.sqrt 2 ≤ a := le_trans (by linarith) (le_max_right _ _)
  by_cases hCa : C a = 0
  · exact ⟨a, haR, hCa⟩
  · let σ : ℝ := if 0 < C a then 1 else -1
    have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
    have ha_pos : 0 < σ * C a := by
      dsimp [σ]
      split_ifs with h
      · simpa using h
      · linarith [lt_of_le_of_ne (not_lt.mp h) hCa]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hab : a ≤ a + Real.sqrt 2 * Real.pi := by nlinarith [Real.pi_pos, hs2]
    by_contra! hne
    have hC_ne_Icc : ∀ r ∈ Icc a (a + Real.sqrt 2 * Real.pi), C r ≠ 0 :=
      fun r hr ↦ hne r (haR.trans_le hr.1)
    have hpos : ∀ r ∈ Icc a (a + Real.sqrt 2 * Real.pi), 0 < σ * C r := by
      intro r hr
      by_contra! hr_le
      have hcont : ContinuousOn (fun y ↦ σ * C y) (Icc a r) :=
        (hC_sol.contDiffOn.continuousOn.mono fun _ (hy : _ ∈ Icc a r) ↦
          ha.trans_le hy.1).const_mul σ
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hr.1 hcont ⟨hr_le, ha_pos.le⟩
      exact hC_ne_Icc c ⟨hc.1, hc.2.trans hr.2⟩ ((mul_eq_zero.mp hc0).resolve_left hσ_ne)
    let W : ℝ → ℝ := fun y ↦ σ *
      ((1 / (2 * Real.sqrt y) * C y + Real.sqrt y * deriv C y) *
          Real.sin ((y - a) / Real.sqrt 2) -
        (Real.sqrt y * C y) * (1 / Real.sqrt 2 * Real.cos ((y - a) / Real.sqrt 2)))
    have hW_deriv : ∀ r ∈ Icc a (a + Real.sqrt 2 * Real.pi),
        HasDerivAt W (((4 * ν ^ 2 - 1) / (4 * r ^ 2) + 1 / 2 - 1) * Real.sqrt r *
          (σ * C r) * Real.sin ((r - a) / Real.sqrt 2)) r := by
      intro r hr
      have hr0 : 0 < r := ha.trans_le hr.1
      have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
      have hC_d := hasDerivAt_of_contDiffOn_two isOpen_Ioi hC_sol.contDiffOn hr0
      have hdC_d := hasDerivAt_deriv_of_contDiffOn_two isOpen_Ioi hC_sol.contDiffOn hr0
      have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * Real.sqrt y))
          (-(1 / (4 * r * Real.sqrt r))) r := by
        refine ((((Real.hasDerivAt_sqrt hr0.ne').const_mul 2).inv
          (mul_ne_zero two_ne_zero hs)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ one_div (2 * Real.sqrt y))).congr_deriv ?_
        field_simp [hr0.ne', hs]
        rw [Real.sq_sqrt hr0.le]
        ring
      have hdu : HasDerivAt (fun y : ℝ ↦ 1 / (2 * Real.sqrt y) * C y + Real.sqrt y * deriv C y)
          (-(1 - (4 * ν ^ 2 - 1) / (4 * r ^ 2)) * (Real.sqrt r * C r)) r := by
        refine ((hd_inv.mul hC_d).add ((Real.hasDerivAt_sqrt hr0.ne').mul hdC_d)).congr_deriv ?_
        have hode := hC_sol.2 r hr0
        have ho : r ^ 2 * deriv (deriv C) r + r * deriv C r + (r ^ 2 - ν ^ 2) * C r = 0 := by
          field_simp [hr0.ne'] at hode
          linear_combination hode
        field_simp [hr0.ne', hs]
        rw [Real.sq_sqrt hr0.le]
        linear_combination 8 * r * ho
      have hu : HasDerivAt (fun y : ℝ ↦ Real.sqrt y * C y)
          (1 / (2 * Real.sqrt r) * C r + Real.sqrt r * deriv C r) r :=
        (Real.hasDerivAt_sqrt hr0.ne').mul hC_d
      have hlin : HasDerivAt (fun y : ℝ ↦ (y - a) / Real.sqrt 2) (1 / Real.sqrt 2) r := by
        simpa using ((hasDerivAt_id' r).sub_const a).div_const (Real.sqrt 2)
      have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin ((y - a) / Real.sqrt 2))
          (1 / Real.sqrt 2 * Real.cos ((r - a) / Real.sqrt 2)) r :=
        hlin.sin.congr_deriv (mul_comm _ _)
      have hcos : HasDerivAt (fun y : ℝ ↦ 1 / Real.sqrt 2 * Real.cos ((y - a) / Real.sqrt 2))
          (-(1 / 2) * Real.sin ((r - a) / Real.sqrt 2)) r := by
        refine (hlin.cos.const_mul (1 / Real.sqrt 2)).congr_deriv ?_
        field_simp [hs2.ne']
        rw [Real.sq_sqrt zero_le_two]
        ring
      refine (((hdu.mul hsin).sub (hu.mul hcos)).const_mul σ).congr_deriv ?_
      ring
    have hanti : AntitoneOn W (Icc a (a + Real.sqrt 2 * Real.pi)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun r hr ↦ (hW_deriv r hr).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hW_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
        fun r hr ↦ ?_
      rw [interior_Icc] at hr
      have hr0 : 0 < r := ha.trans hr.1
      rw [(hW_deriv r (Ioo_subset_Icc_self hr)).deriv]
      have hsq_le : (|ν| * Real.sqrt 2) ^ 2 ≤ r ^ 2 := sq_le_sq'
        (by linarith [mul_nonneg (abs_nonneg ν) hs2.le, hr0]) (hνa.trans hr.1.le)
      rw [mul_pow, sq_abs, Real.sq_sqrt zero_le_two] at hsq_le
      have hcoef : (4 * ν ^ 2 - 1) / (4 * r ^ 2) + 1 / 2 - 1 ≤ 0 := by
        rw [show (4 * ν ^ 2 - 1) / (4 * r ^ 2) + 1 / 2 - 1 =
          (4 * ν ^ 2 - 1 - 2 * r ^ 2) / (4 * r ^ 2) by field_simp [hr0.ne']; ring]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hsin : 0 ≤ Real.sin ((r - a) / Real.sqrt 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (sub_nonneg.mpr hr.1.le) hs2.le)
          ((div_le_iff₀ hs2).mpr (by linarith [hr.2]))
      have hrpos := hpos r (Ioo_subset_Icc_self hr)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hcoef (Real.sqrt_nonneg r)) hrpos.le) hsin
    have hle := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have hWa : W a = -(1 / Real.sqrt 2) * Real.sqrt a * (σ * C a) := by
      simp only [W, sub_self, zero_div, Real.sin_zero, Real.cos_zero]
      ring
    have hWb : W (a + Real.sqrt 2 * Real.pi) =
        1 / Real.sqrt 2 * Real.sqrt (a + Real.sqrt 2 * Real.pi) *
          (σ * C (a + Real.sqrt 2 * Real.pi)) := by
      simp only [W, add_sub_cancel_left]
      rw [mul_div_cancel_left₀ _ hs2.ne', Real.sin_pi, Real.cos_pi]
      ring
    have hWa_neg : W a < 0 := by
      rw [hWa]
      have : 0 < 1 / Real.sqrt 2 * Real.sqrt a * (σ * C a) := by positivity
      linarith
    have hWb_pos : 0 < W (a + Real.sqrt 2 * Real.pi) := by
      rw [hWb]
      have : 0 < σ * C (a + Real.sqrt 2 * Real.pi) := hpos _ (right_mem_Icc.mpr hab)
      positivity
    linarith

/-- Any nontrivial cylinder function of order $\nu$ has arbitrarily large simple positive zeros. -/
theorem exists_gt_cylinder_eq_zero_and_deriv_ne_zero {ν : ℝ} {C : ℝ → ℝ}
    (hC_sol : IsCylinderFunction ν C) (hC : ∃ x > 0, C x ≠ 0) :
    ∀ R > 0, ∃ u > R, C u = 0 ∧ deriv C u ≠ 0 := by
  intro R hR
  obtain ⟨u, huR, hu0⟩ := exists_gt_cylinder_eq_zero_aux hC_sol R hR
  refine ⟨u, huR, hu0, fun hd0 ↦ ?_⟩
  obtain ⟨x₀, hx₀, hCx₀⟩ := hC
  exact hCx₀ (eq_zero_on_of_isLinearSecondOrderSolOn isOpen_Ioi (convex_Ioi 0)
    (continuousOn_const.div continuousOn_id fun _ hy ↦ ne_of_gt hy)
    (continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2)
      fun _ hy ↦ pow_ne_zero 2 (ne_of_gt hy)))
    hC_sol.isLinearSecondOrderSolOn (hR.trans huR) hu0 hd0 x₀ hx₀)

/-- Any nontrivial cylinder function of order $\nu$ has arbitrarily large positive zeros. -/
theorem exists_gt_cylinder_eq_zero {ν : ℝ} {C : ℝ → ℝ}
    (hC_sol : IsCylinderFunction ν C) (hC : ∃ x > 0, C x ≠ 0) :
    ∀ R > 0, ∃ u > R, C u = 0 := by
  intro R hR
  obtain ⟨u, huR, hu0, _⟩ := exists_gt_cylinder_eq_zero_and_deriv_ne_zero hC_sol hC R hR
  exact ⟨u, huR, hu0⟩

/-! ### Composite cylinder function and second-order differential equation -/

/-- The composite cylinder function
$F_{\alpha,\beta,\gamma,\nu}(x) = x^\alpha C(\beta x^\gamma)$. -/
noncomputable def compositeCylinder (C : ℝ → ℝ) (α β γ x : ℝ) : ℝ :=
  x ^ α * C (β * x ^ γ)

/-- Definitional unfolding of `compositeCylinder`. -/
lemma compositeCylinder_def (C : ℝ → ℝ) (α β γ x : ℝ) :
    compositeCylinder C α β γ x = x ^ α * C (β * x ^ γ) :=
  rfl

/-- First-order ODE coefficient $p_\alpha(x) = \frac{1 - 2\alpha}{x}$ in the differential
equation $F'' + p_\alpha F' + q_{\alpha,\beta,\gamma,\nu} F = 0$. -/
noncomputable def compositeCylinderP (α x : ℝ) : ℝ :=
  (1 - 2 * α) / x

/-- Definitional unfolding of `compositeCylinderP`. -/
lemma compositeCylinderP_def (α x : ℝ) :
    compositeCylinderP α x = (1 - 2 * α) / x :=
  rfl

@[simp, grind =]
theorem compositeCylinderP_inv_two (x : ℝ) : compositeCylinderP 2⁻¹ x = 0 := by
  rw [compositeCylinderP_def]
  ring

/-- Vanishing of the first-order ODE coefficient $p_\alpha$ at $\alpha = \frac{1}{2}$. -/
@[grind =]
theorem compositeCylinderP_half (x : ℝ) : compositeCylinderP (1 / 2) x = 0 := by
  simp

/-- Zero-order ODE coefficient
$q_{\alpha,\beta,\gamma,\nu}(x) =
\frac{\beta^2 \gamma^2 x^{2\gamma} + \alpha^2 - \nu^2 \gamma^2}{x^2}$
in the differential equation $F'' + p_\alpha F' + q_{\alpha,\beta,\gamma,\nu} F = 0$. -/
noncomputable def compositeCylinderQ (α β γ ν x : ℝ) : ℝ :=
  (β ^ 2 * γ ^ 2 * x ^ (2 * γ) + α ^ 2 - ν ^ 2 * γ ^ 2) / x ^ 2

/-- Definitional unfolding of `compositeCylinderQ`. -/
lemma compositeCylinderQ_def (α β γ ν x : ℝ) :
    compositeCylinderQ α β γ ν x =
      (β ^ 2 * γ ^ 2 * x ^ (2 * γ) + α ^ 2 - ν ^ 2 * γ ^ 2) / x ^ 2 :=
  rfl

/-- Regularity $p_\alpha \in C^1(0, \infty)$. -/
theorem contDiffOn_compositeCylinderP (α : ℝ) :
    ContDiffOn ℝ 1 (compositeCylinderP α) (Ioi 0) :=
  contDiffOn_const.div contDiffOn_id fun _ hx ↦ hx.ne'

/-- Regularity $q_{\alpha,\beta,\gamma,\nu} \in C^1(0, \infty)$. -/
theorem contDiffOn_compositeCylinderQ (α β γ ν : ℝ) :
    ContDiffOn ℝ 1 (compositeCylinderQ α β γ ν) (Ioi 0) := by
  have hrpow : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ (2 * γ)) (Ioi 0) := fun _ (hx : 0 < _) ↦
    (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt
  exact (((contDiffOn_const.mul hrpow).add contDiffOn_const).sub contDiffOn_const).div
    (contDiffOn_id.pow 2) fun _ hx ↦ pow_ne_zero 2 hx.ne'

private lemma hasDerivAt_compositeCylinderQ_half (β γ ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (compositeCylinderQ (1 / 2) β γ ν)
      (2 * (γ ^ 2 * ν ^ 2 - 1 / 4 + β ^ 2 * γ ^ 2 * (γ - 1) * x ^ (2 * γ)) / x ^ 3) x := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * γ)) (2 * γ * x ^ (2 * γ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hnum : HasDerivAt
      (fun t : ℝ ↦ β ^ 2 * γ ^ 2 * t ^ (2 * γ) + (1 / 2 : ℝ) ^ 2 - ν ^ 2 * γ ^ 2)
      (β ^ 2 * γ ^ 2 * (2 * γ * x ^ (2 * γ - 1))) x := by
    simpa using ((hrpow.const_mul (β ^ 2 * γ ^ 2)).add_const ((1 / 2 : ℝ) ^ 2)).sub_const
      (ν ^ 2 * γ ^ 2)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  refine (hnum.div hden (pow_ne_zero 2 hx.ne')).congr_deriv ?_
  have hrpow_sub : x ^ (2 * γ - 1) = x ^ (2 * γ) / x := Real.rpow_sub_one hx.ne' (2 * γ)
  rw [hrpow_sub]
  field_simp [hx.ne']
  ring

private lemma contDiffOn_compositeCylinder {ν : ℝ} {C : ℝ → ℝ} (hC : IsCylinderFunction ν C)
    (α : ℝ) {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    ContDiffOn ℝ 2 (compositeCylinder C α β γ) (Ioi 0) := by
  have hpow : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ α) (Ioi 0) := fun _ (hx : 0 < _) ↦
    (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt
  have harg : ContDiffOn ℝ 2 (fun x : ℝ ↦ β * x ^ γ) (Ioi 0) :=
    contDiffOn_const.mul fun _ (hx : 0 < _) ↦
      (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt
  have hmaps : MapsTo (fun x : ℝ ↦ β * x ^ γ) (Ioi 0) (Ioi 0) :=
    fun _ hx ↦ mul_pos hβ (Real.rpow_pos_of_pos hx γ)
  exact hpow.mul (hC.contDiffOn.comp harg hmaps)

/-- The composite cylinder function $F_{\alpha,\beta,\gamma,\nu}(x) = x^\alpha C(\beta x^\gamma)$
solves the linear second-order ODE $F'' + p_\alpha F' + q_{\alpha,\beta,\gamma,\nu} F = 0$ on
$(0, \infty)$ for all $\alpha, \gamma, \nu \in \mathbb{R}$ and $\beta > 0$. -/
theorem isLinearSecondOrderSolOn_compositeCylinder {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {α β γ : ℝ} (hβ : 0 < β) :
    IsLinearSecondOrderSolOn (compositeCylinderP α) (compositeCylinderQ α β γ ν) (Ioi 0)
      (compositeCylinder C α β γ) := by
  rw [isLinearSecondOrderSolOn_iff]
  refine ⟨contDiffOn_compositeCylinder hC α hβ γ, fun x hx ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ β * t ^ γ
  have hφ_pos : ∀ y > 0, 0 < φ y := fun y hy ↦ mul_pos hβ (Real.rpow_pos_of_pos hy γ)
  have hd1_fn : ∀ y > 0, HasDerivAt (compositeCylinder C α β γ)
      (α * y ^ (α - 1) * C (φ y) + β * γ * y ^ (α + γ - 1) * deriv C (φ y)) y := by
    intro y hy
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * y ^ (α - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.ne')
    have hφ_d : HasDerivAt φ (β * γ * y ^ (γ - 1)) y :=
      ((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul β).congr_deriv (by ring)
    have hC_d : HasDerivAt C (deriv C (φ y)) (φ y) :=
      hasDerivAt_of_contDiffOn_two isOpen_Ioi hC.contDiffOn (hφ_pos y hy)
    refine (hpow.mul (hC_d.comp y hφ_d)).congr_deriv ?_
    have hadd : y ^ α * y ^ (γ - 1) = y ^ (α + γ - 1) := by
      rw [← Real.rpow_add hy]
      ring_nf
    calc
      α * y ^ (α - 1) * C (φ y) + y ^ α * (deriv C (φ y) * (β * γ * y ^ (γ - 1)))
          = α * y ^ (α - 1) * C (φ y) + β * γ * (y ^ α * y ^ (γ - 1)) * deriv C (φ y) := by ring
      _ = α * y ^ (α - 1) * C (φ y) + β * γ * y ^ (α + γ - 1) * deriv C (φ y) := by rw [hadd]
  have hd1_ev : deriv (compositeCylinder C α β γ) =ᶠ[𝓝 x]
      fun y ↦ α * y ^ (α - 1) * C (φ y) + β * γ * y ^ (α + γ - 1) * deriv C (φ y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (hd1_fn y hy).deriv
  have hφ_dx : HasDerivAt φ (β * γ * x ^ (γ - 1)) x :=
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul β).congr_deriv (by ring)
  have hC_dx : HasDerivAt C (deriv C (φ x)) (φ x) :=
    hasDerivAt_of_contDiffOn_two isOpen_Ioi hC.contDiffOn (hφ_pos x hx)
  have hdC_dx : HasDerivAt (deriv C) (deriv (deriv C) (φ x)) (φ x) :=
    hasDerivAt_deriv_of_contDiffOn_two isOpen_Ioi hC.contDiffOn (hφ_pos x hx)
  have ht1 : HasDerivAt (fun y ↦ α * y ^ (α - 1) * C (φ y))
      (α * ((α - 1) * x ^ (α - 1 - 1)) * C (φ x) +
        α * x ^ (α - 1) * (deriv C (φ x) * (β * γ * x ^ (γ - 1)))) x :=
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul α).mul (hC_dx.comp x hφ_dx)
  have ht2 : HasDerivAt (fun y ↦ β * γ * y ^ (α + γ - 1) * deriv C (φ y))
      (β * γ * ((α + γ - 1) * x ^ (α + γ - 1 - 1)) * deriv C (φ x) +
        β * γ * x ^ (α + γ - 1) * (deriv (deriv C) (φ x) * (β * γ * x ^ (γ - 1)))) x :=
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (β * γ)).mul (hdC_dx.comp x hφ_dx)
  have hsum : HasDerivAt
      (fun y ↦ α * y ^ (α - 1) * C (φ y) + β * γ * y ^ (α + γ - 1) * deriv C (φ y))
      ((α * ((α - 1) * x ^ (α - 1 - 1)) * C (φ x) +
        α * x ^ (α - 1) * (deriv C (φ x) * (β * γ * x ^ (γ - 1)))) +
        (β * γ * ((α + γ - 1) * x ^ (α + γ - 1 - 1)) * deriv C (φ x) +
          β * γ * x ^ (α + γ - 1) * (deriv (deriv C) (φ x) * (β * γ * x ^ (γ - 1))))) x :=
    ht1.add ht2
  have hd2 := hsum.congr_of_eventuallyEq hd1_ev
  rw [(hd1_fn x hx).deriv, hd2.deriv, compositeCylinderP_def, compositeCylinderQ_def,
    compositeCylinder_def]
  have hxγ_pos : 0 < x ^ γ := Real.rpow_pos_of_pos hx γ
  have hsub1 : x ^ (α - 1) = x ^ α / x := Real.rpow_sub_one hx.ne' α
  have hsub2 : x ^ (α - 1 - 1) = x ^ α / x ^ 2 := by
    rw [show α - 1 - 1 = α - 2 by ring, Real.rpow_sub hx, Real.rpow_two]
  have hγ1 : x ^ (γ - 1) = x ^ γ / x := Real.rpow_sub_one hx.ne' γ
  have hαγ1 : x ^ (α + γ - 1) = x ^ α * x ^ γ / x := by
    rw [Real.rpow_sub hx, Real.rpow_add hx, Real.rpow_one]
  have hαγ2 : x ^ (α + γ - 1 - 1) = x ^ α * x ^ γ / x ^ 2 := by
    rw [show α + γ - 1 - 1 = α + γ - 2 by ring, Real.rpow_sub hx, Real.rpow_add hx, Real.rpow_two]
  have h2γ : x ^ (2 * γ) = (x ^ γ) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hx.le, Real.rpow_two]
  have hode := hC.2 (φ x) (hφ_pos x hx)
  dsimp only [φ] at hode ⊢
  have hode_mul : (β * x ^ γ) ^ 2 * deriv (deriv C) (β * x ^ γ) +
      (β * x ^ γ) * deriv C (β * x ^ γ) + ((β * x ^ γ) ^ 2 - ν ^ 2) * C (β * x ^ γ) = 0 := by
    field_simp [hβ.ne', hxγ_pos.ne'] at hode
    linear_combination hode
  rw [hsub1, hsub2, hγ1, hαγ1, hαγ2, h2γ]
  field_simp [hx.ne', hβ.ne', hxγ_pos.ne']
  linear_combination (x ^ α * γ ^ 2) * hode_mul

/-- Nontriviality equivalence: $F_{\alpha,\beta,\gamma,\nu}$ is not identically zero on
$(0, \infty)$ if and only if $C$ is not identically zero on $(0, \infty)$. -/
theorem exists_pos_compositeCylinder_ne_zero_iff {C : ℝ → ℝ} {α β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) :
    (∃ x > 0, compositeCylinder C α β γ x ≠ 0) ↔ ∃ u > 0, C u ≠ 0 := by
  constructor
  · rintro ⟨x, hx, hne⟩
    rw [compositeCylinder_def] at hne
    exact ⟨β * x ^ γ, mul_pos hβ (Real.rpow_pos_of_pos hx γ), right_ne_zero_of_mul hne⟩
  · rintro ⟨u, hu, hne⟩
    let x : ℝ := (u / β) ^ (1 / γ)
    have hx : 0 < x := Real.rpow_pos_of_pos (div_pos hu hβ) (1 / γ)
    have harg : β * x ^ γ = u := by
      dsimp [x]
      rw [← Real.rpow_mul (div_pos hu hβ).le, one_div_mul_cancel hγ.ne', Real.rpow_one,
        mul_div_cancel₀ _ hβ.ne']
    refine ⟨x, hx, ?_⟩
    rw [compositeCylinder_def, harg]
    exact mul_ne_zero (Real.rpow_pos_of_pos hx α).ne' hne

/-! ### Positivity of $v(F_{\alpha,\beta,\gamma,\nu})$ -/

private lemma compositeCylinderQ_sub_quarter_P_sq (α β γ ν : ℝ) {x : ℝ} (hx : 0 < x) :
    compositeCylinderQ α β γ ν x - compositeCylinderP α x ^ 2 / 4 =
      (4 * β ^ 2 * γ ^ 2 * x ^ (2 * γ) + 4 * α - 4 * γ ^ 2 * ν ^ 2 - 1) / (4 * x ^ 2) := by
  rw [compositeCylinderQ_def, compositeCylinderP_def]
  field_simp [hx.ne']
  ring

/-- If $\alpha \ge \gamma^2 \nu^2 + \frac{1}{4}$ and $C$ is a nontrivial cylinder function of order
$\nu$, then $v(F_{\alpha,\beta,\gamma,\nu})(x) > 0$ for all $x > 0$. -/
theorem laguerreDet_compositeCylinder_pos_of_le {ν : ℝ} {C : ℝ → ℝ}
    (hC_sol : IsCylinderFunction ν C) (hC : ∃ u > 0, C u ≠ 0)
    {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hα : γ ^ 2 * ν ^ 2 + 1 / 4 ≤ α) :
    ∀ x > 0, 0 < laguerreDet (compositeCylinder C α β γ) x := by
  intro x hx
  refine laguerreDet_pos_of_isLinearSecondOrderSolOn isOpen_Ioi (convex_Ioi 0)
    (contDiffOn_compositeCylinderP α).continuousOn
    (contDiffOn_compositeCylinderQ α β γ ν).continuousOn
    (isLinearSecondOrderSolOn_compositeCylinder hC_sol hβ)
    ((exists_pos_compositeCylinder_ne_zero_iff hβ hγ).mpr hC) hx ?_
  rw [compositeCylinderQ_sub_quarter_P_sq α β γ ν hx]
  have h1 : 0 < 4 * β ^ 2 * γ ^ 2 * x ^ (2 * γ) := by positivity
  have h2 : 0 ≤ 4 * α - 4 * γ ^ 2 * ν ^ 2 - 1 := by linarith
  exact div_pos (by linarith) (by positivity)

/-- If $\alpha < \gamma^2 \nu^2 + \frac{1}{4}$ and $C$ is a nontrivial cylinder function of order
$\nu$, then $v(F_{\alpha,\beta,\gamma,\nu})(x) > 0$ for all
$x > \bigl(\frac{1/4 + \gamma^2 \nu^2 - \alpha}{\beta^2 \gamma^2}\bigr)^{1/(2\gamma)}$. -/
theorem laguerreDet_compositeCylinder_pos_of_gt {ν : ℝ} {C : ℝ → ℝ}
    (hC_sol : IsCylinderFunction ν C) (hC : ∃ u > 0, C u ≠ 0)
    {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hα : α < γ ^ 2 * ν ^ 2 + 1 / 4) :
    ∀ x > ((1 / 4 + γ ^ 2 * ν ^ 2 - α) / (β ^ 2 * γ ^ 2)) ^ (1 / (2 * γ)),
      0 < laguerreDet (compositeCylinder C α β γ) x := by
  let x₀ : ℝ := ((1 / 4 + γ ^ 2 * ν ^ 2 - α) / (β ^ 2 * γ ^ 2)) ^ (1 / (2 * γ))
  have hnum : 0 < 1 / 4 + γ ^ 2 * ν ^ 2 - α := by linarith
  have hx₀ : 0 < x₀ := Real.rpow_pos_of_pos (div_pos hnum (by positivity)) _
  intro x hx
  have hx_pos : 0 < x := hx₀.trans hx
  refine laguerreDet_pos_of_isLinearSecondOrderSolOn isOpen_Ioi (convex_Ioi 0)
    (contDiffOn_compositeCylinderP α).continuousOn
    (contDiffOn_compositeCylinderQ α β γ ν).continuousOn
    (isLinearSecondOrderSolOn_compositeCylinder hC_sol hβ)
    ((exists_pos_compositeCylinder_ne_zero_iff hβ hγ).mpr hC) hx_pos ?_
  rw [compositeCylinderQ_sub_quarter_P_sq α β γ ν hx_pos]
  have hx_rpow : x₀ ^ (2 * γ) < x ^ (2 * γ) :=
    Real.rpow_lt_rpow hx₀.le hx (by positivity)
  have hx₀_rpow : x₀ ^ (2 * γ) = (1 / 4 + γ ^ 2 * ν ^ 2 - α) / (β ^ 2 * γ ^ 2) := by
    dsimp [x₀]
    rw [← Real.rpow_mul (div_pos hnum (by positivity)).le, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  rw [hx₀_rpow, div_lt_iff₀ (by positivity)] at hx_rpow
  exact div_pos (by linarith) (by positivity)

/-- If $\alpha < \gamma^2 \nu^2 - \frac{1}{4}$ and $C$ is a nontrivial cylinder function of
order $\nu$, then $v(F_{\alpha,\beta,\gamma,\nu})(x) > 0$ for all
$x > \bigl(\frac{1/4 + \gamma^2 \nu^2 - \alpha}{\beta^2 \gamma^2}\bigr)^{1/(2\gamma)}$. -/
theorem laguerreDet_compositeCylinder_pos_of_lt_sub_quarter {ν : ℝ} {C : ℝ → ℝ}
    (hC_sol : IsCylinderFunction ν C) (hC : ∃ u > 0, C u ≠ 0)
    {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hα : α < γ ^ 2 * ν ^ 2 - 1 / 4) :
    ∀ x > ((1 / 4 + γ ^ 2 * ν ^ 2 - α) / (β ^ 2 * γ ^ 2)) ^ (1 / (2 * γ)),
      0 < laguerreDet (compositeCylinder C α β γ) x :=
  laguerreDet_compositeCylinder_pos_of_gt hC_sol hC hβ hγ (by linarith)

/-! ### Half-order decomposition and positivity for $\nu^2 \le \frac{1}{4\gamma^2}$ -/

/-- Decomposition of $v(F_{\alpha,\beta,\gamma,\nu})$ in terms of $F_{1/2,\beta,\gamma,\nu}$
for $\alpha, \gamma, \nu \in \mathbb{R}$, $\beta > 0$, and $x > 0$:
$v(F_{\alpha,\beta,\gamma,\nu})(x) = x^{2\alpha - 1} v(F_{1/2,\beta,\gamma,\nu})(x) +
(\alpha - \frac{1}{2}) x^{2\alpha - 3} F_{1/2,\beta,\gamma,\nu}(x)^2$. -/
theorem laguerreDet_compositeCylinder_eq_of_half {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {α β γ x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    laguerreDet (compositeCylinder C α β γ) x =
      x ^ (2 * α - 1) * laguerreDet (compositeCylinder C (1 / 2) β γ) x +
        (α - 1 / 2) * x ^ (2 * α - 3) * (compositeCylinder C (1 / 2) β γ x) ^ 2 := by
  have heq : EqOn (compositeCylinder C α β γ)
      (fun t ↦ t ^ (α - 1 / 2) * compositeCylinder C (1 / 2) β γ t) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [compositeCylinder_def, compositeCylinder_def, ← mul_assoc, ← Real.rpow_add ht]
    ring_nf
  have hcd_pow : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (α - 1 / 2)) x :=
    Real.contDiffAt_rpow_const_of_ne hx.ne'
  have hcd_half : ContDiffAt ℝ 2 (compositeCylinder C (1 / 2) β γ) x :=
    (isLinearSecondOrderSolOn_compositeCylinder hC hβ).contDiffOn.contDiffAt
      (isOpen_Ioi.mem_nhds hx)
  rw [heq.laguerreDet_eq isOpen_Ioi hx, laguerreDet_mul_of_contDiffAt hcd_pow hcd_half,
    laguerreDet_rpow (α - 1 / 2) hx]
  have hp1 : (x ^ (α - 1 / 2)) ^ 2 = x ^ (2 * α - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    ring_nf
  have hp2 : x ^ (2 * (α - 1 / 2) - 2) = x ^ (2 * α - 3) := by ring_nf
  rw [hp1, hp2]
  ring

/-- If $\nu^2 \le \frac{1}{4\gamma^2}$ and $\alpha \ge \frac{1}{2}$, then
$v(F_{\alpha,\beta,\gamma,\nu})(x) > 0$ for every $x > 0$ and every nontrivial cylinder function $C$
of order $\nu$. -/
theorem laguerreDet_compositeCylinder_pos_of_sq_le {ν : ℝ} {C : ℝ → ℝ}
    (hC_sol : IsCylinderFunction ν C) (hC : ∃ u > 0, C u ≠ 0)
    {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hν : ν ^ 2 ≤ 1 / (4 * γ ^ 2)) (hα : 1 / 2 ≤ α) :
    ∀ x > 0, 0 < laguerreDet (compositeCylinder C α β γ) x := by
  have hle_half : γ ^ 2 * ν ^ 2 + 1 / 4 ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hν (sq_nonneg γ)
    have hcancel : γ ^ 2 * (1 / (4 * γ ^ 2)) = 1 / 4 := by
      field_simp [hγ.ne']
    linarith
  intro x hx
  have hhalf_pos := laguerreDet_compositeCylinder_pos_of_le hC_sol hC hβ hγ hle_half x hx
  rw [laguerreDet_compositeCylinder_eq_of_half hC_sol hβ hx]
  have hterm1 : 0 < x ^ (2 * α - 1) * laguerreDet (compositeCylinder C (1 / 2) β γ) x :=
    mul_pos (Real.rpow_pos_of_pos hx _) hhalf_pos
  have hterm2 : 0 ≤ (α - 1 / 2) * x ^ (2 * α - 3) * (compositeCylinder C (1 / 2) β γ x) ^ 2 := by
    have ha : 0 ≤ α - 1 / 2 := sub_nonneg.mpr hα
    have hp : 0 ≤ x ^ (2 * α - 3) := (Real.rpow_pos_of_pos hx _).le
    positivity
  linarith

/-! ### Monotonicity classification of $v(F_{1/2,\beta,\gamma,\nu})$ -/

/-- Turning point
$x_1 = \bigl(-\frac{\gamma^2 \nu^2 - 1/4}{\beta^2 \gamma^2 (\gamma - 1)}\bigr)^{1/(2\gamma)}$
for the monotonicity of $v(F_{1/2,\beta,\gamma,\nu})$. -/
noncomputable def cylinderTurningPoint (β γ ν : ℝ) : ℝ :=
  (-(γ ^ 2 * ν ^ 2 - 1 / 4) / (β ^ 2 * γ ^ 2 * (γ - 1))) ^ (1 / (2 * γ))

/-- Definitional unfolding of `cylinderTurningPoint`. -/
lemma cylinderTurningPoint_def (β γ ν : ℝ) :
    cylinderTurningPoint β γ ν =
      (-(γ ^ 2 * ν ^ 2 - 1 / 4) / (β ^ 2 * γ ^ 2 * (γ - 1))) ^ (1 / (2 * γ)) :=
  rfl

private lemma cylinderTurningPoint_pos_of_neg_pos {β γ ν : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hν : γ ^ 2 * ν ^ 2 - 1 / 4 < 0) (hγ1 : 0 < γ - 1) :
    0 < cylinderTurningPoint β γ ν := by
  rw [cylinderTurningPoint_def]
  exact Real.rpow_pos_of_pos (div_pos (neg_pos.mpr hν) (by positivity)) _

private lemma cylinderTurningPoint_pos_of_pos_neg {β γ ν : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hν : 0 < γ ^ 2 * ν ^ 2 - 1 / 4) (hγ1 : γ - 1 < 0) :
    0 < cylinderTurningPoint β γ ν := by
  rw [cylinderTurningPoint_def]
  have hnum : -(γ ^ 2 * ν ^ 2 - 1 / 4) < 0 := by linarith
  have hden : β ^ 2 * γ ^ 2 * (γ - 1) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hγ1
  exact Real.rpow_pos_of_pos (div_pos_of_neg_of_neg hnum hden) _

private lemma cylinderTurningPoint_rpow_two_mul {β γ ν : ℝ} (hγ : 0 < γ)
    (hpos : 0 < -(γ ^ 2 * ν ^ 2 - 1 / 4) / (β ^ 2 * γ ^ 2 * (γ - 1))) :
    cylinderTurningPoint β γ ν ^ (2 * γ) =
      -(γ ^ 2 * ν ^ 2 - 1 / 4) / (β ^ 2 * γ ^ 2 * (γ - 1)) := by
  rw [cylinderTurningPoint_def, ← Real.rpow_mul hpos.le,
    one_div_mul_cancel (by positivity), Real.rpow_one]

private lemma isLinearSecondOrderSolOn_compositeCylinder_half {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {β γ : ℝ} (hβ : 0 < β) :
    IsLinearSecondOrderSolOn 0 (compositeCylinderQ (1 / 2) β γ ν) (Ioi 0)
      (compositeCylinder C (1 / 2) β γ) := by
  have hsol := isLinearSecondOrderSolOn_compositeCylinder (α := 1 / 2) (γ := γ) hC hβ
  have hp0 : compositeCylinderP (1 / 2) = 0 := funext compositeCylinderP_half
  rwa [hp0] at hsol

private lemma deriv_compositeCylinderQ_half_pos_of_nonneg {β γ ν : ℝ} (hγ : 0 < γ)
    (hν : 0 ≤ γ ^ 2 * ν ^ 2 - 1 / 4) (hγ1 : 0 ≤ γ - 1) {x : ℝ} (hx : 0 < x) :
    0 ≤ deriv (compositeCylinderQ (1 / 2) β γ ν) x := by
  rw [(hasDerivAt_compositeCylinderQ_half β γ ν hx).deriv]
  have hpow : 0 ≤ β ^ 2 * γ ^ 2 * (γ - 1) * x ^ (2 * γ) := by positivity
  exact div_nonneg (by linarith) (pow_nonneg hx.le 3)

private lemma deriv_compositeCylinderQ_half_nonpos {β γ ν : ℝ} (hγ : 0 < γ)
    (hν : γ ^ 2 * ν ^ 2 - 1 / 4 ≤ 0) (hγ1 : γ - 1 ≤ 0) {x : ℝ} (hx : 0 < x) :
    deriv (compositeCylinderQ (1 / 2) β γ ν) x ≤ 0 := by
  rw [(hasDerivAt_compositeCylinderQ_half β γ ν hx).deriv]
  have hpow : β ^ 2 * γ ^ 2 * (γ - 1) * x ^ (2 * γ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hγ1)
      (Real.rpow_nonneg hx.le _)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hx.le 3)

private lemma deriv_compositeCylinderQ_half_pos_of_Ioo_neg {β γ ν : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hν : 0 < γ ^ 2 * ν ^ 2 - 1 / 4) (hγ1 : γ - 1 < 0)
    {x : ℝ} (hx : x ∈ Ioo 0 (cylinderTurningPoint β γ ν)) :
    0 < deriv (compositeCylinderQ (1 / 2) β γ ν) x := by
  rw [(hasDerivAt_compositeCylinderQ_half β γ ν hx.1).deriv]
  have hr : 0 < -(γ ^ 2 * ν ^ 2 - 1 / 4) / (β ^ 2 * γ ^ 2 * (γ - 1)) :=
    div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg (by positivity) hγ1)
  have hlt : x ^ (2 * γ) < cylinderTurningPoint β γ ν ^ (2 * γ) :=
    Real.rpow_lt_rpow hx.1.le hx.2 (by positivity)
  rw [cylinderTurningPoint_rpow_two_mul hγ hr] at hlt
  have hmul := mul_lt_mul_of_neg_left hlt
    (mul_neg_of_pos_of_neg (by positivity : 0 < β ^ 2 * γ ^ 2) hγ1)
  have hden : β ^ 2 * γ ^ 2 * (γ - 1) ≠ 0 :=
    mul_ne_zero (by positivity) hγ1.ne
  rw [mul_div_cancel₀ _ hden] at hmul
  exact div_pos (by linarith) (pow_pos hx.1 3)

private lemma deriv_compositeCylinderQ_half_neg_of_Ioi_neg {β γ ν : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hν : 0 < γ ^ 2 * ν ^ 2 - 1 / 4) (hγ1 : γ - 1 < 0)
    {x : ℝ} (hx : x ∈ Ioi (cylinderTurningPoint β γ ν)) :
    deriv (compositeCylinderQ (1 / 2) β γ ν) x < 0 := by
  rw [(hasDerivAt_compositeCylinderQ_half β γ ν
    ((cylinderTurningPoint_pos_of_pos_neg hβ hγ hν hγ1).trans hx)).deriv]
  have hr : 0 < -(γ ^ 2 * ν ^ 2 - 1 / 4) / (β ^ 2 * γ ^ 2 * (γ - 1)) :=
    div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg (by positivity) hγ1)
  have hlt : cylinderTurningPoint β γ ν ^ (2 * γ) < x ^ (2 * γ) :=
    Real.rpow_lt_rpow (cylinderTurningPoint_pos_of_pos_neg hβ hγ hν hγ1).le hx (by positivity)
  rw [cylinderTurningPoint_rpow_two_mul hγ hr] at hlt
  have hmul := mul_lt_mul_of_neg_left hlt
    (mul_neg_of_pos_of_neg (by positivity : 0 < β ^ 2 * γ ^ 2) hγ1)
  have hden : β ^ 2 * γ ^ 2 * (γ - 1) ≠ 0 :=
    mul_ne_zero (by positivity) hγ1.ne
  rw [mul_div_cancel₀ _ hden] at hmul
  exact div_neg_of_neg_of_pos (by linarith)
    (pow_pos ((cylinderTurningPoint_pos_of_pos_neg hβ hγ hν hγ1).trans hx) 3)

private lemma monotoneOn_q_half_of_deriv_nonneg {β γ ν : ℝ} {t : Set ℝ}
    (ht_conv : Convex ℝ t) (hts : t ⊆ Ioi 0)
    (hderiv : ∀ x ∈ interior t, 0 ≤ deriv (compositeCylinderQ (1 / 2) β γ ν) x) :
    MonotoneOn (compositeCylinderQ (1 / 2) β γ ν) t := by
  refine monotoneOn_of_deriv_nonneg ht_conv
    ((contDiffOn_compositeCylinderQ (1 / 2) β γ ν).continuousOn.mono hts)
    (fun x hx ↦ ((hasDerivAt_compositeCylinderQ_half β γ ν
      (hts (interior_subset hx))).differentiableAt.differentiableWithinAt))
    hderiv

private lemma antitoneOn_q_half_of_deriv_nonpos {β γ ν : ℝ} {t : Set ℝ}
    (ht_conv : Convex ℝ t) (hts : t ⊆ Ioi 0)
    (hderiv : ∀ x ∈ interior t, deriv (compositeCylinderQ (1 / 2) β γ ν) x ≤ 0) :
    AntitoneOn (compositeCylinderQ (1 / 2) β γ ν) t := by
  refine antitoneOn_of_deriv_nonpos ht_conv
    ((contDiffOn_compositeCylinderQ (1 / 2) β γ ν).continuousOn.mono hts)
    (fun x hx ↦ ((hasDerivAt_compositeCylinderQ_half β γ ν
      (hts (interior_subset hx))).differentiableAt.differentiableWithinAt))
    hderiv

/-- Part (i) of the monotonicity classification for $v(F_{1/2,\beta,\gamma,\nu})$: if
$\gamma^2 \nu^2 - \frac{1}{4} \ge 0$ and $\gamma - 1 \ge 0$, then
$v(F_{1/2,\beta,\gamma,\nu})$ is monotone increasing on $(0, \infty)$. -/
theorem monotoneOn_laguerreDet_compositeCylinder_half {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hν : 0 ≤ γ ^ 2 * ν ^ 2 - 1 / 4) (hγ1 : 0 ≤ γ - 1) :
    MonotoneOn (laguerreDet (compositeCylinder C (1 / 2) β γ)) (Ioi 0) :=
  monotoneOn_laguerreDet_of_monotoneOn isOpen_Ioi
    (contDiffOn_compositeCylinderQ (1 / 2) β γ ν)
    (isLinearSecondOrderSolOn_compositeCylinder_half hC hβ)
    (convex_Ioi 0) Subset.rfl
    (monotoneOn_q_half_of_deriv_nonneg (convex_Ioi 0) Subset.rfl fun _ hx ↦
      deriv_compositeCylinderQ_half_pos_of_nonneg hγ hν hγ1 (interior_subset hx))

/-- Part (ii) of the monotonicity classification for $v(F_{1/2,\beta,\gamma,\nu})$: if
$\gamma^2 \nu^2 - \frac{1}{4} \le 0$ and $\gamma - 1 \le 0$, then
$v(F_{1/2,\beta,\gamma,\nu})$ is monotone decreasing on $(0, \infty)$. -/
theorem antitoneOn_laguerreDet_compositeCylinder_half {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hν : γ ^ 2 * ν ^ 2 - 1 / 4 ≤ 0) (hγ1 : γ - 1 ≤ 0) :
    AntitoneOn (laguerreDet (compositeCylinder C (1 / 2) β γ)) (Ioi 0) :=
  antitoneOn_laguerreDet_of_antitoneOn isOpen_Ioi
    (contDiffOn_compositeCylinderQ (1 / 2) β γ ν)
    (isLinearSecondOrderSolOn_compositeCylinder_half hC hβ)
    (convex_Ioi 0) Subset.rfl
    (antitoneOn_q_half_of_deriv_nonpos (convex_Ioi 0) Subset.rfl fun _ hx ↦
      deriv_compositeCylinderQ_half_nonpos hγ hν hγ1 (interior_subset hx))

/-- Part (iii) of the monotonicity classification for $v(F_{1/2,\beta,\gamma,\nu})$: if
$\gamma^2 \nu^2 - \frac{1}{4} < 0$ and $\gamma - 1 > 0$, then
$v(F_{1/2,\beta,\gamma,\nu})$ is monotone decreasing on $(0, x_1)$ and monotone increasing on
$(x_1, \infty)$ for $x_1 = \mathrm{cylinderTurningPoint}(\beta, \gamma, \nu)$. -/
theorem antitoneOn_and_monotoneOn_laguerreDet_compositeCylinder_half {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hν : γ ^ 2 * ν ^ 2 - 1 / 4 < 0) (hγ1 : 0 < γ - 1) :
    AntitoneOn (laguerreDet (compositeCylinder C (1 / 2) β γ))
        (Ioo 0 (cylinderTurningPoint β γ ν)) ∧
      MonotoneOn (laguerreDet (compositeCylinder C (1 / 2) β γ))
        (Ioi (cylinderTurningPoint β γ ν)) := by
  have hx₁ : 0 < cylinderTurningPoint β γ ν :=
    cylinderTurningPoint_pos_of_neg_pos hβ hγ hν hγ1
  have hr : 0 < -(γ ^ 2 * ν ^ 2 - 1 / 4) / (β ^ 2 * γ ^ 2 * (γ - 1)) :=
    div_pos (neg_pos.mpr hν) (by positivity)
  have hden : β ^ 2 * γ ^ 2 * (γ - 1) ≠ 0 := mul_ne_zero (by positivity) hγ1.ne'
  refine ⟨?_, ?_⟩
  · refine antitoneOn_laguerreDet_of_antitoneOn isOpen_Ioi
      (contDiffOn_compositeCylinderQ (1 / 2) β γ ν)
      (isLinearSecondOrderSolOn_compositeCylinder_half hC hβ)
      (convex_Ioo 0 (cylinderTurningPoint β γ ν)) Ioo_subset_Ioi_self
      (antitoneOn_q_half_of_deriv_nonpos (convex_Ioo 0 (cylinderTurningPoint β γ ν))
        Ioo_subset_Ioi_self fun x hx ↦ ?_)
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_compositeCylinderQ_half β γ ν hx.1).deriv]
    have hlt : x ^ (2 * γ) < cylinderTurningPoint β γ ν ^ (2 * γ) :=
      Real.rpow_lt_rpow hx.1.le hx.2 (by positivity)
    rw [cylinderTurningPoint_rpow_two_mul hγ hr] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < β ^ 2 * γ ^ 2 * (γ - 1))
    rw [mul_div_cancel₀ _ hden] at hmul
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hx.1.le 3)
  · refine monotoneOn_laguerreDet_of_monotoneOn isOpen_Ioi
      (contDiffOn_compositeCylinderQ (1 / 2) β γ ν)
      (isLinearSecondOrderSolOn_compositeCylinder_half hC hβ)
      (convex_Ioi (cylinderTurningPoint β γ ν)) (fun _ hx ↦ hx₁.trans hx)
      (monotoneOn_q_half_of_deriv_nonneg (convex_Ioi (cylinderTurningPoint β γ ν))
        (fun _ hx ↦ hx₁.trans hx) fun x hx ↦ ?_)
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := hx₁.trans hx
    rw [(hasDerivAt_compositeCylinderQ_half β γ ν hx0).deriv]
    have hlt : cylinderTurningPoint β γ ν ^ (2 * γ) < x ^ (2 * γ) :=
      Real.rpow_lt_rpow hx₁.le hx (by positivity)
    rw [cylinderTurningPoint_rpow_two_mul hγ hr] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < β ^ 2 * γ ^ 2 * (γ - 1))
    rw [mul_div_cancel₀ _ hden] at hmul
    exact div_nonneg (by linarith) (pow_nonneg hx0.le 3)

/-- Monotonicity of $v(F_{1/2,\beta,\gamma,\nu})$ on $(0, x_1]$ in case (iv) when
$\gamma^2 \nu^2 - \frac{1}{4} > 0$ and $\gamma - 1 < 0$. -/
theorem monotoneOn_laguerreDet_compositeCylinder_half_Ioc {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hν : 0 < γ ^ 2 * ν ^ 2 - 1 / 4) (hγ1 : γ - 1 < 0) :
    MonotoneOn (laguerreDet (compositeCylinder C (1 / 2) β γ))
      (Ioc 0 (cylinderTurningPoint β γ ν)) := by
  refine monotoneOn_laguerreDet_of_monotoneOn isOpen_Ioi
    (contDiffOn_compositeCylinderQ (1 / 2) β γ ν)
    (isLinearSecondOrderSolOn_compositeCylinder_half hC hβ)
    (convex_Ioc 0 (cylinderTurningPoint β γ ν)) Ioc_subset_Ioi_self
    (monotoneOn_q_half_of_deriv_nonneg (convex_Ioc 0 (cylinderTurningPoint β γ ν))
      Ioc_subset_Ioi_self fun x hx ↦ ?_)
  rw [interior_Ioc] at hx
  exact (deriv_compositeCylinderQ_half_pos_of_Ioo_neg hβ hγ hν hγ1 hx).le

/-- Antitonicity of $v(F_{1/2,\beta,\gamma,\nu})$ on $[x_1, \infty)$ in case (iv) when
$\gamma^2 \nu^2 - \frac{1}{4} > 0$ and $\gamma - 1 < 0$. -/
theorem antitoneOn_laguerreDet_compositeCylinder_half_Ici {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hν : 0 < γ ^ 2 * ν ^ 2 - 1 / 4) (hγ1 : γ - 1 < 0) :
    AntitoneOn (laguerreDet (compositeCylinder C (1 / 2) β γ))
      (Ici (cylinderTurningPoint β γ ν)) := by
  have hx₁ : 0 < cylinderTurningPoint β γ ν :=
    cylinderTurningPoint_pos_of_pos_neg hβ hγ hν hγ1
  refine antitoneOn_laguerreDet_of_antitoneOn isOpen_Ioi
    (contDiffOn_compositeCylinderQ (1 / 2) β γ ν)
    (isLinearSecondOrderSolOn_compositeCylinder_half hC hβ)
    (convex_Ici (cylinderTurningPoint β γ ν)) (fun _ hx ↦ hx₁.trans_le hx)
    (antitoneOn_q_half_of_deriv_nonpos (convex_Ici (cylinderTurningPoint β γ ν))
      (fun _ hx ↦ hx₁.trans_le hx) fun x hx ↦ ?_)
  rw [interior_Ici] at hx
  exact (deriv_compositeCylinderQ_half_neg_of_Ioi_neg hβ hγ hν hγ1 hx).le

/-- Part (iv) of the monotonicity classification for $v(F_{1/2,\beta,\gamma,\nu})$: if
$\gamma^2 \nu^2 - \frac{1}{4} > 0$ and $\gamma - 1 < 0$, then
$v(F_{1/2,\beta,\gamma,\nu})$ is monotone increasing on $(0, x_1)$ and monotone decreasing on
$(x_1, \infty)$ for $x_1 = \mathrm{cylinderTurningPoint}(\beta, \gamma, \nu)$. -/
theorem monotoneOn_and_antitoneOn_laguerreDet_compositeCylinder_half {ν : ℝ} {C : ℝ → ℝ}
    (hC : IsCylinderFunction ν C) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hν : 0 < γ ^ 2 * ν ^ 2 - 1 / 4) (hγ1 : γ - 1 < 0) :
    MonotoneOn (laguerreDet (compositeCylinder C (1 / 2) β γ))
        (Ioo 0 (cylinderTurningPoint β γ ν)) ∧
      AntitoneOn (laguerreDet (compositeCylinder C (1 / 2) β γ))
        (Ioi (cylinderTurningPoint β γ ν)) :=
  ⟨(monotoneOn_laguerreDet_compositeCylinder_half_Ioc hC hβ hγ hν hγ1).mono Ioo_subset_Ioc_self,
   (antitoneOn_laguerreDet_compositeCylinder_half_Ici hC hβ hγ hν hγ1).mono Ioi_subset_Ici_self⟩

/-! ### Boundary-limit positivity criterion and counterexample at $\alpha = 1$ -/

private lemma laguerreDet_half_pos_of_monotoneOn_Ioc_of_tendsto_zero
    {ν : ℝ} {C : ℝ → ℝ} (hC_sol : IsCylinderFunction ν C) (hC : ∃ u > 0, C u ≠ 0)
    {β γ b : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hmono : MonotoneOn (laguerreDet (compositeCylinder C (1 / 2) β γ)) (Ioc 0 b))
    (hq_pos : ∀ y ∈ Ioo 0 b, 0 < deriv (compositeCylinderQ (1 / 2) β γ ν) y)
    (hlim : Tendsto (laguerreDet (compositeCylinder C (1 / 2) β γ)) (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Ioc 0 b, 0 < laguerreDet (compositeCylinder C (1 / 2) β γ) x := by
  let F := compositeCylinder C (1 / 2) β γ
  let q := compositeCylinderQ (1 / 2) β γ ν
  have hF_sol : IsLinearSecondOrderSolOn 0 q (Ioi 0) F :=
    isLinearSecondOrderSolOn_compositeCylinder_half hC_sol hβ
  have hq_c1 : ContDiffOn ℝ 1 q (Ioi 0) := contDiffOn_compositeCylinderQ (1 / 2) β γ ν
  have hF_ne : ∃ u ∈ Ioi 0, F u ≠ 0 :=
    (exists_pos_compositeCylinder_ne_zero_iff hβ hγ).mpr hC
  have hnonneg : ∀ x ∈ Ioc 0 b, 0 ≤ laguerreDet F x := by
    intro x hx
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact hmono ⟨hy.1, hy.2.le.trans hx.2⟩ hx hy.2.le
  intro x hx
  rcases (hnonneg x hx).lt_or_eq with hpos | heq0
  · exact hpos
  · exfalso
    have hzero_Ioo : ∀ y ∈ Ioo 0 x, laguerreDet F y = 0 := by
      intro y hy
      have hy_mem : y ∈ Ioc 0 b := ⟨hy.1, hy.2.le.trans hx.2⟩
      exact le_antisymm (heq0 ▸ hmono hy_mem hx hy.2.le) (hnonneg y hy_mem)
    let y₀ : ℝ := x / 2
    have hy₀ : y₀ ∈ Ioo 0 x := ⟨half_pos hx.1, half_lt_self hx.1⟩
    have hF_zero_Ioo : ∀ y ∈ Ioo 0 x, F y = 0 := by
      intro y hy
      have hev : laguerreDet F =ᶠ[𝓝 y] (0 : ℝ → ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact hzero_Ioo z hz
      have hd0 : deriv (laguerreDet F) y = 0 := by
        simpa using hev.deriv_eq
      rw [deriv_laguerreDet_of_zero_drift isOpen_Ioi hq_c1 hF_sol hy.1] at hd0
      have hqy := hq_pos y ⟨hy.1, hy.2.trans_le hx.2⟩
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hd0).resolve_left hqy.ne')
    have hF_ev0 : F =ᶠ[𝓝 y₀] (0 : ℝ → ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy₀] with y hy
      exact hF_zero_Ioo y hy
    have hFy₀ : F y₀ = 0 := hF_ev0.eq_of_nhds
    have hdFy₀ : deriv F y₀ = 0 := by
      simpa using hF_ev0.deriv_eq
    obtain ⟨u, hu, hFu⟩ := hF_ne
    exact hFu (eq_zero_on_of_isLinearSecondOrderSolOn isOpen_Ioi (convex_Ioi 0)
      continuousOn_const hq_c1.continuousOn hF_sol hy₀.1 hFy₀ hdFy₀ u hu)

/-- If $\nu^2 > \frac{1}{4\gamma^2}$, $\alpha \ge \frac{1}{2}$, $C$ is a nontrivial cylinder
function of order $\nu$, and $\lim_{x \to 0^+} v(F_{1/2,\beta,\gamma,\nu})(x) = 0$, then
$v(F_{\alpha,\beta,\gamma,\nu})(x) > 0$ for all $x > 0$. -/
theorem laguerreDet_compositeCylinder_pos_of_tendsto_half {ν : ℝ} {C : ℝ → ℝ}
    (hC_sol : IsCylinderFunction ν C) (hC : ∃ u > 0, C u ≠ 0)
    {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hν : 1 / (4 * γ ^ 2) < ν ^ 2) (hα : 1 / 2 ≤ α)
    (hlim : Tendsto (laguerreDet (compositeCylinder C (1 / 2) β γ)) (𝓝[>] 0) (𝓝 0)) :
    ∀ x > 0, 0 < laguerreDet (compositeCylinder C α β γ) x := by
  have hν_gt : 0 < γ ^ 2 * ν ^ 2 - 1 / 4 := by
    have hmul := mul_lt_mul_of_pos_left hν (sq_pos_of_pos hγ)
    have hcancel : γ ^ 2 * (1 / (4 * γ ^ 2)) = 1 / 4 := by
      field_simp [hγ.ne']
    linarith
  have hhalf_pos : ∀ x > 0, 0 < laguerreDet (compositeCylinder C (1 / 2) β γ) x := by
    rcases le_or_gt 1 γ with hγ_ge | hγ_lt
    · have hγ1 : 0 ≤ γ - 1 := sub_nonneg.mpr hγ_ge
      have hmono_all := monotoneOn_laguerreDet_compositeCylinder_half hC_sol hβ hγ hν_gt.le hγ1
      intro x hx
      refine laguerreDet_half_pos_of_monotoneOn_Ioc_of_tendsto_zero hC_sol hC hβ hγ
        (hmono_all.mono Ioc_subset_Ioi_self) (fun y hy ↦ ?_) hlim x ⟨hx, le_rfl⟩
      rw [(hasDerivAt_compositeCylinderQ_half β γ ν hy.1).deriv]
      have hpow : 0 ≤ β ^ 2 * γ ^ 2 * (γ - 1) * y ^ (2 * γ) := by
        exact mul_nonneg (mul_nonneg (by positivity) hγ1) (Real.rpow_nonneg hy.1.le _)
      exact div_pos (by linarith) (pow_pos hy.1 3)
    · have hγ1 : γ - 1 < 0 := sub_neg.mpr hγ_lt
      let x₁ := cylinderTurningPoint β γ ν
      have hmono := monotoneOn_laguerreDet_compositeCylinder_half_Ioc hC_sol hβ hγ hν_gt hγ1
      have hanti := antitoneOn_laguerreDet_compositeCylinder_half_Ici hC_sol hβ hγ hν_gt hγ1
      have hIoc : ∀ x ∈ Ioc 0 x₁, 0 < laguerreDet (compositeCylinder C (1 / 2) β γ) x :=
        laguerreDet_half_pos_of_monotoneOn_Ioc_of_tendsto_zero hC_sol hC hβ hγ hmono
          (fun y hy ↦ deriv_compositeCylinderQ_half_pos_of_Ioo_neg hβ hγ hν_gt hγ1 hy) hlim
      have hhalf_lt : (1 / 2 : ℝ) < γ ^ 2 * ν ^ 2 + 1 / 4 := by linarith
      let x₀ : ℝ := ((1 / 4 + γ ^ 2 * ν ^ 2 - 1 / 2) / (β ^ 2 * γ ^ 2)) ^ (1 / (2 * γ))
      intro x hx
      rcases le_or_gt x x₁ with hle | hgt
      · exact hIoc x ⟨hx, hle⟩
      · let y : ℝ := max x x₀ + 1
        have hxy : x ≤ y := le_trans (le_max_left x x₀) (by linarith)
        have hx₀y : x₀ < y := lt_of_le_of_lt (le_max_right x x₀) (by linarith)
        have hy_pos : 0 < laguerreDet (compositeCylinder C (1 / 2) β γ) y :=
          laguerreDet_compositeCylinder_pos_of_gt hC_sol hC hβ hγ hhalf_lt y hx₀y
        exact hy_pos.trans_le (hanti hgt.le (hgt.le.trans hxy) hxy)
  intro x hx
  rw [laguerreDet_compositeCylinder_eq_of_half hC_sol hβ hx]
  have hterm1 : 0 < x ^ (2 * α - 1) * laguerreDet (compositeCylinder C (1 / 2) β γ) x :=
    mul_pos (Real.rpow_pos_of_pos hx _) (hhalf_pos x hx)
  have hterm2 : 0 ≤ (α - 1 / 2) * x ^ (2 * α - 3) * (compositeCylinder C (1 / 2) β γ x) ^ 2 := by
    have ha : 0 ≤ α - 1 / 2 := sub_nonneg.mpr hα
    have hp : 0 ≤ x ^ (2 * α - 3) := (Real.rpow_pos_of_pos hx _).le
    positivity
  linarith

private lemma compositeCylinder_besselJ_neg_one_half_one_eq_on :
    EqOn (compositeCylinder (Real.besselJ (-1 / 2)) 1 1 2)
      (fun t ↦ Real.sqrt (2 / Real.pi) * Real.cos (t ^ 2)) (Ioi 0) := by
  intro x (hx : 0 < x)
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  rw [compositeCylinder_def, Real.rpow_one, one_mul,
    show x ^ (2 : ℝ) = x ^ 2 by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
    Real.besselJ_neg_one_half hx2]
  have hsqrt : Real.sqrt (2 / (Real.pi * x ^ 2)) = Real.sqrt (2 / Real.pi) / x := by
    rw [show 2 / (Real.pi * x ^ 2) = (2 / Real.pi) / x ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
  rw [hsqrt]
  field_simp [hx.ne']

private lemma laguerreDet_cos_sq (x : ℝ) :
    laguerreDet (fun t ↦ Real.cos (t ^ 2)) x = 4 * x ^ 2 + Real.sin (2 * x ^ 2) := by
  have hd1_fn : ∀ y : ℝ, HasDerivAt (fun t ↦ Real.cos (t ^ 2)) (-2 * y * Real.sin (y ^ 2)) y := by
    intro y
    refine ((hasDerivAt_pow 2 y).cos).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hd1_fun : deriv (fun t ↦ Real.cos (t ^ 2)) = fun y ↦ -2 * y * Real.sin (y ^ 2) :=
    funext fun y ↦ (hd1_fn y).deriv
  have hd2 : HasDerivAt (fun y ↦ -2 * y * Real.sin (y ^ 2))
      (-2 * Real.sin (x ^ 2) - 4 * x ^ 2 * Real.cos (x ^ 2)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) x := by
      simpa using (hasDerivAt_id' x).const_mul (-2)
    have hsin : HasDerivAt (fun y ↦ Real.sin (y ^ 2)) (2 * x * Real.cos (x ^ 2)) x := by
      refine ((hasDerivAt_pow 2 x).sin).congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    refine (hlin.mul hsin).congr_deriv ?_
    ring
  rw [laguerreDet_def, (hd1_fn x).deriv, hd1_fun, hd2.deriv]
  have hcos_sq := Real.cos_sq_add_sin_sq (x ^ 2)
  have hsin2 := Real.sin_two_mul (x ^ 2)
  linear_combination 4 * x ^ 2 * hcos_sq - hsin2

private lemma laguerreDet_compositeCylinder_besselJ_neg_one_half_one {x : ℝ} (hx : 0 < x) :
    laguerreDet (compositeCylinder (Real.besselJ (-1 / 2)) 1 1 2) x =
      (2 / Real.pi) * (4 * x ^ 2 + Real.sin (2 * x ^ 2)) := by
  rw [compositeCylinder_besselJ_neg_one_half_one_eq_on.laguerreDet_eq isOpen_Ioi hx,
    laguerreDet_const_mul, Real.sq_sqrt (by positivity), laguerreDet_cos_sq]

/-- Counterexample showing that $\lim_{x \to 0^+} v(F_{1,\beta,\gamma,\nu})(x) = 0$ does not
imply positivity of $v(F_{\alpha,\beta,\gamma,\nu})$ on $(0, \infty)$: for $C = J_{-1/2}$,
$\alpha = 1/2$, $\beta = 1$, $\gamma = 2$, and $\nu = -1/2$, all standing hypotheses and
$\lim_{x \to 0^+} v(F_{1,1,2,-1/2})(x) = 0$ hold while $v(F_{1/2,1,2,-1/2})$ takes negative
values on $(0, \infty)$. -/
theorem counterexample_corollary_compositeCylinder_one :
    0 < (1 : ℝ) ∧
      0 < (2 : ℝ) ∧
      (∀ k : ℕ, (-1 / 2 : ℝ) + 1 ≠ -(k : ℝ)) ∧
      IsCylinderFunction (-1 / 2) (Real.besselJ (-1 / 2)) ∧
      (∃ u > 0, Real.besselJ (-1 / 2) u ≠ 0) ∧
      1 / (4 * (2 : ℝ) ^ 2) < (-1 / 2 : ℝ) ^ 2 ∧
      (1 / 2 : ℝ) ≤ 1 / 2 ∧
      Tendsto (laguerreDet (compositeCylinder (Real.besselJ (-1 / 2)) 1 1 2)) (𝓝[>] 0) (𝓝 0) ∧
      ∃ x > 0, laguerreDet (compositeCylinder (Real.besselJ (-1 / 2)) (1 / 2) 1 2) x < 0 := by
  refine ⟨by norm_num, by norm_num, fun k hk ↦ ?_, isCylinderFunction_besselJ (-1 / 2),
    exists_pos_besselJ_ne_zero (-1 / 2), by norm_num, le_rfl, ?_, ?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) k]
  · have hcont : Continuous (fun t : ℝ ↦ (2 / Real.pi) * (4 * t ^ 2 + Real.sin (2 * t ^ 2))) :=
      continuous_const.mul ((continuous_const.mul (continuous_pow 2)).add
        (Real.continuous_sin.comp (continuous_const.mul (continuous_pow 2))))
    have h0 : (2 / Real.pi) * (4 * (0 : ℝ) ^ 2 + Real.sin (2 * (0 : ℝ) ^ 2)) = 0 := by simp
    have hlim_rhs : Tendsto (fun t : ℝ ↦ (2 / Real.pi) * (4 * t ^ 2 + Real.sin (2 * t ^ 2)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [h0] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim_rhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (laguerreDet_compositeCylinder_besselJ_neg_one_half_one hx).symm
  · refine ⟨1 / 4, by norm_num, ?_⟩
    have hx : (0 : ℝ) < 1 / 4 := by norm_num
    have heq : EqOn (compositeCylinder (Real.besselJ (-1 / 2)) (1 / 2) 1 2)
        (fun t ↦ t ^ (-1 / 2 : ℝ) *
          compositeCylinder (Real.besselJ (-1 / 2)) 1 1 2 t) (Ioi 0) := by
      intro t ht
      dsimp only
      rw [compositeCylinder_def, compositeCylinder_def, ← mul_assoc, ← Real.rpow_add ht]
      norm_num
    have hcd1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) (1 / 4) :=
      Real.contDiffAt_rpow_const_of_ne hx.ne'
    have hcd2 : ContDiffAt ℝ 2 (compositeCylinder (Real.besselJ (-1 / 2)) 1 1 2) (1 / 4) :=
      (isLinearSecondOrderSolOn_compositeCylinder (isCylinderFunction_besselJ (-1 / 2))
        (by norm_num)).contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds hx)
    rw [heq.laguerreDet_eq isOpen_Ioi hx, laguerreDet_mul_of_contDiffAt hcd1 hcd2,
      laguerreDet_rpow (-1 / 2) hx, compositeCylinder_besselJ_neg_one_half_one_eq_on hx,
      laguerreDet_compositeCylinder_besselJ_neg_one_half_one hx]
    have hcos_gt : (1 / 2 : ℝ) < Real.cos ((1 / 4 : ℝ) ^ 2) := by
      rw [← Real.cos_pi_div_three]
      refine Real.strictAntiOn_cos ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_
      · linarith [Real.pi_gt_three]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_gt_three]
    have hcos_sq : (1 / 4 : ℝ) < Real.cos ((1 / 4 : ℝ) ^ 2) ^ 2 := by
      nlinarith [hcos_gt]
    have hsin_le : Real.sin (2 * (1 / 4 : ℝ) ^ 2) ≤ 1 := Real.sin_le_one _
    have hp1 : ((1 / 4 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    have hp2 : (1 / 4 : ℝ) ^ (2 * (-1 / 2 : ℝ) - 2) = 64 := by norm_num
    rw [hp1, hp2]
    have hpi : 0 < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]

end CompositeBessel

end
