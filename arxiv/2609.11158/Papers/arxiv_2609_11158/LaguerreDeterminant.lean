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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Laguerre Determinant Functional and Log-Concavity Preliminaries

This module develops under standard Lean axioms the foundational theory of the Laguerre
determinant functional
$$v(f)(x) = (f'(x))^2 - f''(x) f(x)$$
for real-valued functions of one real variable, its connection to logarithmic concavity and
convexity, its algebraic calculus under products and compositions, and its quadratic form and
positivity criteria for solutions of homogeneous linear second-order ordinary differential
equations $f'' + p f' + q f = 0$.

## Main declarations

* `CompositeBessel.laguerreDet`: the Laguerre determinant functional
  $v(f)(x) = (f'(x))^2 - f''(x) f(x)$, together with its $2 \times 2$ determinant representation
  `CompositeBessel.laguerreDet_eq_det`, scaling/sign `@[simp]` lemmas, and local congruence rules
  `Filter.EventuallyEq.laguerreDet_eq` and `Set.EqOn.laguerreDet_eq`.
* `CompositeBessel.deriv_deriv_log_eq_neg_laguerreDet_div_sq`,
  `CompositeBessel.concaveOn_log_iff_laguerreDet_nonneg`,
  `CompositeBessel.convexOn_log_iff_laguerreDet_nonpos`: second derivative of $\log \circ f$ and
  the equivalence between logarithmic concavity/convexity of a positive $C^2$ function on $(a, b)$
  and the sign of `laguerreDet f`.
* `CompositeBessel.strictConcaveOn_log_abs_of_laguerreDet_pos`,
  `CompositeBessel.concaveOn_log_abs_of_laguerreDet_pos`: strict logarithmic concavity of $|f|$ on
  any zero-free subinterval $(c, d) \subseteq (a, b)$ when $v(f) > 0$ on $(a, b)$.
* `CompositeBessel.laguerreDet_exp`, `CompositeBessel.laguerreDet_rpow`,
  `CompositeBessel.laguerreDet_rpow_pos`, `CompositeBessel.laguerreDet_rpow_nonneg`: evaluations
  $v(e^x) = 0$ and $v(x^\alpha) = \alpha x^{2\alpha - 2}$ on $(0, \infty)$.
* `CompositeBessel.laguerreDet_mul_of_contDiffAt`, `CompositeBessel.laguerreDet_mul_on`,
  `CompositeBessel.laguerreDet_mul_Ioo`, `CompositeBessel.laguerreDet_mul_nonneg_Ioo`,
  `CompositeBessel.laguerreDet_exp_mul`: product identity $v(fg) = v(f) g^2 + f^2 v(g)$ and its
  exponential specialization $v(e^x f) = e^{2x} v(f)$.
* `CompositeBessel.laguerreDet_comp_of_contDiffAt`,
  `CompositeBessel.laguerreDet_comp_fun_of_contDiffAt`: chain rule
  $v(f \circ \varphi)(x) = \varphi'(x)^2 v(f)(\varphi(x))
  - \varphi''(x) f'(\varphi(x)) f(\varphi(x))$.
* `CompositeBessel.IsLinearSecondOrderSolOn`,
  `CompositeBessel.eq_zero_on_of_isLinearSecondOrderSolOn`: $C^2$ solutions of
  $f'' + p f' + q f = 0$ and Cauchy zero-initial-value uniqueness on open convex domains.
* `CompositeBessel.laguerreDet_eq_of_isLinearSecondOrderSolOn`,
  `CompositeBessel.laguerreDet_eq_sq_add_of_isLinearSecondOrderSolOn`,
  `CompositeBessel.laguerreDet_pos_of_isLinearSecondOrderSolOn`,
  `CompositeBessel.laguerreDet_pos_on_Ioo_of_sub_quarter_sq_pos`: quadratic representation
  $v(f) = (f' + \tfrac{1}{2} p f)^2 + (q - \tfrac{1}{4} p^2) f^2$ and strict positivity of $v(f)$
  for nontrivial solutions where $q - \tfrac{1}{4} p^2 > 0$.

## Source correspondence

Corresponds to `ArticleKounchevRender2026Version___6__ARXIV.tex`
(`arXiv:2609.11158v1`, O. Kounchev and H. Render, *On the log-concavity of the composite Bessel
function $x^\alpha J_\nu(\beta x^\gamma)$*):

* Abstract and Section 1 (`eqdefv`): `CompositeBessel.laguerreDet`,
  `CompositeBessel.laguerreDet_eq_det`, `CompositeBessel.deriv_deriv_log_eq_neg_laguerreDet_div_sq`,
  `CompositeBessel.concaveOn_log_iff_laguerreDet_nonneg`,
  `CompositeBessel.convexOn_log_iff_laguerreDet_nonpos`,
  `CompositeBessel.strictConcaveOn_log_abs_of_laguerreDet_pos`,
  `CompositeBessel.concaveOn_log_abs_of_laguerreDet_pos`.
* Section 2 (`eqnupower`, `Prop0`, `eq1`, `Thmpositive2`):
  `CompositeBessel.laguerreDet_exp`, `CompositeBessel.laguerreDet_rpow`,
  `CompositeBessel.laguerreDet_rpow_pos`, `CompositeBessel.laguerreDet_rpow_nonneg`,
  `CompositeBessel.laguerreDet_mul_Ioo`, `CompositeBessel.laguerreDet_mul_nonneg_Ioo`,
  `CompositeBessel.laguerreDet_exp_mul`,
  `CompositeBessel.laguerreDet_eq_of_isLinearSecondOrderSolOn`,
  `CompositeBessel.laguerreDet_pos_on_Ioo_of_sub_quarter_sq_pos`.
* Section 5 (`eqcomposition`): `CompositeBessel.laguerreDet_comp_of_contDiffAt`.

## Formalization Notes

* In Section 2 (immediately following equation `eqnupower`), the prose states that
  $v(x^\alpha) > 0$ for all $\alpha \ge 0$ and $x > 0$. Since $v(x^\alpha) = \alpha x^{2\alpha-2}$,
  at $\alpha = 0$ the constant function $x^0 = 1$ satisfies $v(x^0)(x) = 0$
  (`CompositeBessel.laguerreDet_rpow_zero`); strict positivity holds for $\alpha > 0$
  (`CompositeBessel.laguerreDet_rpow_pos`), while $\alpha \ge 0$ yields nonnegativity
  (`CompositeBessel.laguerreDet_rpow_nonneg`).
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace CompositeBessel

/-! ### Laguerre determinant functional and algebraic API -/

/-- The Laguerre determinant functional $v(f)(x) = (f'(x))^2 - f''(x) f(x)$ of a function
$f : \mathbb{R} \to \mathbb{R}$ at $x \in \mathbb{R}$. -/
noncomputable def laguerreDet (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x ^ 2 - deriv (deriv f) x * f x

/-- Definitional unfolding of `laguerreDet`. -/
lemma laguerreDet_def (f : ℝ → ℝ) (x : ℝ) :
    laguerreDet f x = deriv f x ^ 2 - deriv (deriv f) x * f x :=
  rfl

/-- Representation of `laguerreDet f x` as the $2 \times 2$ determinant
$\det \begin{pmatrix} f'(x) & f''(x) \\ f(x) & f'(x) \end{pmatrix}$. -/
theorem laguerreDet_eq_det (f : ℝ → ℝ) (x : ℝ) :
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then deriv f x else deriv (deriv f) x)
      else (if j = 0 then f x else deriv f x)).det = laguerreDet f x := by
  simp [Matrix.det_fin_two, laguerreDet, sq]

@[simp, grind =]
theorem laguerreDet_zero (x : ℝ) : laguerreDet 0 x = 0 := by
  simp [laguerreDet]

@[simp]
theorem laguerreDet_const (c x : ℝ) : laguerreDet (fun _ ↦ c) x = 0 := by
  simp [laguerreDet]

@[simp]
theorem laguerreDet_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    laguerreDet (fun t ↦ c * f t) x = c ^ 2 * laguerreDet f x := by
  have h1 : deriv (fun t ↦ c * f t) = fun y ↦ c * deriv f y := by
    ext y
    exact deriv_const_mul_field c
  rw [laguerreDet_def, laguerreDet_def, h1, deriv_const_mul_field]
  ring

@[simp, grind =]
theorem laguerreDet_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    laguerreDet (c • f) x = c ^ 2 * laguerreDet f x :=
  laguerreDet_const_mul c f x

@[simp]
theorem laguerreDet_neg_fun (f : ℝ → ℝ) (x : ℝ) :
    laguerreDet (fun t ↦ -f t) x = laguerreDet f x := by
  have h := laguerreDet_const_mul (-1) f x
  simpa using h

@[simp, grind =]
theorem laguerreDet_neg (f : ℝ → ℝ) (x : ℝ) :
    laguerreDet (-f) x = laguerreDet f x :=
  laguerreDet_neg_fun f x

/-- If two functions agree on a neighborhood of $x$, their Laguerre determinants at $x$ coincide. -/
theorem _root_.Filter.EventuallyEq.laguerreDet_eq {f g : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) : laguerreDet f x = laguerreDet g x := by
  have hd : deriv f =ᶠ[𝓝 x] deriv g :=
    (eventually_eventuallyEq_nhds.mpr h).mono fun _ hy ↦ hy.deriv_eq
  rw [laguerreDet_def, laguerreDet_def, h.eq_of_nhds, h.deriv_eq, hd.deriv_eq]

/-- If two functions agree on an open set $s$ containing $x$, their Laguerre determinants at $x$
coincide. -/
theorem _root_.Set.EqOn.laguerreDet_eq {f g : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (h : EqOn f g s) (hx : x ∈ s) :
    laguerreDet f x = laguerreDet g x :=
  (h.eventuallyEq_of_mem (hs.mem_nhds hx)).laguerreDet_eq

/-! ### Logarithmic second derivative and log-concavity characterizations -/

private lemma differentiableAt_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt (by simp)

private lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x :=
  (hf.derivWithin (m := 1) (by decide)).differentiableAt (by simp)

/-- Pointwise formula $(\log f)''(x) = -v(f)(x) / f(x)^2$ for $f$ twice continuously differentiable
at $x$ with $f(x) > 0$. -/
theorem deriv_deriv_log_of_contDiffAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hx : 0 < f x) :
    deriv (deriv (fun t ↦ Real.log (f t))) x = -laguerreDet f x / (f x) ^ 2 := by
  have hev : deriv (fun t ↦ Real.log (f t)) =ᶠ[𝓝 x] fun y ↦ deriv f y / f y := by
    filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually (lt_mem_nhds hx)]
      with y hyf hypos
    exact ((differentiableAt_of_contDiffAt_two hyf).hasDerivAt.log hypos.ne').deriv
  have hd : HasDerivAt (fun y ↦ deriv f y / f y)
      ((deriv (deriv f) x * f x - deriv f x * deriv f x) / (f x) ^ 2) x :=
    (differentiableAt_deriv_of_contDiffAt_two hf).hasDerivAt.div
      (differentiableAt_of_contDiffAt_two hf).hasDerivAt hx.ne'
  rw [hev.deriv_eq, hd.deriv, laguerreDet_def]
  ring

/-- On any open set $s \subseteq \mathbb{R}$ where $f$ is $C^2$ and strictly positive,
$(\log f)''(x) = -v(f)(x) / f(x)^2$. -/
theorem deriv_deriv_log_eq_neg_laguerreDet_div_sq {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (hf_pos : ∀ y ∈ s, 0 < f y) (hx : x ∈ s) :
    deriv (deriv (fun t ↦ Real.log (f t))) x = -laguerreDet f x / (f x) ^ 2 :=
  deriv_deriv_log_of_contDiffAt (hf.contDiffAt (hs.mem_nhds hx)) (hf_pos x hx)

/-- Specialization of `deriv_deriv_log_eq_neg_laguerreDet_div_sq` to an open interval $(a, b)$. -/
theorem deriv_deriv_log_eq_neg_laguerreDet_div_sq_Ioo {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hf_pos : ∀ y ∈ Ioo a b, 0 < f y) (hx : x ∈ Ioo a b) :
    deriv (deriv (fun t ↦ Real.log (f t))) x = -laguerreDet f x / (f x) ^ 2 :=
  deriv_deriv_log_eq_neg_laguerreDet_div_sq isOpen_Ioo hf hf_pos hx

/-- On any open convex set $s \subseteq \mathbb{R}$, a strictly positive $C^2$ function $f$ has
concave logarithm on $s$ if and only if $v(f)(x) \ge 0$ for all $x \in s$. -/
theorem concaveOn_log_iff_laguerreDet_nonneg_of_isOpen {f : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hf : ContDiffOn ℝ 2 f s) (hf_pos : ∀ x ∈ s, 0 < f x) :
    ConcaveOn ℝ s (fun x ↦ Real.log (f x)) ↔ ∀ x ∈ s, 0 ≤ laguerreDet f x := by
  have hg_c2 : ∀ x ∈ s, ContDiffAt ℝ 2 (fun t ↦ Real.log (f t)) x := fun x hx ↦
    (hf.contDiffAt (hs_open.mem_nhds hx)).log (hf_pos x hx).ne'
  have hg_diff : ∀ x ∈ s, DifferentiableAt ℝ (fun t ↦ Real.log (f t)) x := fun x hx ↦
    differentiableAt_of_contDiffAt_two (hg_c2 x hx)
  have hg'_diff : ∀ x ∈ s, DifferentiableAt ℝ (deriv (fun t ↦ Real.log (f t))) x := fun x hx ↦
    differentiableAt_deriv_of_contDiffAt_two (hg_c2 x hx)
  constructor
  · intro hconc x hx
    have hanti := hconc.antitoneOn_deriv hg_diff
    have hle : derivWithin (deriv (fun t ↦ Real.log (f t))) s x ≤ 0 := hanti.derivWithin_nonpos
    rw [derivWithin_of_isOpen hs_open hx,
      deriv_deriv_log_eq_neg_laguerreDet_div_sq hs_open hf hf_pos hx] at hle
    have hsq : 0 < (f x) ^ 2 := sq_pos_of_pos (hf_pos x hx)
    have hneg : -laguerreDet f x ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hle hsq.le
      rwa [div_mul_cancel₀ _ hsq.ne'] at this
    linarith
  · intro hv
    refine concaveOn_of_deriv2_nonpos hs_conv
      (fun x hx ↦ (hg_diff x hx).continuousAt.continuousWithinAt) ?_ ?_ ?_
    · rw [hs_open.interior_eq]
      exact fun x hx ↦ (hg_diff x hx).differentiableWithinAt
    · rw [hs_open.interior_eq]
      exact fun x hx ↦ (hg'_diff x hx).differentiableWithinAt
    · rw [hs_open.interior_eq]
      intro x hx
      change deriv (deriv (fun t ↦ Real.log (f t))) x ≤ 0
      rw [deriv_deriv_log_eq_neg_laguerreDet_div_sq hs_open hf hf_pos hx]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hv x hx)) (sq_nonneg _)

/-- On any open convex set $s \subseteq \mathbb{R}$, a strictly positive $C^2$ function $f$ has
convex logarithm on $s$ if and only if $v(f)(x) \le 0$ for all $x \in s$. -/
theorem convexOn_log_iff_laguerreDet_nonpos_of_isOpen {f : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hf : ContDiffOn ℝ 2 f s) (hf_pos : ∀ x ∈ s, 0 < f x) :
    ConvexOn ℝ s (fun x ↦ Real.log (f x)) ↔ ∀ x ∈ s, laguerreDet f x ≤ 0 := by
  have hg_c2 : ∀ x ∈ s, ContDiffAt ℝ 2 (fun t ↦ Real.log (f t)) x := fun x hx ↦
    (hf.contDiffAt (hs_open.mem_nhds hx)).log (hf_pos x hx).ne'
  have hg_diff : ∀ x ∈ s, DifferentiableAt ℝ (fun t ↦ Real.log (f t)) x := fun x hx ↦
    differentiableAt_of_contDiffAt_two (hg_c2 x hx)
  have hg'_diff : ∀ x ∈ s, DifferentiableAt ℝ (deriv (fun t ↦ Real.log (f t))) x := fun x hx ↦
    differentiableAt_deriv_of_contDiffAt_two (hg_c2 x hx)
  constructor
  · intro hconv x hx
    have hmono := hconv.monotoneOn_deriv hg_diff
    have hge : 0 ≤ derivWithin (deriv (fun t ↦ Real.log (f t))) s x := hmono.derivWithin_nonneg
    rw [derivWithin_of_isOpen hs_open hx,
      deriv_deriv_log_eq_neg_laguerreDet_div_sq hs_open hf hf_pos hx] at hge
    have hsq : 0 < (f x) ^ 2 := sq_pos_of_pos (hf_pos x hx)
    have hnonneg : 0 ≤ -laguerreDet f x := by
      have := mul_nonneg hge hsq.le
      rwa [div_mul_cancel₀ _ hsq.ne'] at this
    linarith
  · intro hv
    refine convexOn_of_deriv2_nonneg hs_conv
      (fun x hx ↦ (hg_diff x hx).continuousAt.continuousWithinAt) ?_ ?_ ?_
    · rw [hs_open.interior_eq]
      exact fun x hx ↦ (hg_diff x hx).differentiableWithinAt
    · rw [hs_open.interior_eq]
      exact fun x hx ↦ (hg'_diff x hx).differentiableWithinAt
    · rw [hs_open.interior_eq]
      intro x hx
      change 0 ≤ deriv (deriv (fun t ↦ Real.log (f t))) x
      rw [deriv_deriv_log_eq_neg_laguerreDet_div_sq hs_open hf hf_pos hx]
      exact div_nonneg (neg_nonneg.mpr (hv x hx)) (sq_nonneg _)

/-- A positive $C^2$ function $f$ on $(a, b)$ is log-concave if and only if $v(f) \ge 0$ on
$(a, b)$. -/
theorem concaveOn_log_iff_laguerreDet_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hf_pos : ∀ x ∈ Ioo a b, 0 < f x) :
    ConcaveOn ℝ (Ioo a b) (fun x ↦ Real.log (f x)) ↔
      ∀ x ∈ Ioo a b, 0 ≤ laguerreDet f x :=
  concaveOn_log_iff_laguerreDet_nonneg_of_isOpen isOpen_Ioo (convex_Ioo a b) hf hf_pos

/-- A positive $C^2$ function $f$ on $(a, b)$ is log-convex if and only if $v(f) \le 0$ on
$(a, b)$. -/
theorem convexOn_log_iff_laguerreDet_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hf_pos : ∀ x ∈ Ioo a b, 0 < f x) :
    ConvexOn ℝ (Ioo a b) (fun x ↦ Real.log (f x)) ↔
      ∀ x ∈ Ioo a b, laguerreDet f x ≤ 0 :=
  convexOn_log_iff_laguerreDet_nonpos_of_isOpen isOpen_Ioo (convex_Ioo a b) hf hf_pos

/-- Pointwise formula $(\log |f|)''(x) = -v(f)(x) / f(x)^2$ when $f$ is $C^2$ at $x$ and
$f(x) \ne 0$. -/
theorem deriv_deriv_log_abs_of_contDiffAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hx : f x ≠ 0) :
    deriv (deriv (fun t ↦ Real.log |f t|)) x = -laguerreDet f x / (f x) ^ 2 := by
  rcases hx.lt_or_gt with hneg | hpos
  · have hev : (fun t ↦ Real.log |f t|) =ᶠ[𝓝 x] fun t ↦ Real.log (-f t) := by
      filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hneg)] with y hy
      simp [abs_of_neg hy]
    have hdd : deriv (deriv (fun t ↦ Real.log |f t|)) x =
        deriv (deriv (fun t ↦ Real.log (-f t))) x := by
      have hd1 : deriv (fun t ↦ Real.log |f t|) =ᶠ[𝓝 x] deriv (fun t ↦ Real.log (-f t)) :=
        (eventually_eventuallyEq_nhds.mpr hev).mono fun _ hy ↦ hy.deriv_eq
      exact hd1.deriv_eq
    rw [hdd, deriv_deriv_log_of_contDiffAt hf.neg (neg_pos.mpr hneg), laguerreDet_neg_fun, neg_sq]
  · have hev : (fun t ↦ Real.log |f t|) =ᶠ[𝓝 x] fun t ↦ Real.log (f t) := by
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
      simp [abs_of_pos hy]
    have hdd : deriv (deriv (fun t ↦ Real.log |f t|)) x =
        deriv (deriv (fun t ↦ Real.log (f t))) x := by
      have hd1 : deriv (fun t ↦ Real.log |f t|) =ᶠ[𝓝 x] deriv (fun t ↦ Real.log (f t)) :=
        (eventually_eventuallyEq_nhds.mpr hev).mono fun _ hy ↦ hy.deriv_eq
      exact hd1.deriv_eq
    rw [hdd, deriv_deriv_log_of_contDiffAt hf hpos]

/-- If $f \in C^2(a, b)$ satisfies $v(f) > 0$ on $(a, b)$, then $\log |f|$ is strictly concave on
every subinterval $(c, d) \subseteq (a, b)$ on which $f$ has no zeros. -/
theorem strictConcaveOn_log_abs_of_laguerreDet_pos {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b))
    (hv : ∀ x ∈ Ioo a b, 0 < laguerreDet f x)
    (hsub : Ioo c d ⊆ Ioo a b)
    (hz : ∀ x ∈ Ioo c d, f x ≠ 0) :
    StrictConcaveOn ℝ (Ioo c d) (fun x ↦ Real.log |f x|) := by
  have hcont : ContinuousOn (fun x ↦ Real.log |f x|) (Ioo c d) :=
    ((hf.continuousOn.mono hsub).abs).log fun x hx ↦ abs_ne_zero.mpr (hz x hx)
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioo c d) hcont fun x hx ↦ ?_
  change deriv (deriv (fun t ↦ Real.log |f t|)) x < 0
  have hfAt : ContDiffAt ℝ 2 f x := hf.contDiffAt (isOpen_Ioo.mem_nhds (hsub hx))
  rw [deriv_deriv_log_abs_of_contDiffAt hfAt (hz x hx)]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hv x (hsub hx))) (sq_pos_of_ne_zero (hz x hx))

/-- If $f \in C^2(a, b)$ satisfies $v(f) > 0$ on $(a, b)$, then $\log |f|$ is concave on every
subinterval $(c, d) \subseteq (a, b)$ on which $f$ has no zeros. -/
theorem concaveOn_log_abs_of_laguerreDet_pos {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b))
    (hv : ∀ x ∈ Ioo a b, 0 < laguerreDet f x)
    (hsub : Ioo c d ⊆ Ioo a b)
    (hz : ∀ x ∈ Ioo c d, f x ≠ 0) :
    ConcaveOn ℝ (Ioo c d) (fun x ↦ Real.log |f x|) :=
  (strictConcaveOn_log_abs_of_laguerreDet_pos hf hv hsub hz).concaveOn

/-! ### Elementary evaluations, product rule, and composition rule -/

@[simp, grind =]
theorem laguerreDet_exp (x : ℝ) : laguerreDet Real.exp x = 0 := by
  simp [laguerreDet, Real.deriv_exp, sq]

/-- For any real exponent $\alpha$ and $x > 0$, $v(t^\alpha)(x) = \alpha x^{2\alpha - 2}$. -/
theorem laguerreDet_rpow (α : ℝ) {x : ℝ} (hx : 0 < x) :
    laguerreDet (fun t ↦ t ^ α) x = α * x ^ (2 * α - 2) := by
  have hd1 : deriv (fun t : ℝ ↦ t ^ α) = fun y ↦ α * y ^ (α - 1) :=
    Real.deriv_rpow_const' α
  rw [laguerreDet_def, hd1, deriv_const_mul_field, Real.deriv_rpow_const]
  have h1 : (x ^ (α - 1)) ^ 2 = x ^ (2 * α - 2) := by
    rw [← Real.rpow_natCast (x ^ (α - 1)) 2, ← Real.rpow_mul hx.le]
    ring_nf
  have h2 : x ^ (α - 1 - 1) * x ^ α = x ^ (2 * α - 2) := by
    rw [← Real.rpow_add hx]
    ring_nf
  calc
    (α * x ^ (α - 1)) ^ 2 - α * ((α - 1) * x ^ (α - 1 - 1)) * x ^ α
        = α ^ 2 * (x ^ (α - 1)) ^ 2 - α * (α - 1) * (x ^ (α - 1 - 1) * x ^ α) := by ring
    _ = α ^ 2 * x ^ (2 * α - 2) - α * (α - 1) * x ^ (2 * α - 2) := by rw [h1, h2]
    _ = α * x ^ (2 * α - 2) := by ring

/-- Strict positivity $v(t^\alpha)(x) > 0$ for $\alpha > 0$ and $x > 0$. -/
theorem laguerreDet_rpow_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    0 < laguerreDet (fun t ↦ t ^ α) x := by
  rw [laguerreDet_rpow α hx]
  positivity

/-- Nonnegativity $v(t^\alpha)(x) \ge 0$ for $\alpha \ge 0$ and $x > 0$. -/
theorem laguerreDet_rpow_nonneg {α x : ℝ} (hα : 0 ≤ α) (hx : 0 < x) :
    0 ≤ laguerreDet (fun t ↦ t ^ α) x := by
  rw [laguerreDet_rpow α hx]
  positivity

/-- Vanishing $v(t^0)(x) = 0$ at exponent $\alpha = 0$. -/
@[grind =]
theorem laguerreDet_rpow_zero (x : ℝ) :
    laguerreDet (fun t : ℝ ↦ t ^ (0 : ℝ)) x = 0 := by
  simp [Real.rpow_zero]

/-- Product identity $v(f g)(x) = v(f)(x) g(x)^2 + f(x)^2 v(g)(x)$ for functions $C^2$ at $x$. -/
theorem laguerreDet_mul_of_contDiffAt {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laguerreDet (fun t ↦ f t * g t) x =
      laguerreDet f x * (g x) ^ 2 + (f x) ^ 2 * laguerreDet g x := by
  have hev : deriv (fun t ↦ f t * g t) =ᶠ[𝓝 x] fun y ↦ deriv f y * g y + f y * deriv g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    exact ((differentiableAt_of_contDiffAt_two hyf).hasDerivAt.mul
      (differentiableAt_of_contDiffAt_two hyg).hasDerivAt).deriv
  have hd1 : HasDerivAt (fun t ↦ f t * g t) (deriv f x * g x + f x * deriv g x) x :=
    (differentiableAt_of_contDiffAt_two hf).hasDerivAt.mul
      (differentiableAt_of_contDiffAt_two hg).hasDerivAt
  have hd2 : HasDerivAt (fun y ↦ deriv f y * g y + f y * deriv g y)
      ((deriv (deriv f) x * g x + deriv f x * deriv g x) +
        (deriv f x * deriv g x + f x * deriv (deriv g) x)) x :=
    ((differentiableAt_deriv_of_contDiffAt_two hf).hasDerivAt.mul
      (differentiableAt_of_contDiffAt_two hg).hasDerivAt).add
      ((differentiableAt_of_contDiffAt_two hf).hasDerivAt.mul
        (differentiableAt_deriv_of_contDiffAt_two hg).hasDerivAt)
  rw [laguerreDet_def, laguerreDet_def, laguerreDet_def, hd1.deriv, hev.deriv_eq, hd2.deriv]
  ring

/-- Pointwise multiplication form `laguerreDet (f * g) x` of `laguerreDet_mul_of_contDiffAt`. -/
theorem laguerreDet_mul_of_contDiffAt' {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laguerreDet (f * g) x = laguerreDet f x * (g x) ^ 2 + (f x) ^ 2 * laguerreDet g x :=
  laguerreDet_mul_of_contDiffAt hf hg

/-- Product identity $v(f g)(x) = v(f)(x) g(x)^2 + f(x)^2 v(g)(x)$ on an open set $s$. -/
theorem laguerreDet_mul_on {f g : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s) (hx : x ∈ s) :
    laguerreDet (fun t ↦ f t * g t) x =
      laguerreDet f x * (g x) ^ 2 + (f x) ^ 2 * laguerreDet g x :=
  laguerreDet_mul_of_contDiffAt (hf.contDiffAt (hs.mem_nhds hx)) (hg.contDiffAt (hs.mem_nhds hx))

/-- Product identity $v(f g)(x) = v(f)(x) g(x)^2 + f(x)^2 v(g)(x)$ for $f, g \in C^2(a, b)$. -/
theorem laguerreDet_mul_Ioo {f g : ℝ → ℝ} {a b x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hg : ContDiffOn ℝ 2 g (Ioo a b)) (hx : x ∈ Ioo a b) :
    laguerreDet (fun t ↦ f t * g t) x =
      laguerreDet f x * (g x) ^ 2 + (f x) ^ 2 * laguerreDet g x :=
  laguerreDet_mul_on isOpen_Ioo hf hg hx

/-- Nonnegativity of $v(f g)$ on $(a, b)$ when $f, g \in C^2(a, b)$ satisfy $v(f) \ge 0$ and
$v(g) \ge 0$ on $(a, b)$. -/
theorem laguerreDet_mul_nonneg_Ioo {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hg : ContDiffOn ℝ 2 g (Ioo a b))
    (hf_nonneg : ∀ x ∈ Ioo a b, 0 ≤ laguerreDet f x)
    (hg_nonneg : ∀ x ∈ Ioo a b, 0 ≤ laguerreDet g x) :
    ∀ x ∈ Ioo a b, 0 ≤ laguerreDet (fun t ↦ f t * g t) x := by
  intro x hx
  rw [laguerreDet_mul_Ioo hf hg hx]
  exact add_nonneg (mul_nonneg (hf_nonneg x hx) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (hg_nonneg x hx))

/-- Exponential factor rule $v(e^t f(t))(x) = e^{2x} v(f)(x)$ for $f$ twice continuously
differentiable at $x$. -/
theorem laguerreDet_exp_mul {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    laguerreDet (fun t ↦ Real.exp t * f t) x = Real.exp (2 * x) * laguerreDet f x := by
  rw [laguerreDet_mul_of_contDiffAt Real.contDiff_exp.contDiffAt hf, laguerreDet_exp,
    zero_mul, zero_add, ← Real.exp_nat_mul, Nat.cast_ofNat]

/-- Exponential factor rule $v(e^t f(t))(x) = e^{2x} v(f)(x)$ for $f \in C^2(a, b)$. -/
theorem laguerreDet_exp_mul_Ioo {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hx : x ∈ Ioo a b) :
    laguerreDet (fun t ↦ Real.exp t * f t) x = Real.exp (2 * x) * laguerreDet f x :=
  laguerreDet_exp_mul (hf.contDiffAt (isOpen_Ioo.mem_nhds hx))

/-- Composition rule $v(f \circ \varphi)(x) = \varphi'(x)^2 v(f)(\varphi(x))
- \varphi''(x) f'(\varphi(x)) f(\varphi(x))$ when $f$ is $C^2$ at $\varphi(x)$ and $\varphi$ is
$C^2$ at $x$. -/
theorem laguerreDet_comp_of_contDiffAt {f φ : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f (φ x)) (hφ : ContDiffAt ℝ 2 φ x) :
    laguerreDet (f ∘ φ) x =
      deriv φ x ^ 2 * laguerreDet f (φ x) -
        deriv (deriv φ) x * deriv f (φ x) * f (φ x) := by
  have hev : deriv (f ∘ φ) =ᶠ[𝓝 x] fun y ↦ deriv f (φ y) * deriv φ y := by
    filter_upwards [hφ.continuousAt.eventually (hf.eventually (by simp)),
      hφ.eventually (by simp)] with y hyf hyφ
    exact ((differentiableAt_of_contDiffAt_two hyf).hasDerivAt.comp y
      (differentiableAt_of_contDiffAt_two hyφ).hasDerivAt).deriv
  have hd1 : HasDerivAt (f ∘ φ) (deriv f (φ x) * deriv φ x) x :=
    (differentiableAt_of_contDiffAt_two hf).hasDerivAt.comp x
      (differentiableAt_of_contDiffAt_two hφ).hasDerivAt
  have hd2 : HasDerivAt (fun y ↦ deriv f (φ y) * deriv φ y)
      ((deriv (deriv f) (φ x) * deriv φ x) * deriv φ x +
        deriv f (φ x) * deriv (deriv φ) x) x :=
    ((differentiableAt_deriv_of_contDiffAt_two hf).hasDerivAt.comp x
      (differentiableAt_of_contDiffAt_two hφ).hasDerivAt).mul
      (differentiableAt_deriv_of_contDiffAt_two hφ).hasDerivAt
  rw [laguerreDet_def, laguerreDet_def, Function.comp_apply, hd1.deriv, hev.deriv_eq, hd2.deriv]
  ring

/-- Lambda-form variant of `laguerreDet_comp_of_contDiffAt`. -/
theorem laguerreDet_comp_fun_of_contDiffAt {f φ : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f (φ x)) (hφ : ContDiffAt ℝ 2 φ x) :
    laguerreDet (fun t ↦ f (φ t)) x =
      deriv φ x ^ 2 * laguerreDet f (φ x) -
        deriv (deriv φ) x * deriv f (φ x) * f (φ x) :=
  laguerreDet_comp_of_contDiffAt hf hφ

/-! ### Homogeneous linear second-order ODEs, uniqueness, and Laguerre positivity -/

/-- Predicate asserting that $f : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $s$ and satisfies the
homogeneous linear second-order differential equation $f''(x) + p(x) f'(x) + q(x) f(x) = 0$ for
all $x \in s$. -/
def IsLinearSecondOrderSolOn (p q : ℝ → ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f s ∧ ∀ x ∈ s, deriv (deriv f) x + p x * deriv f x + q x * f x = 0

/-- Definitional unfolding of `IsLinearSecondOrderSolOn`. -/
lemma IsLinearSecondOrderSolOn_def (p q : ℝ → ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    IsLinearSecondOrderSolOn p q s f ↔
      ContDiffOn ℝ 2 f s ∧ ∀ x ∈ s, deriv (deriv f) x + p x * deriv f x + q x * f x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isLinearSecondOrderSolOn_iff {p q : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsLinearSecondOrderSolOn p q s f ↔
      ContDiffOn ℝ 2 f s ∧ ∀ x ∈ s, deriv (deriv f) x + p x * deriv f x + q x * f x = 0 :=
  Iff.rfl

/-- A solution satisfying `IsLinearSecondOrderSolOn p q s f` is $C^2$ on $s$. -/
theorem IsLinearSecondOrderSolOn.contDiffOn {p q : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsLinearSecondOrderSolOn p q s f) : ContDiffOn ℝ 2 f s :=
  hf.1

/-- Pointwise differential equation $f''(x) = -p(x) f'(x) - q(x) f(x)$ for a solution on $s$. -/
theorem IsLinearSecondOrderSolOn.deriv_deriv_eq {p q : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsLinearSecondOrderSolOn p q s f) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv f) x = -p x * deriv f x - q x * f x := by
  linarith [hf.2 x hx]

/-- Restriction of a linear second-order ODE solution to a subset. -/
theorem IsLinearSecondOrderSolOn.mono {p q : ℝ → ℝ} {s t : Set ℝ} {f : ℝ → ℝ}
    (hst : t ⊆ s) (hf : IsLinearSecondOrderSolOn p q s f) :
    IsLinearSecondOrderSolOn p q t f :=
  ⟨hf.1.mono hst, fun x hx ↦ hf.2 x (hst hx)⟩

/-- The identically zero function solves $f'' + p f' + q f = 0$ on any set $s$. -/
theorem isLinearSecondOrderSolOn_zero (p q : ℝ → ℝ) (s : Set ℝ) :
    IsLinearSecondOrderSolOn p q s 0 := by
  refine ⟨contDiffOn_const, fun _ _ ↦ ?_⟩
  simp

/-- Scalar multiplication preserves solutions of $f'' + p f' + q f = 0$. -/
theorem IsLinearSecondOrderSolOn.const_mul {p q : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsLinearSecondOrderSolOn p q s f) (c : ℝ) :
    IsLinearSecondOrderSolOn p q s (fun x ↦ c * f x) := by
  refine ⟨contDiffOn_const.mul hf.1, fun x hx ↦ ?_⟩
  have h1 : deriv (fun t ↦ c * f t) = fun y ↦ c * deriv f y := by
    ext y
    exact deriv_const_mul_field c
  rw [h1, deriv_const_mul_field]
  linarith [mul_eq_zero_of_right c (hf.2 x hx)]

/-- Addition preserves solutions of $f'' + p f' + q f = 0$ on open sets. -/
theorem IsLinearSecondOrderSolOn.add {p q : ℝ → ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hs : IsOpen s) (hf : IsLinearSecondOrderSolOn p q s f)
    (hg : IsLinearSecondOrderSolOn p q s g) :
    IsLinearSecondOrderSolOn p q s (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, fun x hx ↦ ?_⟩
  have hfAt : ContDiffAt ℝ 2 f x := hf.1.contDiffAt (hs.mem_nhds hx)
  have hgAt : ContDiffAt ℝ 2 g x := hg.1.contDiffAt (hs.mem_nhds hx)
  have hev : deriv (fun t ↦ f t + g t) =ᶠ[𝓝 x] fun y ↦ deriv f y + deriv g y := by
    filter_upwards [hfAt.eventually (by simp), hgAt.eventually (by simp)] with y hyf hyg
    exact ((differentiableAt_of_contDiffAt_two hyf).hasDerivAt.add
      (differentiableAt_of_contDiffAt_two hyg).hasDerivAt).deriv
  have hd1 : deriv (fun t ↦ f t + g t) x = deriv f x + deriv g x :=
    ((differentiableAt_of_contDiffAt_two hfAt).hasDerivAt.add
      (differentiableAt_of_contDiffAt_two hgAt).hasDerivAt).deriv
  have hd2 : deriv (fun y ↦ deriv f y + deriv g y) x =
      deriv (deriv f) x + deriv (deriv g) x :=
    ((differentiableAt_deriv_of_contDiffAt_two hfAt).hasDerivAt.add
      (differentiableAt_deriv_of_contDiffAt_two hgAt).hasDerivAt).deriv
  rw [hev.deriv_eq, hd2, hd1]
  linarith [hf.2 x hx, hg.2 x hx]

/-- Zero-initial-value uniqueness for homogeneous linear second-order ODEs: if $s \subseteq
\mathbb{R}$ is open and convex, $p$ and $q$ are continuous on $s$, $f$ solves
$f'' + p f' + q f = 0$ on $s$, and $f(x_0) = f'(x_0) = 0$ at some $x_0 \in s$, then $f = 0$ on
all of $s$. -/
theorem eq_zero_on_of_isLinearSecondOrderSolOn {p q f : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hp : ContinuousOn p s) (hq : ContinuousOn q s)
    (hf : IsLinearSecondOrderSolOn p q s f)
    (hx₀ : x₀ ∈ s) (hf₀ : f x₀ = 0) (hf'₀ : deriv f x₀ = 0) :
    ∀ x ∈ s, f x = 0 := by
  intro x hx
  have hK_sub : uIcc x₀ x ⊆ s := hs_conv.ordConnected.uIcc_subset hx₀ hx
  obtain ⟨tₘ, _, hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc
    ((hp.mono hK_sub).abs.add (hq.mono hK_sub).abs)
  let M : ℝ := |p tₘ| + |q tₘ|
  have hM_nonneg : 0 ≤ M := by positivity
  let C : ℝ := 1 + 3 * M
  let E : ℝ → ℝ := fun t ↦ f t ^ 2 + deriv f t ^ 2
  have hE₀ : E x₀ = 0 := by simp [E, hf₀, hf'₀]
  have hE_nonneg : ∀ t, 0 ≤ E t := fun t ↦ by positivity
  have hE_deriv : ∀ t ∈ s,
      HasDerivAt E (2 * (1 - q t) * f t * deriv f t - 2 * p t * deriv f t ^ 2) t := by
    intro t ht
    have hfAt : ContDiffAt ℝ 2 f t := hf.1.contDiffAt (hs_open.mem_nhds ht)
    have hdf : HasDerivAt f (deriv f t) t :=
      (differentiableAt_of_contDiffAt_two hfAt).hasDerivAt
    have hdf' : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
      (differentiableAt_deriv_of_contDiffAt_two hfAt).hasDerivAt
    have hsq1 : HasDerivAt (fun u ↦ f u ^ 2) (2 * f t * deriv f t) t := by
      simp only [sq]
      convert hdf.mul hdf using 1
      ring
    have hsq2 : HasDerivAt (fun u ↦ deriv f u ^ 2) (2 * deriv f t * deriv (deriv f) t) t := by
      simp only [sq]
      convert hdf'.mul hdf' using 1
      ring
    convert hsq1.add hsq2 using 1
    rw [hf.deriv_deriv_eq ht]
    ring
  have hE_bound : ∀ t ∈ uIcc x₀ x,
      |2 * (1 - q t) * f t * deriv f t - 2 * p t * deriv f t ^ 2| ≤ C * E t := by
    intro t ht
    have hleM : |p t| + |q t| ≤ M := hmax ht
    have hpM : |p t| ≤ M := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hleM
    have hqM : |q t| ≤ M := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hleM
    have h1q : |1 - q t| ≤ 1 + M := by
      calc
        |1 - q t| = |1 + (-q t)| := by ring_nf
        _ ≤ |(1 : ℝ)| + |-q t| := abs_add_le _ _
        _ = 1 + |q t| := by simp
        _ ≤ 1 + M := by linarith
    have hprod : 2 * |f t * deriv f t| ≤ E t := by
      have hsq : 0 ≤ (|f t| - |deriv f t|) ^ 2 := sq_nonneg _
      have habs : |f t * deriv f t| = |f t| * |deriv f t| := abs_mul _ _
      have hsf : |f t| ^ 2 = f t ^ 2 := sq_abs _
      have hsd : |deriv f t| ^ 2 = deriv f t ^ 2 := sq_abs _
      dsimp [E]
      linarith
    have hterm1 : |2 * (1 - q t) * f t * deriv f t| ≤ (1 + M) * E t := by
      calc
        |2 * (1 - q t) * f t * deriv f t|
            = |1 - q t| * (2 * |f t * deriv f t|) := by
              rw [show 2 * (1 - q t) * f t * deriv f t = (1 - q t) * (2 * (f t * deriv f t))
                by ring, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        _ ≤ (1 + M) * E t :=
          mul_le_mul h1q hprod (by positivity) (by positivity)
    have hterm2 : |2 * p t * deriv f t ^ 2| ≤ 2 * M * E t := by
      calc
        |2 * p t * deriv f t ^ 2| = 2 * |p t| * deriv f t ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
            abs_of_nonneg (sq_nonneg (deriv f t))]
        _ ≤ 2 * M * E t := by
          have hdE : deriv f t ^ 2 ≤ E t := le_add_of_nonneg_left (sq_nonneg _)
          nlinarith [abs_nonneg (p t), sq_nonneg (deriv f t)]
    calc
      |2 * (1 - q t) * f t * deriv f t - 2 * p t * deriv f t ^ 2|
          ≤ |2 * (1 - q t) * f t * deriv f t| + |2 * p t * deriv f t ^ 2| := abs_sub _ _
      _ ≤ (1 + M) * E t + 2 * M * E t := add_le_add hterm1 hterm2
      _ = C * E t := by dsimp [C]; ring
  have hEx_zero : E x = 0 := by
    rcases le_total x₀ x with hle | hge
    · have hIcc : Icc x₀ x = uIcc x₀ x := (uIcc_of_le hle).symm
      let Φ : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * E t
      have hΦ_deriv : ∀ t ∈ s, HasDerivAt Φ
          (Real.exp (-C * t) *
            (2 * (1 - q t) * f t * deriv f t - 2 * p t * deriv f t ^ 2 - C * E t)) t := by
        intro t ht
        have hexp : HasDerivAt (fun u ↦ Real.exp (-C * u)) (Real.exp (-C * t) * (-C)) t := by
          simpa using (hasDerivAt_id t).const_mul (-C) |>.exp
        convert hexp.mul (hE_deriv t ht) using 1
        ring
      have hanti : AntitoneOn Φ (Icc x₀ x) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ x)
          (fun t ht ↦ (hΦ_deriv t (hK_sub (hIcc ▸ ht))).continuousAt.continuousWithinAt)
          (fun t ht ↦ ?_) fun t ht ↦ ?_
        · exact (hΦ_deriv t (hK_sub (hIcc ▸ interior_subset ht))).differentiableAt
            |>.differentiableWithinAt
        · have ht_u : t ∈ uIcc x₀ x := hIcc ▸ interior_subset ht
          rw [(hΦ_deriv t (hK_sub ht_u)).deriv]
          have hup : 2 * (1 - q t) * f t * deriv f t - 2 * p t * deriv f t ^ 2 ≤ C * E t :=
            (abs_le.mp (hE_bound t ht_u)).2
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hup)
      have hΦx : Φ x ≤ Φ x₀ := hanti (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
      simp only [Φ, hE₀, mul_zero] at hΦx
      have hnn : 0 ≤ Real.exp (-C * x) * E x := mul_nonneg (Real.exp_pos _).le (hE_nonneg x)
      have hmul0 : Real.exp (-C * x) * E x = 0 := le_antisymm hΦx hnn
      exact (mul_eq_zero.mp hmul0).resolve_left (Real.exp_pos _).ne'
    · have hIcc : Icc x x₀ = uIcc x₀ x := (uIcc_of_ge hge).symm
      let Ψ : ℝ → ℝ := fun t ↦ Real.exp (C * t) * E t
      have hΨ_deriv : ∀ t ∈ s, HasDerivAt Ψ
          (Real.exp (C * t) *
            (2 * (1 - q t) * f t * deriv f t - 2 * p t * deriv f t ^ 2 + C * E t)) t := by
        intro t ht
        have hexp : HasDerivAt (fun u ↦ Real.exp (C * u)) (Real.exp (C * t) * C) t := by
          simpa using (hasDerivAt_id t).const_mul C |>.exp
        convert hexp.mul (hE_deriv t ht) using 1
        ring
      have hmono : MonotoneOn Ψ (Icc x x₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc x x₀)
          (fun t ht ↦ (hΨ_deriv t (hK_sub (hIcc ▸ ht))).continuousAt.continuousWithinAt)
          (fun t ht ↦ ?_) fun t ht ↦ ?_
        · exact (hΨ_deriv t (hK_sub (hIcc ▸ interior_subset ht))).differentiableAt
            |>.differentiableWithinAt
        · have ht_u : t ∈ uIcc x₀ x := hIcc ▸ interior_subset ht
          rw [(hΨ_deriv t (hK_sub ht_u)).deriv]
          have hlo : -(C * E t) ≤ 2 * (1 - q t) * f t * deriv f t - 2 * p t * deriv f t ^ 2 :=
            (abs_le.mp (hE_bound t ht_u)).1
          exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hΨx : Ψ x ≤ Ψ x₀ := hmono (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
      simp only [Ψ, hE₀, mul_zero] at hΨx
      have hnn : 0 ≤ Real.exp (C * x) * E x := mul_nonneg (Real.exp_pos _).le (hE_nonneg x)
      have hmul0 : Real.exp (C * x) * E x = 0 := le_antisymm hΨx hnn
      exact (mul_eq_zero.mp hmul0).resolve_left (Real.exp_pos _).ne'
  have hfx2 : f x ^ 2 ≤ 0 := by
    dsimp [E] at hEx_zero
    linarith [sq_nonneg (deriv f x)]
  exact sq_eq_zero_iff.mp (le_antisymm hfx2 (sq_nonneg _))

/-- For any solution of $f'' + p f' + q f = 0$ on $s$, the Laguerre determinant takes the quadratic
form $v(f)(x) = f'(x)^2 + p(x) f'(x) f(x) + q(x) f(x)^2$ at every $x \in s$. -/
theorem laguerreDet_eq_of_isLinearSecondOrderSolOn {p q f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hf : IsLinearSecondOrderSolOn p q s f) (hx : x ∈ s) :
    laguerreDet f x = deriv f x ^ 2 + p x * deriv f x * f x + q x * (f x) ^ 2 := by
  rw [laguerreDet_def, hf.deriv_deriv_eq hx]
  ring

/-- Specialization of `laguerreDet_eq_of_isLinearSecondOrderSolOn` to an open interval $(a, b)$. -/
theorem laguerreDet_eq_of_isLinearSecondOrderSolOn_Ioo {p q f : ℝ → ℝ} {a b x : ℝ}
    (hf : IsLinearSecondOrderSolOn p q (Ioo a b) f) (hx : x ∈ Ioo a b) :
    laguerreDet f x = deriv f x ^ 2 + p x * deriv f x * f x + q x * (f x) ^ 2 :=
  laguerreDet_eq_of_isLinearSecondOrderSolOn hf hx

/-- Completed-square representation
$v(f)(x) = (f'(x) + \tfrac{1}{2} p(x) f(x))^2 + (q(x) - \tfrac{1}{4} p(x)^2) f(x)^2$ for a
solution of $f'' + p f' + q f = 0$ on $s$. -/
theorem laguerreDet_eq_sq_add_of_isLinearSecondOrderSolOn {p q f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hf : IsLinearSecondOrderSolOn p q s f) (hx : x ∈ s) :
    laguerreDet f x =
      (deriv f x + p x * f x / 2) ^ 2 + (q x - p x ^ 2 / 4) * (f x) ^ 2 := by
  rw [laguerreDet_eq_of_isLinearSecondOrderSolOn hf hx]
  ring

/-- Pointwise strict positivity $v(f)(x) > 0$ for any nontrivial solution of
$f'' + p f' + q f = 0$ on an open convex set $s$ with continuous $p, q$ at any point $x \in s$
where $q(x) - \tfrac{1}{4} p(x)^2 > 0$. -/
theorem laguerreDet_pos_of_isLinearSecondOrderSolOn {p q f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hp : ContinuousOn p s) (hq : ContinuousOn q s)
    (hf_sol : IsLinearSecondOrderSolOn p q s f)
    (hf : ∃ y ∈ s, f y ≠ 0)
    (hx : x ∈ s) (hpos : 0 < q x - p x ^ 2 / 4) :
    0 < laguerreDet f x := by
  rw [laguerreDet_eq_sq_add_of_isLinearSecondOrderSolOn hf_sol hx]
  have h1 : 0 ≤ (deriv f x + p x * f x / 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (q x - p x ^ 2 / 4) * (f x) ^ 2 := mul_nonneg hpos.le (sq_nonneg _)
  by_contra! hle
  have hfx2 : (f x) ^ 2 = 0 := by nlinarith
  have hfx : f x = 0 := sq_eq_zero_iff.mp hfx2
  have hdx2 : (deriv f x + p x * f x / 2) ^ 2 = 0 := by linarith
  have hdx : deriv f x = 0 := by
    have := sq_eq_zero_iff.mp hdx2
    linarith [show p x * f x / 2 = 0 by simp [hfx]]
  obtain ⟨y, hy, hfy⟩ := hf
  exact hfy (eq_zero_on_of_isLinearSecondOrderSolOn hs_open hs_conv hp hq hf_sol hx hfx hdx y hy)

/-- If $p, q$ are continuous on $(a, b)$, $f$ is a nontrivial solution of $f'' + p f' + q f = 0$
on $(a, b)$, $x_0 \in (a, b)$, and $q - \tfrac{1}{4} p^2 > 0$ on $(x_0, b)$, then $v(f) > 0$ on
$(x_0, b)$. -/
theorem laguerreDet_pos_on_Ioo_of_sub_quarter_sq_pos {p q f : ℝ → ℝ} {a b x₀ : ℝ}
    (hp : ContinuousOn p (Ioo a b)) (hq : ContinuousOn q (Ioo a b))
    (hf_sol : IsLinearSecondOrderSolOn p q (Ioo a b) f)
    (hf : ∃ y ∈ Ioo a b, f y ≠ 0)
    (hx₀ : x₀ ∈ Ioo a b)
    (hpos : ∀ x ∈ Ioo x₀ b, 0 < q x - p x ^ 2 / 4) :
    ∀ x ∈ Ioo x₀ b, 0 < laguerreDet f x := by
  intro x hx
  exact laguerreDet_pos_of_isLinearSecondOrderSolOn isOpen_Ioo (convex_Ioo a b) hp hq hf_sol hf
    ⟨hx₀.1.trans hx.1, hx.2⟩ (hpos x hx)

/-! ### Canonical trigonometric benchmark and non-vacuity check -/

@[simp, grind =]
theorem laguerreDet_sin (x : ℝ) : laguerreDet Real.sin x = 1 := by
  rw [laguerreDet_def, Real.deriv_sin, Real.deriv_cos]
  simpa [sq] using Real.cos_sq_add_sin_sq x

/-- `Real.sin` solves the harmonic oscillator equation $f'' + f = 0$ on every subset of
$\mathbb{R}$. -/
theorem isLinearSecondOrderSolOn_sin (s : Set ℝ) :
    IsLinearSecondOrderSolOn 0 1 s Real.sin := by
  refine ⟨Real.contDiff_sin.contDiffOn, fun x _ ↦ ?_⟩
  simp [Real.deriv_sin, Real.deriv_cos]

/-- Concrete instantiation of `laguerreDet_pos_on_Ioo_of_sub_quarter_sq_pos` on the harmonic
oscillator $f'' + f = 0$ solved by $\sin$ on $(0, \pi)$, verifying joint satisfiability of its
hypotheses on a genuine oscillatory solution. -/
theorem laguerreDet_sin_pos_on_Ioo :
    ∀ x ∈ Ioo (Real.pi / 4) Real.pi, 0 < laguerreDet Real.sin x := by
  refine laguerreDet_pos_on_Ioo_of_sub_quarter_sq_pos (a := 0) (b := Real.pi)
    continuousOn_const continuousOn_const (isLinearSecondOrderSolOn_sin (Ioo 0 Real.pi))
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    fun x _ ↦ by
      change (0 : ℝ) < 1 - 0 ^ 2 / 4
      norm_num
  rw [Real.sin_pi_div_two]
  exact one_ne_zero

end CompositeBessel

end
