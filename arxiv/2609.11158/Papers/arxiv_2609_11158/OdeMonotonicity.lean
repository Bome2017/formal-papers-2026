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

public import Papers.arxiv_2609_11158.LaguerreDeterminant

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Monotonicity of the Laguerre Determinant for Linear Second-Order ODEs

This module develops under standard Lean axioms the derivative identities and monotonicity
criteria for the Laguerre determinant functional
$$v(f)(x) = (f'(x))^2 - f''(x) f(x)$$
when $f$ is a twice continuously differentiable solution of a homogeneous linear second-order
ordinary differential equation $f''(x) + p(x) f'(x) + q(x) f(x) = 0$ with $C^1$ coefficients $p$
and $q$.

All results are established first on arbitrary open (and, where needed, convex) subsets
$s \subseteq \mathbb{R}$ so that they apply directly both to bounded intervals $(a, b)$ and to the
half-line $(0, \infty)$, and are accompanied by specializations to open intervals $(a, b)$ matching
the statements in `arXiv:2609.11158v1`.

## Main declarations

* `CompositeBessel.contDiffOn_laguerreDet_of_isLinearSecondOrderSolOn`,
  `CompositeBessel.hasDerivAt_laguerreDet_of_isLinearSecondOrderSolOn`,
  `CompositeBessel.deriv_laguerreDet_of_isLinearSecondOrderSolOn`,
  `CompositeBessel.deriv_laguerreDet_add_mul_of_isLinearSecondOrderSolOn`,
  `CompositeBessel.deriv_laguerreDet_add_mul_Ioo`: $C^1$ regularity of $v(f)$ (without assuming
  $f \in C^3$) and the first-order linear differential identity
  $v'(f) + p v(f) = p' f' f + q' f^2$.
* `CompositeBessel.hasDerivAt_laguerreDet_of_zero_drift`,
  `CompositeBessel.deriv_laguerreDet_of_zero_drift`,
  `CompositeBessel.deriv_laguerreDet_of_zero_drift_Ioo`,
  `CompositeBessel.monotoneOn_laguerreDet_of_monotoneOn`,
  `CompositeBessel.antitoneOn_laguerreDet_of_antitoneOn`,
  `CompositeBessel.monotoneOn_laguerreDet_iff_monotoneOn_of_isOpen`,
  `CompositeBessel.antitoneOn_laguerreDet_iff_antitoneOn_of_isOpen`,
  `CompositeBessel.monotoneOn_laguerreDet_iff_monotoneOn_Ioo`,
  `CompositeBessel.antitoneOn_laguerreDet_iff_antitoneOn_Ioo`: for $f'' + q f = 0$, the identity
  $v'(f) = q' f^2$ and equivalence between monotonicity (or antitonicity) of $v(f)$ and of $q$ on
  convex subsets for nontrivial solutions.
* `CompositeBessel.hasDerivAt_exp_div_mul_laguerreDet`,
  `CompositeBessel.deriv_exp_div_mul_laguerreDet`,
  `CompositeBessel.sq_mul_exp_neg_mul_deriv_exp_div_mul_laguerreDet`,
  `CompositeBessel.sq_mul_exp_neg_mul_deriv_exp_div_mul_laguerreDet_Ioo`: for $p \ne 0$ with
  antiderivative $P' = p$, the integrating-factor derivative formula
  $p^2 e^{-P} \frac{d}{dx}\bigl(\frac{e^P}{p} v(f)\bigr) = -p' (f')^2 - (p' q - p q') f^2$.
* `CompositeBessel.monotoneOn_exp_div_mul_laguerreDet`,
  `CompositeBessel.monotoneOn_exp_div_mul_laguerreDet_Ioo`,
  `CompositeBessel.antitoneOn_exp_div_mul_laguerreDet`,
  `CompositeBessel.antitoneOn_exp_div_mul_laguerreDet_Ioo`: monotonicity and antitonicity of
  $\frac{e^P}{p} v(f)$ under sign conditions on $p'$ and $p' q - q' p$.
* `CompositeBessel.monotoneOn_laguerreDet_riccatiBesselOne`,
  `CompositeBessel.monotoneOn_exp_div_mul_laguerreDet_sphericalBesselOne`: concrete applications
  on $(0, \infty)$ to the Riccati-Bessel function $\frac{\sin x - x \cos x}{x}$ and the spherical
  Bessel function $j_1(x) = \frac{\sin x - x \cos x}{x^2}$.

## Source correspondence

Corresponds to Section 3 of
`ArticleKounchevRender2026Version___6__ARXIV.tex`
(`arXiv:2609.11158v1`, O. Kounchev and H. Render, *On the log-concavity of the composite Bessel
function $x^\alpha J_\nu(\beta x^\gamma)$*):

* `Thm1qVersion`: `CompositeBessel.deriv_laguerreDet_of_zero_drift`,
  `CompositeBessel.monotoneOn_laguerreDet_of_monotoneOn`,
  `CompositeBessel.antitoneOn_laguerreDet_of_antitoneOn`,
  `CompositeBessel.monotoneOn_laguerreDet_iff_monotoneOn_of_isOpen`,
  `CompositeBessel.antitoneOn_laguerreDet_iff_antitoneOn_of_isOpen`,
  `CompositeBessel.monotoneOn_laguerreDet_iff_monotoneOn_Ioo`,
  `CompositeBessel.antitoneOn_laguerreDet_iff_antitoneOn_Ioo`.
* `Prop1` (`eqvde`): `CompositeBessel.contDiffOn_laguerreDet_of_isLinearSecondOrderSolOn`,
  `CompositeBessel.hasDerivAt_laguerreDet_of_isLinearSecondOrderSolOn`,
  `CompositeBessel.deriv_laguerreDet_add_mul_of_isLinearSecondOrderSolOn`,
  `CompositeBessel.deriv_laguerreDet_add_mul_Ioo`.
* `ThmPderivative` (`eqPderivative`):
  `CompositeBessel.hasDerivAt_exp_div_mul_laguerreDet`,
  `CompositeBessel.sq_mul_exp_neg_mul_deriv_exp_div_mul_laguerreDet`,
  `CompositeBessel.sq_mul_exp_neg_mul_deriv_exp_div_mul_laguerreDet_Ioo`.
* `Thm2Monotdiffeq`:
  `CompositeBessel.monotoneOn_exp_div_mul_laguerreDet`,
  `CompositeBessel.monotoneOn_exp_div_mul_laguerreDet_Ioo`,
  `CompositeBessel.antitoneOn_exp_div_mul_laguerreDet`,
  `CompositeBessel.antitoneOn_exp_div_mul_laguerreDet_Ioo`.

## Formalization Notes

* In Section 3 (`Thm1qVersion`), the forward implications ($q$ increasing or decreasing on $(c, d)$
  implies $v(f)$ increasing or decreasing on $(c, d)$) hold for every solution
  $f \in C^2(a, b)$ of $f'' + q f = 0$ (`CompositeBessel.monotoneOn_laguerreDet_of_monotoneOn`,
  `CompositeBessel.antitoneOn_laguerreDet_of_antitoneOn`), whereas the reverse implications require
  the tacit standing hypothesis that $f$ is a nontrivial solution ($\exists x \in (a, b),\,
  f(x) \ne 0$, stated explicitly in `Thmpositive2`), since for $f = 0$ one has $v(0) = 0$
  regardless of whether $q$ is monotone
  (`CompositeBessel.not_monotoneOn_neg_of_laguerreDet_zero_sol`).
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace CompositeBessel

/-! ### First-order differential identity and $C^1$ regularity of $v(f)$ -/

private lemma hasDerivAt_of_contDiffOn_one {g : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (hx : x ∈ s) :
    HasDerivAt g (deriv g x) x :=
  ((hg.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt

private lemma contDiffOn_deriv_of_contDiffOn_two {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) :
    ContDiffOn ℝ 1 (deriv f) s :=
  hf.deriv_of_isOpen hs (by decide)

private lemma hasDerivAt_sq {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ g y ^ 2) (2 * g x * g') x := by
  simp only [sq]
  convert hg.mul hg using 1
  ring

private lemma hasDerivAt_cube {x : ℝ} :
    HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id' x
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x * 1) x := hasDerivAt_sq h1
  have h3 : (fun y : ℝ ↦ y ^ 3) = fun y : ℝ ↦ y ^ 2 * y := by ext y; ring
  rw [h3]
  convert h2.mul h1 using 1
  ring

/-- If $s \subseteq \mathbb{R}$ is open, $p, q \in C^1(s)$, and $f$ solves
$f'' + p f' + q f = 0$ on $s$, then `laguerreDet f` is $C^1$ on $s$ without assuming $f \in C^3$. -/
theorem contDiffOn_laguerreDet_of_isLinearSecondOrderSolOn {p q f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hp : ContDiffOn ℝ 1 p s) (hq : ContDiffOn ℝ 1 q s)
    (hf : IsLinearSecondOrderSolOn p q s f) :
    ContDiffOn ℝ 1 (laguerreDet f) s := by
  have hf1 : ContDiffOn ℝ 1 f s := hf.contDiffOn.of_le (by decide)
  have hdf1 : ContDiffOn ℝ 1 (deriv f) s :=
    contDiffOn_deriv_of_contDiffOn_two hs hf.contDiffOn
  have hquad : ContDiffOn ℝ 1
      (fun y ↦ deriv f y ^ 2 + p y * deriv f y * f y + q y * (f y) ^ 2) s :=
    ((hdf1.pow 2).add ((hp.mul hdf1).mul hf1)).add (hq.mul (hf1.pow 2))
  exact hquad.congr fun y hy ↦ laguerreDet_eq_of_isLinearSecondOrderSolOn hf hy

/-- Pointwise derivative of `laguerreDet f` at $x \in s$ for a solution $f$ of
$f'' + p f' + q f = 0$ on an open set $s$ with $p, q \in C^1(s)$:
$v'(f)(x) = -p(x) v(f)(x) + p'(x) f'(x) f(x) + q'(x) f(x)^2$. -/
theorem hasDerivAt_laguerreDet_of_isLinearSecondOrderSolOn {p q f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hp : ContDiffOn ℝ 1 p s) (hq : ContDiffOn ℝ 1 q s)
    (hf : IsLinearSecondOrderSolOn p q s f) (hx : x ∈ s) :
    HasDerivAt (laguerreDet f)
      (-p x * laguerreDet f x + deriv p x * deriv f x * f x + deriv q x * (f x) ^ 2) x := by
  have hdf : HasDerivAt f (deriv f x) x :=
    hasDerivAt_of_contDiffOn_one hs (hf.contDiffOn.of_le (by decide)) hx
  have hdf' : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    hasDerivAt_of_contDiffOn_one hs (contDiffOn_deriv_of_contDiffOn_two hs hf.contDiffOn) hx
  have hdp : HasDerivAt p (deriv p x) x := hasDerivAt_of_contDiffOn_one hs hp hx
  have hdq : HasDerivAt q (deriv q x) x := hasDerivAt_of_contDiffOn_one hs hq hx
  have hquad : HasDerivAt
      (fun y ↦ deriv f y ^ 2 + p y * deriv f y * f y + q y * (f y) ^ 2)
      (-p x * laguerreDet f x + deriv p x * deriv f x * f x + deriv q x * (f x) ^ 2) x := by
    have h1 : HasDerivAt (fun y ↦ deriv f y ^ 2) (2 * deriv f x * deriv (deriv f) x) x :=
      hasDerivAt_sq hdf'
    have h2 : HasDerivAt (fun y ↦ p y * deriv f y * f y)
        ((deriv p x * deriv f x + p x * deriv (deriv f) x) * f x +
          p x * deriv f x * deriv f x) x :=
      (hdp.mul hdf').mul hdf
    have h3 : HasDerivAt (fun y ↦ q y * (f y) ^ 2)
        (deriv q x * (f x) ^ 2 + q x * (2 * f x * deriv f x)) x :=
      hdq.mul (hasDerivAt_sq hdf)
    convert (h1.add h2).add h3 using 1
    rw [hf.deriv_deriv_eq hx, laguerreDet_eq_of_isLinearSecondOrderSolOn hf hx]
    ring
  refine hquad.congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  exact laguerreDet_eq_of_isLinearSecondOrderSolOn hf hy

/-- Explicit `deriv` formula $v'(f)(x) = -p(x) v(f)(x) + p'(x) f'(x) f(x) + q'(x) f(x)^2$ for a
solution of $f'' + p f' + q f = 0$ on an open set $s$ with $p, q \in C^1(s)$. -/
theorem deriv_laguerreDet_of_isLinearSecondOrderSolOn {p q f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hp : ContDiffOn ℝ 1 p s) (hq : ContDiffOn ℝ 1 q s)
    (hf : IsLinearSecondOrderSolOn p q s f) (hx : x ∈ s) :
    deriv (laguerreDet f) x =
      -p x * laguerreDet f x + deriv p x * deriv f x * f x + deriv q x * (f x) ^ 2 :=
  (hasDerivAt_laguerreDet_of_isLinearSecondOrderSolOn hs hp hq hf hx).deriv

/-- First-order linear differential equation
$v'(f)(x) + p(x) v(f)(x) = p'(x) f'(x) f(x) + q'(x) f(x)^2$ satisfied by `laguerreDet f` on an
open set $s$ when $p, q \in C^1(s)$ and $f$ solves $f'' + p f' + q f = 0$ on $s$. -/
theorem deriv_laguerreDet_add_mul_of_isLinearSecondOrderSolOn {p q f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hp : ContDiffOn ℝ 1 p s) (hq : ContDiffOn ℝ 1 q s)
    (hf : IsLinearSecondOrderSolOn p q s f) (hx : x ∈ s) :
    deriv (laguerreDet f) x + p x * laguerreDet f x =
      deriv p x * deriv f x * f x + deriv q x * (f x) ^ 2 := by
  rw [deriv_laguerreDet_of_isLinearSecondOrderSolOn hs hp hq hf hx]
  ring

/-- For $p, q \in C^1(a, b)$ and any solution $f \in C^2(a, b)$ of $f'' + p f' + q f = 0$ on
$(a, b)$, one has $v'(f)(x) + p(x) v(f)(x) = p'(x) f'(x) f(x) + q'(x) f(x)^2$ for all
$x \in (a, b)$. -/
theorem deriv_laguerreDet_add_mul_Ioo {p q f : ℝ → ℝ} {a b x : ℝ}
    (hp : ContDiffOn ℝ 1 p (Ioo a b)) (hq : ContDiffOn ℝ 1 q (Ioo a b))
    (hf : IsLinearSecondOrderSolOn p q (Ioo a b) f) (hx : x ∈ Ioo a b) :
    deriv (laguerreDet f) x + p x * laguerreDet f x =
      deriv p x * deriv f x * f x + deriv q x * (f x) ^ 2 :=
  deriv_laguerreDet_add_mul_of_isLinearSecondOrderSolOn isOpen_Ioo hp hq hf hx

/-! ### Zero-drift equations $f'' + q f = 0$ and monotonicity equivalence -/

/-- For a solution $f$ of the zero-drift equation $f'' + q f = 0$ on an open set $s$ with
$q \in C^1(s)$, `laguerreDet f` has derivative $q'(x) f(x)^2$ at every $x \in s$. -/
theorem hasDerivAt_laguerreDet_of_zero_drift {q f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hq : ContDiffOn ℝ 1 q s)
    (hf : IsLinearSecondOrderSolOn 0 q s f) (hx : x ∈ s) :
    HasDerivAt (laguerreDet f) (deriv q x * (f x) ^ 2) x := by
  have h := hasDerivAt_laguerreDet_of_isLinearSecondOrderSolOn
    (p := 0) hs contDiffOn_const hq hf hx
  have hd0 : deriv (0 : ℝ → ℝ) x = 0 := deriv_const x (0 : ℝ)
  have hp0 : (0 : ℝ → ℝ) x = 0 := rfl
  convert h using 1
  rw [hd0, hp0]
  ring

/-- Pointwise derivative $v'(f)(x) = q'(x) f(x)^2$ for a solution $f$ of $f'' + q f = 0$ on an
open set $s$ with $q \in C^1(s)$. -/
theorem deriv_laguerreDet_of_zero_drift {q f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hq : ContDiffOn ℝ 1 q s)
    (hf : IsLinearSecondOrderSolOn 0 q s f) (hx : x ∈ s) :
    deriv (laguerreDet f) x = deriv q x * (f x) ^ 2 :=
  (hasDerivAt_laguerreDet_of_zero_drift hs hq hf hx).deriv

/-- Specialization of `deriv_laguerreDet_of_zero_drift` to an open interval $(a, b)$. -/
theorem deriv_laguerreDet_of_zero_drift_Ioo {q f : ℝ → ℝ} {a b x : ℝ}
    (hq : ContDiffOn ℝ 1 q (Ioo a b))
    (hf : IsLinearSecondOrderSolOn 0 q (Ioo a b) f) (hx : x ∈ Ioo a b) :
    deriv (laguerreDet f) x = deriv q x * (f x) ^ 2 :=
  deriv_laguerreDet_of_zero_drift isOpen_Ioo hq hf hx

/-- If $s \subseteq \mathbb{R}$ is open, $q \in C^1(s)$, $f$ solves $f'' + q f = 0$ on $s$, and
$q$ is monotone increasing on a convex subset $t \subseteq s$, then `laguerreDet f` is monotone
increasing on $t$. -/
theorem monotoneOn_laguerreDet_of_monotoneOn {q f : ℝ → ℝ} {s t : Set ℝ}
    (hs : IsOpen s) (hq : ContDiffOn ℝ 1 q s)
    (hf : IsLinearSecondOrderSolOn 0 q s f)
    (ht_conv : Convex ℝ t) (hts : t ⊆ s)
    (hq_mono : MonotoneOn q t) :
    MonotoneOn (laguerreDet f) t := by
  refine monotoneOn_of_deriv_nonneg ht_conv
    (fun x hx ↦
      (hasDerivAt_laguerreDet_of_zero_drift hs hq hf (hts hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦
      (hasDerivAt_laguerreDet_of_zero_drift hs hq hf (hts (interior_subset hx))).differentiableAt
        |>.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [deriv_laguerreDet_of_zero_drift hs hq hf (hts (interior_subset hx))]
  have hq' : 0 ≤ deriv q x := by
    have hdw : 0 ≤ derivWithin q t x := hq_mono.derivWithin_nonneg
    rwa [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)] at hdw
  exact mul_nonneg hq' (sq_nonneg _)

/-- If $s \subseteq \mathbb{R}$ is open, $q \in C^1(s)$, $f$ solves $f'' + q f = 0$ on $s$, and
$q$ is monotone decreasing on a convex subset $t \subseteq s$, then `laguerreDet f` is monotone
decreasing on $t$. -/
theorem antitoneOn_laguerreDet_of_antitoneOn {q f : ℝ → ℝ} {s t : Set ℝ}
    (hs : IsOpen s) (hq : ContDiffOn ℝ 1 q s)
    (hf : IsLinearSecondOrderSolOn 0 q s f)
    (ht_conv : Convex ℝ t) (hts : t ⊆ s)
    (hq_anti : AntitoneOn q t) :
    AntitoneOn (laguerreDet f) t := by
  refine antitoneOn_of_deriv_nonpos ht_conv
    (fun x hx ↦
      (hasDerivAt_laguerreDet_of_zero_drift hs hq hf (hts hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦
      (hasDerivAt_laguerreDet_of_zero_drift hs hq hf (hts (interior_subset hx))).differentiableAt
        |>.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [deriv_laguerreDet_of_zero_drift hs hq hf (hts (interior_subset hx))]
  have hq' : deriv q x ≤ 0 := by
    have hdw : derivWithin q t x ≤ 0 := hq_anti.derivWithin_nonpos
    rwa [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)] at hdw
  exact mul_nonpos_of_nonpos_of_nonneg hq' (sq_nonneg _)

private lemma false_of_deriv_q_mul_deriv_laguerreDet_nonpos {q f : ℝ → ℝ} {s t : Set ℝ} {x₀ : ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hq : ContDiffOn ℝ 1 q s)
    (hf_sol : IsLinearSecondOrderSolOn 0 q s f)
    (hf : ∃ x ∈ s, f x ≠ 0)
    (hts : t ⊆ s) (hx₀ : x₀ ∈ interior t)
    (hdq_ne : deriv q x₀ ≠ 0)
    (hsign : ∀ y ∈ interior t, deriv q x₀ * deriv (laguerreDet f) y ≤ 0) :
    False := by
  have hx₀_s : x₀ ∈ s := hts (interior_subset hx₀)
  have hcont_dq : ContinuousAt (deriv q) x₀ :=
    (hq.continuousOn_deriv_of_isOpen hs_open le_rfl).continuousAt (hs_open.mem_nhds hx₀_s)
  have hpos : 0 < deriv q x₀ * deriv q x₀ := mul_self_pos.mpr hdq_ne
  have hev_pos : ∀ᶠ y in 𝓝 x₀, 0 < deriv q x₀ * deriv q y :=
    (continuousAt_const.mul hcont_dq).eventually (lt_mem_nhds hpos)
  have hev_zero : f =ᶠ[𝓝 x₀] (0 : ℝ → ℝ) := by
    filter_upwards [isOpen_interior.mem_nhds hx₀, hev_pos] with y hy_int hy_pos
    have hy_s : y ∈ s := hts (interior_subset hy_int)
    have hnonpos : (deriv q x₀ * deriv q y) * (f y) ^ 2 ≤ 0 := by
      have h := hsign y hy_int
      rwa [deriv_laguerreDet_of_zero_drift hs_open hq hf_sol hy_s, ← mul_assoc] at h
    have hsq_zero : (f y) ^ 2 = 0 := by nlinarith [sq_nonneg (f y)]
    exact sq_eq_zero_iff.mp hsq_zero
  have hf₀ : f x₀ = 0 := hev_zero.eq_of_nhds
  have hf'₀ : deriv f x₀ = 0 := by simpa using hev_zero.deriv_eq
  obtain ⟨z, hz, hfz⟩ := hf
  exact hfz (eq_zero_on_of_isLinearSecondOrderSolOn hs_open hs_conv continuousOn_const
    hq.continuousOn hf_sol hx₀_s hf₀ hf'₀ z hz)

/-- On an open convex domain $s \subseteq \mathbb{R}$ with $q \in C^1(s)$, if $f$ is a nontrivial
solution of $f'' + q f = 0$ on $s$, then on any convex subset $t \subseteq s$, `laguerreDet f` is
monotone increasing if and only if $q$ is monotone increasing. -/
theorem monotoneOn_laguerreDet_iff_monotoneOn_of_isOpen {q f : ℝ → ℝ} {s t : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hq : ContDiffOn ℝ 1 q s)
    (hf_sol : IsLinearSecondOrderSolOn 0 q s f)
    (hf : ∃ x ∈ s, f x ≠ 0)
    (ht_conv : Convex ℝ t) (hts : t ⊆ s) :
    MonotoneOn (laguerreDet f) t ↔ MonotoneOn q t := by
  refine ⟨fun hv_mono ↦ ?_, monotoneOn_laguerreDet_of_monotoneOn hs_open hq hf_sol ht_conv hts⟩
  refine monotoneOn_of_deriv_nonneg ht_conv (hq.continuousOn.mono hts)
    (fun x hx ↦ (hasDerivAt_of_contDiffOn_one hs_open hq (hts (interior_subset hx)))
      |>.differentiableAt.differentiableWithinAt)
    fun x₀ hx₀ ↦ ?_
  by_contra! hneg
  refine false_of_deriv_q_mul_deriv_laguerreDet_nonpos hs_open hs_conv hq hf_sol hf hts hx₀
    hneg.ne fun y hy ↦ ?_
  have hvy : 0 ≤ deriv (laguerreDet f) y := by
    have hdw : 0 ≤ derivWithin (laguerreDet f) t y := hv_mono.derivWithin_nonneg
    rwa [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy)] at hdw
  exact mul_nonpos_of_nonpos_of_nonneg hneg.le hvy

/-- On an open convex domain $s \subseteq \mathbb{R}$ with $q \in C^1(s)$, if $f$ is a nontrivial
solution of $f'' + q f = 0$ on $s$, then on any convex subset $t \subseteq s$, `laguerreDet f` is
monotone decreasing if and only if $q$ is monotone decreasing. -/
theorem antitoneOn_laguerreDet_iff_antitoneOn_of_isOpen {q f : ℝ → ℝ} {s t : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hq : ContDiffOn ℝ 1 q s)
    (hf_sol : IsLinearSecondOrderSolOn 0 q s f)
    (hf : ∃ x ∈ s, f x ≠ 0)
    (ht_conv : Convex ℝ t) (hts : t ⊆ s) :
    AntitoneOn (laguerreDet f) t ↔ AntitoneOn q t := by
  refine ⟨fun hv_anti ↦ ?_, antitoneOn_laguerreDet_of_antitoneOn hs_open hq hf_sol ht_conv hts⟩
  refine antitoneOn_of_deriv_nonpos ht_conv (hq.continuousOn.mono hts)
    (fun x hx ↦ (hasDerivAt_of_contDiffOn_one hs_open hq (hts (interior_subset hx)))
      |>.differentiableAt.differentiableWithinAt)
    fun x₀ hx₀ ↦ ?_
  by_contra! hpos
  refine false_of_deriv_q_mul_deriv_laguerreDet_nonpos hs_open hs_conv hq hf_sol hf hts hx₀
    hpos.ne' fun y hy ↦ ?_
  have hvy : deriv (laguerreDet f) y ≤ 0 := by
    have hdw : derivWithin (laguerreDet f) t y ≤ 0 := hv_anti.derivWithin_nonpos
    rwa [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy)] at hdw
  exact mul_nonpos_of_nonneg_of_nonpos hpos.le hvy

/-- For $q \in C^1(a, b)$ and a nontrivial solution $f \in C^2(a, b)$ of $f'' + q f = 0$ on
$(a, b)$, `laguerreDet f` is monotone increasing on a subinterval $(c, d) \subseteq (a, b)$ if and
only if $q$ is monotone increasing on $(c, d)$. -/
theorem monotoneOn_laguerreDet_iff_monotoneOn_Ioo {q f : ℝ → ℝ} {a b c d : ℝ}
    (hq : ContDiffOn ℝ 1 q (Ioo a b))
    (hf_sol : IsLinearSecondOrderSolOn 0 q (Ioo a b) f)
    (hf : ∃ x ∈ Ioo a b, f x ≠ 0)
    (hsub : Ioo c d ⊆ Ioo a b) :
    MonotoneOn (laguerreDet f) (Ioo c d) ↔ MonotoneOn q (Ioo c d) :=
  monotoneOn_laguerreDet_iff_monotoneOn_of_isOpen isOpen_Ioo (convex_Ioo a b) hq hf_sol hf
    (convex_Ioo c d) hsub

/-- For $q \in C^1(a, b)$ and a nontrivial solution $f \in C^2(a, b)$ of $f'' + q f = 0$ on
$(a, b)$, `laguerreDet f` is monotone decreasing on a subinterval $(c, d) \subseteq (a, b)$ if and
only if $q$ is monotone decreasing on $(c, d)$. -/
theorem antitoneOn_laguerreDet_iff_antitoneOn_Ioo {q f : ℝ → ℝ} {a b c d : ℝ}
    (hq : ContDiffOn ℝ 1 q (Ioo a b))
    (hf_sol : IsLinearSecondOrderSolOn 0 q (Ioo a b) f)
    (hf : ∃ x ∈ Ioo a b, f x ≠ 0)
    (hsub : Ioo c d ⊆ Ioo a b) :
    AntitoneOn (laguerreDet f) (Ioo c d) ↔ AntitoneOn q (Ioo c d) :=
  antitoneOn_laguerreDet_iff_antitoneOn_of_isOpen isOpen_Ioo (convex_Ioo a b) hq hf_sol hf
    (convex_Ioo c d) hsub

/-- Sharpness witness for the nontriviality hypothesis $\exists x \in (a, b),\, f(x) \ne 0$ in
`monotoneOn_laguerreDet_iff_monotoneOn_Ioo`: on $(0, 1)$, $q(x) = -x$ is $C^1$ and $f = 0$ solves
$f'' + q f = 0$ with $v(0) = 0$ monotone increasing on $(0, 1)$, whereas $q$ is not monotone
increasing on $(0, 1)$. -/
theorem not_monotoneOn_neg_of_laguerreDet_zero_sol :
    ContDiffOn ℝ 1 (fun x : ℝ ↦ -x) (Ioo 0 1) ∧
      IsLinearSecondOrderSolOn 0 (fun x : ℝ ↦ -x) (Ioo 0 1) 0 ∧
      MonotoneOn (laguerreDet 0) (Ioo 0 1) ∧
      ¬ MonotoneOn (fun x : ℝ ↦ -x) (Ioo 0 1) := by
  refine ⟨contDiffOn_id.neg, isLinearSecondOrderSolOn_zero 0 _ (Ioo 0 1), ?_, ?_⟩
  · intro x _ y _ _
    simp
  · intro hmono
    have hle := hmono (show (1 / 4 : ℝ) ∈ Ioo 0 1 by norm_num)
      (show (3 / 4 : ℝ) ∈ Ioo 0 1 by norm_num) (by norm_num)
    linarith

/-! ### Integrating-factor derivative identity and monotonicity for $f'' + p f' + q f = 0$ -/

/-- Pointwise derivative of $\frac{e^{P(x)}}{p(x)} v(f)(x)$ at $x \in s$ when $s$ is open,
$p, q \in C^1(s)$ with $p \ne 0$ on $s$, $P$ is an antiderivative of $p$ on $s$, and $f$ solves
$f'' + p f' + q f = 0$ on $s$. -/
theorem hasDerivAt_exp_div_mul_laguerreDet {p q P f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hp : ContDiffOn ℝ 1 p s) (hq : ContDiffOn ℝ 1 q s)
    (hp_ne : ∀ y ∈ s, p y ≠ 0) (hP : ∀ y ∈ s, HasDerivAt P (p y) y)
    (hf : IsLinearSecondOrderSolOn p q s f) (hx : x ∈ s) :
    HasDerivAt (fun t ↦ Real.exp (P t) / p t * laguerreDet f t)
      (Real.exp (P x) / p x ^ 2 *
        (-deriv p x * deriv f x ^ 2 -
          (deriv p x * q x - p x * deriv q x) * (f x) ^ 2)) x := by
  have hdp : HasDerivAt p (deriv p x) x := hasDerivAt_of_contDiffOn_one hs hp hx
  have hexp : HasDerivAt (fun t ↦ Real.exp (P t)) (Real.exp (P x) * p x) x := (hP x hx).exp
  have hquot : HasDerivAt (fun t ↦ Real.exp (P t) / p t)
      ((Real.exp (P x) * p x * p x - Real.exp (P x) * deriv p x) / p x ^ 2) x :=
    hexp.div hdp (hp_ne x hx)
  have hv : HasDerivAt (laguerreDet f)
      (-p x * laguerreDet f x + deriv p x * deriv f x * f x + deriv q x * (f x) ^ 2) x :=
    hasDerivAt_laguerreDet_of_isLinearSecondOrderSolOn hs hp hq hf hx
  convert hquot.mul hv using 1
  have hne : p x ≠ 0 := hp_ne x hx
  rw [laguerreDet_eq_of_isLinearSecondOrderSolOn hf hx]
  field_simp [hne]
  ring

/-- Explicit `deriv` formula for $\frac{e^{P(x)}}{p(x)} v(f)(x)$ on an open set $s$. -/
theorem deriv_exp_div_mul_laguerreDet {p q P f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hp : ContDiffOn ℝ 1 p s) (hq : ContDiffOn ℝ 1 q s)
    (hp_ne : ∀ y ∈ s, p y ≠ 0) (hP : ∀ y ∈ s, HasDerivAt P (p y) y)
    (hf : IsLinearSecondOrderSolOn p q s f) (hx : x ∈ s) :
    deriv (fun t ↦ Real.exp (P t) / p t * laguerreDet f t) x =
      Real.exp (P x) / p x ^ 2 *
        (-deriv p x * deriv f x ^ 2 -
          (deriv p x * q x - p x * deriv q x) * (f x) ^ 2) :=
  (hasDerivAt_exp_div_mul_laguerreDet hs hp hq hp_ne hP hf hx).deriv

/-- Weighted derivative identity
$p(x)^2 e^{-P(x)} \frac{d}{dx}\bigl(\frac{e^P}{p} v(f)\bigr)(x)
= -p'(x) f'(x)^2 - (p'(x) q(x) - p(x) q'(x)) f(x)^2$ on an open set $s \subseteq \mathbb{R}$. -/
theorem sq_mul_exp_neg_mul_deriv_exp_div_mul_laguerreDet {p q P f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hp : ContDiffOn ℝ 1 p s) (hq : ContDiffOn ℝ 1 q s)
    (hp_ne : ∀ y ∈ s, p y ≠ 0) (hP : ∀ y ∈ s, HasDerivAt P (p y) y)
    (hf : IsLinearSecondOrderSolOn p q s f) (hx : x ∈ s) :
    p x ^ 2 * Real.exp (-P x) *
        deriv (fun t ↦ Real.exp (P t) / p t * laguerreDet f t) x =
      -deriv p x * deriv f x ^ 2 -
        (deriv p x * q x - p x * deriv q x) * (f x) ^ 2 := by
  rw [deriv_exp_div_mul_laguerreDet hs hp hq hp_ne hP hf hx]
  have hne : p x ≠ 0 := hp_ne x hx
  have hexp : Real.exp (-P x) * Real.exp (P x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    p x ^ 2 * Real.exp (-P x) *
        (Real.exp (P x) / p x ^ 2 *
          (-deriv p x * deriv f x ^ 2 -
            (deriv p x * q x - p x * deriv q x) * (f x) ^ 2))
        = (Real.exp (-P x) * Real.exp (P x)) * (p x ^ 2 / p x ^ 2) *
            (-deriv p x * deriv f x ^ 2 -
              (deriv p x * q x - p x * deriv q x) * (f x) ^ 2) := by ring
    _ = -deriv p x * deriv f x ^ 2 -
          (deriv p x * q x - p x * deriv q x) * (f x) ^ 2 := by
        rw [hexp, div_self (pow_ne_zero 2 hne)]
        ring

/-- For $p, q \in C^1(a, b)$ with $p(x) \ne 0$ on $(a, b)$, an antiderivative $P$ satisfying
$P'(x) = p(x)$ on $(a, b)$, and any solution $f \in C^2(a, b)$ of $f'' + p f' + q f = 0$ on
$(a, b)$, one has
$p(x)^2 e^{-P(x)} \frac{d}{dx}\bigl(\frac{e^P}{p} v(f)\bigr)(x)
= -p'(x) f'(x)^2 - (p'(x) q(x) - p(x) q'(x)) f(x)^2$ for all $x \in (a, b)$. -/
theorem sq_mul_exp_neg_mul_deriv_exp_div_mul_laguerreDet_Ioo
    {p q P f : ℝ → ℝ} {a b x : ℝ}
    (hp : ContDiffOn ℝ 1 p (Ioo a b)) (hq : ContDiffOn ℝ 1 q (Ioo a b))
    (hp_ne : ∀ y ∈ Ioo a b, p y ≠ 0) (hP : ∀ y ∈ Ioo a b, HasDerivAt P (p y) y)
    (hf : IsLinearSecondOrderSolOn p q (Ioo a b) f) (hx : x ∈ Ioo a b) :
    p x ^ 2 * Real.exp (-P x) *
        deriv (fun t ↦ Real.exp (P t) / p t * laguerreDet f t) x =
      -deriv p x * deriv f x ^ 2 -
        (deriv p x * q x - p x * deriv q x) * (f x) ^ 2 :=
  sq_mul_exp_neg_mul_deriv_exp_div_mul_laguerreDet isOpen_Ioo hp hq hp_ne hP hf hx

/-- On an open convex set $s \subseteq \mathbb{R}$, if $p, q \in C^1(s)$ with $p \ne 0$ on $s$,
$P' = p$ on $s$, $f$ solves $f'' + p f' + q f = 0$ on $s$, and $p' \le 0$ and
$p' q - q' p \le 0$ on $s$, then $\frac{e^P}{p} v(f)$ is monotone increasing on $s$. -/
theorem monotoneOn_exp_div_mul_laguerreDet {p q P f : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hp : ContDiffOn ℝ 1 p s) (hq : ContDiffOn ℝ 1 q s)
    (hp_ne : ∀ x ∈ s, p x ≠ 0) (hP : ∀ x ∈ s, HasDerivAt P (p x) x)
    (hf : IsLinearSecondOrderSolOn p q s f)
    (hp' : ∀ x ∈ s, deriv p x ≤ 0)
    (hpq : ∀ x ∈ s, deriv p x * q x - deriv q x * p x ≤ 0) :
    MonotoneOn (fun x ↦ Real.exp (P x) / p x * laguerreDet f x) s := by
  refine monotoneOn_of_deriv_nonneg hs_conv
    (fun x hx ↦
      (hasDerivAt_exp_div_mul_laguerreDet hs_open hp hq hp_ne hP hf hx)
        |>.continuousAt.continuousWithinAt)
    (fun x hx ↦
      (hasDerivAt_exp_div_mul_laguerreDet hs_open hp hq hp_ne hP hf (interior_subset hx))
        |>.differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  have hxs : x ∈ s := interior_subset hx
  rw [deriv_exp_div_mul_laguerreDet hs_open hp hq hp_ne hP hf hxs]
  refine mul_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
  nlinarith [hp' x hxs, hpq x hxs, sq_nonneg (deriv f x), sq_nonneg (f x)]

/-- Specialization of `monotoneOn_exp_div_mul_laguerreDet` to an open interval $(a, b)$: if
$p' \le 0$ and $p' q - q' p \le 0$ on $(a, b)$, then $\frac{e^P}{p} v(f)$ is monotone increasing
on $(a, b)$. -/
theorem monotoneOn_exp_div_mul_laguerreDet_Ioo {p q P f : ℝ → ℝ} {a b : ℝ}
    (hp : ContDiffOn ℝ 1 p (Ioo a b)) (hq : ContDiffOn ℝ 1 q (Ioo a b))
    (hp_ne : ∀ x ∈ Ioo a b, p x ≠ 0) (hP : ∀ x ∈ Ioo a b, HasDerivAt P (p x) x)
    (hf : IsLinearSecondOrderSolOn p q (Ioo a b) f)
    (hp' : ∀ x ∈ Ioo a b, deriv p x ≤ 0)
    (hpq : ∀ x ∈ Ioo a b, deriv p x * q x - deriv q x * p x ≤ 0) :
    MonotoneOn (fun x ↦ Real.exp (P x) / p x * laguerreDet f x) (Ioo a b) :=
  monotoneOn_exp_div_mul_laguerreDet isOpen_Ioo (convex_Ioo a b) hp hq hp_ne hP hf hp' hpq

/-- On an open convex set $s \subseteq \mathbb{R}$, if $p, q \in C^1(s)$ with $p \ne 0$ on $s$,
$P' = p$ on $s$, $f$ solves $f'' + p f' + q f = 0$ on $s$, and $p' \ge 0$ and
$p' q - q' p \ge 0$ on $s$, then $\frac{e^P}{p} v(f)$ is monotone decreasing on $s$. -/
theorem antitoneOn_exp_div_mul_laguerreDet {p q P f : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hp : ContDiffOn ℝ 1 p s) (hq : ContDiffOn ℝ 1 q s)
    (hp_ne : ∀ x ∈ s, p x ≠ 0) (hP : ∀ x ∈ s, HasDerivAt P (p x) x)
    (hf : IsLinearSecondOrderSolOn p q s f)
    (hp' : ∀ x ∈ s, 0 ≤ deriv p x)
    (hpq : ∀ x ∈ s, 0 ≤ deriv p x * q x - deriv q x * p x) :
    AntitoneOn (fun x ↦ Real.exp (P x) / p x * laguerreDet f x) s := by
  refine antitoneOn_of_deriv_nonpos hs_conv
    (fun x hx ↦
      (hasDerivAt_exp_div_mul_laguerreDet hs_open hp hq hp_ne hP hf hx)
        |>.continuousAt.continuousWithinAt)
    (fun x hx ↦
      (hasDerivAt_exp_div_mul_laguerreDet hs_open hp hq hp_ne hP hf (interior_subset hx))
        |>.differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  have hxs : x ∈ s := interior_subset hx
  rw [deriv_exp_div_mul_laguerreDet hs_open hp hq hp_ne hP hf hxs]
  refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
  nlinarith [hp' x hxs, hpq x hxs, sq_nonneg (deriv f x), sq_nonneg (f x)]

/-- Specialization of `antitoneOn_exp_div_mul_laguerreDet` to an open interval $(a, b)$: if
$p' \ge 0$ and $p' q - q' p \ge 0$ on $(a, b)$, then $\frac{e^P}{p} v(f)$ is monotone decreasing
on $(a, b)$. -/
theorem antitoneOn_exp_div_mul_laguerreDet_Ioo {p q P f : ℝ → ℝ} {a b : ℝ}
    (hp : ContDiffOn ℝ 1 p (Ioo a b)) (hq : ContDiffOn ℝ 1 q (Ioo a b))
    (hp_ne : ∀ x ∈ Ioo a b, p x ≠ 0) (hP : ∀ x ∈ Ioo a b, HasDerivAt P (p x) x)
    (hf : IsLinearSecondOrderSolOn p q (Ioo a b) f)
    (hp' : ∀ x ∈ Ioo a b, 0 ≤ deriv p x)
    (hpq : ∀ x ∈ Ioo a b, 0 ≤ deriv p x * q x - deriv q x * p x) :
    AntitoneOn (fun x ↦ Real.exp (P x) / p x * laguerreDet f x) (Ioo a b) :=
  antitoneOn_exp_div_mul_laguerreDet isOpen_Ioo (convex_Ioo a b) hp hq hp_ne hP hf hp' hpq

/-! ### Canonical Bessel benchmarks on $(0, \infty)$ -/

private lemma hasDerivAt_sin_sub_mul_cos (y : ℝ) :
    HasDerivAt (fun t ↦ Real.sin t - t * Real.cos t) (y * Real.sin y) y := by
  have h1 : HasDerivAt (fun t ↦ Real.sin t) (Real.cos y) y := Real.hasDerivAt_sin y
  have h2 : HasDerivAt (fun t ↦ t * Real.cos t) (1 * Real.cos y + y * -Real.sin y) y :=
    (hasDerivAt_id' y).mul (Real.hasDerivAt_cos y)
  convert h1.sub h2 using 1
  ring

/-- The Riccati-Bessel function $g(x) = \frac{\sin x - x \cos x}{x}$ of order $1$ solves the
zero-drift differential equation $g''(x) + \bigl(1 - \frac{2}{x^2}\bigr) g(x) = 0$ on $(0, \infty)$.
-/
theorem isLinearSecondOrderSolOn_riccatiBesselOne :
    IsLinearSecondOrderSolOn 0 (fun x ↦ 1 - 2 / x ^ 2) (Ioi 0)
      (fun x ↦ (Real.sin x - x * Real.cos x) / x) := by
  rw [isLinearSecondOrderSolOn_iff]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · exact ((Real.contDiff_sin.contDiffOn.sub
      (contDiffOn_id.mul Real.contDiff_cos.contDiffOn)).div contDiffOn_id fun y hy ↦ hy.ne')
  · have hd1_ev : deriv (fun t ↦ (Real.sin t - t * Real.cos t) / t) =ᶠ[𝓝 x]
        fun y ↦ ((y ^ 2 - 1) * Real.sin y + y * Real.cos y) / y ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      have hy_ne : y ≠ 0 := hy.ne'
      have hquot : HasDerivAt (fun t ↦ (Real.sin t - t * Real.cos t) / t)
          (((y ^ 2 - 1) * Real.sin y + y * Real.cos y) / y ^ 2) y := by
        convert (hasDerivAt_sin_sub_mul_cos y).div (hasDerivAt_id' y) hy_ne using 1
        field_simp [hy_ne]
        ring
      exact hquot.deriv
    have hd2 : HasDerivAt (fun y ↦ ((y ^ 2 - 1) * Real.sin y + y * Real.cos y) / y ^ 2)
        ((-(x ^ 2 - 2) * Real.sin x + (x ^ 2 - 2) * x * Real.cos x) / x ^ 3) x := by
      have hx_ne : x ≠ 0 := hx.ne'
      have hnum : HasDerivAt (fun y ↦ (y ^ 2 - 1) * Real.sin y + y * Real.cos y)
          (x * Real.sin x + x ^ 2 * Real.cos x) x := by
        have hp1 : HasDerivAt (fun y ↦ y ^ 2 - 1) (2 * x * 1) x :=
          (hasDerivAt_sq (hasDerivAt_id' x)).sub_const (1 : ℝ)
        have hterm1 : HasDerivAt (fun y ↦ (y ^ 2 - 1) * Real.sin y)
            ((2 * x * 1) * Real.sin x + (x ^ 2 - 1) * Real.cos x) x :=
          hp1.mul (Real.hasDerivAt_sin x)
        have hterm2 : HasDerivAt (fun y ↦ y * Real.cos y)
            (1 * Real.cos x + x * -Real.sin x) x :=
          (hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)
        convert hterm1.add hterm2 using 1
        ring
      have hden : HasDerivAt (fun y ↦ y ^ 2) (2 * x * 1) x := hasDerivAt_sq (hasDerivAt_id' x)
      convert hnum.div hden (pow_ne_zero 2 hx_ne) using 1
      field_simp [hx_ne]
      ring
    have hx_ne : x ≠ 0 := hx.ne'
    rw [hd1_ev.deriv_eq, hd2.deriv]
    change (-(x ^ 2 - 2) * Real.sin x + (x ^ 2 - 2) * x * Real.cos x) / x ^ 3 +
      0 * deriv (fun t ↦ (Real.sin t - t * Real.cos t) / t) x +
      (1 - 2 / x ^ 2) * ((Real.sin x - x * Real.cos x) / x) = 0
    field_simp [hx_ne]
    ring

/-- Concrete non-vacuity check for `monotoneOn_laguerreDet_iff_monotoneOn_of_isOpen` on
$(0, \infty)$ using the Riccati-Bessel function $g(x) = \frac{\sin x - x \cos x}{x}$. -/
theorem monotoneOn_laguerreDet_riccatiBesselOne :
    MonotoneOn (laguerreDet (fun x ↦ (Real.sin x - x * Real.cos x) / x)) (Ioi 0) := by
  have hq_c1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ 1 - 2 / x ^ 2) (Ioi 0) :=
    contDiffOn_const.sub
      (contDiffOn_const.div (contDiffOn_id.pow 2) fun y hy ↦ pow_ne_zero 2 hy.ne')
  have hg_ne : ∃ x ∈ Ioi (0 : ℝ), (Real.sin x - x * Real.cos x) / x ≠ 0 := by
    refine ⟨Real.pi, Real.pi_pos, ?_⟩
    rw [Real.sin_pi, Real.cos_pi]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hval : (0 - Real.pi * -1) / Real.pi = 1 := by
      field_simp [hpi]
      ring
    rw [hval]
    exact one_ne_zero
  rw [monotoneOn_laguerreDet_iff_monotoneOn_of_isOpen isOpen_Ioi (convex_Ioi 0) hq_c1
    isLinearSecondOrderSolOn_riccatiBesselOne hg_ne (convex_Ioi 0) Subset.rfl]
  intro x hx y _ hxy
  have hx_pos : 0 < x := hx
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hle : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx_pos.le hxy 2
  have hdiv : 2 / y ^ 2 ≤ 2 / x ^ 2 := div_le_div_of_nonneg_left (by norm_num) hx2 hle
  linarith

/-- The spherical Bessel function $j_1(x) = \frac{\sin x - x \cos x}{x^2}$ of order $1$ solves the
spherical Bessel differential equation
$j_1''(x) + \frac{2}{x} j_1'(x) + \bigl(1 - \frac{2}{x^2}\bigr) j_1(x) = 0$ on $(0, \infty)$. -/
theorem isLinearSecondOrderSolOn_sphericalBesselOne :
    IsLinearSecondOrderSolOn (fun x ↦ 2 / x) (fun x ↦ 1 - 2 / x ^ 2) (Ioi 0)
      (fun x ↦ (Real.sin x - x * Real.cos x) / x ^ 2) := by
  rw [isLinearSecondOrderSolOn_iff]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · exact (Real.contDiff_sin.contDiffOn.sub
      (contDiffOn_id.mul Real.contDiff_cos.contDiffOn)).div
      (contDiffOn_id.pow 2) fun y hy ↦ pow_ne_zero 2 hy.ne'
  · have hx_ne : x ≠ 0 := hx.ne'
    have hd1_fn : ∀ y ∈ Ioi (0 : ℝ),
        HasDerivAt (fun t ↦ (Real.sin t - t * Real.cos t) / t ^ 2)
          (((y ^ 2 - 2) * Real.sin y + 2 * y * Real.cos y) / y ^ 3) y := by
      intro y hy
      have hy_ne : y ≠ 0 := hy.ne'
      have hden : HasDerivAt (fun t ↦ t ^ 2) (2 * y * 1) y := hasDerivAt_sq (hasDerivAt_id' y)
      convert (hasDerivAt_sin_sub_mul_cos y).div hden (pow_ne_zero 2 hy_ne) using 1
      field_simp [hy_ne]
      ring
    have hd1_ev : deriv (fun t ↦ (Real.sin t - t * Real.cos t) / t ^ 2) =ᶠ[𝓝 x]
        fun y ↦ ((y ^ 2 - 2) * Real.sin y + 2 * y * Real.cos y) / y ^ 3 := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact (hd1_fn y hy).deriv
    have hd2 : HasDerivAt (fun y ↦ ((y ^ 2 - 2) * Real.sin y + 2 * y * Real.cos y) / y ^ 3)
        (((x ^ 2 - 6) * x * Real.cos x - 3 * (x ^ 2 - 2) * Real.sin x) / x ^ 4) x := by
      have hnum : HasDerivAt (fun y ↦ (y ^ 2 - 2) * Real.sin y + 2 * y * Real.cos y)
          (x ^ 2 * Real.cos x) x := by
        have hp1 : HasDerivAt (fun y ↦ y ^ 2 - 2) (2 * x * 1) x :=
          (hasDerivAt_sq (hasDerivAt_id' x)).sub_const (2 : ℝ)
        have hterm1 : HasDerivAt (fun y ↦ (y ^ 2 - 2) * Real.sin y)
            ((2 * x * 1) * Real.sin x + (x ^ 2 - 2) * Real.cos x) x :=
          hp1.mul (Real.hasDerivAt_sin x)
        have hterm2 : HasDerivAt (fun y ↦ 2 * y * Real.cos y)
            (2 * 1 * Real.cos x + 2 * x * -Real.sin x) x :=
          ((hasDerivAt_id' x).const_mul 2).mul (Real.hasDerivAt_cos x)
        convert hterm1.add hterm2 using 1
        ring
      convert hnum.div hasDerivAt_cube (pow_ne_zero 3 hx_ne) using 1
      field_simp [hx_ne]
      ring
    rw [(hd1_fn x hx).deriv, hd1_ev.deriv_eq, hd2.deriv]
    field_simp [hx_ne]
    ring

/-- Concrete non-vacuity check for `monotoneOn_exp_div_mul_laguerreDet` on $(0, \infty)$ applied to
the spherical Bessel equation $j_1'' + \frac{2}{x} j_1' + \bigl(1 - \frac{2}{x^2}\bigr) j_1 = 0$
with $p(x) = \frac{2}{x}$, $q(x) = 1 - \frac{2}{x^2}$, and antiderivative $P(x) = 2 \log x$. -/
theorem monotoneOn_exp_div_mul_laguerreDet_sphericalBesselOne :
    MonotoneOn
      (fun x ↦ Real.exp (2 * Real.log x) / (2 / x) *
        laguerreDet (fun t ↦ (Real.sin t - t * Real.cos t) / t ^ 2) x)
      (Ioi 0) := by
  have hp_c1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ 2 / x) (Ioi 0) :=
    contDiffOn_const.div contDiffOn_id fun y hy ↦ hy.ne'
  have hq_c1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ 1 - 2 / x ^ 2) (Ioi 0) :=
    contDiffOn_const.sub
      (contDiffOn_const.div (contDiffOn_id.pow 2) fun y hy ↦ pow_ne_zero 2 hy.ne')
  have hdp : ∀ x : ℝ, x ∈ Ioi 0 → deriv (fun t : ℝ ↦ 2 / t) x = -2 / x ^ 2 := by
    intro x hx
    have h : HasDerivAt (fun t : ℝ ↦ 2 / t) ((0 * x - 2 * 1) / x ^ 2) x :=
      (hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_id' x) hx.ne'
    convert h.deriv using 1
    ring
  have hdq : ∀ x : ℝ, x ∈ Ioi 0 → deriv (fun t : ℝ ↦ 1 - 2 / t ^ 2) x = 4 / x ^ 3 := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.ne'
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x * 1) x := hasDerivAt_sq (hasDerivAt_id' x)
    have hdiv : HasDerivAt (fun t : ℝ ↦ 2 / t ^ 2)
        ((0 * x ^ 2 - 2 * (2 * x * 1)) / (x ^ 2) ^ 2) x :=
      (hasDerivAt_const x (2 : ℝ)).div hden (pow_ne_zero 2 hx_ne)
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - 2 / t ^ 2)
        (0 - (0 * x ^ 2 - 2 * (2 * x * 1)) / (x ^ 2) ^ 2) x :=
      (hasDerivAt_const x (1 : ℝ)).sub hdiv
    rw [hsub.deriv]
    field_simp [hx_ne]
    ring
  refine monotoneOn_exp_div_mul_laguerreDet isOpen_Ioi (convex_Ioi 0) hp_c1 hq_c1
    (fun x hx ↦ div_ne_zero two_ne_zero hx.ne')
    (fun x hx ↦ ?_)
    isLinearSecondOrderSolOn_sphericalBesselOne
    (fun x hx ↦ ?_)
    fun x hx ↦ ?_
  · convert (Real.hasDerivAt_log hx.ne').const_mul 2 using 1
    ring
  · rw [hdp x hx]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg x)
  · rw [hdp x hx, hdq x hx]
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    have hx4 : 0 < x ^ 4 := pow_pos hx 4
    have hid : (-2 / x ^ 2) * (1 - 2 / x ^ 2) - (4 / x ^ 3) * (2 / x) =
        -(2 * x ^ 2 + 4) / x ^ 4 := by
      field_simp [hx.ne']
      ring
    rw [hid]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hx4.le

end CompositeBessel

end
