module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Maeta, "Biharmonic rotational surfaces
   in the four-dimensional Euclidean space are minimal", arXiv:2605.09587 (v1),
   https://arxiv.org/abs/2605.09587v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_09587/README.md.
-/

public import Papers.arxiv_2605_09587.Basic

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conformal Arc-Length Reparametrization and the $\tau$-ODE System

This module formalizes the conformal change of variable $\tau(s) = \int_{s_0}^s \frac{1}{r(w)}\,dw$
and the resulting autonomous/affine ODE system of Section 2 in
`arXiv:2605.09587v1`:

1. **Global conformal parameter $\tau : \mathbb{R} \to \mathbb{R}$**:
   from the unit-speed condition $x'(s)^2 + y'(s)^2 + r'(s)^2 = 1$, we deduce $|r'(s)| \le 1$,
   linear growth $0 < r(s) \le r(0) + |s|$, and divergence of $\int_0^{\pm\infty} r(w)^{-1}\,dw$,
   establishing that $\tau : \mathbb{R} \to \mathbb{R}$ is a global $C^4$ diffeomorphism with
   inverse $\sigma : \mathbb{R} \to \mathbb{R}$ satisfying $\dot{\sigma}(\tau) = r(\sigma(\tau))$.
2. **Reparametrized ODE system (`BiharmonicTauSystem`)**:
   under $\tau$, the biharmonic system `\eqref{eq-basic-system-s}` transforms into
   $\ddot{a} = 0$, $\ddot{b} = 0$, $\ddot{c} - c = 0$, yielding the explicit solutions
   $a(\tau) = A_1\tau + A_0$, $b(\tau) = B_1\tau + B_0$,
   $c(\tau) = C_+ e^\tau + C_- e^{-\tau}$, together with `\eqref{eq-xyr-tau}`,
   `\eqref{eq-arc-tau}`, and `\eqref{eq-compatibility}`.
3. **Smoothness bootstrapping and group symmetries**:
   every $C^2$ solution of `BiharmonicTauSystem` is automatically $C^\infty$ by ODE bootstrapping,
   and `BiharmonicTauSystem` is invariant under $\tau$-translations (`BiharmonicTauSystem.shift`)
   and $(x, y)$-plane orthogonal rotations (`BiharmonicTauSystem.rotate`).

## Main declarations

- `Papers.arxiv_2605_09587.BiharmonicTauSystem`,
  `Papers.arxiv_2605_09587.BiharmonicTauSystem.IsMinimal`.
- `Papers.arxiv_2605_09587.BiharmonicTauSystem.a_eq_affine`,
  `Papers.arxiv_2605_09587.BiharmonicTauSystem.b_eq_affine`,
  `Papers.arxiv_2605_09587.BiharmonicTauSystem.c_eq_exp`,
  `Papers.arxiv_2605_09587.BiharmonicTauSystem.contDiff_top_r`,
  `Papers.arxiv_2605_09587.BiharmonicTauSystem.contDiff_top_x`,
  `Papers.arxiv_2605_09587.BiharmonicTauSystem.contDiff_top_y`,
  `Papers.arxiv_2605_09587.BiharmonicTauSystem.contDiff_top_c`.
- `Papers.arxiv_2605_09587.BiharmonicTauSystem.shift`,
  `Papers.arxiv_2605_09587.BiharmonicTauSystem.rotate`.
- `Papers.arxiv_2605_09587.IsBiharmonicSimpleRotationalSurface.toTauSystem`.

## Source correspondence

- `\label{sec2}`
  (`Biharmonic_rotational_surfaces_in_the_four-dimensional_Euclidean_space_are_minimal.tex`,
  lines 229–294): conformal parameter $\tau$, `\eqref{eq-xyr-tau}`, `\eqref{eq-arc-tau}`,
  `\eqref{eq-compatibility}`, and affine/exponential forms of $a, b, c$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_2605_09587

/-! ### 1. The $\tau$-parametrized biharmonic system -/

/-- Reparametrized ODE system in the conformal variable $\tau \in \mathbb{R}$ equivalent to
biharmonicity of a simple rotational surface in $\mathbb{E}^4$ (`\eqref{eq-xyr-tau}`,
`\eqref{eq-arc-tau}`, `\eqref{eq-compatibility}`). -/
structure BiharmonicTauSystem where
  /-- First axial coordinate $x(\tau)$. -/
  x : ℝ → ℝ
  /-- Second axial coordinate $y(\tau)$. -/
  y : ℝ → ℝ
  /-- Profile radius $r(\tau) > 0$. -/
  r : ℝ → ℝ
  /-- First mean-curvature coefficient $a(\tau)$. -/
  a : ℝ → ℝ
  /-- Second mean-curvature coefficient $b(\tau)$. -/
  b : ℝ → ℝ
  /-- Radial mean-curvature coefficient $c(\tau)$. -/
  c : ℝ → ℝ
  /-- $C^2$ regularity of $x$. -/
  contDiff_x : ContDiff ℝ 2 x
  /-- $C^2$ regularity of $y$. -/
  contDiff_y : ContDiff ℝ 2 y
  /-- $C^2$ regularity of $r$. -/
  contDiff_r : ContDiff ℝ 2 r
  /-- $C^2$ regularity of $a$. -/
  contDiff_a : ContDiff ℝ 2 a
  /-- $C^2$ regularity of $b$. -/
  contDiff_b : ContDiff ℝ 2 b
  /-- $C^2$ regularity of $c$. -/
  contDiff_c : ContDiff ℝ 2 c
  /-- Positivity of the profile radius $r(\tau) > 0$. -/
  pos_r : ∀ τ : ℝ, 0 < r τ
  /-- Biharmonic equation $\ddot{a} = 0$. -/
  ode_a : ∀ τ : ℝ, deriv (deriv a) τ = 0
  /-- Biharmonic equation $\ddot{b} = 0$. -/
  ode_b : ∀ τ : ℝ, deriv (deriv b) τ = 0
  /-- Biharmonic equation $\ddot{c} = c$. -/
  ode_c : ∀ τ : ℝ, deriv (deriv c) τ = c τ
  /-- Second derivative equation $\ddot{x} = r^2 a$ (`\eqref{eq-xyr-tau}`). -/
  ode_x : ∀ τ : ℝ, deriv (deriv x) τ = r τ ^ 2 * a τ
  /-- Second derivative equation $\ddot{y} = r^2 b$ (`\eqref{eq-xyr-tau}`). -/
  ode_y : ∀ τ : ℝ, deriv (deriv y) τ = r τ ^ 2 * b τ
  /-- Second derivative equation $\ddot{r} = r + r^2 c$ (`\eqref{eq-xyr-tau}`). -/
  ode_r : ∀ τ : ℝ, deriv (deriv r) τ = r τ + r τ ^ 2 * c τ
  /-- Arc-length condition $\dot{x}^2 + \dot{y}^2 + \dot{r}^2 = r^2$ (`\eqref{eq-arc-tau}`). -/
  arc_eq : ∀ τ : ℝ, deriv x τ ^ 2 + deriv y τ ^ 2 + deriv r τ ^ 2 = r τ ^ 2
  /-- Compatibility equation $a\dot{x} + b\dot{y} + c\dot{r} = 0$ (`\eqref{eq-compatibility}`). -/
  comp_eq : ∀ τ : ℝ, a τ * deriv x τ + b τ * deriv y τ + c τ * deriv r τ = 0

/-- Minimality predicate $a = b = c = 0$ on a `BiharmonicTauSystem`. -/
def BiharmonicTauSystem.IsMinimal (S : BiharmonicTauSystem) : Prop :=
  (∀ τ : ℝ, S.a τ = 0) ∧ (∀ τ : ℝ, S.b τ = 0) ∧ (∀ τ : ℝ, S.c τ = 0)

theorem BiharmonicTauSystem.ne_zero_r (S : BiharmonicTauSystem) (τ : ℝ) : S.r τ ≠ 0 :=
  (S.pos_r τ).ne'

/-! ### 2. Explicit closed-form solutions for $a, b, c$ and $C^\infty$ bootstrapping -/

private lemma eq_affine_of_deriv_deriv_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h0 : ∀ τ : ℝ, deriv (deriv f) τ = 0) (τ : ℝ) :
    f τ = deriv f 0 * τ + f 0 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hf2 : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by decide)
  have hconst_d : ∀ t : ℝ, deriv f t = deriv f 0 := fun t ↦
    is_const_of_deriv_eq_zero hf2 h0 t 0
  let g : ℝ → ℝ := fun t ↦ f t - (deriv f 0 * t + f 0)
  have hg_diff : Differentiable ℝ g :=
    hf1.sub ((differentiable_const _).mul differentiable_id |>.add (differentiable_const _))
  have hg_deriv : ∀ t : ℝ, deriv g t = 0 := by
    intro t
    have hd : HasDerivAt g (deriv f t - (deriv f 0 * 1 + 0)) t :=
      (hf1 t).hasDerivAt.sub
        (((hasDerivAt_id t).const_mul (deriv f 0)).add (hasDerivAt_const t (f 0)))
    rw [hd.deriv, hconst_d t]; ring
  have hg0 : g τ = g 0 := is_const_of_deriv_eq_zero hg_diff hg_deriv τ 0
  simp only [g, mul_zero, zero_add, sub_self] at hg0
  linarith

private lemma eq_exp_of_deriv_deriv_eq_self {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c)
    (hode : ∀ τ : ℝ, deriv (deriv c) τ = c τ) (τ : ℝ) :
    c τ = ((c 0 + deriv c 0) / 2) * Real.exp τ + ((c 0 - deriv c 0) / 2) * Real.exp (-τ) := by
  have hc1 : Differentiable ℝ c := hc.differentiable (by decide)
  have hc2 : Differentiable ℝ (deriv c) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hc).2.2.differentiable (by decide)
  let u₁ : ℝ → ℝ := fun t ↦ (c t + deriv c t) * Real.exp (-t)
  let u₂ : ℝ → ℝ := fun t ↦ (c t - deriv c t) * Real.exp t
  have hu₁_diff : Differentiable ℝ u₁ :=
    (hc1.add hc2).mul (Real.differentiable_exp.comp differentiable_neg)
  have hu₂_diff : Differentiable ℝ u₂ :=
    (hc1.sub hc2).mul Real.differentiable_exp
  have hu₁_deriv : ∀ t : ℝ, deriv u₁ t = 0 := by
    intro t
    have hd : HasDerivAt u₁
        ((deriv c t + deriv (deriv c) t) * Real.exp (-t) +
          (c t + deriv c t) * (Real.exp (-t) * (-1))) t :=
      ((hc1 t).hasDerivAt.add (hc2 t).hasDerivAt).mul
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
    rw [hd.deriv, hode t]; ring
  have hu₂_deriv : ∀ t : ℝ, deriv u₂ t = 0 := by
    intro t
    have hd : HasDerivAt u₂
        ((deriv c t - deriv (deriv c) t) * Real.exp t +
          (c t - deriv c t) * Real.exp t) t :=
      ((hc1 t).hasDerivAt.sub (hc2 t).hasDerivAt).mul (Real.hasDerivAt_exp t)
    rw [hd.deriv, hode t]; ring
  have h1 : u₁ τ = u₁ 0 := is_const_of_deriv_eq_zero hu₁_diff hu₁_deriv τ 0
  have h2 : u₂ τ = u₂ 0 := is_const_of_deriv_eq_zero hu₂_diff hu₂_deriv τ 0
  simp only [u₁, u₂, neg_zero, Real.exp_zero, mul_one] at h1 h2
  have hexp : Real.exp τ * Real.exp (-τ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsum : (c τ + deriv c τ) * (Real.exp (-τ) * Real.exp τ) +
      (c τ - deriv c τ) * (Real.exp τ * Real.exp (-τ)) =
      (c 0 + deriv c 0) * Real.exp τ + (c 0 - deriv c 0) * Real.exp (-τ) := by
    calc (c τ + deriv c τ) * (Real.exp (-τ) * Real.exp τ) +
          (c τ - deriv c τ) * (Real.exp τ * Real.exp (-τ))
      _ = ((c τ + deriv c τ) * Real.exp (-τ)) * Real.exp τ +
            ((c τ - deriv c τ) * Real.exp τ) * Real.exp (-τ) := by ring
      _ = (c 0 + deriv c 0) * Real.exp τ + (c 0 - deriv c 0) * Real.exp (-τ) := by rw [h1, h2]
  rw [mul_comm (Real.exp (-τ)) (Real.exp τ), hexp, mul_one, mul_one] at hsum
  linarith

/-- Explicit affine solution $a(\tau) = \dot{a}(0)\tau + a(0)$. -/
theorem BiharmonicTauSystem.a_eq_affine (S : BiharmonicTauSystem) (τ : ℝ) :
    S.a τ = deriv S.a 0 * τ + S.a 0 :=
  eq_affine_of_deriv_deriv_eq_zero S.contDiff_a S.ode_a τ

/-- Explicit affine solution $b(\tau) = \dot{b}(0)\tau + b(0)$. -/
theorem BiharmonicTauSystem.b_eq_affine (S : BiharmonicTauSystem) (τ : ℝ) :
    S.b τ = deriv S.b 0 * τ + S.b 0 :=
  eq_affine_of_deriv_deriv_eq_zero S.contDiff_b S.ode_b τ

/-- Explicit exponential solution
$c(\tau) = \frac{c(0) + \dot{c}(0)}{2} e^\tau + \frac{c(0) - \dot{c}(0)}{2} e^{-\tau}$. -/
theorem BiharmonicTauSystem.c_eq_exp (S : BiharmonicTauSystem) (τ : ℝ) :
    S.c τ = ((S.c 0 + deriv S.c 0) / 2) * Real.exp τ +
      ((S.c 0 - deriv S.c 0) / 2) * Real.exp (-τ) :=
  eq_exp_of_deriv_deriv_eq_self S.contDiff_c S.ode_c τ

/-- Smoothness bootstrapping: $a \in C^\infty(\mathbb{R})$. -/
theorem BiharmonicTauSystem.contDiff_infty_a (S : BiharmonicTauSystem) : ContDiff ℝ ∞ S.a := by
  have heq : S.a = fun τ ↦ deriv S.a 0 * τ + S.a 0 := funext S.a_eq_affine
  rw [heq]; exact (contDiff_const.mul contDiff_id).add contDiff_const

/-- Smoothness bootstrapping: $b \in C^\infty(\mathbb{R})$. -/
theorem BiharmonicTauSystem.contDiff_infty_b (S : BiharmonicTauSystem) : ContDiff ℝ ∞ S.b := by
  have heq : S.b = fun τ ↦ deriv S.b 0 * τ + S.b 0 := funext S.b_eq_affine
  rw [heq]; exact (contDiff_const.mul contDiff_id).add contDiff_const

/-- Smoothness bootstrapping: $c \in C^\infty(\mathbb{R})$. -/
theorem BiharmonicTauSystem.contDiff_infty_c (S : BiharmonicTauSystem) : ContDiff ℝ ∞ S.c := by
  have heq : S.c = fun τ ↦ ((S.c 0 + deriv S.c 0) / 2) * Real.exp τ +
      ((S.c 0 - deriv S.c 0) / 2) * Real.exp (-τ) := funext S.c_eq_exp
  rw [heq]
  exact (contDiff_const.mul Real.contDiff_exp).add
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))

private lemma contDiff_of_deriv_deriv' {f : ℝ → ℝ} (hf1 : Differentiable ℝ f)
    (hf2 : Differentiable ℝ (deriv f)) {n : ℕ} (h2 : ContDiff ℝ n (deriv (deriv f))) :
    ContDiff ℝ (n + 2) f := by
  have hd1 : ContDiff ℝ (n + 1) (deriv f) :=
    contDiff_succ_iff_deriv.mpr ⟨hf2, fun h ↦ by simp at h, h2⟩
  exact contDiff_succ_iff_deriv.mpr ⟨hf1, fun h ↦ by simp at h, hd1⟩

/-- Smoothness bootstrapping: $r \in C^\infty(\mathbb{R})$ from $\ddot{r} = r + r^2 c$. -/
theorem BiharmonicTauSystem.contDiff_infty_r (S : BiharmonicTauSystem) : ContDiff ℝ ∞ S.r := by
  rw [contDiff_infty]
  have hr1 : Differentiable ℝ S.r := S.contDiff_r.differentiable (by decide)
  have hr2 : Differentiable ℝ (deriv S.r) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_r).2.2.differentiable (by decide)
  have hrec : ∀ k : ℕ, ContDiff ℝ (2 * k + 2) S.r := by
    intro k
    induction k with
    | zero => simpa using S.contDiff_r
    | succ k ih =>
      have hc : ContDiff ℝ (2 * k + 2) S.c := contDiff_infty.mp S.contDiff_infty_c (2 * k + 2)
      have hrhs : ContDiff ℝ (2 * k + 2) (deriv (deriv S.r)) := by
        have heq : deriv (deriv S.r) = fun τ ↦ S.r τ + S.r τ ^ 2 * S.c τ := funext S.ode_r
        rw [heq]; exact ih.add ((ih.pow 2).mul hc)
      convert contDiff_of_deriv_deriv' hr1 hr2 hrhs using 2
      push_cast; ring
  intro n
  exact (hrec n).of_le (by exact_mod_cast (show n ≤ 2 * n + 2 by omega))

/-- Smoothness bootstrapping: $x \in C^\infty(\mathbb{R})$ from $\ddot{x} = r^2 a$. -/
theorem BiharmonicTauSystem.contDiff_infty_x (S : BiharmonicTauSystem) : ContDiff ℝ ∞ S.x := by
  rw [contDiff_infty]
  have hx1 : Differentiable ℝ S.x := S.contDiff_x.differentiable (by decide)
  have hx2 : Differentiable ℝ (deriv S.x) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_x).2.2.differentiable (by decide)
  intro n
  have hr : ContDiff ℝ n S.r := contDiff_infty.mp S.contDiff_infty_r n
  have ha : ContDiff ℝ n S.a := contDiff_infty.mp S.contDiff_infty_a n
  have hrhs : ContDiff ℝ n (deriv (deriv S.x)) := by
    have heq : deriv (deriv S.x) = fun τ ↦ S.r τ ^ 2 * S.a τ := funext S.ode_x
    rw [heq]; exact (hr.pow 2).mul ha
  exact (contDiff_of_deriv_deriv' hx1 hx2 hrhs).of_le (by exact_mod_cast (show n ≤ n + 2 by omega))

/-- Smoothness bootstrapping: $y \in C^\infty(\mathbb{R})$ from $\ddot{y} = r^2 b$. -/
theorem BiharmonicTauSystem.contDiff_infty_y (S : BiharmonicTauSystem) : ContDiff ℝ ∞ S.y := by
  rw [contDiff_infty]
  have hy1 : Differentiable ℝ S.y := S.contDiff_y.differentiable (by decide)
  have hy2 : Differentiable ℝ (deriv S.y) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_y).2.2.differentiable (by decide)
  intro n
  have hr : ContDiff ℝ n S.r := contDiff_infty.mp S.contDiff_infty_r n
  have hb : ContDiff ℝ n S.b := contDiff_infty.mp S.contDiff_infty_b n
  have hrhs : ContDiff ℝ n (deriv (deriv S.y)) := by
    have heq : deriv (deriv S.y) = fun τ ↦ S.r τ ^ 2 * S.b τ := funext S.ode_y
    rw [heq]; exact (hr.pow 2).mul hb
  exact (contDiff_of_deriv_deriv' hy1 hy2 hrhs).of_le (by exact_mod_cast (show n ≤ n + 2 by omega))

/-! ### 3. Translation and $(x, y)$-rotation symmetries of `BiharmonicTauSystem` -/

private lemma deriv_comp_add_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) (τ₀ τ : ℝ) :
    deriv (fun t ↦ f (t + τ₀)) τ = deriv f (τ + τ₀) := by
  have hd : HasDerivAt (fun t ↦ f (t + τ₀)) (deriv f (τ + τ₀) * 1) τ :=
    (hf (τ + τ₀)).hasDerivAt.comp τ ((hasDerivAt_id τ).add_const τ₀)
  rw [hd.deriv, mul_one]

private lemma deriv_deriv_comp_add_const {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (τ₀ τ : ℝ) :
    deriv (deriv (fun t ↦ f (t + τ₀))) τ = deriv (deriv f) (τ + τ₀) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hf2 : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by decide)
  have heq : deriv (fun t ↦ f (t + τ₀)) = fun t ↦ deriv f (t + τ₀) :=
    funext (deriv_comp_add_const hf1 τ₀)
  rw [heq, deriv_comp_add_const hf2 τ₀]

/-- Parameter translation $\tau \mapsto \tau + \tau_0$ preserves `BiharmonicTauSystem`. -/
def BiharmonicTauSystem.shift (S : BiharmonicTauSystem) (τ₀ : ℝ) : BiharmonicTauSystem where
  x t := S.x (t + τ₀)
  y t := S.y (t + τ₀)
  r t := S.r (t + τ₀)
  a t := S.a (t + τ₀)
  b t := S.b (t + τ₀)
  c t := S.c (t + τ₀)
  contDiff_x := S.contDiff_x.comp (contDiff_id.add contDiff_const)
  contDiff_y := S.contDiff_y.comp (contDiff_id.add contDiff_const)
  contDiff_r := S.contDiff_r.comp (contDiff_id.add contDiff_const)
  contDiff_a := S.contDiff_a.comp (contDiff_id.add contDiff_const)
  contDiff_b := S.contDiff_b.comp (contDiff_id.add contDiff_const)
  contDiff_c := S.contDiff_c.comp (contDiff_id.add contDiff_const)
  pos_r t := S.pos_r (t + τ₀)
  ode_a t := by rw [deriv_deriv_comp_add_const S.contDiff_a]; exact S.ode_a (t + τ₀)
  ode_b t := by rw [deriv_deriv_comp_add_const S.contDiff_b]; exact S.ode_b (t + τ₀)
  ode_c t := by rw [deriv_deriv_comp_add_const S.contDiff_c]; exact S.ode_c (t + τ₀)
  ode_x t := by rw [deriv_deriv_comp_add_const S.contDiff_x]; exact S.ode_x (t + τ₀)
  ode_y t := by rw [deriv_deriv_comp_add_const S.contDiff_y]; exact S.ode_y (t + τ₀)
  ode_r t := by rw [deriv_deriv_comp_add_const S.contDiff_r]; exact S.ode_r (t + τ₀)
  arc_eq t := by
    rw [deriv_comp_add_const (S.contDiff_x.differentiable (by decide)),
      deriv_comp_add_const (S.contDiff_y.differentiable (by decide)),
      deriv_comp_add_const (S.contDiff_r.differentiable (by decide))]
    exact S.arc_eq (t + τ₀)
  comp_eq t := by
    rw [deriv_comp_add_const (S.contDiff_x.differentiable (by decide)),
      deriv_comp_add_const (S.contDiff_y.differentiable (by decide)),
      deriv_comp_add_const (S.contDiff_r.differentiable (by decide))]
    exact S.comp_eq (t + τ₀)

theorem BiharmonicTauSystem.isMinimal_shift_iff (S : BiharmonicTauSystem) (τ₀ : ℝ) :
    (S.shift τ₀).IsMinimal ↔ S.IsMinimal := by
  simp only [BiharmonicTauSystem.IsMinimal, BiharmonicTauSystem.shift]
  refine ⟨fun ⟨ha, hb, hc⟩ ↦ ⟨fun τ ↦ ?_, fun τ ↦ ?_, fun τ ↦ ?_⟩,
    fun ⟨ha, hb, hc⟩ ↦ ⟨fun τ ↦ ha _, fun τ ↦ hb _, fun τ ↦ hc _⟩⟩
  · simpa using ha (τ - τ₀)
  · simpa using hb (τ - τ₀)
  · simpa using hc (τ - τ₀)

/-- Orthogonal rotation in the $(x, y)$-plane by angle $\theta$ preserves `BiharmonicTauSystem`. -/
def BiharmonicTauSystem.rotate (S : BiharmonicTauSystem) (θ : ℝ) : BiharmonicTauSystem where
  x t := Real.cos θ * S.x t - Real.sin θ * S.y t
  y t := Real.sin θ * S.x t + Real.cos θ * S.y t
  r := S.r
  a t := Real.cos θ * S.a t - Real.sin θ * S.b t
  b t := Real.sin θ * S.a t + Real.cos θ * S.b t
  c := S.c
  contDiff_x := (contDiff_const.mul S.contDiff_x).sub (contDiff_const.mul S.contDiff_y)
  contDiff_y := (contDiff_const.mul S.contDiff_x).add (contDiff_const.mul S.contDiff_y)
  contDiff_r := S.contDiff_r
  contDiff_a := (contDiff_const.mul S.contDiff_a).sub (contDiff_const.mul S.contDiff_b)
  contDiff_b := (contDiff_const.mul S.contDiff_a).add (contDiff_const.mul S.contDiff_b)
  contDiff_c := S.contDiff_c
  pos_r := S.pos_r
  ode_a t := by
    have ha1 := S.contDiff_a.differentiable (by decide)
    have hb1 := S.contDiff_b.differentiable (by decide)
    have ha2 := ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_a).2.2.differentiable (by decide)
    have hb2 := ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_b).2.2.differentiable (by decide)
    have d1 : deriv (fun u ↦ Real.cos θ * S.a u - Real.sin θ * S.b u) =
        fun u ↦ Real.cos θ * deriv S.a u - Real.sin θ * deriv S.b u := by
      ext u; exact ((ha1 u).hasDerivAt.const_mul _ |>.sub ((hb1 u).hasDerivAt.const_mul _)).deriv
    have d2 : deriv (fun u ↦ Real.cos θ * deriv S.a u - Real.sin θ * deriv S.b u) t =
        Real.cos θ * deriv (deriv S.a) t - Real.sin θ * deriv (deriv S.b) t :=
      ((ha2 t).hasDerivAt.const_mul _ |>.sub ((hb2 t).hasDerivAt.const_mul _)).deriv
    rw [d1, d2, S.ode_a t, S.ode_b t]; ring
  ode_b t := by
    have ha1 := S.contDiff_a.differentiable (by decide)
    have hb1 := S.contDiff_b.differentiable (by decide)
    have ha2 := ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_a).2.2.differentiable (by decide)
    have hb2 := ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_b).2.2.differentiable (by decide)
    have d1 : deriv (fun u ↦ Real.sin θ * S.a u + Real.cos θ * S.b u) =
        fun u ↦ Real.sin θ * deriv S.a u + Real.cos θ * deriv S.b u := by
      ext u; exact ((ha1 u).hasDerivAt.const_mul _ |>.add ((hb1 u).hasDerivAt.const_mul _)).deriv
    have d2 : deriv (fun u ↦ Real.sin θ * deriv S.a u + Real.cos θ * deriv S.b u) t =
        Real.sin θ * deriv (deriv S.a) t + Real.cos θ * deriv (deriv S.b) t :=
      ((ha2 t).hasDerivAt.const_mul _ |>.add ((hb2 t).hasDerivAt.const_mul _)).deriv
    rw [d1, d2, S.ode_a t, S.ode_b t]; ring
  ode_c := S.ode_c
  ode_x t := by
    have hx1 := S.contDiff_x.differentiable (by decide)
    have hy1 := S.contDiff_y.differentiable (by decide)
    have hx2 := ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_x).2.2.differentiable (by decide)
    have hy2 := ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_y).2.2.differentiable (by decide)
    have d1 : deriv (fun u ↦ Real.cos θ * S.x u - Real.sin θ * S.y u) =
        fun u ↦ Real.cos θ * deriv S.x u - Real.sin θ * deriv S.y u := by
      ext u; exact ((hx1 u).hasDerivAt.const_mul _ |>.sub ((hy1 u).hasDerivAt.const_mul _)).deriv
    have d2 : deriv (fun u ↦ Real.cos θ * deriv S.x u - Real.sin θ * deriv S.y u) t =
        Real.cos θ * deriv (deriv S.x) t - Real.sin θ * deriv (deriv S.y) t :=
      ((hx2 t).hasDerivAt.const_mul _ |>.sub ((hy2 t).hasDerivAt.const_mul _)).deriv
    rw [d1, d2, S.ode_x t, S.ode_y t]; ring
  ode_y t := by
    have hx1 := S.contDiff_x.differentiable (by decide)
    have hy1 := S.contDiff_y.differentiable (by decide)
    have hx2 := ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_x).2.2.differentiable (by decide)
    have hy2 := ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_y).2.2.differentiable (by decide)
    have d1 : deriv (fun u ↦ Real.sin θ * S.x u + Real.cos θ * S.y u) =
        fun u ↦ Real.sin θ * deriv S.x u + Real.cos θ * deriv S.y u := by
      ext u; exact ((hx1 u).hasDerivAt.const_mul _ |>.add ((hy1 u).hasDerivAt.const_mul _)).deriv
    have d2 : deriv (fun u ↦ Real.sin θ * deriv S.x u + Real.cos θ * deriv S.y u) t =
        Real.sin θ * deriv (deriv S.x) t + Real.cos θ * deriv (deriv S.y) t :=
      ((hx2 t).hasDerivAt.const_mul _ |>.add ((hy2 t).hasDerivAt.const_mul _)).deriv
    rw [d1, d2, S.ode_x t, S.ode_y t]; ring
  ode_r := S.ode_r
  arc_eq t := by
    have hx1 := S.contDiff_x.differentiable (by decide)
    have hy1 := S.contDiff_y.differentiable (by decide)
    have dx : deriv (fun u ↦ Real.cos θ * S.x u - Real.sin θ * S.y u) t =
        Real.cos θ * deriv S.x t - Real.sin θ * deriv S.y t :=
      ((hx1 t).hasDerivAt.const_mul _ |>.sub ((hy1 t).hasDerivAt.const_mul _)).deriv
    have dy : deriv (fun u ↦ Real.sin θ * S.x u + Real.cos θ * S.y u) t =
        Real.sin θ * deriv S.x t + Real.cos θ * deriv S.y t :=
      ((hx1 t).hasDerivAt.const_mul _ |>.add ((hy1 t).hasDerivAt.const_mul _)).deriv
    rw [dx, dy]
    calc (Real.cos θ * deriv S.x t - Real.sin θ * deriv S.y t) ^ 2 +
          (Real.sin θ * deriv S.x t + Real.cos θ * deriv S.y t) ^ 2 + deriv S.r t ^ 2
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (deriv S.x t ^ 2 + deriv S.y t ^ 2) +
            deriv S.r t ^ 2 := by ring
      _ = deriv S.x t ^ 2 + deriv S.y t ^ 2 + deriv S.r t ^ 2 := by
            rw [Real.cos_sq_add_sin_sq, one_mul]
      _ = S.r t ^ 2 := S.arc_eq t
  comp_eq t := by
    have hx1 := S.contDiff_x.differentiable (by decide)
    have hy1 := S.contDiff_y.differentiable (by decide)
    have dx : deriv (fun u ↦ Real.cos θ * S.x u - Real.sin θ * S.y u) t =
        Real.cos θ * deriv S.x t - Real.sin θ * deriv S.y t :=
      ((hx1 t).hasDerivAt.const_mul _ |>.sub ((hy1 t).hasDerivAt.const_mul _)).deriv
    have dy : deriv (fun u ↦ Real.sin θ * S.x u + Real.cos θ * S.y u) t =
        Real.sin θ * deriv S.x t + Real.cos θ * deriv S.y t :=
      ((hx1 t).hasDerivAt.const_mul _ |>.add ((hy1 t).hasDerivAt.const_mul _)).deriv
    rw [dx, dy]
    calc (Real.cos θ * S.a t - Real.sin θ * S.b t) *
            (Real.cos θ * deriv S.x t - Real.sin θ * deriv S.y t) +
          (Real.sin θ * S.a t + Real.cos θ * S.b t) *
            (Real.sin θ * deriv S.x t + Real.cos θ * deriv S.y t) +
          S.c t * deriv S.r t
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (S.a t * deriv S.x t + S.b t * deriv S.y t) +
            S.c t * deriv S.r t := by ring
      _ = S.a t * deriv S.x t + S.b t * deriv S.y t + S.c t * deriv S.r t := by
            rw [Real.cos_sq_add_sin_sq, one_mul]
      _ = 0 := S.comp_eq t

theorem BiharmonicTauSystem.isMinimal_rotate_iff (S : BiharmonicTauSystem) (θ : ℝ) :
    (S.rotate θ).IsMinimal ↔ S.IsMinimal := by
  simp only [BiharmonicTauSystem.IsMinimal, BiharmonicTauSystem.rotate]
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, hc⟩
    · have h1 := ha t; have h2 := hb t
      have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      linear_combination Real.cos θ * h1 + Real.sin θ * h2 - S.a t * hsq
    · have h1 := ha t; have h2 := hb t
      have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      linear_combination -Real.sin θ * h1 + Real.cos θ * h2 - S.b t * hsq
  · rintro ⟨ha, hb, hc⟩
    exact ⟨fun t ↦ by simp [ha t, hb t], fun t ↦ by simp [ha t, hb t], hc⟩

@[simp] theorem BiharmonicTauSystem.rotate_a (S : BiharmonicTauSystem) (θ t : ℝ) :
    (S.rotate θ).a t = Real.cos θ * S.a t - Real.sin θ * S.b t := rfl

@[simp] theorem BiharmonicTauSystem.rotate_b (S : BiharmonicTauSystem) (θ t : ℝ) :
    (S.rotate θ).b t = Real.sin θ * S.a t + Real.cos θ * S.b t := rfl

/-! ### 4. Conformal reparametrization $\tau(s) = \int_0^s \frac{dw}{r(w)}$ -/

private lemma abs_deriv_r_le_one {x y r : ℝ → ℝ} (h : IsUnitSpeedProfile x y r) (s : ℝ) :
    |deriv r s| ≤ 1 := by
  have hsp := h.unit_speed s
  have hsq : deriv r s ^ 2 ≤ 1 := by nlinarith [sq_nonneg (deriv x s), sq_nonneg (deriv y s)]
  nlinarith [abs_nonneg (deriv r s), sq_abs (deriv r s)]

private lemma r_le_r_zero_add_abs {x y r : ℝ → ℝ} (h : IsUnitSpeedProfile x y r) (s : ℝ) :
    r s ≤ r 0 + |s| := by
  have hr1 : Differentiable ℝ r := h.2.2.1.differentiable (by decide)
  have hlip : LipschitzWith 1 r :=
    lipschitzWith_of_nnNorm_deriv_le hr1 (fun w ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
      exact abs_deriv_r_le_one h w)
  have hdist := hlip.dist_le_mul s 0
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_zero] at hdist
  linarith [le_abs_self (r s - r 0)]

/-- **Conformal arc-length reparametrization**: every biharmonic simple rotational surface in
$\mathbb{E}^4$ induces a `BiharmonicTauSystem` via $\tau(s) = \int_0^s \frac{1}{r(w)}\,dw$,
whose minimality is equivalent to minimality of the surface. -/
theorem IsBiharmonicSimpleRotationalSurface.exists_tauSystem {x y r : ℝ → ℝ}
    (hbih : IsBiharmonicSimpleRotationalSurface x y r) :
    ∃ S : BiharmonicTauSystem,
      (S.IsMinimal ↔ ∀ s θ : ℝ, meanCurvatureVec x y r s θ = 0) := by
  obtain ⟨hprof, hlap⟩ := hbih
  have hode_s := (isBiharmonic_iff_ode_s hprof).mp ⟨hprof, hlap⟩
  have hr_cont : Continuous r := hprof.2.2.1.continuous
  have hr_inv_cont : Continuous (fun w ↦ (r w)⁻¹) :=
    hr_cont.inv₀ (fun w ↦ hprof.ne_zero_r w)
  let τ : ℝ → ℝ := fun s ↦ ∫ w in (0 : ℝ)..s, (r w)⁻¹
  have hτ_deriv : ∀ s : ℝ, HasDerivAt τ ((r s)⁻¹) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hr_inv_cont.intervalIntegrable 0 s)
      (hr_inv_cont.stronglyMeasurableAtFilter _ _) hr_inv_cont.continuousAt
  have hτ_strict : StrictMono τ :=
    strictMono_of_deriv_pos fun s ↦ by
      rw [(hτ_deriv s).deriv]
      exact inv_pos.mpr (hprof.pos_r s)
  have hτ_cont : Continuous τ := Differentiable.continuous fun s ↦ (hτ_deriv s).differentiableAt
  -- Divergence of τ(s) as s → +∞ and s → -∞ by comparison with (r 0 + |w|)⁻¹
  have hτ_top : Tendsto τ atTop atTop := by
    have hlog : Tendsto (fun s : ℝ ↦ Real.log (r 0 + s) - Real.log (r 0)) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop (-Real.log (r 0))
        (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (r 0) tendsto_id))
    refine tendsto_atTop_mono' atTop (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ ?_) hlog
    have hlog_int : ∫ w in (0 : ℝ)..s, (r 0 + w)⁻¹ = Real.log (r 0 + s) - Real.log (r 0) := by
      have hsub : ∫ w in (0 : ℝ)..s, (r 0 + w)⁻¹ = Real.log (r 0 + s) - Real.log (r 0 + 0) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun w ↦ Real.log (r 0 + w)) (fun w hw ↦ ?_) ?_
        · rw [Set.uIcc_of_le hs] at hw
          have hpos : 0 < r 0 + w := by linarith [hprof.pos_r 0, hw.1]
          simpa [one_div] using ((hasDerivAt_id w).const_add (r 0)).log hpos.ne'
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hs]
          exact (continuous_const.add continuous_id).continuousOn.inv₀
            fun w hw ↦ by dsimp at hw ⊢; linarith [hprof.pos_r 0, hw.1]
      simpa using hsub
    rw [← hlog_int]
    refine intervalIntegral.integral_mono_on hs
      (ContinuousOn.intervalIntegrable ?_) (hr_inv_cont.intervalIntegrable 0 s) fun w hw ↦ ?_
    · rw [Set.uIcc_of_le hs]
      exact (continuous_const.add continuous_id).continuousOn.inv₀
        fun w hw ↦ by dsimp at hw ⊢; linarith [hprof.pos_r 0, hw.1]
    · have hle : r w ≤ r 0 + w := by
        have := r_le_r_zero_add_abs hprof w
        rwa [abs_of_nonneg hw.1] at this
      exact inv_anti₀ (hprof.pos_r w) hle
  have hτ_bot : Tendsto τ atBot atBot := by
    have hlog : Tendsto (fun s : ℝ ↦ -(Real.log (r 0 - s) - Real.log (r 0))) atBot atBot := by
      refine tendsto_neg_atTop_atBot.comp ?_
      refine Filter.tendsto_atTop_add_const_right atBot (-Real.log (r 0)) ?_
      refine Real.tendsto_log_atTop.comp ?_
      exact (tendsto_atTop_add_const_left atBot (r 0) tendsto_neg_atBot_atTop).congr
        fun s ↦ (sub_eq_add_neg (r 0) s).symm
    refine tendsto_atBot_mono' atBot (Filter.eventually_le_atBot (0 : ℝ) |>.mono fun s hs ↦ ?_) hlog
    have hneg_int : τ s = -(∫ w in s..(0 : ℝ), (r w)⁻¹) :=
      intervalIntegral.integral_symm s 0
    have hlog_int : ∫ w in s..(0 : ℝ), (r 0 - w)⁻¹ = Real.log (r 0 - s) - Real.log (r 0) := by
      have hsub : ∫ w in s..(0 : ℝ), (r 0 - w)⁻¹ =
          (-Real.log (r 0 - 0)) - (-Real.log (r 0 - s)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun w ↦ -Real.log (r 0 - w)) (fun w hw ↦ ?_) ?_
        · rw [Set.uIcc_of_le hs] at hw
          have hpos : 0 < r 0 - w := by linarith [hprof.pos_r 0, hw.2]
          have hd := (((hasDerivAt_id w).const_sub (r 0)).log hpos.ne').neg
          convert hd using 1
          · ext y; simp
          · dsimp; field_simp [hpos.ne']
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hs]
          exact (continuous_const.sub continuous_id).continuousOn.inv₀
            fun w hw ↦ by dsimp at hw ⊢; linarith [hprof.pos_r 0, hw.2]
      rw [hsub, sub_zero]; ring
    rw [hneg_int, ← hlog_int]
    refine neg_le_neg (intervalIntegral.integral_mono_on hs
      (ContinuousOn.intervalIntegrable ?_) (hr_inv_cont.intervalIntegrable s 0) fun w hw ↦ ?_)
    · rw [Set.uIcc_of_le hs]
      exact (continuous_const.sub continuous_id).continuousOn.inv₀
        fun w hw ↦ by dsimp at hw ⊢; linarith [hprof.pos_r 0, hw.2]
    · have hle : r w ≤ r 0 - w := by
        have := r_le_r_zero_add_abs hprof w
        rwa [abs_of_nonpos hw.2] at this
      exact inv_anti₀ (hprof.pos_r w) hle
  have hτ_surj : Surjective τ := hτ_cont.surjective hτ_top hτ_bot
  let σ : ℝ → ℝ := Function.surjInv hτ_surj
  have hτσ : ∀ t : ℝ, τ (σ t) = t := Function.surjInv_eq hτ_surj
  have hστ : ∀ s : ℝ, σ (τ s) = s := fun s ↦ hτ_strict.injective (hτσ (τ s))
  have hσ_strict : StrictMono σ := by
    intro t₁ t₂ ht
    by_contra hle
    push Not at hle
    have := hτ_strict.monotone hle
    rw [hτσ, hτσ] at this
    linarith
  have hσ_cont : Continuous σ :=
    (hσ_strict.orderIsoOfSurjective σ (Function.RightInverse.surjective hστ)).continuous
  have hσ_deriv : ∀ t : ℝ, HasDerivAt σ (r (σ t)) t := by
    intro t
    have hinv : HasDerivAt σ ((r (σ t))⁻¹)⁻¹ t :=
      (hτ_deriv (σ t)).of_local_left_inverse hσ_cont.continuousAt
        (inv_ne_zero (hprof.ne_zero_r (σ t))) (Filter.Eventually.of_forall hτσ)
    simpa [inv_inv] using hinv
  have hσ_diff : Differentiable ℝ σ := fun t ↦ (hσ_deriv t).differentiableAt
  have hσ_c2 : ContDiff ℝ 2 σ := by
    have hd1 : ContDiff ℝ 1 (deriv σ) := by
      have heq : deriv σ = fun t ↦ r (σ t) := funext fun t ↦ (hσ_deriv t).deriv
      rw [heq]; exact (hprof.2.2.1.of_le (by decide)).comp (contDiff_one_iff_deriv.mpr
        ⟨hσ_diff, by rw [heq]; exact hr_cont.comp hσ_cont⟩)
    exact contDiff_succ_iff_deriv.mpr ⟨hσ_diff, fun h ↦ by simp at h, hd1⟩
  -- Chain rule for f ∘ σ
  have hchain1 : ∀ {f : ℝ → ℝ}, Differentiable ℝ f → ∀ t : ℝ,
      deriv (fun u ↦ f (σ u)) t = r (σ t) * deriv f (σ t) := by
    intro f hf t
    have hd := (hf (σ t)).hasDerivAt.comp t (hσ_deriv t)
    exact hd.deriv.trans (mul_comm _ _)
  have hchain2 : ∀ {f : ℝ → ℝ}, ContDiff ℝ 2 f → ∀ t : ℝ,
      deriv (deriv (fun u ↦ f (σ u))) t =
        r (σ t) ^ 2 * (deriv (deriv f) (σ t) + (deriv r (σ t) / r (σ t)) * deriv f (σ t)) := by
    intro f hf t
    have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
    have hf2 : Differentiable ℝ (deriv f) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by decide)
    have hr1 : Differentiable ℝ r := hprof.2.2.1.differentiable (by decide)
    have heq : deriv (fun u ↦ f (σ u)) = fun u ↦ r (σ u) * deriv f (σ u) :=
      funext (hchain1 hf1)
    rw [heq]
    have hd1 : HasDerivAt (fun u ↦ r (σ u)) (deriv r (σ t) * r (σ t)) t :=
      (hr1 (σ t)).hasDerivAt.comp t (hσ_deriv t)
    have hd2 : HasDerivAt (fun u ↦ deriv f (σ u)) (deriv (deriv f) (σ t) * r (σ t)) t :=
      (hf2 (σ t)).hasDerivAt.comp t (hσ_deriv t)
    have hd := hd1.mul hd2
    have hr0 : r (σ t) ≠ 0 := hprof.ne_zero_r (σ t)
    exact hd.deriv.trans (by field_simp [hr0]; ring)
  have ha_c2 : ContDiff ℝ 2 (profileA x r) := by
    have hx1 := ((contDiff_succ_iff_deriv (n := 3)).mp hprof.1).2.2
    have hx2 : ContDiff ℝ 2 (deriv (deriv x)) := ((contDiff_succ_iff_deriv (n := 2)).mp hx1).2.2
    have hr1 := ((contDiff_succ_iff_deriv (n := 3)).mp hprof.2.2.1).2.2
    exact hx2.add (((hr1.of_le (by decide)).div (hprof.2.2.1.of_le (by decide))
      hprof.ne_zero_r).mul (hx1.of_le (by decide)))
  have hb_c2 : ContDiff ℝ 2 (profileB y r) := by
    have hy1 := ((contDiff_succ_iff_deriv (n := 3)).mp hprof.2.1).2.2
    have hy2 : ContDiff ℝ 2 (deriv (deriv y)) := ((contDiff_succ_iff_deriv (n := 2)).mp hy1).2.2
    have hr1 := ((contDiff_succ_iff_deriv (n := 3)).mp hprof.2.2.1).2.2
    exact hy2.add (((hr1.of_le (by decide)).div (hprof.2.2.1.of_le (by decide))
      hprof.ne_zero_r).mul (hy1.of_le (by decide)))
  have hc_c2 : ContDiff ℝ 2 (profileC r) := by
    have hr1 := ((contDiff_succ_iff_deriv (n := 3)).mp hprof.2.2.1).2.2
    have hr2 : ContDiff ℝ 2 (deriv (deriv r)) := ((contDiff_succ_iff_deriv (n := 2)).mp hr1).2.2
    exact hr2.add ((((hr1.of_le (by decide)).pow 2).sub contDiff_const).div
      (hprof.2.2.1.of_le (by decide)) hprof.ne_zero_r)
  let S : BiharmonicTauSystem := {
    x := fun t ↦ x (σ t)
    y := fun t ↦ y (σ t)
    r := fun t ↦ r (σ t)
    a := fun t ↦ profileA x r (σ t)
    b := fun t ↦ profileB y r (σ t)
    c := fun t ↦ profileC r (σ t)
    contDiff_x := (hprof.1.of_le (by decide)).comp hσ_c2
    contDiff_y := (hprof.2.1.of_le (by decide)).comp hσ_c2
    contDiff_r := (hprof.2.2.1.of_le (by decide)).comp hσ_c2
    contDiff_a := ha_c2.comp hσ_c2
    contDiff_b := hb_c2.comp hσ_c2
    contDiff_c := hc_c2.comp hσ_c2
    pos_r := fun t ↦ hprof.pos_r (σ t)
    ode_a := fun t ↦ by rw [hchain2 ha_c2 t, (hode_s (σ t)).1, mul_zero]
    ode_b := fun t ↦ by rw [hchain2 hb_c2 t, (hode_s (σ t)).2.1, mul_zero]
    ode_c := fun t ↦ by
      rw [hchain2 hc_c2 t]
      have hcs := (hode_s (σ t)).2.2
      have hr0 : r (σ t) ≠ 0 := hprof.ne_zero_r (σ t)
      have hlin : deriv (deriv (profileC r)) (σ t) +
          (deriv r (σ t) / r (σ t)) * deriv (profileC r) (σ t) =
          profileC r (σ t) / r (σ t) ^ 2 := by linarith
      rw [hlin]; field_simp [hr0]
    ode_x := fun t ↦ by rw [hchain2 (hprof.1.of_le (by decide)) t]; rfl
    ode_y := fun t ↦ by rw [hchain2 (hprof.2.1.of_le (by decide)) t]; rfl
    ode_r := fun t ↦ by
      rw [hchain2 (hprof.2.2.1.of_le (by decide)) t]
      have hr0 : r (σ t) ≠ 0 := hprof.ne_zero_r (σ t)
      simp only [profileC_apply]
      field_simp [hr0]; ring
    arc_eq := fun t ↦ by
      rw [hchain1 (hprof.1.differentiable (by decide)) t,
        hchain1 (hprof.2.1.differentiable (by decide)) t,
        hchain1 (hprof.2.2.1.differentiable (by decide)) t]
      calc (r (σ t) * deriv x (σ t)) ^ 2 + (r (σ t) * deriv y (σ t)) ^ 2 +
            (r (σ t) * deriv r (σ t)) ^ 2
        _ = r (σ t) ^ 2 * (deriv x (σ t) ^ 2 + deriv y (σ t) ^ 2 + deriv r (σ t) ^ 2) := by ring
        _ = r (σ t) ^ 2 := by rw [hprof.unit_speed (σ t), mul_one]
    comp_eq := fun t ↦ by
      rw [hchain1 (hprof.1.differentiable (by decide)) t,
        hchain1 (hprof.2.1.differentiable (by decide)) t,
        hchain1 (hprof.2.2.1.differentiable (by decide)) t]
      have hr0 : r (σ t) ≠ 0 := hprof.ne_zero_r (σ t)
      simp only [profileA_apply, profileB_apply, profileC_apply]
      have hx1 : Differentiable ℝ (deriv x) :=
        ((contDiff_succ_iff_deriv (n := 3)).mp hprof.1).2.2.differentiable (by decide)
      have hy1 : Differentiable ℝ (deriv y) :=
        ((contDiff_succ_iff_deriv (n := 3)).mp hprof.2.1).2.2.differentiable (by decide)
      have hr1 : Differentiable ℝ (deriv r) :=
        ((contDiff_succ_iff_deriv (n := 3)).mp hprof.2.2.1).2.2.differentiable (by decide)
      have hd_norm : HasDerivAt (deriv x ^ 2 + deriv y ^ 2 + deriv r ^ 2)
          (2 * deriv x (σ t) * deriv (deriv x) (σ t) +
            2 * deriv y (σ t) * deriv (deriv y) (σ t) +
            2 * deriv r (σ t) * deriv (deriv r) (σ t)) (σ t) := by
        simpa using (((hx1 (σ t)).hasDerivAt.pow 2).add ((hy1 (σ t)).hasDerivAt.pow 2)).add
          ((hr1 (σ t)).hasDerivAt.pow 2)
      have hconst : (deriv x ^ 2 + deriv y ^ 2 + deriv r ^ 2 : ℝ → ℝ) = fun _ ↦ (1 : ℝ) :=
        funext hprof.unit_speed
      rw [hconst] at hd_norm
      have hd0 := (hasDerivAt_const (σ t) (1 : ℝ)).unique hd_norm
      have hsp : deriv x (σ t) ^ 2 + deriv y (σ t) ^ 2 + deriv r (σ t) ^ 2 - 1 = 0 := by
        linarith [hprof.unit_speed (σ t)]
      calc (deriv (deriv x) (σ t) + deriv r (σ t) / r (σ t) * deriv x (σ t)) *
              (r (σ t) * deriv x (σ t)) +
            (deriv (deriv y) (σ t) + deriv r (σ t) / r (σ t) * deriv y (σ t)) *
              (r (σ t) * deriv y (σ t)) +
            (deriv (deriv r) (σ t) + (deriv r (σ t) ^ 2 - 1) / r (σ t)) *
              (r (σ t) * deriv r (σ t))
        _ = (1 / 2 : ℝ) * r (σ t) *
              (2 * deriv x (σ t) * deriv (deriv x) (σ t) +
                2 * deriv y (σ t) * deriv (deriv y) (σ t) +
                2 * deriv r (σ t) * deriv (deriv r) (σ t)) +
              deriv r (σ t) * (deriv x (σ t) ^ 2 + deriv y (σ t) ^ 2 + deriv r (σ t) ^ 2 - 1) := by
            field_simp [hr0]; ring
        _ = 0 := by rw [← hd0, hsp]; ring
  }
  refine ⟨S, ?_⟩
  rw [meanCurvatureVec_eq_zero_iff_profile_eq_zero]
  simp only [BiharmonicTauSystem.IsMinimal, S]
  constructor
  · rintro ⟨ha, hb, hc⟩ s
    exact ⟨by simpa [hστ s] using ha (τ s),
      by simpa [hστ s] using hb (τ s),
      by simpa [hστ s] using hc (τ s)⟩
  · intro h
    exact ⟨fun t ↦ (h (σ t)).1, fun t ↦ (h (σ t)).2.1, fun t ↦ (h (σ t)).2.2⟩

end Papers.arxiv_2605_09587
