module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Lippner, Yujia Shi, "Fast state
   transfer via loop weights", arXiv:2601.20237 (v1), https://arxiv.org/abs/2601.20237. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2601_20237.Eigenvectors

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Estimates and Root Selection for the Characteristic Equations

Formalizes the base characteristic function $F(\theta) = \frac{-1}{2\cos\theta} + \cos\theta$,
monotonicity and convexity of $F$ and monotonicity of $S - F$ and $A - F$ (Claim 3.5), the
derivative bounds $k \le |F'(x)| \le \frac{3k}{c^2}$ near $\frac{\pi}{2}$ (Claim 3.6), and
existence and quantitative separation of the roots $\theta_1, \theta_2$ solving
$S(\theta_1) = Q = A(\theta_2)$ (Theorem 3.4) from Lippner and Shi,
*Fast state transfer via loop weights* (`arXiv:2601.20237v1`).

## Main declarations

- `baseCharFn`: base characteristic function
  $F(\theta) = \frac{-1}{2\cos\theta} + \cos\theta$.
- `baseCharFn_strictAntiOn`, `baseCharFn_strictConvexOn`, `baseCharFn_convexOn`: Claim 3.5
  (`cl:monotone`), strict monotonicity and convexity of $F$ on $(\pi/2, \pi)$.
- `symDiff_strictAntiOn`, `altDiff_strictAntiOn`: Claim 3.5 (`cl:monotone`), strict monotonicity
  of $S(\theta) - F(\theta)$ and $A(\theta) - F(\theta)$ on non-singular convex subintervals of
  $(\pi/2, 3\pi/4)$.
- `deriv_baseCharFn_bound`: Claim 3.6 (`cl:F'`), bounds $k \le |F'(x)| \le \frac{3k}{c^2}$ on
  $[\frac{\pi}{2} + \frac{c}{\sqrt{k}}, \frac{\pi}{2} + \frac{1}{2\sqrt{k}}]$.
- `exists_char_roots`: Theorem 3.4 (`thm:picktheta`), existence of $\theta_1, \theta_2$ with
  $S(\theta_1) = Q = A(\theta_2)$ and $\theta_2 - \theta_1 \ge \frac{\sqrt{2} - 1}{3k} c^2$.

## Source correspondence

- Section 3.1 (`thm:picktheta`): `baseCharFn`, `exists_char_roots`.
- Section 3.2 (`cl:monotone`): `baseCharFn_strictAntiOn`, `baseCharFn_strictConvexOn`,
  `baseCharFn_convexOn`, `symDiff_strictAntiOn`, `altDiff_strictAntiOn`.
- Section 3.2 (`cl:F'`): `deriv_baseCharFn_bound`.
-/

public section

namespace Papers.arxiv_2601_20237

open Topology

/-- Base characteristic function $F(\theta) = \frac{-1}{2\cos\theta} + \cos\theta$. -/
noncomputable def baseCharFn (θ : ℝ) : ℝ :=
  -1 / (2 * Real.cos θ) + Real.cos θ

theorem baseCharFn_def (θ : ℝ) :
    baseCharFn θ = -1 / (2 * Real.cos θ) + Real.cos θ := by
  rfl

theorem symCharFn_sub_baseCharFn (k : ℕ) (θ : ℝ) :
    symCharFn k θ - baseCharFn θ = -Real.tan ((k : ℝ) / 2 * θ) * Real.sin θ := by
  rw [symCharFn_def, baseCharFn_def]
  ring

theorem altCharFn_sub_baseCharFn (k : ℕ) (θ : ℝ) :
    altCharFn k θ - baseCharFn θ =
      (Real.cos ((k : ℝ) / 2 * θ) / Real.sin ((k : ℝ) / 2 * θ)) * Real.sin θ := by
  rw [altCharFn_def, baseCharFn_def]
  ring

private noncomputable def baseCharFnDeriv (x : ℝ) : ℝ :=
  -Real.sin x / (2 * Real.cos x ^ 2) - Real.sin x

private lemma hasDerivAt_baseCharFn {x : ℝ} (hcos : Real.cos x ≠ 0) :
    HasDerivAt baseCharFn (baseCharFnDeriv x) x := by
  have h1 : HasDerivAt (fun t ↦ -1 / (2 * Real.cos t))
      (-Real.sin x / (2 * Real.cos x ^ 2)) x := by
    have hden : HasDerivAt (fun t ↦ 2 * Real.cos t) (2 * (-Real.sin x)) x :=
      (Real.hasDerivAt_cos x).const_mul 2
    have hquot := (hasDerivAt_const x (-1 : ℝ)).div hden (mul_ne_zero two_ne_zero hcos)
    convert hquot using 1
    field_simp [hcos]
    ring
  have h2 := h1.add (Real.hasDerivAt_cos x)
  have hfun : baseCharFn = (fun t ↦ -1 / (2 * Real.cos t)) + Real.cos := rfl
  have hval : baseCharFnDeriv x = -Real.sin x / (2 * Real.cos x ^ 2) + -Real.sin x := by
    unfold baseCharFnDeriv
    ring
  rw [hfun, hval]
  exact h2

private lemma hasDerivAt_baseCharFnDeriv {x : ℝ} (hcos : Real.cos x ≠ 0) :
    HasDerivAt baseCharFnDeriv
      (-Real.cos x + 1 / (2 * Real.cos x) - 1 / Real.cos x ^ 3) x := by
  have hnum : HasDerivAt (fun t ↦ -Real.sin t) (-Real.cos x) x :=
    (Real.hasDerivAt_sin x).neg
  have hden : HasDerivAt (fun t ↦ 2 * Real.cos t ^ 2)
      (2 * (2 * Real.cos x ^ 1 * (-Real.sin x))) x :=
    ((Real.hasDerivAt_cos x).pow 2).const_mul 2
  have hq := (hnum.div hden (by positivity : 2 * Real.cos x ^ 2 ≠ 0)).sub (Real.hasDerivAt_sin x)
  have hfun : baseCharFnDeriv =
      (fun t ↦ -Real.sin t) / (fun t ↦ 2 * Real.cos t ^ 2) - Real.sin := rfl
  rw [hfun]
  convert hq using 1
  have hsc := Real.sin_sq_add_cos_sq x
  field_simp [hcos]
  rw [show Real.sin x ^ 2 = 1 - Real.cos x ^ 2 by linarith]
  ring

private lemma cos_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    Real.cos x < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2, Real.pi_pos])

private lemma sin_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hx.1]) hx.2

/-- **Claim 3.5 (`cl:monotone`, part 1a)**: $F(\theta)$ is strictly decreasing on
$(\pi/2, \pi)$. -/
theorem baseCharFn_strictAntiOn :
    StrictAntiOn baseCharFn (Set.Ioo (Real.pi / 2) Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
  · intro x hx
    exact (hasDerivAt_baseCharFn (cos_neg_of_mem_Ioo hx).ne).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    rw [(hasDerivAt_baseCharFn (cos_neg_of_mem_Ioo hx).ne).deriv]
    unfold baseCharFnDeriv
    have hsin := sin_pos_of_mem_Ioo hx
    have hcos_sq : 0 < 2 * Real.cos x ^ 2 := by
      have hne : Real.cos x ≠ 0 := (cos_neg_of_mem_Ioo hx).ne
      positivity
    have hfrac : 0 < Real.sin x / (2 * Real.cos x ^ 2) := div_pos hsin hcos_sq
    linarith [show -Real.sin x / (2 * Real.cos x ^ 2) = -(Real.sin x / (2 * Real.cos x ^ 2))
      by ring]

/-- **Claim 3.5 (`cl:monotone`, part 1b)**: $F(\theta)$ is strictly convex on $(\pi/2, \pi)$. -/
theorem baseCharFn_strictConvexOn :
    StrictConvexOn ℝ (Set.Ioo (Real.pi / 2) Real.pi) baseCharFn := by
  have hf_cont : ContinuousOn baseCharFn (Set.Ioo (Real.pi / 2) Real.pi) := fun x hx ↦
    (hasDerivAt_baseCharFn (cos_neg_of_mem_Ioo hx).ne).continuousAt.continuousWithinAt
  have hderiv_eq : Set.EqOn (deriv baseCharFn) baseCharFnDeriv (Set.Ioo (Real.pi / 2) Real.pi) :=
    fun x hx ↦ (hasDerivAt_baseCharFn (cos_neg_of_mem_Ioo hx).ne).deriv
  have hf'_mono : StrictMonoOn (deriv baseCharFn) (interior (Set.Ioo (Real.pi / 2) Real.pi)) := by
    rw [isOpen_Ioo.interior_eq]
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · intro x hx
      have hev : deriv baseCharFn =ᶠ[𝓝 x] baseCharFnDeriv :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hderiv_eq
      exact ((hasDerivAt_baseCharFnDeriv (cos_neg_of_mem_Ioo hx).ne).congr_of_eventuallyEq
        hev).continuousAt.continuousWithinAt
    · intro x hx
      rw [isOpen_Ioo.interior_eq] at hx
      have hev : deriv baseCharFn =ᶠ[𝓝 x] baseCharFnDeriv :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hderiv_eq
      have hd2 := (hasDerivAt_baseCharFnDeriv (cos_neg_of_mem_Ioo hx).ne).congr_of_eventuallyEq hev
      rw [hd2.deriv]
      set y : ℝ := -Real.cos x
      have hy : 0 < y := neg_pos.mpr (cos_neg_of_mem_Ioo hx)
      have hrewrite : -Real.cos x + 1 / (2 * Real.cos x) - 1 / Real.cos x ^ 3 =
          ((y ^ 2 - 1 / 4) ^ 2 + 15 / 16) / y ^ 3 := by
        dsimp [y]
        have hc : Real.cos x ≠ 0 := (cos_neg_of_mem_Ioo hx).ne
        field_simp [hc]
        ring
      rw [hrewrite]
      positivity
  exact hf'_mono.strictConvexOn_of_deriv (convex_Ioo _ _) hf_cont

/-- **Claim 3.5 (`cl:monotone`, part 1c)**: $F(\theta)$ is convex on $(\pi/2, \pi)$. -/
theorem baseCharFn_convexOn :
    ConvexOn ℝ (Set.Ioo (Real.pi / 2) Real.pi) baseCharFn :=
  baseCharFn_strictConvexOn.convexOn

private lemma neg_cos_lt_sin_of_mem_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4)) :
    -Real.cos x < Real.sin x := by
  have h1 : 0 < Real.sin (x + Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hx.1]) (by linarith [hx.2])
  rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four] at h1
  have hsq : 0 < Real.sqrt 2 / 2 := by positivity
  nlinarith

private lemma sin_ge_half_of_mem_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4)) :
    1 / 2 ≤ Real.sin x := by
  have hsin_pos : 0 < Real.sin x := sin_pos_of_mem_Ioo ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  have hcos_neg : Real.cos x < 0 := cos_neg_of_mem_Ioo ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  have hcmp := neg_cos_lt_sin_of_mem_Ioo hx
  have hsq := Real.sin_sq_add_cos_sq x
  nlinarith only [hsin_pos, hcos_neg, hcmp, hsq]

/-- **Claim 3.5 (`cl:monotone`, part 2)**: $S(\theta) - F(\theta)$ is strictly decreasing on
every convex subinterval of $(\pi/2, 3\pi/4)$ on which $\cos(\frac{k}{2}\theta) \ne 0$
(for $1 \le k$). -/
theorem symDiff_strictAntiOn {k : ℕ} (hk : 1 ≤ k) {s : Set ℝ} (hs_conv : Convex ℝ s)
    (hs_sub : s ⊆ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4))
    (hs_ns : ∀ x ∈ s, Real.cos ((k : ℝ) / 2 * x) ≠ 0) :
    StrictAntiOn (fun θ ↦ symCharFn k θ - baseCharFn θ) s := by
  have hfun : (fun θ ↦ symCharFn k θ - baseCharFn θ) =
      fun θ ↦ -Real.tan ((k : ℝ) / 2 * θ) * Real.sin θ := by
    ext θ
    exact symCharFn_sub_baseCharFn k θ
  rw [hfun]
  have hderiv : ∀ x ∈ s, HasDerivAt (fun θ ↦ -Real.tan ((k : ℝ) / 2 * θ) * Real.sin θ)
      ((-Real.cos x * Real.sin ((k : ℝ) * x) - (k : ℝ) * Real.sin x) /
        (2 * Real.cos ((k : ℝ) / 2 * x) ^ 2)) x := by
    intro x hx
    set u : ℝ := (k : ℝ) / 2 * x
    have hc : Real.cos u ≠ 0 := hs_ns x hx
    have htan : HasDerivAt (fun θ ↦ Real.tan ((k : ℝ) / 2 * θ))
        ((1 / Real.cos u ^ 2) * ((k : ℝ) / 2)) x :=
      (Real.hasDerivAt_tan hc).comp x (hasDerivAt_const_mul ((k : ℝ) / 2))
    have hmul := (htan.neg).mul (Real.hasDerivAt_sin x)
    convert hmul using 1
    dsimp only [Pi.neg_apply]
    change (-Real.cos x * Real.sin ((k : ℝ) * x) - (k : ℝ) * Real.sin x) /
        (2 * Real.cos u ^ 2) =
      -(1 / Real.cos u ^ 2 * ((k : ℝ) / 2)) * Real.sin x + -Real.tan u * Real.cos x
    rw [Real.tan_eq_sin_div_cos]
    have h2 : Real.sin ((k : ℝ) * x) = 2 * Real.sin u * Real.cos u := by
      rw [show (k : ℝ) * x = 2 * u by dsimp [u]; ring, Real.sin_two_mul]
    rw [h2]
    field_simp [hc]
    ring
  refine strictAntiOn_of_deriv_neg hs_conv ?_ ?_
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hxs : x ∈ s := interior_subset hx
    rw [(hderiv x hxs).deriv]
    have hxIoo : x ∈ Set.Ioo (Real.pi / 2) Real.pi :=
      ⟨(hs_sub hxs).1, by linarith [(hs_sub hxs).2, Real.pi_pos]⟩
    have hcos_neg : Real.cos x < 0 := cos_neg_of_mem_Ioo hxIoo
    have hsin_pos : 0 < Real.sin x := sin_pos_of_mem_Ioo hxIoo
    have hcmp : -Real.cos x < Real.sin x := neg_cos_lt_sin_of_mem_Ioo (hs_sub hxs)
    have hsin_le1 : Real.sin ((k : ℝ) * x) ≤ 1 := Real.sin_le_one _
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnum_neg : -Real.cos x * Real.sin ((k : ℝ) * x) - (k : ℝ) * Real.sin x < 0 := by
      have h1 : -Real.cos x * Real.sin ((k : ℝ) * x) ≤ -Real.cos x := by
        nlinarith only [hcos_neg, hsin_le1]
      have h2 : Real.sin x ≤ (k : ℝ) * Real.sin x := by nlinarith only [hsin_pos, hk1]
      linarith
    have hden_pos : 0 < 2 * Real.cos ((k : ℝ) / 2 * x) ^ 2 := by
      have hc := hs_ns x hxs
      positivity
    exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- **Claim 3.5 (`cl:monotone`, part 3)**: $A(\theta) - F(\theta)$ is strictly decreasing on
every convex subinterval of $(\pi/2, 3\pi/4)$ on which $\sin(\frac{k}{2}\theta) \ne 0$
(for $1 \le k$). -/
theorem altDiff_strictAntiOn {k : ℕ} (hk : 1 ≤ k) {s : Set ℝ} (hs_conv : Convex ℝ s)
    (hs_sub : s ⊆ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4))
    (hs_ns : ∀ x ∈ s, Real.sin ((k : ℝ) / 2 * x) ≠ 0) :
    StrictAntiOn (fun θ ↦ altCharFn k θ - baseCharFn θ) s := by
  have hfun : (fun θ ↦ altCharFn k θ - baseCharFn θ) =
      fun θ ↦ (Real.cos ((k : ℝ) / 2 * θ) / Real.sin ((k : ℝ) / 2 * θ)) * Real.sin θ := by
    ext θ
    exact altCharFn_sub_baseCharFn k θ
  rw [hfun]
  have hderiv : ∀ x ∈ s, HasDerivAt
      (fun θ ↦ (Real.cos ((k : ℝ) / 2 * θ) / Real.sin ((k : ℝ) / 2 * θ)) * Real.sin θ)
      ((Real.cos x * Real.sin ((k : ℝ) * x) - (k : ℝ) * Real.sin x) /
        (2 * Real.sin ((k : ℝ) / 2 * x) ^ 2)) x := by
    intro x hx
    set u : ℝ := (k : ℝ) / 2 * x
    have hs : Real.sin u ≠ 0 := hs_ns x hx
    have hc_deriv : HasDerivAt (fun θ ↦ Real.cos ((k : ℝ) / 2 * θ))
        (-Real.sin u * ((k : ℝ) / 2)) x :=
      (Real.hasDerivAt_cos _).comp x (hasDerivAt_const_mul ((k : ℝ) / 2))
    have hs_deriv : HasDerivAt (fun θ ↦ Real.sin ((k : ℝ) / 2 * θ))
        (Real.cos u * ((k : ℝ) / 2)) x :=
      (Real.hasDerivAt_sin _).comp x (hasDerivAt_const_mul ((k : ℝ) / 2))
    have hmul := (hc_deriv.div hs_deriv hs).mul (Real.hasDerivAt_sin x)
    convert hmul using 1
    dsimp only [Pi.div_apply]
    change (Real.cos x * Real.sin ((k : ℝ) * x) - (k : ℝ) * Real.sin x) /
        (2 * Real.sin u ^ 2) =
      (-Real.sin u * ((k : ℝ) / 2) * Real.sin u - Real.cos u * (Real.cos u * ((k : ℝ) / 2))) /
          Real.sin u ^ 2 * Real.sin x +
        (Real.cos u / Real.sin u) * Real.cos x
    have hsc := Real.sin_sq_add_cos_sq u
    have h2 : Real.sin ((k : ℝ) * x) = 2 * Real.sin u * Real.cos u := by
      rw [show (k : ℝ) * x = 2 * u by dsimp [u]; ring, Real.sin_two_mul]
    rw [h2]
    field_simp [hs]
    linear_combination (k : ℝ) * Real.sin x * hsc
  refine strictAntiOn_of_deriv_neg hs_conv ?_ ?_
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hxs : x ∈ s := interior_subset hx
    rw [(hderiv x hxs).deriv]
    have hxIoo : x ∈ Set.Ioo (Real.pi / 2) Real.pi :=
      ⟨(hs_sub hxs).1, by linarith [(hs_sub hxs).2, Real.pi_pos]⟩
    have hcos_neg : Real.cos x < 0 := cos_neg_of_mem_Ioo hxIoo
    have hsin_pos : 0 < Real.sin x := sin_pos_of_mem_Ioo hxIoo
    have hcmp : -Real.cos x < Real.sin x := neg_cos_lt_sin_of_mem_Ioo (hs_sub hxs)
    have hsin_ge : -1 ≤ Real.sin ((k : ℝ) * x) := Real.neg_one_le_sin _
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnum_neg : Real.cos x * Real.sin ((k : ℝ) * x) - (k : ℝ) * Real.sin x < 0 := by
      have h1 : Real.cos x * Real.sin ((k : ℝ) * x) ≤ -Real.cos x := by nlinarith
      have h2 : Real.sin x ≤ (k : ℝ) * Real.sin x := by nlinarith
      linarith
    have hden_pos : 0 < 2 * Real.sin ((k : ℝ) / 2 * x) ^ 2 := by
      have hs := hs_ns x hxs
      positivity
    exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- **Claim 3.6 (`cl:F'`)**: For $1 \le k$, $0 < c < 1/2$, and
$\frac{\pi}{2} + \frac{c}{\sqrt{k}} \le x \le \frac{\pi}{2} + \frac{1}{2\sqrt{k}}$,
we have $k \le |F'(x)| \le \frac{3k}{c^2}$. -/
theorem deriv_baseCharFn_bound {k : ℕ} (hk : 1 ≤ k) {c x : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hx1 : Real.pi / 2 + c / Real.sqrt k ≤ x)
    (hx2 : x ≤ Real.pi / 2 + 1 / (2 * Real.sqrt k)) :
    (k : ℝ) ≤ |deriv baseCharFn x| ∧ |deriv baseCharFn x| ≤ 3 * (k : ℝ) / c ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsqrt_k_ge : 1 ≤ Real.sqrt k := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hk
  set t : ℝ := x - Real.pi / 2
  have ht_low : c / Real.sqrt k ≤ t := by dsimp [t]; linarith
  have ht_high : t ≤ 1 / (2 * Real.sqrt k) := by dsimp [t]; linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos hc0 (Real.sqrt_pos.mpr hk_pos)) ht_low
  have ht_le_half : t ≤ 1 / 2 := by
    calc
      t ≤ 1 / (2 * Real.sqrt k) := ht_high
      _ ≤ 1 / (2 * 1) := by gcongr
      _ = 1 / 2 := by norm_num
  have ht_lt_pi2 : t ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hx_mem : x ∈ Set.Ioo (Real.pi / 2) Real.pi := by
    refine ⟨by dsimp [t] at ht_pos; linarith, ?_⟩
    dsimp [t] at ht_le_half
    linarith [Real.pi_gt_three]
  have hcos_ne : Real.cos x ≠ 0 := (cos_neg_of_mem_Ioo hx_mem).ne
  rw [(hasDerivAt_baseCharFn hcos_ne).deriv]
  have hx_eq : x = t + Real.pi / 2 := by dsimp [t]; ring
  have hcos_x : Real.cos x = -Real.sin t := by rw [hx_eq, Real.cos_add_pi_div_two]
  have hsin_x : Real.sin x = Real.cos t := by rw [hx_eq, Real.sin_add_pi_div_two]
  have hsin_t_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_gt_three])
  have hcos_t_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hderiv_val : baseCharFnDeriv x = -(Real.cos t / (2 * Real.sin t ^ 2) + Real.cos t) := by
    unfold baseCharFnDeriv
    rw [hcos_x, hsin_x, neg_sq]
    ring
  have habs_val : |baseCharFnDeriv x| = Real.cos t / (2 * Real.sin t ^ 2) + Real.cos t := by
    rw [hderiv_val, abs_neg, abs_of_pos (by positivity)]
  rw [habs_val]
  have hcos_t_ge : 7 / 8 ≤ Real.cos t := by
    have hcos_2 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      simpa [mul_div_cancel₀] using Real.cos_two_mul_eq_one_sub (t / 2)
    have hsin_half_nonneg : 0 ≤ Real.sin (t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hsin_half_le : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith)
    have hsq_half : Real.sin (t / 2) ^ 2 ≤ (1 / 4) ^ 2 := by
      nlinarith
    linarith
  have hsin_t_le : Real.sin t ≤ t := Real.sin_le ht_pos.le
  have hsin_t_sq_le : Real.sin t ^ 2 ≤ 1 / (4 * (k : ℝ)) := by
    have ht_sq : t ^ 2 ≤ (1 / (2 * Real.sqrt k)) ^ 2 := by nlinarith
    rw [div_pow, mul_pow, Real.sq_sqrt hk_pos.le] at ht_sq
    nlinarith
  have hlower : (k : ℝ) ≤ Real.cos t / (2 * Real.sin t ^ 2) + Real.cos t := by
    have hfrac_ge : 2 * (k : ℝ) ≤ 1 / (2 * Real.sin t ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h4k : 4 * (k : ℝ) * Real.sin t ^ 2 ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hsin_t_sq_le (by positivity : 0 ≤ 4 * (k : ℝ))
        rw [mul_one_div, div_self (by positivity : 4 * (k : ℝ) ≠ 0)] at h
        exact h
      linarith
    have h1 : (7 / 8 : ℝ) * (2 * (k : ℝ)) ≤ Real.cos t / (2 * Real.sin t ^ 2) := by
      calc
        (7 / 8 : ℝ) * (2 * (k : ℝ)) ≤ (7 / 8 : ℝ) * (1 / (2 * Real.sin t ^ 2)) := by linarith
        _ = (7 / 8 : ℝ) / (2 * Real.sin t ^ 2) := by ring
        _ ≤ Real.cos t / (2 * Real.sin t ^ 2) := by gcongr
    linarith
  have hjordan : (2 / Real.pi) * t ≤ Real.sin t := Real.mul_le_sin ht_pos.le ht_lt_pi2
  have hsin_lower : 2 * c / (Real.pi * Real.sqrt k) ≤ Real.sin t := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    calc
      2 * c / (Real.pi * Real.sqrt k) = (2 / Real.pi) * (c / Real.sqrt k) := by ring
      _ ≤ (2 / Real.pi) * t := by gcongr
      _ ≤ Real.sin t := hjordan
  have hsin_sq_lower : 4 * c ^ 2 / (Real.pi ^ 2 * (k : ℝ)) ≤ Real.sin t ^ 2 := by
    have hlhs_nn : 0 ≤ 2 * c / (Real.pi * Real.sqrt k) := by positivity
    have hsq := mul_self_le_mul_self hlhs_nn hsin_lower
    have hsq_eq : (2 * c / (Real.pi * Real.sqrt k)) ^ 2 = 4 * c ^ 2 / (Real.pi ^ 2 * (k : ℝ)) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hk_pos.le]
      ring
    nlinarith [sq (Real.sin t), sq (2 * c / (Real.pi * Real.sqrt k))]
  have hupper : Real.cos t / (2 * Real.sin t ^ 2) + Real.cos t ≤ 3 * (k : ℝ) / c ^ 2 := by
    have hcos_le1 : Real.cos t ≤ 1 := Real.cos_le_one t
    have hfrac_le : Real.cos t / (2 * Real.sin t ^ 2) ≤
        Real.pi ^ 2 * (k : ℝ) / (8 * c ^ 2) := by
      calc
        Real.cos t / (2 * Real.sin t ^ 2) ≤ 1 / (2 * Real.sin t ^ 2) := by gcongr
        _ ≤ 1 / (2 * (4 * c ^ 2 / (Real.pi ^ 2 * (k : ℝ)))) := by gcongr
        _ = Real.pi ^ 2 * (k : ℝ) / (8 * c ^ 2) := by
            field_simp [hk_pos.ne', hc0.ne', Real.pi_pos.ne']
            ring
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have hterm1 : Real.pi ^ 2 * (k : ℝ) / (8 * c ^ 2) ≤ 2 * (k : ℝ) / c ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hpi2, mul_pos hk_pos (sq_pos_of_pos hc0)]
    have hterm2 : Real.cos t ≤ (k : ℝ) / c ^ 2 := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hc_sq_lt : c ^ 2 ≤ 1 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      calc
        Real.cos t * c ^ 2 ≤ 1 * 1 := mul_le_mul hcos_le1 hc_sq_lt (sq_nonneg c) zero_le_one
        _ ≤ (k : ℝ) := by linarith
    have hsum_bd : 2 * (k : ℝ) / c ^ 2 + (k : ℝ) / c ^ 2 = 3 * (k : ℝ) / c ^ 2 := by ring
    linarith
  exact ⟨hlower, hupper⟩

private lemma tan_pi_div_eight : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
  have hcos_pos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin2 : 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = Real.sqrt 2 / 2 := by
    have hs := Real.sin_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at hs
    exact hs.symm
  have hcos2 : 2 * Real.cos (Real.pi / 8) ^ 2 = 1 + Real.sqrt 2 / 2 := by
    have hc := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at hc
    linarith
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos_pos.ne']
  have hmul : (Real.sqrt 2 - 1) * (2 * Real.cos (Real.pi / 8) ^ 2) =
      2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) := by
    rw [hcos2, hsin2]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hdiff : (Real.sin (Real.pi / 8) - (Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) *
      (2 * Real.cos (Real.pi / 8)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hdiff with h | h
  · linarith
  · linarith

private lemma cot_three_pi_div_eight :
    Real.cos (3 * Real.pi / 8) / Real.sin (3 * Real.pi / 8) = Real.sqrt 2 - 1 := by
  rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ← Real.tan_eq_sin_div_cos, tan_pi_div_eight]

private lemma baseCharFn_mvt_lower {k : ℕ} (hk : 1 ≤ k) {c a b : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hab : a < b) (ha : Real.pi / 2 + c / Real.sqrt k ≤ a)
    (hb : b ≤ Real.pi / 2 + 1 / (2 * Real.sqrt k)) :
    (k : ℝ) * (b - a) ≤ baseCharFn a - baseCharFn b := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsqrt_k_ge : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have hb_lt_pi : b < Real.pi := by
    have h1 : 1 / (2 * Real.sqrt k) ≤ 1 / (2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [Real.pi_gt_three]
  have ha_gt : Real.pi / 2 < a := by
    have : 0 < c / Real.sqrt k := by positivity
    linarith
  have hIcc_pi : Set.Icc a b ⊆ Set.Ioo (Real.pi / 2) Real.pi :=
    fun x hx ↦ ⟨ha_gt.trans_le hx.1, hx.2.trans_lt hb_lt_pi⟩
  have hcont : ContinuousOn baseCharFn (Set.Icc a b) := fun x hx ↦
    (hasDerivAt_baseCharFn (cos_neg_of_mem_Ioo (hIcc_pi hx)).ne).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Set.Ioo a b, HasDerivAt baseCharFn (baseCharFnDeriv x) x := fun x hx ↦
    hasDerivAt_baseCharFn (cos_neg_of_mem_Ioo (hIcc_pi ⟨hx.1.le, hx.2.le⟩)).ne
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope baseCharFn baseCharFnDeriv hab hcont hd
  have hbd := (deriv_baseCharFn_bound hk hc0 hc1 (ha.trans hξ.1.le) (hξ.2.le.trans hb)).1
  rw [(hd ξ hξ).deriv] at hbd
  have hξ_pi := hIcc_pi ⟨hξ.1.le, hξ.2.le⟩
  have hneg : baseCharFnDeriv ξ < 0 := by
    have hsin := sin_pos_of_mem_Ioo hξ_pi
    have hc := (cos_neg_of_mem_Ioo hξ_pi).ne
    unfold baseCharFnDeriv
    have hfrac : 0 < Real.sin ξ / (2 * Real.cos ξ ^ 2) := div_pos hsin (by positivity)
    linarith [show -Real.sin ξ / (2 * Real.cos ξ ^ 2) = -(Real.sin ξ / (2 * Real.cos ξ ^ 2))
      by ring]
  have hle_negk : (k : ℝ) ≤ -baseCharFnDeriv ξ := by
    rw [abs_of_neg hneg] at hbd
    exact hbd
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hdiv : -baseCharFnDeriv ξ = (baseCharFn a - baseCharFn b) / (b - a) := by
    rw [hslope]
    field_simp [hba_pos.ne']
    ring
  rw [hdiv, le_div_iff₀ hba_pos] at hle_negk
  exact hle_negk

private lemma baseCharFn_mvt_upper {k : ℕ} (hk : 1 ≤ k) {c a b : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hab : a < b) (ha : Real.pi / 2 + c / Real.sqrt k ≤ a)
    (hb : b ≤ Real.pi / 2 + 1 / (2 * Real.sqrt k)) :
    baseCharFn a - baseCharFn b ≤ 3 * (k : ℝ) / c ^ 2 * (b - a) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsqrt_k_ge : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have hb_lt_pi : b < Real.pi := by
    have h1 : 1 / (2 * Real.sqrt k) ≤ 1 / (2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [Real.pi_gt_three]
  have ha_gt : Real.pi / 2 < a := by
    have : 0 < c / Real.sqrt k := by positivity
    linarith
  have hIcc_pi : Set.Icc a b ⊆ Set.Ioo (Real.pi / 2) Real.pi :=
    fun x hx ↦ ⟨ha_gt.trans_le hx.1, hx.2.trans_lt hb_lt_pi⟩
  have hcont : ContinuousOn baseCharFn (Set.Icc a b) := fun x hx ↦
    (hasDerivAt_baseCharFn (cos_neg_of_mem_Ioo (hIcc_pi hx)).ne).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Set.Ioo a b, HasDerivAt baseCharFn (baseCharFnDeriv x) x := fun x hx ↦
    hasDerivAt_baseCharFn (cos_neg_of_mem_Ioo (hIcc_pi ⟨hx.1.le, hx.2.le⟩)).ne
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope baseCharFn baseCharFnDeriv hab hcont hd
  have hbd := (deriv_baseCharFn_bound hk hc0 hc1 (ha.trans hξ.1.le) (hξ.2.le.trans hb)).2
  rw [(hd ξ hξ).deriv] at hbd
  have hle_abs : -baseCharFnDeriv ξ ≤ 3 * (k : ℝ) / c ^ 2 := (neg_le_abs _).trans hbd
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hdiv : -baseCharFnDeriv ξ = (baseCharFn a - baseCharFn b) / (b - a) := by
    rw [hslope]
    field_simp [hba_pos.ne']
    ring
  rw [hdiv, div_le_iff₀ hba_pos] at hle_abs
  exact hle_abs

/-- **Theorem 3.4 (`thm:picktheta`)**: Let $1 \le k$, $0 < c < 1/2$, and let $m \in \mathbb{Z}$
satisfy
$k + \frac{2c}{\pi}\sqrt{k} + \frac{1}{2} < 8m + 1 < k + \frac{1}{\pi}\sqrt{k} - \frac{1}{2}$.
Setting $\theta_0 = \frac{16m+2}{4k}\pi$ and $Q = F(\theta_0)$, there exist
$\theta_1, \theta_2$ with
$\frac{16m+1}{4k}\pi < \theta_1 < \theta_0 < \theta_2 < \frac{16m+3}{4k}\pi$,
$S(\theta_1) = Q = A(\theta_2)$, and $\theta_2 - \theta_1 \ge \frac{\sqrt{2} - 1}{3k} c^2$. -/
theorem exists_char_roots {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (m : ℤ)
    (hm1 : (k : ℝ) + 2 * c / Real.pi * Real.sqrt k + 1 / 2 < 8 * (m : ℝ) + 1)
    (hm2 : 8 * (m : ℝ) + 1 < (k : ℝ) + 1 / Real.pi * Real.sqrt k - 1 / 2) :
    let θ₀ : ℝ := (16 * (m : ℝ) + 2) / (4 * (k : ℝ)) * Real.pi
    let Q : ℝ := baseCharFn θ₀
    ∃ θ₁ θ₂ : ℝ,
      (16 * (m : ℝ) + 1) / (4 * (k : ℝ)) * Real.pi < θ₁ ∧ θ₁ < θ₀ ∧
      θ₀ < θ₂ ∧ θ₂ < (16 * (m : ℝ) + 3) / (4 * (k : ℝ)) * Real.pi ∧
      symCharFn k θ₁ = Q ∧ altCharFn k θ₂ = Q ∧
      (Real.sqrt 2 - 1) / (3 * (k : ℝ)) * c ^ 2 ≤ θ₂ - θ₁ := by
  intro θ₀ Q
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set θh₁ : ℝ := (16 * (m : ℝ) + 1) / (4 * (k : ℝ)) * Real.pi
  set θh₂ : ℝ := (16 * (m : ℝ) + 3) / (4 * (k : ℝ)) * Real.pi
  have hθh₁_lt : θh₁ < θ₀ := by
    dsimp [θh₁, θ₀]
    gcongr
    linarith
  have hθh₂_gt : θ₀ < θh₂ := by
    dsimp [θh₂, θ₀]
    gcongr
    linarith
  have hleft : Real.pi / 2 + c / Real.sqrt k < θh₁ := by
    have hsqrt : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    dsimp [θh₁]
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hm1 hpi_pos
    have hrewrite1 : ((k : ℝ) + 2 * c / Real.pi * Real.sqrt k + 1 / 2) * Real.pi =
        (k : ℝ) * Real.pi + 2 * c * Real.sqrt k + Real.pi / 2 := by
      field_simp [hpi_pos.ne']
    have hrewrite2 : (Real.pi / 2 + c / Real.sqrt k) * (4 * (k : ℝ)) =
        2 * (k : ℝ) * Real.pi + 4 * c * Real.sqrt k := by
      field_simp [hk_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']
      linear_combination -8 * c * hsqrt
    linarith
  have hright : θh₂ < Real.pi / 2 + 1 / (2 * Real.sqrt k) := by
    have hsqrt : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    dsimp [θh₂]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have hrewrite2 : (Real.pi / 2 + 1 / (2 * Real.sqrt k)) * (4 * (k : ℝ)) =
        2 * (k : ℝ) * Real.pi + 2 * Real.sqrt k := by
      field_simp [hk_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']
      linear_combination -4 * hsqrt
    have hmul := mul_lt_mul_of_pos_right hm2 hpi_pos
    have hrewrite1 : ((k : ℝ) + 1 / Real.pi * Real.sqrt k - 1 / 2) * Real.pi =
        (k : ℝ) * Real.pi + Real.sqrt k - Real.pi / 2 := by
      field_simp [hpi_pos.ne']
    linarith
  have hsqrt_k_ge : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have hsub_3pi4 : Real.pi / 2 + 1 / (2 * Real.sqrt k) < 3 * Real.pi / 4 := by
    have h1 : 1 / (2 * Real.sqrt k) ≤ 1 / (2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [Real.pi_gt_three]
  have hIcc_sub : Set.Icc θh₁ θh₂ ⊆ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have hc_pos : 0 < c / Real.sqrt k := by positivity
      linarith [hx.1]
    · linarith [hx.2]
  have hIcc_pi : Set.Icc θh₁ θh₂ ⊆ Set.Ioo (Real.pi / 2) Real.pi := by
    intro x hx
    have hmem := hIcc_sub hx
    exact ⟨hmem.1, by linarith [hmem.2, hpi_pos]⟩
  have harg_range : ∀ x ∈ Set.Icc θh₁ θh₂,
      Real.pi / 8 ≤ (k : ℝ) / 2 * x - (m : ℝ) * (2 * Real.pi) ∧
        (k : ℝ) / 2 * x - (m : ℝ) * (2 * Real.pi) ≤ 3 * Real.pi / 8 := by
    intro x hx
    have h1 : (k : ℝ) / 2 * θh₁ = Real.pi / 8 + (m : ℝ) * (2 * Real.pi) := by
      dsimp [θh₁]
      field_simp [hk_pos.ne']
      ring
    have h2 : (k : ℝ) / 2 * θh₂ = 3 * Real.pi / 8 + (m : ℝ) * (2 * Real.pi) := by
      dsimp [θh₂]
      field_simp [hk_pos.ne']
      ring
    have hlo : (k : ℝ) / 2 * θh₁ ≤ (k : ℝ) / 2 * x := by nlinarith only [hk_pos, hx.1]
    have hhi : (k : ℝ) / 2 * x ≤ (k : ℝ) / 2 * θh₂ := by nlinarith only [hk_pos, hx.2]
    exact ⟨by linarith, by linarith⟩
  have hcos_ns : ∀ x ∈ Set.Icc θh₁ θh₂, Real.cos ((k : ℝ) / 2 * x) ≠ 0 := by
    intro x hx
    set u : ℝ := (k : ℝ) / 2 * x - (m : ℝ) * (2 * Real.pi)
    have hu := harg_range x hx
    have heq : (k : ℝ) / 2 * x = u + (m : ℝ) * (2 * Real.pi) := by dsimp [u]; ring
    rw [heq]
    have hper := Real.cos_periodic.int_mul m u
    rw [hper]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hpi_pos, hu.1],
      by linarith [hpi_pos, hu.2]⟩).ne'
  have hsin_ns : ∀ x ∈ Set.Icc θh₁ θh₂, Real.sin ((k : ℝ) / 2 * x) ≠ 0 := by
    intro x hx
    set u : ℝ := (k : ℝ) / 2 * x - (m : ℝ) * (2 * Real.pi)
    have hu := harg_range x hx
    have heq : (k : ℝ) / 2 * x = u + (m : ℝ) * (2 * Real.pi) := by dsimp [u]; ring
    rw [heq]
    have hper := Real.sin_periodic.int_mul m u
    rw [hper]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hpi_pos, hu.1])
      (by linarith [hpi_pos, hu.2])).ne'
  have hF_mvt1 : Q + Real.pi / 4 ≤ baseCharFn θh₁ := by
    have hmv := baseCharFn_mvt_lower hk hc0 hc1 hθh₁_lt hleft.le (hθh₂_gt.le.trans hright.le)
    have hstep : (k : ℝ) * (θ₀ - θh₁) = Real.pi / 4 := by
      dsimp [θ₀, θh₁]
      field_simp [hk_pos.ne']
      ring
    dsimp [Q]
    linarith
  have hF_mvt2 : baseCharFn θh₂ ≤ Q - Real.pi / 4 := by
    have hmv := baseCharFn_mvt_lower hk hc0 hc1 hθh₂_gt (hleft.le.trans hθh₁_lt.le) hright.le
    have hstep : (k : ℝ) * (θh₂ - θ₀) = Real.pi / 4 := by
      dsimp [θh₂, θ₀]
      field_simp [hk_pos.ne']
      ring
    dsimp [Q]
    linarith
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi4_gt : Real.sqrt 2 - 1 < Real.pi / 4 := by linarith [Real.pi_gt_three]
  have harg_kθ₁ : (k : ℝ) / 2 * θh₁ = Real.pi / 8 + (m : ℝ) * (2 * Real.pi) := by
    dsimp [θh₁]; field_simp [hk_pos.ne']; ring
  have harg_kθ₀ : (k : ℝ) / 2 * θ₀ = Real.pi / 4 + (m : ℝ) * (2 * Real.pi) := by
    dsimp [θ₀]; field_simp [hk_pos.ne']; ring
  have harg_kθ₂ : (k : ℝ) / 2 * θh₂ = 3 * Real.pi / 8 + (m : ℝ) * (2 * Real.pi) := by
    dsimp [θh₂]; field_simp [hk_pos.ne']; ring
  have htan_θh₁ : Real.tan ((k : ℝ) / 2 * θh₁) = Real.sqrt 2 - 1 := by
    rw [harg_kθ₁]
    have hper := Real.tan_periodic.int_mul (2 * m) (Real.pi / 8)
    simp only [Int.cast_mul, Int.cast_ofNat] at hper
    rw [show (m : ℝ) * (2 * Real.pi) = 2 * (m : ℝ) * Real.pi by ring, hper, tan_pi_div_eight]
  have htan_θ₀ : Real.tan ((k : ℝ) / 2 * θ₀) = 1 := by
    rw [harg_kθ₀]
    have hper := Real.tan_periodic.int_mul (2 * m) (Real.pi / 4)
    simp only [Int.cast_mul, Int.cast_ofNat] at hper
    rw [show (m : ℝ) * (2 * Real.pi) = 2 * (m : ℝ) * Real.pi by ring, hper, Real.tan_pi_div_four]
  have hcot_θ₀ : Real.cos ((k : ℝ) / 2 * θ₀) / Real.sin ((k : ℝ) / 2 * θ₀) = 1 := by
    rw [harg_kθ₀]
    have hper_c := Real.cos_periodic.int_mul m (Real.pi / 4)
    have hper_s := Real.sin_periodic.int_mul m (Real.pi / 4)
    rw [hper_c, hper_s, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (by positivity)
  have hcot_θh₂ :
      Real.cos ((k : ℝ) / 2 * θh₂) / Real.sin ((k : ℝ) / 2 * θh₂) = Real.sqrt 2 - 1 := by
    rw [harg_kθ₂]
    have hper_c := Real.cos_periodic.int_mul m (3 * Real.pi / 8)
    have hper_s := Real.sin_periodic.int_mul m (3 * Real.pi / 8)
    rw [hper_c, hper_s, cot_three_pi_div_eight]
  have hS_θ₀ : symCharFn k θ₀ < Q := by
    rw [← sub_pos, show Q - symCharFn k θ₀ = -(symCharFn k θ₀ - baseCharFn θ₀) by ring,
      symCharFn_sub_baseCharFn, htan_θ₀]
    have hsin0 := sin_pos_of_mem_Ioo (hIcc_pi ⟨hθh₁_lt.le, hθh₂_gt.le⟩)
    linarith
  have hS_θh₁ : Q < symCharFn k θh₁ := by
    have hs := symCharFn_sub_baseCharFn k θh₁
    rw [htan_θh₁] at hs
    have hsin1_le : Real.sin θh₁ ≤ 1 := Real.sin_le_one _
    have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 - 1 := by
      have : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
      linarith
    have hmul_le : (Real.sqrt 2 - 1) * Real.sin θh₁ ≤ Real.sqrt 2 - 1 :=
      mul_le_of_le_one_right hsqrt2_nonneg hsin1_le
    linarith
  have hA_θ₀ : Q < altCharFn k θ₀ := by
    have ha := altCharFn_sub_baseCharFn k θ₀
    rw [hcot_θ₀] at ha
    have hsin0 := sin_pos_of_mem_Ioo (hIcc_pi ⟨hθh₁_lt.le, hθh₂_gt.le⟩)
    linarith
  have hA_θh₂ : altCharFn k θh₂ < Q := by
    have ha := altCharFn_sub_baseCharFn k θh₂
    rw [hcot_θh₂] at ha
    have hsin2_le : Real.sin θh₂ ≤ 1 := Real.sin_le_one _
    have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 - 1 := by
      have : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
      linarith
    have hmul_le : (Real.sqrt 2 - 1) * Real.sin θh₂ ≤ Real.sqrt 2 - 1 :=
      mul_le_of_le_one_right hsqrt2_nonneg hsin2_le
    linarith
  have hS_cont : ContinuousOn (symCharFn k) (Set.Icc θh₁ θ₀) := by
    intro x hx
    have hx_mem : x ∈ Set.Icc θh₁ θh₂ := ⟨hx.1, hx.2.trans hθh₂_gt.le⟩
    have hc_x := (cos_neg_of_mem_Ioo (hIcc_pi hx_mem)).ne
    have hck_x := hcos_ns x hx_mem
    have h1 : ContinuousAt baseCharFn x := (hasDerivAt_baseCharFn hc_x).continuousAt
    have h2 : ContinuousAt (fun t ↦ Real.tan ((k : ℝ) / 2 * t) * Real.sin t) x :=
      ((Real.hasDerivAt_tan hck_x).comp x
        (hasDerivAt_const_mul ((k : ℝ) / 2))).continuousAt.mul
        Real.continuous_sin.continuousAt
    have hfun : symCharFn k = fun t ↦ baseCharFn t - Real.tan ((k : ℝ) / 2 * t) * Real.sin t := by
      ext t; rw [symCharFn_def, baseCharFn_def]
    rw [hfun]
    exact (h1.sub h2).continuousWithinAt
  have hA_cont : ContinuousOn (altCharFn k) (Set.Icc θ₀ θh₂) := by
    intro x hx
    have hx_mem : x ∈ Set.Icc θh₁ θh₂ := ⟨hθh₁_lt.le.trans hx.1, hx.2⟩
    have hc_x := (cos_neg_of_mem_Ioo (hIcc_pi hx_mem)).ne
    have hsk_x := hsin_ns x hx_mem
    have h1 : ContinuousAt baseCharFn x := (hasDerivAt_baseCharFn hc_x).continuousAt
    have h2 : ContinuousAt (fun t ↦
        (Real.cos ((k : ℝ) / 2 * t) / Real.sin ((k : ℝ) / 2 * t)) * Real.sin t) x :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.div
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsk_x).mul
        Real.continuous_sin.continuousAt
    have hfun : altCharFn k = fun t ↦
        baseCharFn t + (Real.cos ((k : ℝ) / 2 * t) / Real.sin ((k : ℝ) / 2 * t)) * Real.sin t := by
      ext t; rw [altCharFn_def, baseCharFn_def]
    rw [hfun]
    exact (h1.add h2).continuousWithinAt
  obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ := intermediate_value_Icc' hθh₁_lt.le hS_cont ⟨hS_θ₀.le, hS_θh₁.le⟩
  obtain ⟨θ₂, hθ₂_mem, hθ₂_eq⟩ := intermediate_value_Icc' hθh₂_gt.le hA_cont ⟨hA_θh₂.le, hA_θ₀.le⟩
  have hθ₁_gt : θh₁ < θ₁ := lt_of_le_of_ne hθ₁_mem.1 fun heq ↦ by linarith [heq ▸ hθ₁_eq]
  have hθ₁_lt : θ₁ < θ₀ := lt_of_le_of_ne hθ₁_mem.2 fun heq ↦ by linarith [heq ▸ hθ₁_eq]
  have hθ₂_gt : θ₀ < θ₂ := lt_of_le_of_ne hθ₂_mem.1 fun heq ↦ by linarith [heq ▸ hθ₂_eq]
  have hθ₂_lt : θ₂ < θh₂ := lt_of_le_of_ne hθ₂_mem.2 fun heq ↦ by linarith [heq ▸ hθ₂_eq]
  have hS_anti := symDiff_strictAntiOn hk (convex_Icc θh₁ θh₂) hIcc_sub hcos_ns
  have hA_anti := altDiff_strictAntiOn hk (convex_Icc θh₁ θh₂) hIcc_sub hsin_ns
  have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 - 1 := by
    have : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
    linarith
  have hF₁_ge : Q + (Real.sqrt 2 - 1) / 2 ≤ baseCharFn θ₁ := by
    have hmono := hS_anti.antitoneOn ⟨le_rfl, hθh₁_lt.le.trans hθh₂_gt.le⟩
      ⟨hθ₁_gt.le, hθ₁_lt.le.trans hθh₂_gt.le⟩ hθ₁_gt.le
    rw [hθ₁_eq, symCharFn_sub_baseCharFn k θh₁, htan_θh₁] at hmono
    have hsin1_ge : 1 / 2 ≤ Real.sin θh₁ :=
      sin_ge_half_of_mem_Ioo (hIcc_sub ⟨le_rfl, hθh₁_lt.le.trans hθh₂_gt.le⟩)
    have hprod : (Real.sqrt 2 - 1) / 2 ≤ (Real.sqrt 2 - 1) * Real.sin θh₁ := by
      nlinarith only [hsqrt2_nonneg, hsin1_ge]
    linarith
  have hF₂_le : baseCharFn θ₂ ≤ Q - (Real.sqrt 2 - 1) / 2 := by
    have hmono := hA_anti.antitoneOn ⟨hθh₁_lt.le.trans hθ₂_gt.le, hθ₂_lt.le⟩
      ⟨hθh₁_lt.le.trans hθh₂_gt.le, le_rfl⟩ hθ₂_lt.le
    rw [hθ₂_eq, altCharFn_sub_baseCharFn k θh₂, hcot_θh₂] at hmono
    have hsin2_ge : 1 / 2 ≤ Real.sin θh₂ :=
      sin_ge_half_of_mem_Ioo (hIcc_sub ⟨hθh₁_lt.le.trans hθh₂_gt.le, le_rfl⟩)
    have hprod : (Real.sqrt 2 - 1) / 2 ≤ (Real.sqrt 2 - 1) * Real.sin θh₂ := by
      nlinarith only [hsqrt2_nonneg, hsin2_ge]
    linarith
  have hdiff_F : Real.sqrt 2 - 1 ≤ baseCharFn θ₁ - baseCharFn θ₂ := by linarith
  have h12 : θ₁ < θ₂ := hθ₁_lt.trans hθ₂_gt
  have hF_ub : baseCharFn θ₁ - baseCharFn θ₂ ≤ 3 * (k : ℝ) / c ^ 2 * (θ₂ - θ₁) :=
    baseCharFn_mvt_upper hk hc0 hc1 h12 (hleft.le.trans hθ₁_gt.le) (hθ₂_lt.le.trans hright.le)
  have hsep : (Real.sqrt 2 - 1) / (3 * (k : ℝ)) * c ^ 2 ≤ θ₂ - θ₁ := by
    have hcoeff : 0 < 3 * (k : ℝ) / c ^ 2 := by positivity
    have hcomb : Real.sqrt 2 - 1 ≤ 3 * (k : ℝ) / c ^ 2 * (θ₂ - θ₁) := hdiff_F.trans hF_ub
    have heq_div : (Real.sqrt 2 - 1) / (3 * (k : ℝ)) * c ^ 2 =
        (Real.sqrt 2 - 1) / (3 * (k : ℝ) / c ^ 2) := by
      field_simp [hc0.ne', hk_pos.ne']
    rw [heq_div, div_le_iff₀ hcoeff]
    linarith
  exact ⟨θ₁, θ₂, hθ₁_gt, hθ₁_lt, hθ₂_gt, hθ₂_lt, hθ₁_eq, hθ₂_eq, hsep⟩

end Papers.arxiv_2601_20237
